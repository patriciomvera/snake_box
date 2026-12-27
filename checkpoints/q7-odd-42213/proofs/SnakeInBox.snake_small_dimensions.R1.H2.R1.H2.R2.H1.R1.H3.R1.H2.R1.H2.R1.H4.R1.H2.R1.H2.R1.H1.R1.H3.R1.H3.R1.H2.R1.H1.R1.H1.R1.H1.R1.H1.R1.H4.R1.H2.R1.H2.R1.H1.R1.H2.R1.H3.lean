import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2534081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (lf 15906218125) (lf 12544200348022960848916) (lf 1720444884026638398)) (node (lf 756688309946753158) (lf 12416606359) (lf 139103322218715) (lf 3309875)) (node (lf 5838659603) (lf 1597507) (lf 1612349146651181126) (lf 3211631)) (node (lf 12148121765) (lf 6241755205) (lf 1007667) (lf 17046896766))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 1540282755446259734) (lf 141304359002361)) (node (lf 113261375774854) (lf 101716973658265) (lf 8265136760400524181660) (lf 3227973)) (node (lf 119309428007061) (lf 954875284410613892) (lf 16712016103) (lf 3506553)) (node (lf 15503581351) (lf 5436465223) (lf 3080313) (lf 11274616867))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 97318457409680) (lf 123709622509721) (lf 3416479)) (node (lf 14161191059) (lf 4094124085) (lf 140202699579599) (lf 3375445)) (node (lf 846763051944411276) (lf 963883583311200390) (lf 13429788191944845393964) (lf 3473791)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 114248139091603012690067514) (lf 876579))) (node (node (node (lf 13356032135) (lf 16913358972) (lf 13356032135) (lf 13356032135)) (lf 33538661720085) (lf 104576584825608357357961242) (lf 3162407)) (node (lf 117110136283283) (lf 1135011022429847708) (lf 1153045214430691536) (lf 3277149)) (node (lf 417827) (lf 876635) (lf 140203773452463) (lf 17046831230)) (node (lf 1417261) (lf 5704933395) (lf 1711436585126035516) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 117112149942421) (lf 141304358887647)) (node (lf 95118293082253) (lf 12819161239) (lf 139103053766813) (lf 3506485)) (node (lf 10268893319) (lf 811075) (lf 1612349146650951718) (lf 3441009)) (node (lf 1368103) (lf 14027432133) (lf 1666398938913718322) (lf 12080873524))) (node (node (node (lf 78582687194285503361908741) (lf 15034122324) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8781505959783715618958) (lf 122610110881991) (lf 141304291885304)) (node (lf 936828446616682632) (lf 1531963) (lf 8523604059) (lf 3408201)) (node (lf 972878684850667668) (lf 5302181895) (lf 136355080093864) (lf 3219847)) (node (lf 1384489) (lf 7449731143) (lf 141303956054201) (lf 548899))) (node (node (node (lf 2617434119) (lf 1925344) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 136903762026649) (lf 3547567)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 141302345490653) (lf 3490133)) (node (lf 8117414155484147122316) (lf 4765294601) (lf 139104127393965) (lf 1278096)) (node (lf 876603) (lf 1712209) (lf 17114816731) (lf 16643981347))) (node (node (node (lf 2751537157) (lf 139654620758136) (lf 2751537157) (lf 2751537157)) (lf 1387141674136010772) (lf 14832853147) (lf 3326247)) (node (lf 99516071190661) (lf 516143) (lf 15906709701) (lf 3514795)) (node (lf 1466531) (lf 1794253) (lf 1144045712696787118) (lf 11275534376)) (node (lf 4094009381) (lf 14698586323) (lf 139105067180221) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 990910679573217428) (lf 140204578824383)) (node (lf 112711552966797) (lf 104465954029718) (lf 139103322218701) (lf 3350935)) (node (lf 14429642887) (lf 1859779) (lf 128108608413863) (lf 3359091)) (node (lf 10846892702916925472774) (lf 14832738501) (lf 1859795) (lf 14362574934))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (lf 401455) (lf 999917878962176150) (lf 3162371)) (node (lf 936845489248239752) (lf 12685107355) (lf 8523604047) (lf 3539273)) (node (lf 102814874558611) (lf 56630687948871) (lf 1007723) (lf 3416479)) (node (lf 1333091880732508168) (lf 100949364644900102929432590) (lf 136904768684216) (lf 14227767331))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 1117012018962530456) (lf 3277077)) (node (lf 1243022085866012676) (lf 139100906021045) (lf 123709890961617) (lf 3424599)) (node (lf 778267) (lf 180324605132808) (lf 7449927759) (lf 1597584)) (node (lf 1532077) (lf 123709085556881) (lf 2072701) (lf 17046683683))) (node (node (lf 92919001325703) (lf 103915996881045) (lf 16846119067) (lf 3457321)) (node (lf 117108525670533) (lf 8523341871) (lf 129757943185604) (lf 3342691)) (node (lf 29139809902597) (lf 1925327) (lf 7315529777) (lf 14228324436)) (node (lf 12685025453) (lf 14698569875) (lf 1153060609606910140) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 1925315) (lf 1597587) (lf 1597587)) (lf 11879702671) (lf 1761367) (lf 1153061709118554302)) (node (lf 96216999387271) (lf 16711622837) (lf 121510330736797) (lf 3473729)) (node (lf 119307280507017) (lf 11953868503918561476612) (lf 1071984270166999206) (lf 3408249)) (node (lf 11342766215) (lf 14832738445) (lf 2039929) (lf 1925276))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 401449) (lf 123709622509781) (lf 3252619)) (node (lf 3422740499) (lf 12550824091) (lf 123710025162959) (lf 3260747)) (node (lf 119857237680274) (lf 118211393151111) (lf 2056427) (lf 3359103)) (node (lf 8560118009301034123428) (lf 14027448463) (lf 8389615675) (lf 1835043))) (node (node (node (lf 11208351879) (lf 139653412798566) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 6376104027) (lf 3195173)) (node (lf 99516071190675) (lf 139100905971869) (lf 1013431976714764496) (lf 3359067)) (node (lf 4228079639) (lf 630851) (lf 7449731119) (lf 15436218470)) (node (lf 1925295) (lf 123159329734800) (lf 1711436586065690716) (lf 13087604776))) (node (node (lf 92919001391241) (lf 846776247694688404) (lf 68725718556749) (lf 3244331)) (node (lf 7822122132367603810436) (lf 516157) (lf 129757942939812) (lf 3457383)) (node (lf 11611218085) (lf 1679437) (lf 202317522141232) (lf 1245291)) (node (lf 11611185293) (lf 51132995510293) (lf 2089087) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 14227767363) (lf 155655) (lf 155655)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 14093884496544365527102)) (node (lf 756688309946753156) (lf 12819308711) (lf 123709890977949) (lf 3391797)) (node (lf 5838659591) (lf 565315) (lf 1612349146651181094) (lf 3285391)) (node (lf 11611185285) (lf 7315497029) (lf 811091) (lf 1277987))) (node (node (node (lf 2483200005) (lf 17046683715) (lf 2483200005) (lf 2483200005)) (lf 12819226767) (lf 12617996332616565440534) (lf 141304359002337)) (node (lf 114908697059469) (lf 136901614280857) (lf 1826911) (lf 3342661)) (node (lf 119309428007049) (lf 1630279) (lf 15638257833) (lf 3539321)) (node (lf 127005338427527) (lf 6376005711) (lf 3080313) (lf 11275624488))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 97318457376912) (lf 136903762043033) (lf 3449251)) (node (lf 10403111059) (lf 8389107771) (lf 1008928926708973774) (lf 3391829)) (node (lf 990878240020267148) (lf 1035941177349128326) (lf 16980484301) (lf 3506559)) (node (lf 385069) (lf 14966972559) (lf 17114833147) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 17046683755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125476) (lf 14967087323) (lf 3211559)) (node (lf 86321931657349) (lf 1564735) (lf 1859683) (lf 3342685)) (node (lf 811043) (lf 12175328519692063703106) (lf 131407143362735) (lf 1278104)) (node (lf 3288703013) (lf 6107619411) (lf 141304224768237) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 1835075) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 121510599237781) (lf 141304358887615)) (node (lf 112710479126669) (lf 104465954128038) (lf 123709890928845) (lf 3522869)) (node (lf 118207768879239) (lf 1614019) (lf 13208364209366475784230) (lf 3457393)) (node (lf 25841275035655) (lf 14832771277) (lf 2056419) (lf 1278019))) (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 119311441649815) (lf 141304291885280)) (node (lf 7674638247921714299016) (lf 8254906427) (lf 69825364418639) (lf 3424585)) (node (lf 7969822186296669536392) (lf 6912925767) (lf 893035) (lf 3342715)) (node (lf 26940786647049) (lf 5302181903) (lf 140754200363224) (lf 1597475))) (node (node (node (lf 4764917767) (lf 16644833400) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 136904298930329) (lf 3383707)) (node (lf 1220629) (lf 8389107757) (lf 123710025179345) (lf 3539285)) (node (lf 990895282651824268) (lf 5436399625) (lf 1135037413930401964) (lf 1335440)) (node (lf 10994736881380318609442) (lf 663631) (lf 17114816699) (lf 16644333688))) (node (node (node (lf 1188972292462395396) (lf 139654889193596) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 103916265447589) (lf 14967070931) (lf 3375401)) (node (lf 117108257235077) (lf 8523341871) (lf 15906709669) (lf 3162467)) (node (lf 1859747) (lf 1925325) (lf 7449976913) (lf 12080840756)) (node (lf 7315234853) (lf 14295916691) (lf 141304224653501) (lf 139649252048936)))) (node (node (node (node (lf 1335431) (lf 876611) (lf 1335431) (lf 1335431)) (lf 91277957943850287122137102) (lf 972894631594852500) (lf 140204578693311)) (node (lf 918828891648401540) (lf 104465551376534) (lf 123709890863261) (lf 3375425)) (node (lf 963853893275631750) (lf 1613893) (lf 127008828350631) (lf 3391859)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 1859763) (lf 1835164))) (node (node (node (lf 10000375941) (lf 138552693194836) (lf 10000375941) (lf 10000375941)) (lf 3288703017) (lf 972895731106496662) (lf 3187075)) (node (lf 1204243) (lf 16845873339) (lf 12913288357382577635406) (lf 3162443)) (node (lf 120407060603027) (lf 56630151012359) (lf 1941739) (lf 3441021)) (node (lf 1333091880732491784) (lf 14027448519) (lf 2056315) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 1117015867454570648) (lf 3293461)) (node (lf 1243039678052057092) (lf 139100906021021) (lf 141302345474265) (lf 3473751)) (node (lf 516119) (lf 180325276237832) (lf 7449927727) (lf 14228258900)) (node (lf 1925293) (lf 123159329751244) (lf 68727732019293) (lf 17046986878))) (node (node (lf 84122371432581) (lf 846777897163571364) (lf 9224371956933029675162) (lf 3522857)) (node (lf 117110136348821) (lf 17114325179) (lf 129757943185572) (lf 3359079)) (node (lf 10773096719422698307588) (lf 1794243) (lf 202317522370640) (lf 14362542166)) (node (lf 11879686285) (lf 8043744303020015894674) (lf 1153060609606779068) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 16643981379) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 1540282755446358086) (lf 1153061709118423230)) (node (lf 113809185431687) (lf 12416524441) (lf 139103053717661) (lf 3522881)) (node (lf 119309428007063) (lf 14295867589) (lf 1044962122311188646) (lf 3424633)) (node (lf 15503532199) (lf 15906480269) (lf 3080313) (lf 16644276344))) (node (node (node (lf 13221666949) (lf 14362173526) (lf 13221666949) (lf 13221666949)) (lf 97318524493969) (lf 136903762043093) (lf 3293443)) (node (lf 10134659219) (lf 16845856923) (lf 140202833862871) (lf 3293515)) (node (lf 119859250954395) (lf 127007486173319) (lf 1941613) (lf 3383707)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 8523833435) (lf 1835171))) (node (node (node (lf 13355835527) (lf 16643981419) (lf 13355835527) (lf 13355835527)) (lf 33538661834789) (lf 8255152219) (lf 3227941)) (node (lf 117108257235091) (lf 139100905906333) (lf 1153045214564942040) (lf 3391835)) (node (lf 1335331) (lf 876621) (lf 69826438291535) (lf 1925264)) (node (lf 1532067) (lf 1728595) (lf 1711436586065690684) (lf 116559507521576))) (node (node (lf 684626317392527492) (lf 846777897163456660) (lf 1567303803656110156) (lf 3309867)) (node (lf 7822230218758660702340) (lf 516145) (lf 1892455) (lf 3260781)) (node (lf 99517145063557) (lf 5436448837) (lf 202317387923504) (lf 1925272)) (node (lf 15906218149) (lf 1531274456545771588) (lf 1720444884832075870) (lf 15772057652))))) (node (node (node (node (node (lf 548871) (lf 14228676692) (lf 548871) (lf 548871)) (lf 1433647) (lf 121510599237843) (lf 141304358985967)) (node (lf 86321394720901) (lf 12819308695) (lf 139103053766869) (lf 3424565)) (node (lf 10268893331) (lf 581699) (lf 13208364209366475784230) (lf 3375473)) (node (lf 12148056197) (lf 7315628109) (lf 811059) (lf 1335452))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 122610110882003) (lf 141304358969569)) (node (lf 114910844559501) (lf 136901614182553) (lf 69825364451415) (lf 3342663)) (node (lf 828746454143238280) (lf 5839118407) (lf 136904835915945) (lf 3162491)) (node (lf 15503515783) (lf 7449747535) (lf 3080313) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 15436873830) (lf 2617319431) (lf 2617319431)) (lf 97318323159184) (lf 136904298930389) (lf 3514795)) (node (lf 14161207443) (lf 68723570860085) (lf 1144037465621479630) (lf 3424597)) (node (lf 990895282651873428) (lf 1035945575395639430) (lf 16980484269) (lf 3539327)) (node (lf 483375) (lf 16040714383) (lf 16980599003) (lf 1335403))) (node (node (node (lf 1122313) (lf 17047576702) (lf 1122313) (lf 1122313)) (lf 1387141674136125460) (lf 14832853203) (lf 3227943)) (node (lf 99516339658901) (lf 516155) (lf 13060772241828601151522) (lf 3211615)) (node (lf 1351843) (lf 1695949) (lf 140203773255855) (lf 1245219)) (node (lf 4094042157) (lf 5839151123) (lf 141304224768189) (lf 15771959336)))) (node (node (node (node (lf 1335429) (lf 1835203) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 121510330671253) (lf 141304358756543)) (node (lf 95118293049477) (lf 104465954128022) (lf 139103322218709) (lf 3359035)) (node (lf 14429659287) (lf 1630403) (lf 131407277777095) (lf 3482023)) (node (lf 56628003282983) (lf 15906513101) (lf 2056403) (lf 1597596))) (node (node (node (lf 10000343173) (lf 14227955796) (lf 10000343173) (lf 10000343173)) (lf 3288719401) (lf 118211661586583) (lf 141304291852512)) (node (lf 936845489248256140) (lf 94905178124558541550665754) (lf 6376054863) (lf 3457353)) (node (lf 972878684850667656) (lf 5839052807) (lf 909419) (lf 3375485)) (node (lf 1333091880732508196) (lf 7449862223) (lf 140754200363192) (lf 1335363))) (node (node (node (lf 4765048839) (lf 16913268860) (lf 4765048839) (lf 4765048839)) (lf 11289668610479358230546) (lf 1117015867454570708) (lf 3211529)) (node (lf 46732801122323) (lf 68723570810925) (lf 141302345490649) (lf 3359063)) (node (lf 221207) (lf 5436383241) (lf 1957999) (lf 11275468840)) (node (lf 1433773) (lf 663629) (lf 16846119099) (lf 16912449571))) (node (node (lf 84122371432583) (lf 103916265447573) (lf 14967070875) (lf 3408169)) (node (lf 117110136316053) (lf 1040447) (lf 15637979301) (lf 3228003)) (node (lf 1351717) (lf 1695939) (lf 7449976881) (lf 1245251)) (node (lf 7315365933) (lf 14698602707) (lf 139104127525053) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 1925187) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 990909030104334484) (lf 140203773386943)) (node (lf 918828892453707908) (lf 12416622761) (lf 139103322218653) (lf 3408193)) (node (lf 119307280507029) (lf 5704884293) (lf 131407143297191) (lf 3252619)) (node (lf 11745435815) (lf 13758931085) (lf 1728691) (lf 15436316774))) (node (node (node (lf 11074117765) (lf 139652204838996) (lf 11074117765) (lf 11074117765)) (lf 3288703017) (lf 999917878962077846) (lf 3195139)) (node (lf 1543675923) (lf 12819325083) (lf 123710025195735) (lf 3195211)) (node (lf 120409073885339) (lf 98531217821735768159698950) (lf 1958123) (lf 3506557)) (node (lf 128104447402121) (lf 14966989007) (lf 8523849851) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 1532083) (lf 1117015867454554264) (lf 3326229)) (node (lf 1243039680132456466) (lf 103915996946589) (lf 141302345441489) (lf 3490135)) (node (lf 778263) (lf 180325276221448) (lf 8523735119) (lf 14362476630)) (node (lf 1433763) (lf 114912791199888) (lf 68727731888189) (lf 98967321215016))) (node (node (lf 92918464454789) (lf 846777897163571348) (lf 1810525) (lf 3162411)) (node (lf 117110136283269) (lf 17114325167) (lf 127558517031076) (lf 3408231)) (node (lf 10773132750418740527108) (lf 1925339) (lf 202317522370608) (lf 1835160)) (node (lf 15906250925) (lf 1744981) (lf 1139548160517701820) (lf 15033860148)))) (node (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 1540282755446358038) (lf 1153061708313116862)) (node (lf 113811198713999) (lf 16711622825) (lf 139103053652125) (lf 3547567)) (node (lf 101715094446217) (lf 13758931077) (lf 1071984270166769830) (lf 3449251)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 3080313) (lf 16912711804))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 119311441764505) (lf 3326211)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 140202833862863) (lf 3342667)) (node (lf 119859250946194) (lf 127008023044231) (lf 8389501005) (lf 3408255)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 8523833403) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 16644923512) (lf 11208417415) (lf 11208417415)) (lf 33538661834773) (lf 6376087635) (lf 3260709)) (node (lf 99516339626131) (lf 851282596235411612) (lf 1153045214564942032) (lf 3490139)) (node (lf 303139) (lf 745551) (lf 110621361574202983892762670) (lf 16644178040)) (node (lf 1925307) (lf 5839167571) (lf 1711436586065559612) (lf 117659019165736))) (node (node (lf 756683911430455428) (lf 12819308723) (lf 1567320846287716428) (lf 3326251)) (node (lf 7822230220957683957892) (lf 499761) (lf 56631493189671) (lf 3309933)) (node (lf 12148088997) (lf 6241787981) (lf 1007715) (lf 16644243576)) (node (lf 12684992653) (lf 1531274456545771540) (lf 1720444884832075838) (lf 136351522422836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 121510330785989) (lf 141304358985919)) (node (lf 95117487743109) (lf 12416508055) (lf 121510733455517) (lf 3473717)) (node (lf 118207768879251) (lf 680003) (lf 1612345298024710182) (lf 3408241)) (node (lf 6641602578041397330052) (lf 7315496973) (lf 679987) (lf 11275567144))) (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 119311441748119) (lf 141304224751841)) (node (lf 792713258540826760) (lf 1116994424494424216) (lf 6376087639) (lf 3375433)) (node (lf 972861642219094152) (lf 6912860231) (lf 16712016041) (lf 3187075)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 141303956185273) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 1835115) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 123709622493337) (lf 3522821)) (node (lf 14161240211) (lf 4094074925) (lf 123710025212121) (lf 3473749)) (node (lf 990895282651873420) (lf 5436399685) (lf 15906480301) (lf 1245328)) (node (lf 483363) (lf 8781650092566125265038) (lf 16980598971) (lf 1925283))) (node (node (node (lf 2751537159) (lf 138555109113976) (lf 2751537159) (lf 2751537159)) (lf 1387137825643986964) (lf 16846135515) (lf 3309863)) (node (lf 117108525703317) (lf 8523341883) (lf 1892579) (lf 3318163)) (node (lf 1368227) (lf 1679555) (lf 1076488969238724782) (lf 1335448)) (node (lf 7315267629) (lf 14430150867) (lf 139105067180253) (lf 136350717116456)))) (node (node (node (node (lf 1597573) (lf 15435874371) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 990910679573217476) (lf 140204578824415)) (node (lf 112710479093893) (lf 101167016493206) (lf 123709890928797) (lf 3522875)) (node (lf 14429642899) (lf 1728707) (lf 131407277777063) (lf 3539313)) (node (lf 56627600613383) (lf 14027432077) (lf 2056371) (lf 14228357204))) (node (node (node (lf 11074084997) (lf 15772319828) (lf 11074084997) (lf 11074084997)) (lf 3288719401) (lf 999917878962176198) (lf 141304157634784)) (node (lf 936845489248256136) (lf 12819341499) (lf 8523604055) (lf 3490121)) (node (lf 972878684850651272) (lf 6912794631) (lf 876643) (lf 3391869)) (node (lf 1333088032240467976) (lf 7449731087) (lf 140754200232120) (lf 1597603))) (node (node (node (lf 9597689991) (lf 17047486590) (lf 9597689991) (lf 9597689991)) (lf 1482931) (lf 1008925627905638552) (lf 3178773)) (node (lf 46732801122309) (lf 103916399665309) (lf 141302345490641) (lf 3408215)) (node (lf 516123) (lf 180325276237892) (lf 8523735143) (lf 12080775220)) (node (lf 1417379) (lf 123709085573265) (lf 9372081034554964132026) (lf 16912769148))) (node (node (lf 92918464454791) (lf 101716973625493) (lf 14698569883) (lf 3424553)) (node (lf 99516339626117) (lf 8523341883) (lf 15906414757) (lf 3309923)) (node (lf 29140078370853) (lf 1794255) (lf 7449747505) (lf 1597592)) (node (lf 11879686309) (lf 14430134419) (lf 1153060609606910172) (lf 13087703092)))) (node (node (node (node (lf 1335443) (lf 1597547) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 990910679573102740) (lf 1153061709118554334)) (node (lf 1171471) (lf 12416622745) (lf 139103053717709) (lf 3440961)) (node (lf 101715094462601) (lf 5704818693) (lf 1071984270166999238) (lf 3375481)) (node (lf 127005338443943) (lf 15906611405) (lf 137454121795762) (lf 1278059))) (node (node (node (lf 13221601413) (lf 15034138710) (lf 13221601413) (lf 13221601413)) (lf 401453) (lf 999917328870719638) (lf 3227907)) (node (lf 3422724115) (lf 16845889723) (lf 140202833862875) (lf 3244363)) (node (lf 102265051635858) (lf 127008023109831) (lf 1925347) (lf 3539325)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 8389615707) (lf 14362632278))) (node (node (node (lf 10134610055) (lf 138553901154406) (lf 10134610055) (lf 10134610055)) (lf 1466515) (lf 1794139) (lf 3178789)) (node (lf 86321931657363) (lf 139100905971885) (lf 9445746397716005191888) (lf 3539287)) (node (lf 778303) (lf 647245) (lf 8523735087) (lf 1835152)) (node (lf 1532079) (lf 123159329751184) (lf 68726792364093) (lf 11274838056))) (node (node (lf 92919001325701) (lf 828761849185206420) (lf 68725718605909) (lf 3195179)) (node (lf 6641530511650192507012) (lf 139650796044462) (lf 129757540286628) (lf 3424615)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 1657385143260282928) (lf 15436284006)) (node (lf 12684992677) (lf 51132995624981) (lf 1153060608667254972) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 16912449603) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 1540278906820018198) (lf 1148555359906676926)) (node (lf 113261375783055) (lf 16711622809) (lf 9298167940976811344076) (lf 3178821)) (node (lf 119307280490633) (lf 14295801989) (lf 1071983720075411622) (lf 3473785)) (node (lf 11745419399) (lf 1695823) (lf 3080313) (lf 17046929534))) (node (node (node (lf 7231862348606289805445) (lf 136353804124246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318457409704) (lf 136904298930391) (lf 3350935)) (node (lf 12013707411) (lf 1548349) (lf 140202699612375) (lf 3359055)) (node (lf 103914386186381) (lf 1035945575865442498) (lf 8389500973) (lf 3441023)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 8255135803) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 16912449643) (lf 13355901063) (lf 13355901063)) (lf 29140480991253) (lf 8255168603) (lf 3309861)) (node (lf 117108525670547) (lf 1135011022429913260) (lf 1153045214564909264) (lf 3178845)) (node (lf 319523) (lf 745539) (lf 140203773452495) (lf 16912613500)) (node (lf 1053944579064430754) (lf 6107603027) (lf 14020088513050138345532) (lf 15033761832))) (node (node (lf 756688309476966532) (lf 12416606375) (lf 123709890978005) (lf 3522863)) (node (lf 1237015) (lf 175926021685296) (lf 61029808136231) (lf 3342701)) (node (lf 11342749829) (lf 7315529805) (lf 1007699) (lf 16912679036)) (node (lf 15906349229) (lf 1531270608053633044) (lf 1720444884831944766) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a2e0c5310b81 0x93c146486d8656 0x3bc0bd827a90df 0x21ce2da85fe90e3) (w 0x50243ac3dd0839 0xfea43bc1f703f2 0x17fa43cc5d90afe 0x75c09e487b8afe)) (q (w 0x24e1ca809290fb 0x1b3243fc4c1085d 0x220635386cd8e76 0x522441c7310e5d) (w 0x14620a4c3950722 0x153c2fe48858b26 0x22262c68616910f 0x50c0a582b10279))) (q (q (w 0x22362c3841c9117 0x223e2f7858d0821 0xff2448c5c30bdd 0x1cec39c489387ba) (w 0x17742ff872d112b 0x1c5a44bc5b5095e 0x22662cf87390e76 0x1a5244dc0ed0821)) (q (w 0x1c0c37d489d8e62 0x1f6c22387de8df7 0x22862e185f2913f 0x192e32587110b11) (w 0x1a12388c6210b55 0x1c3436948a38e3a 0x1cc436148a58df2 0x22a644e8682914f)))) (q (q (q (w 0x22ae320868304cd 0x17ea456c71d0d89 0x22c620d88af8afe 0x1a4a459c5c30be1) (w 0x188c45048b58e76 0x22e62e382bc916f 0x22ee3c480ed0f1d 0x1bcc45ec73b0e09)) (q (w 0x20040768834917f 0x230e39887069183 0x23162cf86450e41 0xd8c33d86e70d75) (w 0x66414748c78396 0x38412982749193 0xeac1d788b09197 0xebe0bb827a8757))) (q (q (w 0x19f60e5863f0cf9 0x22c634187310e31 0x66414848cd8b3e 0x234612b828c919f) (w 0x1fc2469c2d90be5 0x22ee45d80e501ce 0x1f5246ac49b0821 0x77a46bc2970536)) (q (w 0x1cc434148d983de 0x1f2c40e801a91b7 0x237614d87e2903b 0x77a46fc2d904e9) (w 0x22d439c48e185e6 0x238e2ca8414916b 0x6f2472c6210b59 0x17da473c16502ce))))) (q (q (q (q (w 0x1c7438d48e98a76 0x23b62ce869711d7 0xffc477c8a70e31 0x1cec37948f18b3e) (w 0x23d62ca828e91e7 0xffa47bc5c508e5 0x19ec0e548f98b0e 0x15e445e87388cf7)) (q (w 0x125446947398c02 0xfc40998472917b 0x23ee477859a91a7 0x23f60b38169051d) (w 0x6a46fc24f11bd 0x23fe4128109020a 0x1772480c71d0e65 0xc7c209490388ea))) (q (q (w 0xe241c684f0920b 0xa7c14c876a920f 0x227644e872e9213 0x242e34187310cd9) (w 0x1a5a486c0e3025d 0x165a487c66f0e3a 0x192439b45cd8b9a 0x5b40d649118bba)) (q (w 0x1b4638e86d09227 0x245e20d89158e7e 0x1872355c71d0d55 0x170c30b49198506) (w 0x247638a86369237 0x152a48fc0070cf2 0x248627884f503f6 0x152c0fa81fb0381)))) (q (q (q (w 0x249616b81de9247 0x2492337c71d0cdd 0xbb4439492585a2 0x1c48e86b6924f) (w 0xc7c490491d86c6 0x24ae12782769253 0x13ca496c1f509e5 0xb6c0ef492f8a86)) (q (w 0x87c050493185a6 0x18f631f863c9267 0x165a31fc2530191 0x1ba436a493584aa) (w 0x24de06e88de8dab 0x77a49cc0c70289 0x3bc46f493b84aa 0x249e2518926927b))) (q (q (w 0x24fe3b5890910dd 0x17724a0c5c50b2d 0x10a448c49438b6a 0x2462214c5ab0b5a) (w 0xc342d683410776 0x1454288842900c2 0x24662e581de8853 0x1aba4a2c53f0bb5)) (q (w 0x22b439949478dd2 0x17742bf83fc9293 0x190c32287330d92 0x1a322c6850d12) (w 0xff231bc6390c6e 0x1ccc2c386430d8a 0x18e632285dd04ca 0x190e29d816d09f1)))))) (q (q (q (q (q (w 0x1732342c2990b59 0x24ec14645cd87da 0x100a344c1670342 0x93c13946c58196) (w 0x252e15b85968d93 0x59c0ef868904aa 0x1924339494d8342 0x65e0cb81de8ce7)) (q (w 0x1a2a4a7c2e30bf9 0x247c0e546498c92 0x247e0c086c88d17 0x9924a8c2991255) (w 0x72a322c5810c8a 0x1adc1b146798cf2 0xb5416781de8d6f 0xfec2bf85dc92a7))) (q (q (w 0x255632086c30e5e 0x13ca385c70d0e15 0xbc03f49578a8e 0x256e0fb827492b3) (w 0x1ab24aec5e50b2d 0x2140a546ad8e1a 0x258614c86c892bf 0x13ca4b1c29910dd)) (q (w 0xc4c1ff49658a8a 0x17fa4b4c4f512cf 0x18c4003496b8b02 0x113c2d846318c66) (w 0x19c638686708c67 0x24624b6c0ff0841 0x170c30c49198a72 0x25c6186834092df)))) (q (q (q (w 0x13d24b9c3e70861 0xacc1704975863e 0x244434d497783fe 0x25e604480ac9223) (w 0x1cbc13285810bb9 0x105a320c6410d06 0x95c2cb4683863e 0xa7c2d8472f87d6)) (q (w 0xf4a4bec44912f7 0x25fe05380af0116 0x16c24c0c0730151 0x1cec33549838892) (w 0xaec15c8596930b 0x14fc16685da8573 0x261e221897a8577 0x106a4c4c0650249))) (q (q (w 0x87c053498b8da2 0x263e0428980931b 0x187a4c8c2b105bd 0x16c24c9c5cb05e6) (w 0x7dc17049958546 0x26660c28276932f 0x1e024cdc29f0b59 0x10a6288899b0852)) (q (w 0x266e27a839309e5 0x14443c0844b12f5 0x112c4ca499d909e 0x26861d984d8933f) (w 0x1d5a4d1c53b0ae9 0xf427981f50156 0xc84018803703be 0xecc1df89211326))))) (q (q (q (q (w 0x110c1a083650776 0xa7c0d089830b62 0x1444030830d02ce 0x188442485150a26) (w 0x1dd4214899d0c4a 0xd06214899d0c4a 0x17fa214c3e70825 0x2676257898385da)) (q (w 0x180e280857d0c05 0x269600b80130225 0x269e20f85830a01 0x1cfa4d4c54f0bf5) (w 0x74417b49ab8e3a 0x139c28d49ad839a 0x44a4d8c521135f 0x77a4d9c00b0012))) (q (q (w 0xabc17049b58ac2 0x26e625c842e936f 0x26ee1f684b5085d 0x26f608783ef0865) (w 0x16b24dfc4af10d1 0x229420f49c18a42 0x1cc437a49c38a12 0x17c030828e8deb)) (q (w 0x271e1de8568938b 0x141a4e4c1f90295 0x139c28c49cb8b06 0xa3410e81a6939b) (w 0x15e24e7c59511ea 0x14c09649d18e0a 0x4bc017827693a7 0x15f428049d581d2)))) (q (q (q (w 0x26ae4d586f693af 0x1b0a37cc70d0df1 0x23f237ac5070dea 0x120c26d470d821a) (w 0x261437949d9896a 0x85408481a68de7 0x2616145828d02ce 0x147a4edc4ed0825)) (q (w 0x144414749dd8646 0xb409449df8866 0x11d420b49e1825a 0x279629085b093c7) (w 0x9dc13a82af132d 0x279e22589e4932f 0x177438dc9010e35 0x27a62da89018b36))) (q (q (w 0x10844f5c6cd0e2d 0xe724f6c32b0b36 0x27ac20e49ef8626 0x27ce1ee89f18b36) (w 0x25ca4fac89910e5 0x23bc1fe49f78872 0x14ec27b48ef8b36 0x27ee379850893f3)) (q (w 0x23624fec4410259 0x15428d48d9842e 0x1abe46286ae93ff 0x104a462c9eb0b35) (w 0x139c28f4a0181da 0x281625789f29407 0x9da503c59304e5 0xe342704a098b26))))))) (q (q (q (q (q (q (w 0x18f631e80069417 0x13da506c4bb0869 0x281441e4a0f83ea 0xa3a502c0ff021a) (w 0xcac2844a11834a 0x285615782f69427 0x238244bc2ed112d 0x88414548e185ea)) (q (w 0x170c17a8619142f 0x21bc10e828e9433 0x1c5c2cd4a1b849e 0x21bc50d8a14943b) (w 0x1b0e46186c2942b 0x10c2461c95b04ed 0xb8c148495b8976 0x15d2510c189143f))) (q (q (w 0x3a44cc4a238a9e 0x1a6e34e869a944b 0x17d2513c8e110dd 0x28ae29d8a298b66) (w 0x12bc4ce89150839 0x285413a49158b6a 0x28644924a15849e 0x1640534a2d849e)) (q (w 0x1741454a2f80a6 0x28ce4d586009463 0x28d6195854f0a12 0x104237bc71d0ded) (w 0x128c26d471d891a 0x28e60188412946f 0x262e39f84af1315 0x267251dc4e90bdd)))) (q (q (q (w 0x162c27b4a3d8b6a 0x29062578872947f 0x24ca049c0370125 0x14e42e7493380b2) (w 0x159e29a85668b9f 0xd0a19fc30d067d 0xc3c1f94343861a 0xc86185832087e7)) (q (w 0xd120d3c167034d 0x14d42b44345861a 0x152e299854a8ad3 0x25da0c3c165030d) (w 0x59446c49778bd2 0x271e29a89c691b3 0x6422a0c52b0a81 0x57c0c9419182be))) (q (q (w 0x9360b0824c8327 0xcd218cc3030631 0x14b42ae4335860a 0x139629784e48abb) (w 0x5d20b9c15d02e5 0x1f4c47f417582ba 0x248e299892291ff 0x1a1d5c4ab0755)) (q (w 0x18d4003463b8c76 0xa63238028800f 0x72a31ac6750395 0x19fc10941cb8cee) (w 0x936340824c8427 0xab2323c68d0559 0x1acc1b142ad8d1e 0x19de35a83628ceb))))) (q (q (q (q (w 0xd8a33fc6b906c5 0x1af41b146818d76 0xec635f83b086c7 0x1182346c6d908c1) (w 0x1b74230468f8db6 0x1ace37684e488c3 0x139235ac6f109c9 0x1bac27246b98dde)) (q (w 0x1626389858889cb 0x170235dc72b0b81 0x1cec32345c18e4a 0xec639d83b08c8f) (w 0x1a3a346c73b0d19 0x1cc42c4468f8e62 0x118637484608b13 0x84a014c69d0051))) (q (q (w 0x1a7415642138d3a 0x19863938660855b 0x19d231ac7270c69 0x1c9c27246758e4e) (w 0x170639385c089cb 0x1a32cc7290cb1 0x1ca40e540078e52 0x19de39486768397)) (q (w 0x199232dc7150cb5 0x1c5435046658e2a 0x1a8638a86b28d3b 0x19fa32ec7030cb9) (w 0x1b9c329467f8e06 0x18ee373863a8ca7 0x19a2340c6e70d01 0x1a4432a46698d22)))) (q (q (q (w 0x1a4640c801a8cab 0x6a1b6c36d0035 0xc2c00d430f861e 0x1ace3d5801a8617) (w 0x6a35ec8170035 0xc3400d43018602 0xc46188801a861b 0x6a1b3c3670035)) (q (w 0x1f6400d437386e6 0x1b66402801a8d7f 0x6a36dc8210035 0x202400d46dd904a) (w 0x1ba6408801a8dcf 0x6a375c76f0035 0x1fbc00d46ed901a 0x1bc63a8801a8ddf))) (q (q (w 0xdda00dc78d0035 0x1ebc1bb40198032 0x3e00783768e07 0x1c0a00ac01506ed) (w 0x1f1c34843778f8e 0x1ace0ad86b28d23 0xc0235ec7c50d79 0x5ac18843018f5a)) (q (w 0x1ad60b186b48623 0x139235cc1630d71 0x58c35044e582c6 0x1afe3d186be8d43) (w 0x1b6a36cc7b30db1 0x1f4c36e46db8f9e 0x1b9e3db86e68dbb 0x1baa374c7bf0dd1)))))) (q (q (q (q (q (w 0x1eec37646eb8ece 0x1bbe3d386ee8ddb 0x6a378c74b0de1 0x1a24148401b8f0a) (w 0x1c0e008887c8d13 0x1a2a389c2c90f39 0x5c438ac24b0492 0x2072392c26904ca)) (q (w 0x217400780150032 0x424082830a8e4f 0x424082881c8e53 0x1cc60cd851a8e57) (w 0x1cee25b84bd0029 0x9023a5c1ff0be5 0x22c41324241842e 0x94c13b47518b3a))) (q (q (w 0x1e36470828c8edf 0x1eae06d80eb0d7d 0x18da3d7c32b0fed 0x107421083e5065a) (w 0x12b425386808fb3 0x20162a787f68fdf 0x93c404c17b04ed 0x20461648788901b)) (q (w 0x205e47a8199061d 0x226c40cc3eb0615 0x41435f4821882e 0x41437748258212) (w 0x28bc147487d8212 0x85c11180a6945f 0x291601c82729487 0x24761f083df1239)))) (q (q (q (w 0x992523c6730365 0x23e646d88a711f2 0x1a2a31cc6450c71 0x186a322c18d031e) (w 0x15342ba468b8b86 0x292e2c684329493 0x29362a684a30c2d 0x15d2527c5b30be5)) (q (w 0x6b2528c52b0a5a 0xc42529c15f02ba 0x1bf42a04a558082 0xf7c1fe46fd8d02) (w 0x1694338871e94af 0x296e06583fe94b3 0x17ca52ec4a30bfd 0x2140584a5f872e))) (q (q (w 0x3c00a86dc94c3 0x14ec2b94a6390ca 0x299e2a7850094cb 0x14ac29885db10bd) (w 0x29ae2dc85dc94d3 0x29b6104820b0bf9 0x29be183830307f5 0x826104820b0c01)) (q (w 0x6ba538c24f04f1 0x29aa539c15f02ba 0x12c2834a6b8586 0x163c2f94a758092) (w 0x14b42fd4a7784f2 0x16f42ff4a798a62 0xf9c20a4a7b85ce 0x29fe01e830a94fb))))) (q (q (q (q (w 0x17fa540c62f0c35 0x59453f4a8385c6 0xc8c251843494ff 0x2a1e2de85fc950b) (w 0x2a262d086f90e3d 0x21e2545c1890525 0x10da546c37b06fe 0x1772547c61f0512)) (q (w 0x8cc33d4a918b6e 0x543734a93845a 0x2a5641e8019001e 0x187a487c90f0361) (w 0xf7c1fd4a978b16 0x2a6e2e385f49533 0x17ea54ec8950bfd 0x62c0d84a9f8a9a))) (q (q (w 0x219400c8a628317 0x2a8631088b294c7 0x6a551c3bd0c3d 0xc32552c0f301ea) (w 0x3845524aa781c2 0x5a44a08376954b 0x9d2554c311061a 0x8942b34a45948a)) (q (w 0x2ab6345891b1557 0x173a52fca5f1541 0xfbc1874aaf88ce 0x2ace2da85fa9563) (w 0x9d255ac08b0295 0x15a255bc0f312a6 0xe842804ab9876e 0xc0c1a74abb874a)))) (q (q (q (w 0x14ec2f04abd860a 0x2b0625f842e957f 0x2402561c7190b3d 0xd0428c4ac58afe) (w 0x176a1a0c5f90a2e 0xef41a14ac78592 0x4f2565c50d1593 0xadc2e74acd8186)) (q (w 0x3141f94acf8c0e 0x2b4e22185ae95a3 0x2b4057802b0129 0x2b5e07f829095ab) (w 0x16ba56cc0e504e9 0x18942d74adb8c4e 0x23be1ee88ee95bb 0x106a56fc3f30b2d))) (q (q (w 0x112c56d4ae18946 0x2b96246841695c7 0xd0a573c7430c01 0x10cc25c8ae980aa) (w 0x14ec27c4aeb8862 0x27fe02989fe95db 0x4aa577c44b15b9 0x1072578c28f00a6)) (q (w 0x4342184af38afe 0x2bde039812e95eb 0x10ca57cc6cd10d9 0x27e257dc10d11ea) (w 0xeec1a14afd8626 0xfbc219843115ff 0x154419385009603 0x2c162a786009607)))))))) (q (q (q (q (q (q (q (w 0x4ba55fc2bf157d 0x231a583c12900a2 0x17fc1d485570b7a 0x1b3444a841b0c02) (w 0x2c2e27784149613 0xffc1aa80cb1311 0x35c07186be961b 0x153c36a8ae6961f)) (q (w 0x1cc0924ae790da 0x139c2784b1181c6 0x89450b4b138a42 0x2c561f38432942f) (w 0x26c258bc0dd0d7d 0x28c44b14b19834a 0xf042b34a31849e 0x2c7602e81a69637))) (q (q (w 0xc941d5c3ab0761 0xec644a86cd0aaa 0x103a452c8a50a01 0x285c48c4b1f8626) (w 0x2c86470861d0c36 0x269a591c0ef1331 0x69a4d3c6cd11e6 0x12342fb4b25842a)) (q (w 0x2ca64d585fc964f 0x247a595c5210d09 0x12bc51a491f85aa 0x44458a4a3585da) (w 0x2c5e0778b16965b 0x2cbe2da88990bf9 0x117622c845d07f9 0x1042598c4e70b2d)))) (q (q (q (w 0xd0a599c40f0076 0x1dc4864b3589ce 0x226e223889a966f 0x107a55ec3c91579) (w 0x2cee07f8b39918a 0x1c6259ec307060a 0x268259fc5a30b12 0x23c44549a18972)) (q (w 0x23c606588f0811f 0xc025a0c4bd0c39 0xd425a1c019001e 0x2cfa5a2c303060a) (w 0x7ec0c34b3f8b6a 0x2d262af851e968f 0x17d2357c6af1689 0x196c0b94b458936))) (q (q (w 0x2d362e188bc9697 0x49a5a7ca890a01 0xae071814b0056 0x10ca5a8c3cf09bd) (w 0x1a2a5a9c4310776 0xe442094b558c42 0x15342804b578822 0x26a44d5850096b3)) (q (w 0x16d418483050a9e 0x2d6e29085aa9357 0x10c25aec48b082d 0x10d25afc42f00be) (w 0x28cc28043398672 0x2d8e19084f496c3 0x16aa5b2c05d0865 0x223c5728b6789d2))))) (q (q (q (q (w 0x26ae25789aa96d3 0x2dae30b8aab0c35 0x10f45b6c0e711a9 0x23c40934b6f87ce) (w 0x222a478c303060e 0x16345af4b718116 0x282e50585f696e7 0x2d0a5bac3eb0821)) (q (w 0xce25a1c815002a 0x2dde25c83398216 0x13d25bcc2010a95 0x12d447b4b7b89ce) (w 0x2df625e8b4291ef 0x201a5bfc0650d5d 0x17242394b818836 0xc1c59f4b83896e))) (q (q (w 0x16342f74b3f8612 0xe241c6840f170b 0x25161658944970f 0x2d7a5c4c1ff0a95) (w 0x36c1804b8b87da 0x2e3e11c8578971b 0x2e325c8c2c904c5 0xd0c2174b8d81d6)) (q (w 0x2e560c481b09727 0x1e2a5cbc3ed0861 0x2e6e2098b9981ce 0x23c44014b9d87ce) (w 0x25ec40d810d173a 0x2e7e12b828e91e3 0x25ec40d8b7f11e1 0x13d45a384f091e3)))) (q (q (q (w 0x2dfc40d4ba18b22 0x3fc0934ba3853e 0x1b341ff841f0196 0x167c38c8717114e) (w 0x2e961818307060a 0x2e8c5d28b9b1005 0x23c4403829f1036 0x207c38985e09737)) (q (w 0x202c23a848d091e 0x105c2cf87191106 0x2e8427880eb0a76 0x2e944018b9b0b22) (w 0xa6c3f6881b1746 0x23c44038297053e 0x2e6c59e812c9737 0x23c65bf88f1100e))) (q (q (w 0x5fc59ec19b0379 0x23c42d8881a9747 0x2b8c40548f19736 0x2bc60848af09737) (w 0x26ac4118add1015 0x4b24d5cb9b103e 0xeec1a18ba580aa 0x2e9e08684330862)) (q (w 0x128c411854f16c1 0xa3421a82e30c1a 0x2e9c4e78595138a 0x203c4d58807021a) (w 0xc1429389e50b5e 0x23c647883090f5a 0x1944538a5b0255 0xc1c2d086af0e32)))))) (q (q (q (q (q (w 0x206c5ce88030606 0x4b252dc10d11e2 0x2d8640d86af00ca 0x296c4038b3b11e2) (w 0x23c440d8307060a 0x43459c880691e3 0x296e183830501fe 0xb8c59dc23905fd)) (q (w 0x17d429d857a973b 0x1945cc81269753 0x23c414f881b0d5e 0x32c5bf81269757) (w 0x168438c88a707fe 0xc0c1838bab1006 0x2dfe478829f1036 0x2eae18383051671))) (q (q (w 0xa7c40d8a5b16fd 0x112c40548f191e2 0x106a5d6c81b16ff 0x2ec620f8baf82aa) (w 0xc142cf87170d9a 0x202c2208807060e 0x32c0924bb391e2 0x2ede257841a976b)) (q (w 0x2ed41ff4bb9900e 0x111c4054bbb914e 0x23c45d98bac977b 0x2eb631085ae91e3) (w 0x103a5d9c4490b5d 0x188c4484bbf891a 0xa3a5e1c48d1783 0x3b413b4bc58336)))) (q (q (q (w 0x14c02a8afa978f 0x2f2e1b484c49793 0x26725e6c31f0e51 0x2e640944bcf912a) (w 0x251c55e84e09733 0x166c40584750e42 0x206c31482c913d2 0x2e6414b829f0fda)) (q (w 0x2e665de85f90ba2 0x2e644118aef1015 0x13625b0cbbd16c2 0x49c5c6840d0e76) (w 0x1c842238947157a 0x1abc2d180651016 0x208c5b0829f1036 0x23c418d88151732))) (q (q (w 0x2af625184d8881b 0x2df25b0c5b5179d 0x224430d8393096e 0x2df624685c30c46) (w 0xc143c58b6f1771 0x207c38b86cd060e 0x23845be4b8d881a 0x188c45b889103fe)) (q (w 0x1eb42468b8d1046 0x103440f88f1102a 0x2d0c25f8b8096fb 0x17bc25183c10726) (w 0xc1c182868b0c32 0x202a5c0c5c311e2 0x2e6a5bec5a316fa 0x207c5be881b053e))))) (q (q (q (q (w 0x23c43d68bcd081a 0x27944d5880e881b 0x274c4e749ab96fe 0x25ec2938ba711ea) (w 0x201c086844313ca 0x17d24d5c7ad1356 0x2eec38c49cf88ea 0xc1c35785a500ca)) (q (w 0x200c4d5881b0606 0x26ac40d8a5b081a 0x5f406c82768b4b 0x26ae54485068d5f) (w 0x299a5bec4bb0c2d 0xbfa533c309060a 0x98431a85890556 0x64c0d6816f04be))) (q (q (w 0xc2400288130f52 0x19cc34d829b0fae 0x1c6445383ff0e46 0xc0c14f881b0b46) (w 0x200c2d282970fda 0xaae3308307081a 0x70c2ab85410ae9 0x23cc1ac8a670556)) (q (w 0x168c38f870b0e2e 0x1f5c11c829f1036 0x2382155c5a50536 0x188c45b8b8105b6) (w 0x1b8437d82ab1046 0x1eb440f847d0dbe 0x1b341af8359102a 0x1e2c1fd84750e2e)))) (q (q (q (w 0x202c2d18719114e 0xc1c181829f1036 0xaae20688030b4a 0x13641f683891685) (w 0x283425d895b1342 0x2eaa1acc8f10882 0x208c1ac880702a6 0x1c6445383fb08ea)) (q (w 0x200c52d83070606 0x1c8c34d82ff081a 0xa7c40d880b0b46 0xa5c3f682ab0592) (w 0x19940c943598b4a 0x251433c81ad06bf 0xbac1738a6704be 0xbfc1ac8b3f0b6a))) (q (q (w 0x1440987a90472 0x19cc34d829b0fae 0x1c5c47988830e46 0x168c38c88a707fe) (w 0x200c181829f1036 0xaac1648307081a 0x162d282970fda 0x322155c1f9030d)) (q (w 0x1db2099c3f10266 0x5f44954005800a 0x6436c4359852a 0xfc64178015001e) (w 0x103606c80e90db1 0x10d4218833d1561 0x124c04581428b4b 0x5f412882728cc3))))))) (q (q (q (q (q (q (w 0x1db61ee8b388df7 0x1e2e1c2845906c5 0x61a409c4450b55 0x83c0c84815807a) (w 0x1cc240fc5010a0e 0x24c454d48f189ce 0x33c31e49a183be 0x643754a5b819a)) (q (w 0x299e3bd800f002a 0x2a6e1f580e10c7d 0x23de24083ed11ed 0x77a558c8e112dd) (w 0x17cc2f781ff055e 0x1c5638a82649673 0x10d2560c3ed1581 0x13da59fc10d0882))) (q (q (w 0x148c4784b438a8e 0x89c1e2856691e3 0x7340eb82de96ff 0x141c3798a529703) (w 0x14843de832b0472 0x2e42379c16302be 0x4a25c6c15d02c2 0x32c3dc844b053e)) (q (w 0x43451a87b49723 0x45c4f287bd02be 0x28d631287d10232 0x1ee25ccc10d0f69) (w 0x28d614f812f146a 0x28d45cdc44b0f71 0x21ea51ac0cb1722 0xbb4462841d1132)))) (q (q (q (w 0xc8c21048c5895e 0x41451286b29723 0x1d94512c24f0212 0x2e9e14c8a1b0532) (w 0x249413a80e50ec9 0x93c0ad87c3174e 0x7020adc7830532 0x141a3c1c02d0a4e)) (q (w 0x1f0e0b1815f0656 0x1d9414c8aef0f71 0x1be43a08a3c974f 0x58c0af854f0a06) (w 0x1d044a789629757 0x140c3da86f9021a 0x14843de854f1756 0x1d940b1815f133e))) (q (q (w 0x1f345d387d10b6a 0x1124500415b82b6 0x56e0ad87b882bf 0x20223e8c10d0865) (w 0x444464480981ea 0x280611c8a52929f 0x2e9e2ce87230ce6 0x1f2414a8bab8f42)) (q (w 0x12ec59f4bb982b6 0x3a40cc86b29777 0x28941ac86af051e 0x2eac3b28bb9049e) (w 0x1aca0adc15b0f92 0x1072512c109020a 0x128c4f84bab8946 0x6844e649f18c3e))))) (q (q (q (q (w 0x22be457841c939b 0x1f0a5dccbc90259 0x149c2d647c39512 0x2f360c08964977b) (w 0x140a5e7c2bf0be9 0x149c2d84a339466 0x2f4e1c9832097a3 0x16b25eac43f15b9)) (q (w 0xef44b84bd78c4a 0x1c40924bd98a32 0x236c5c64bdb8212 0x1cc25c6c15b0f4a) (w 0x2e345614bdd97b2 0x2e3612a828a9587 0x2f7e29386f30f41 0x1f225f0c32311e1))) (q (q (w 0x16c25cdcac31736 0x1f2414f8b9b17be 0xa742d84ac39586 0x2b0e56187649737) (w 0x22c62cf88b104cd 0x12ac5efc2ed0c01 0x1b7c2e086750aaa 0xffc22d838108fa)) (q (w 0x1f043d481c707fa 0x58c0b0864b112a 0x2f620b1cac307ba 0x66c47884e70a46) (w 0xa6c5ed87c30f7a 0x1c8c3398a010f42 0x10640b180cb0b3e 0x58445841638eca)))) (q (q (q (w 0x71e0ad87a502ba 0x1f2450e81630f91 0x2ef20b1c7c911f6 0xa7c3b245c1853a) (w 0x1bcc0b185ad0f53 0x1bce0b185c10f42 0x5841338a350ec9 0x1ef60ad87a502ba)) (q (w 0x58c37986270f71 0x2b8a0b1cac30f9a 0x12542f946f3853e 0x1f0e31388128f83) (w 0x58c3d8897d0ec9 0x22ac33647cd8a4e 0x1f343d0823914a6 0x112414f85af146a))) (q (q (w 0x56c3d2815d02c2 0x19b63b281630f62 0x13823e6c8cd04c5 0x1dc51248ab876a) (w 0x71c065812f0252 0x1ec4223866d0f92 0x2e9c3d0829b02c6 0x1ee43b2866d0f92)) (q (w 0x19b62dd858882c7 0x1ec61dd819b0685 0x2802458c29d0b59 0x1e82338c6870ce2) (w 0x1ee2343c6711736 0x58c3da8687087e 0x1ef433887a10a4e 0x1ed43d48ad28ce3)))))) (q (q (q (q (q (w 0x19c63b2867102c6 0xc82343c1631731 0x11043dc47a9807a 0x1ef62488a0a8f73) (w 0x1d92466c29b0249 0x1ee60b187b50f72 0xa3a500c48f0821 0x26f412b84310f62)) (q (w 0x2f2403b86b307de 0x1ed4343829b0256 0x32c3b287b902c6 0x58e33887c9038e) (w 0x1ee43b28687024d 0x32c3398a7300ca 0x1674391864904ce 0x19c43e481630f42))) (q (q (w 0x5740ad87a502c2 0x57618486b882b7 0x1ad20b0c3090d41 0xc2427241638612) (w 0xc261cd8b78838f 0x1032272c2991461 0xa54406440d81da 0x1a1e1c58b868ce3)) (q (w 0x1aba350c52b0f15 0xa6c5ed46af8542 0x1ad60088b008d67 0x1c0a35cc5c314bd) (w 0x3b4410470386de 0x1bf629586fc8ecb 0x20a1d8c4ab0761 0x912040c0810012)))) (q (q (q (w 0xf5a041c243039a 0x1aba121c3d906ca 0x188435c424584a6 0xf6623c8a8c87af) (w 0x51a1d8c3cb0761 0x2c2a357c391072a 0x17cc2fb8a770b1a 0x1ae607982d90936)) (q (w 0x17da3c5c6231235 0xa642d747a18726 0x1ec619585008f4b 0x1e323dac5c30b2d) (w 0x1ee614d810d0e1a 0x6f23e4c2a115b1 0x3f2406c0710332 0x107a410c0110012))) (q (q (w 0x3d45534a0b8656 0x28c61f68436944b 0x56c318864f01a1 0x294e0f18174946b) (w 0xfa52fc0e915ed 0x18142cb4a738612 0x26d629a89b494ef 0x22ac26d4a8d8a3e)) (q (w 0x2a9e310891a9157 0xff420183171239 0x2b0e0ad85d70a7a 0x10da569c4950be9) (w 0x83c2bc4ad98976 0x10e45df4ae3840e 0x14402a843495ef 0x16ec25285fa9603))))) (q (q (q (q (w 0x129425588c69617 0xf3c0074b7982b6 0x164420a4b8787a2 0x1c960ad87249733) (w 0x18c2322c15b0c89 0x56c003463182b6 0x24760ad891c800f 0x18da31ec15b0c79)) (q (w 0x56c31d463782b6 0x19ee0ad867a8c77 0x19e233ec15b0cf9 0x56c31a467982b6) (w 0x72e0ad81ca8c6b 0x231a3ecc15b0fb1 0x56c54948c782b6 0x2c260ad8b089527))) (q (q (w 0x296a38ac15b0e29 0x118c261415b82b6 0x2e9e2938b9a94b7 0x2ef606b80e31039) (w 0x10725edc32f0a0d 0x22141474be38206 0x66c291851897cb 0x18ec32f4be789ce)) (q (w 0x4b25f5c17317d3 0x19940c84bed80f2 0x1c40964bef8cf2 0x2cdc395881d17e3) (w 0x3c00a86ec97e7 0xd8a5fac8490032 0x12f45334bf78c7a 0xfbc087843097f3)))) (q (q (q (w 0x1e861c887a097f7 0x52a5fec58f0bdd 0x65a5ffc20103fe 0xa5c50d419782ce) (w 0x42c58081269803 0x25ce08689729807 0x11ee33a86df08f5 0x98c132802317d5)) (q (w 0x30160c184f897d7 0x15542fd83a30ae5 0x1c7c3858717112a 0x3026192841a980f) (w 0x56c0b14c0b8956 0xb72606c32b065a 0x1b22607c1cd03ae 0xcf428d4c11852a))) (q (q (w 0x2d451a4c13833a 0x1e340ca893a982b 0xa5c4cc493b8522 0x238430f4c1781d2) (w 0xe5c1c684d89833 0x307618a8bf69837 0x147a404c2951011 0x1ea42794c1f8336)) (q (w 0x14dc299836b09e2 0x308602a89708f53 0x14d428c80610a2d 0x3943cc4c238a6e) (w 0x309e0b086b6984b 0x13c2614c10d051d 0x2ec0974c2b8a52 0x4243484c2d825a))))))))) (q (q (q (q (q (q (q (q (w 0x16d44434c2f820a 0x296652c81b29863 0x30ce29a85390c31 0xa3261ac53f118d) (w 0x4ba58ec28b163a 0xcac1a74c3781d6 0xa4c191896c9873 0xec190496d8a3e)) (q (w 0x14cc29c85ee9877 0x13cc40a84f0987b 0x14dc29981d3102b 0x31061f28588987f) (w 0x2342621c0e30249 0x25c2622c691185e 0x305c6174c478212 0x36407486909893))) (q (q (w 0x17602e89d29897 0x4b24e9c2ed05fd 0x2b4c3cc4c4d821a 0x314621f8970989f) (w 0x2cca57bc3e715ed 0x10c2629c48d07ce 0x14d460f4c5591ea 0x15f43d84c1f8a6e)) (q (w 0x12ec3144c57910e 0x14e425d861e98b3 0x14e45be4c5b8a6a 0x22a417f4b7d8a6a) (w 0x9dc07282e09153 0x92c3224c5d84e6 0x6a411f4c5f8492 0x16dc23b85d898c3)))) (q (q (q (w 0x14e4171861898c7 0x23d421b4c658a6a 0x10cc574812698cf 0x31a632281ac95d3) (w 0x2d9256bc2e315ad 0xcac41e4b6580c2 0x154c4634c6b8882 0x30fe14e8c3e98db)) (q (w 0x12543cc46858d0a 0x31c62da85da98df 0x2122342c6850b59 0x30fa639c6850c4e) (w 0x18944244c3f8532 0x11143154c758d0a 0x31d43d48c730d0a 0x1ec2342cc3f0b62))) (q (q (w 0x131c2f747a9917e 0x245e48b89a8917f 0x30fe4248aef0ef5 0x1cfc2c186f70f61) (w 0xcac2a789a9122e 0x214c639c4af122f 0x2f243484c758b6a 0x43435a812d13c2)) (q (w 0x1dec22586850a42 0x31d441e4c779092 0x112c56d886118ee 0x30fc43288490ef6) (w 0x1dea342c6850a42 0xbfa342c685053e 0xd0a45acc31116a 0xbb445a4adb80b6))))) (q (q (q (q (w 0x31d601c8186987f 0x141a63bc24904c5 0xb9c5434c798c8a 0x14e416c8ad298f7) (w 0x11744634c7d8a66 0x30ce5ce8c3298ff 0x30f2640c62318c9 0xa544374c3d891a)) (q (w 0x2df63118b7c9907 0x26a2642c05f12e1 0x8dc17f4c878b6a 0x14e431186169913) (w 0xe142b94c8b8a6a 0x323e11888c6991b 0x324629b853309ed 0xd62649cc1f10a5))) (q (q (w 0xdf42bd4c958196 0x17641be8572992f 0x1c2c38c88830a7a 0xe9c1a74c998e3e) (w 0xb9c33d4c9b8746 0x275c4434c9d85d6 0x31f663e879893af 0x20f408682f710dd)) (q (w 0x31f663e8860993f 0x1dec0cc8c4b06b1 0x16745b087169897 0x1a1442e8c7d16c3) (w 0x7740ec8297193e 0x1dea63ec5f90ef6 0x2c043484c25984a 0x2c063bd812d13c2)))) (q (q (q (w 0x35c47782dd139d 0x77429c81d30196 0x1dec342885d0a66 0xe401d8c90993f) (w 0x111c1908c909943 0x313a1b5c77b06d6 0x8e417682ff057e 0x14cc29c829b0fca)) (q (w 0x1c8c34d877b189f 0x1a1442e88490b3a 0x61c1b54c9190c2 0x221a1b5c1d30352) (w 0x14242be8189143e 0x1dec2a78c6b0f62 0x6c46508988943f 0x6243f2823906d6))) (q (q (w 0x287c429851f183e 0x14dc1b8853512e2 0x23cc39186730ef6 0x31f42ce8717112a) (w 0x328620c868510ba 0x1a4406d8c9f105d 0x1dec65089e10252 0x148c611469198fa)) (q (w 0x287c1b588530fca 0x167438b889511e6 0x24342885d18fa 0x4b4036875a86d7) (w 0xdae3bd869106d6 0x3ac20b8031025d 0x30bc417848d088e 0x1dec648836b140a)))))) (q (q (q (q (q (w 0x2124430868510ba 0x1c8c34d8c4e86d7 0x1dec342885d0b3a 0x2f2417b8c448d23) (w 0x764348812d13c2 0x43422085f903ba 0x21841b5883d0ef6 0x1b409341d99092)) (q (w 0x1a145b0885c86d7 0x18a426d469183b2 0x1a4441e8441124e 0x1c5c44a85f90ef6) (w 0xb244a184750ba2 0x1fec2ce87191106 0x1a1442e884918fa 0x3c434141d983b2))) (q (q (w 0xc8c6358c928d23 0x6242844a058ef6 0x22fc3c54a1f8522 0x14cc29a85390c46) (w 0x308e11c81b0917f 0x31163f2818900ca 0xa5c14781251896 0x2a32625c24f0ef6)) (q (w 0x27c44b888530512 0x312c07f81091416 0x14d429c81d3184a 0x14dc1b881dd0f8e) (w 0x19cc1ee841910ca 0x168438b86cd0e46 0x21743bd8447105e 0x311414743718d0a)))) (q (q (q (w 0xa5c624877b0256 0x30942ce87230ce6 0x1dec127868510ba 0x21241b88c2506b2) (w 0x2e7430f437183b2 0x30cc29a8539099a 0x2ebc3b6453790ca 0x217429b87e5140a)) (q (w 0x111c41783dd0d0a 0x22fc43082c90ef6 0x1c8c38b869b0d9a 0x1fec0ec88650b42) (w 0x2124342885d06e2 0xafc63785f68a6f 0xcac42945338a66 0x14cc59d87e5183e))) (q (q (w 0x1a6c366841b0646 0xf742d087230e2e 0x322c61e84a3105e 0x1a1442e86231902) (w 0xb8c0a989f08a67 0x1a6c29a853905fe 0x21741ee859d0e46 0x31c208476d8d0a)) (q (w 0x13240738145027a 0x3194417861f0f32 0x8e417f876d05c6 0xdd40ee85350a72) (w 0x1c8c34d82c90ef6 0xdd6342885d0b3a 0x2cdc6178bed0eb5 0x1f943cc877b0536))))) (q (q (q (q (w 0x14cc43082df06ea 0x21243fd81dd03a6 0x14dc1b881d910ca 0x4345fd8b0083a7) (w 0x12ec3bd8441052e 0xdc647682fe83bb 0xb24342885d0472 0x2fec14d8b0086eb)) (q (w 0xdd43f284bb021a 0x1dec22081dd0ff6 0x2df44308c5b05c6 0x76443281d3107a) (w 0x15f428141d39092 0x7762a789a903b3 0x2a321bac0771885 0x84428145339722))) (q (q (w 0x91c5454535841a 0x100a29bc263035a 0x33c31b4539862e 0xeb41d185788d0b) (w 0x106c0258c148eb7 0x1c5c36683dd13e6 0x1a2a3b6c0050b42 0x1b8423e477b8c46)) (q (w 0x16dc480467f8cfe 0x64a3ccc4770dc3 0x1f1e0d781b3040e 0x17ea3f2c04d035d) (w 0x176a3fdc5f50b66 0x70c0c9482f8b72 0x1f1c52981750362 0x18ec331865f107b)))) (q (q (q (w 0x294c0d84849800e 0x14c45634853835e 0x13fc300485d8a56 0xd861b0847c89ff) (w 0x25b2126c63b0499 0x188c5a64861834a 0x1dd43c087630efe 0x59c51348658ed6)) (q (w 0x74c14b824f051e 0x195c332883c917f 0x6ca4f8c6750d6e 0x840138a058472) (w 0x19a6334883c94a7 0x237a545c4b714cd 0x19a2580c0e5052e 0x71e0e381630cae))) (q (q (w 0x71c325845b13e1 0xa3a0e3c8490172 0xb0c4174669852e 0xc5c1928bf69093) (w 0x168457c871693e3 0xc940e34af987ba 0x19cc38b83dd062e 0x12c1c085a10e46)) (q (w 0x1b3420d8af90692 0x27cc1ee85a10e2e 0x229c1fe83ff000a 0x71e1ee85a10e32) (w 0x9d257cc23914a1 0x2df615f8b4d852e 0x1c2c57c4b9181ca 0x71c5cec5a10e3e))))))) (q (q (q (q (q (q (w 0xd7e1af8678838f 0x2c125d7cb010f3d 0x146a0eec1dd1442 0x2a0c1464a21834a) (w 0x8c0d94bed8b66 0xa5c3bf4c1f803e 0x1f1c17684fe984b 0x8b411986790cca)) (q (w 0x7c0118c1f035e 0x93c33442338096 0x30be11c8c1e89ff 0x168439186730eda) (w 0x14c4297864a8edb 0x1db63b681c69867 0x30f61d083a90ae5 0x1f1a621c2590ed9))) (q (q (w 0xb1c1344c458656 0x83c33c4c4982de 0x180413082c7035a 0x18ec54982ed05fe) (w 0x1406780cd0c6e 0x141198c149897 0x71c3fc8a7b0096 0x225439186731886)) (q (w 0x168438b86cd0836 0x9a2119c9f307ba 0x19e2621c16f03ca 0xd8a104cc430412) (w 0x18042ff83a90b76 0x5bc1a481b29887 0x82462182f10cf2 0x79c0d9420994f6)))) (q (q (q (w 0x19243398208989f 0xffc1c088950e46 0x18dc38c88a707fa 0x1b3420d804b0c7a) (w 0x27cc1ee85a10e2e 0x1c5c44a8a79000a 0xea433f42098b42 0x316e2ff86010b76)) (q (w 0x8264f981010411 0x19e433289a90f8d 0x160412481e5040e 0x99c13481b3035e) (w 0xffc10481710042 0x229c39186490ce6 0x1b3420d804b0e32 0x225453c89f307ba))) (q (q (w 0x18020f2c5a10e2e 0x29ec62542078aae 0x29e439186730d36 0x1b3420d804b112a) (w 0x27cc1ee85a10e2e 0x16ec32541e583ca 0xf7418a89f1181a 0x7941194209819a)) (q (w 0x8ce1a48c4483cb 0x2a4c4d4c2e905fd 0x192c124825b0cf2 0xcac4f8815d08b6) (w 0xf740b886370c76 0x31160258381000a 0x1400386630465 0xbf40d94c4b8096))))) (q (q (q (q (w 0x31141348c4b0042 0x1924339869b1892 0x229c1fe83ff0e46 0x1c5c366841b0e32) (w 0x31164f983dd0b42 0x11f436f83250ce9 0xcac61346df8702 0x1b7c2ea864b064a)) (q (w 0x40462246df8702 0x1c7c3858af913e6 0x192a0e3c1c70b42 0x141ee845b181a) (w 0x116c35d4c4584be 0x1aee131864b0582 0x19e21adc35b06c1 0x1ada117c235045e))) (q (q (w 0x31a211ac47908ee 0x31da1b0c2c70582 0xba433c4c4b858a 0x6ac1aa4c6585ca) (w 0x319423e82ff06fa 0x1b8c0b78261188a 0x6ae1fc800502b6 0x6b417f82e90325)) (q (w 0x1aec124825d1526 0x140ad83dd0356 0x1b8c1ad8c0d0656 0x1a6c38b800502b6) (w 0x251c39186490ce6 0x18ec31b859b0e42 0x12c06780070cc6 0x2e3a0d5c005016a)))) (q (q (q (w 0x29a41b183a10752 0x1744164879908f2 0x1c2c38c88830356 0x12c0ad859b0e3e) (w 0x2a4c17f41ab800a 0x192c4f88c650b7e 0x5bc12f82611866 0xf7460683150466)) (q (w 0x1c331863b0c6e 0x12c00280b5019e 0x1c5c1ee81ab07f6 0x229c39186730d36) (w 0x191a0d5c59b0e32 0x106a119c153029a 0x166c38b86cd0356 0x71c0f289f307ba))) (q (q (w 0xe0c2bd41ab8eda 0x17b427b41c786f6 0xc5419689f083cb 0x107c081815a86b7) (w 0xf7418a835b06c6 0x12b425383a1819a 0x11f62e28a628753 0x40c20f80470fc9)) (q (w 0x129c1b1815b008f 0xbfa2dfc3dd095a 0xe0433f45ed82ae 0xff41ff845d0c8f) (w 0x1aee11c875b15f2 0x1b8e33f8385192d 0xf7425383a907f6 0xd4155476d8eb6)))))) (q (q (q (q (q (w 0x1b8a3f2c4f70557 0x1aea371c75b08b2 0xf7411c8af90eda 0x1c6445381ab000a) (w 0x1c7c38587170d9a 0x40c20f46bb8b42 0x27c600283a88edb 0x30360b481670515)) (q (w 0xd8a622c24b0c79 0x1c9431e822d0eb6 0x92c13481711892 0x2a4c0c54c6984ca) (w 0x62e34088c700ce 0x62c1d183ad171d 0x994534824918d2 0x62e2e882c91892))) (q (q (w 0xd4a634c4ad06c5 0xe9c1d1841f0086 0x117423c818a98d7 0x1924339800507fa) (w 0x1c7c38588830e46 0xf742d08719114e 0x14ac1c185be8317 0x9742c083f90bbe)) (q (w 0x16fa2efc00504be 0x29a42dfc479000a 0x97c12e85df07f6 0x1b3444187230ce6) (w 0x1c6445385d10e2e 0x177e0c583dd0b42 0xf7461986cd13e1 0x62c2d087170bbe)))) (q (q (q (w 0x31a24f8c1ab0d76 0x31be0028c6982b6 0x31de196806706a1 0x1a6c63ec2390bd9) (w 0x16fc13085a10e46 0x177c61989f107f6 0x1c8c33981ab0316 0x229c35d87170d9a)) (q (w 0x62e1ee85a10e32 0x107c50583491079 0x2e631e80b90b7f 0xe0422e80050cfd) (w 0x1c6445383fd07fe 0x6ac25683dd0b42 0xcb43b645df973a 0x214c024841e8d77))) (q (q (w 0x197c196876d80ce 0x20f60008c6b0d02 0x1c2c57c82390dc5 0x214e00285a10e3e) (w 0x4144f8c1090db5 0x12b441e8bf698d7 0x199c2df4c81894e 0x1fbc41e80b50cbe)) (q (w 0x71c25380251902 0x1457c81c78472 0x1c5c36687230ce6 0x1c7c3858721128e) (w 0x1c64453885307f6 0x11a2dfc3dd0b42 0x2dc126892b02da 0x7243bc8c33052e))))) (q (q (q (q (w 0x72636680cb000a 0x177c0c585bf0355 0x16fe2b0878a849b 0x61a2efc01f06a9) (w 0x8e42bd48538a8a 0x77e0e981de9917 0x1a22494c1d31251 0x74c4a6468983a6)) (q (w 0x24c60e98930929b 0x24824a9c1d312a5 0x74c46c492183a6 0x23860e988e091b3) (w 0x28b2492c1d31249 0x74c5134a2d83a6 0x1e360e9878c944f 0x52007c1d3001d))) (q (q (w 0x74c00c401583a6 0x1cee0e9873a8033 0x2c8255bc1d3156d 0x74c59c4b2183a6) (w 0x2ac60e98ab09673 0x2e1a4d0c1d31341 0x74c3dc4b8783a6 0x30660e98c188f73)) (q (w 0x24ea0cbc1d3032d 0xdf42ef41d383a6 0x24ee2e8824c8bbf 0x1fe2105c20b0ab9) (w 0xe9c3b641c98392 0x193c32886750cba 0xc00080d10392 0x342001c6cd000a)))) (q (q (q (w 0xd8c32a8a0b016a 0x1bba068c025000a 0x93c5a641c9801e 0x19460c088e08abb) (w 0x140c581c70355 0x1c5c36687230ce6 0x1c7c3858721128e 0x168438c88a707f6)) (q (w 0x13f40ae41c787ba 0x2a4c0ba864b035a 0x31f416182cb0baa 0xe9c11a86810cb6) (w 0x28d460a80b7083e 0x1a6c002818b07ba 0x1c5c36687230ce6 0x11e40d584590b42))) (q (q (w 0x116423c8003185e 0x62c0d583dd038e 0x168438b87230ce6 0x29a41238b7c8007) (w 0xc3bc87f91866 0x1c5c49d818b07ba 0x32c2d087191106 0x2e436f841e8007)) (q (w 0xd8c32f86670202 0x20f425687ef1902 0x62c63e80050d9a 0x1c8c339869b0e2e) (w 0x11741ff8721128e 0xc1fe84790356 0x168438c88a707ba 0xc52983fe8173)))))))) (q (q (q (q (q (q (q (w 0x1c8c3398719114e 0xe05c83dd0b42 0x29a43cb82471721 0xc3bc87f91866) (w 0x1c5c49d818b07ba 0x9342d087191106 0x2e600c86da8007 0x3c00c80150dd1)) (q (w 0x6ae00187688317 0x71e00c80150391 0x7260b4816504ed 0x93600780190d7d) (w 0xfa27eca75103d 0xb242f045d5810a 0x19762c082628cab 0x197e14b82950355))) (q (q (w 0x2e236fc52316f5 0x19ea05cc00f002a 0x6aa3b6c2c1058e 0x207e47780cb06b2) (w 0x26640c088250f19 0xc3d187eb1256 0x197c12788ef0196 0x207c47780cb06b2)) (q (w 0x197632e85dc903f 0x207c53783a90fa9 0x1b341ee88a707f6 0x23bc2cd87190e2e) (w 0x2f843fb483d8006 0x18dc05a80d1083e 0x941ee86b70d76 0x29bc25684a7062a)))) (q (q (q (w 0xf7445383fb103e 0x166c38c87170d9a 0x29bc1d4883d11de 0x1c5c45386cd07f6) (w 0xf742cd88ef0e32 0x2ce42488a66804b 0x1e2c34585610abe 0x34631185c30ece)) (q (w 0x22821d4c54314cd 0x5f4608481f9262 0x22860be86de907b 0x247c5138b231049) (w 0xc3d181ab0f0e 0xa3a412c65f049e 0xeba49dc167134a 0xebe17a88e112a6))) (q (q (w 0x44c4a980c30289 0x320c1458199032a 0x294e127893b075e 0x5dc0db823d0e8d) (w 0xa3c145805111c2 0x37407786eb0332 0x106449d876314a6 0x11d4412865f049e)) (q (w 0xcac3744a53804a 0x66c20f895310e2 0xa2c07f8105032a 0x39412783af1906) (w 0x166c38b86cd0392 0x197c1ee80e50d66 0x19a60cc866894d3 0x364074801b0212))))) (q (q (q (q (w 0x20945298a6906b2 0x188c40f4825849e 0x294e412876a903f 0x107c19188f10f5d) (w 0x1d3a537c7d501fe 0xa6c537812500f2 0x1b3400183dd0faa 0x2094529859b0e2e)) (q (w 0x5e450781b694df 0xa4414788e10b26 0x1bbc189819900e2 0x35c07183ff10fa) (w 0x2c8e14d87a70196 0x166c38c88a714de 0x1f541ee878914a6 0x207a412c8250006))) (q (q (w 0x188c2e1861b05ea 0x29be17a8b3894a7 0x4244674b4d8c36 0x35c07186ec919f) (w 0x2df6478884496f7 0x311232bc65702e5 0x31bc1ff8265062e 0x12b41b183dd0d76)) (q (w 0x1b3423c82c9000a 0x192438c88a70e2e 0x209422c85a10e46 0x19340354b91804a) (w 0x33435d8355000e 0xdf41c083ff019e 0xf745c884ad0cfe 0x229c00284590006)))) (q (q (q (w 0x251c38b86cd0e32 0x9441285a10e42 0x1e040728358904b 0x1e7c00187eb1002) (w 0x23c442c4b91904a 0x107c505832317c3 0xc5c31b8101185f 0x31161ee86bb1046)) (q (w 0x311435d8c6f07fd 0x1c6438b88a70d9a 0xf7425682350b36 0x208c00187eb08b2) (w 0x2e44412802508f2 0x311641287809723 0x1c5c36680ff185d 0x209400187eb0b42))) (q (q (w 0xe045864c2f87ba 0xa6c411867f06fa 0x229c22c83dd185e 0x168439089470e32) (w 0xc3f58b91188a 0x962568025104a 0x1a2c4b783c10985 0x74e47081d2904b)) (q (w 0x6a586c0d70251 0x2e460078019002a 0x1baa617c9250be5 0x31163b180dd01de) (w 0xa3c0cc8763075e 0x23f40d5824f10de 0x1dac01289f301fe 0x1a3e2db868e98fb)))))) (q (q (q (q (q (w 0x197e63e865f0ed5 0x29a45e2832b0f29 0x247c5134a69849e 0xc53488fd0f0e) (w 0x19a6127866894d3 0x3fc00188d714d1 0x166c38b86cd0836 0x1bba534c9f307ba)) (q (w 0x1ebc03b8bc504ae 0x235c59186b3024a 0x29a43c487d507ba 0x3fc45386cd0836) (w 0x166c4f987190e2e 0x9432f800307ba 0x29a61958b7c8cbf 0x9941ff824b06b5))) (q (q (w 0x1f7a591c79907ba 0x106c191800314d2 0xf742d087170d9a 0x1440db4a69804a) (w 0x31f6192823496fb 0x141ee835b07f5 0x18dc63e82c90f32 0xb2459180b5019e)) (q (w 0x229c00287230c92 0x1e6602585a10e32 0xea625e84b70751 0x12543118bff1121) (w 0x23841d4868a9647 0x125431188911646 0x32c3b187670efe 0x1b3420d879914d2)))) (q (q (q (w 0x27cc1ee85a10e2e 0x1dda63ec65f004a 0x15340c4819b0a06 0x1d9c4708ab10526) (w 0x22442a28585048e 0x99415f88b69903 0x32043bf83fd08ea 0x6ac534877f0c46)) (q (w 0x23cc391864901fe 0x1c5c366841b0f32 0xff423a802513e6 0x1c6445383dd18fa) (w 0x215a0d5c65f0b42 0x95c5e24c7d91e2 0xaa44da87e09903 0x8c411b867b0656))) (q (q (w 0x2ffc558854d0aea 0x188c24a88910a76 0x26d63d187e90f0e 0xcac12b8bc50f29) (w 0x1e43af8b230036 0x23f40e9812500ee 0xc4da829b0d66 0x168438f870b01fe)) (q (w 0x33c31d80cb0f32 0x106c00280cd0096 0xf742d087170d9a 0x29a40d5802513e6) (w 0x5412649b58cbe 0x15ec380820a849b 0xc5c1a380070ae6 0x224429d8c3d0656))))) (q (q (q (q (w 0x12c38f870b000a 0x26d41ff83fd08ea 0x1fa43118719114e 0x1b3420d87990006) (w 0x27cc1ee85a10e2e 0x404534865f004a 0x2ce2105c02513e6 0xa6c14688fd1432)) (q (w 0x57432582470b86 0x31f431181010c76 0xc9418b867f08b6 0xc8c07f80050656) (w 0xff41c084750096 0x1e6410583dd07fe 0x27cc38b86cd0836 0x26d453481ab004a))) (q (q (w 0x168438c88a707ba 0xcac5f0415d8cbe 0x1c5c366841b0646 0x940ae87eb0b42) (w 0x12bc012c00307ba 0x6ae05d86ee82bb 0x1b22105c2bd03bd 0xc5c60e445b924a)) (q (w 0x197e2ab85fc8c97 0xcb420f804306a1 0x1c844a387170d9a 0x67429181bc8087) (w 0x1c065b08024833b 0x316a3ccc37d06a9 0x192c1fd8c150bbe 0x229c4ce82ed0b76)))) (q (q (q (w 0x1c844a388950e32 0x1c0420d804b060a 0xf7460589f3016a 0x942cd87170d9a) (w 0xbb462d45df82ba 0xe041828a3d136b 0x229c2ef88ef07fe 0xf7420d88950e32)) (q (w 0x5742cd87170d9a 0x58c33645df804a 0x15345f388048cdb 0x23c44e38be691df) (w 0x17f42b682fe94d3 0x287e1718a1e9647 0x15d25f0ca6d05fd 0x18dc11a4c158aae))) (q (q (w 0xffc1fd80cd019e 0x310c0358798983b 0x58c2c4406b85da 0x18f4326806a8f33) (w 0x334067804b000e 0x22544a383ff0836 0x1c5c39088a70d9a 0x166c00289f30e32)) (q (w 0x177c012800307ba 0xc0c4da406b82ba 0x106c44a80250702 0xf742cd87170d9a) (w 0x1ae035870102ba 0x310c2c081590d19 0xc5460582090c96 0x56c44a80cd07f6))))))) (q (q (q (q (q (q (w 0xff4366841b0096 0x166c4f9871707ba 0x23ec002815d004a 0xd3a012c5df00d6) (w 0x18f4336404b86fa 0x1e62035c3170c96 0x23c442841598c7a 0x225425785fa82bb)) (q (w 0x66c28188508413 0xdf6297852d0312 0x14bc29687b102b9 0xc8c00180250fc6) (w 0x1b3414780ff083e 0x1c642c4837d048e 0x23cc29783dd0a62 0xc3f1859b0e2e))) (q (q (w 0x23743bc415d804a 0xe001802502ba 0x1f2a012c49514a5 0x5760b287a712a2) (w 0x14941becbd90a35 0x17ee4e385188bbf 0x19b6292864d8a36 0x1a363ff86270b81)) (q (w 0x1ff4380c52717ad 0x112c09447998006 0x26d653984f891f7 0xa2c0db81f111c1) (w 0x20043cc87f493e7 0x1bcc36d4799992a 0x2452539c109020a 0x1daa5ecc3dd01fe)))) (q (q (q (w 0x1ff40658bd911f6 0x1ff43468003192a 0x271a346c003192a 0x1a343fa48fb844a) (w 0x1cac513468d992a 0x1a3634687989817 0x1b5437c874303b9 0x3943be47998da6)) (q (w 0xc3cd800306b2 0x310e4d980f8987b 0xbd44f889150db9 0xa2c07f81050212) (w 0x254c0bd81951436 0x2c043e4815d12a2 0x44a3e4c24f01ca 0x654145821716fa))) (q (q (w 0x176a4f8c24f12a6 0x229c44183ff15fa 0x1efc1ee8a0b0d9e 0x59c2fc85b50cda) (w 0x27c43e781d502d6 0x106415f82d904e2 0xd6441e80dd01fe 0xc61e87c90d1a)) (q (w 0xc444a5466d87ba 0x37407782f7102e 0xa3c0b38199142a 0x17e433689631436) (w 0x27c2336cc3d049e 0x106441e80dd04e2 0x289a346c419134a 0x254c36e896102ee))))) (q (q (q (q (w 0x286c14781670332 0xd6406e80ef0d1a 0xc1ee87c90cda 0x6a336cc3d049e) (w 0x310c05d810901d2 0x10641fa83590176 0xbdc606468d8cda 0x2408480f88f93)) (q (w 0x24944cb494b8176 0x1c04319499784ea 0x3644d686338a4e 0x13da380c41907ea) (w 0x6640b383110616 0x7fc3808783051e 0x9c415781df03e2 0x286c1478167132e))) (q (q (w 0x1a3441e824f12c6 0x2452138cc3d0cda 0x189c3e0466d87ba 0x221447d87308d1b) (w 0xa3c2c982910a4a 0x1e0e4c58a3c8e03 0x16c43e0c44b0ed5 0xc3fe85270fea)) (q (w 0x5e44b2427184e2 0xa7414a87fc91f7 0x1c9a138c00304e2 0xf44393498b8906) (w 0x152c27c4997879e 0x27c62a281de934b 0x25ba4b2c96503bd 0x281c4b24afd8c46)))) (q (q (q (w 0x70410a89250df6 0x27fc0ce46fb837a 0x1dc03886da833b 0x13cc1c9854a92cb) (w 0x254c13d4a0789ea 0x239c37d4b7d81ca 0x24bc19046fb82fa 0x13cc01d8bd291cf)) (q (w 0x14f461a4bd389ea 0x120c2498018986b 0x15ec1d28574987b 0x316e16a82789887) (w 0x248263ec6250b55 0x8944984c838642 0x324e2af878a9923 0x1c9a4c5c4931315))) (q (q (w 0x71a64ac4b7097a 0x2f8264bc4810922 0x8c460a4be185d6 0x29265248518982b) (w 0x1c0264fc3230835 0xc4c5764ca18336 0x328e2fc862895db 0x15ac60e80451385)) (q (w 0xfe41a783510796 0xcac1648ac70bba 0x1ab43678883114e 0x32961ee8a0b0da6) (w 0x6dc04681f10295 0x141c2a681891832 0xcac2d9857d0f62 0xfc042875c994f)))))) (q (q (q (q (q (w 0x3294654c3ff0626 0x2fcc26984cd194e 0x229c37c879b01c6 0x1dc0bf86cf0da6) (w 0x3fc39581051416 0x9c43e5881b07ba 0x2072653c00310aa 0x1acc03b81b5173e)) (q (w 0xda41904cab824a 0x164c0a384f7027a 0xa3c0fa81f103e6 0x35c40e8199036e) (w 0x7ce071817903a2 0x32ae2698cab023e 0x1e6c6558b0d17e5 0xfd42918ca703a6))) (q (q (w 0x2e8a586c0030f96 0xc3958ca700ee 0x7cc0924b0d961a 0x2e8e03c875c83e7) (w 0x2e8c09684d303e5 0x74c00183f50f36 0x2c3600187cb161a 0x1df2653c55f12e1)) (q (w 0x219c6518869161a 0x24b40dd4b0d8006 0xa6c3be492d82f2 0x1c22586c003161a) (w 0x66c2ef47099146 0x1e02451c4e70bbf 0x149c5cd8ca38896 0x25245634bd997b2)))) (q (q (q (w 0x13cc189853b07fe 0x31cc3bb494989ea 0x1e042da829d1942 0x149c3128b9b0896) (w 0x9e01388f898e7 0x2c343128bd918e5 0x2e6c225877e97b3 0x2c365868bd90a4e)) (q (w 0x62437a4bd98c5e 0xa4430588848deb 0x19525e2c19b178a 0x27141864c739106) (w 0x2f162928bc49957 0x15f42718ca51291 0x1b4c0c486f90a0e 0x5fc1958a0b037a))) (q (q (w 0x41445186ed108a 0xf7420c81190212 0x149c5cd829d04e2 0x2f643ba80ff1016) (w 0xf743c14949961a 0x32844228b9b8656 0x141a656c29d109e 0x1be42be8351008a)) (q (w 0x40c3698ca50d5a 0x32be19583dd0d76 0xf2c20d8881069d 0x32bc31e8363095a) (w 0xf7423c847707f2 0x220606780cd0656 0x1aa41a783cd18dd 0xcac1648955195e))))) (q (q (q (q (w 0x31ca354c4a71102 0xe8427c86cf0a76 0x12b425386a90626 0x2bb432a43a19102) (w 0x106c367888312aa 0xb241ee88810742 0x74c0bc880b04e2 0xffa1d0c32b0f76)) (q (w 0x138c189828f0dea 0x12b627984f90b26 0x2ffc24f84690281 0x12b4184854703fe) (w 0xcac1d0879316f6 0x5e41ee83f5101a 0x211431987bb03a6 0xfd44a48cad178a))) (q (q (w 0x2f64293829d0832 0xe86586884d161a 0x2cf2256c54d17cd 0x8ac2bc46338a46) (w 0x11dc46346a98792 0x15f445246f588f2 0x220648b832b10da 0x106c192835b1839)) (q (w 0x1cfc23b88a70da2 0x225c08081030e7a 0xc9648a8a3d095e 0x219c164881b07ba) (w 0x32a244bc00304e2 0x329450586cf114e 0xc3cd881b07ba 0x236046888a914b)))) (q (q (q (w 0x185c47084b7098e 0x15343d849158c32 0x22942d9857d122a 0x1b4c0718b370df2) (w 0x18cc42a8a0b0f36 0x1f2c13883dd02fe 0x1dc08280ff0536 0x219c1d080030e56)) (q (w 0x1df444b88691096 0x164c50748a58006 0xc840cc828f036e 0x7cc06b8493103a) (w 0xfd43cd8375024a 0x74c5d181790536 0x21a4001829b0f96 0x7ce001884b112e))) (q (q (w 0x7ca1bacb4b18c9 0x7ce001877d114a 0x1c9a44bc63718c9 0x41414748a5896e) (w 0x7cc1d085c0922b 0xcac3cc841a83e7 0x29a411282908743 0x21540cd879997ce)) (q (w 0x21521d0c8690742 0x1b543198743160a 0x1cac43a807702fe 0x12bc17683a101fe) (w 0xc1ee862310d2 0x7cc001877d1096 0x23cc44a81dc9293 0x29a62a1872683bb)))))))))) (q (q (q (w 0x5ca576c3cd06c5 0x2c361328267058e 0xc3be829b1291 0xffc32383fc9293) (w 0x1f2c52989be8c8f 0x1c9a4dfc4950946 0x224425e84b70a92 0xa6c0e9849514a6)) (q (w 0x26fc3cd4a538f96 0x26fe001884b03e6 0x180a40fc495103d 0x29a2301c2ed0a9e) (w 0x942f784bd096e 0xcac30188690b86 0x212c3e5879b092a 0x1df414d863310aa))) (q (q (w 0xbb45824a698006 0x1be43a18a68967b 0x5fc43a86d30daa 0xc3be872b00ee) (w 0x12b6256860094d3 0x1b543a18b3d10aa 0x2d2e00182ed10ea 0x1e6a5d1c55f17cd)) (w 0x2d2c529c86914a6 0xc3be884b14d2 0x14d3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,67),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(18,9408979012007553679517),(19,126033652911562739270451205),(20,130868728892618215167950853),(21,66498889919007499012456581),(33,1697904893777969159),(35,103374078441400680801665031),(37,1477231810236170308),(46,972878685790216327),(53,4649878254950370722153936976326051671744593926),(64,92369178460297),(65,11879645328),(70,66498963638429799104528517),(71,66498963782544987180384389),(73,108313439240333),(92,1135026966690889852),(104,77078356093389130801299608),(153,8080475631340185878675),(164,7564052382712138514580),(172,8458066892922966163039275899207684),(173,15089819494550180372486),(174,89620130758708),(175,9187437930889862357145),(176,26643054691),(177,27381252195),(185,1315075283132653572),(186,1315079681447600132),(195,810742502202318980),(197,1035947774888738918),(200,1324083581899038726),(201,1324114368627269638),(203,1040433780048076967),(206,70126220951325228144033927),(211,1035923583082487942),(213,6641507992001781465140),(227,981897982156111924),(228,101167217795220),(229,1769972931565568044),(233,9408668234492650209430),(236,1612356293946564646),(238,15237839349687421558878),(239,102266259734690),(242,9335070436322008604836),(249,1135000021944164437),(259,1720444882952634415),(260,1860056473280561239),(261,619027450555899340452879679642),(265,130870278536229392593764366),(279,1783483730447704105),(281,15237560077027937501207),(282,119688268305299409180672066),(288,105015240130704),(289,15034097808),(290,99517144965267),(294,981897982156013608),(312,92914571714612),(341,98967322140813),(342,130870721258093759498174490),(348,124258908332187),(349,1711436586065240109),(384,80273342496835),(388,16913375373),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(396,1459212463857246212),(400,116561924366468),(402,2576175536713327825017577018982453),(410,12027736550504854511622),(412,8191327264457945718919),(415,126458200178887),(416,9408961004756541432034),(417,126457663250566),(418,126458200121478),(428,12148088980),(429,262470492369558261266127536146),(431,32040297616812779986280454),(432,402911936794586906575333554695848488747012),(433,15053020595190753755202),(435,923326993851793540),(437,7969682573058819367047),(438,932334193106534532),(440,66524614721584),(441,986377388634980484),(442,3910993494594889752580),(443,119860593524899),(446,8560329705974331129990),(464,5152346113203833213674728769380434),(468,9408979018604825272472),(469,68629144009654251201440942259461283910),(471,631407153032647602318920097940),(472,227057674674255),(491,1148557009912176828),(492,14021056788617746849869),(504,981901280825409620),(505,981902380739747986),(518,815235655193903188),(532,972895731307806868),(557,9334881263145949888674),(558,1531276106215890964),(560,129661795582611912733114394),(573,32039965719555534293139522),(574,9372085538152712339582),(598,14094352896745276162110),(626,136901949825159),(638,108209708004949294739423255),(639,99516943638678),(665,465548651776005685774035171360992404365334),(666,1612345298024652847),(667,6247715075857482160860610263588900),(668,1531274456545263621),(672,1639378441399271468),(677,138554371571884),(686,103366240968852),(691,131407076245678),(692,139654017433774),(708,1878068121400131634),(722,69823657410009289765077124),(735,9408979015306290380975),(736,17181909161),(742,1017933926738911410),(743,1144052860663316666),(746,59243416400319521383055493),(751,9187519004480455909510),(758,175928236277808),(765,76775349875234925918404774),(769,14094924830806597419078),(792,1751936540138848260),(793,1040432680335081608),(794,1751958533056086060),(795,1787965337157812228),(796,4612100396326377136148),(797,1823994134176776196),(798,1842008532686258180),(799,7748447747163028619411),(800,15385147558008749203476),(801,127556503052325),(802,2150190453584585897409895756611588),(803,6896326306411165735022234807320596),(804,3547445),(805,262470492295739758674184388614),(806,9371990951566763212966),(808,1148522920487985314),(809,3318037),(810,1711436585126035509),(811,1747420847360221188),(812,3219749),(813,3252517),(814,114859316620739711664037924),(815,1720444884831682607),(816,8301958157414907936913),(818,3252519),(820,815244451555491975),(822,572025877991956502),(823,3449129),(824,99517144924293),(825,3547433),(826,14352044320389790793794),(827,14499618272979467206722),(828,1783483730447679532),(829,1819512527466643500),(830,1842030525603495980),(831,37480611536681379444654146),(832,14942340130748496445506),(833,990910679572709509),(834,119989023840511190087385094),(835,9445872495206566863053),(836,1040435979876663446),(837,1153061709319749822),(838,9335178538108174434461),(839,126035128804232467466305562),(840,990910679572783237),(845,3547457),(846,3252549),(848,15053034108739421585474),(852,202324166713454),(853,3449161),(854,3481929),(855,923346238124040346),(857,92919001415815),(858,1035946675980648595),(859,14610298737421724516418),(860,1153060607123431581),(861,188022327492615),(862,80273342496875),(863,756685010740740136),(865,3023189),(866,1531305793096949828),(868,103366442524836),(870,3383639),(872,3449175),(874,3514711),(876,954843394345042004),(877,1134987379439861884),(878,1143994578694602878),(879,127006747730084),(880,563016480049553468),(881,111225750674509957587025968),(883,963850593599782998),(884,1035908187637710950),(885,83572682702980),(886,123155101302916),(887,810728206269186100),(888,80274013601924),(889,139104932864153),(890,2535563671855448907461402672087084),(891,3449191),(892,3481959),(893,9335097437577800917128),(894,37480722203628425615786028),(896,76775977064510340285644950),(897,113811198795911),(900,3023157),(901,3481969),(902,118209849352345),(904,1148557009912398040),(905,138548934582325),(906,51177427936563469212387987540404125700),(909,3121529),(910,9335065929974743187604),(914,51177427936563469212387987541813526534),(915,1117012568181407864),(916,887298197302730884),(917,1116976830361927800),(919,137454121820307),(920,1044962122311188649),(924,4685968442363652587568),(925,1148541615004549255),(933,9445872513899875238061),(936,544968543817842708),(941,202316515500080),(946,544758907138954726934582444164),(950,1819512527668027438),(951,828761848245551251),(957,1148557008301703358),(961,572025877991931974),(965,1148557009174143198),(966,9408668237791386419350),(972,9371986422124787318934),(976,1153060606586691772),(978,140754200232117),(980,1661888742552256599),(981,7859069664260307075112),(983,1035926876180766772),(984,1612349146651181143),(986,1148557008368713906),(988,9408807849379834962073),(990,9445872500154570481852),(992,1121520016837476404),(993,1139547610493493461),(995,89471357796387604540751878),(996,1144016572282945699),(998,544968543817842724),(1000,972895731106496665),(1004,119998505593084561080893444),(1010,8707881124070914588813),(1015,14942340133497879494722),(1021,945862663279975253389777682526),(1026,1035926878865449012),(1028,959366238378991749),(1030,8560118005452407775367),(1032,98966516506685),(1033,1153058409375604949),(1034,8707908162161353261224),(1035,63777626147688221615734916),(1036,7859263343234412232836),(1038,1116972980930379896),(1039,9408979012004332454045),(1040,954862087519248519),(1042,77380661434347724711051454),(1047,1711436585125773371),(1054,12617949353),(1060,208915598770235),(1065,9335119953376042066052),(1070,208915598762037),(1072,6937173413731375992848758275293271),(1074,83571340443700),(1078,1540287703718486098),(1079,104465954152598),(1080,6936804533563372576901),(1081,1720444885033271358),(1082,1540282755446382614),(1083,779213455781740692),(1084,114860497212369227316109380),(1085,1720444882952806462),(1086,810732055700734004),(1087,9408812373322977894598),(1088,4685968447312394641490),(1089,3416445),(1090,1071984270166614182),(1091,1720444884832018494),(1092,1153061708313116883),(1093,8117549263472565567628),(1094,1540282755446104086),(1095,77380587570808037050065044),(1096,1153061709319864540),(1097,1531274456680013844),(1098,3383679),(1099,32038969473756369778688004),(1100,3137657),(1101,8302025742199402438809),(1102,3121473),(1103,977373488384475176),(1104,127006747828393),(1105,1121523315170943110),(1106,77078171598925695356076152),(1107,3416405),(1108,169878707732528),(1109,1153045214430691535),(1110,3449173),(1111,115465033918161135642271766),(1112,140754200363177),(1113,1153061709319864508),(1114,4686036001304657494064),(1115,1148557008301686972),(1116,9334908288592877338778),(1117,84122639433780),(1118,9445872513899069612189),(1119,1148517422325768342),(1120,9371635122109512581172),(1121,828761849185280148),(1122,69827109249046),(1123,262470492037476332793191841836),(1124,828760199313670279),(1125,959370087072440467),(1126,761192459732680840),(1127,855785095612801159),(1128,104465953898643),(1129,9224371956933029240979),(1130,9335025395928627650708),(1131,101715093651496),(1132,105015844151461),(1133,3416373),(1134,101715094102056),(1135,1139511872942481556),(1136,140200551743650),(1137,990909029164671124),(1138,1148557009912398008),(1139,76473118397805573772181636),(1140,1153060607593250925),(1141,3449209),(1142,2629753),(1143,810740850182971444),(1144,15503769769),(1145,3383655),(1146,116010826121366),(1147,1139534415481462938),(1148,15384967400829514850324),(1149,1139538264241578153),(1150,12349366422),(1151,1143998428126150782),(1152,563017031751532604),(1153,1711489362825265212),(1154,972894631594459269),(1155,127558517137613),(1156,16711622708),(1157,2531625),(1158,7969822188495894020229),(1159,1445681871416770568),(1160,1445724208050700348),(1161,1333156202632519718),(1162,828760199112368275),(1163,572024229798330455),(1164,1148555905367113890),(1165,1153061709319880926),(1166,262468981064678267941168398340),(1167,101167217877149),(1168,1135034664614461636),(1169,76171071437359852419358856),(1170,1139514621721690274),(1171,210021687222397),(1172,9298203972522273767557),(1173,101167217803412),(1174,8560307158836116242568),(1175,1139538264241840292),(1176,1139514621251829917),(1177,13825794191),(1178,137454121795771),(1179,1139511872942481555),(1180,8117517755318208200851),(1181,963871487273754776),(1182,1139511872942481541),(1183,1121500771021668404),(1184,1139534965237235890),(1185,1711437685778513980),(1186,208915598884909),(1187,3514697),(1188,9482743439510144213077),(1189,954848893044170887),(1190,69823804956923239918264470),(1191,968375086901174407),(1192,136901345706132),(1193,851279847053607069),(1194,15385147558010427047996),(1195,1044959372122628260),(1196,756695457309204614),(1197,9408852906269715611798),(1198,9482765988851342614706),(1199,8117414155483744444549),(1200,136901815607460),(1201,136901949825174),(1202,9297920205609078169724),(1203,1531332180906229780),(1204,102767254974397362526109716),(1205,1720444882952634419),(1206,6937173413731375992848760355668055),(1207,1153061709319880894),(1208,117661570228358),(1209,999917878962200729),(1210,1044959372659425413),(1211,138004615635100),(1212,7674638263315883761806),(1213,136904768684185),(1214,136904768659609),(1215,67707446749697457930748040),(1216,7674534665130284777605),(1217,210015244730462),(1218,69520245219349387025907865),(1219,136904768675993),(1220,828746454143238153),(1221,9150598491985956544632),(1222,6494042135699504857224),(1223,7674552683927042113669),(1224,1135011022027194523),(1225,140203706269883),(1226,1121523865061073049),(1227,9150598490336890331256),(1228,828761849185075333),(1229,127558517104804),(1230,210015244730455),(1231,1121523865665052825),(1232,76473265944715673285705885),(1233,202326045212720),(1234,9298203960426504749220),(1235,15237506057473788264470),(1236,175925887369263),(1237,544992186337902630),(1238,17047216301),(1239,127558852591782),(1240,136904701427878),(1241,117657945956485),(1242,76170886807767536089759877),(1243,1135012122142802076),(1244,8302007728900404797638),(1245,1013430327178879174),(1246,118761685827731),(1247,9150346227177455542357),(1248,140754200355000),(1249,33249260460539738727956502),(1250,109413756452999),(1251,139654017376430),(1252,8117414164280978415764),(1253,1612345297018077222),(1254,130857454854319),(1255,1139548160517439581),(1256,226506777952304),(1257,175930383761456),(1258,7969822201691711414405),(1259,115465624213971494951764030),(1260,9445746396066469306525),(1261,8597155632980245651604),(1262,1071983720075149383),(1263,576949881743031782161312530582),(1264,972878684850667653),(1265,972894630654935133),(1266,136904701575352),(1267,1121523315909263513),(1268,572025880273715260),(1269,3088727),(1270,544992186069606422),(1271,8707854109071897624645),(1272,1139541010336301218),(1273,5172482445883181336213251081650312),(1274,572025880273731646),(1275,1013431976379195542),(1276,124257968619629),(1277,1337629569381351462),(1278,8302003208254521524360),(1279,1044962122310688903),(1280,8302007727800892760212),(1281,130857387475110),(1282,162730472669192),(1283,1135034664614199460),(1284,1022418282630906004),(1285,1540287703248683030),(1286,9408852906269715513494),(1287,1017921279804940452),(1288,1040432680938946695),(1289,1612349146651090982),(1290,1144015472569794708),(1291,131403989008559),(1292,9445881522744840306863),(1293,101167217893526),(1294,3375225),(1295,108205649932928860409086015),(1296,1044962122311188615),(1297,1657394489109307440),(1298,7859209291242790887558),(1299,9408668239440653861014),(1300,1139540462862303355),(1301,1139531664621265005),(1302,77380661434328480975593634),(1303,55617155535879190158082183),(1304,999919528229519510),(1305,38387453520385336395939878),(1306,2435204416456364179460),(1307,1153045214430691423),(1308,7969952822021810364549),(1309,9445872513899606802629),(1310,210015244755031),(1311,138004548583588),(1312,1720444885033214014),(1313,860283745827127432),(1314,846777897163571333),(1315,1950085029682249736),(1316,111229735734251855182397488),(1317,1130522268155822230),(1318,1153061709117513823),(1319,1153060607593250939),(1320,24696938544),(1321,5192923331156408643082233148588152),(1322,124804368728071),(1323,1531274456948449300),(1324,544961945942654984),(1325,1008928926910300366),(1326,1720497661725851710),(1327,7969822201690033627269),(1328,7674638254518985359493),(1329,1144034165945630846),(1330,202326045212752),(1331,119860593524888),(1332,633901773822551546623500656662),(1333,208915598639163),(1334,1720444884831576111),(1335,77380661434362018496241826),(1336,103366241058964),(1337,9187491942746289111164),(1338,1612345298024325127),(1339,9482775003198496850098),(1340,210015244607582),(1341,210015244501051),(1342,990910129817288852),(1343,108312969494662),(1344,77078319285482020820205758),(1345,1720480069539807326),(1346,972895727079120967),(1347,1720444884026376251),(1348,2941049),(1349,9408852910117402280088),(1350,631419243840446821342454792354),(1351,631424986680919950936589779111),(1352,1711436584052285500),(1353,1819512527466668073),(1354,981902380337037398),(1355,1148548762098712766),(1356,1531274456948449348),(1357,959366236768223379),(1358,1860056473280430142),(1359,1720506457818873950),(1360,1148557009912430780),(1361,9408965499558397796542),(1362,117110136283270),(1363,1148557009912447198),(1364,626461136084909589234153734276),(1365,131407076245695),(1366,9445881522747927675086),(1367,1144052860663341242),(1368,9445881522748464136354),(1369,1720444885033402462),(1370,8117490733720443977873),(1371,64382089111547529435299997),(1372,139654017458350),(1373,1612345298024800335),(1374,1013430876934635615),(1375,1711498163213279324),(1376,1148538315999994054),(1377,56494725391962349291945290659000385542),(1378,563016480049487932),(1379,1711436586065690677),(1380,131407076188294),(1381,131407277514886),(1382,119859250946199),(1383,1157563659545428159),(1384,981902380739747991),(1385,9335178530961348853917),(1386,62871669684270893469147278),(1387,101166210342935),(1388,9408852905719624155286),(1389,126457663250575),(1390,1148554809278398648),(1391,75566202636138020875944082),(1392,1540353673946349638),(1393,202315508604967),(1394,9335065929974743072916),(1395,4685936917166730919998),(1396,569517707998579937305852821652),(1397,69521536635570077949935753),(1398,15053020595190955098178),(1399,1148554809278136473),(1400,7969822200040766210183),(1401,1540298698834763798),(1402,999917878962176153),(1403,1139534415213011140),(1404,24696938537),(1405,7969961822626411495577),(1406,1148557009174143166),(1407,126458804101254),(1408,139100368904345),(1409,196819494387791),(1410,1720444883556876350),(1411,972878684850651271),(1412,562167573797991605099480959979389916266540),(1413,1720444884026613847),(1414,93098061247583763556368388),(1415,6198813158030546354216),(1416,6789108968389319204997),(1417,136905037242564),(1418,972895731307823254),(1419,6678478045741919027240),(1420,136904701427847),(1421,131407076384942),(1422,8486358059002610696360),(1423,990910679573217349),(1424,77380661294714143345311906),(1425,115464222261428490498195516),(1426,1035925232349929606),(1427,9445872506202488479932),(1428,1616862093402554430),(1429,140754200354997),(1430,972895731307823239),(1431,572025880273862718),(1432,137454457340082),(1433,990910679573217413),(1434,124808395808902),(1435,7969822195093232361605),(1436,77380587633858430155210914),(1437,175926021685289),(1438,210015244574814),(1439,1013431976379072665),(1440,9445881514501254799550),(1441,1017926228882333860),(1442,9335178530960543547549),(1443,1067452079008948356),(1444,9408879933364501004454),(1446,77380661434362018630697122),(1447,544996034964373574),(1448,9445746397715736682641),(1449,972895731106570390),(1450,1148557009912316094),(1451,972894631594926228),(1452,1612420065151172678),(1453,140754200355032),(1454,8302007727800557535380),(1455,999917878962176135),(1456,69827377963095),(1457,8560307180278941778052),(1458,972895731106242695),(1459,1153058409711075525),(1460,633901773859697305627943149716),(1461,9445881521098660233422),(1462,9335025395928627650713),(1463,1139528917520195737),(1464,66498963782544987180384401),(1465,1130525566757953671),(1466,990910679572709523),(1467,8302007728900203028615),(1468,2576128491667288936085707345477676),(1469,1008892638462648454),(1470,55617266207344130883035289),(1471,16040902799),(1472,138551150149807),(1473,9408852908469007302810),(1474,1153060608667254995),(1475,1013429776952729733),(1476,138554371571901),(1477,999919528296767623),(1478,104466155503782),(1479,202317522141225),(1480,119860593524892),(1481,69521425955105635693084806),(1482,1333157302144147464),(1483,999919528296767638),(1484,1022438075987951764),(1485,572025879065714773),(1486,8121049129),(1487,101166211055763),(1488,8560239617486827618436),(1489,140203236384937),(1490,7969889757333711667335),(1491,16711876777),(1492,111230510583068046844887088),(1493,1540353673946349590),(1494,1148557009912266936),(1495,1144053405720977534),(1496,188022327492678),(1497,1153058408100200601),(1498,828746454143139861),(1499,1540300897388216390),(1500,7969961814927749595271),(1501,1148541614467629209),(1502,9150292209824074612856),(1503,9335065929974743187652),(1504,1148557009039925468),(1505,1148557009039925461),(1506,77682892871240829503873174),(1507,7859141737249454194841),(1508,7969961814927749488775),(1509,1144037465621381325),(1510,1139538264241643693),(1511,1139548160517701693),(1512,136903694680233),(1513,1044959372592316565),(1514,1148554809278390456),(1515,1148554809748234424),(1517,1612345298024448007),(1518,70126220951341720818466950),(1519,210015244632158),(1520,14094753694022032130095),(1521,1540282755446358023),(1522,8781695141205238923414),(1523,15973802153),(1524,1319590975911280644),(1525,6247145584145743035067464222392326),(1526,115461676867482286417764446),(1527,32038674249289998237229062),(1528,7969822195092963901575),(1529,614083548268970820109471989880),(1530,123159933731020),(1531,262470492037476332790507159556),(1532,9408852910118207586456),(1533,122060287959187),(1534,1153060608667254963),(1535,1067474069576982676),(1536,99517547618454),(1537,8191327264454321799303),(1538,1062977068563013765),(1539,1697926886695206991),(1540,1540282755446358095),(1541,5172628522807927705058730556031096),(1542,12752191651),(1543,103915929854108),(1544,103366241099940),(1545,8560329705974398263431),(1546,202318663221295),(1547,99517748945029),(1548,9408965508355497230498),(1549,1067476821644869837),(1551,1333091880732368901),(1552,117661570228361),(1553,162730472685576),(1554,138550881722492),(1555,32040297801484556246286402),(1556,968375086901149849),(1557,9150648036531002441896),(1558,972878684850643080),(1559,77380587633858429484122274),(1560,1720444885033345086),(1561,227056332455986),(1562,309517956961044677848063229998),(1563,7969952807728494739589),(1564,1477237308465479748),(1565,116561924366485),(1566,1013431426018943123),(1567,572025879065493552),(1568,15385134050510213890067),(1569,202317387915312),(1570,99516004081798),(1571,963883583310864535),(1572,1387137825308483604),(1573,1387177408666705956),(1574,972895729361297544),(1575,10920963408737201324040),(1576,9187491977934352736390),(1577,9335065929974877429893),(1578,8191327264456402321558),(1579,115465624213971494951903294),(1580,9482761497347350061271),(1581,6678523090535292575892),(1582,623978001639660807331530440857),(1583,2150190453584401461496005454520324),(1584,97318457409577),(1585,1711436585126027349),(1586,217710416355372),(1587,8191322751510926114966),(1588,17614197995917986568899588593723547654),(1589,1134991228871409788),(1590,2251609940426824538008949281472556),(1592,1711437685778645052),(1594,810742502202318997),(1595,1477228511097069575),(1596,487301963791058876397327476192998517260292),(1597,210015244632123),(1598,1148554809748234456),(1599,462801633210459846175950331326412295077908),(1600,1040432680334966931),(1601,9298203972522206658692),(1602,117661570228375),(1603,1720444885033345118),(1604,175926021685293),(1605,202317387923497),(1606,1657385142253649997),(1607,262470492037476332793191866412),(1608,9335128966624020021405),(1609,9408979015306290381007),(1610,9408956494009484279928),(1611,9335065932723052249140),(1612,1697925787183595597),(1613,180326282944580),(1614,1819524075560099884),(1615,1540340480276619346),(1616,9372067512757609898134),(1617,1144051209651036286),(1619,9408915964910768808070),(1621,7342632901535245418628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2534081,get4 s2534081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2534081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1ee85f90741 0xa6c53480ff14a6 0xe86001884b0efa 0xe82529c4950f35) (w 0xe860f98949137e 0x151424488e11049 0x213a412c8b30be6 0x7cc3138621095e)) (q (w 0x42445148b38742 0xbb457388451942 0xa7442783dd0832 0x7cc31386210eea) (w 0x21120f9c8b30742 0xf3433f48a38de6 0x1a9c1a783fb1167 0x153c44046a78d82))) (q (q (w 0x7cc2e083a08d83 0x7ce0f985c09103 0x2ce24a4c5851619 0x1a2c06885bf0902) (w 0x25a2068c7670b86 0x161428045bf82da 0x18641e0868a92d3 0x199411749bf8b86)) (q (w 0x192a117c7c70366 0x8842b343038606 0x2b9e0fb818694d3 0x13d2586c1a51039) (w 0x1462429c4f110a6 0x2d2e0ef81970ac2 0x13ca5ecc4890be5 0x13ca60ec81503ee)))) (q (q (q (w 0x113a637c81503de 0x31ce2d685ab053e 0x1614125824918f1 0x328624a88b698f3) (w 0x16ba451c8a30eed 0x8040a045af853e 0x5a40b58ade8403 0x15845584adf802e)) (q (w 0x2a410c823e994b 0x1b440234ca98162 0x32b63a2873f0ce6 0x20924f8c5c713e1) (w 0x12742f748258b86 0x162c40a4caf8a86 0xbac3924cb18bde 0x32d61bf86fc9967))) (q (q (w 0x10641fa852118e5 0x213c6518b5a98e7 0x2cc41908ba09947 0x32de2908169001a) (w 0x207c4988bd917e9 0x157c2e18caf196e 0x148427383410ac2 0x32de225876297b3)) (q (w 0xfd45ad8bd918e6 0x32e622584e097b3 0x17da5eccbd91945 0x27c649885f313e2) (w 0x328e42786f30f01 0x32ee033818f0361 0x17cc10282bf0e4a 0x3124449847513e2))))) (q (q (q (q (w 0x1b3c3398649114e 0x151447048938dae 0x32f64988aa19542 0x128c5538b55044a) (w 0x211419588930836 0x170c40587bb108e 0x224c20d4cbf87ba 0x143bc87770656)) (q (w 0x170c11c83dd0ece 0xdbc56f881e9983 0x2a9c5aa8b6b044a 0x32fc3798cc10946) (w 0x170c20c83f50472 0x31e618b8c7895bf 0x1e4c65fc6f30ec5 0x209256fcadf1983))) (q (q (w 0x20963dd82f51262 0x15dc1e5864b0d4d 0x14242f7818f0a76 0x2fd42a684570912) (w 0x32bc41289bf12de 0x1b4c36686f90e16 0x170c2e883dd0832 0x63e1958239108e)) (q (w 0x2d545b585651979 0x63c43684a3154e 0x170c1ee87bb108a 0x2a2a0c7c005019a) (w 0x23845aa8577937e 0x170c34682db195e 0x63c379818f0ece 0x2f646518cc115be)))) (q (q (q (w 0x207c0e68ca4831f 0x1f7c37987688d1b 0x1b020c7c18f104b 0x2a9e4228a8b895e) (w 0x2b7e1ee818f18e6 0x24c40ef85490bed 0x594473885296ab 0xc8442948e7801a)) (q (w 0x158c2a189710012 0x6844e68cb11362 0x139c47389f1039a 0x125420c83f50a42) (w 0x32dc5ad485395be 0x2142429cadf10a6 0x14b42978a510f52 0x27c60fb84f68f53))) (q (q (w 0x1bcc1ee8a8b0eed 0x63e0c78adf10a6 0x214e3108627109d 0x22541d88b0b0c8d) (w 0xf743838705114e 0x19452386ca8e0f 0xc4c0b680b107fe 0x13cc40a8c6f0112)) (q (w 0xf2429d87571626 0xf743838b8f0aea 0x211c40582390ba2 0x1b2e3c984e70a42) (w 0x19cc45385bf0359 0x6245db86d70d9e 0x153428b85190646 0x8e429084e70d96)))))) (q (q (q (q (q (w 0x2a9c1ee862710a6 0x16fe429862707ba 0x2742365c34b171d 0x1c1e1e583b10aaa) (w 0x14ec37e81e11029 0x8e45c78575079a 0x1c1444a8bde93a3 0x1c1c00285d113a2)) (q (w 0x19c32549d18472 0x1b3433986a70362 0xc8c0c4841b0dae 0x27442a685170a32) (w 0x1406685d107ba 0x192e27382390e0e 0xc8c1a58b951361 0x1b44385841b171e))) (q (q (w 0x1d1439f87410ce6 0x26724e8c2391616 0xc8c20d86d50e86 0x16ec4e8854d0a2e) (w 0x211429084e70c96 0x12bc42383dd0d82 0x63c31388530b7e 0x63e0c786270fbe)) (q (w 0x20043b5890915dd 0x2d6a2dfc18f0fea 0x63c3fa86270f82 0x192c54587f68c97) (w 0x63e1ee818f0b7e 0x31b22dfc5611399 0x5bc131464b8aa2 0xd8613083608f83)))) (q (q (q (w 0x9a2429c0e312bd 0x328442548a99152 0x188c3e5868c92bf 0x186c4df88a48d1b) (w 0x17bc60785431672 0x188c2e187cb116e 0x21a4425868d14a6 0x257c3cd468d831e)) (q (w 0x21b2452c869057e 0x224c505815582aa 0xf743e5881b10b6 0x212c3cd86230b86) (w 0x8e4434868d10aa 0x224e0c787fd0fce 0x257e5de81211421 0x11ac1f980d71271))) (q (q (w 0x11b6236813c9273 0x26fe063813507e5 0xf2432386c31915 0x257c1f984d908ae) (w 0x24d44df814501ae 0xf7420c83f504aa 0x125440d885b0ba2 0x1e6c4258ad30a76)) (q (w 0x31c23783f28d87 0xf343858c8a818f 0x1b1e32388c70d8e 0x1cfc28f86d1193d) (w 0x16ec393899d0ac6 0x8140d086c708ae 0x206c42d85d107ba 0x2ef2363c2390e0e))))) (q (q (q (q (w 0x31c36181450212 0x1b1c0ef89351272 0x2b4c29d85450a86 0x1c1c3e5841907ea) (w 0x212c27384950472 0x96c11746c38f36 0x2f8c080834900d6 0x1b441ff88750836)) (q (w 0x1cf439f8673114e 0x1b0c2d9899d0e8a 0xb1c15f87070efa 0x8e41ee88930582) (w 0x216c40d87fd0fce 0x224c25784fb031e 0x1ac360885480d7 0x63c44983dd095e))) (q (q (w 0x236c4b5826480d7 0xbfc3498695112a 0x1ac11c82ed04b7 0x63c3fe87e71126) (w 0x24d406382bc80d7 0x19c0d8434984aa 0x224c257806a8d87 0x1b1e0c788a480d7)) (q (w 0x1a9a43ac06d1039 0xc5419686bb0d9a 0x115c3b688c70c76 0x95c0ef813d040a) (w 0xf742fa85970a8a 0xb0416382bf0ba2 0xfd420c80c70572 0x1cf46568158865b)))) (q (q (q (w 0x139c19685b3133a 0x1f2c40d885b07ba 0x98412e80cd019e 0xafc0a282390e0e) (w 0x32c3f3884b092a 0x27ea0acc4fb0f36 0xcac2a783610c8a 0xb04363815910aa)) (q (w 0x8e440d885b058e 0x1ac06680cf0fce 0x22420acc18f0ffa 0x21b4369870b1346) (w 0x2ac4345854d0946 0x125465082db11c2 0x1f2c1ee884b0c46 0x1a3442a879b0472))) (q (q (w 0xcb60c787e710d2 0x155c131816f0cf5 0x29ec300896b0c76 0x1b3444a88db17c6) (w 0xbb417f86930d2a 0x33c0668239095e 0xf7442d881b0fce 0x1ff4035832d02b2)) (q (w 0x12fc5184159831e 0xd861278808865b 0x305a346c43d12e5 0x10e462946a7849e) (w 0x1c1e14d88ce8d8f 0x2472404c29b1019 0x1451a480d860e 0x22960b4893a9127))))))) (q (q (q (q (q (q (w 0xd6a467c29d1789 0xa541d7435b860a 0x24762958c34875f 0x2fca325c52d0c95) (w 0x163c5f649398536 0x1b8e52886e29277 0x2b0a068c62301a1 0x271458c495f8a56)) (q (w 0x24dc29088e50dba 0x24de1278299127a 0xa6429088e50f3d 0x2292472c18f126e) (w 0x5760ae88fd022a 0x2c740ae8a2d1541 0x9643108bad1432 0x1e020aec24f0532))) (q (q (w 0x63c20c815d175e 0x189c595415d91ca 0x24de580879291cb 0x10641fa89e5089e) (w 0x228e54588a2927b 0x96448483dd127a 0x228e1ee88a311ca 0xf34472c06917ed)) (q (w 0x25ce1e7824c927b 0x5760c788a302b9 0x1de40c7c6f3108d 0x1df4451c15d1102) (w 0x26fe2c782929347 0x228c42d83a100d5 0x291406c8b0c80d7 0x30044928a15051e)))) (q (q (q (w 0x107443680ff10aa 0x274614b824f0f96 0x165c06c81a5061d 0x1cac49d8a15051e) (w 0x21543a186a709ce 0xf744e886c10daa 0xa5c434824f0f96 0x12bc451806b1346)) (q (w 0xd4236ac8a310d2 0x289a3a1c34f127a 0x28b439582730302 0x1f2c4d182970d4e) (w 0x188c035824f1146 0x1ae451884b0daa 0x302a36ac5bb118d 0xa5c12786a71186))) (q (q (w 0x1cc093493b8f96 0x14842af8340927b 0xc0c3a149a389ce 0x27ee0ae877c93a3) (w 0x9d43958c011249 0x32c14b824f0d4e 0x5744fd87cb00d6 0x764443406b82b2)) (q (w 0x216c1d0806a82b3 0xe24190406b9146 0x1ae001806a82bb 0x74a1d0c5930519) (w 0x311446f48a38536 0x12dc5fc49fb8ec6 0x28c62c585f2945b 0x188c50c88a51671))))) (q (q (q (q (w 0x9545a548a58b86 0x238414585931433 0x1140c94a358336 0x14843e187748327) (w 0x1ac3be8a478ee2 0x37c1f588d494a7 0x2a2e023822e91ab 0xc7c4ba8039082d)) (q (w 0x170c3a588909543 0x2a9e0d081de8e97 0x163c14785451299 0x2c9c51885f30b1a) (w 0xbac32f494d891a 0x1f1e0b887c69463 0x2b0e3b681710c75 0x2b7e2a1831b09ed))) (q (q (w 0x25362cc82a71299 0x229415781a105ed 0x994123828d051e 0x1dac20c894d057e) (w 0x1ac3b88775091a 0x3fc5298599054e 0x99c2ab8ac2914b 0x12bc17f85810c02)) (q (w 0x40c0808153133a 0x1c5c34d88950472 0x188c3c0859d0e46 0x1de43b48005114a) (w 0x192452987750ed6 0x99e529859f0e46 0x99411c85ed1119 0x192438b86cd0d36)))) (q (q (q (w 0x1dac529859f0e46 0x2bca2f6c2670ed2 0x1e04452c99d095e 0x99c2f682bf116e) (w 0x1b340358771091a 0x1dd42cf8717112a 0x1494458426794a6 0xa7446787008bdb)) (q (w 0x17c39847018336 0x77a2efc5250bbe 0x189c2f6494d842e 0x294e0cd8bdc8bdb) (w 0x2b0e273817f12e9 0x2bce24684950f1d 0x1cc6188830d0e61 0x188c40f874b1949))) (q (q (w 0xea45e1481f891a 0x23143c080d181a2 0x12b21d4c06b0ee2 0x1c5c44a82ed095e) (w 0xa4a256c2670b36 0xb74462c8e104aa 0x188c45b881f0e96 0xea407f84ad0f02)) (q (w 0x99c0cd8767091a 0x2ea21d4c06b0ee2 0x992256c2bf05fa 0xea43ba481f8492) (w 0x147c2c9828a8753 0x21ec191854d05c6 0x225420e8421115e 0x277420d48af8d9a)))))) (q (q (q (q (q (w 0x2776300887b0a9a 0xea43be85ed0ee9 0x2a7c4b6426784ce 0x2a0c2c5858f0b66) (w 0xea62d986cd112a 0xddc00a80190615 0xa422f6c31f0636 0xc4c5cc4a83834a)) (q (w 0xc14183841a953f 0xc1e02f8290860b 0x22c2580c4af115d 0x17b2380c5250e02) (w 0xac416e4b0d8abe 0xdc01880a885bb 0x2cae1f1841c964f 0x14318864f01a5))) (q (q (w 0x8bc47887688c63 0xc8c3188023003e 0x15fc05a81030836 0x1de427d899d114a) (w 0x225453d86cd0ce6 0x166c39184af0e2e 0x18dc08187d8845f 0x1ac1178266972b)) (q (w 0x291a117c77d0f02 0x1dc2117c22f00d6 0x1dd4117806b01a2 0x8be25b85ec81a3) (w 0x99e084829b17e1 0x138429d83c91915 0x16ec58445ef8bde 0xbe41e685ff10f6)))) (q (q (q (w 0x96a523c895095a 0xea45238c491966 0x1e1c11c8c49095e 0x1c7c324870b04ce) (w 0x6942cf87230e2e 0x6c3cd87970082 0x123422380050f3e 0x39c07580db0196)) (q (w 0xea606880e70f26 0x1a0a3cbc0ff1149 0x1ca41b54683888e 0x1e143a486830036) (w 0x111c20b841107d6 0x3fc580871686d7 0x1acc147859f0dba 0x66c14d8b371272))) (q (q (w 0x14ec2748a488d07 0x32cc17f46b3968a 0x31240b386b3057e 0x1b7435f830f0472) (w 0xfac2c8858d0d7a 0x17b41e084d88d67 0x1541aa851f0792 0x4240d2812700ca)) (q (w 0x1e1622384170626 0x229249cc0371115 0x8e460f8631016a 0x1e1435986dd0d7e) (w 0x1b3444a89470e16 0x10c34d86730c92 0x1c8c38b87210e3e 0xf6c002806b0b3e))))) (q (q (q (q (w 0x165434183130b22 0xfac1f4836b1272 0x123422384170822 0x49c036875c8087) (w 0x24e4021872b103a 0x10441f583e906d6 0x10e2468447082e 0x320205ac2390e99)) (q (w 0x1e621b5c29b020a 0x291a341c19b0536 0x267417f85b3058e 0x1ace44a84af05da) (w 0x126c34187df0472 0x1a6c42380050f26 0x1e5c38f870b0e46 0x167c38b86cd112a))) (q (q (w 0x344021884b109e 0xf1403140438752 0x1bb21d4c33b0a3e 0xbfa3ccc0db01d6) (w 0x1ac45d4a47979e 0xc7c3774b0181a2 0x111c572871d07d6 0x1c844a3878501a2)) (q (w 0x1c742cd859107d2 0x111c24687fd1602 0x10e02187f501a2 0x2efa120c9ad0481) (w 0x1e161bb830f0616 0x32c0d9890b04d1 0x242e096812900ca 0x344021852112f9)))) (q (q (q (w 0x22543cb86828087 0x20d42cf87170d9a 0x14359468380d6 0x1c2c391869b105a) (w 0x8e42cf87170e3e 0x1a0c3ed883500d6 0x20c4035882915e6 0x8e44e9468380d6)) (q (w 0x10c34187f08f2f 0x2d6a341c06b01a2 0x20a4341844b0c4e 0x1a0e068806b0086) (w 0x2bce24283e9081d 0xaf2580c5830835 0xfa42cb4b098272 0x5a40b583771733))) (q (q (w 0xc3c07b84149753 0xddc00c800f002a 0x10525d6c5430bda 0xb725d7c4f718ea) (w 0xfa45c1889b16da 0xb76223848d116e 0x147a45bc4471155 0x68e2b181a30676)) (q (w 0x16ba5a5c5231695 0x12345b44bb78892 0x28ec5794b69888a 0x2e145df4a3b8b8a) (w 0x2bce24685ed175a 0x545c2c377061d 0x2354348858d195e 0x12342f68af3177e)))))))) (q (q (q (q (q (q (q (w 0x2eb625e8c9295e7 0x137a5d5cbab0c35 0x15345584bc5897a 0x2f3e07987629563) (w 0x7c411f4bd98ed6 0x245c2bf86c097bb 0x1c2c55885748d83 0x1d2c29d859d0e3e)) (q (w 0x213c11c87bb1122 0x126c3c948918fbe 0x32c2448c891122f 0x13ec511853b0a52) (w 0x23b44e94ab18b32 0x8e444882bf17c7 0x10c4224bed8fbe 0x22442fc853b1446))) (q (q (w 0x1c2c12c87df0472 0x1572448c59d0e3e 0x22443fa455d81da 0x1e4c24d86b90bee) (w 0x4045ca489197da 0x29e443147d98fb2 0x13e4273852894f3 0x2c7c1a84b9589ee)) (q (w 0x2fb6436832b07b6 0xc625f8c015061d 0x861a9834f0042 0x2fce18f817f0ba9) (w 0x13c25fbc02302e5 0x3443bb4a6594ca 0x12bc2bf886c97f3 0x267644a86cd133a)))) (q (q (q (w 0x2eba605c5a30e2e 0x12bc36049f193e2 0x54c0ab89ec981f 0x129c4364c1785fe) (w 0x15d41e6864b07c6 0xb1c2fa853b1916 0x8e460b82bf0582 0x1c5c36687230d36)) (q (w 0x30d62d1871f0e16 0x245c42285c31016 0x224431687df0fea 0x24dc3ba4c538b32) (w 0xb74126493798a6 0x2f0c3a58543116e 0x28dc360474b891a 0x1da4223874b0fd6))) (q (q (w 0x170c2f74a37891a 0x17bc343847c98a7 0x11f624688ab09c2 0x78465a45ef888e) (w 0x2ac45118b8f1616 0x17bc558c54f0762 0x1744223823918a6 0x1c2c38b8895091a)) (q (w 0x30d22f7c5a30e3e 0x2ac400287810b86 0x28dc2f7876b0472 0x1c5c38f88950e16) (w 0x1424685d10b46 0x26743f545ef926e 0x11f23a5c7690e96 0x1c2c246844718a6))))) (q (q (q (q (w 0x11f635c87630e3e 0x2e3c25183c909b9 0x1d2c23e854f0d82 0x1c7c3858717091a) (w 0x17be49b85ef0b46 0x288c2bc837f0ced 0x2fbc0c882370cc6 0x12444382e705d6)) (q (w 0x269c2848b0b0afa 0x1fac1d8854f0f62 0x23cc19587d70fc6 0x2af44364049912a) (w 0x1ec45c785830792 0x13c42c88bbe8323 0x322c1a7853b0626 0xf9453a88e48e97))) (q (q (w 0x27b45f6858307c6 0xf3426c84a310da 0x6442a8874b0792 0x1e04195848d088e) (w 0x251c38b88f30d9a 0x1c7c3858af90e42 0x1244ce80050b46 0x168c38b871f0e16)) (q (w 0x166429485ef0c46 0x111c3bb4049926e 0x646246862318a6 0x203c24686b30fed) (w 0x216438b823910a2 0x1a6c38f870b0322 0x1243f085a30e46 0x1c0c0a24191926e)))) (q (q (q (w 0x2bc04a823f05b2 0x26c03683cf0152 0x2f342f687650eb2 0x16441f4831b063e) (w 0x644076889b15ca 0x16642948777088e 0x24dc02487bf091a 0x235459b86dc8093)) (q (w 0xa6c223879f04ce 0x17be11b8a228323 0x4940828bf30dd9 0x1e6414d875700f2) (w 0x2d12359c7070f26 0x23842a2879305b6 0x1dd442785c30d66 0x2b92359c0490f76))) (q (q (w 0x111c45b82dd0bda 0x2f0c2a2848d0c46 0x3ac00a87848e07 0x1c0c45b82dd01b6) (w 0x150c2468623088e 0x186a16ecbc30a8a 0x188c2a182dd0aee 0x1d9c47085c31786)) (q (w 0x15de5e182dd0a8a 0x1acc2bb81910f01 0x315a0c8cc0b0092 0x15de2a788f3112a) (w 0x99c46a8b370dd1 0x211414d84470f2a 0x1260c880490eee 0x11f20c8c2eb05fd)))))) (q (q (q (q (q (w 0x99e3b487810c46 0x11f6009816b14a5 0xc32359c5eb1839 0x146428b8853034a) (w 0x14ec2ba854d0eae 0x1eec27386b30bea 0x1ace2cf871f0e16 0x6840ab81530a65)) (q (w 0xb6c49882d305fe 0x218437642d3857e 0x165430f88530946 0x238420a854d0eae) (w 0x14ec2a284e90aea 0x139c39787bb0bea 0x1acc16985c30092 0x1c8c34d87bb0f26))) (q (q (w 0x1c7c38587170d9a 0x224411c872f0b3e 0x170c27387df01a2 0x1e4a169c0490086) (w 0x34448b82d301ce 0x13bc13c42d38092 0x42418744e98bea 0x24942cb872f1436)) (q (w 0x1a9c12782970bca 0xb4c3dd84e70aba 0xb4e3ba80491122 0x344021829b1469) (w 0x139c29188fb0f76 0x1c437644ef8092 0x1dd415082450df6 0xb4c2918ac309de)))) (q (q (q (w 0xc7c27b42458092 0x34416e804285a7 0x68c49240438092 0xa5c0e441a38616) (w 0xc7c2f684e90346 0x16342ca83eb07d2 0x111c076889b15ca 0x26620d1c48d09ce)) (q (w 0x1d8a16ec31f11c6 0x12412280430346 0x13a6122804305b2 0x2292169c18505a5) (w 0x1c44a86cd0202 0x13ec10281930cc6 0x14ec2758a48800f 0x1c0ef85c70bea))) (q (q (w 0x6b403480670312 0x139c13382390366 0x1c5c0b6848d0092 0x1c7c38587230ce6) (w 0x6043b480050b46 0x68c2748a710086 0x2f3c02482450086 0x91402480430346)) (q (w 0x91402181a30ece 0x10c12240078092 0x221410d81ba8087 0xc2c0cb81df13fe) (w 0x10a0cbc25304a2 0x165a0d1c00706b2 0x22840cb84f30bd2 0x139c29188fb02fa))))) (q (q (q (q (w 0x2b0c0d18409107a 0x1c02185231142 0x148c20c847d0092 0x159a003c049000e) (w 0x10dc1108515077a 0x186c30e858d137e 0x8ec4c681b68087 0x34042817b16fa)) (q (w 0x127a024c2a100f2 0x5041c584d108d2 0x6e20cbc0b10296 0x1a2a0d1c17d052a) (w 0x217c31188fb11c2 0x148c0d187f9158e 0x14c43e2852b09ce 0x22c20d1c19b0976))) (q (q (w 0x16b2122c525119e 0x94e44282910c16 0x1de4221829f13c9 0x68c42342679076) (w 0x220c3858a510456 0x16843f187190e3e 0x2144133885b173a 0x16720d1c83b10c6)) (q (w 0x2a2428542678e36 0xc8c2168c550312 0x11f625d852f0a5a 0x2b1a274c42711e9) (w 0x2ce2277c7191106 0x10e4217450b8c46 0x2e7442d452587ce 0x256a299c29f11ba)))) (q (q (q (w 0x11045dd885b08fa 0x14cc423810d17aa 0x20ec43181a30ef2 0x225417685fc8347) (w 0x14b4298859f0e2e 0xb8c251860088fb 0xd0a299c29118aa 0x10cc5b283bb0a22)) (q (w 0xa342ca897b0862 0x1576221829f021a 0x14bc51989e510a1 0x624221829f0a5a) (w 0x14122f2c55d05c6 0x25ec28888511652 0x179425184350646 0x434297852d0a62))) (q (q (w 0x157417181890886 0x14be441885c8a0b 0x93c3fc85330e7a 0x63c42f8505051e) (w 0x434296829f0886 0x63c23e885a831f 0x11f62f6840e831f 0x1de2282c8991565)) (q (w 0x63e41d81a3031e 0x1431b82350c61 0x14c608682928347 0x14ce55d83a31601) (w 0x15760d68c5f04c5 0xf522f2c6231559 0x1462318c36906de 0x120426d46b3850e))))))) (q (q (q (q (q (q (w 0x1c0e05080a68df7 0x1fca383c0610525 0x6da38dc7f100d6 0x1b623a5c1bf09d6) (w 0x20523b2c00700d6 0x2a9a3c2c4f303f2 0x1e66273851f02ce 0x21863db806b0f65)) (q (w 0x221654a806b07e1 0xd0a430c70d10c1 0x2bda448c3b3002a 0x5400c83770616) (w 0x226e1e88b8707e2 0x1bea450c4b916a1 0x11ac26248b1896a 0x2862235c4350866))) (q (q (w 0xd1245bc4f302f2 0xcdc28b48cf8856 0x43c18548dd8abe 0x14fc5f548e38222) (w 0xb2c1618b7891cb 0x24de30a8568922f 0x18b23bdc4bb0ef5 0x26762fb85f50b86)) (q (w 0x17b450cc48b081d 0x1f0616687c09467 0x16342d98a5d0861 0x29262ca8b56946f) (w 0x9ec27b8475157d 0x61418f82dd1412 0x95c08780c885bb 0xc3c21740c987de)))) (q (q (q (w 0x1bfc2a04a09861a 0x22ec13a4a518cfa 0x96417688b5057e 0x294e415824f0472) (w 0x267c52985270fb5 0x2bbc41a86f31066 0xa7c4f3499f853e 0x1a4a4cfc829133e)) (q (w 0x148427a4a53953a 0x1a241128be494bb 0x20a2544c1cd0342 0x24724f3c29f13ce) (w 0xbfa2dcc5b90b6e 0x8e445a4a9d8592 0x149c17687db154f 0xa7c577897b106a))) (q (q (w 0xb2422589e71056 0x1fc441486f31066 0x2934210499f933e 0x21b24f3c6cd134e) (w 0x248a526c3e3094a 0x1dc39849238062 0xa6c0cd81bd1012 0x1c414436b86d6)) (q (w 0xb243e6473180d6 0x59c0b5851a8f9b 0x1fcc003871a955b 0x2ac624183768e37) (w 0x2aee0b581670a3d 0x5940b481cf18b9 0x14845034abd83b6 0x5ac0b281cf0ba2))))) (q (q (q (q (w 0x2b9614f870c957f 0x76c0ea829f0f91 0x2af4035840c8f93 0x4c0b482a304ee) (w 0x9de57287b702ca 0x10363e585f90f91 0xa7c3108bb310c1 0x1b5c34d8a9c8c43)) (q (w 0x1f261ee832b083e 0x1f2444082390d7d 0x3400b8bb30f66 0x303417187c50026) (w 0x1ece14f88fd01fe 0x1f3c3d986250f75 0x1edc20686dd0c42 0x1f2c13b86ef15ca))) (q (q (w 0x1d9c00b800d0026 0x26c438885fa84ef 0x1ac36c84490a42 0x9dc3df8abf0f9e) (w 0x59c3e58ae50f6e 0x5c3b381d502d6 0x1c3213bc013001a 0xa6c386440d852e)) (q (w 0x146c0ea89c68bf7 0x18860b3816b0a32 0x1b9c0b481cf0f71 0x4c00680170eca) (w 0x188c22084de8e1b 0x2e3c1e487bb0976 0x1c7c385870d0d7e 0x5c00687650dce)))) (q (q (q (w 0xb8c298470d8026 0x1884386859a8e23 0x59c3e785190a9a 0x5a4388462182d6) (w 0x124c558470d82ce 0x3400b801b0f67 0x5744d247b98026 0x11043dc84d907a2)) (q (w 0x17440b281cf0976 0x146c0ea89c7066e 0x59c0b585190de2 0x1eec009800d002e) (w 0x1eec25d868c839f 0x73c59787b98dba 0x59c28c854d0e1a 0x5c009800d02d6))) (q (q (w 0xdf20e7c7bf0c42 0x73c0b581670026 0x22ec13c41cf8f7e 0x5a415f82c90f4e) (w 0x2b145d8437d82ca 0x1f3c2cd87170d9a 0x5c28f83230eca 0x5ac3df800d0026)) (q (w 0x116420d462182ce 0xe04025470d87c6 0x2a4c29187a28097 0xe063e287ad0d02) (w 0x20bc3e4c5710041 0x1c8c34d82ff0702 0xc1be87191106 0x251c02586b70d3a)))))) (q (q (q (q (q (w 0xc8c38687ad0e42 0x59c0b587bf0a3e 0x1f3c2cd87170d9a 0x3400b80130eca) (w 0x54c21043818f8a 0xc8c310838102ae 0x1efc0b581670a3e 0xdf42cd87170d9a)) (q (w 0x5c00987650f9e 0x73c1cf8003001a 0xe044b8851e8703 0x1efc0b581670f6e) (w 0xe1423d43818026 0x27d4251868c8c43 0x4c00b800d0db2 0x1f3c56f8aa88d3b))) (q (q (w 0xf9c0b581650d3a 0x4c00b800d0db2 0x5c00686d90f72 0x59c0b487110026) (w 0x17e417b85308d3b 0x76c0ea816702d2 0x12ec3c541d58702 0x1afc4fc8c8a83b7)) (q (w 0x13641e4815d0a46 0x1eec25d84410f66 0x5c2d1871f0e16 0x5ac0b28013001a) (w 0x6c1fa8abb066e 0x1b74009800d002e 0x2aec19b869d03aa 0x4c00687bf0702)))) (q (q (q (w 0x2cba0eac1cf002e 0xe060b381690e22 0xe0436e8bbb0f75 0x1534009800d002e) (w 0x2cfc2518bde8703 0x168c38b88950f76 0x15340e78acb0fa6 0x1eea34ec01303aa)) (q (w 0xe2c1bb47118976 0x110445884df09b6 0x157c38887bb0c46 0x2b2c1c087cf0d3a) (w 0x1efc0e781d50026 0xc6c2e48ba886ef 0x15d429d84f70bda 0x5c29186bf0472))) (q (q (w 0x5ac0b28013001a 0x1f4a1c0c54d0abe 0x22543858381147a 0x1b642d087170e3e) (w 0x1edc3b280030f9e 0x5c0e781d506ee 0x73e3df8013001a 0x1a7c010856f182d)) (q (w 0x1ec420d83ad0cea 0x15f42bf85b70096 0x1f143d685db0bc2 0x1c8c34d80030656) (w 0x23cc36687191106 0x166c39089470e2e 0x5c00987650f9e 0x1c3423d4021801a))))) (q (q (q (q (w 0x1eb4280857d1202 0xd3c299837f0f8a 0x8429d84f70626 0xc0b5816506fa) (w 0x1b344798721128e 0x1d943e7859b0e2e 0xcac00680170026 0x13dc189834f0ad6)) (q (w 0x5ac0b280210a76 0x251c001837d0656 0x1d943e7859b0e42 0x3400b8277039e) (w 0x10ca010c7670026 0xf9c086868d15fe 0x5c00686d9087a 0x1b9c0e784fb0026))) (q (q (w 0x756009800d002e 0x1b9c3b3840d0f4d 0x4c00b800d0042 0xdf62a184f686ef) (w 0xe060b5852911cd 0xb8c206c2c91675 0x14cc1c087ce8a67 0x1afc2d087230d36)) (q (w 0x59c0b485310bf6 0x1b9c0e784fb0b32 0xfd4009800d002e 0x1a12009c25903aa) (w 0x4c1bb4169819a 0x4e3b382770042 0xd0a010c32f0c6d 0x112c2d741cf8766)))) (q (q (q (w 0x30c456b89a683ab 0xff213bc8950a9e 0x5944cd4377958a 0x170c30f416b82d6) (w 0x21e21c0c61d0c5e 0x18622b7c3150a7a 0x27e42ec45af8c5e 0x19d624784168bf7)) (q (w 0x271a342c4bb13ed 0x14844d8851918fa 0xe541c480b08d3b 0x226459e469f8642) (w 0x299c22087d08e1b 0xd9c1b6830d06e6 0xbfa388c013061e 0x1c445fa47658eda))) (q (q (w 0x4c1b3836d06e6 0x11de23b85dc8e23 0x15ba3d6c17304c5 0xc343e8456f88f2) (w 0xdb41b38a67061e 0x10ca3dcc01306e6 0x434009830f061a 0x145c11085688f7f)) (q (w 0x1f2e29087c58a36 0x103a3e7c54b09ed 0x11145d347d1891e 0x9c436c8bf5105f) (w 0xd9c1b68711152a 0x218612c801306e6 0x1baa43cca170f31 0x4c187830b02be))))))))) (q (q (q (q (q (q (q (q (w 0x75c15b8b1c9103 0x44e0898a269133 0x44c48f80f91185 0x2fd444c85cf15de) (w 0x1c44440888510c2 0xa641b6836706e6 0x4c187824f0b2e 0x2bbc37541138622)) (q (w 0x44c5fa87cb0532 0xd9c1b9830d0622 0x7ca089c01306da 0xdb43888a950d7a) (w 0xa66009837306ce 0x27223e5c1870f9d 0x2ffc27b87cf83ee 0x1b7417188b490c3))) (q (q (w 0x1bac14f8aef0522 0x8e43e581cd034e 0x2fd414c86bf0592 0x44c377830b0622) (w 0x1c4454a806b0db6 0x4c1b9836706da 0x248214cc4fb01fe 0xc4414c86e90a42)) (q (w 0x1c4454a806b0616 0x4c1b9836706da 0x22060f78a0e8533 0x22661ff8c7904c9) (w 0x11d40b689f90ca9 0x32c06788610aba 0x2e4416482391132 0x192445388830df2)))) (q (q (q (w 0x1b5c36786d30ce6 0x1f2c1958a0b03c2 0x148429386e90d7e 0xc0435e83111242) (w 0x44c37783dd0616 0x1c4454a806b0db6 0x4c1b9836706da 0xa7c57741138532)) (q (w 0x11143e8801a8533 0x1b64009830f0616 0xd9c1b68bf50226 0x1ec2089c01306e6) (w 0x111c20743018a9e 0x1b64375830f17ea 0x2a54089881d0006 0xdcc1b3836d0e22))) (q (q (w 0x6a188c0130616 0x1b645fa8311091e 0xdb43888a950006 0x2074009837306ce) (w 0x111c33a41138226 0xdce25a8b5e8623 0x622aec57f083d 0x139c19b859708e2)) (q (w 0xb4c5c48a708ceb 0x13da35ec4e7030a 0xae2374c26b12ee 0x2e623e5ca9b07d6) (w 0x6640db47d18b92 0x188c37d4899852a 0x1d6c2aa8ab28df7 0x81c33d4235846a))))) (q (q (q (q (w 0x288c0c948e7993a 0x7a40f681b3035a 0x29ec47381c313a6 0x199c3bc80050dc6) (w 0x225439186730d36 0x167438f870b0e2e 0x225438f870b046a 0x143bc859d0e2e)) (q (w 0x36407486e68327 0x7a608486688387 0x8d608281090dcd 0x199e039806d0dcd) (w 0x197646d88830cb9 0x19a61e783d114c5 0x223e20b8b67111d 0x11241f58b070db9))) (q (q (w 0x57c276897c91cf 0x2304151818511ce 0x21a43c08801106a 0x2c41dc80a682bf) (w 0x3ac017812e8773 0x230447f890a9183 0xa7c43582c90472 0x11243f5816d0de6)) (q (w 0x23064348781109e 0x21a4460852712f9 0x57e41a815f0f02 0x12d42f68a1914c5) (w 0x1e7a460c3e70972 0x239e41a878101ce 0x104c01e87d311c5 0x1f4e41a88e707ce)))) (q (q (q (w 0x238e1de83c10869 0x1f4c42788c113ed 0x10e442747d3906a 0x3a3e9c8350fa6) (w 0x26e2460c499090e 0x30c0a048e7866e 0x11a409e48fd8176 0x49a485c14b08d3)) (q (w 0x23fc466497791fe 0x111c4bb48cd82fe 0x9ac16e48ff81ce 0x52c15881f705be) (w 0xd4073886b0286 0xb74247884e85bb 0x1c2cf87191106 0xb7447f884e85bb))) (q (q (w 0xe1c01448ff9086 0x1a0431d80d50706 0x16dc023839f0ca6 0x24045628a631526) (w 0x121c535865d0bc2 0x208c43184750932 0x1c5c36687191106 0x1c8c33981b305fa)) (q (w 0x210c003886b0b3e 0x5b40af88350fa6 0x1044223884e8053 0x1b7405983eb0052) (w 0x23fc032876100da 0x210c3c080e705ba 0x1fac0af88350fa6 0x26440a540298f3e)))))) (q (q (q (q (q (w 0x39c46640478286 0x1e43b040d58f3e 0x1e0441a802901aa 0x1adc0d18a908053) (w 0x35631b83cb079a 0x22ca0afc0e71401 0x12d45cb42dd8796 0xe1e2738a5c8707)) (q (w 0x1042329c4431329 0x39c1884487890e 0xa7c22481288623 0xe405f830c8d6f) (w 0x104401888188073 0x123c1888b07025e 0xac42a382de817f 0x19841e8814b073a))) (q (q (w 0x71a158c4930116 0xb7e23183b50716 0x71a3e9c31b16b9 0x108a40cc3d1079e) (w 0x160c48b868f029a 0xdfc1e585d7123a 0x1bdc5c785750602 0x1cfc38282c30da2)) (q (w 0x30c42bb88b50e7a 0x63417682390a9e 0x24720a6c7f90fda 0x2c2c1e582eb05ce) (w 0x1d045c785751862 0x142447986f90e0a 0x13ec3f687af029a 0x1c420a6c2390a9e)))) (q (q (q (w 0x1ad44f0812d1792 0x1f540a687f3021a 0x13ec484897b0a4e 0x1ffc31288010896) (w 0x23a0a6c1d50c4e 0x2792047c3690926 0x112c0a687f71212 0x89e11380a0829b)) (q (w 0x2f92180c5550de9 0x108e2158a89138e 0x1ce207bc00901ed 0x5343b545778472) (w 0x62413b468f8fea 0x12bc64342778a12 0x1b462cd8717112a 0x13cc27a83931245))) (q (q (w 0xcf459646f782fe 0x1cf651981c68e73 0x2ccc0d54741896a 0x11fc1c183730822) (w 0x1fd41f388e70e7a 0x6ac21c87f48357 0x2b045c583428357 0x218e0d488d69047)) (q (w 0x1fc2113c3c5044d 0x110422387f30006 0xc57a87f2916b 0x71c23f84650fe2) (w 0x13443b5838b05be 0xb7c1e7874e85bf 0xc5420142df8fea 0x1196444887e8717))))) (q (q (q (q (w 0x1ff2466c8190e9d 0x119216fc2df0d1e 0x275a232c3b70766 0x23fe2a788f3112a) (w 0x2f2a2f2c4bb0bc9 0x1d4530491786ca 0x139c2918c129247 0x137c16f84da92ef)) (q (w 0x10ce19e843285bf 0x137e12b810f051d 0x1d024c8c0eb1471 0x10f41f3868d0972) (w 0x39c09347418fea 0x23fc5428b3c932b 0x269650e899b912a 0x71a4d3c7410ed5))) (q (q (w 0x4407b49b98916 0x12d425c81c681ef 0x274e2e48b6a9393 0xe724ebc31f14f9) (w 0x170c5a642438486 0x26e623f89b893f3 0x23a500c2250ad1 0x24aa507c00b01c6)) (q (w 0xa5c45f80d90302 0x139c29188fa917f 0xdc1ca832091f7 0x187c2c7828a9433) (w 0x42408286d89467 0xabc0f8894c9473 0x231a52ec1b7129b 0xb940a981571656)))) (q (q (q (w 0xf943a14a6185d2 0xf2c5304a6387c6 0x1c5c3668803105a 0xdfc391869b153a) (w 0x1c2c2ba853f0af2 0xdfe11c85a30e3e 0x1f064a285810f81 0x1c6444187230c92)) (q (w 0x1f963f2839c94fb 0x2a8a542c4470e8d 0x18d2548c9710776 0x1462549c2e905ca) (w 0x9d414188e11402 0x18fa551c24f0692 0x2aa61278275050e 0x2734558c2250525))) (q (q (w 0xabc5514abb8342 0x139c28d8293077a 0x16340e88017049e 0x31406083ef07d6) (w 0xabc14182749547 0x9ac50342af849e 0x139c1a4886f05a2 0xfbc1f5858d03a2)) (q (w 0x2a8c28c4349818a 0x139c0608349055e 0x165c48c864c855f 0x5c273824f055e) (w 0x281a1a4c1d103ae 0x2aa405d886f04de 0x171c15982b70692 0x74415785970572))))))) (q (q (q (q (q (q (w 0x2f4a157c24f09ce 0x13cc0ff827901c2 0x139c0d081df0302 0xd261578017049e) (w 0xa4c2cb86111401 0xef412780bb0182 0x139c1a485190a36 0x13cc0ff8278940f)) (q (w 0x43c4b84aa38302 0x281c55181df1576 0xd2428d8519077a 0x139c0088017055e) (w 0x2f4c4cc4017849e 0x6941b642af830a 0xabc655851b0f8a 0xabe00b824f09ce))) (q (q (w 0x17c19d8abb0ad1 0x93c0d2851b0a32 0x1ac373434989ce 0xd2600b83490db2) (w 0x2f4c55d892504f1 0x139c1a481851366 0x4c1578297049e 0x152c16881de855f)) (q (w 0x2f4c18e8aa304f2 0xc340c284f509e6 0x145c4e68167034a 0x5c12784e70a32) (w 0x31c492820a82cf 0x1ed42e1856111c2 0x93c2738bcd055e 0x614190420b82ce)))) (q (q (q (w 0xda42a5892109e6 0x139c48c859707e6 0xabe1058017049e 0x139c0c08bd31545) (w 0x271c28d4349849e 0x1b660b384e7034a 0x1b64186836d0f89 0xd24157801709ce)) (q (w 0x13cc18e854a855f 0x139c157818509ea 0x146a105c3490416 0x6842b18abb190a) (w 0x59c12784e70416 0x25d418541678026 0xc340c2820b89ea 0x139c28c8517034a))) (q (q (w 0xabe0b38013002e 0x82c36cc1850225 0x2a8c20484f48417 0x184447085970302) (w 0x17c55d8293138e 0x139c10581a50a36 0x59c0098017049e 0x5c1054167855e)) (q (w 0x2882105c01309ce 0xb442a542af867a 0x29fc18e827909e6 0x1026273830b0076) (w 0x102427a81850e21 0x2ab40d0834903be 0x82c00b824f0a36 0x10262738167055e))))) (q (q (q (q (w 0xfb42cb85e90a95 0x2f4c18e8279001e 0xc340c284f509e6 0x82c00b824f0692) (w 0x102419b84e7055e 0x5ac5b1401782ce 0x82c00b800d02ca 0x362738167055e)) (q (w 0x151c2a188e10b9d 0x32200bc369056e 0xfb44a0416784de 0x3c18e837c82d7) (w 0x8e40c9420b830a 0x1e0431b863b1532 0x1403480670e86 0xd441a783cb0ed2))) (q (q (w 0x1c844a38719114e 0x2cc189877d0b46 0xd261e880ae8327 0x4ec24e899d0e8e) (w 0x23640ef863f0446 0x13dc0c0826b04de 0x150c03f82b70326 0xa5c14985970f6a)) (q (w 0x137c08783ef0032 0x139c0b5820b0e22 0x4c2918521049e 0xcf400685110646) (w 0x64e20c818f066e 0x173c470818118b5 0x18fc14985970262 0x139c08783ef01ba)))) (q (q (q (w 0x222a098c013049e 0xc7407784f7072e 0x22c098830d030a 0x144400984e70e8e) (w 0x4c61b4833d001a 0xb4111cca90e8d 0x151c1c6827906fb 0xc7427b86e90612)) (q (w 0x10b41868597030a 0x139c1458293021e 0x14440098523049e 0x64c098833d001a) (w 0xdf44db82788813 0x5c2cb83ef061e 0x13ac1848547071a 0x4c291824f09ce))) (q (q (w 0x64c098833d001a 0xc7427b40178812 0x137422a4131830a 0x137c00982850b4a) (w 0x60427b815d0722 0x2b3c2e788e10c26 0x1c441f78597056e 0x93c27380170262)) (q (w 0x3428880130a42 0x10240c98369067a 0xec5c484f6802f 0x32ac0c28999148a) (w 0x4c12784e709be 0xd3a1bec00d0a22 0x10262d18721128e 0xf242f4c0ab0e8d)))))) (q (q (q (q (q (w 0x7c4050877d0812 0x119c0a182e1039a 0xec2cb827908e2 0xfb41898a190062) (w 0x61400784f70b9a 0xc8c290824f09ce 0x5c19b833d001a 0x59c27b44098326)) (q (w 0x1c4419083ef0cea 0xcf412784e70812 0x59e0c9801706fa 0x13ac5c48c4504f1) (w 0x34127801702ce 0x1c4200bc193067a 0x1a9c14b816789be 0x64c00b87708327))) (q (q (w 0x5e0068511067a 0x1a9c14b8a39051d 0x34288824f0ee2 0xa5c48a8caa8327) (w 0x1e421bec24f0d4e 0xc3b9440980d6 0x18de290877c8b9b 0x14441be863f8b9a)) (q (w 0x64c00b800d0026 0x1fa452087ea802f 0x1a6c44a82ff0472 0x1c2d187230e2e) (w 0x73417188e10efa 0xbfc0ab896c8327 0x1c8c38b869b0d9a 0x1484273877d0b46)))) (q (q (q (w 0x1444009837d0a1a 0x8ac48ac24f001a 0x17c4b883bf0452 0x148412781930526) (w 0xdf400b850d0a46 0xafc00680130a22 0x2d40fe80aa8327 0x1cbc159891503be)) (q (w 0xecc35e830d00fe 0x17c4b88365077e 0x139c145829304da 0x5c5ee82bf049e) (w 0x2494291851106fa 0x64e00680130326 0x1da21b8c3710ef9 0x64c17183710472))) (q (q (w 0xdf42918521057e 0x64e00680130a22 0x123c1b8c0951951 0x25642298747082a) (w 0x276c35e84ed0302 0xf6c1b283b304f2 0x17c20f8971144a 0xc8c290824f01fe)) (q (w 0x168c38b86cd000e 0x144400b819306fa 0x245600685230026 0xdbc13c86510b9d) (w 0xadc1278971144a 0x114c26880ae8ca3 0x276c46c8747082a 0x9e24a0c4ed04de))))) (q (q (q (q (w 0x15402d8941179e 0xf6c2cb82b70ca2 0x64c003852109ce 0x2454149828f002e) (w 0x4c288837d049e 0x1c5c3668bb1001a 0x14843be83230b46 0x34009851106fa)) (q (w 0x4c288837d0ee6 0xe5c0074193801a 0xade4eb82d308ce 0xc6c20a84990275) (w 0x1f2c33a847106fb 0xadc186810f1536 0xcdc1f38a250b2e 0x139c00b8193067a))) (q (q (w 0xdf200bc013049e 0x26720c9c47107ce 0x4ec16d85450936 0xf0426087990b9e) (w 0x11c421c81930032 0x2a6c3e589bd086e 0x5c0068521021e 0x139c12783e70b2e)) (q (w 0x179c1cb8b888327 0x275c0c282d304f2 0xf043078a00856f 0x69421b851f0526) (w 0x3d415b437d8222 0x1c440708192856f 0xf9c2cb837d056e 0x64e00b824f09ce)))) (q (q (q (w 0xade0c082d704f1 0x77c3cc81a11561 0xdf600b8013049e 0x60413c82d50275) (w 0x2a6c3e5847106fa 0x139c39780e1049e 0xacc43c81de8783 0x93c46588c308cf)) (q (w 0x1cbc07080170026 0x8e45f1449b89ce 0x179e3be87690f02 0x179a328ca3d0fd5) (w 0x5c1438013151a 0x148429183c1020a 0x139c39782b3001a 0x7f405346758936))) (q (q (w 0x2c03f867503e2 0x126c143851f044e 0x1d1c008801709ce 0x3429183c1020a) (w 0x123c268837083fb 0x276c20a84530916 0x7f413c84ed0302 0x64c290824f0e8e)) (q (w 0xf04082807f07d6 0x2c00680110a46 0x25411141fd81c2 0x114c245848f09a2) (w 0x13b40c089db082a 0x93c0fe82bf04f2 0x1fc1f581930a42 0x4429183c1020a)))))))) (q (q (q (q (q (q (w 0x256070800b001a 0x15a2070c5cb1519 0x2c320fec5cf06de 0x69428f81fd0b92) (w 0x7fc37482d30616 0x7440c0827905aa 0x4c12784e7039a 0x179a185c095002e)) (q (w 0x10542768279057e 0x93c2cb8523155e 0xdc6006852109ce 0x114c2478ad51509) (w 0xf1427689db082a 0x15a455c827906ca 0xdc40eb82b3047e 0x148c290851f01c2))) (q (q (w 0x64c00b800d0026 0xdc6273824f0b2e 0x1e6415986d904f1 0xc2c1b8850f034a) (w 0x165c04a8017001a 0xace14b84e7049e 0x17b454a84970829 0x1c3cc81df0ac6)) (q (w 0xacc2e285c7056e 0x165c0c980170026 0x32159c4e7049e 0xace14b82b30c6e) (w 0xacc461846704e9 0x4c12784e70b2e 0x19843a342b3802e 0x126420b8453159a)))) (q (q (q (w 0x2fc2170c2e11712 0x13dc170820b15be 0xfa42f6801304d6 0xb8624b85f484d7) (w 0xc2e1768b2f0efd 0xc3c00a863705c2 0x9e40c284eb0052 0x285c2b1829704d6)) (q (w 0xdf40ef854d0ac2 0x148412784e70f32 0xfd400b800d0026 0xfa42c680950326) (w 0xb3c3b140298566 0x107a135c16d04f2 0xa4c5c780ff0696 0x1e0428f88e10a9a))) (q (q (w 0x29640d68a3d0312 0x19cc36688950e16 0x1dfc39187170e3e 0x1da400385a10472) (w 0x139c13580130ee6 0x5c0068523049e 0xa415983db0326 0x9ae00685210efa)) (q (w 0x2d0a167cc230fb9 0x42413543718302 0x147c2b488e10526 0x5c009824f034a) (w 0xdc401481d706ca 0x15d21e0c4e70636 0x1a9c13544678472 0x4c15983c1061e))))) (q (q (q (q (w 0x139c18d8371012a 0xa2c1368b0884d7 0x75c2b485cb11c2 0x9b60d28013049e) (w 0x2b7c3be830b0f01 0x2a340ef8a1704de 0x69428f854d04da 0x3d407680f306ce)) (q (w 0x4c290824f04d6 0xd9404a8017001a 0x139c18d837106d2 0x9b64708a0084d7) (w 0xace2af87d10029 0x1dfc38b85b50411 0x1dcc3c080070b42 0x64c00685210efa))) (q (q (w 0x69428f82b30a9a 0x139c127826b002e 0x8260848a108327 0x64e1278193052e) (w 0x9e42a282d10051 0x3d40c282d30d7a 0x139c13581930226 0x173a014c095049e)) (q (w 0x115415c847115b2 0xfbc4de80c90b2e 0xc1278773012b 0x3d4087877281eb) (w 0x22fc50a40f58006 0x139c07a8297020a 0xa400b800d0a42 0xa5c104811281eb)))) (q (q (q (w 0x17320c9c24f0d4e 0x93c4cc81130222 0x9ae08887728413 0x13dc1138b270e8d) (w 0x14ec1358113030a 0x15345c785750792 0x139c10482870a3e 0x1c2c11c8003002e)) (q (w 0x3d40c9859b0e3e 0x6844a987628413 0xafc17f82e30526 0x8e4009824f04f2) (w 0x147c136829284d7 0x44c03281890752 0x6140c081b3035a 0x4c12784e702da))) (q (q (w 0x64c104826b002e 0x1c8c34d867301ea 0x285207ac2390b36 0x43c04a88bf052e) (w 0x34290824f09ce 0x285204ac029002e 0x82612788c30f1a 0x264c30c84bb0c5d)) (q (w 0x23842e582930a1e 0x4c290824f06fa 0x64c3b4426b801a 0xc07a87dd012a) (w 0x1dc204ac00d0a46 0x1dc207ac0290326 0x3d601480f5020a 0x3d410482970ee1)))))) (q (q (q (q (w 0x2560148013012a 0x15d417f83cb12bd 0xa4c2a682e3171e 0x311402081a50a3e) (w 0x32c12780050efe 0x229c391869b0472 0x168c38f870b0e32 0x3640c940f58ee2)) (q (w 0xdc41ed896684db 0x157c308824d0b2e 0x2cbc3f5832d04d6 0x147c149854d05c6) (w 0x229c3c38b17034a 0xc2cd87dd0e32 0x139c07a87db0fd2 0x148c0148017049e))) (q (q (w 0x25413680cb001a 0x1dcc0888c4481eb 0x9b407a87710006 0x44a04ac029012a) (w 0x285206ec0dd01de 0x3be0c988bf04da 0x1cac07740f5852e 0x3429086a7052e)) (q (w 0x148404a80ef8efa 0x14840774095801a 0xa1c22d40ef801a 0x22e40ef426b8342) (w 0xa1409c84f70a8a 0x9e413980dd0076 0x9ac28f8563124a 0x44408981850416)))) (w 0x4c12784e702d6 0x9cc095002e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,67),(3,139102516093015),(6,15571148981),(7,119860593524869),(9,163),(10,119860593524871),(11,15503777973),(12,119860593524883),(13,85771705958532),(16,14647178704324095262724),(18,9408979012007553679517),(19,126033652911562739270451205),(20,15503892661),(21,66498889919007499012456581),(28,7342610376390283010182),(33,9445881505704490549398),(35,76170444013856571673182348),(36,6678482549341814923397),(37,180326148710470),(46,972878685790216327),(53,16979255381),(64,92369178460297),(65,11879645328),(70,66498963638429799104528517),(71,8301958157414505267333),(73,108313439240333),(74,16913326261),(90,11275468849),(92,1135026966690889852),(95,557138307531822040482724389012),(99,117661972979867),(100,118207835963539),(104,1139537711398584407),(106,63140865363451731933322088542512398340),(110,99516339626118),(112,631425288654138442612059979938),(119,15503630456),(122,127005740966038),(123,810733705035423879),(137,9798992004),(152,1062973770632175749),(153,8080475631340185878675),(156,1040449723570512018),(164,7564052382712138514580),(166,1121520014354227252),(170,1540287703248683031),(172,115465624213971494951698470),(173,15089819494550180372486),(174,116562259910788),(175,8302007727800892760217),(176,26643054691),(177,27381252195),(179,968375086095581316),(180,14647097636781151133702),(181,1139534965237276850),(185,1315075283132653572),(186,1315079681447600132),(195,810742502202318980),(197,1035947774888738918),(199,876630),(200,1441221703773847599),(201,127005740966034),(203,41875083675052245073436103541651505288),(206,70126220951325228144033927),(209,309517049787010546424902369284),(211,1035923583082487942),(213,1040449725718233140),(225,7896021699202881994838),(227,981897982156111924),(228,101167217795220),(229,1769972931565568044),(231,126457864577158),(233,9408668234492650209430),(234,140754200305817),(236,1612356293946564646),(237,1148557009174143191),(238,15237839349687421558878),(239,102266259734690),(242,9335070436322008604836),(244,99517144965255),(249,1121489223062052949),(254,9372081034555299414190),(256,8744603462786566275220),(259,1720444882952634415),(260,828761848111349908),(261,9335070434673412186245),(265,130870278536229392593764366),(273,7674620246168259625096),(275,16040190086),(279,9408852910117872058565),(281,15237560077027937501207),(282,963854443031330902),(288,139650795970704),(289,71334888489512774304661644),(290,1148554809680666774),(294,981897982156013608),(297,631424684228144633746916950166),(301,38386863039906499495591956),(307,3121273),(312,92914571714612),(315,8377521586991541955645140290428998),(332,140204444491929),(341,98967322140813),(342,130870721258093759498174490),(343,1044962122311327879),(344,623989789441232856154700415121),(347,1139510223473844372),(349,1711436586065240109),(359,10921436354321060249608),(366,4575269962973801226306),(367,9445746397715736461364),(368,9335178530960543686844),(384,21104030009140724628202379155176013868),(385,32039855016569794759639046),(386,188022797295683),(387,896320791800758407),(388,16913375373),(390,896305396087570564),(391,950348591616016516),(392,1013427027301343385),(396,1459212463857246212),(400,116561924366468),(402,2576175536713327825017577018982453),(406,1148538315932745878),(410,12027736550504854511622),(412,8191327264457945718919),(415,126458200178887),(416,9408961004756541432034),(417,126457663250566),(418,126458200121478),(420,8301958167859664371848),(428,12148088980),(429,32039855025580842439712786),(431,32040297616812779986280454),(432,117110136447109),(433,15053020595190753755202),(437,8560329674634894262425),(438,932334193106534532),(440,1017926228882399405),(441,8302021240249378291847),(442,3910993494594889752580),(443,102763306898248045389381652),(446,1040433780652081302),(447,524924360053471703350053871657),(448,9408956501156377116862),(449,1013430327178879126),(451,136904701411492),(453,1531274456545730580),(464,124807321944214),(468,69823804943402543954854023),(469,68629144009654251201440942259461283910),(471,77076068471913219095765140),(472,227057674674255),(476,932341889620869256),(491,1148557009912176828),(492,14021056788617746849869),(504,981901280825409620),(505,981902380739747986),(516,139102583488597),(518,1441220604396478505),(529,628943666177883989524696465574),(532,972895731307806868),(537,8523368657784918950023),(558,1531276106215890964),(560,129661795582611912733114394),(562,77380661294731738014687439),(563,202317522370601),(564,121508518387858),(565,76775054659769705311027350),(566,122608030015634),(571,14020088513048997437500),(573,32039965719555534293139522),(574,8117549295912521187534),(579,8080646798916378140820),(598,13577943186409672802365),(623,118209849376915),(626,136901949825159),(628,977399330800861350),(631,1697925787183579189),(638,108209708004949294739423255),(639,99516943638678),(642,572025880273862750),(645,631425893818020033223885963426),(658,1013431976379195590),(663,229256563875893),(664,968378385436033177),(665,1441256892508053545),(666,1612345298024652847),(667,6247715075857482160860610263588900),(668,1531274456545263621),(672,1639378441399271468),(677,138554371571884),(686,1540298698364862486),(691,131407076245678),(692,139654017433774),(695,1711554783766814797),(699,4685968442363652587561),(708,1878068121400131634),(722,69823657410009289765077124),(727,77078319285482021759746238),(732,4612240021110173220910),(735,140203303690415),(736,17181909161),(743,1144052860663316666),(746,59243416400319521383055493),(751,9187519004480455909527),(754,9408979014756534509774),(756,7674638251770004996232),(758,119861063303365),(759,1657394489109307437),(765,114856291674506783622119516),(769,14094924830806597419078),(784,32947139713126520442175554),(792,14698553488),(793,1040432680335081608),(794,1751958533056086060),(796,4612100396326377136148),(797,1823994134176776196),(798,1842008532686258180),(799,1049465721132875861),(800,15385147558008749203476),(801,127556503052325),(802,2150190453584585897409895756611588),(803,6896326306411165735022234807320596),(804,3547445),(805,33551491928950896100589612),(806,9371990951566763212966),(808,14094456478986815594536),(809,1121523864993964185),(810,1711436585126035509),(811,1747420847360221188),(812,3219749),(813,3252517),(814,15385147558008749203492),(815,1720444884831682607),(816,8301958157414907936913),(818,3252519),(819,7895895594564756512854),(820,9371959419221404950654),(822,572025877991956502),(823,3449129),(824,99517144924293),(825,3547433),(827,14499618272979467206722),(828,1783483730447679532),(829,1819512527466643500),(830,1842030525603495980),(831,37480611536681379444654146),(832,14942340130748496445506),(833,1144053409076641879),(834,1148541614467752086),(835,9445872495206566863053),(836,1040435979876663446),(837,1153061709319749822),(838,122060220833945),(839,16711581748),(840,990910679572783237),(845,3547457),(846,75264155684709945279103142),(847,7822306793146197016708),(848,15053034108739421585474),(851,12147957893),(852,202324166713454),(853,3449161),(854,3481929),(855,923346238124040346),(857,8781695141208057651351),(858,1035946675980648595),(859,1121513415472496788),(860,1153060607123431581),(861,188022327492615),(863,756685010740740136),(864,69825901346903),(865,1333091880732508167),(866,1531305793096949828),(867,1139534415213011077),(868,103366442524836),(869,1657385140776935433),(870,3383639),(872,572025880273805399),(874,2576170584952838601561957374214188),(877,1134987379439861884),(878,1143994578694602878),(879,127006747730084),(880,563016480049553468),(881,13577362136837067915312),(883,963850593599782998),(885,83572682702980),(886,123155101302916),(887,810728206269186100),(888,80274013601924),(889,139104932864153),(890,2535563671855448907461402672087084),(891,9298203972520327323781),(892,3481959),(893,9408979012007554146520),(894,37480722203628425615786028),(896,136904701190294),(897,62266173747773407411372166),(899,896320791397974151),(900,3023157),(901,3481969),(902,69827109380190),(904,118207298977924),(905,138548934582325),(906,51177427936563469212387987540404125700),(909,1139528365549494324),(910,9335065929974743187604),(914,51177427936563469212387987541813526534),(915,1117012568181407864),(916,887298197302730884),(917,1116976830361927800),(919,137454121820307),(920,139103254290519),(924,1040450275608535175),(925,1148541615004549255),(926,557138912105542943020330418228),(928,968391029953863732),(929,54500497985452321573822414011513323526),(933,8744585450038129639560),(936,544968543817842708),(941,202316515500080),(946,122113314174700369677254702),(950,1819512527668027438),(951,828761848245551251),(957,1148557008301646014),(961,572025877991931974),(962,8707908162161353228429),(965,1148557009174143198),(966,9408668237791386419350),(971,175930383761449),(976,1153060606586691772),(978,140754200232117),(980,126451018555440),(981,7859069664260307075112),(982,762659317998474124383754715140),(983,1035926876180766772),(984,1612349146651181143),(985,1013431426018992285),(986,1148557008368713906),(988,972895726811005060),(990,9445872500154570481852),(991,7969961797884849471620),(992,14020912673427523215401),(993,1139547610493493461),(994,9371990951566763475142),(995,732949363068061302342146899973),(996,99143871189497900087951409),(998,563016477431971876),(999,990887036851560596),(1001,1013428677710028948),(1004,14648255077280830210052),(1010,584376010969011970168549965992),(1015,14942340133497879494722),(1021,945862663279975253389777682526),(1026,1035926878865449012),(1028,1044928033289609351),(1030,32039670540121858879045636),(1032,98966516506685),(1033,1153058409375604949),(1034,8707908162161353261224),(1035,63777626147688221615734916),(1036,8302016732799110881332),(1038,1116972980930379896),(1039,1387141674538803220),(1040,954862087519248519),(1041,77077507502626044578029774),(1042,139104932397096),(1047,136904298897577),(1054,12617949353),(1060,208915598770235),(1065,8117414155484079988869),(1070,208915598762037),(1072,8338919220998489481364),(1073,101716168220724),(1074,83571340443700),(1078,1540287703718486098),(1079,104465954152598),(1080,6936804533563372576901),(1081,1720444885033271358),(1082,74959046177398833338679416),(1083,779213455781740692),(1085,1720444882952806462),(1086,810732055700734004),(1087,9408812373322977894598),(1088,124257968726189),(1089,3416445),(1090,9335034403677772824780),(1091,1720444884832018494),(1092,1153061708313116883),(1093,8117549263472565567628),(1094,1540282755446104086),(1095,77380587629354832205881492),(1096,1035947775090065607),(1097,234198726703366148),(1098,3383679),(1099,32038969473756369778688004),(1100,6678514081137014407303),(1101,626465669999504546960073957460),(1102,3121473),(1103,977373488384475176),(1104,9445746394417134690449),(1105,9408614189647384486038),(1106,1720563082667417622),(1107,3416405),(1108,2287666510257906286612),(1109,1153045214430691535),(1110,3449173),(1111,1022608294704956338390071697430),(1112,9445872500154771898583),(1113,37480611536681379645997122),(1114,8302012213254752772148),(1115,631420755219230909291843362978),(1117,84122639433780),(1118,9445872513899069612189),(1120,995412629462950021),(1122,9408681745291330994326),(1123,262470492037476332793191841836),(1124,828760199313670279),(1126,1013429776953016372),(1127,1035947224662728838),(1128,104465953898643),(1129,9224371956933029240979),(1130,1139529467276009619),(1131,101715093651496),(1132,105015844151461),(1133,3416373),(1134,9408884439714182652111),(1135,1139511872942481556),(1136,140200551743650),(1137,1076479072627450006),(1138,51177813408810595619684113652467777542),(1139,8523409190731657134287),(1140,1153060607593250925),(1141,3449209),(1142,2629753),(1143,810740850182971444),(1144,15503769769),(1145,3383655),(1146,116010826121366),(1147,1139534415481462938),(1148,15384967400829514850324),(1149,139103724478633),(1150,846763051743076492),(1151,1860056472005165118),(1152,563017031751532604),(1153,1711489362825265212),(1154,972894631594459269),(1155,127558517137613),(1156,16711622708),(1157,56826376417833354746019980),(1158,7969822188495894020229),(1159,1445681871416770568),(1160,1445724208050700348),(1161,1333156202632519718),(1163,139653010940109),(1164,1148555905367113890),(1165,1153061709319880926),(1166,37782953658532082238308398),(1167,101167217877149),(1168,1135034664614461636),(1169,7674638261116860506245),(1170,1139514621721690274),(1171,210021687222397),(1172,9298203972522273767557),(1173,101167217803412),(1174,8560307158836116242568),(1175,1139538264241840292),(1176,1139514621251829917),(1177,13825794191),(1178,137454121795771),(1179,1076482920314036398),(1180,66498963746516190161420421),(1181,9408956469815530389624),(1182,7969682573058819367045),(1183,1121500771021668404),(1185,1711437685778513980),(1186,208915598884909),(1187,3514697),(1188,93098061454750995682852868),(1189,954848893044170887),(1190,105016045478050),(1191,968375086901174407),(1192,136901345706132),(1193,851279847053607069),(1194,15385147558010427047996),(1195,1044959372122628260),(1197,9408852906269715611798),(1198,9482765988851342614706),(1200,136901815607460),(1201,136901949825174),(1202,9297920205609078169724),(1204,1612349146650951731),(1205,1720444882952634419),(1207,1153061709319880894),(1208,117661570228358),(1209,68010121075103512023670824),(1210,1044959372659425413),(1211,127008022798471),(1212,7674638263315883761806),(1213,136904768684185),(1214,136904768659609),(1215,67707446749697457930748040),(1216,7674534665130284777605),(1217,210015244730462),(1218,69520245219349387025907865),(1219,136904768675993),(1220,828746454143238153),(1221,9150598491985956544632),(1222,6494042135699504857224),(1223,7674552683927042113669),(1224,7969952822022145908869),(1226,7969952792885087879304),(1227,9150598490336890331256),(1228,828761849185075333),(1229,124829560837006696595120190),(1230,9335169523762027266236),(1231,136903425990740),(1232,76473265944715673285705885),(1233,140204444541135),(1234,65289927034751441756282942),(1235,118211795648564),(1236,175925887369263),(1237,544992186337902630),(1238,17047216301),(1239,127558852591782),(1240,136904701427878),(1241,117657945956485),(1242,76170886807767536089759877),(1244,8302030245798761365556),(1245,1013430327178879174),(1246,118761685827731),(1247,138001461330070),(1248,140754200355000),(1249,33249260460539738727956502),(1250,109413756452999),(1251,139654017376430),(1252,8302039254097393516596),(1253,1612345297018077222),(1255,1139548160517439581),(1256,54500497985454437489163651991176626182),(1257,9445881510103007060174),(1258,7969822201691711414405),(1260,9445746396066469306525),(1262,7748727289405614060789395989651518),(1263,576949881743031782161312530582),(1264,972878684850667653),(1265,972894630654935133),(1266,136904701575352),(1267,1022615853111144877463259627542),(1268,572025880273715260),(1269,3088727),(1270,544992186069606422),(1271,8707854109071897624645),(1272,4787208281858330549579497157853352),(1273,5172482445883181336213251081650312),(1274,572025880273731646),(1275,1013431976379195542),(1276,9445881522747390787746),(1277,1139511872942440582),(1278,8302003208254521524360),(1279,1044962122310688903),(1280,139654017433791),(1281,130857387475110),(1282,162730472669192),(1284,67103352950414751847989380),(1285,1540287703248683030),(1286,9408852906269715513494),(1287,1013422626637553797),(1288,1040432680938946695),(1289,1612349146651090982),(1290,1144015472569794708),(1292,14228693133),(1293,101167217893526),(1294,3375225),(1295,108205649932928860409086015),(1297,1657394489109307440),(1298,7859209291242790887558),(1299,9408668239440653861014),(1300,1139540462862303355),(1301,1139531664621265005),(1302,1148541615004549272),(1303,55617155535879190158082183),(1304,210015244730415),(1305,9408911456361728376998),(1306,77077581330115491655917730),(1307,115461677011617815458734142),(1308,954847243776589908),(1309,77380587557297238369304789),(1311,138004548583588),(1313,860283745827127432),(1314,846777897163571333),(1315,96723400747701294988771376),(1316,972894631259168916),(1317,1130522268155822230),(1318,1540300898462031959),(1319,1153060607593250939),(1320,37480722275684918933962796),(1321,1445725307562344510),(1322,124804368728071),(1323,1531274456948449300),(1324,544961945942654984),(1325,1008928926910300366),(1326,472950223541155074972583215240),(1327,7969822201690033627269),(1328,846783026615504687086399119404),(1329,54500497978026192790541564128384065542),(1330,13577848597621748121680),(1331,119860593524888),(1332,131407076245671),(1333,208915598639163),(1334,1720444884831576111),(1335,77380661434362018496241826),(1336,103366241058964),(1337,9187491942746289111164),(1338,1612345298024325127),(1339,9482775003198496850098),(1340,210023767433310),(1341,210015244501051),(1342,1697925782552551465),(1343,108312969494662),(1344,77078319285482020820205758),(1345,1040435979876483207),(1346,123709622493328),(1347,1720444884026376251),(1348,1044962119492427926),(1349,56830500675521953608086827419430060040),(1350,631419243840446821342454792354),(1351,631424986680919950936589779111),(1352,9408965495159814340742),(1353,213862125658156),(1354,981902380337037398),(1355,1148548762098712766),(1356,1531274456948449348),(1358,1441220604396478512),(1359,1022438075987558469),(1360,8560307184677793996933),(1362,117110136283270),(1363,4686036001304657494057),(1365,131407076245695),(1369,1720444885033402462),(1370,8117490733720443977873),(1371,64382089111547529435299997),(1377,1044962121438535813),(1378,563016480049487932),(1379,1711436586065690677),(1380,131407076188294),(1383,1157563659545428159),(1384,981902380739747991),(1385,9335178530961348853917),(1388,9408852905719624155286),(1389,126457663250575),(1390,1148554809278398648),(1391,1139534964834541732),(1392,1540353673946349638),(1393,202315508604967),(1395,851279296895164548),(1396,569517707998579937305852821652),(1397,69521536635570077949935753),(1398,15053020595190955098178),(1399,1148554809278136473),(1400,7969822200040766210183),(1401,5192923324204827137583255054090392),(1402,999917878962176153),(1403,1139534415213011140),(1405,7969961822626411495577),(1406,1148557009174143166),(1409,196819494387791),(1410,1720444883556876350),(1411,972878684850651271),(1412,619035913110468662295442718866),(1415,6198813158030546354216),(1416,6789108968389319204997),(1417,136905037242564),(1418,972895731307823254),(1420,136904701427847),(1421,131407076384942),(1422,8486358059002610696360),(1423,990910679573217349),(1424,77380661294714143345311906),(1425,115464222261428490498195516),(1426,1035925232349929606),(1430,972895731307823239),(1431,572025880273862718),(1432,137454457340082),(1433,990910679573217413),(1434,124808395808902),(1436,77380587633858430155210914),(1437,175926021685289),(1438,210015244574814),(1439,1013431976379072665),(1440,9445881514501254799550),(1441,1017926228882333860),(1443,1067452079008948356),(1444,9408879933364501004454),(1445,77077544414110445611589794),(1447,544996034964373574),(1449,972895731106570390),(1450,633901772789696058665725083805),(1451,972894631594926228),(1452,1612420065151172678),(1453,140754200355032),(1455,999917878962176135),(1456,69827377963095),(1460,9445872513349314060436),(1461,9445881521098660233422),(1462,9335025395928627650713),(1463,1139528917520195737),(1464,66498963782544987180384401),(1465,1130525566757953671),(1466,990910679572709523),(1467,8302007728900203028615),(1468,2576128491667288936085707345477676),(1469,1008892638462648454),(1470,55617266207344130883035289),(1471,16040902799),(1472,138551150149807),(1473,9408852908469007302810),(1474,65894242622850078675615876),(1475,1013429776952729733),(1478,104466155503782),(1479,202317522141225),(1481,69521425955105635693084806),(1482,1117022463114674340),(1483,999919528296767638),(1485,572025879065714773),(1487,101166211055763),(1488,8560239617486827618436),(1489,140203236384937),(1490,7969889757333711667335),(1491,16711876777),(1493,846828367532620926256339894294),(1494,1148557008704381135),(1495,4787208281858330549579496553808040),(1498,828746454143139861),(1499,140754200207513),(1500,7969961814927749595271),(1501,1148541614467629209),(1502,9150292209824074612856),(1504,1148557009039925468),(1505,1148557009039925461),(1506,9445881507353825247439),(1507,7859141737249454194841),(1508,7969961814927749488775),(1512,136903694680233),(1514,1148554809278390456),(1515,1148554809748234424),(1516,117108190126132),(1517,1612345298024448007),(1518,103915728519336),(1520,14094753694022032130095),(1523,15973802153),(1524,1319590975911280644),(1525,6247145584145743035067464222392326),(1527,32038674249289998237229062),(1530,123159933731020),(1531,1315075283132653589),(1532,1139509671972618327),(1533,122060287959187),(1534,1153060608667254963),(1535,1067474069576982676),(1536,99517547618454),(1537,8191327264454321799303),(1538,1062977068563013765),(1539,1697926886695206991),(1540,1540282755446358095),(1541,69827109380183),(1542,12752191651),(1543,8523669591),(1544,103366241099940),(1546,202318663221295),(1548,9408965508355497230498),(1549,1067476821644869837),(1551,1333091880732368901),(1552,117661570228361),(1554,138550881722492),(1555,32040297801484556246286402),(1556,968375086901149849),(1557,9150648036531002441896),(1558,972878684850643080),(1559,77380587633858429484122274),(1560,1720444885033345086),(1561,227056332455986),(1563,7969952807728494739589),(1564,1477237308465479748),(1565,116561924366485),(1566,1013431426018943123),(1567,572025879065493552),(1568,15385134050510213890067),(1569,202317387915312),(1570,99516004081798),(1571,963883583310864535),(1572,1387137825308483604),(1573,1387177408666705956),(1574,972895729361297544),(1575,10920963408737201324040),(1576,9187491977934352736390),(1578,8191327264456402321558),(1580,9482761497347350061271),(1584,97318457409577),(1585,1711436585126027349),(1586,217710416355372),(1587,8191322751510926114966),(1588,17614197995917986568899588593723547654),(1589,1134991228871409788),(1592,1711437685778645052),(1595,1477228511097069575),(1597,210015244632123),(1598,1148554809748234456),(1599,462801633210459846175950331326412295077908),(1601,9298203972522206658692),(1603,1720444885033345118),(1604,175926021685293),(1605,202317387923497),(1606,1657385142253649997),(1607,262470492037476332793191866412),(1608,9335128966624020021405),(1610,9408956494009484279928),(1611,9335065932723052249140),(1612,1697925787183595597),(1613,180326282944580),(1616,1148557008301424797),(1619,9408915964910768808070),(1621,7342632901535245418628),(1623,1153060609606656157),(1628,9445854485756329459865),(1629,1333122117772058631),(1631,139104932864156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2534081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ae3b8806b0ee5 0x9b63ed806b0fb9 0xa40c9813904d5 0x4141354139812a) (w 0x2540148139021e 0xdc207ac0f50273 0xdf400c82d70f42 0x11542e384cd0972)) (q (w 0xfbc4de8597086e 0x4e407a826b02d6 0x3429080170052 0x64e273824f012a) (w 0x69428f8a010525 0x9ac0b5820b0226 0x5c014813901ea 0x64c273824f012a))) (q (q (w 0x17c426985f484e7 0x14ec23387688567 0x15342b189250566 0x1c2c21b858d0026) (w 0x12e421a85a30e3e 0x4e407a826b04e6 0x148c00b8029012a 0x2c22077c0ef001a)) (q (w 0x9e4141837d01ba 0xacc0c28a450a8a 0x6840d289250226 0x10d42c680ef0a3e) (w 0x5ac00984b9086e 0xa409c80f504d6 0x139c1278095002e 0x9e2077c2730326)))) (q (q (q (w 0x44c250818501ba 0x6840d28925185e 0x115452588e30a3e 0x9cc1b280ef0c5a) (w 0x3d4135816b0026 0x148400b80290272 0x139c1278095001a 0x185414940dd8326)) (q (w 0x82c08981a50a3e 0x3d4135816b0982 0x25400b80290272 0x3740c984e7049e) (w 0x82c07c82b681df 0x2eb431188bd11c2 0x3bc21a84550ef6 0x5ac0c980dd0b86))) (q (q (w 0x25409c80f504d6 0x148400980170052 0x36273824f001a 0x17c41c88ae703c9) (w 0x170c30a860b13f2 0x2b9c17040178a86 0x147c19e83f315be 0xa4c47088fb002e)) (q (w 0x69400684e70f6a 0x1132014c5430b86 0x142a04ac2b305c2 0x2b7c27b844d0722) (w 0x1464290809515ce 0xbd447088fb002e 0x150c2e1800d09ce 0x143457e844c81bb))))) (q (q (q (q (w 0x139c2798adf0a42 0xf5c04a40ef8a86 0x7dc5a540f58b86 0x37407780f515ce) (w 0x69400684e7067a 0x182421b40dd8a86 0x2562e185f1012a 0x2b7c27b869f013d)) (q (w 0x18c04a8ae703e2 0x5c14882a70246 0x26c428f8a8d0ac2 0x165412a80dd11e2) (w 0x69400684e70052 0x114a00bc0150a86 0x4444d884511786 0x150c00b805f0212))) (q (q (w 0x2a1200bc015034a 0x13dc155839d07a2 0x114422985ed0916 0x5400681090222) (w 0x69427389b111e2 0x20404f8062812b 0x206245839d07a2 0x10dc30a82a70521)) (q (w 0x26c4040845307ce 0xaac0d2851f0ac2 0x23c400684e709ee 0x27e38982628103) (w 0x3762cb86110525 0x9f4092806d0ead 0x3bc2618a8081df 0x102c20280dd0b1e)))) (q (q (q (w 0x111c21e81a50a3e 0x1c2c5c787de81df 0x51c3cd85a30e3e 0x3bc1ce83c9027a) (w 0x61c0e88081088e 0x17b427b8ae70556 0x26c44788015001a 0x694273851f0a9a)) (q (w 0x44c0098017012a 0x3be44189028103 0x2a7404886951116 0xa9c09082e311c2) (w 0x91c2c0828f0526 0x33406a40f58592 0x9941318b8f0046 0x1a6446d88830e16))) (q (q (w 0x222a07cc2c90d2a 0x212c04581211316 0xb8c148875d0efa 0x1e6c07a80f9153a) (w 0x5402080130472 0x216c40d851f0a9a 0x219c27388f10fce 0x340d289b10ffa)) (q (w 0x4e60d289b11062 0x115415388f515b1 0x3e454e419388a2 0x1fcc3ee88410472) (w 0x91c1718615086e 0x104508829111ea 0x3e60c781a50a9a 0x1e443aa849316e1)))))) (q (q (q (q (q (w 0x2e3a0f2c0031776 0x33412f88e501aa 0xddc32e85e10046 0x220c45387230c92) (w 0x168c38f870b0e32 0x2dc43c940238592 0x10401184750eae 0x79442687f5000a)) (q (w 0xc0c780f90242 0x64c002851f0a9a 0x69447889b109ce 0x209a011c00d0226) (w 0xf2c4148bbb14c2 0x1b343858a9d171e 0x1c5c38f8a7d0d36 0x1fc411c859b0e46))) (q (q (w 0x8c41687db1066 0x20409c80050326 0x541bc800d012a 0x26c44788013002e) (w 0x694273851f0a9a 0x42415340238226 0x238412a82930516 0x1584011854703be)) (q (w 0x139c47889b10a3e 0x44c00a81a5001a 0x17b427840238026 0x77a04ac5470103) (w 0x16fc0bc80f9918a 0x51a09cc5230dbe 0x151c07b89f10122 0x9544708415027a)))) (q (q (q (w 0xa9c4e2829111ea 0x11442f6848b0272 0xcf402f800d09ce 0x1d8a0c9c1a5002a) (w 0x151c26387851116 0x95413e81df0c36 0x27042df80dd0b1e 0x14841a083f301f6)) (q (w 0x64c22286250b82 0x540d2800d09ce 0x8c02f833d0026 0x2d1c58941938226) (w 0x1c042f681e5870e 0x340c98453089e 0x44c011805f067a 0x7de22387928327))) (q (q (w 0x7dc24c897f0485 0xaac0c381ef0a8e 0x16c02a8015001a 0x111c2f681130046) (w 0x26fc2d741f78326 0x13d42a3850d11c2 0x112422381f709ee 0x540d284e70bda)) (q (w 0x8c02f8013002e 0x27120fbc1930226 0x69414f852104a6 0xe4426e420b80be) (w 0x182c2a384f102ba 0x4c14888e10c2a 0xcf4105844d00be 0x57627381a50a32))))) (q (q (q (q (w 0x22d43918649013d 0x2b9c0a5879b0b46 0x13cc3c2839102da 0x9540ef854709e2) (w 0x27e00684e7048e 0xc3ed837f1065 0x1f7420688408487 0x1c8c34d824304a7)) (q (w 0x222a121c5a3116a 0x90c3cd898b0122 0x27c14982e311c2 0x14642a6815d0242) (w 0x69400684e70b7e 0x17c0098017002a 0x82c19e81f7089a 0x27e08980230326))) (q (q (w 0x5763ed840d1065 0x1d72121c8b50ff9 0x3541a783130562 0x9940b880cb019a) (w 0x236c44186ab04c6 0x216c00286950d2e 0x186206ac8670592 0x97e4df861f099a)) (q (w 0x1a6c0ae800304a5 0x3520aec5a30e46 0x8e454e879b01ea 0x57441887e710ce) (w 0x3422682430026 0x27c286825f05c6 0x69402081f7089a 0xc8c0098017002a)))) (q (q (q (w 0x64c105805f067a 0x202200bc1130046 0x27e29188a302f2 0x8c02f8193002e) (w 0x1fca00bc1130026 0x8e3f887fd0006 0xe44093814701f9 0x17c02a84e709e2)) (q (w 0x341558ae70226 0x44c02f809f027a 0x9f409640d58026 0x139c04080d481eb) (w 0x5400b81d10a8e 0x542a384f30226 0x16fc07c84e70226 0x44c02f81a50026))) (q (q (w 0xe545d780fc8103 0x49c054808b0736 0x20c26184cf0992 0x165412a81df0452) (w 0x26fc149861f0c32 0x5400684e711c2 0x16c02a833d002e 0x69402f8013013e)) (q (w 0x20e040850d0226 0x187c19e86230985 0x17c0d289bf0c32 0x356040850d0226) (w 0x1abc15f87510eb9 0xe5401180fd0152 0x49c06587e50636 0x18bc26784c9027a))))))) (q (q (q (q (q (q (w 0x187c30c824701aa 0x3427389bf0526 0x16c02a833d002e 0x17c1058013013e) (w 0x744040850d034a 0x44c00a80830a8e 0x44c02f8ba48103 0x184c26b884a81ab)) (q (w 0x1ed42cb815d159e 0xfcc01180d504fa 0x139c18d83890722 0x4c04f833d001a) (w 0xb8c089805f0416 0xe741e8875c81ab 0x1e6c048884b0926 0x1972048c02302ba))) (q (q (w 0x22a434a80cb13c6 0x1d7a07cc2c9153a 0x64e11c80f9014e 0x64c3f480b501f1) (w 0x5b415580a70e9e 0xa404884f71102 0x15419e800d09ce 0x82c009809f00b6)) (q (w 0x3d42a3811300be 0x20c04082e301aa 0x17c02a8017002a 0x18fc41340298226) (w 0x151c04884f101a2 0xa444f282e311c2 0x694009800d09ce 0xa9a040c05f067a)))) (q (q (q (w 0x206006808103ca 0x2b9c09e81490ec5 0x181427989350107 0xa9c5ad85210682) (w 0x3407d83f309ce 0x20c27940918726 0x20e1c980fb09ce 0x18bc04fc0d10ee5)) (q (w 0x1d7206ac4c30c2e 0x8c31180f582ba 0x3e45fe80f481f3 0x356011858f01aa) (w 0x17d40a4815d0f35 0x143406a80ab17ba 0xbd409e80230106 0x27942c7825505c6))) (q (q (w 0xe5404889c50522 0x2041c483930722 0xcf400b8015034a 0x44c02d805f00aa) (w 0x206014800d01f6 0xe6c1ca838f0fc9 0x126407b40838732 0x2462ca8a49081e)) (q (w 0x238415385471625 0x17b404882931956 0x694009800d0102 0x44c02f8017002a) (w 0x17b409c40178052 0x3741c988b68053 0x2f9c29184e70272 0x17c00b802907e6))))) (q (q (q (q (w 0x540d28013067a 0xcec5a440178226 0xe545894029834a 0x18943d240818736) (w 0x1c8c34d8b228123 0x16d45638717112a 0x35638c88830592 0x37606d80eb06d9)) (q (w 0x3d623f848b0499 0x187a07bc25511b1 0x3e62d9857d16b2 0x1cc57583ef0ddd) (w 0x1104086812700da 0x325c19b8b3e81f7 0x150c523413989b2 0x16cc2dd88c7046e))) (q (q (w 0x18042ff85570aaa 0x29ec64b837905da 0x1fe425184b91392 0xe0c5c341498fda) (w 0x90c2d2813902bb 0x1a6c2cc87a70292 0x168438b88950e46 0x4343a787f50273)) (q (w 0x5262da87ff0ed6 0x64e1a386e307f5 0x201458288ff0af2 0x15fc3f681490fee) (w 0x1c5c44a8719114e 0x1fc42d0871f0e16 0x52617685b5134e 0xd5c1e58a510ae5)))) (q (q (q (w 0xf3464683fa83cb 0x23bc0f288c7062a 0x8e411b82310faa 0x16f42da85bb0292) (w 0x229c3f687f90afe 0x168438f870b0e32 0x176a0a4c9a70fe2 0x79616582ff03ce)) (q (w 0xf8c29683b10d01 0x19ec5bc8ab30836 0x2b0a0fbc8950d9a 0x89449b420b8a46) (w 0x8a602f88ce844b 0x1bea11ac10d0469 0x59401c4253896e 0x5963138b688073))) (q (q (w 0x119212fc3ed06e5 0x111c4ca42738982 0x5360a6824284fb 0x28ea121c49d16a9) (w 0xf3c44d42b1890a 0xade2958a508567 0x22aa047c00b011d 0x162c07042b98882)) (q (w 0xb2e273869c81c3 0x1f620e4c1c90411 0x2d4c5744209860a 0xee01d893885a3) (w 0x2c405482190141 0x1a0432f867a8433 0x1954321865c85a7 0xb24441831307f2)))))) (q (q (q (q (q (w 0xc245ff804685af 0x24e049804685c3 0x2e32099c2570265 0x4c470430591c2) (w 0xc2e00781128613 0xcee6198c270b11 0x136a1a3c5270ca5 0x2d7a1abc4bb0c46)) (q (w 0x37c5ba43678976 0xdce1e8818a86e3 0x10fc4ec88a109c2 0x204c1588af286ef) (w 0x20ac22280e71156 0x189c1bb883900d6 0x1c4154377892a 0x2764159437d80d6))) (q (q (w 0x1dda159c49509c2 0xdf441c882b16de 0x11bc57a877686ff 0x1ac41c84b511ee) (w 0xdce1e78372871f 0xfec18985430739 0x21ec2dd85550cfe 0x214440785ff0c02)) (q (w 0x225417683790ba2 0x166c38c8717114e 0x62c045862710aa 0x136427084a30972) (w 0xd5c42c838f06e6 0x62e0358839092a 0x20e40c584410eed 0x12e426c418b80d6)))) (q (q (q (w 0xdfc42a4357879e 0x20ac21c82b30c4e 0xddc44742b38316 0x215431384450d72) (w 0x20ac1598839000e 0x62e3ac84950316 0x16341b28b731725 0xe941d18ab28567)) (q (w 0x1fa400387da86e7 0x834108850886ef 0x1fa442f81f2841b 0x1fa441788411066) (w 0x7cc21f8bd083e7 0x7ce3f4829d0fd2 0x1d7a108c3971625 0x1e74071812f00e6))) (q (q (w 0xdfe225829f14e6 0xa7c096806d0ebd 0x62448782fe871f 0x95c06b828f0e26) (w 0x2784032838f0db6 0xa7c11c812d0252 0x1894435844b05da 0x7ce1bf81f303aa)) (q (w 0x364074805d0db5 0x112c12781c9051e 0x7cc34782a306fe 0xdfe2c884f283e7) (w 0x1f120f9c1f30efd 0x434420438f92e2 0xc43343958006 0x36436d439983e6))))) (q (q (q (q (w 0xe960f4839d81d2 0x27521ccc3991099 0x1b6a1d8c9910b2a 0x7221e0c07300da) (w 0x31aa1ebc0ed184a 0xf5e1eb84058d4e 0x93c07480d91955 0x4ac3b789648817)) (q (w 0xf5c41983950542 0xa84220884c8543 0xf5c41983991082 0xd1c42042a182fa) (w 0x219c1eb88330732 0xc0a150c3a50542 0x100c1fe83df07c2 0x21342208bb8868f))) (q (q (w 0x20cc1cc88410216 0x3943ce439587ae 0x93c14743a5824a 0xe566128394889f) (w 0xe74612810d1429 0x20cc1cc8841072a 0xfbc4ad439587ae 0x4a2228c441020e)) (q (w 0x12ec19c839d184a 0xe544268441080a 0xf5c41983991082 0xf04098807c88a7) (w 0x114415081271806 0x2e460d895b0b22 0x12ec202838308a6 0xe644208441072a)))) (q (q (q (w 0x4c642683d71066 0xc4c1d2826f09ed 0x32c1ce83ff00aa 0x283438c88a70262) (w 0x306c4ad859107b6 0x10141c184530172 0x210422083950976 0x21341eb88330732)) (q (w 0x2f241ce40b98b46 0x110c1518129025a 0xe6442080b910ce 0x210408683d71066) (w 0x2e61eb88330732 0x4c612f8339038d 0x9be2a9818d0a05 0xa861b2836f093d))) (q (q (w 0x916122842b11e1 0x2cfa151c10f0e21 0x1d3a1cac3370972 0x1a3c3fe871b0272) (w 0x1a3c3fe871b021a 0xb7a09cc76b1002 0x1c5c44a89270c52 0x1ff440084410b42)) (q (w 0x4e43ff876b0d1e 0x2d843fe42df8fea 0x1ffc400839d8d1e 0x69437741398272) (w 0xb7c09c87f2874b 0x1cc3a741398fea 0xdaa16fc0eb024e 0x1bba1b5c52302f2)))))))) (q (q (q (q (q (q (q (w 0x23ec37b8179033a 0x74c2c982570a46 0x66c09c87a7051e 0x1ec0188c04833b) (w 0x6e4319823d03ea 0x17c51a817906d6 0x6740cd88f10a46 0x187a03dc1390f4e)) (q (w 0x235c3b5419d937e 0xa4a03dc07b0352 0x2b8430f41b9885a 0x71a0e9c58d07b6) (w 0x2a2a1b5c5ed1686 0x2a3449a82a907b6 0x60c0d7818901c2 0x38627384fb02da))) (q (q (w 0x6be0ef89191269 0x298c3a184a70835 0x1bbc18980b318ee 0xd941cf89291242) (w 0x146419181a512e2 0x1f543f687f90a2e 0x1b3403d802309ce 0x166c39089470e2e)) (q (w 0x1a3c3fe87f30e36 0x46c482887c8553 0xeec5488a33137e 0x1444273802901ba) (w 0xc8c0e9876b0552 0x8c2cd87170d9a 0x1fcc34787fd0f4e 0x12dc317411b8272)))) (q (q (q (w 0x5c4df861f0c32 0x25c400880090212 0xaa438d85110236 0x1dac09c868f0ffa) (w 0xdac11c89128237 0xfac39781af0b92 0x1c8c33987d50dde 0x4e403d80230b36)) (q (w 0x62434787fd0f4e 0x46c28f81a50342 0x60c1b541d389ce 0xaa63d385c91232) (w 0x71c317814d0fa5 0x18643b580eb0e36 0x147c0d081d30552 0x1a3c3fe80230236))) (q (q (w 0x10521b5c13909ce 0x187c1b583e908c6 0x74c075831f0552 0x1a3c011876b0272) (w 0x139c08d851f0342 0xaa625e87f483a7 0x10540c184750bf5 0x187c2c685b31232)) (q (w 0x220c3d3831f0552 0x1a3c3fe859b0e32 0x19c5f481748307 0x8e40d681b100d2) (w 0x2cc1f581af03c2 0x74c06e81830dde 0x147c0c481a1034a 0x166c39186730236))))) (q (q (q (q (w 0x1f5409c87ed0f4e 0x1dac273871b0ffe 0x1a3c03d87fd0046 0x172404a81c68167) (w 0x69428786ef0e5e 0x25609c855f09ce 0x9f439e81371705 0x1b43fa814d1372)) (q (w 0x26fc39786ef0e9e 0x1e9c0d781d1012a 0x157c2b0802309ce 0x21f434781390166) (w 0xe9414940958ed6 0x21f404a859507d6 0x25634780230ed6 0x2a8406ec14d0fe9))) (q (q (w 0x46e18f84f1072e 0x107c01f86cb01c1 0xa4c14580ff022e 0x71c041811b0a1e) (w 0x1e9c2ca83db07d2 0x153427387d50ff2 0x1c5c36687230ce6 0x1fcc2cd871f0e16)) (q (w 0x8c18f876b01d6 0x25c4347807b0ffa 0x2cc2af80950012 0x374209403f8272) (w 0x254075831f007e 0xfe347876b0046 0x165430f85150a61 0x12ec5dd895b0b1a)))) (q (q (q (w 0x1dac08687f5029a 0x1fd201fc03f0272 0x22ec0a540838976 0x204424780890ed6) (w 0x1a6c17f874f057e 0x1fc411c85a10e46 0x1ffc04ac68f0ffa 0x1fd434787fd0e36)) (q (w 0x2ce3ea87f10356 0x16941c18a0f038d 0x1e240868441072a 0x1fcc25d87a70ed6) (w 0x1ff418480b30006 0x1ec01f82e30d1e 0x1d3a01fc7f50272 0x1ee01f80e301f6))) (q (q (w 0x4c424988cd09b1 0x11441c1807b0dde 0x1fd43b5810d0882 0x1e241fa80230106) (w 0x524443407b8d1e 0x1fdc2d08717112a 0x1a3c1fa87fd0046 0xfc03d880105da)) (q (w 0x1ee071893c8047 0x1c6c3ff839d0fe5 0x1a3c3fe87f1134e 0x2c7c1a740838046) (w 0x1c844a384d90792 0x2cc0a6876a8167 0x1fc44d387f30656 0x168c25187f50046)))))) (q (q (q (q (q (w 0x1a3c3fe803f0fee 0x2cc24787888167 0x2ce3fa80230fe2 0x141c2a681890339) (w 0x12f439e40dd8a02 0x111c0418801096e 0x8c3f8876b0fea 0x2fbc161823281c3)) (q (w 0x154c1718309012a 0x25143d8850701ba 0x15fc2c180ff14ea 0xcac43689ed0b0e) (w 0x1fd404188010ff2 0x1c6444187f30166 0x38438b88f30d9a 0x1ffc01f87f70b3e))) (q (q (w 0x1fc43b587410e36 0x20e34787fd0046 0x205c07580770255 0xfac3d387d511ae) (w 0x25601187f10106 0x136416f84071741 0xfa4294874f1032 0x25434781a9088e)) (q (w 0x106c20f84a301fe 0xf6c2ce87170d9a 0x111c04183e70fe6 0x1ff401f80230fe2) (w 0x1fcc01f87af0d1e 0x8c3f8808307ce 0x166c4f58a0a8047 0x1fd4011876a807f)))) (q (q (q (w 0x20e04580ac8047 0x13c427b817f0a51 0x2ce24784d8812b 0x2b6a06ec36f13a5) (w 0x12f454a40e1877e 0x172430d40fb896e 0x46e14b81c8822f 0x21cc2fe83ad05a5)) (q (w 0x4de00680228263 0x10ca09cc4330225 0x4641d841498216 0x21041cc8832829b) (w 0x60e25f80dc82eb 0x3c607880df0225 0x31020cec4bf172d 0x44415141ab8496))) (q (q (w 0x74e1338c70838f 0x210c119c0031069 0x1e44001878e84cf 0x2a5400183f084fb) (w 0x14c02882908547 0x20e4001882a8553 0xb7e485814085a7 0x231a1b5c2471421)) (q (w 0x1dfa178c2ef05e2 0xdf441c40b98172 0xe76398883686fb 0x21dc27981ff0401) (w 0x6941838b188403 0xe964cf8770860f 0x2a84494831f0421 0x44c108c52109ce))))) (q (q (q (q (w 0x25521d8c4e70e5e 0x177c38043bb85ae 0xf6e2a5881487af 0x109414685a90c35) (w 0x24644708595084e 0x148427385bf035e 0x10162df81ae87e3 0x23c41eb82450845)) (q (w 0x139c14e819b174e 0xa1c47142458a42 0x95c1f78b3087af 0x148427382af14fe) (w 0xfcc0058c82880f 0xd94004838e8827 0xe1c49081fb030e 0xe3e29084e71626))) (q (q (w 0x88a20ac43f0ee9 0x139c490838d0556 0xe1c0fd8187005e 0x3429089871626) (w 0x189c21f88b08447 0x150c00787750557 0x2c4c0fd8187130e 0xcdc2908387001a)) (q (w 0x6e62ca81b8871b 0x10d2111c38d0445 0x2d6c4f28609050e 0x148428b851b07e2) (w 0xf5c4f2438d89ce 0x145c1c687c5082a 0xe1c0fd82230a36 0x261c00984e71626)))) (q (q (q (w 0x7341ed42238a42 0x3c53b816b138e 0xa1c4d88337085a 0x139c5ad89e50502) (w 0x1acc0e3800d0a42 0x71c18e841513ca 0x88c290898709ce 0x5ac1c1862a850f)) (q (w 0xe3618e800e82d7 0x7442e786270989 0xfbc1c98597102a 0xe3408983210b4a) (w 0x279413f816b0bda 0x34157801316b6 0xd0428c82870446 0x139c2908517066e))) (q (q (w 0x5ae2908987082a 0x7345258605138d 0x139c2798815080e 0xe365ad800d0a42) (w 0xf6c3e281cd138d 0xe4c3ba862718fa 0x10545ad88e3071a 0x261c111828702d6)) (q (w 0x5ae006852109ce 0x88e1d884130b2d 0x7f458c827f06de 0x7444e382cb0ad2) (w 0x139c31383db039a 0x2d6c006852113ca 0x20dc068862a850f 0xa1e1c982868597))))))) (q (q (q (q (q (q (w 0x2c641b283b11905 0x7444e3856903fa 0x13cc40a803d039a 0x139c1658627050e) (w 0x34290897b16b6 0xb2e2c08ac6850f 0x25ec14386250ee9 0xe3a143cb5b0a42)) (q (w 0x8441b483f3080a 0x4c29084e71242 0x2c4c0fd81870016 0x20da0fdc387001a) (w 0x88a068c0d10c4e 0xdbc1ed81d10b9e 0x69413f897106ca 0xa1c28c85170682))) (q (q (w 0x2d6c4f280d103f6 0x3429084e712f6 0x13cc0fa85e881a3 0x28641ed803d0062) (w 0xd941d983bf0642 0x342228c51071e 0x148428c81a50a2e 0x7ee068877509ce)) (q (w 0x3142108c1f31099 0x222c3a44223877a 0x9fc05589c109a6 0xfcc2798b3103ea) (w 0x2c01e803103fa 0xf6c6418c3b03a2 0xd941b783b7078a 0x139c28d87c50342)))) (q (q (q (w 0x341c78a190a42 0xe4c1ed40ab888a 0x2ac4e381cd102a 0x3429084e7071e) (w 0x2ae06881fb0eea 0x246418369002d 0xd044d182230022 0x7ee222852109ce)) (q (w 0x320a0fec4b7022d 0xe2426e4223801e 0x24642a384f10722 0xa1e31280130c36) (w 0xfcc06081430ec5 0x131c3078597018e 0x7f41118081050e 0x7ec28d827f0506))) (q (q (w 0x1dd42228bd70c4a 0x2ac4d183410b7e 0x5ac068852109ce 0x24841cb82e08103) (w 0x1484273800d1626 0x1ca446881128157 0x65c3ab40c18026 0xf6c27981f503fe)) (q (w 0x30418e803d0062 0xc1c5bd80ab1432 0x18ac1a087930c16 0xa7c225897d1382) (w 0x3429084e70102 0x20da01ec16b01a2 0x25f44cf808180d6 0x34401e809f0896))))) (q (q (q (q (w 0x914006852102d6 0xf61e884e0801b 0x99204fc4950bed 0x57426c40ab8596) (w 0x13841e88a668183 0x10243c740d19142 0x4e60e3813882bb 0x2c1c08280730225)) (q (w 0x112435b816b825e 0x5ac094419781ce 0x124c241800e82d7 0x7ee4a9814a83eb) (w 0x231a0ffc8c11665 0x1254270422387b2 0x1ec036830e848b 0x42c089427f824e))) (q (q (w 0x2060408828850f 0x2d02165c3cf14cd 0x1c4444243078abe 0x123400780150032) (w 0xa1c2d2430f8922 0xa1c08385a4850f 0xc761f48486850f 0xc321a0c49d1115)) (q (w 0x2e120fac1f5187a 0x54185400f801e 0x124c61e84830617 0x6600c830a861b) (w 0xc2e01e89d91142 0x246a1c3c3d109b1 0x3a1c6c55f0982 0x127400c400f802a)))) (q (q (q (w 0x12dc00c438f8912 0xe4601e84db1156 0x16aa1b8c48f06e1 0xf7c46343938c4e) (w 0x189460787ea872f 0xec600687e103aa 0x11f21d9c4930079 0x12dc06e43d781ea)) (q (w 0xc7c21443d9801a 0xfc600187dc87b7 0x25e40538055039d 0x1f6a1f9c0e10112) (w 0xc1bb43f187e2 0x136418e897286ef 0x123c073889f0636 0x1d343c387690622))) (q (q (w 0x8a18dc7db0fbe 0x394011440581e6 0x101e164863881cb 0x208a204c9630045) (w 0x2bc2209c36f097e 0x3cc0fd441b853e 0x155c536857881e7 0xb5616a802283f7)) (q (w 0x8a0bbc1770045 0x9d4011442390de 0x3b6076802284eb 0x8a13cc2790045) (w 0x21c4011427b84f6 0x3f612c80fc884b 0x8a06cc0d90045 0x5ec01140e981d2)))))) (q (q (q (q (q (w 0xa5614a802282f7 0x8a14bc2970045 0x944011424f849e 0x5f60be802284a3) (w 0x8a0c0c1810045 0x9641534185830a 0x61e12c8186854f 0x8a16cc2d90045)) (q (w 0x1b24011442791be 0x10b64b080228853 0x8a219c9530045 0x2854011443592a2) (w 0x1156513802288a7 0x8a22dca1b0045 0x2664011446393aa 0x119e538802288cb))) (q (q (w 0x8a237cab70045 0x247c011448589ca 0x12465e38022890f 0x8a24bc2591701) (w 0x24ac011435986b2 0x126e52f80228933 0x208224fca250045 0xd8401144a184b2)) (q (w 0x129e608802286c3 0x8a261cc010045 0x13fc01144c58d4e 0x139662280228993) (w 0x8a275c83d0045 0x2df401143af875e 0x13c649d802289db 0x1a0a27ac9fb0045)))) (q (q (q (w 0x9645fc44ff84b2 0x142612c8af28a07 0x11a024c0490045 0x7a4011404784b2) (w 0x142e44c802283d3 0x8a048c0910045 0x96404941c98392 0x143655280228127)) (q (w 0x8a12cc25905c1 0x19c401142e1889e 0x102e2058022889f 0x8a05cc0b90045) (w 0x46c01141c38386 0x5360a680228237 0x492011c0f30045 0x104a079c29b046a))) (q (q (w 0x1284583450f8882 0x12c425482f08a2f 0x33c013826885e3 0x9e39186490e32) (w 0x1472290c0e30ba9 0x157c2c58591151e 0x147619b84c111ba 0x10cc10a821f015d)) (q (w 0x10e41f3847c842b 0x2fe22380be88fb 0x1c7405d8b5f1411 0x1a1425d83e70d8e) (w 0x220c05540bb8872 0x218c13d40ab91b6 0x1ac1cc427b81d2 0x2d4c1c185ec8733))))) (q (q (q (q (w 0x14b61f3843915ee 0x46a2a3ca010a3d 0x1b942594569821a 0x9f43cd44b38cee) (w 0xf2405089788b53 0x16be0b78c4e8b57 0x16f600586670ea9 0xb243c8809f1081)) (q (w 0xa7c097409f857e 0x38c3c845c18896 0x114a2dec5bd0b82 0x30fc164879101ca) (w 0x210c11c8235053e 0x75431386251082 0x16f400688390fba 0x20fc2258ba7107e))) (q (q (w 0xda41e982188b7b 0x38c042888b06de 0x20da004c00b0012 0x8d446443d38b7a) (w 0x70e12780e90386 0x70c22782350391 0x16f626282348387 0x4940b680651409)) (q (w 0x1c8c33980e50932 0x70c3ee85bd0b3a 0x1c520e1c79107a6 0x5bc0b8858504de) (w 0x3a137c26904ca 0x1c1a007c3eb07d2 0x183453745c180be 0xf9c0af45c78b86)))) (q (q (q (w 0x1eac07a841082bf 0x225430187e10e72 0xc8c2ce871711e6 0x12ec25c8b150fd6) (w 0xf9c346810d0946 0x19422e6c7690872 0x22543c380b3097a 0x1f741bb859d0e2e)) (q (w 0x2ce3a683cf0b9a 0x10421bbc0e70f0d 0xddc20b8389001e 0xdde059876901ea) (w 0x138426c822f0c51 0x1c2cc87690622 0x17343ee80b301ea 0x1da2059c78706ee))) (q (q (w 0x2ce3ef80b3088e 0xf5a07ac68d0ed1 0xf9c07a84b9096a 0x2cc3f387df0876) (w 0x8be1fa831a81eb 0x2cc3f38bb70ed1 0x189436087ea8637 0x8bc25187df0636)) (q (w 0x343f080f50fba 0x2c3a059c0b30fce 0xa7c0b5812d1792 0x10fc3b480f5821a) (w 0x166c3ee87e70e9a 0x1f7c39f88eb0d82 0x15d2117cc870f0e 0xb1c11b826303d6))))))))) (q (q (q (q (q (q (q (q (w 0xc6e0268bee83d7 0x1c343f388250fd1 0xf5e160881e86ef 0xbfa117c22f06ed) (w 0x7b611b857503da 0x9b431184bb13f1 0x932136c0b30f46 0x135c1398b6b0566)) (q (w 0xdde25d843f0306 0x12ec3b4844109b5 0x104c1ab824c882f 0x73c21744138882) (w 0x14a4483859106ce 0x73e25d844109b2 0x10ee46386f50dc1 0x105c31281cf0ed1))) (q (q (w 0x13ec11787eb0fbe 0x222c01b8094839f 0x21fc58786bf0b22 0x143c1ea88910672) (w 0x2d41e4857b0a76 0x1104228841309b2 0x1c2c3c381cf0ed2 0x18943f3859d0e3e)) (q (w 0x1fac25d84fb082e 0x1f9a01bc7df045e 0x2cc3ed80030762 0x2d63ee8769012b) (w 0x81a01bc7df006e 0x31641c341cf85d6 0x4341c1824d007a 0x11041ab85d1001a)))) (q (q (q (w 0x1f9c1f887690fbe 0x2cc01b87e1001a 0x155419d403d8e9a 0x22542fa87fb0b66) (w 0x231c15f8c88840f 0x25ac43d8555040e 0x16ec44a81cf0c02 0x150c17688950bfe)) (q (w 0xe0c1268a7b06f2 0x9b422083950fd6 0x1a6c38c87d70fc6 0x166c38b88950e46) (w 0x1da4086803d0fd2 0x1f8400687e707e2 0xde3ef80b3006e 0x2bd201ec3cb0ae5))) (q (q (w 0x30414342078882 0x1d343b4810d0882 0x1f7c01b84a30f46 0x1da422084d88183) (w 0x79c2bc822f8792 0x166c38f870b0a9e 0x7c1f080208763 0x100c1fd8355069e)) (q (w 0xadc3508315079a 0x24741d886790cfa 0x229c25187d70fc6 0x166c39089470e32) (w 0x231a00fc0b30fb6 0x7c2b983cd0bde 0x1f7c2a787d70fc6 0x12a42cd871f0e16))))) (q (q (q (q (w 0x3043f087e7006e 0xd0a00fc0370962 0x8621f89bb04be 0x189c155897309ad) (w 0x247446387e906f2 0x15cc3a681e70952 0x128c3eb87e30af2 0x136a0f3c7df087e)) (q (w 0x225461887e90c4e 0x97e21f82ed0e0a 0x97c0f383c909b1 0x1f7c00f843f0962) (w 0x1f842a780370946 0x84126401f8182 0x1d3426c83d1079e 0x23ac2cd87e7087e))) (q (q (w 0x1f842a78a870e7e 0x79e25187df05de 0x153c0fd8ae303b1 0x1c2c38b889511e6) (w 0x128c11741fb8e3e 0x15e2117c0370fbe 0x166c3f3825f0462 0x7c3ef822f03f6)) (q (w 0xdc251854f03ce 0x224200fc0c10fc2 0x163421784d70566 0x12a4258836283cf) (w 0x176429d8c2a845f 0x1fac3ef826d0fd2 0x1c644418599003e 0x299212fc0c10b36)))) (q (q (q (w 0x1c2c2cc83a30a52 0x23cc28084e30e3e 0xc4c1d383ad0e2e 0x166c39089471936) (w 0xace06087e1006e 0x1fac060862506ed 0x29521a1c7df003e 0x2dc3b4889308a2)) (q (w 0x13e427181850b12 0xc4c18b853b04be 0x117454c8c6305ae 0x12cc1ef845908be) (w 0x229c44185290ade 0x1f9c2cd82b30e32 0x1f7c13687e90686 0x1064060801f0fd6))) (q (q (w 0x2cc3ed87d70fc6 0x2d43ef401f806e 0xdbc010401f803e 0xb242b44021801a) (w 0xde00f847513d2 0xdc3f380f50e99 0x12e42208339161e 0x120c12684950fd2)) (q (w 0xde3c3801f0926 0x1afc3a6810d00f5 0x93425c833908a2 0x110400f84930906) (w 0x2543ee80370fd6 0x87c1e3401f8f0e 0xfbc0878436806f 0x1f7c00f8768812b)))))) (q (q (q (q (q (w 0x2ce0b48346803f 0x9e205ac6c504f1 0x32442fb40b78196 0x125431181db0ef6) (w 0x3d6240830e8183 0x185a0c2c4b50e4d 0xd62126c3b5076e 0x93c14581990a1a)) (q (w 0x93c1d7828a84bf 0x129c52e828a84db 0xa3c470805102ee 0x664127876704be) (w 0x31ec1758b7884bf 0x153c6188c871932 0x220c4a28717112a 0x1dda159c5b50e32))) (q (q (w 0x167415982d7826e 0xace3c08779000a 0xdcc2ad84ab0755 0x1dfa175c8950d9a) (w 0x1c13542b38566 0x221a159c4190566 0x4dc3bb8a231456 0x125416c823905da)) (q (w 0x8e40d642d98ec6 0x6242cd87230ce6 0xc3e214816d05c2 0x153c479889502b1) (w 0xce65f3801e82b3 0x16742a780d505ad 0x1d8a16bc2e3165e 0x1941a983c912f2)))) (q (q (q (w 0x25dc0dd82270646 0x148c5f388f102f2 0x1034115801f0336 0x1a6c4a38747153a) (w 0x1dcc2d187230e42 0x27da1a1c1370006 0x1dd41128347838e 0x7c5f38ba30416)) (q (w 0xb5c3c082e3081a 0xd0c3b888ed026e 0xb5c3c0876711c2 0x3084496420b85c6) (w 0x66c29188f11746 0x1c8c34d840d003e 0x4dc273820b0b3a 0xb5c3c088e105c6))) (q (q (w 0x16ac1a9420b8ece 0x103a112c06500de 0x3c18980dd09aa 0x28461c873b14ce) (w 0x2c405383c907a2 0xcac2478089044a 0x2a7c39742258eee 0xdb4303835101be)) (q (w 0x248c26e804f00ca 0xf3c25e89790162 0x224247832b044a 0x8ac00f87470eea) (w 0xb8c54e840d0ec6 0x1e043b388e105ea 0x251c391869b05ae 0x82c3bb859d0e42))))) (q (q (q (q (w 0x143206fc0030ee2 0x8961ac829504be 0x2cec15f8bd908cd 0x37c0c08225003e) (w 0xb5c3c088e105c6 0x1674391869b0ece 0x231a06fc0030ee2 0x15d42b982310796)) (q (w 0x8963bc80050c96 0x322c15f84eb003d 0x11e41bd85e10caa 0x97e4248c63044a) (w 0x2c0c18b85850f59 0x196c10182bf05aa 0x1d1c33c81790112 0x8ac1188c8f003e))) (q (q (w 0x14ec3bc8579171e 0xc5e00281e10c96 0x121c27c82950a51 0x1a6c2cc8a9d0302) (w 0x2384105859d0e46 0xb8c16b87810ece 0x29ac1fc881e8687 0x220c39186490586)) (q (w 0xd7421d43558e32 0xb541aa82bf062e 0x1d1c0bc80890406 0x8e41188571003e) (w 0x14ec29e83430456 0x1de4002831304be 0x1c6444187230c92 0x1c7c385871711e6)))) (q (q (q (w 0x78410587770b3a 0xb5c3c0876711c2 0x97e2db84768407 0x7640b4804d0a01) (w 0x177432086790afa 0x766164888314d6 0x5cc199896904c5 0x5ce32d80cf02d2)) (q (w 0xd3c19783270345 0x76401388f9019a 0xb2454e82310ada 0x1a6c38c8779000a) (w 0x251c38b88f30e46 0x7663b8859d0e42 0x175c32583df0801 0x7c59d8b8f0586))) (q (q (w 0x10cc13c82950196 0x7641278181090e 0x1a6c0f08767000a 0x1c2c38c88a70e46) (w 0x14f43b8859d0e3e 0x10cc2eb80b484f3 0x2a7417f824f0302 0x1c8c34d82790ae2)) (q (w 0x1ddc2ce8719114e 0xbd43b388e10416 0x80c17182d70f02 0x2dc20040b58ee2) (w 0x15fc15f824f0302 0x11e42ec85e10caa 0x2d44248c63044a 0x220c45387710406))))))) (q (q (q (q (q (q (w 0x167438f870b0e32 0x23840f0820b0eee 0x2d616b87810ece 0x604202843308cd) (w 0x2cb43dc40b78ece 0xfcc43f837103fe 0x8ac3a387750872 0x2d41f380b7153a)) (q (w 0x1e0447082f505c6 0x1c8c34d876705ae 0x37c3b9820b0b3a 0x19145ed40b58ec6) (w 0x924125817104de 0x2de13282690b0a 0x12ec14288890861 0x37e312843f17aa))) (q (q (w 0x37c14288e31555 0x37e006843f17aa 0x60641a806b1085 0x7fe28c8ca70a35) (w 0x20fc43486c110a9 0xf7416483248407 0x5f60be801e8417 0x1dca137cc49016d)) (q (w 0xb0e2cc827987a6 0x18d4013865704c5 0xbec11b82fd12d6 0x29ec0e78c8b0af6) (w 0xe4425183c91086 0x192441d84db048a 0x1c2c38b88950e46 0x166c29d88370e3e)))) (q (q (q (w 0x1d92122c2c3107e 0x210c340855705da 0x150c00c80fb08ae 0x1b52131c8071076) (w 0xbb417f85ff058e 0x12f4421855714f6 0xf3426e84a304c6 0x15d42bd8c430792)) (q (w 0x1c8c34d88071076 0x9142268717112a 0x166c38f870b0eaa 0xb0c1fa883f0a76) (w 0x13741e180ae84c7 0xa6c3a542d7879e 0x1e416b80af1266 0x2f9c1694317803e))) (q (q (w 0x7c1fa88430a9e 0x290c59c43258a9a 0x1edc05183250c3a 0x17142a682c3107e) (w 0x1e416b83d10032 0x222423940a3803e 0x29c2f9813f064a 0x642a685c50146)) (q (w 0xf2426583d10ae6 0x14ec161883f062e 0x1e416b871f0e16 0x98c1158239003e) (w 0xfd41358245089a 0xb0c41f859b0eaa 0x1e407940a38f22 0x8e4371898281e7))))) (q (q (q (q (w 0x201c42180f3003e 0x4fe2be80cb0eaa 0x4fc122c623106d 0x229c2e8858307f6) (w 0x1c7c3858717112a 0xb0c41f859b0e32 0x165a09fc3f504d6 0xb742dd8589048e)) (q (w 0x229c403883b07f6 0x19c026835084c7 0x139c131880d0d86 0x188c4218a2306fa) (w 0x322c621839d079a 0x19cc41d85d10472 0x1c2c39089470e46 0x20fc2cd87190e3e))) (q (q (w 0x3cc00f42638586 0x31c09f826301e7 0x52c0a2826b010a 0x1d541fa80cb019e) (w 0x1e4429d85eb0bc6 0x310c459413f8146 0xffc17e84ad07be 0x174409f88f90806)) (q (w 0x178c29d88071076 0x1c7c3858719114e 0xb0c41f80a30b36 0x16ec22e85fe827f) (w 0xb041638c43118e 0x98e60a82fd05f2 0x231c149845715a1 0x7c1678c490312)))) (q (q (q (w 0xdf42738be70b2e 0x288c2a6834d05c6 0x20ec2ba857b05fe 0x9241238c15100e) (w 0xb3e161883f04ca 0xbec11b8c7f12d5 0x16041248c07059e 0x210c60a826304ca)) (q (w 0x1a6c1fa88071076 0x229c39186490ce6 0x1c2c38b88950e32 0xb0c41f859b0e3e) (w 0x28c2f18245062a 0x3ca11bc13f0a76 0x1e5c42140f38196 0x322c1a681b304c2))) (q (q (w 0x214c12280f30472 0x4fc11b826b0f22 0x1a6c339870b0eaa 0x17ac2cd87230e3e) (w 0x20fc1fa853b0146 0x70400f40a38586 0x4fe2c883a881e7 0x20720e0c49b0eb9)) (q (w 0xaf211bc1070216 0x163c13a424584a2 0x98e5e8801e84a3 0x9da15ec3a51061) (w 0x1c400f427791e6 0x34607884480e3 0xb5e4f08112859f 0x110c00681070d69)))))) (q (q (q (q (q (w 0x2fe07380be820f 0x7a17cc527003d 0xa5c22a41bd837a 0x65421942fb821a) (w 0xa541278c0d0516 0xd241658214862f 0x6c40b6806508ce 0x30642e48239035a)) (q (w 0xb2e0c4801f0026 0x12f453383d10105 0x1c8c33982cb096e 0x734110821f0b3a) (w 0x24fc59281a70efa 0xa3a041c24f0526 0x2d40d3877d1212 0x93c272808305ea))) (q (q (w 0x7bc51740838ec6 0x2243be842d1212 0x93c47080b505aa 0x51c238861e843f) (w 0xc342b380150e76 0x22405483cf07a2 0x52165c05900a6 0x8fc1a480af079e)) (q (w 0x24640ef8245026a 0x1640cf84330596 0x20c10f829300a6 0x1663b18013049e) (w 0x5418e84d501b9 0xd24057873b079e 0x86c2388c188107 0x50c445873b039a)))) (q (q (q (w 0x4405283d10046 0x52011c405091e 0x86c1e38c190b92 0x224045873b047e) (w 0x101404180230152 0x121424388e08047 0x1dc4001877d1212 0x17c02887730046)) (q (w 0x1d8c009811100ae 0x17e4432874700b2 0x23f416f40238eea 0x20e0e882d50112) (w 0x299c2e484b71831 0x2a410d83cf07a2 0x132c10a40a5814e 0x2b7414582751642))) (q (q (w 0x238412789090c4a 0x29c052823e826b 0x15941e340a58026 0x299c11483cf097a) (w 0xdc40a28b830866 0x1df40018771091e 0x1dcc06180c5026a 0x22c04286eb021e)) (q (w 0x2e52052c013014a 0xc421a85d10a96 0x29403f808f005e 0x299a017c0830eea) (w 0xc62e48919013a 0x26cc04784bb1832 0xc45168c1880ff 0x1fc37580c30cc2))))) (q (q (q (q (w 0x1394041802f044e 0x1dd400980590046 0x1d1c3b185f910ca 0x1bac06182448047) (w 0x20c212825103be 0x9b42118317032a 0xa543b184e5075e 0x8f40bb850a805f)) (q (w 0x664037828b11c2 0x1d1c0118295005e 0x27f2011c013049e 0x1e4c1388791021a) (w 0x124427682970f1e 0xa5c12781cd02ee 0x10d42d4402f80f2 0x3a41b0804902f6))) (q (q (w 0xbec22a81050226 0x7a414b8013005e 0xc5c2d4402f8046 0x10d44f9810d0512) (w 0xd8403b827b024a 0xa5c12780e902f6 0x41406c811a8063 0xbc0f480310de2)) (q (w 0x2072017c0230026 0xc4451c40318382 0x414084801b0e52 0x126c0a687528093) (w 0xa5c45d812f0092 0x1d5424d86e680b3 0x24401880590006 0x414084810d052e)))) (q (q (q (w 0x1662de80228063 0x13c400184c50091 0xc408a844b00b2 0x2c72018c0230026) (w 0x23844c2828b131a 0x394042808300e6 0xc43c987570dda 0x4c1278109020a)) (q (w 0xc6011802f052e 0x1e4c5dd844b0b51 0x17409280e501da 0x13240d3805300c2) (w 0xa5c01780310986 0x36400d40238046 0x4dc011402f81d2 0x112c22085a88063))) (q (q (w 0x1cc3a44053888e 0x2c1c09781050036 0x174147401b8252 0x6c076802f1296) (w 0x6e14b824f00a6 0x1d543ae80030ea5 0x39414b8452805f 0x16600d803100a7)) (q (w 0x41408484c50225 0x93c231811280bb 0xc0244061852e 0x464030407f846a) (w 0x16602c8109020a 0x39402c805d0249 0x1e4a00dc2970036 0xc400d805d00a6)))))))) (q (q (q (q (q (q (w 0x44423286ea8037 0x2e405a8423021e 0xacc3b9824f084e 0xc3a029c01b0062) (w 0x253c22d801f0866 0x1dcc02984e50222 0xc412782b30026 0x6c3ba40538036)) (q (w 0x1dcc336839880b3 0xaf413a84e50222 0x93c23780ff0f02 0xc402987670866) (w 0xafc553405d8036 0x139427a827503e6 0xbb40068777049e 0x153c2bb4061803e))) (q (q (w 0x7c3bb87810792 0x20c10b80ae8107 0x121402e8773095e 0x184088805700a2) (w 0x1e04176877d001a 0xc400d805300b2 0x34607877680a3 0x71c272844e80af)) (q (w 0x14402b87730222 0x6c018877d0f02 0x6c3a3405180a6 0x19ac0d6405180a2) (w 0x7c0b6823902b2 0x6242198199085a 0xa3c22d82e309ca 0x3420484530eee)))) (q (q (q (w 0x93c009877d0f02 0x144029801b0062 0x2112028c01b0ec6 0xb6405c4053826e) (w 0x7c09b87771862 0x1c5c44a82ed052a 0x1dd42ce871f0e16 0x24243be80310f02)) (q (w 0x17d200dc01b00a2 0xda41a04031947e 0x15e25d80fa80a3 0x7d202cc62507b1) (w 0x124c1c3405d8f66 0x20e039852080c3 0x102a047c00d16d5 0xa7c0cb4091852e))) (q (q (w 0x2960098286813b 0xe02053c00d1501 0xb2405540b9801a 0x2e005803a8157) (w 0xbaa01dc5b517c1 0x14f43e440c38662 0x396152801e818b 0x7a076c23d003d)) (q (w 0xa7400f40fb8a46 0x4be11d801e8237 0x7a03cc079003d 0x1d400f407780ee) (w 0x1be037801e80eb 0x7a09ac29b003d 0x6d400f4137852a 0x5de0ca801e829b))))) (q (q (q (q (w 0x7a0bdc19b003d 0x5fc00f417982f2 0x6560cc801e82ff 0x7a0cbc1b7003d) (w 0x6ec00f4199837e 0x66e0d481a6803f 0x14a20c3c1a9030d 0x6a403e41a78352)) (q (w 0x6a60d482a680fb 0x16c2098c52b0261 0x6de22181b581ca 0x1f342cf858109dd) (w 0x6fe0bc801e8377 0x59e09a807702cd 0x191a0e0c1351851 0x1d405841e98962))) (q (q (w 0x44a043c08701da 0x145459f41f5832a 0x44a053c0a70c3e 0x1dc038814d173e) (w 0x12e40c2414d826a 0x8563f7867a830b 0x2b201ec5510079 0x1df2027c0b1009e)) (q (w 0x61a056c445088e 0x4240894217806a 0x87e616812d0437 0x89e19589cb007d) (w 0x8a63bf80070ee1 0x277211dc00316c2 0xa4414782e30b26 0x1b340bd88af01fe)))) (q (q (q (w 0x4d42578a1d112a 0x18ec03481b0847b 0x40c3b682c706be 0x73c11c8b3b0202) (w 0x29e425782ed114a 0x1a6c2fc84af14f6 0x225436687230ce6 0x1f1a0e7c59b0e2e)) (q (w 0x1994104800100d2 0x140e7823c8003 0x2d8442b40698476 0x303c034841906fa) (w 0x312c5fb826480d3 0x19640e582c50492 0x73e06b81128397 0x82623f848b14cd))) (q (q (w 0x2cca11dc2ed01a9 0xb1c644423d8412 0x91603c812c847f 0x4b40948bc9039d) (w 0x93e4f081cf821a 0x672128c6150a3d 0x130457a426d821a 0x20dc1f3826d17ea)) (q (w 0xf9c5ab88290eea 0x20a43ba883701ce 0x6de17c81b684db 0x276425809d0ead) (w 0x9c6208825906fd 0x16541f5841b0225 0x6d617c81b484eb 0x3ec273817f12e9)))))) (q (q (q (w 0xa1e08d85b084f7 0x11aa145cb7b0f25 0x4fe0a4833d027e 0x2e3a0a4cc37043d) (w 0x5ec0b342958e12 0xa3410e819a82cf 0x87612b810f09be 0xd3c2be856b158d)) (q (w 0x62418985071386 0x5fc26281bd136a 0x1ab436788830656 0x3fc50586d30df2) (w 0x86e082821a852f 0x46408a82f9052e 0x204072800d108a 0x20a41ee83990832))) (q (w 0x1d5a14bc1b50892 0xa5c072812500f2 0xa2e0ca828a8537 0x39414d811f037a) (w 0x8fc2f9036a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983027765271100899545273770025),(1,8120885333),(2,67),(3,139102516093015),(4,67707963172960929854849157),(5,990911778010669189),(6,2040039),(7,117112150016204),(9,163),(10,119860593524871),(11,77077544378092645520654468),(12,14631420108),(13,52),(15,8560081975006121230376),(16,136904298946775),(17,17114644532),(18,9408979012007553679517),(19,1697903792789823493),(20,1148544913740783751),(21,66498889919007499012456581),(23,136353804877968),(24,9335115471768526487716),(27,71939277558301698171461799),(28,896314743211597958),(29,14094753694022233456687),(30,202317388111951),(31,544992185599803414),(33,9445881505704490549398),(35,76170443977819527712964661),(36,8301764500431706292308),(37,180326148710470),(39,936845489248239751),(40,9334975825542240157836),(41,15033221172),(43,1148541615004549206),(44,140204444491995),(46,8302030241950000717958),(48,8302034751047588880529),(52,69827109249077),(53,16979255381),(55,79723788034088),(56,84121834545192),(58,79723788017704),(59,84121834528808),(60,84122371432488),(61,7969700589106730508421),(62,648593671881523241),(63,8301764500431706292345),(64,139103255052500),(65,7231862353554964619397),(67,936843839980740648),(70,66498963638429799104528517),(71,9445881521099935301838),(72,896305396557455412),(73,623988277988702333652834582581),(74,122060220711059),(78,1008923425056694392),(79,77379960331966627763953717),(81,76473302838225805165371445),(82,8523395679932774555780),(83,5172638446277362911358802996813977),(85,1878069771338424340),(86,123709622493304),(89,8052958443916356020440079561826310),(90,105013562024057),(91,59489200056007330630532099528118837268),(92,9408911461311812714686),(93,9408979012007084335266),(95,8301994201055870820505),(96,77078356115907128467931293),(97,15237582630763155349583),(98,99143871261569238558097457),(99,117661972979867),(100,118207835963539),(104,633893310309017319552083755153),(106,1697926886896156725),(108,84122639949876),(110,1153061707776245979),(111,1148554809278390463),(112,15436669071),(114,136901614051368),(116,84122639835188),(118,97318390079528),(119,1878122549037973564),(120,117108525670534),(121,8560118009300698333224),(122,139103322218702),(123,105015374389413),(124,108208269694890482143649862),(125,15638257704),(126,7822122130718134927413),(131,136903627317395),(137,9798992004),(139,1153061707239350462),(141,16711622696),(143,9187487445194109542440),(151,97318524297256),(152,519972560685230348484112524615078029770796),(153,986374640124461203),(154,12416393256),(155,12415565864),(156,8523368657784918917252),(159,42207674657451950027520992465147461767),(164,972894629849669768),(166,1049422835884302376),(170,1540287703248683031),(172,1860056472005099558),(173,15089819494550180372486),(174,139102583947420),(175,8302007728900605714585),(176,26643054691),(177,27381252195),(178,1139547610023633044),(179,8523364120095532040232),(180,14647097636781151133702),(181,972878684850651281),(185,36267501628909720660308157246994266350012936290325),(186,138552828133500),(187,11745419304),(188,11611185192),(189,15503515688),(190,11073388584),(191,11074052136),(192,1144053407936053374),(193,1153061707776221399),(194,9150598493086072537208),(195,774709854475821097),(197,1139537164662710374),(199,876630),(200,1441221703773847599),(201,61151384132409216588825254691269525552),(202,11208286248),(203,6789194543930004275240),(204,8560118009300832550952),(205,1035923583015108649),(206,1148538315999994006),(209,309517049787010546424902369284),(211,136355080093737),(212,1116994422614433833),(213,15385134050510213914643),(215,9408857406568056324258),(218,136903694426152),(219,136903627317288),(220,968389931717607590),(221,563016481122983972),(222,8560118003803140194344),(223,8560081978854546145320),(224,968371787560853544),(225,963871485595402292),(227,14429642884),(228,101165137297460),(229,973113962778582651645198696488),(231,7969961814928018055300),(233,572025880273846332),(234,140754200305817),(236,288584705016476545311521678559403693219884),(237,1148557009174143191),(238,15237839349687421558878),(239,102266259734690),(242,14020966716627682312237),(243,5192918373956085552022920720220375),(244,56494765993919758142836481916966289428),(245,13578190807412156809261),(246,1657500592115269677),(249,138555177050236),(250,91819019894824),(251,562167574183387097222705300031698154930220),(253,1697926885419909167),(254,1153061707440677054),(255,77077581330138584218648710),(256,8560307158835310837908),(257,9372063008610239578206),(259,1013431976379170969),(260,1013431426489106584),(261,38388006936212298646700085),(262,1612345296145604655),(264,16913473660),(265,130870278536229392593764366),(266,262472003526792244406432153644),(267,774709855079800873),(268,7674773355910401163398),(269,10268893316),(270,8486470648991214256169),(271,972878684850552964),(273,4237604392511168465614293986215336967884095532),(274,911169812080145878400400572460),(275,13208413748961638400022),(276,684615321202122836),(279,15053115179580162408514),(281,1144030862041358423),(282,84122774044758),(283,9150553418602596302968),(285,207266465685557),(286,68010047306144916780023941),(287,175926021627949),(288,139650795970704),(289,77380587431177754084917405),(290,7969822186296669511720),(294,1153061709118316751),(295,7969961814928018055318),(296,77077544414130788321714342),(297,1148557008301678808),(300,9298226487218117181493),(301,38386863039906499495591956),(303,1711436583985127484),(305,136903694680104),(307,1144031967324389497),(309,139102583947416),(310,9408848402666194911316),(311,7261865241211832352359875430653972),(312,5111741690797339394883598773551157),(313,9445881502405955821775),(314,75263602223833238027272324),(315,1022594087723462385164412969030),(316,14362280022),(317,127007888285736),(318,117661972529273),(319,4381522934052627903213456376086673),(323,136904768684072),(325,1008898136020787240),(330,169881929121833),(331,9187487439146661371944),(332,140204444491929),(336,1135030266232471759),(337,8043744303019680432249),(340,104465953792135),(341,1139547610023682263),(342,130870721258093759498174490),(343,1044962122311327879),(344,9445872504552818409685),(347,4575283464424686731308),(348,9445746396616157946009),(349,1711436586065240109),(353,16711860310),(359,136904231084119),(360,69521204589670398946361492),(361,1035945576267456614),(363,7969822186296669520006),(366,4575269962973801226306),(368,101166211055668),(376,38387305910391853193617452),(380,16712015912),(384,21104030009140724628202379155176013868),(385,32039855016569794759639046),(386,9408681751888803446946),(387,9445881510652964102334),(388,17114325164),(389,77379554481080116186423441),(390,123709890871453),(392,1013427027301343385),(396,1459212463857246212),(397,32039153918680209994088487),(398,986407079945412756),(400,116561924366468),(406,1148538315932745878),(410,12027736550504854511622),(412,15973802024),(413,69294386217543248529812264674453372978),(415,126458200178887),(418,126458200121478),(419,1013431976379195524),(426,13909408028264298405941),(427,8302025743849005637777),(429,32039855025580842439712786),(431,32040297616812779986280454),(435,9408852906269715611783),(437,1040432679059775539),(440,1013428677709635731),(442,3910993494594889752580),(446,1139537163924217958),(449,1013430327178879126),(453,1531274456545730580),(454,9445881522747994726607),(455,139103053660317),(456,9445881507354093748369),(457,1139547610493493464),(458,1040455223410811033),(459,2150145892881844370974055009206316),(460,8322211925),(462,139103255052409),(464,124807321944214),(466,16711843924),(473,9445746394416463192209),(476,932341889620869256),(477,1032512115073645194084379697173),(480,9297848144166682435708),(491,169328750534676),(493,972895731307413637),(515,563000536660877332),(518,1441220604396478505),(522,136903762043032),(552,1148541614467260563),(560,129661795582611912733114394),(564,121508518387858),(566,122608030015634),(573,32039965719555534293139522),(574,8302025744948517314766),(587,138551150108725),(588,101166076821556),(591,7859209280796557885492),(592,954848892909838389),(598,13577943186409672802365),(612,91269733990452),(623,118209849376915),(626,83572884029492),(628,977399330800861350),(638,108209708004949294739423255),(639,1144053409075879989),(641,1139494275454263349),(642,572025880273862750),(644,5192923324204827137583255053860917),(647,9408875429215923265689),(651,65289816507425331895918645),(654,1148545463832207567),(658,1013431976379195590),(662,1139534415213011094),(663,229256563875893),(664,968378385436033177),(665,1441256892508053545),(666,1612345298024652847),(667,6247715075857482160860610263588900),(668,1531274456545263621),(672,1639378441399271468),(675,76775312959217785179201702),(686,1540298698364862486),(691,131407076245678),(692,118207768854580),(695,1711554783766814797),(708,1878068121400131634),(722,69823657410009289765077124),(727,10920963413135516311560),(732,4612240021110173220910),(735,140203303690415),(736,109414159106183),(739,9408979010907908071586),(754,9408979014756534509774),(758,119861063303365),(784,32947139713126520442175554),(792,14698553488),(797,1823994134176776196),(798,1842008532686258180),(800,15385147558008749203476),(802,2150190453584585897409895756611588),(804,3547445),(805,33551491928950896100589612),(806,9371990951566763212966),(810,1711436585126035509),(813,3252517),(820,9371959419221404950654),(823,3449129),(825,3547433),(828,1783483730447679532),(829,1819512527466643500),(830,1842030525603495980),(834,1148541614467752086),(835,9445872495206566863053),(836,1040435979876663446),(837,1153061709319749822),(838,122060220833945),(840,990910679572783237),(845,3547457),(852,202324166713454),(853,3449161),(861,188022327492615),(864,69825901346903),(865,1333091880732508167),(867,1139534415213011077),(870,3383639),(872,572025880273805399),(878,1143994578694602878),(881,13577362136837067915312),(883,963850593599782998),(886,123155101302916),(889,139104932864153),(892,3481959),(894,37480722203628425615786028),(897,62266173747773407411372166),(901,3481969),(905,138548934582325),(906,51177427936563469212387987540404125700),(914,51177427936563469212387987541813526534),(915,1117012568181407864),(917,1116976830361927800),(941,202316515500080),(961,572025877991931974),(965,1148557009174143198),(966,9408668237791386419350),(980,126451018555440),(984,1612349146651181143),(988,972895726811005060),(990,9445872500154570481852),(991,7969961797884849471620),(992,14020912673427523215401),(993,1139547610493493461),(998,563016477431971876),(999,990887036851560596),(1001,1013428677710028948),(1030,32039670540121858879045636),(1038,1116972980930379896),(1039,1387141674538803220),(1060,208915598770235),(1065,8117414155484079988869),(1070,208915598762037),(1072,8338919220998489481364),(1078,1540287703718486098),(1082,74959046177398833338679416),(1089,3416445),(1091,1720444884832018494),(1093,8117549263472565567628),(1094,1540282755446104086),(1098,3383679),(1099,32038969473756369778688004),(1102,3121473),(1107,3416405),(1109,1153045214430691535),(1110,3449173),(1123,262470492037476332793191841836),(1129,9224371956933029240979),(1130,1139529467276009619),(1131,101715093651496),(1133,3416373),(1136,140200551743650),(1137,1076479072627450006),(1138,51177813408810595619684113652467777542),(1139,8523409190731657134287),(1140,1153060607593250925),(1145,3383655),(1148,15384967400829514850324),(1151,1860056472005165118),(1152,563017031751532604),(1158,7969822188495894020229),(1160,1445724208050700348),(1163,139653010940109),(1164,1148555905367113890),(1165,1153061709319880926),(1166,37782953658532082238308398),(1175,1139538264241840292),(1176,1139514621251829917),(1177,13825794191),(1185,1711437685778513980),(1186,208915598884909),(1187,3514697),(1188,93098061454750995682852868),(1190,105016045478050),(1194,15385147558010427047996),(1195,1044959372122628260),(1197,9408852906269715611798),(1198,9482765988851342614706),(1205,1720444882952634419),(1207,1153061709319880894),(1212,7674638263315883761806),(1216,7674534665130284777605),(1220,828746454143238153),(1221,9150598491985956544632),(1223,7674552683927042113669),(1227,9150598490336890331256),(1229,124829560837006696595120190),(1230,9335169523762027266236),(1231,136903425990740),(1232,76473265944715673285705885),(1234,65289927034751441756282942),(1236,175925887369263),(1237,544992186337902630),(1238,17047216301),(1239,127558852591782),(1246,118761685827731),(1247,138001461330070),(1249,33249260460539738727956502),(1255,1139548160517439581),(1256,54500497985454437489163651991176626182),(1263,576949881743031782161312530582),(1264,972878684850667653),(1267,1022615853111144877463259627542),(1268,572025880273715260),(1271,8707854109071897624645),(1274,572025880273731646),(1276,9445881522747390787746),(1279,1044962122310688903),(1281,130857387475110),(1285,1540287703248683030),(1286,9408852906269715513494),(1287,1013422626637553797),(1289,1612349146651090982),(1292,14228693133),(1295,108205649932928860409086015),(1297,1657394489109307440),(1300,1139540462862303355),(1304,210015244730415),(1307,115461677011617815458734142),(1311,138004548583588),(1317,1130522268155822230),(1318,1540300898462031959),(1319,1153060607593250939),(1321,1445725307562344510),(1323,1531274456948449300),(1324,544961945942654984),(1325,1008928926910300366),(1332,131407076245671),(1339,9482775003198496850098),(1341,210015244501051),(1342,1697925782552551465),(1345,1040435979876483207),(1348,1044962119492427926),(1351,631424986680919950936589779111),(1353,213862125658156),(1355,1148548762098712766),(1358,1441220604396478512),(1363,4686036001304657494057),(1370,8117490733720443977873),(1378,563016480049487932),(1379,1711436586065690677),(1380,131407076188294),(1385,9335178530961348853917),(1397,69521536635570077949935753),(1398,15053020595190955098178),(1399,1148554809278136473),(1405,7969961822626411495577),(1409,196819494387791),(1416,6789108968389319204997),(1421,131407076384942),(1433,990910679573217413),(1434,124808395808902),(1437,175926021685289),(1438,210015244574814),(1439,1013431976379072665),(1447,544996034964373574),(1462,9335025395928627650713),(1463,1139528917520195737),(1465,1130525566757953671),(1467,8302007728900203028615),(1469,1008892638462648454),(1471,16040902799),(1479,202317522141225),(1481,69521425955105635693084806),(1485,572025879065714773),(1493,846828367532620926256339894294),(1494,1148557008704381135),(1498,828746454143139861),(1501,1148541614467629209),(1502,9150292209824074612856),(1504,1148557009039925468),(1506,9445881507353825247439),(1515,1148554809748234424),(1525,6247145584145743035067464222392326),(1530,123159933731020),(1533,122060287959187),(1537,8191327264454321799303),(1540,1540282755446358095),(1541,69827109380183),(1548,9408965508355497230498),(1551,1333091880732368901),(1552,117661570228361),(1560,1720444885033345086),(1566,1013431426018943123),(1567,572025879065493552),(1569,202317387915312),(1571,963883583310864535),(1572,1387137825308483604),(1573,1387177408666705956),(1574,972895729361297544),(1578,8191327264456402321558),(1584,97318457409577),(1585,1711436585126027349),(1586,217710416355372),(1587,8191322751510926114966),(1588,17614197995917986568899588593723547654),(1592,1711437685778645052),(1595,1477228511097069575),(1597,210015244632123),(1601,9298203972522206658692),(1603,1720444885033345118),(1605,202317387923497),(1610,9408956494009484279928),(1612,1697925787183595597),(1616,1148557008301424797),(1623,1153060609606656157),(1628,9445854485756329459865),(1629,1333122117772058631),(1631,139104932864156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2534081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4414780f70331 0xa440bb81de81ef 0x6663c688e104aa 0x213c0cc8179023d) (w 0x20a41cc83dd0f06 0x211419581b50892 0x1eec0728297001a 0x47e17c85ac81cb)) (q (w 0x2762cc809d0f25 0x2ed2011c00d0045 0x91c0cd82650552 0x1034171828d0522) (w 0x956164869b0c92 0x1d6c35d810113a1 0x1cdc20f886d04be 0x202c35886d70e1e))) (q (q (w 0xf741cc832b108e 0x6c45bd8988852f 0xbd41488189033e 0x956339823904aa) (w 0xa8452d80f90bb9 0x220c37c800908ea 0x1d5c36786d300e6 0xb8c07f821b1416)) (q (w 0xa5c34d840d04aa 0xf7401182c90f26 0x106441480810732 0x8e400688450656) (w 0x2604e80e5053e 0x8e208869104e9 0x2600482cf109d 0x153c4798a1f11fd)))) (q (q (q (w 0xe74368884c8103 0x276004884b0832 0x14a072c17d0931 0x244258069013a) (w 0x27603c812480a7 0x1a6c16482311351 0x6c0bec59f0e46 0x212c20c839d109a)) (q (w 0xb1440f421b8012 0x5ec113884484ab 0x166c38b88f30312 0xfa113c0091096) (w 0x167c38b86cd02aa 0xf940d58163007f 0x1a8c18c8c770c76 0x211c405867d0cf6))) (q (q (w 0x251c53e87190436 0x14f4001859f0e42 0x212c1ce884d0ba6 0xb940aac4190012) (w 0x167c391869b081a 0x212c20c839d109a 0x11ea0b1c1710012 0x176c62183cd0b6e)) (q (w 0x211c40581631916 0x1c7c38587191106 0xb242cf80030472 0x24425839d109a) (w 0x1d6c60441638832 0x2b1432a89010b72 0x1b3438c88830592 0x167c38f870b0e2e))))) (q (q (q (q (w 0x9a460f81548357 0x6ac0b181bb1896 0xb2410d880b0472 0x167c39186490ce6) (w 0x212c20c839d109a 0x54c44641558012 0x1b3434d8a9d042a 0x192462587cd0e2e)) (q (w 0x14fc29e859f0e46 0x3ec4d741638376 0xc8c42281ab82f6 0x213400180c50f62) (w 0x1064004884b073a 0x19f435181630ada 0x6ec62585850a7e 0x86c423880b0f9a))) (q (q (w 0x1c5c47987230c92 0x21342cf8721128e 0x244258419073a 0x15b42be85da818b) (w 0x89c1958a1309fa 0x65c07d8189108a 0xe74426813501e6 0x8ac20c80091096)) (q (w 0x72c331875700f2 0xb2410d884703c6 0x1c6444187230c92 0x21342cf871711e6) (w 0x244258419073a 0x3ce0aa80c502da 0x16cc2bf80ff1755 0x5b60f089450332)))) (q (q (q (w 0x414376801d06e9 0x186200ec8470212 0x163c0bd861b1636 0x6641468291039a) (w 0xb8c09a816d003a 0x55406280f3153a 0x1c5c34d88830d9a 0x1eec2cf87230e32)) (q (w 0x18bc4268053109e 0x2420c884b073a 0x3dc0de40098036 0x14e0488568803b) (w 0xe34048c0f513f1 0x2e4a062c4bb0026 0x255a079c4bb06ce 0x642b081df02f2))) (q (q (w 0x186c08b861d0b96 0x6207bc4e70026 0x2faa08bc30703fa 0x1304547415583c2) (w 0x24cc5bf80e107de 0x3b404380af0226 0xa2c0cb40af832a 0x4940bc875701da)) (q (w 0x4d40868199029a 0xc8c4d540e18026 0x7043068189086e 0x164c2c884e30742) (w 0x13ca0a6c10d026a 0x44a0b6c54502f2 0x662038c07100ee 0x4d4009810d02da)))))) (q (q (q (q (q (w 0x1664317814d01c2 0x1664317839d108a 0x41406c81c881c3 0x132407481f481b3) (w 0x36646b80d90392 0x1be0ca806f032d 0xb82070c0e10ee9 0x3a609b81950222)) (q (w 0x1d5c03880af09d1 0x238c1de8095086e 0x2fd4260824d1236 0x7340e887930486) (w 0x60c09a810d0332 0xe742e180e10026 0x5cc32d8948815f 0x192c46386791606))) (q (q (w 0x1d5c065809c81c3 0x15bc12f80e104aa 0x229c44188f303c2 0x1c5c0cc80270c92) (w 0xb240be87230e32 0x21342cd8135021a 0x10640c78829108a 0x27605780050026)) (q (w 0x274057c009106d 0x36608680d8813b 0x2763ba809d0035 0x16345b98ac9085d) (w 0x217a088c61b0c3a 0x434471414d90ba 0x5ce22085e503b6 0x11040bec1351899)))) (q (q (q (w 0x15a0c1c45100e2 0x170c3118025195e 0x60c0ba827d0377 0x6f604e80030026) (w 0x3b406b806f0dcd 0x664588812502f2 0x372037c079026a 0x11c04384d500ae)) (q (w 0xc4c4aa84751116 0x5fc50780850106 0x1bc082807f022a 0xc0098599005e) (w 0x1be13e82c90ba2 0x1e40b580e3043d 0x166409a806f005e 0x168c38c818304fa))) (q (q (w 0x1dfa017c1bd013a 0x1372037c0030376 0x17940ed8495076e 0x1ba03fc4bb0c46) (w 0x1d8c04e802f0026 0x62c3ca406f805e 0x161429a80e08107 0x95405582650a7e)) (q (w 0x2ae44182c904be 0x178401e832f0345 0xf615d853f01f2 0x37616482e501c1) (w 0x8942c2832f11c9 0x3740e28535041a 0x1405580cd007a 0x229c2b782c904be))))) (q (q (q (q (w 0x15c40ec403d9106 0x8c4070884906aa 0x2d401e8a9d047e 0x1c8c324869b0ade) (w 0x1c7c385871711e6 0x97c01388a7000a 0x168c38c88830592 0x21743bb87730976)) (q (w 0x220c04e800300de 0xbe01785a30e32 0x36201ec8d70385 0x1394072406f805e) (w 0x62055c0e9026e 0x2aa06cc3d1079e 0x1dca037c02f00de 0xbc0378003007a))) (q (q (w 0xbc0c18770805f 0x161c0aa403d813a 0x404081803f0332 0x170c09a89e701fe) (w 0x209c19588030c46 0x2b1c581891c80df 0xb942bf858307c6 0x83438c8883007e)) (q (w 0x166c38b88f30656 0x2b1c2b687b08157 0x2ac2bf8583153a 0x220c391869b007e) (w 0x166c38b88f30e32 0x1dc40378833007f 0x20ac41388030026 0x166c38b87230c92)))) (q (q (q (w 0x20cc650878e80df 0x6c03782bf0592 0xbe017803d013a 0xf600980531775) (w 0x318c62182230af5 0x1be057877480a7 0x43409a81670039 0x3ec27382af02f6)) (q (w 0x2ae0178775013b 0x5b418481b9035d 0x3ec4d785bf09ce 0x2ac03740dd82f6) (w 0x31631180c48157 0x10c408984d5010d 0xa4c2ca8257035e 0xabc2df84bb02f6))) (q (q (w 0x7a043c4e701f6 0x5fc03a84d90d52 0x1d1c04381c70856 0x3dc38f805d0e16) (w 0x1dfc05a859b0ec6 0x26bc06e809d0976 0x14642a682af0a3a 0x4c273817b01f6)) (q (w 0x315200fc0ab005e 0x176220810d026a 0x17c00e81350ee5 0x3ec4d781ff13fe) (w 0xc017817b09ce 0x188c048401f803e 0x12ec02e40758976 0x15402f801c80bb))))))) (q (q (q (q (q (q (w 0x139c07d89af03fe 0x1aec44b401d82f6 0x4d402e801c80ab 0x1dc4017817b0156) (w 0x12dc151401f803e 0xd2c2c28b4e80bf 0xf3415b85af03d6 0x187c2a68b8f0aea)) (q (w 0x174417182e505d2 0x56a043c2390b86 0x1bfc23a83fd0d86 0x15042fa83df031a) (w 0xf2c29d86fd056e 0x17445c78575079a 0x1c7c38588a70ce6 0xafc11f87190472))) (q (q (w 0x1c8c34d8b3b0582 0x273c05940918b46 0x154460c86790a8a 0xafc160854d0aa6) (w 0x21c59d823f0122 0x192434d85c30026 0x1c6438f870b114e 0x1c8c33982391976)) (q (w 0x2da043c01f0b46 0x14da048cc6502d2 0xafc17f809102de 0x8e42e185c70bea) (w 0x2ac24e87928157 0x130425f80190a86 0x43411c8cbb010e 0x1ac0c78013108a)))) (q (q (q (w 0x1924339869b000a 0x168c38b88f30e46 0x1ac41b8775003e 0x103465d8090810f) (w 0x1a6c339864911e6 0x29f416487230e2e 0x21342d080918472 0x21c4058847108a)) (q (w 0x1846414087803e 0x69c3ce875f00f6 0x4342c884410b32 0x7c0b984bb040e) (w 0x8840cd4061810e 0x2ae2e0861f0526 0x4342c685950a66 0x1a6c25d8bbb040e))) (q (q (w 0x168403080870e46 0x3043b14061803e 0x1e2c2a685750a76 0x4c11c877f0976) (w 0x7c2d0871f0e16 0x2e3a030c061010e 0x14f448e864b0796 0x2ce17282e900a6)) (q (w 0x7c2d0809100c1 0x186001818f000a 0xb8c206808310ad 0x4342c685950156) (w 0x1ddc25d8bbb040e 0x21c2d187230d36 0x27a030c061003e 0xb8c2ba8b3b0a76))))) (q (q (q (q (w 0x8e43c5868b0a9a 0x14ec5e040838c46 0x8e44b7854d0aea 0x20c25e80f50c46) (w 0x152404f4091803e 0x24417188e11676 0x4c311808300ae 0x201c0594091803e)) (q (w 0x97c00182391076 0x29f4206801f05a6 0xc04881750592 0x229c391869b010e) (w 0x1c7c38587191106 0x18600f80610b3e 0x24c4043c53b1339 0x157c2b08575071e))) (q (q (w 0xb8c3c980b90a9a 0x8e400985991676 0x21c2ba4091803e 0x21e2cc80b90a9a) (w 0x35c09e833d0659 0x2240a5814716f6 0x43404382f311c2 0xa45bd8140810f)) (q (w 0xbcc04484e708d2 0xcdc05c8c19012a 0x1d5c043838f0abe 0x4c04882bf0f26) (w 0x1c2c391869b00c2 0x8e42e185a30e3e 0x24c44744087803e 0x15342b086090aea)))) (q (q (q (w 0x99406580508123 0x52a04ac24704ae 0x6840d2893116f6 0x22c1c780950526) (w 0x2cec3ab82e30f26 0xcf40d28a02813f 0x2ad43ab40b396f6 0x1e4c1c780910166)) (q (w 0x184009809f057e 0x1c2c39186490d36 0x6408685a30e3e 0x8e404384c1097e) (w 0x10a043c84d003e 0x1744206862f05c6 0x168c391869b0b32 0x5a438a4043821a))) (q (q (w 0x19c19483528123 0x231c048809f8796 0x97c17482e518ca 0xb2453e840d004e) (w 0x220c39186490d36 0x1c640028721128e 0xde420c818f0b46 0x10c26084bf0032)) (q (w 0x10e3ba801f010e 0x67400c8a0f0f39 0x21e2208395021a 0x1654053c0a70a61) (w 0x103417182070b1a 0x12ec2d187230d36 0x1104052801f010e 0x10c25d8061018a)))))) (q (q (q (q (q (w 0x10c0628060810f 0x2472021c0870efe 0x31940298091013e 0x14e12f82e905ca) (w 0x251c3858a9d000a 0x1a6c32488a71106 0x1c8438f8a7d004e 0x8e42d187230e32)) (q (w 0x14bc38c40878592 0x10c00f85a3010e 0x21e00188370087 0x20c02b85431781) (w 0x1c8c38f869b0e16 0x7c07a80030b46 0x14c54e4057975a 0x229c44189470e16))) (q (q (w 0x1c7c53e869b0c92 0x9c39187190e42 0x8e441d88070b46 0x18402b81750592) (w 0x10c00f8003010e 0x7bc4bc40278036 0x28342c680aa8087 0x14e2029c4bb12b6)) (q (w 0x9c4144057983e 0x76c471807480c3 0xb8c053805280eb 0x165403a8833081a) (w 0xf408682070b1a 0x1dc425d80130882 0x1842d187230d36 0x17a01ec027003e)))) (q (q (q (w 0x4c0128caf097a 0x170c0308623007a 0x9c41980270f1e 0xf940b880d2804b) (w 0x10740b1864f04ca 0x55c1748a93111a 0x1c5c366864902a6 0x1a6c2068a7d0592)) (q (w 0x200c41685a10e46 0x94013803d104e 0x6c00f8239003e 0x96206801a803f) (w 0x2cca013c2070eed 0x16742d9871901de 0x1dfc05a82c90c3e 0xf600f868d07ce))) (q (q (w 0x14e00f868d0ee9 0x8f202fc0130175 0x44c346802711ce 0xf9c1b38685021e) (w 0xef401e40278872 0x149401384fb01e6 0x1a14087811300be 0x14c21c83e706ce)) (q (w 0x127c1ed4027803e 0x43c0898525004e 0x10e41f383670d0a 0x9e009801f00a6) (w 0x1e4a01ec0eb0225 0x10643ba843d04da 0x9c25d801f07ea 0x35c07186dc804f))))) (q (q (q (q (w 0x218410b803080a7 0x17d40a5858b1432 0x17e12583028063 0x18608d81350ef9) (w 0x1d63ca80e70eed 0x93a041c2db030d 0x434043c443053e 0x29e0c588448123)) (q (w 0x135c13981e7011d 0x23e31280590976 0x1dd2059c2f9050d 0xc2c3a340b58122) (w 0x28fa05cc627087e 0x32bc1c487bd0106 0xae400c8a0f0a86 0x189c15580b91972))) (q (q (w 0x10fc1c982f9087e 0x2a9a041c475016a 0x2ee16480b985da 0x23a060c00d0eee) (w 0x1e04047c43f001a 0x20c10884750182 0x2ca041c091016a 0x20e05a8083087e)) (q (w 0x1c4c05c40b58ec6 0x1e543c986f30422 0x1e4c047879f001a 0x20c05a81b708ea) (w 0x1b1c0e3852c8107 0x2d6041877c811f 0xd42060c3ed040d 0x49c4de80650646)))) (q (q (q (w 0x32c1fc86ab00a2 0x128c59d825b0d2e 0x283c11b886905da 0x2dbc41881850116) (w 0x110423a830b0c52 0x8e405a884b0976 0x318402740d38106 0x11b45de81d103ae)) (q (w 0xafc0a3814b017a 0x265c23a80b501a6 0x212c0c2808b096a 0x1e40be40bd8106) (w 0x2d44258441017a 0x163456940bd8106 0x20c05e875c81a7 0x37603081ce817b))) (q (q (w 0x1d74060c0c1132d 0x2d422080bd09b2 0x2d623a80831096 0x2f622080c109b1) (w 0x18408689e101b9 0x20c05a879a80c3 0x163c53486188107 0x11f205ac28d0522)) (q (w 0xc02060c4b50972 0xb3433c40dd8aae 0x4c0ef40e1858a 0x3a6009891881cb) (w 0x1692075c0131261 0x4c4d040ef8026 0x3de009894c81e7 0x9fa080c013035d)))))))) (q (q (q (q (q (q (q (w 0x4c05f410f8026 0x1260098048817f 0xc1209bc0130331 0x36c03840138026) (w 0x4ac01c81968283 0x2bec0388241067a 0x17426f8291051e 0x43409a817b048a)) (q (w 0x4a406b80708073 0xfbc087405d825a 0x1104030412b85a2 0x1863cd877d1096) (w 0x84a0a3c44116ed 0x2a43a2818d012e 0x4740458b3d056e 0x13640e787270946))) (q (q (w 0x1254015812b06ae 0xb043ae83c9079a 0x288c5c78867057e 0x1c1420681ed1676) (w 0xe0c176899b0d26 0x1104434854f021a 0x2154425877d0f36 0x190204bc0610472)) (q (w 0x4f434a82010196 0xb8c1798309081a 0x16342ca85910156 0xb2425d895b141a) (w 0x114403f8867021a 0x20c0d380970a1e 0x1df43cd884b0882 0x57c418407f80c2)))) (q (q (q (w 0x1df4425879b0882 0x4e415f80d2812f 0x128c06580d704b6 0x2ae086844101de) (w 0xbb44a1889d0819 0x18c426c40d38592 0x1fc1ca877c82ab 0x16442a3853082b7)) (q (w 0x4e419e81a50b2a 0x25720afc0d7177a 0x25402884e107de 0x13dc46d8a190712) (w 0xb6c59d81870d2a 0x139c2a18031057e 0x21a4176809707ea 0xe0c3938a0f02be))) (q (q (w 0x18424a815b021a 0x1fc4258441018a 0x552018c77d0f36 0xe544c58727017a) (w 0x21a425d80a5141e 0x184018886701a6 0x212c220807f0106 0x1054018c77d0f36)) (q (w 0x144059803080a3 0x304245801880c3 0x3d4068407f8972 0xc431384b90e8e) (w 0x136c24a8762812b 0x1dd40108627012a 0x84204ac03100a2 0x20c3c0809501a6))))) (q (q (q (q (w 0x442030c03100c2 0x3425d862501be 0xc402880610eea 0x186048879280a3) (w 0xb5a03fc07f0d19 0xa7c03f80870a2e 0x840838443021a 0x86018805100c2)) (q (w 0xc6195854f04ed 0x13dc4308035008d 0x3c40898259063e 0x14605687d2806b) (w 0x14401a80290e4d 0x176a01ac48f09ce 0x1462da89430c42 0x962da8a530049))) (q (q (w 0x21d201ec0db0079 0x265c1ea406180e6 0x123427088ab0d0e 0x1c608280708107) (w 0x111c3cd805d0292 0x1df409a884b1062 0x24619181aa810f 0x21a425787830406)) (q (w 0x8441f839907ba 0x65c076875c812b 0x4945de819502f2 0x1d7204bc135026e) (w 0x2543be809700f2 0x172404680e8812f 0x15342ee861f08ea 0x5dc14489c301f2)))) (q (q (q (w 0x392046c0ff0312 0x1d74076812f0026 0x220c37c808d032e 0xcac50586cf0da6) (w 0xf7400e817f10aa 0x325407f883f0732 0x41403b8a0f01c6 0x1e6c04a80970e56)) (q (w 0x20fc04383990592 0x1df409a884b0042 0x8641df89808027 0x9427f8866810f) (w 0x4c17684af0406 0x96010883f10d2 0x20e31182530105 0x24c44581f904e1))) (q (q (w 0x12401a810f034e 0x1a441b88411063a 0x123c18880e70106 0x20c422380250f36) (w 0xd6009884b0efa 0x91c2a6829504c9 0x320c1b285668107 0xa442c7819f0c3e)) (q (w 0x2ef409083a1051a 0x2a5c641408d81c6 0xd9424b856510a6 0x13e40218186812b) (w 0x26fa04bc98f0642 0x2dfc04d861f0336 0xd941e78095012e 0x28640c384f8812b)))))) (q (q (q (q (q (w 0x73424b804710a6 0x13cc4998042812f 0x2a5c26a89bf01d2 0x25c2b3861d0c3e) (w 0xfd40468259012a 0x1e6c3ae81a700d6 0x20fc01a877d004a 0x10e009884b0042)) (q (w 0x2dc2b7825f18d1 0x229c44186bb10da 0x1a5436688f311b6 0xc2459d81e10d26) (w 0xe6416483dd05c6 0x52c0f88046811b 0x2d409181210162 0x12f426684cb0116))) (q (q (w 0x1d740468043192a 0x1ac42d881b10aa 0x212c01280130f36 0x8441f80350efa) (w 0x2ef40908a828087 0x52c0f883b8812b 0x68409181010112 0x16342c789bf051a)) (q (w 0x13da04bc55f0c3e 0x11c50c8085030e 0x964273875d07ea 0xd4009879b00d6) (w 0x25e204dc021107e 0x187c26a89bf1266 0x265c26e40a58c3a 0x2c62e48605015b)))) (q (q (q (w 0x2864bc804f0141 0x294058861b09aa 0x734044814b03e2 0x1d7404a80970136) (w 0x1df43cd804309ce 0x99204bc84b004a 0x32c5de812106d6 0x624147409b8efa)) (q (w 0x19409182570362 0x2961b783b91116 0x2b62e486070159 0x185a050c0890141) (w 0xf2426a8b8f0a9a 0x3dc05280ad0142 0x19bc385809b0296 0x1a5434b869911b6))) (q (q (w 0xc2417a8b3b0112 0x1d7411c809705c6 0x1e6c1cc82c90086 0x20fc01a80250efa) (w 0x25e009884b0042 0x11c24b81f10141 0x5c128409b8296 0x2ef406b8095034a)) (q (w 0x132c507808b0136 0x25c64a84bd096e 0x1ac02184e70eba 0x1df442580250f36) (w 0x10e010883f006a 0x11c1b781f10e05 0x214c04284971116 0x42408a81190eba))))) (q (q (q (q (w 0x1ac021872b020a 0x20fc01a877d0f36 0x263c64140438042 0x18743ae858b078a) (w 0x21540d3808d0c36 0x1ac1fa885b1036 0x124c186877d004a 0x20fc01a80130f36)) (q (w 0x134c26884c70042 0x2cea023c84b0086 0x185c17185b31222 0x134c023855f022e) (w 0x11d41868493098e 0x4c3cd82c90086 0xd41cc884b004a 0x18a021c021107e))) (q (q (w 0x20742b38b7f0442 0x1724469861f00c2 0x13641e780d9067e 0x1be4137404780f6) (w 0x1b5c36980cb0c92 0x21b4031c08b0136 0x128c64a84bd099e 0x8441f885b1036)) (q (w 0x159a04ac84b0026 0x1724429861f092e 0x11c1e780d90e56 0xf741c8809509b2) (w 0x216c046804300d6 0xb2442a875d1036 0x1df4012879b0732 0x212c010883f006a)))) (q (q (q (w 0x88401b40478026 0x95c1a282930336 0xde093806100da 0x3fc50583bb0d9d) (w 0x12f41e780cb006e 0x11c23a830d080e 0x21540d3808d0eba 0xb241ee885b1036)) (q (w 0x1df442580250f36 0x8441f80350732 0xa4a01bc0430026 0x17a023c61f0106) (w 0x1c941328b8f0ab2 0x1a6446d88f90e16 0xc2459d81e10d2a 0x694065804705c6))) (q (q (w 0x18440e81270082 0x36422b85c911a6 0x216c40d84d90792 0xdc3ae804300f6) (w 0x1df43cd83990592 0x8441f8035004a 0x147a023c0131096 0x2ef406b81a5002e)) (q (w 0x133c304808b0136 0x11c64a84bd096e 0x10c1c8806b00f6 0x1df401b84e70eba) (w 0x8441f80350f36 0x187a023c84b004a 0xa0406385c914ee 0x5ac0a1888b050a))))))) (q (q (q (q (q (q (w 0x283c0718085192a 0xe44023872b020a 0x139c3ae804307ea 0x943be879b006e) (w 0x11e4258021006a 0x177418181030ab9 0x1b34441895504be 0x147c34986950646)) (q (w 0xe6417182831676 0x11841ad842080bf 0xfec0a9814f02ae 0x1a6c36688ad1676) (w 0x1cdc39687330e6a 0x17c30f85b30bba 0x157c06580cd02d6 0xc34203839f097a))) (q (q (w 0x139c3ae804708ea 0x1e6c1648043006e 0xd41ee8399004a 0x1df4010883f10b6) (w 0x1042009c84b0026 0x2c0248371021e 0xc4422383f506de 0x84037402581ce)) (q (w 0x46c2228262806b 0x189408f40378026 0x11e22581b48087 0x522024c00d0eee) (w 0x32fc108405f80f2 0x1d8a030c0350026 0x1ae01a8013008e 0xa7c57780b90f3d)))) (q (q (q (w 0x343ca82c90ec6 0x4c0358061006a 0x1ae4cf826a80c3 0x125415888ab0a11) (w 0x39c3e184450c4e 0x7cc03581f302ca 0x841618399006a 0x142035c0610026)) (q (w 0x129425580310e5a 0xde01b80348063 0x169c27987cf030d 0xc7434885ed1156) (w 0x111424784110b22 0x39c18880bf04b2 0x1ddc03a802280df 0xe443a34023801a))) (q (q (w 0x123c05d87810c4a 0x123c0374075888a 0x174401b802300ea 0x123c009844500d6) (w 0x9e2011c061006a 0xc436040378042 0x46c17c8bd7106a 0x34415882d1006)) (q (w 0xb2401a80230026 0x122018c03700d6 0xd401b80311736 0x1e02018c01300d6) (w 0xd408d8043008e 0x20aa018c0310026 0x3401188510416 0x9e403580050026))))) (q (q (q (q (w 0x1ac1648c3f0042 0x216201bc0310472 0x4c00687770532 0x87a021c037006a) (w 0x5ac071805300da 0x1e043b0844b053e 0x21b40318018808f 0x36426e84a3097a)) (q (w 0x1b3402a840c8093 0x1cdc39681e10d36 0x16cc2b285dd01d2 0x186c30e80cd019e) (w 0x11d418684c7080e 0x112c3a3808d0092 0xb241ee80050ba2 0xc32024c0590c4a))) (q (q (w 0x14e1c880d9178a 0x12402981d50e8d 0x1ea4023862500b2 0x10c1d28239001a) (w 0x4c0108279006e 0xc401a802300c2 0xec392400d80d6 0x861be88568027)) (q (w 0x8e3ce80070f21 0x29ec17781510559 0x225439182c50492 0x6fa018c5b50e2e) (w 0x5c1f4810101da 0x16fc2af8c210022 0x3ec19c81ab03fe 0x5e0bd84e704f6)))) (q (q (q (w 0xf9c36388d50271 0x7a201ac7630872 0xd3a01bc57f0b76 0x12c446383cd062a) (w 0x8fc2fe86010b76 0xc8c1028c7b05da 0xce40d5864d0a9a 0x1de400284e701f6)) (q (w 0x1c5c44a87230d36 0x1e042cd8721128e 0x1dc40bd800d004e 0x1dfc3ba8777006a) (w 0x9c3c0823b0ee6 0x10e006859b0ee6 0x251429e809103ed 0x16d4638803b05ce))) (q (q (w 0x1ddc3bc800501aa 0x1c6444187230d36 0x342cd8717112a 0x10c281877f0592) (w 0x1e0400b8746808f 0x10640018771008e 0x5e00687770086 0xbb459e8037110d)) (q (w 0x1c644538779000a 0x1e042cd8717112a 0x7ea01bc00d004e 0x13418d863d15da) (w 0x56447f84a90962 0x33c1768b3d047e 0x23c3b88037019a 0x1c8c34d8779000a)))))) (q (q (q (q (q (w 0x1c5c44a8c7b0efe 0x9c3c0854f0eea 0x3400b859b0ee6 0x326415d82f0806f) (w 0xdc64385b51862 0x1c644418779000a 0x153c2cd8717112a 0x343b980270f02)) (q (w 0x1401f4037802e 0x3400b80030452 0xe2c4634017806e 0x17fc25484b10dc6) (w 0xb741fe40379462 0x16cc2bf85bb095a 0x229c3bc8005006e 0x1c2c38b88950e32))) (q (q (w 0x1d8c24a823f0e3e 0x2cec160877f0472 0x1684391869b05da 0x10e3ba800d002e) (w 0xd7c15a820505ed 0x22402281c70d12 0x5140d981ad010a 0x10c06582610296)) (q (w 0x1d1c24a82bf0582 0xbb43b1823f1676 0x6a411c80350ee2 0x1de43ba85990efe) (w 0x168439186730d36 0x9c3c08777002e 0x2ccc1a34035801a 0xf9c47382090182)))) (q (q (q (w 0x295c46340438872 0x8bc282855501ba 0x11600682550cfa 0x4c425882490675) (w 0x16d4006889513ea 0xbc406e8504808f 0x97c1fb804705de 0x16d415d89e903a6)) (q (w 0x1622023c00d1106 0x5a40b0809f072e 0x11c16280e104ba 0x1c8c3248a31008a) (w 0x1c844a38717112a 0x220c2b785b50576 0x342d08719114e 0x1e0401a80430ee2))) (q (q (w 0x143ba8773004e 0x1ddc00b800d0ef2 0x55c0008c64806b 0x1dfc53e840d0003) (w 0x1a6c3bc80350a06 0x1c5c36687230ce6 0xd600b800d0b42 0x8fc0ac818d0cf9)) (q (w 0xf3459e82ed045e 0x1e042a78b8f18f6 0x1de40028773004e 0x1c5c44a87230d36) (w 0x5c2d0871f0e16 0x8a200bc00d006a 0x10e00680170006 0xd4021803f002d))))) (q (q (q (q (w 0x213a00bc00d000a 0x213a01ac00d003e 0x11641b8043804e 0xc0618a4d00a1) (w 0x1c5c36687191106 0x11e164800d0b3a 0x12642b80a70f29 0x1e42026c01f0301)) (q (w 0x4a028c79f004e 0x9143ac40138592 0x5c2208135021a 0x8d403b890c80a7) (w 0x15600b813500ba 0xe600b84410071 0x19342b18c471511 0x4d40bd83390356))) (q (q (w 0x139c07d801700b3 0x7202ec8390bf2 0x174421801d826a 0xe402ec0171072) (w 0x211201cc05d00a6 0x5c01c80af013a 0x139c07d80588073 0xe420c801d803a)) (q (w 0x5040964053802e 0x1d6202cc0170252 0xb4c223813500be 0x14c00b80090832) (w 0x72004c00d0072 0x16200ec017013a 0x111c00b814900e2 0x14e00b8135015e)))) (q (q (q (w 0x74029802f0465 0x140234059801a 0x340048003105a 0x162004c05900a6) (w 0x2400e80211816 0x79433e4009801a 0x14176822f0062 0x220c391869b0b6a)) (q (w 0x11e441d80218e32 0x1c8c34d803b1202 0xb242cf8717112a 0xbc42185b5104e) (w 0x3400e800900a6 0x167c38b8895190e 0x14c01788431072 0xc6004800d003a))) (q (q (w 0x15fc118819303f5 0x23fc11f88870636 0x141768b3d02b2 0x1c8c34d883b104e) (w 0x1c7c3858719114e 0x20e4018854f18f6 0x210c2cf8717112a 0x74029802f0012)) (q (w 0x844fa4009801a 0x2b1c4f4838505da 0x220c00685b50592 0x624633401d8e32) (w 0x7740ac83230946 0x166c38b82ed0102 0x5c0868135001a 0x8600484190072))))))))) (q (q (q (q (q (q (w 0x34022844100a9 0x1440048419002e 0x2400684190042 0x4cc19b80188013) (w 0x3bc3df8917137a 0x9c093812b00da 0x5c086807b001a 0xbe4d2800c8043)) (q (w 0xbc42281a5027d 0x73c0108b7b023a 0xbb43c9875700f6 0x3400b810d004e) (w 0x2411681908043 0x84021800c805f 0x18b452780368043 0x1c6445380050b32))) (q (q (w 0x1c7c3858717112a 0x192462483d705da 0x20a442685a30e46 0x1b0a018c00d0012) (w 0x20342fe88c7041e 0xc542bf83df073e 0x100c1fe80570032 0xc423a849d0912)) (q (w 0xafc16482fd109a 0x1c644538673000a 0xbb44148717112a 0x1c8c3248c4907ae) (w 0xc600680090b46 0x19f44b58315045d 0xc4017826511f2 0x9c00283d71892)))) (q (q (q (w 0x192434d8719031e 0x168c38b88950e46 0xbb4414800d0012 0x5c010843d006a) (w 0x12c1fd40318832 0x8bc2bf83350606 0x18042fe84b10952 0xd7c31e820f0d4a)) (q (w 0x6b452c864500ce 0xb1c16082fd04c2 0x1c8c339818f000a 0x1c5c44a8719114e) (w 0x242d18721128e 0x33c06682ed001a 0xbb40188b3b0073 0x168c391869b006a))) (q (q (w 0x20a420c800d0012 0x1e4c00b8021087a 0xd5c55a80188043 0x3ca018c0170882) (w 0x540e881d70736 0x440a38c0308da 0x52c0a2803100fa 0x30f2008c4950056)) (q (w 0x4ac1e08031072a 0x43409383830ebe 0xb2415f80170882 0xe0c00482bf0022) (w 0x5c220810d024e 0xbfc11c80088023 0x1c8c34d801105da 0x46010800d0b3a))))) (q (q (q (q (w 0x26c1a885eb13dd 0x22c1d983230062 0x1ee400c89bd187a 0x1ec095806d072a) (w 0x1c844a387610cd2 0xe0c00680270b42 0x1104086812700ca 0x4600880170042)) (q (w 0x1d7c015c6290765 0x5400680270b32 0x51c220810b0706 0x150c0554031802e) (w 0x4c176899b0092 0x5411c8c49000a 0x51c220810b0706 0x106438b8895031e))) (q (q (w 0x38c08980410196 0x192434d801701ae 0x34004859d0e46 0x31240c780130062) (w 0x1c5c34d8649112a 0x24002859d0e46 0x1040658419001a 0x35c07181130042)) (q (w 0x1d82009c0170022 0x4c01385990056 0x42c1c18015001a 0x44c01081470882) (w 0x5c00880d701c6 0x31842a48ad28057 0x16c04c8a4b01d6 0x19a404580a9009e)))) (q (q (q (w 0x47400a802b0ec2 0x2400981cf0706 0x51c220800d004e 0x38c089810b0042) (w 0x4600b801101ae 0x1c4c017801d0f39 0x342ce87230d36 0x4e20c818f0022)) (q (w 0x61c2898511125d 0xad400c81d10526 0x32425c8aeb0276 0x26f45fd825707de) (w 0x49c039806d0226 0x110408683830012 0x1fc2504015802e 0x5c220810d0706))) (q (q (w 0x12e459a85968057 0x26f45fd825707de 0x21c1e18b3e805f 0x3f401989810432) (w 0x28dc015803d005e 0xe0c06c8717112a 0x1d2400a8441021a 0x342ce801705da)) (q (w 0x26b40c3892e8057 0xa344ef85130032 0x95c1f784df0972 0x44c4de8bfb043a) (w 0x2408e802d00da 0x4341c1800d004e 0x5401580170882 0x8400880130e92)))))) (q (q (q (q (w 0x44006841900a2 0x4405780168023 0x8d408787548027 0xdc45b6831d0016) (w 0x5c22380e70622 0x444138841091a 0x2e00887910026 0xe40518a29006d)) (q (w 0x2cec11f82bf0582 0x13441d800505da 0x1c6445387230d36 0x1c7c3858717112a) (w 0x2400682390b3a 0x2c1fa815d092a 0x2e00888410026 0xa409e81a70401))) (q (q (w 0x22ac049862903a2 0x164400786e7021e 0x10441b8831d046a 0x123c22387d3063e) (w 0x342cc80e70622 0x1e4400585d10012 0x3e00880170026 0x1a6c44a803b0039)) (q (w 0x99c2ce87230e2e 0x34164800f003e 0x2e00580111076 0x92007c31d0bd9) (w 0x111c3af800f091e 0x8c07380130622 0x2c0038011002e 0xfc000400f801a)))) (q (q (w 0x1c5c3668673000a 0x1c6444186490f82 0x1674391869b081a 0x3c005800d0012) (w 0x167438c8883029a 0x6006800b000e 0x400f80691069 0x6c006800b0006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h16 h28 h32 h36 h44 h52 h56 h58 h59 h64 h91 h96 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2534081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4049,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R Z2142 u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z192 u100 100),(R u91 Z1370 91),Z2358,Z3560⟩,⟨(R u15 Z525 15),Z1659,(R (R Z2615 u52 52) u59 59),Z3820⟩,⟨(R u114 Z927 114),(R u37 Z1910 37),(R u57 Z2925 57),(R Z3939 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3291⟩,⟨(R (R Z352 u69 69) u79 79),Z1434,Z2377,Z3635⟩,⟨Z607,(R Z1760 u100 100),(R u114 Z2675 114),Z3863⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3981⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R (R Z1232 u96 96) u120 120),Z2256,Z3331⟩,⟨(R u65 Z441 65),(R u32 Z1501 32),Z2425,Z3707⟩,⟨(R Z718 u80 80),(R Z1813 u100 100),(R Z2778 u50 50),Z3884⟩,⟨Z1041,(R u101 Z1998 101),Z3129,Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1305,Z2299,Z3498⟩,⟨Z495,(R Z1550 u96 96),(R Z2487 u80 80),Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1885 37),Z2850,(R Z3917 u8 8)⟩,⟨Z1076,(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),Z2152,Z3245⟩,⟨Z287,(R u91 Z1384 91),Z2365,Z3569⟩,⟨(R u91 Z546 91),(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u52 52) u59 59),Z3828⟩,⟨Z936,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3944 u14 14)⟩⟩,⟨⟨⟨Z61,(R Z4115 u48 48),Z61,Z61⟩,Z1180,Z2201,(R (R Z3312 u96 96) u120 120)⟩,⟨(R Z401 u80 80),Z1447,(R u15 Z2398 15),Z3653⟩,⟨(R Z614 u80 80),(R u36 Z1772 36),(R (R Z2698 u100 100) u120 120),Z3868⟩,⟨Z989,(R u37 Z1970 37),Z3097,Z3989⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4136 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),Z2265,Z3339⟩,⟨Z455,(R u32 Z1513 32),Z2464,Z3713⟩,⟨Z722,(R u36 Z1822 36),Z2799,(R (R Z3896 u8 8) u14 14)⟩,⟨(R u21 Z1057 21),Z2011,(R u121 Z3143 121),Z4011⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4166,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3506⟩,⟨Z499,(R u32 (R u15 Z1561 15) 32),(R u114 Z2579 114),Z3763⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R Z2856 u120 120),(R Z3922 u12 12)⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),Z3193,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R Z2166 u122 122),Z3252⟩,⟨Z293,(R (R u91 Z1392 91) u123 123),Z2369,Z3613⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1704 65) 101),Z2630,Z3833⟩,⟨(R Z957 u27 27),(R u101 Z1936 101),(R u121 Z2942 121),(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2219 u123 123),Z3317⟩,⟨(R Z405 u80 80),(R u85 Z1481 85),(R u15 Z2402 15),Z3660⟩,⟨Z650,Z1782,(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨(R (R Z1014 u28 28) u52 52),Z1983,(R (R Z3102 u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),(R Z2273 u100 100),Z3417⟩,⟨(R (R Z480 u12 12) u14 14),Z1533,Z2472,Z3719⟩,⟨(R u16 (R u15 Z728 15) 16),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2812 56),(R Z3905 u8 8)⟩,⟨(R u85 Z1062 85),Z2052,Z3158,Z4015⟩⟩,⟨⟨Z175,Z1331,(R u101 Z2322 101),Z3512⟩,⟨Z503,(R u15 Z1573 15),(R (R u114 Z2588 114) u122 122),Z3774⟩,⟨Z897,(R u101 Z1896 101),(R u56 Z2875 56),(R Z3929 u12 12)⟩,⟨(R u85 Z1104 85),(R u121 Z2109 121),(R Z3206 u122 122),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1158 85),Z2170,(R Z3259 u123 123)⟩,⟨Z332,(R u91 Z1424 91),Z2373,Z3617⟩,⟨Z600,(R Z1737 u50 50),(R Z2642 u123 123),Z3859⟩,⟨(R u91 Z970 91),(R u101 Z1940 101),Z3052,(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2250,Z3322⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),Z2413,Z3666⟩,⟨(R (R Z666 u69 69) u79 79),Z1809,(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨Z1037,(R u101 Z1988 101),(R u57 Z3112 57),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,(R u37 Z2278 37),Z3489⟩,⟨Z488,Z1545,(R Z2483 u80 80),Z3733⟩,⟨(R u15 Z736 15),(R u37 Z1874 37),(R u56 Z2816 56),(R Z3911 u8 8)⟩,⟨(R u85 Z1068 85),(R (R Z2063 u100 100) u120 120),(R (R Z3179 u58 58) u64 64),Z4021⟩⟩,⟨⟨Z184,(R Z1339 u122 122),Z2346,Z3521⟩,⟨Z507,(R u32 (R u16 Z1609 16) 32),(R (R u114 Z2593 114) u122 122),Z3789⟩,⟨(R u114 Z922 114),Z1905,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3934 u12 12)⟩,⟨(R u85 Z1108 85),Z2135,Z3211,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4081,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1128,(R (R Z2143 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨(R Z193 u100 100),(R u91 Z1372 91),Z2359,Z3564⟩,⟨(R u15 Z530 15),(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨(R u114 Z928 114),(R u37 Z1911 37),(R u57 Z2926 57),(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4101,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1169 85),(R Z2196 u59 59),Z3293⟩,⟨Z383,Z1436,Z2382,Z3641⟩,⟨Z611,Z1765,(R u114 Z2677 114),Z3864⟩,⟨Z981,(R u37 Z1960 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1233 u96 96) u120 120),Z2259,Z3333⟩,⟨(R u65 Z443 65),(R u32 Z1504 32),(R Z2430 u79 79),Z3708⟩,⟨(R Z719 u80 80),(R Z1814 u100 100),(R u114 Z2796 114),Z3885⟩,⟨(R u21 Z1044 21),(R u101 Z1999 101),(R u121 Z3132 121),Z4006⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3500⟩,⟨Z496,Z1553,Z2488,Z3749⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),Z2851,(R (R Z3918 u12 12) u14 14)⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3186,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4085 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),Z2156,Z3246⟩,⟨Z288,(R (R u91 Z1389 91) u123 123),Z2366,Z3570⟩,⟨Z547,(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59),Z3829⟩,⟨Z942,(R u101 Z1933 101),(R u121 Z2939 121),(R Z3947 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,Z2205,(R (R Z3314 u96 96) u120 120)⟩,⟨Z402,(R u21 Z1462 21),Z2399,Z3654⟩,⟨Z615,(R u36 Z1773 36),(R u37 (R u21 Z2710 21) 37),Z3872⟩,⟨Z1001,(R u37 Z1971 37),(R (R Z3099 u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4138 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),Z2268,Z3341⟩,⟨Z459,(R u32 Z1515 32),Z2466,Z3715⟩,⟨(R Z723 u80 80),(R u36 Z1825 36),(R Z2803 u120 120),(R Z3899 u8 8)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2017 36) 56),(R u121 Z3144 121),Z4012⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4167,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1325,(R u101 Z2313 101),Z3508⟩,⟨Z500,(R u32 Z1562 32),(R u114 Z2580 114),Z3765⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u56 Z2862 56),(R Z3923 u12 12)⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),Z3199,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1154,(R Z2167 u122 122),Z3253⟩,⟨(R Z296 u69 69),(R (R u91 Z1393 91) u123 123),Z2370,Z3614⟩,⟨(R Z560 u79 79),Z1712,Z2636,Z3835⟩,⟨(R Z962 u27 27),(R u101 Z1937 101),(R u121 Z2943 121),(R (R Z3952 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4122,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1193 32),(R Z2220 u123 123),Z3318⟩,⟨Z406,(R u85 Z1482 85),(R Z2403 u48 48),Z3661⟩,⟨Z651,Z1784,(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1985 101),Z3105,Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),(R Z2274 u100 100),Z3418⟩,⟨(R (R Z481 u12 12) u14 14),Z1536,Z2473,Z3721⟩,⟨(R u16 (R u15 Z730 15) 16),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2813 56),(R Z3907 u8 8)⟩,⟨(R u85 Z1064 85),(R (R Z2058 u100 100) u120 120),Z3166,Z4016⟩⟩,⟨⟨Z178,(R Z1336 u122 122),Z2325,Z3515⟩,⟨Z504,(R u91 Z1592 91),(R (R u114 Z2589 114) u122 122),Z3784⟩,⟨(R Z906 u50 50),(R u101 Z1898 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3930 u12 12)⟩,⟨(R u85 Z1105 85),Z2112,(R Z3207 u122 122),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨Z333,(R u91 Z1428 91),Z2374,Z3619⟩,⟨Z601,(R u114 Z1755 114),(R Z2644 u123 123),Z3860⟩,⟨(R u91 Z971 91),(R u101 Z1941 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3958 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4127,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1214,Z2252,Z3325⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2414,Z3668⟩,⟨(R (R Z668 u69 69) u79 79),Z1810,Z2753,Z3881⟩,⟨Z1038,(R u101 Z1995 101),(R u57 Z3117 57),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1293,(R u37 Z2284 37),Z3491⟩,⟨Z489,Z1546,(R Z2484 u80 80),Z3735⟩,⟨Z830,(R u37 Z1876 37),Z2823,(R Z3913 u8 8)⟩,⟨(R u85 Z1069 85),Z2064,(R (R Z3180 u58 58) u64 64),Z4023⟩⟩,⟨⟨(R Z189 u100 100),(R Z1340 u122 122),(R (R Z2351 u14 14) u48 48),Z3524⟩,⟨Z509,(R u32 (R u16 Z1614 16) 32),Z2594,Z3814⟩,⟨Z923,(R u37 Z1906 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3935 u12 12)⟩,⟨(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4082,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,Z2144,Z3239⟩,⟨Z284,(R u91 Z1373 91),Z2361,Z3566⟩,⟨(R u91 Z541 91),(R u37 (R u1 Z1672 1) 37),(R Z2617 u52 52),Z3826⟩,⟨(R u114 Z929 114),(R u37 Z1913 37),(R u57 Z2927 57),(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2197,Z3296⟩,⟨Z395,Z1440,Z2394,Z3651⟩,⟨(R Z612 u80 80),(R u36 Z1770 36),Z2682,Z3865⟩,⟨(R u91 Z982 91),(R u37 Z1961 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4134 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1234 u96 96) u120 120),Z2261,Z3337⟩,⟨(R u65 Z447 65),Z1507,(R Z2432 u79 79),Z3710⟩,⟨(R Z720 u80 80),(R Z1815 u100 100),(R u114 Z2797 114),Z3886⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),(R u121 Z3137 121),Z4007⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2307 101),Z3501⟩,⟨Z497,(R u32 (R u15 Z1556 15) 32),(R Z2511 u50 50),Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z2852,(R Z3920 u12 12)⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3188,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4086 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1140 21),Z2161,Z3247⟩,⟨Z290,(R (R u91 Z1390 91) u123 123),Z2367,Z3589⟩,⟨(R u91 Z548 91),(R u101 (R u65 Z1698 65) 101),Z2626,Z3830⟩,⟨Z943,(R u101 Z1934 101),(R u121 Z2940 121),(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1187 32),Z2211,(R (R Z3315 u96 96) u120 120)⟩,⟨(R Z403 u80 80),Z1470,(R u15 Z2400 15),Z3656⟩,⟨(R Z616 u80 80),(R u36 Z1774 36),(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1972 37),(R (R Z3100 u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4139 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1256 u27 27),(R Z2270 u100 100),Z3352⟩,⟨Z469,Z1518,Z2467,Z3716⟩,⟨(R u16 (R u15 Z725 15) 16),(R u36 Z1831 36),Z2806,(R Z3900 u8 8)⟩,⟨(R u85 Z1060 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z3150 121),Z4013⟩⟩,⟨⟨Z172,Z1326,(R u101 Z2317 101),Z3509⟩,⟨Z501,(R u32 (R u15 Z1563 15) 32),(R u114 Z2583 114),Z3769⟩,⟨Z883,(R u101 Z1894 101),(R u56 Z2863 56),(R Z3926 u12 12)⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),Z3204,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3257⟩,⟨(R Z298 u69 69),(R u91 Z1422 91),Z2371,Z3615⟩,⟨Z595,(R u36 Z1723 36),Z2639,Z3854⟩,⟨(R u91 Z967 91),(R u101 Z1938 101),(R u121 Z2944 121),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1195 56),(R Z2221 u123 123),Z3319⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),Z2409,Z3663⟩,⟨Z654,Z1791,(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨Z1025,(R u101 Z1986 101),(R u57 Z3106 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2275 u100 100),Z3420⟩,⟨(R (R Z482 u12 12) u14 14),Z1543,Z2478,Z3722⟩,⟨(R u16 (R u15 Z731 15) 16),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2814 56),(R Z3908 u8 8)⟩,⟨(R u85 Z1065 85),(R (R Z2060 u100 100) u120 120),Z3168,Z4017⟩⟩,⟨⟨Z179,(R Z1337 u122 122),Z2329,Z3517⟩,⟨Z505,(R u91 Z1597 91),(R (R u114 Z2591 114) u122 122),Z3786⟩,⟨(R Z908 u50 50),(R u101 Z1901 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z3931 u12 12) u48 48)⟩,⟨(R u85 Z1106 85),Z2117,(R Z3209 u122 122),(R Z4041 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4098,Z35,Z35⟩,(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨Z336,(R u91 Z1429 91),Z2375,Z3620⟩,⟨Z605,(R u114 Z1757 114),(R Z2645 u123 123),Z3861⟩,⟨Z972,Z1957,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2253,Z3327⟩,⟨(R u65 Z437 65),Z1496,Z2416,Z3670⟩,⟨(R (R Z670 u69 69) u79 79),Z1811,(R u56 Z2767 56),Z3882⟩,⟨Z1039,(R u101 Z1996 101),(R u57 Z3118 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1294,(R u37 Z2287 37),Z3493⟩,⟨Z491,(R Z1547 u96 96),(R Z2485 u80 80),Z3739⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),Z2832,(R Z3915 u8 8)⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),(R (R Z3181 u58 58) u64 64),Z4024⟩⟩,⟨⟨(R Z190 u100 100),(R u91 Z1368 91),(R (R Z2353 u14 14) u48 48),Z3525⟩,⟨Z510,(R u32 (R u16 Z1620 16) 32),Z2610,Z3816⟩,⟨(R u114 Z924 114),(R u37 Z1907 37),(R u57 Z2923 57),(R Z3937 u12 12)⟩,⟨(R u85 Z1110 85),(R (R Z2140 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),Z2148,Z3241⟩,⟨Z285,(R u91 Z1375 91),Z2362,Z3568⟩,⟨Z542,(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨Z930,(R u37 Z1915 37),(R u57 Z2928 57),(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2200,Z3302⟩,⟨(R Z400 u80 80),(R Z1446 u96 96),(R u15 Z2395 15),Z3652⟩,⟨(R Z613 u80 80),(R u36 Z1771 36),(R u114 Z2688 114),Z3866⟩,⟨Z985,(R u37 Z1969 37),Z3096,Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4135 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2262,Z3338⟩,⟨(R u65 Z450 65),(R u32 Z1511 32),Z2462,Z3712⟩,⟨(R Z721 u80 80),(R u36 Z1819 36),(R u114 Z2798 114),(R (R Z3895 u8 8) u12 12)⟩,⟨(R u21 Z1053 21),Z2009,(R u121 Z3138 121),Z4008⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4165,(R u36 Z151 36),(R u36 Z151 36)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2310 101),Z3505⟩,⟨Z498,(R u32 Z1557 32),(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R Z2855 u120 120),(R Z3921 u12 12)⟩,⟨(R u21 Z1080 21),(R u121 Z2093 121),Z3192,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),(R Z2164 u122 122),Z3251⟩,⟨Z291,(R (R u91 Z1391 91) u123 123),Z2368,Z3596⟩,⟨(R u91 Z554 91),(R u101 (R u65 Z1703 65) 101),Z2627,Z3832⟩,⟨Z946,(R u101 Z1935 101),(R u121 Z2941 121),(R Z3950 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 Z1189 56),(R Z2217 u123 123),(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z404 u80 80),(R u85 Z1475 85),(R u15 Z2401 15),Z3658⟩,⟨(R Z617 u80 80),(R u36 Z1775 36),(R u37 (R u21 Z2719 21) 37),Z3874⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1974 37),(R (R Z3101 u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4140 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2271 u100 100),Z3412⟩,⟨Z479,Z1532,Z2469,Z3718⟩,⟨(R u16 (R u15 Z727 15) 16),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2811 56),(R Z3901 u8 8)⟩,⟨(R u85 Z1061 85),Z2046,Z3155,Z4014⟩⟩,⟨⟨Z173,Z1328,(R u101 Z2320 101),Z3510⟩,⟨Z502,(R u15 Z1569 15),(R u114 Z2586 114),Z3773⟩,⟨Z894,(R u101 Z1895 101),(R u56 Z2869 56),(R Z3927 u12 12)⟩,⟨(R u85 Z1103 85),(R u121 Z2106 121),(R Z3205 u122 122),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1157 85),(R Z2169 u122 122),(R Z3258 u123 123)⟩,⟨Z300,(R u91 Z1423 91),Z2372,Z3616⟩,⟨Z599,(R u36 Z1727 36),(R Z2641 u123 123),Z3858⟩,⟨Z969,(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 (R u32 Z1197 32) 56),(R Z2222 u123 123),Z3321⟩,⟨(R u1 Z414 1),(R u85 Z1488 85),Z2411,Z3665⟩,⟨(R (R Z665 u69 69) u79 79),Z1808,(R u101 (R u85 Z2745 85) 101),Z3879⟩,⟨Z1036,(R u101 Z1987 101),(R u57 Z3111 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2276,Z3488⟩,⟨Z486,Z1544,Z2482,Z3724⟩,⟨(R u16 (R u15 Z734 15) 16),(R u37 Z1873 37),(R u56 Z2815 56),(R (R Z3909 u8 8) u48 48)⟩,⟨(R u85 Z1066 85),(R (R Z2062 u100 100) u120 120),Z3178,Z4020⟩⟩,⟨⟨Z181,(R Z1338 u122 122),Z2335,Z3519⟩,⟨Z506,(R (R Z1603 u79 79) u96 96),(R (R u114 Z2592 114) u122 122),Z3787⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u56 (R Z2882 u52 52) 56),(R Z3933 u12 12)⟩,⟨(R u85 Z1107 85),Z2124,(R Z3210 u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4099,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨(R (R Z350 u69 69) u79 79),(R u91 Z1430 91),Z2376,Z3632⟩,⟨Z606,(R u114 Z1758 114),(R Z2646 u123 123),Z3862⟩,⟨(R u91 Z979 91),Z1958,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,(R (R Z1230 u96 96) u120 120),Z2255,Z3328⟩,⟨(R u65 Z440 65),Z1500,Z2420,Z3680⟩,⟨Z705,(R Z1812 u100 100),(R u56 Z2768 56),Z3883⟩,⟨Z1040,(R u101 Z1997 101),(R u57 Z3124 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1296,(R u37 Z2290 37),Z3495⟩,⟨Z492,(R Z1548 u96 96),(R Z2486 u80 80),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1882 37),Z2849,(R Z3916 u8 8)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),(R Z3183 u58 58),(R Z4025 u48 48)⟩⟩,⟨⟨(R Z191 u100 100),(R u91 Z1369 91),Z2356,Z3543⟩,⟨Z512,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2613,Z3817⟩,⟨(R u114 Z925 114),(R u37 Z1908 37),(R u57 Z2924 57),(R Z3938 u12 12)⟩,⟨(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
