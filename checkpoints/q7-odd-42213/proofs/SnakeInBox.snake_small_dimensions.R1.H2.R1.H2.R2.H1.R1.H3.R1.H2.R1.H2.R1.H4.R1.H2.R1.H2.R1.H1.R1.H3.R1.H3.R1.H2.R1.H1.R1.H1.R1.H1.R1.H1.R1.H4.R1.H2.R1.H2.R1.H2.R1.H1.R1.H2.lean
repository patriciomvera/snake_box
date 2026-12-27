import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469859356) (lf 57349) (lf 57349)) (lf 12148056197) (lf 14832771277) (lf 2039929)) (node (node (lf 92918464454791) (lf 17046683715) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 1540282755446358086) (lf 3162371)) (node (lf 83417800140907063963435012) (lf 135252682358934) (lf 1135028616763637916) (lf 3342661)) (node (lf 1946378259) (lf 140750240579744) (lf 893035) (lf 3359091))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 14027448519) (lf 8389615707)) (node (node (lf 112711552835717) (lf 15772467302) (lf 112711552835717) (lf 112711552835717)) (lf 16040583343) (lf 136903762043093) (lf 3522833)) (node (lf 117108525670533) (lf 1548349) (lf 140202699579599) (lf 3359055)) (node (lf 103914654638229) (lf 5704818693) (lf 1135037413930401964) (lf 3441021))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 5839151123) (lf 1711436586065690684)) (node (lf 7674638256168252833928) (lf 797232803100295312) (lf 14832853147) (lf 3227943)) (node (lf 10268893331) (lf 12685058221) (lf 15906709669) (lf 3277149)) (node (lf 270361) (lf 127008023109831) (lf 24696963180) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 119311307530437) (lf 14093884496544365527102)) (node (lf 7748434236364146507923) (lf 11363464594523139899412) (lf 6241755165) (lf 3375413)) (node (lf 1261025489527685128) (lf 1564847) (lf 131407277777095) (lf 3506535)) (node (lf 1368227) (lf 1695949) (lf 2056403) (lf 117657945423896)))) (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 15906480325) (lf 3080313)) (node (node (lf 92919001325701) (lf 14227955796) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 119311441748167) (lf 3252619)) (node (lf 99516071190675) (lf 1531963) (lf 778331) (lf 3375433)) (node (lf 119859250946194) (lf 1597507) (lf 1941739) (lf 3408249))) (node (node (node (lf 4630618117) (lf 1925155) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 14966972615) (lf 114248139091603012690067514)) (node (node (lf 113809185431687) (lf 16643981419) (lf 113809185431687) (lf 113809185431687)) (lf 26941189333009) (lf 136354006221012) (lf 3277077)) (node (lf 7822122132367603810436) (lf 33538661785629) (lf 23623090268) (lf 3424597)) (node (lf 8117288054694580748428) (lf 14295801989) (lf 7449927727) (lf 3383707))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 14295916691) (lf 141304224768221)) (node (lf 3422740499) (lf 1482931) (lf 9224371956933029675162) (lf 3408169)) (node (lf 14429659287) (lf 16980091053) (lf 129757943185572) (lf 3440993)) (node (lf 2214797329) (lf 963883583311200390) (lf 1007715) (lf 15771762704))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 119311307415701) (lf 140204578824383)) (node (lf 29139004465171) (lf 103366241173668) (lf 68725718556701) (lf 3506485)) (node (lf 88520954929289) (lf 12819341489) (lf 127008828350631) (lf 3211631)) (node (lf 29140078370853) (lf 1695939) (lf 1728691) (lf 136349643374616)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 15906480269) (lf 141303956185305)) (node (node (lf 756688309476966532) (lf 139652204838996) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702695) (lf 135804250415303) (lf 3350935)) (node (lf 117110136283283) (lf 4228341787) (lf 8523604047) (lf 3490121)) (node (lf 51129505521685) (lf 811075) (lf 1941613) (lf 3506553))) (node (node (node (lf 9463472261) (lf 16644333688) (lf 9463472261) (lf 9463472261)) (lf 1333091880732491784) (lf 14966972559) (lf 17114816731)) (node (node (lf 10035244966473436872712) (lf 17046683755) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 3288670225) (lf 1794139) (lf 3473689)) (node (lf 1237015) (lf 11658617006051033448476) (lf 23623090208) (lf 3359063)) (node (lf 6375612443) (lf 6912860231) (lf 69826438291503) (lf 3506559))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 1153060609606779068)) (node (lf 10403094675) (lf 1466515) (lf 6241869853) (lf 3522857)) (node (lf 1253401) (lf 139100905971869) (lf 1892455) (lf 3539297)) (node (lf 10805780625) (lf 22012280900) (lf 811059) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 876611) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 972894631594852500) (lf 9445881521099197104318)) (node (lf 46731190542357) (lf 103366241058964) (lf 121510733455517) (lf 3178813)) (node (lf 119307817394325) (lf 17248542897) (lf 9076843046387410583718) (lf 3342703)) (node (lf 99517413531813) (lf 1925339) (lf 16712130775) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 7449731143) (lf 136905708339416)) (node (node (lf 112709673787525) (lf 136353804124246) (lf 112709673787525) (lf 112709673787525)) (lf 12819226791) (lf 9076798002144061571222) (lf 3514795)) (node (lf 99516071190661) (lf 12685107355) (lf 6376087639) (lf 3244363)) (node (lf 85837127537679366701088780) (lf 1859779) (lf 13429788191944845393964) (lf 3309947))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 5839167571) (lf 68727732019261)) (node (node (lf 7674566190327676371080) (lf 139654889193596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686313) (lf 104576584825608357357961242) (lf 3522845)) (node (lf 5838675991) (lf 16980091067) (lf 1892579) (lf 3490135)) (node (lf 1318945) (lf 6912794631) (lf 131407143362735) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 1531274456545771540) (lf 1720444884832075870)) (node (lf 12013723795) (lf 33538661720085) (lf 6241820749) (lf 3309867)) (node (lf 18143619751945) (lf 8523341883) (lf 13208364209366475784230) (lf 3359079)) (node (lf 319523) (lf 22012280840) (lf 2023651) (lf 98966247473176))) (node (node (node (lf 1677860873) (lf 16643981379) (lf 1677860873) (lf 1677860873)) (lf 11611185293) (lf 52232641470535) (lf 17249067261)) (node (lf 29139004465157) (lf 12819161239) (lf 139103053717661) (lf 3350935)) (node (lf 972865490711134356) (lf 17248526497) (lf 15638257833) (lf 3457393)) (node (lf 12148088997) (lf 7315497029) (lf 2089207) (lf 13087506460))))) (node (node (node (node (node (lf 286725) (lf 15771861020) (lf 286725) (lf 286725)) (lf 6641602578041397330052) (lf 15906513101) (lf 3080313)) (node (node (lf 92919001325703) (lf 17047249022) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 1540282755446358038) (lf 3187075)) (node (lf 83418980732527781374738436) (lf 135251876954262) (lf 1826911) (lf 3162439)) (node (lf 3959660571) (lf 1153025970829394080) (lf 909419) (lf 3391859))) (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 14966989007) (lf 8389615675)) (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 119311441764505) (lf 3490067)) (node (lf 117110136348821) (lf 33539064504349) (lf 122610177982670) (lf 3277139)) (node (lf 121506840682645) (lf 11953868503918561476612) (lf 1957999) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044928033423917192) (lf 102157552558725185994768402) (lf 1711436586065559612)) (node (lf 1204243) (lf 1466419) (lf 16846151899) (lf 3309863)) (node (lf 118207768879251) (lf 12685058205) (lf 15637979301) (lf 3318163)) (node (lf 270353) (lf 118211393151111) (lf 202317522370608) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 117112149942421) (lf 141304358985919)) (node (lf 1220629) (lf 1387141674136010772) (lf 8389369885) (lf 3391797)) (node (lf 1261025489527668744) (lf 2089151) (lf 131407277777063) (lf 3178861)) (node (lf 1466531) (lf 1679555) (lf 2056371) (lf 126454038577176)))) (node (node (node (node (lf 1106053) (lf 11274616867) (lf 1106053) (lf 1106053)) (lf 10846892702916925472774) (lf 13758931085) (lf 3080313)) (node (node (lf 92919001391241) (lf 15772319828) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 119311441748119) (lf 3260675)) (node (lf 117108257235091) (lf 4228358203) (lf 6376054863) (lf 3408201)) (node (lf 1286173) (lf 565315) (lf 1958123) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1335403) (lf 2483200005) (lf 2483200005)) (lf 1333091880732508196) (lf 16040714439) (lf 17114833147)) (node (node (lf 113261375774854) (lf 16644923512) (lf 113261375774854) (lf 113261375774854)) (lf 3288719401) (lf 119311374647448) (lf 3375385)) (node (lf 7822230220957885309074) (lf 68723570810925) (lf 193520355475488) (lf 3473749)) (node (lf 8117414157133615939724) (lf 954875284410613892) (lf 8523735119) (lf 3408255))) (node (node (node (lf 4764803079) (lf 136350717116456) (lf 4764803079) (lf 4764803079)) (lf 368675) (lf 14698602707) (lf 139105067180221)) (node (lf 5570224147) (lf 12550840499) (lf 1810525) (lf 3424553)) (node (lf 14429642899) (lf 16980091037) (lf 127558517031076) (lf 3473761)) (node (lf 88521223381137) (lf 1035941177349128326) (lf 1007699) (lf 136349106503696))) (node (node (node (lf 22541666164743) (lf 14362894422) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 121510330671253) (lf 9445881521099734106334)) (node (lf 46731190509587) (lf 103366241173652) (lf 68725718491165) (lf 3522869)) (node (lf 119307817394327) (lf 12819341473) (lf 131407143297191) (lf 3244399)) (node (lf 29139809902597) (lf 1794255) (lf 1126035161941164210) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 8707854109071898083468) (lf 1153058410315186392)) (node (node (lf 9887797121271134789636) (lf 126458199326806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819243183) (lf 119311441649815) (lf 3416479)) (node (lf 86321931657349) (lf 94905178124558541550665754) (lf 778319) (lf 3539273)) (node (lf 51131384602653) (lf 1614019) (lf 8389501005) (lf 3539321))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 16040714383) (lf 17114816699)) (node (node (lf 10035244966473436856328) (lf 17047576702) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 11215841098488869093392) (lf 6376104027) (lf 3490073)) (node (lf 1677910035) (lf 11658900734477227884572) (lf 23623073824) (lf 3408215)) (node (lf 4228128791) (lf 5302181895) (lf 110621361574202983892762670) (lf 3539327))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 1744981) (lf 1139548160517701820)) (node (lf 12013707411) (lf 12550824083) (lf 68725718605909) (lf 3162411)) (node (lf 18143619768341) (lf 139100905906333) (lf 61029808136231) (lf 3162467)) (node (lf 88521156264080) (lf 180324605132808) (lf 679987) (lf 10200834072))) (node (node (node (lf 1677795333) (lf 1925187) (lf 1677795333) (lf 1677795333)) (lf 11879686285) (lf 990909030104334484) (lf 9445881518900173848766)) (node (lf 29138736029701) (lf 12819259559) (lf 139103053766813) (lf 3244349)) (node (lf 119307280490633) (lf 17248542881) (lf 9076870068535266164902) (lf 3375473)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 2040055) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 11745419399) (lf 5302181903) (lf 140754200363224)) (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 9076770979996205891734) (lf 3547567)) (node (lf 117108257235077) (lf 16845873339) (lf 69825364418639) (lf 3260747)) (node (lf 85837127663781805736230924) (lf 1613893) (lf 16980484301) (lf 3375485))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 6107603027) (lf 68727731888189)) (node (lf 7674638247921714299016) (lf 97318390276241) (lf 14967087323) (lf 3178789)) (node (lf 47830433718279) (lf 103916399665309) (lf 15906709731) (lf 3539287)) (node (lf 2214830105) (lf 56630687948871) (lf 140203773255855) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 12080472116) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 1531270608053633044) (lf 1720444884832075838)) (node (lf 14161207443) (lf 1387141674136125476) (lf 8389369941) (lf 3326251)) (node (lf 10330320810210796666888) (lf 8523341871) (lf 1612345298024710182) (lf 3408231)) (node (lf 417827) (lf 22012264456) (lf 2023635) (lf 10201096216))) (node (node (node (lf 2751602697) (lf 16644595832) (lf 2751602697) (lf 2751602697)) (lf 15906218149) (lf 52232641470487) (lf 17249067257)) (node (lf 46731190509573) (lf 16577257623) (lf 139103053652125) (lf 3547567)) (node (lf 972861642219094152) (lf 17248428193) (lf 136904835915945) (lf 3482023)) (node (lf 11342749829) (lf 7315628109) (lf 16577781975) (lf 116558702215196))))) (node (node (node (node (node (lf 286727) (lf 136349911810076) (lf 286727) (lf 286727)) (lf 1368103) (lf 14027432077) (lf 3080313)) (node (node (lf 84122371432581) (lf 117661971955796) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 1540278906820018198) (lf 3195139)) (node (lf 83418980840616371454885892) (lf 135252682260630) (lf 6376087639) (lf 3227975)) (node (lf 6107144219) (lf 140750240481440) (lf 876643) (lf 3252619))) (node (node (node (lf 4630585349) (lf 15436374118) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 16040730831) (lf 8523833435)) (node (node (lf 5301739535) (lf 138553901154406) (lf 5301739535) (lf 5301739535)) (lf 8781505959783715618958) (lf 136903762043033) (lf 3178773)) (node (lf 117110136283269) (lf 68723570860085) (lf 139652943790286) (lf 3375445)) (node (lf 121506572181645) (lf 14295867589) (lf 8523735143) (lf 3539325))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 1044931881915957384) (lf 14430150867) (lf 1711436585126035516)) (node (lf 1543675923) (lf 3959857203) (lf 14967070875) (lf 3326247)) (node (lf 10268893319) (lf 16980091061) (lf 15906414757) (lf 3375457)) (node (lf 2214830105) (lf 127007486173319) (lf 24696963120) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 121510599237829) (lf 141304358887615)) (node (lf 29138736029715) (lf 103915996995749) (lf 68725718556749) (lf 3424565)) (node (lf 84122774184073) (lf 17114325167) (lf 135805324288167) (lf 3309933)) (node (lf 1859747) (lf 1794253) (lf 1859795) (lf 10201423896)))) (node (node (node (node (lf 1204357) (lf 11275624488) (lf 1204357) (lf 1204357)) (lf 10847144907794593103878) (lf 15906611405) (lf 3080313)) (node (node (lf 684626317392527492) (lf 136353669906516) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449600047) (lf 122610110881991) (lf 3293443)) (node (lf 99516339626131) (lf 4094124083) (lf 8523604055) (lf 3424585)) (node (lf 33537051025429) (lf 581699) (lf 1925347) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1925283) (lf 4630683653) (lf 4630683653)) (lf 1333088032240467976) (lf 13893165199) (lf 16980599003)) (node (node (lf 1187857) (lf 16912449643) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 136354006220952) (lf 3408153)) (node (lf 7822230220957683957892) (lf 68723570810909) (lf 193520355475488) (lf 3490133)) (node (lf 8117414155484147122316) (lf 1630279) (lf 8523735087) (lf 3441023))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 876591) (lf 14430134419) (lf 1153060609606910172)) (node (lf 82814444134824463330082835) (lf 12148170899) (lf 6241869909) (lf 3457321)) (node (lf 14429642887) (lf 103915996946589) (lf 129757540286628) (lf 3490145)) (node (lf 10805813401) (lf 1035945575395639430) (lf 1007667) (lf 138548129792016))) (node (node (node (lf 1677795335) (lf 15435874371) (lf 1677795335) (lf 1677795335)) (lf 7315365933) (lf 990910679573217476) (lf 9445881521099734106302)) (node (lf 46732801122323) (lf 99517749035156) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 119307280507017) (lf 17248542909) (lf 9076870068535266394310) (lf 3285391)) (node (lf 10773096719422698307588) (lf 1925327) (lf 17114800375) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 11342766215) (lf 1695823) (lf 140754200477928)) (node (node (lf 86321394720901) (lf 14362173526) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 9076798002144061571270) (lf 3449251)) (node (lf 99516339658901) (lf 12819341499) (lf 1040479) (lf 3162443)) (node (lf 33537050976269) (lf 1630403) (lf 8389500973) (lf 3187075))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 14027440332) (lf 9372081034554964132026)) (node (node (lf 97316510998665) (lf 138555109113976) (lf 97316510998665) (lf 97316510998665)) (lf 11879702697) (lf 6241869907) (lf 3522841)) (node (lf 47830433718291) (lf 12685107381) (lf 1859683) (lf 3424599)) (node (lf 6375858209) (lf 6912925767) (lf 140203773452495) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 116560312827956) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 51132995510293) (lf 1153060608667254972)) (node (lf 14161191059) (lf 1482805) (lf 51133398294557) (lf 3244331)) (node (lf 13745439023113) (lf 9298010295745849426076) (lf 1612349146651181126) (lf 3228003)) (node (lf 1335331) (lf 180324605132808) (lf 1666398938913718322) (lf 10939990040))) (node (node (node (lf 2751537157) (lf 1597547) (lf 2751537157) (lf 2751537157)) (lf 15906250925) (lf 990910679573102740) (lf 9408965512754617893054)) (node (lf 46730922074117) (lf 12819259543) (lf 139103053717709) (lf 3277117)) (node (lf 720660063086346376) (lf 12685025441) (lf 9076870067985174806694) (lf 3408241)) (node (lf 11611218085) (lf 1679437) (lf 17114783975) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503581351) (lf 7449731087) (lf 2056315)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 9076798002144061472918) (lf 3383707)) (node (lf 117110136316053) (lf 16845889723) (lf 8523604055) (lf 3293515)) (node (lf 121506840682651) (lf 5704884293) (lf 16980484269) (lf 3391869))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 5704933395) (lf 68726792364093)) (node (lf 7674638256168252850316) (lf 11879686289) (lf 14832853203) (lf 3309861)) (node (lf 5838659603) (lf 139100906021045) (lf 15638225061) (lf 3359067)) (node (lf 270365) (lf 56630687883271) (lf 1076488969238724782) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 1531274456545656852) (lf 1720444884831944766)) (node (lf 12013756563) (lf 1387141674136125460) (lf 6241820701) (lf 3178801)) (node (lf 1261025489527685140) (lf 1564859) (lf 1612349146650951718) (lf 3424615)) (node (lf 811043) (lf 876635) (lf 2023603) (lf 13087473688))) (node (node (node (lf 2751668233) (lf 16912449603) (lf 2751668233) (lf 2751668233)) (lf 15906349229) (lf 47834326425623) (lf 17249050873)) (node (lf 46732801187861) (lf 104465551376534) (lf 1135028616763703500) (lf 3178821)) (node (lf 972865490711134344) (lf 104466222547104) (lf 16712016041) (lf 3506545)) (node (lf 12148121765) (lf 7315496973) (lf 2023655) (lf 117658213859356))))) (node (node (node (node (node (lf 286739) (lf 138548935098396) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 14832738501) (lf 3080313)) (node (node (lf 92918464454789) (lf 126458065109076) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 1540282755446259734) (lf 3227907)) (node (lf 86321931657363) (lf 1107989973884518550) (lf 8523604059) (lf 3342663)) (node (lf 120407060603027) (lf 140750106263712) (lf 1007723) (lf 3375481))) (node (node (node (lf 1409392645) (lf 876579) (lf 1409392645) (lf 1409392645)) (lf 26940786647049) (lf 14027448463) (lf 8523833403)) (node (node (lf 96216999387271) (lf 139653412798566) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 136903762026649) (lf 3227925)) (node (lf 6641530511650192507012) (lf 68723570860061) (lf 6376103969) (lf 3391829)) (node (lf 6936696433977169445004) (lf 13758931077) (lf 7449927759) (lf 3359103))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 1044931881915941000) (lf 14698586323) (lf 141304224768237)) (node (lf 5570207763) (lf 3557187603) (lf 14698569883) (lf 3375401)) (node (lf 118207768879239) (lf 12684992669) (lf 129757943185604) (lf 3408225)) (node (lf 2214830097) (lf 127008023044231) (lf 24696946736) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 121510599237781) (lf 141304358756543)) (node (lf 46730922074131) (lf 103915996881045) (lf 51132995575837) (lf 3473717)) (node (lf 119307280507029) (lf 17114325167) (lf 128108608413863) (lf 3342701)) (node (lf 1351717) (lf 1925325) (lf 1859763) (lf 15771828248)))) (node (node (node (node (lf 1335429) (lf 12080021539) (lf 1335429) (lf 1335429)) (lf 11745435815) (lf 14832738445) (lf 141303956300009)) (node (node (lf 756683911430455428) (lf 138552693194836) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468943) (lf 122610110881943) (lf 3326211)) (node (lf 117108525670547) (lf 8254890043) (lf 778327) (lf 3457353)) (node (lf 33537319477269) (lf 680003) (lf 2056427) (lf 3473785))) (node (node (node (lf 4630814725) (lf 16643981347) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508168) (lf 16040845519) (lf 16980598971)) (node (node (lf 26940249612297) (lf 16913358972) (lf 26940249612297) (lf 26940249612297)) (lf 3288703017) (lf 136354006204568) (lf 3424537)) (node (lf 7822230220957885309060) (lf 68723570745373) (lf 193520355475488) (lf 3539285)) (node (lf 8117414157133615890572) (lf 5839118407) (lf 69826438291535) (lf 3473791))) (node (node (node (lf 4764917767) (lf 139649252048936) (lf 4764917767) (lf 4764917767)) (lf 483363) (lf 14698569875) (lf 1153060609606910140)) (node (lf 10134659219) (lf 1532083) (lf 8389369947) (lf 3506473)) (node (lf 963853893275631750) (lf 139100905971885) (lf 129757942939812) (lf 3514795)) (node (lf 10805813393) (lf 4765294601) (lf 811091) (lf 139647641436176))) (node (node (node (lf 2751537159) (lf 15436636262) (lf 2751537159) (lf 2751537159)) (lf 11879686309) (lf 990910679573217428) (lf 9445881521099733975230)) (node (lf 29139004497941) (lf 846776247694688404) (lf 139103053766869) (lf 3391803)) (node (lf 88520954912905) (lf 12819243169) (lf 9076870068535266394278) (lf 3309935)) (node (lf 10773132750418740527108) (lf 1794243) (lf 16712130791) (lf 10469269532)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 15503532199) (lf 6375989319) (lf 140754200477912)) (node (node (lf 95117487743109) (lf 15772336214) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 8191327264458147414166) (lf 3482023)) (node (lf 117108525703317) (lf 12685107379) (lf 69825364451415) (lf 3195211)) (node (lf 51131384569877) (lf 1728707) (lf 7315497005) (lf 3219847))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 1728595) (lf 2072701)) (node (node (lf 6493974569610265067656) (lf 139654620758136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702673) (lf 8255152219) (lf 3391773)) (node (lf 1677910023) (lf 12685107357) (lf 13060772241828601151522) (lf 3473751)) (node (lf 4228079639) (lf 5839052807) (lf 140203773452463) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 1531274456545771588) (lf 2089087)) (node (lf 10403111059) (lf 33538661834773) (lf 68725718605853) (lf 3260715)) (node (lf 18143619768329) (lf 1564735) (lf 1612349146651181094) (lf 3342691)) (node (lf 303139) (lf 180324605132808) (lf 2056439) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 1925315) (lf 22541666230281) (lf 22541666230281)) (lf 12684992677) (lf 1761367) (lf 141304359002361)) (node (lf 46732801155093) (lf 12013854871) (lf 121510330736797) (lf 3326269)) (node (lf 7969714099905612644488) (lf 17248526513) (lf 16712016103) (lf 3441009)) (node (lf 99517145063557) (lf 6241755205) (lf 17114783959) (lf 10469531676)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 15503515783) (lf 12322920488879339913230) (lf 8523849851)) (node (node (lf 95118293049477) (lf 15435915366) (lf 95118293049477) (lf 95118293049477)) (lf 12819226767) (lf 9076798001593970114710) (lf 3244301)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 140202699612375) (lf 3342667)) (node (lf 121506572230797) (lf 5167947781) (lf 15906480301) (lf 3416479))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 6107619411) (lf 1711436586065690716)) (node (lf 7674638256168252850312) (lf 11879653521) (lf 16846135515) (lf 3211559)) (node (lf 5838659591) (lf 139100906021021) (lf 15906709701) (lf 3391835)) (node (lf 2214797329) (lf 98531217821735768159698950) (lf 1144045712696787118) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 136351522422836) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 121510599237843) (lf 1720444884026638398)) (node (lf 14161240211) (lf 1387137825643986964) (lf 8389369933) (lf 3244337)) (node (lf 1261021641035644936) (lf 17114325179) (lf 13208364209366475784230) (lf 3457383)) (node (lf 1351843) (lf 12175328519692063703106) (lf 2056419) (lf 116558433779736))) (node (node (node (lf 84122371432583) (lf 16913031292) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 52232641372183) (lf 141304291885304)) (node (lf 46732801122309) (lf 135252682358950) (lf 995415378645057692) (lf 3227973)) (node (lf 972865490711117960) (lf 140750240579760) (lf 136355080093864) (lf 3539313)) (node (lf 11611185285) (lf 14027432133) (lf 2023639) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1202314c5870c51 0x177418248bb876a 0x1e343a442fd85fa 0xb2418043058d5e) (w 0x22f630f865c8d5f 0x69a45fc4390905 0x115a460c27704f2 0x97a461c63f0b96)) (q (w 0x19721afc35f06ca 0x1cc424348c58b96 0x584355869d118f 0x143c24348c98a1e) (w 0x233607b82dc9197 0x1cc2467c34305d5 0x234e38488d18f52 0x1e7c3ce48d5890e))) (q (q (w 0x18fc46cc74711af 0xdf246ec52d11b7 0x179c2b74237846e 0x169432d48df8bba) (w 0x6bc18c818891c3 0x174c24143198352 0x2396315864c91c7 0x1262473c43908b1)) (q (w 0x46400e48e98bee 0x1ea43d348eb8212 0x190c32e879b11db 0x1272477c61f0a3a) (w 0x1dd224bc4970bb6 0x170431f849d91ae 0x23c607782dc8eeb 0x2392479c1391195)))) (q (q (q (w 0x218443188f58cee 0x7e412148f790be 0x1d1c3cf86b691f3 0x1e9c3d487868d6f) (w 0x194247ec60711f7 0x1c9247fc62b0cf2 0x22e2480c7310f52 0x23fa481c67b0cfa)) (q (w 0x1ea43a24905868a 0x14c4484c7a7120f 0x1a743c085d49217 0x24363c686e48f03) (w 0x240c45a8679116d 0x1d7c3bd8736921f 0x244e3cf87269223 0x241c39849158e8e))) (q (q (w 0x120248bc52b120f 0x1d3c3a64919920e 0x1ca248ec52f1237 0x172c32c491f8f1a) (w 0x14aa491c4811243 0x18ac3274925922a 0x24a63d4879a924f 0x24ae3fa811d0ff5)) (q (w 0x97a496c5dd05d5 0x1adc299492f8572 0x17c444e41998332 0x1ea43b946b78bda) (w 0x24ce2f986189263 0x24d642f811d1119 0x24de431811d1121 0x24e630386990f21))))) (q (q (q (q (w 0x1d14298493b8e9a 0x1b643a1871c927b 0xc0a49fc25107be 0x17cc30b4941842a) (w 0x251616682ea9287 0x44400e49478222 0x106c20e89229293 0x10760f882f08837)) (q (w 0x1b6e12886910db5 0x252e371879f0f11 0x1114237494d8c0e 0x25462fc8300929f) (w 0xc024a9c21505f9 0xd8c1c0495585a2 0x2566317825e92af 0x24ac08a811710a9))) (q (q (w 0x256e27c846e9257 0x1b8a4aec26f04bd 0x21ec00e495f8f3e 0x1d3c374487b9062) (w 0x245429949618e5a 0x15ce2fe857292c7 0xbf24b2c35105d5 0x258c22e4967841e)) (q (w 0x25ae2f4847292d3 0x18524b6c74f0e59 0x1faa4b7c5ed0cee 0x784121497189b6) (w 0x1e343c5497383be 0x25de489878892eb 0x1d624bcc60708b6 0x189432e497b8f52)))) (q (q (q (w 0x176c2f4830292fb 0x26062fc830292ff 0x9424c1c5d308b5 0x17b430b49858db2) (w 0x24c649887a6930f 0x262e32f89898b8a 0x61c264498d8b4a 0x25dc301444f889e)) (q (w 0x263e46284828993 0x1d1434e87310f4e 0x73408a817e9323 0x26562ff83029327) (w 0x25924cbc1e103c6 0x50400e49658592 0xe1a4ccc883028a 0x1e824cdc1cd0696))) (q (q (w 0x1e343d0490d921a 0x24364868642933b 0x4944a4499f85c6 0x268627186429293) (w 0x151a4d1c3a908e1 0xffe21a83ff0806 0xdf24d2c6490bd5 0x724d3c2990522)) (q (w 0x22424d4c113020e 0x85c3eb49ab8cf6 0x26be089817e935b 0xb6a4d8c4090b41) (w 0x243619684e3121a 0xb8a4d9c5d305b9 0x26d634981e70dc6 0x18624dbc50f0901)))))) (q (q (q (q (q (w 0xf424dcc5670bde 0x2fc3da49bb8736 0x79c2a449bd8372 0x27063c68734937f) (w 0x1c324e1c4810f5a 0x271e3a489c58f1a 0x272e29889c987b2 0x26f24e6c62b0cd5)) (q (w 0xf64298806900f6 0x9424dec7090e8a 0x1ed24e7c35906b6 0x26f41ec82bd00f6) (w 0x1e1434349bd8e12 0x274e00486d513a3 0x1974065813f139e 0x1cc43d38481090e))) (q (q (w 0x7c13089bd0d3a 0xb44167801d04be 0x1f9c1d683950602 0x14343ed87e50fa6) (w 0x27561cd85468197 0x1c244de83d10b42 0xd5c06549bd8fce 0x1e9c243865d0262)) (q (w 0xeb44de869d0e62 0x187c286806503c2 0x16444ea40cb8fd6 0x1e74386863f07a2) (w 0xe8a4dec6930d2a 0xf7c38a86830dfa 0x152c13d85a093af 0x9ec12349d98a8e)))) (q (q (q (w 0x26b24edc5a104ea 0xf8433e821d0196 0xf2421684210c2a 0x17bc0328569072a) (w 0x26e425087e10ace 0x26b61a7825e8197 0x27763bb878d0d95 0x26b24efc4cb08e5)) (q (w 0x274438c49ad867a 0x8a24e8c3df0012 0x8a63a486950d96 0x17ac180831d0c69) (w 0x236c29446cb85a2 0x27862c984df11b7 0xb442f586630601 0x1a4c3ce86428cc7))) (q (q (w 0x279646c864293c7 0xea44ec49e78a66 0x1a7428788c693d3 0x198c09883d10e12) (w 0x27a41cd8461003a 0x7841d6839513b2 0x1f9c2b4856700ca 0x198e3c2871888c3)) (q (w 0x1182463c2c905d9 0x185406587ed0cee 0x12843f083c907c2 0x1942f783951372) (w 0x143424040cb8ace 0x1c9c3cf870a88c3 0x27ae28a85309373 0xba24f6c59b0a91))))) (q (q (q (q (w 0x27c612f89ef83fa 0xcfe19f835304bd 0x197214dc29b0155 0x1a4434749f39212) (w 0x1a4616680e08d1f 0x91c2a582751361 0x724d8c1f90a92 0xb3c2f549f5821a)) (q (w 0x27e648d852893ef 0x26f43a449fb8f62 0x14544dec5290e8e 0x136c1d687ed0c3e) (w 0x275422b49fd8fd6 0x159c33d89fc93ab 0x19f406587df0ad2 0x27f63a285288197))) (q (q (w 0x12044ffc7310d3a 0x1ce63a787389403 0x19724a2c10d1289 0x97a501c3570c3a) (w 0x187c31f4a05859e 0x282631685ea940f 0x282e26e80fd08b1 0x14ca506c1e705bd)) (q (w 0x17bc30a4a0f91b2 0x32c509c5671423 0x28561ae83808197 0x14b248cc9190a59) (w 0x12843094a1793ca 0x286e319825e9433 0x23260e081391191 0x1b3c50ec74f0e21)))) (q (q (q (w 0x1ad634d86b4943f 0x3c43fa4a2182c6 0x247e48f87a09447 0x16441cd863f08ba) (w 0x1162512c5490a96 0x1cb4513c6430b96 0x1ba434a86990f42 0x1a1c00446e58dca)) (q (w 0x1ca422c46898d12 0xb743d085d30d2a 0xf4a396c6e50c86 0xdfa1e9c45d1372) (w 0x1162514c2990522 0x1c9c515c2df0ba6 0x7242994a2d8dc6 0x28c628a852c945f))) (q (q (w 0x18fa519c13102b9 0x28141804a3587f2 0x1b2a51bc1e1043a 0x741d583e507ce) (w 0x28e62a385490082 0x17aa51dc2c905d1 0x97c51b82cf063a 0x1b4251ec21d03c2)) (q (w 0xb3400e46d18d36 0x84e109825e947f 0x1c2c41d807d07ad 0x1e74512869301ee) (w 0x164451e863f04f6 0x18642498a390b12 0x17bc1d68395086e 0x15a42b3806503c2))))))) (q (q (q (q (q (q (w 0x114c30f86570c6e 0x122451c4a25842e 0x28e61ca86190926 0x1a543d0863f0b22) (w 0x17bc51284570e52 0x15a42b3806503c2 0x114c30f86570c6e 0x290603e83d8944b)) (q (w 0x9ec24984891479 0x151c2a586190b12 0x159c2f78a250736 0x14ca512c4db0ad2) (w 0x1a6c3754a438382 0x1bae15f837c8d37 0x32a4e9c9d304a1 0x80451f4a25944a))) (q (q (w 0x28ea51fc2f105d6 0x28f41b68a4583fa 0x10241d54a478d5e 0x26c42a4854b006e) (w 0x78451c4a4983f2 0x52c51e4a4b80ca 0x7f4100801d089a 0x29360f085ef0a96)) (q (w 0x151422e80e3118d 0x1a543948a4d0736 0x16242c8863f0f42 0x15a42b38065072a) (w 0x292c512861f09b6 0x15a42b385ef0cae 0x14ca2a2c63708a6 0x19ec5254729938e)))) (q (q (q (w 0x19ec520884e944b 0x18fc3ce86930e16 0x113416685eb0c3a 0xeb41ca8201003a) (w 0x292e2c8806503c2 0x10241d5803f118d 0x16245248a4b0a96 0x289631b8395144a)) (q (w 0x1a4c2a581e71459 0xf641e9870b0736 0x213c431807d01ee 0x1b9416e43d389b6) (w 0xf4a524c5cd145b 0xb4c2f543d38cf6 0x85c1e942d38c66 0x17bc1d68545144a))) (q (q (w 0x114c06585690ace 0x9421e9ca1309b6 0x172c31f45458daa 0x1b56392879b08b2) (w 0x97a512c71907bd 0xcec12f4a4b866a 0x1dec3bc433b869a 0x171c526c74b0ef3)) (q (w 0x1ca41ec4a4f8a66 0x294e4e383d094a3 0x1b8c393898305bd 0xf41754a558d26) (w 0x296613b82ea94af 0x1c3a52dc0f705bd 0x297e3588a5d8ef6 0x116a511c0f71445))))) (q (q (q (q (w 0x271c2984a619372 0x299604a81ae94c7 0x14c2533c59d0ca5 0x10d40604a698382) (w 0x27ae0e089ea94d7 0x1a5638686950e92 0x29b603e80790f79 0x29be2f7867d0c29)) (q (w 0xc142994a718ace 0x152253ac16314e7 0x173432e4a778b3a 0x29ee48986ac94f3) (w 0x2253ec4d908ad 0x58a340c6830d02 0x1f407b86838382 0x21841a08a3a94ff))) (q (q (w 0x124c2448a3d14fe 0x1b3c11681e70c32 0x1c4434b86990d62 0x213403e83d90e1e) (w 0xf4c53888af042e 0x159c10285ef075a 0x11621e9c0cb0ad2 0x27d234bc80709ba)) (q (w 0xcec51d82eb007a 0x12ac30c49f58592 0x1b363bd86cc947b 0x17bc51e4a7f8d62) (w 0xf4c2298567147b 0x2a0626e852c87a7 0x1aba541c131090d 0x2a1e0988a8586ae)))) (q (q (q (w 0x57250dc58f1435 0x296a53dc45914f6 0x27d252dc1d703b6 0x5824fac1e1043a) (w 0x245c2304a898382 0x18ac3364a8b8a1a 0x2a3e21c8460951b 0x2312548c3950791)) (q (w 0x1e9c2308487150e 0x27da3d3c50d0e62 0x272a543c25f0c8e 0x16242a34a9380fa) (w 0x2a5e287889c952b 0x17ac22482010039 0x2a6e3a2852c9533 0x2a6254ec3a90a95))) (q (q (w 0xf241f6825f0636 0x186417582770942 0x252410e82c9118e 0x1940f085ef072a) (w 0x21024a4c5690ace 0x138c54d4a99842e 0x1e9c3fd869d038a 0x17bc1d6839513ea)) (q (w 0x143444580cb00ca 0x25244478a131356 0x291a34ec3d314e2 0x15a444284930912) (w 0x159c2f786191116 0x1a741e989491426 0x159c23b8a3c8d3b 0x252607981628f4f)))))) (q (q (q (q (q (w 0xfc3fd81cf035d 0xc8419684cb012e 0x190431f85a10756 0x28e42a585910812) (w 0x8bc0f382b10f86 0x1a643ce86cf045a 0x1c4433d861f0d26 0xe541ec89ab0e16)) (q (w 0x1f4447888b075a 0x19410281e10bde 0x215406585690ace 0x22145388a130d3a) (w 0xf4c54c83d30f4e 0x1a6604d80bc87a7 0x190a34ec50f0a61 0x1e74367c2dd0b9a))) (q (q (w 0x1522349c6930dc6 0x241c29842338466 0x5823cec4870dc7 0x1f452087a794be) (w 0x28e6287879c93eb 0x5724fac9f51086 0xeb44fa4a3d81ca 0x290428a8a6293eb)) (q (w 0x27d409c889d1086 0x138c39449f5875a 0x12840e089f4948f 0x159c2f7867b0c32) (w 0x32e10b83d30196 0x14ca1e9c3a908e9 0x38c23949f58e8e 0x14344274a6385ba)))) (q (q (q (w 0xb442f54a719086 0x32c30a4a998892 0x1d42065c5670bde 0x2a6e0718a219442) (w 0x2a7e3d186e90d9d 0x17bc550c4a70c31 0x10d2551c0cb0ace 0x72c05b80bf013a)) (q (w 0x2a9e33e8860954b 0x1abc2f5814108a1 0x9dc12f83150636 0xb2410e88c705d6) (w 0xfb41f58aa711d6 0x78430c84a50792 0x159c03283950bde 0x185455180cb0ad2))) (q (q (w 0xf62551c5670bde 0x129430c4aa791a6 0x32c2b385ef1553 0x1cdc54789029557) (w 0x1c3e1e8870f0ef6 0xeb4387839b13b1 0x1c3e44d85670ad2 0x1c3a556c0850171)) (q (w 0x1941ca83c907c2 0x1144543470f9556 0x104006854914ee 0x11442f54a878756) (w 0x97c10182cf001a 0x151c2a586470b3a 0x7843878647950e 0xfac1f0821d05aa))))) (q (q (q (q (w 0x2aac03283950792 0x17bc55182170ad2 0x191c447470f8ace 0xf241f083eb0e1e) (w 0x1941ca81e11556 0x2a8c10b821d05aa 0x18542f785670ad2 0xf22323c5670bde)) (q (w 0x2a8432383ed1552 0x159c03283950bde 0x101421a46478196 0x282a387c0bf016e) (w 0x258e21c84dd12c6 0x28b619680fd1459 0xb82543c06907b1 0x27fc24346e58dca))) (q (q (w 0x6f450b4aa38a2a 0x27fc5474aaf865a 0x111424c4a8f89b6 0x2ace2868a8e9563) (w 0x2ad61ca83ed0791 0x1e340ba870d150d 0x1fec3a489a9039a 0x2a8c55785290262)) (q (w 0x26a628a8a8f0c3e 0x273c0988261146d 0x1cc445e848706ae 0x1d143a787a90f62) (w 0xcac320474d8e9a 0x1b6412889cf8b2a 0x22f43a1835b06b2 0xf7c3cd87ad0e3a)))) (q (q (q (w 0x137c26787a90f1a 0x121c55187310e6a 0x206c43288890c3e 0x14c2551c515151e) (w 0x2ae628a8ab78366 0xf7c55dc4df0a51 0x2434387850e32 0x10fc365801d003e)) (q (w 0x1e3439a8461086e 0x18dc55c865d0f5a 0x219444485150c3e 0x4fc09e81311036) (w 0xf7c26f89a88d0f 0x1d0c230871d087e 0x1d343d486d90e62 0x206c55186870e8a))) (q (q (w 0x784547888910ca 0x14543238569075a 0x10541f58aa1156a 0x32c2b385ef0792) (w 0x26f2343c065072a 0x2a84343888509b6 0x15a42b383ad0bde 0x1454323861f0196)) (q (w 0x32c2b385ef1552 0x4c403481748d0f 0x121c1ec80e30d97 0x1c9c398870d11ce) (w 0x1d243cf87a90f1a 0x1b6629487470e8a 0x6e40e689631011 0x136c44e850f0db2)))))))) (q (q (q (q (q (q (q (w 0x2a8430c8891094a 0x159c1d685ef0d0e 0x1a1e33d86470196 0x121236cc0951559) (w 0x143450047198262 0x136c21c867b10c6 0x191c1d6885710aa 0x32c5508aab0d0e)) (q (w 0x292a323c5ef0ace 0x80417646878682 0x1cc60f08a3e8e4f 0x17ac51b80db08a1) (w 0x9dc12f831b062a 0x17bc0f082c9118e 0x1cc410e8569072a 0x23ac1e483ed07d6))) (q (q (w 0x7845558aa10c8e 0x159c03283950bde 0x24c42e140cb8196 0xf262d682ab0cb2) (w 0x1522065c0cb1425 0x11d22b4c54b0812 0x277411746478736 0x1cd622284708e63)) (q (w 0x1cb23a6c4e91459 0x190a475c32d09d2 0x128430c49a9923e 0x280603e822e937b) (w 0x19862aa85c90cc1 0x284e3438a4504bd 0x28b600c8015029d 0x155251fc1b90181)))) (q (q (q (w 0x2a3e2428a4b8b9e 0xe141c082b70d0d 0x2aae27488e69547 0x2ab6327854105d1) (w 0x193c1c0859d06bd 0xd7a55ac62b068a 0x2ae61c08387057a 0x193c2f1826f05d1)) (q (w 0x26a422c4abd84ea 0x19624d4c61f09d2 0x13a422c4abf8b4a 0x60c0c2893e9583) (w 0x2b0e0fe825e830b 0x1eb2562c9890cb1 0x14e42b84ac78f1a 0x53a564c5ef0aee))) (q (q (w 0x6ba565c00d0016 0x16dc12f4acd8136 0xa5c13882c0959f 0xf6a568c3850702) (w 0x295c51d49b99372 0x21ea569c2c914af 0x113424d4ad58402 0x21ea56bc5ff0296)) (q (w 0x240422c4ad98296 0x22bc3434adb917e 0x15dc30a4add868a 0xcdc1a3825e95bf) (w 0x2b8e1cd854c95c3 0x2b7a3acc9290eb1 0x297c0ad49298bde 0xd84509415b87b2))))) (q (q (q (q (w 0x2b0a509c2ff06ba 0x1941814a5f86ba 0xf443d4ac380c6 0xb241758a3b019e) (w 0x2b9621585be95bf 0x24fa573c279035d 0x156a2d8c5af0b62 0x14e42b74ae98b9e)) (q (w 0x2bb63c6877695d7 0x25fc18082990441 0x8142ab4aef8bd2 0x2bce02b817c95e3) (w 0xed447389010909 0xd417649018872 0x2b8257ac11902fe 0x2bde1c2838706c2))) (q (q (w 0x1d7257cc5c90aa9 0x187c5624ac7958e 0x1d7e3bd875e958b 0x11c23bdc149132d) (w 0xeb42ba49978a86 0x158c17f4afb8b46 0xc0a57ec3630cda 0x2c061028aff8262)) (q (w 0x2c0e0be803302f1 0x2c162f785770c31 0x1c32583c11505e1 0x1ec1ed85c715da) (w 0x2bb614883848e1b 0x1e2a584c21d05fd 0x180c321878b933a 0x1e1a585c61f133b)))) (q (q (q (w 0x180c2438b0d91a2 0x2c342414b0f876a 0x2c4e21c8b118c06 0xbfa58ac35d04bd) (w 0x22f258bc5f906c6 0xd41784b1991fa 0x25dc22c4b1b8066 0x16442a649778c06)) (q (w 0x2c7e2d28886963b 0x15c24aec29312b9 0xb2c4ae4b2180b2 0x2c8e1c382eb05e2) (w 0xf64388c9390e21 0x2c9608e84709273 0x2c4a593c0370a95 0xe6c1ed4b298a3a))) (q (q (w 0x2cb62f382ec9657 0x2c92597c5fb0ae9 0xa5c3364b31888a 0x22599c35f070a) (w 0x9d42a6468f8d1e 0x2cde03d83da966b 0x2ce61b08aed05fd 0x4c40a48b29112d)) (q (w 0x2cf610f83029677 0x157259fc2b10f9d 0xa7417f4b41876a 0x18ac1b3866d1687) (w 0xa641814b458bf2 0x2c225a3c2c90d5e 0x17f43574b498bfa 0x2d363c386029697)))))) (q (q (q (q (q (w 0xbf252cca5905d9 0x19d25a7c20506ae 0x4643934b518b46 0x2d5614882fc96a7) (w 0x194a5abc35f0d5d 0x2d5a5acc5910c3a 0x1a1c4f84b578bf2 0x27c63578b4706ba)) (q (w 0x1aba5adc2b10f69 0x26b25aec3630bf2 0x19b25afc2c9168a 0xac43e64b619436) (w 0x2d9615887c296c7 0x2d9e02b805d016d 0x26a607884391351 0x197a5b4c06105fd))) (q (q (w 0x1e343ae4b6b958e 0x1e3614b8a1a8ebb 0x2db61a4833904bd 0xd525b7c0fd1581) (w 0x2a325b8c25304b6 0x19b25b9cb6d052e 0x2d541c24b758bc6 0x10e456d4b5586c2)) (q (w 0x2dde01b847095b7 0x198e1ef86630dfd 0x193a5bcc5df0a99 0xbac59185e30b12) (w 0x19ca591c3450702 0x22f2338c6710bae 0x17414d46738a3a 0x18d62c786348537)))) (q (q (q (w 0xf2a2dec58b0b79 0xe5c22843cb872a 0xeae1c983aa88a3 0xf32110c1e10441) (w 0x162c2df43cd872a 0x16862c485a08b7f 0x1aba101c1df0405 0x17c450c4b7b8be6)) (q (w 0x2df62f986149433 0x2cc24dec5f11379 0x77c4ae4b318946 0x2b962c58ae492bb) (w 0x1662467c115119d 0x76410545998b02 0x8360ec820c8417 0xe8a221c38f0885))) (q (q (w 0xe341df43a38716 0x16ce2c185b2877f 0x7b229bc5850a6d 0x75c0f741ed83ae) (w 0x266641c899883df 0x2af236cc1cb0db1 0x17f451b4abd869e 0x276e2c489da946f)) (q (w 0x2bba475c0fd11d5 0x146c20d4aef8bb6 0x2abe2718aae8837 0x2dca386c2b10e19) (w 0x17e457e4b7386ee 0x16c62c185b095fb 0x22346c68d0011 0x1a2c00446858d0a))))) (q (q (q (q (w 0x33635180cc8013 0x942345c6d304a1 0x1bb418942518dae 0xc4e37783128d47) (w 0xf7a369c71507bd 0x1c6c1ef46d78e2e 0x1bbe38e83de8ddb 0x107a1efc71f07bd)) (q (w 0x1c8c221441f8e42 0x1c5639e84b88887 0x14da25cc73f0971 0x1d5c29b47178eaa) (w 0x14de3a985368e37 0x18a22eac7830ba9 0x1ea435146298f32 0x107e3d4841e8d47))) (q (q (w 0xc4a38ac7a90e29 0x1e7c25c43138f3e 0x17563cf85d48973 0x332359c74f0d65) (w 0x1bec35c40cd8e9e 0x1a8637d86a08d73 0x1a2a37dc7950e05 0x1e54369468b8f2a)) (q (w 0x14de3ca85368da7 0x1b5a342c7970d09 0x1e1435346d78f2e 0x1b063c286c08d4f) (w 0x1c1237fc7850dfd 0x1e1438b47038f0a 0x263b680088e0b 0x1bb2128c76d04a1)))) (q (q (q (w 0x1d0c34646ed8eda 0x1bbe3a186ee8d1b 0x1bda362c6f90d89 0x21dc00e46f78df2) (w 0xfa61f4801c8df3 0x721cbc3970039 0x205400e43938726 0x1c7643a801c8e2f)) (q (w 0x721c4c3890039 0xe6400e4395872a 0xf8e1f1801c8733 0x721f7c3ef0039) (w 0x219c00e471f907e 0x1c8e43f801c8e43 0x7239ec8830039 0x21bc00e473f90d6))) (q (q (w 0x1d3e3ee801c8e87 0x723a9c8530039 0x1fe400e47558f82 0x6e00d83f2803b) (w 0xfca3abc81907e5 0x5c1f940118022 0xfce4168756802f 0x1c5a37cc82d0df1)) (q (w 0x20ac38e471783aa 0xe2640b83888e3b 0x1c6a1ccc1e50731 0x77429b471b83ba) (w 0x1c160ee87048a6f 0x1c8238fc80d0e3d 0x20d43914721903a 0x1cf641c873c8e47))))))) (q (q (q (q (q (q (w 0x1d0a39fc8210e7d 0x1f543a74743904a 0x1d4e40887528e9f 0x723aac7bb0ea9) (w 0x28dc17e401d8fe2 0x1db61b48b728eaf 0x2ad23c1c57d1361 0xb144e947858cf2)) (q (w 0xb740f58795858e 0x6c43d479785c6 0x1e664558011002e 0x1e7e0a281410725) (w 0x1ea60a2814110f5 0x85c3ddc5fd0ae1 0x1f7613e86508f83 0x1fe60fc82cd05d9))) (q (q (w 0x1c7a40ac35f12a1 0x216240cc10b0236 0xedc344482d876a 0x20fe24184870882) (w 0xbb2429c5a510b1 0x8541cb486783ee 0x50438f486b92fe 0x5043a9486f828a)) (q (w 0x27742e34875828a 0x1e3243bc0770462 0xac443b478d84e2 0x21fe1b2838490ef) (w 0x2c523b6cb6d0eda 0xe1c1c082b7057a 0x26c61b083849107 0xe024eec39b08e5)))) (q (q (q (w 0x4c424d476d8eda 0xa4c14f80b6946f 0x10f421d89d0956b 0x2c5639483da93a3) (w 0x257c489898305b9 0x194413a89589307 0x292439649598caa 0x17c425086168e5b)) (q (w 0x81c10489d29493 0x2dce315866e93a7 0x2dfe15e82b704bd 0x25f25c0c35706f9) (w 0x434390497d8a0e 0x2e16284852c9707 0x2e1e2d185030cd5 0x170e2c085830b85))) (q (q (w 0x2e260ec81d70455 0x1f2a5c5c6b50efd 0x2e3641888ab16fe 0x1d9637787650b31) (w 0x2e3e30686cd0f1d 0x2dca5c8c4cd08ad 0x13345c24b938bee 0x39c099815c972b)) (q (w 0x23b44628458972f 0x14b43a387451226 0x2e6e28f87989733 0x17dc5468b93085e) (w 0x2600486a8973b 0x13e4354c12308dd 0x2e862068650973f 0x194420684ef0f31))))) (q (q (q (q (w 0x19625d1c62b124e 0x2dca5acc5c116b2 0x132c22c4ba58cf2 0x16942aa4ba78ca6) (w 0x2eae04d80b69753 0x5825d6c3590cb9 0x17025d7c06b026e 0x5825d8c5810b06)) (q (w 0x38c4ef4bb380fa 0x2ede0a6873c976b 0x14ca5dcc1890355 0x19044564bbb89b6) (w 0xcc25dec5810b0e 0xd8c33f43318de2 0x19d25dfc38706fa 0x161c31f4bc186c6))) (q (q (w 0x2f1631186429787 0x17dc33a4bc7864e 0x2b660a68ad89793 0x2f2e14382890cb5) (w 0x2f361c7838b08ad 0xa1e14382890cbd 0x58a5e7c679124d 0xb241774bd181c6)) (q (w 0x2f5616482ea97a7 0x2f5e0a6814b0e45 0x8b25e1c5811785 0x19125ecc1d903ae) (w 0x240824bdb84ca 0x416027855a8013 0x2f7603880f502c5 0x2f7e1a28343100d)))) (q (q (q (w 0x4125f0c34517a9 0x1ad43c94105809a 0x2f96304816117c7 0x28ea5f3c07d0459) (w 0x160c32c4be9868a 0x2f8c3054beb8b0e 0x2fbe222847297db 0xe4a004c0c50011)) (q (w 0x11143544bf18082 0x2fce10e83068d53 0x2fba5edc26717b5 0x145458c4bf58736) (w 0x2fe62ff86ae97ef 0x8c25fdc1250e45 0x2b725fec16314fe 0x2fd256ec345106a))) (q (q (w 0xd5c32e4bf581c6 0x2fc60ef8bf097ff 0x1402600c6270cb5 0x1e3a601c471080e) (w 0x301e3048c058ebe 0x14b4604c30502c1 0x4400b873e9817 0xf6a606c8970036)) (q (w 0x303e29889c7938e 0x127a608c5df0ce9 0x2f445f74c13888a 0x303c3a8839b0d6a) (w 0x23b432f4bd18a62 0x305e3178652982b 0xf6a60cc91b0a65 0x2f5260dc6b114ba)))))) (q (q (q (q (q (w 0x197260ec3430246 0xeb424b4c1f91da 0x308e28a88b89843 0x2ebc5cb8bdd0d11) (w 0x309630f8a16975f 0x141c3774c278a2a 0x10ec5c84c298a22 0x305660a87449723)) (q (w 0x30ae22284a108dd 0x249a51bc3ad146d 0x29fc0b04c2d8cee 0x30be215867494ff) (w 0x22ca618c4db0a59 0xba2619c58f0cd6 0x30ca61ac1e303be 0x68c0944c338b16))) (q (q (w 0x4c41d6849e8347 0x30e61828530986f 0x271c2944c3b82c6 0x48c092801c938f) (w 0x171c526852e987b 0x30f60888c3c987f 0x1162620c91508b9 0x194a621c52d122a)) (q (w 0xa842de4c4584f6 0x2e865d08c2c988f 0xe5a624c4bf0c69 0x242432c4c4b889a) (w 0x187c32c4c4d8a5a 0x314604e81ae989f 0x314e091833b05d5 0x14c262ac07907b5)))) (q (q (q (w 0x125262bc3d1082e 0x24ec2964c59875a 0xe341c583d098b7 0x317e289853098bb) (w 0x1912630c20f05fd 0x147c24a4c638b22 0x319e3c4860698cb 0x172433a85a30aad)) (q (w 0x235c4bd86430c3a 0x31a630187890f0e 0x15ba635c5cb1339 0x17b4065c56d0196) (w 0x158421583ca98db 0x17c425286168ac3 0x31c648d879098df 0x28a639c1c90a61))) (q (q (w 0x31d605e80bf0062 0x31de2d2861f0ee9 0x25da63cc05b0155 0x17e45464c7b8872) (w 0x31fe22885ea98fb 0x1db2640c0570e3d 0x197a3b6c3630bf2 0x15c1104c838f62)) (q (w 0x321e2fe8b3c990b 0x5e2644c4cb11dd 0x1641e54c8b8292 0x32061688c80991b) (w 0x1c7a590c0571641 0x19ec4c34c8f806e 0x32461da89ca930f 0x324e181805702f5))))) (q (q (q (q (w 0x120a64ac5cb0905 0x126264bc52d120e 0x138c62d4c998292 0x180c63885309937) (w 0x327e30f8aae993b 0x278c3d54ca18a2a 0x138c19688bd0c3e 0xcb42e58a169947)) (q (w 0x14b43a3891316de 0x19e43b64b6f89b6 0xa742b582208edb 0x19e45464ca580ca) (w 0x32a6042817e994f 0x19f430b4cab8226 0x3f426e8b98995b 0x32c646888ba995f))) (q (q (w 0x524659c97f0935 0xd1c5998ae0996b 0x32de1cd8b1c9667 0x126465cc4290795) (w 0x17c4226849b1977 0x169c1d88554997b 0x33062d2865e997f 0x330e2e28a4d0a65)) (q (w 0x325a631c32118c5 0x5fa662c4370996 0xde4663c17900aa 0x22ec5c385549993) (w 0x283c3224ccb876a 0x16b4313893e999b 0x120432f865d0832 0xdf2667c8d111da)))) (q (q (q (w 0x31c42944cd1857a 0xd1c1be4cd38c06 0x2ba657488ba99ab 0xbf4468897b040a) (w 0x180c1ab81310f0e 0x335e1da8b19161e 0x193a66cc5771089 0x1ce46414cdb8a82)) (q (w 0x120a641c8bb0b4a 0x17242ad4cdd91a2 0x1cdc46b875f0c86 0x136c21c88bb0e66) (w 0x2140ba4cdf876a 0x14e42a34ce18226 0x33962c88ce38aee 0x1c9a5a1c2a11685))) (q (q (w 0x33a61648ce7824a 0x2b22675c4450935 0x2da45bd4ced843e 0x19425b4c2c90be6) (w 0x33be315867716be 0x2d142b1842f0b79 0x17e41b18ca716e6 0x158c2de4cf1962e)) (q (w 0x33d61da848699e7 0x16dc67bcb75162d 0x1841104cf9843a 0xd2c27c88fe99f7) (w 0x27ce4f9852c99fb 0x17bc2bb85390195 0x34062d5865899ff 0x20fc09a813b0d1d))))))))) (q (q (q (q (q (q (q (q (w 0x107a681ca2507be 0x23442d583af0836 0x24442aa441b91da 0x2afc49885c0883f) (w 0x17b45b949118b4a 0x19bc5a18a1a9263 0x1c9a682c35f0ce2 0xd044f74d07823e)) (q (w 0x342633d866e93df 0x2a3e468897b151d 0x2572685c2970ce1 0x4e45944d0d86ba) (w 0x34366868a3a9653 0x196a687c70907b1 0x5346754ac7958e 0x141421f8c969a23))) (q (q (w 0x164c6664d13899e 0x23f432d4d1589be 0x3dc4bc4d178c3e 0x17aa4bcc38b071e) (w 0xfc2374d198a72 0x2244d74d1b88da 0x347e0e285329a3b 0x2fc25e6c4db1799)) (q (w 0x348617882eb059a 0x11ca691c0ef02b9 0x348609183431a42 0x197c692c5a319fd) (w 0x320c3d8886d1a4f 0x258416e4d298e72 0x14c24b0c0fd1416 0x6f464b4d2b8386)))) (q (q (q (w 0xf5a697c50f1a5b 0x126a698c38b071a 0x9ec1014d338bf6 0x34de1a586549a6b) (w 0x34e633c834b0ca1 0x34c269dc1f905e1 0x34f603e8d318e22 0x193a69fc4f90ca5)) (q (w 0x35062ce862b0692 0x126a6a1cc070aa9 0x12626a2c4990852 0x24c26a3c5f10942) (w 0x17bc30949318cee 0x11bc20384708c27 0x300e601846e9a93 0x14b26a5c1cd02f1))) (q (q (w 0x168c2aa4d4d8382 0x184e2bb86129a9f 0x354624a80630931 0x354e2f884450942) (w 0x152a6aacb6b0aa9 0x18424d4d578756 0x356e2cf82029ab3 0xe2c1c780f708b5)) (q (w 0x357e03c81609abb 0x311e3358c470cdd 0x38c16e4d618bda 0x1c463888c5c9ac7) (w 0x1114251811712b5 0x359e224846e9acb 0x152a6b4c27f0b41 0x1a46984d6b8a72))))) (q (q (q (q (w 0x35b613e85a09a63 0x34626b7c44b1aa1 0x287462e4d718bde 0x35d62aa87611ae7) (w 0xe3c1c68d290901 0x234c62e4d298a1a 0x35de1c788bb11a7 0xe441c685a51ae9)) (q (w 0x35e6485865e9aeb 0x1bca6bdc1171855 0x140c29846a78d4e 0x268e08d89a28de7) (w 0x12526bec50f0a59 0x128c4a74d7f8796 0x112c24c494f823a 0x360e38888789b03))) (q (q (w 0x326a6c2c5ff0c32 0x34d42a34d87837a 0x26da69ac5e50a96 0xe34303878711a2) (w 0x36166c28869071e 0x21e26c4c2170485 0x35da6c2cd851266 0x362e33b88810a1a)) (q (w 0x35da649c1451925 0x11146c6c8690a1e 0x5f26c7c86d08e2 0x25fc180805706e6) (w 0x36460a285f30bd2 0x132c0dc872918b9 0xf5450e8a9e8e53 0xe34394817d00d2)))) (q (q (q (w 0xf5626581450716 0x1ca60be837305f9 0x34446c9c05900ca 0xf526cac1450be6) (w 0x21a46c5887d065a 0x1fdc6c8846d1b2a 0x47408b838910a2 0x363c071810b0236)) (q (w 0xf5643685f30c2e 0x2f343958a5d18b9 0x17cc30b8d8b10fa 0x10a46c983ca9b17) (w 0x363e0a4849b0932 0x140c44085a51aa9 0xc0424b83570cce 0x363c57785e91586))) (q (q (w 0x21946c588690292 0x2c1430b886d07aa 0x205c1c685f30afa 0xf566c18d850722) (w 0xe3c1c688d30909 0x35560a488690262 0x21cc40b835f0ead 0x361413d854a9b0b)) (q (w 0x1c4443c857719c6 0x34a26c2c5391aaa 0x21a413d875706ae 0x12942bb8ce30a96) (w 0x14e46aa83d510e6 0x21ce6c18d851102 0x3632694c2050ab5 0x21b43888879094a)))))) (q (q (q (q (q (w 0x185a1eac3d510e6 0x129c30b48738cee 0x36161b182fc9aab 0xbb26c5c2170605) (w 0xfc0bd4d8d823a 0x16465a4d91806e 0x14926c9c5ff00ae 0xea43cf4d9587ca)) (q (w 0x36662f98aa09b2f 0x3172698cd3102f9 0x6e40e687f7148e 0x35d444047f79a62) (w 0x291e582898710da 0x1fde52387f710f1 0x1fde3fb84a71b05 0x2ac2523c5e70605))) (q (q (w 0x4745f04ab18bfe 0x366e2538cac9a63 0x1c4443c8d9d8be6 0x205c6cb87f710fa) (w 0x332c43647f787aa 0x19dc31586150aee 0x1c2c4898bcd10fa 0xe34230888118ba)) (q (w 0x1fdc4328391071e 0x234c6b987610be6 0x125c333852491a7 0x17a457783011586) (w 0x186430b857d1b1e 0xeac1f083e5160a 0x21a40a484a51b22 0x1fdc1ea881711a6)))) (q (q (q (w 0xbb21eacd830be6 0x2ea23fbc1f90212 0x83240bc391071a 0x9e410148d38d82) (w 0x2f360c380e09753 0x1f6a62ec1f9118d 0x1c8269ec3d51a7a 0x222c00b80110036)) (q (w 0x42408c87209ae7 0x12641e38c4a9b1f 0x1c82625c5fb092e 0x16fa6c8c1070226) (w 0xb2c1744d97852e 0xad44974d9f83f2 0x36862fe82fe925f 0x137450581bd1249))) (q (q (w 0x36962fa856c9b47 0x369e1fd84b307bd 0x23724fbc5fd13ed 0x80a6d4c4db0c3e) (w 0xa2c1054dab8082 0x1f026d6c5550ab6 0xfdc1e84daf8a72 0x36ce2c9863f1b63)) (q (w 0x55e1ec81570a61 0x136c6dac61f1899 0x193c2a08a3a9b6f 0x97c19f8c169b73) (w 0x3b407f868e982f 0x5c00d874e9b77 0x1a426dec7e70022 0x31f2348c4490222))))) (q (q (q (q (w 0xc5412f4c7d86be 0x36fe328864d04fa 0xb72691c1bb1a45 0x112c63247958f2a) (w 0x19f45914c658bee 0x187c19689a09b83 0x10e409c8b109b87 0x371e25481789b8b)) (q (w 0xe9c6e4c59f0a99 0x36be2bc8dae9b97 0x37362ef834b0c9d 0x373e15184330b79) (w 0x1c5a6e8c5e31671 0x374e0bc8b03020e 0x143426d878113f9 0x129c40f881b0872))) (q (q (w 0x187c0ee81db094a 0xac411485309bab 0x2243dc880b0386 0x7640a08717010a) (w 0x143402a806903ae 0x5e40bf8149103e 0xde457a4229839a 0x5045ea82c90e2e)) (q (w 0x1fbc486880f028a 0x75c0ed861f0452 0x5e41b98b7a9baf 0x1fbc486880f1bae) (w 0x20cc30f8dd50452 0x76c33d867d106e 0x287c1ed422983ae 0x24e1fe8092921b)))) (q (q (q (w 0x207a1fec0e30451 0x143c64e4a1f8292 0x2fb65f6815c9baf 0x2b4c17580cf0e2d) (w 0x1542be82449bb3 0x5045a987169bb7 0xba26eec2c9028a 0x7541b089ad14be)) (q (w 0x2b4a6efc2c91052 0x2da40678717068a 0x377e5f08ddf16f6 0x8ee030823b1bb5) (w 0x2f626edc5771045 0x232253fc07d14fe 0x29fa464c07d076a 0xd0c3f781310376))) (q (q (w 0x378628a8c4c94ff 0x37626f1c61f0b4a 0x284c164806114fe 0x17cc164882903aa) (w 0x8ec68682449427 0x1c5c5b4805500c2 0x2b4c17582e9019e 0x318211dc2c91052)) (q (w 0x8ec3438a7f86c2 0x20a40ea8a131016 0x153a11dc5f30592 0x7543434a138736) (w 0x8ec2f98b471052 0x75452f8b7a9bb3 0x20a42f9823b168e 0x8ee1648dd905d2))))))) (q (q (q (q (q (q (w 0x15dc3a28cb11045 0x136c21c850f0a52 0x3554637881b103e 0x377c41985f316fa) (w 0x156a52fc23b0fa6 0x7740ec8dd9876a 0x25ec6f3cddb1bcb 0x297e33d8a5e9bd3)) (q (w 0x1d7c3d78515157d 0x7740ec85a50aae 0x37b62538b249bd7 0x377c419861f1bd5) (w 0x37ae52f88371046 0x1f4c2f98dd50c31 0x20cc52f88370476 0x8ee6f585771bbe))) (q (q (w 0x20a40ea8ddd13e1 0x52424d49f18592 0x37562d2855694bf 0x150c5924ddf9046) (w 0x17fc4f84b259b1a 0x1e242ea8439103e 0x20bc0ee861f0c06 0x2c2a4f8c1db0476)) (q (w 0x150c19084730996 0x206c08e8d8d05d6 0x175421b82c913e2 0x77430f86030f12) (w 0x27c60ed823b105e 0x37ae0eb81d917cd 0x37ac40585791bbd 0x1e4c36881dd03b2)))) (q (q (q (w 0x37be301878712f6 0x8ec4f887d3105e 0x219e092886693e3 0x37aa6f8c14d1281) (w 0x37d64178df3971e 0x1a1c1744df78476 0x75410782351bf3 0x27c441b8b171052)) (q (w 0x37dc40542358592 0x2d746ee87d3046a 0x2fa211ac9f1106e 0x145446249f183f2) (w 0x116440f8bf906ae 0x1c5c26e814518f6 0x38c08481190fde 0x244c4768be1119e))) (q (q (w 0xb2430187890f0e 0x20bc3e982351066 0x34c440d4df78476 0x1f4c11a88331bee) (w 0x5140fe8b569bef 0xbac17481090e2e 0xb2441481d514ae 0xd3c6ee8b569bf7)) (q (w 0x1f4c6fb88371bf6 0x8d4419882903aa 0xb2433c8cf0869f 0x20da11ac2351066) (w 0x20bc1a782351bde 0x182c41742358476 0x31f62d18c7c869f 0x16943028c050aad))))) (q (q (q (q (w 0x5140a08716980b 0x42408c871699e3 0x181c5f181629bdf 0x7540fc8df897c7) (w 0x37de1648b471052 0x37e60fb80330485 0x90c12282e71a19 0xbe46fc871700aa)) (q (w 0x37ee06782351052 0x83c38b868714ad 0x33c6fd82ff00c2 0xb2441481d51bee) (w 0x1c5c02a88f89bef 0x8d406782fb1bf2 0xd844b342359bee 0x7e4174868705f7))) (q (q (w 0x8d4164882903aa 0x85406b814e846b 0x8d611a8c5c85d3 0x23e633a85031621) (w 0x3012575c21d15d5 0x2e626fbc1dd03b2 0x20da6fcc4dd037a 0x7742ab8b5d0b4a)) (q (w 0x764305878712f6 0x87c411823b105e 0x37be16483031bde 0x5d40e8807b0f71) (w 0x1b4411680691bde 0x8ec417860b0f26 0x8d440581d703b2 0x17f46ef88369bdf)))) (q (q (q (w 0x25ec0ee8def0bf2 0x8ec417860b0f0e 0x120a6eecddd03b2 0x37cc3e949219242) (w 0x20bc11a880b1bba 0x364c0be42358476 0x301e6038de48477 0x1c5a6eec5e905d9)) (q (w 0x37be00880170036 0x22fa6fdc57d0c29 0x7f453b4dfd8a1e 0x38062bc880a9bff) (w 0x202a701c11d1a75 0x30144174e059bd6 0x30160ee81d90cfa 0x155a221c6ed0885))) (q (q (w 0x15f44de4b6b96d6 0x168c28186709c0f 0x382e3648b889c13 0xeaa706c57d0c31) (w 0x10e42ea4e0f8812 0x1b1a708c1dd03b6 0x34944114de99bd2 0x3752709c659157e)) (q (w 0x19626eac1dd03b2 0x185270ac61f0a1a 0x138c2994e178cf6 0x367e19a8d9e9c33) (w 0x110a70dc4e30a51 0xcb43f74443896a 0x76c071811705c2 0xb8611a880f03ae)))))) (q (q (q (q (q (w 0x12d62b7842b1521 0x38760a2808302e9 0xc0c04482d10e2d 0x17f410b8e1d02ea) (w 0x1ee40e18a389c3f 0x387c0988cf10db2 0xf34548842d0842 0x28e670e8477075a)) (q (w 0x2c3c710cdaf1045 0x388e51c81310a1e 0x387c034822d1015 0x38960eb81d902ea) (w 0x18045c482a7177d 0x2e24711880a9713 0x1e4c41186d11c4a 0x73431b8607180e))) (q (q (w 0x129c11489429713 0xcb43f78b89105e 0x75c17082db0642 0x8d4407895f1036) (w 0x24247094e2383b6 0x168c2e049098a52 0x1ebc67f87791c4f 0x18f44888e131046)) (q (w 0x242641b850d1212 0x30246394e298cf6 0x1ee409c850f00f2 0x2422715c1b9039e) (w 0xc84715838106c6 0xb6c07787ef1c52 0x203c4af81d705be 0x37ba484c1db046a)))) (q (q (q (w 0x38a641484f709e2 0x1f02715c4ad08dd 0x10ac2b74e2d896a 0x38ac71485391b5e) (w 0x202c41182170af2 0x1b444bd8deb1bca 0x11dc30487930f0e 0x38c0ee85d5086e)) (q (w 0x20bc16f80ef0fde 0x76c4af881b1212 0x203c71187d303ae 0x301c4114e2b846a) (w 0x24244178e2b0bfa 0x384a484ce230fa6 0x7046be4e138a1a 0x25ec6658dda9c47))) (q (q (w 0x1f4c6f586c711a2 0x172c30e81dd1aaa 0x187c41b867b0bda 0x19ec30a857d1016) (w 0x1b1e30f88370bda 0xb7c0718b890fa5 0xb6c19687ef0642 0x8d440781db03ae)) (q (w 0x2424363882f12be 0x143c2414b899036 0x1e1c4688b890272 0x1b1c41785cb0c0a) (w 0x91a363c81b1212 0x1c5c12f808903e6 0xb3c10a820f125e 0x7544a882fd05a2))))) (q (q (q (q (w 0x1c62484c3631052 0x1b1c6334719875a 0xd8c33988369713 0x32843f74c6786ae) (w 0x332e11a880f039a 0x17bc41b8dd51045 0x379c5504dd58bda 0x20bc363875b1baa)) (q (w 0x29a26edc81b1712 0x1f4c3a38de78a1a 0x20da715c6c71bb6 0x375430a8e2b0cf6) (w 0x1b1c3ad8b89105e 0x208c2bd8e049bab 0x376c3e98dd51bca 0x20bc363875b0d92))) (q (q (w 0x187c70946c79712 0x385c41b46c98f56 0xb3c17f4b898d92 0xdf415385c69bab) (w 0x23b43bc863918ce 0x1e243c3878f1c22 0xc843f781cd0c0e 0x76c16f82db01fa)) (q (w 0x1b1c11a880f03ae 0x18cc4974639929a 0x1fbc2878b6e98cf 0x8d440781b9039a) (w 0x3f427486e49bb7 0x203c0eb81db065a 0x76c3724e05846a 0x1b9611a880f03ae)))) (q (q (q (w 0x1ee410b82bf0489 0x325c66f81c31046 0x33c4044857d0a1e 0x1b1c21c81d90262) (w 0x20da678c639105e 0x337c2be850d1212 0x38c6788e1f1046 0x18e441781d90dca)) (q (w 0x1b1c26d86c71bb6 0x20dc1fe89568dcb 0x244c70884590c3e 0xc8426d857d1712) (w 0x1b1c21c8ddb0dca 0x1b9631c882f0be6 0x20dc1b18b330701 0x20a40ea861d0c3e))) (q (q (w 0x24242ea8e0a9213 0x7540ed8af7054e 0x38143f781dd1052 0x187c2ea86c89213) (w 0x76c484867b106e 0x202c2f9843903ba 0x376c31c882f0dca 0x136c22c46398d8e)) (q (w 0x10e4374896d0d93 0x296c11a880f01ee 0x18e43e98235101e 0x253452d46398d8e) (w 0x203a372c82f0d8f 0x24ba484c2350d8e 0x252c16f4a15942a 0x75c07e8b338c0e)))))))) (q (q (q (q (q (q (q (w 0x28e47104b8983b6 0x4c46fe4a39980e 0x28e44174c0782ea 0x764034822c9473) (w 0x1e4c3688c0703ae 0x20bc51c880b0c0e 0x8d44078a0b0fde 0x20bc48487d30872)) (q (w 0x13642994a3991a2 0x75c0ed8b32980f 0x38c599c235101e 0x1fbc0e68a3919bf) (w 0x10e448487d31416 0x2d344178235101e 0x242641784c9105e 0x37943b08739136d))) (q (q (w 0x10e42bb8823076a 0x24242f986151212 0x28e62f98dfa936f 0x33c637386cd1bd5) (w 0x296c16f83fd0fa5 0x8d440781d703b6 0x242433e89b687fb 0x2df2484c6391066)) (q (w 0x26de31c88330cfa 0x11ca6edc13902c1 0x15f44db4de58bc2 0x24246cd881a9bfb) (w 0x382e2f986391066 0x37f44058de91bd5 0x26de70587d3136e 0xd3a6f4c94d05b5)))) (q (q (q (w 0x1a9c0814dfd936e 0x92c00380030666 0x63c6be4003849e 0x18e44848003032e) (w 0x1a6c48d82db05be 0x76c6fe87930f22 0xe11a880f03ae 0x379a0c7c1b91bad)) (q (w 0x1a9e30387911236 0x379e4db882f0006 0x20ba6fec5fd15d5 0x1fba4a6c9b7129a) (w 0x253416f80ef19fa 0x76c0018de7106e 0x20cc484881b03ae 0xe11a880f0c72))) (q (q (w 0x18e62fc8363194d 0x179c2438afb1241 0x17f417e82ff0262 0x17c430a49098a1a) (w 0x203a4a6c003103e 0x37aa4dbc23514b6 0x11c41cd807d121a 0x207c250844501c6)) (q (w 0x75c0ed82df0006 0x24366788235101e 0x15f400189bd103d 0x32b2486c90d1016) (w 0x207c2508cf18be2 0x15dc6ef4de78006 0x7740ec86e112f6 0x382c17082289c17))))) (q (q (q (q (w 0x20cc6378987106e 0xc40f84a11bce 0x1f4c550890d0fa6 0xc40f85f1121a) (w 0xe6c6718dde8453 0x12943e980f708ba 0x136c31f85910c32 0x19f441b88330c3e)) (q (w 0x7642be894d0cf6 0xc40f85f103ba 0x8d440782291036 0x1ba44b686e112f6) (w 0x1f4a486c69b0f4a 0x207c252894d9bd6 0x202c37386cd0006 0x17c430c4ddf921a))) (q (q (w 0x377c001881f1bcf 0x207c637894c9bbf 0x202c37386cd0006 0x382c41b490d921a) (w 0x24366ef890d0cf6 0x243411483fd1035 0x8a44db881a87fb 0x31bc40f4229921a)) (q (w 0x8a43e983fd0006 0xff61b082fc8453 0x37ba486c08902fd 0x37dc417494d9052) (w 0xc50f49b78452 0xd3e114834e943f 0x11542214ddf8f26 0xf443c085ab07ee)))) (q (q (q (w 0x140c1d686590a52 0x18ac24c849b106e 0x76c2eb85e10c3a 0x209c40981dd000e) (w 0x1e4768003103e 0x125c0bb83ad150d 0x14a429985030372 0x246c00386510996)) (q (w 0xd3c3c38791143a 0xb7c16d80e30642 0x76c6ef869b143e 0x203c001881f03ae) (w 0xd842df4007846a 0xbf41e088df0887 0x17fc10b8cb50606 0x31f42e048138292))) (q (q (w 0x75449385910b3a 0x1041d548279052 0x15242a384fb150f 0x18bc4fb4c7d8caa) (w 0x15b4575848904be 0x16442ce85c10b46 0x26dc411853918fa 0x7542ff8827106e)) (q (w 0xc843c787791052 0xb7c07e87ef05b6 0x20bc30187930d36 0x206c0eb81db0452) (w 0xc40f80070946 0x206a244c235101e 0x8a441784f90d8e 0x37a2413c235101e)))))) (q (q (q (q (q (w 0x20bc0eb81db0642 0x2bae11a880f0452 0x25341e085b90ad9 0x19542ce859b04be) (w 0x20dc4db882315d6 0x177c315862f0c5a 0x207c41481d50bae 0x12243e988270006)) (q (w 0x31f4575865098fb 0x2bae24487d3104e 0x31f61148b33105d 0x2bac3f780ef1665) (w 0x8a441784890fa6 0x15e4244c235101e 0x1fbc153899a95d7 0x206c36880fd0456))) (q (q (w 0x1c1a784a30f26 0x8d440781d703b2 0x202c63e8003103e 0x37cc700400795d6) (w 0x8a441780070fa6 0x14844a640078912 0x249c335840d0a3e 0x155c19085a30ca2)) (q (w 0x1e1c34d897b05b6 0x75c0ed81d90f26 0x17dc11a880f03ba 0x18143158003103e) (w 0x26dc41b8229105e 0x20ba003c0071046 0x8d440782291712 0x1e00388328913)))) (q (q (q (w 0x2852335c11b1805 0x7545aa8af715c2 0xc841c34a159052 0x1a6c11582db054e) (w 0x76430687930da2 0x8d440781d703b6 0x202a575c229105e 0x287c0e68aeb142a)) (q (w 0x8d4407874d0fde 0x1f4a50ac00703b6 0x8d44078a150d8e 0x37d2363c229105e) (w 0x26ec5f74a158452 0x36bc1d683c11c52 0x19b2575c003103e 0x20dc1b1837f18ce))) (q (q (w 0x208c2ab89b70b46 0x7540ec85ff15d6 0xc40f81dd1052 0x3bc3f786c71036) (w 0x1e4450e878712f6 0x2ccc0718a151016 0x1e4c34d82db0642 0x8a441781d70c0e)) (q (w 0x7660ed8235101e 0xe6c0bb806907b5 0xcb43f78471039a 0x1a6c50e82db05c2) (w 0x287c1a787930f22 0x8d440781d703b6 0x1f4c2518445000e 0x206c001881f03b2))))) (q (q (q (q (w 0x73c5df40078d8e 0x1e4450e8c550f72 0x3bc3f782db0642 0xd3c3c9869b05be) (w 0x8d440781d703b6 0x132c52141d98452 0x207c0ec839b17de 0x38c3c8891b0006)) (q (w 0x206c0eb81db05be 0xd3c3c9869b14b6 0x28ba0ecc235101e 0xafc2e387b90c7a) (w 0x246c41981d9054e 0xb6c3c787790f22 0x202c1a787930d36 0x76c114882f1be6))) (q (q (w 0x19e411a880f03ae 0x315c1df41d9800e 0xf441ed86fb02b2 0x2fbc199839b0de2) (w 0x19fc4db863709f2 0x3bc3f781d9106e 0xb6c16f881b01c6 0x1a6c50e891b14b6)) (q (w 0x76c1a787930f22 0x93c12581d7000a 0x203c1148003103e 0x208a002c007046a) (w 0x19e441b89b71c4a 0x1c3e98a1f039a 0x1a6c16f80e30fde 0xd3c24487930da2)))) (q (q (q (w 0x8d440781d703b6 0x143e984a31036 0x19fa0eec003103e 0x92e00382290cae) (w 0xbf414882371909 0xd8c5df8e2502ea 0x38c16d83210da2 0x8d440781db05be)) (q (w 0x1e4c114869b03ae 0x287c114882f0c1a 0x92c41b81b90fa6 0x8de41984db0a66) (w 0x8dc3a48975069d 0x1f4c251881b03ba 0x16001881f000a 0x1fbc0858e051035))) (q (q (w 0x5f46c98dd30e2e 0x1466581791606 0x776001881f0292 0x20cc4098c051045) (w 0x1c001881f03ba 0x208a0eec657000a 0x8a43724237936e 0x11ba127c235101e)) (q (w 0x3bc3f7824b104e 0x206c2228c7d01c6 0x203c0ee87d3049e 0x14001881f046a) (w 0x7742bc823683bb 0x22466f817a83bb 0x7540a4886b046f 0x11340028229105e))))))) (q (q (q (q (q (q (w 0x1f4a125c003103e 0x111440d824b049e 0x20da125c003103e 0xf8a0ecc1dd03b2) (w 0x25341688215046e 0x147c290895105fa 0x1f4c0a488e90cce 0x207c0ea824b03b2)) (q (w 0x1c114882f0006 0xe0ee8837000a 0x5ea003c5031939 0x146f987d3143e) (w 0x38c3688bd900d2 0x18143c9869b05be 0x8a441780031016 0x75c11a880f03b6))) (q (q (w 0x161ea87da8007 0x1c6a0eac3910e09 0xe4429b41d78722 0x76e2088d6883b3) (w 0x120eec4451a8d 0x19e46a042299aba 0x8de08e8d8e846b 0x385a125c5ed10e5)) (q (w 0x17bc065424f8bda 0xb864bc80048197 0x34421a7c5ed1a11 0x17fc6f843d58bfe) (w 0x14de2c08da68913 0x32f2306c5ff1969 0x18ac5d046678026 0x1b962c087648d8f)))) (q (q (q (w 0x106a382c5fd19f1 0x17e4682441b8a36 0x4ac006812e8e2f 0x4be16687f68257) (w 0x1c12363c6770d8d 0x1434641470586ce 0x1d960f88be88e37 0x68e00580130345)) (q (w 0x1ee626684d907bd 0x2c923e9c9b908ad 0x129c30b85db0bba 0x1fbe08887f88fb7) (w 0x1fde22081350909 0x247c56047f9876a 0x202e2e685d30c86 0x2772407c3b50aa9))) (q (q (w 0x234424083d1086e 0x204e3c88a1d0f0e 0x206e31585f90bd5 0x82a40fc5cf12ed) (w 0x85412148238092 0x50c39e48278106 0x31c42994829828e 0xed4242482f8c06)) (q (w 0x17dc225849e9067 0x1a043528100906f 0x98c0f741018006 0x21ce08c8ca890d7) (w 0x247e0a1810902f1 0x1a1c497829d0479 0x76c021494d8b16 0x2cb41a283a90a9a))))) (q (q (q (q (w 0x47404481f705e2 0xe4c280847292f3 0x32724dbc3e307de 0x145454b49dd837a) (w 0x225c4508b0f142b 0xda4497866d1156 0x18c11e857506ee 0x17a44a689b700c2)) (q (w 0x2cb42ee85e303c6 0x5b409781f905da 0x128c4bc811d0262 0xd0c19a8345094e) (w 0x200c64d88aa943f 0x2854108868715ba 0xdd41bc866d047a 0x5d44a681b906d6))) (q (q (w 0x78c2f489b70106 0x7e417685dd0bc6 0x128c4bc811d025e 0xd0c19a8345094e) (w 0x4be08e8d3b143e 0xbf2108c2110479 0xd84107894d82d6 0x24bc108825e943f)) (q (w 0x300c4db83f10106 0xbb40f185e9059a 0xd1419a834303f2 0x25e408e8e030682) (w 0x138c44d412f825e 0x70c3db42118ffa 0x162c5674979837a 0x1d524dbc5f50aea)))) (q (q (q (w 0x1f2400b80110036 0x14a448388be8eab 0xe844e8490789b6 0x18f42c9845908ba) (w 0xa2c2e24a2f8006 0x172c6804a5b850a 0x2b3e13386e4952f 0x2afa575c5c10b8a)) (q (w 0x16424b490b9216 0x145c32c4b2580aa 0x14744904b338c4a 0x4e428c84829713) (w 0x2e862f284728a33 0x16c20c2c0030309 0xc3cb45b18006 0x274e00189d28f2f))) (q (q (w 0x1a12340c0030d01 0xc4e846858006 0x1a3e001868e93a3 0x1a32344c0030d11) (w 0xc4c2468d8006 0x1b6e00186da930b 0x1a2a2a2c0030a89 0xc128468b8006)) (q (w 0x20fe001883e84a3 0x2eba49fc003127d 0xc0044baf8006 0x2f660018cce8013) (w 0x1e52602c0031a05 0xc6dd47958006 0x315e25d85228007 0x2262633c57d1265)))))) (q (q (q (q (q (w 0x1f8263ec7e90946 0x31f663e84a1094e 0x320e44284a50fbd 0x3216083811310f5) (w 0x1492376c6ed0e81 0x1a344c247418976 0x32d61dc855a9953 0x320e3008c7d1905)) (q (w 0x15ba65ec8df0605 0x332e29c82170af2 0x1af2667c00307bd 0x82a0f6c1ed0d1a) (w 0x310a105c5450d82 0x5f266fc505099a 0x34743d4887b0106 0x17b42f788a699f3))) (q (q (w 0x340e34783de9a03 0x341627d84f31b79 0x36f2684c3af07a1 0x329c5b984bb085e) (w 0x2f3c482840d0cf2 0x6f462d4d11868a 0x34462fc8d109a83 0xd7a6a3ccfd0fa1)) (q (w 0x1f543f38d11046a 0x17fc0a584989a23 0xd411f4d5d889a 0x178c3264d69848a) (w 0x369e07787fa9b1f 0x9f40d74dbb81ee 0x7841094dd384fe 0x176c0a483008427)))) (q (q (q (w 0x5245584ddf8bd2 0xb7401581ec9563 0x25c05b41ed85b6 0x153a6f4c08516fe) (w 0xb744314deb83fe 0x37be32185cd0c3e 0x37c628d83af0901 0xed41db800303ad)) (q (w 0x37d609b86889be7 0x17ec10c83c70ae1 0x40606281009bef 0x380628585051449) (w 0xbf440a820f1409 0x13a407e86ce940b 0x19d2367c8d712be 0xe746814e0386be))) (q (q (w 0xdc01f817e9c0b 0x17f46c54e0b8756 0x384609284729b17 0x28aa709c3711251) (w 0x1e4c3c4869b1226 0x16242c7864e9457 0x151c54385489c2f 0x2a1e2c6858907ce)) (q (w 0x22f270fc5fd1995 0xd5c1b188b3142a 0x180c3c388ed08ee 0xd8c5fb88b29c43) (w 0x22bc70988ab06ae 0x384e1b883691c2e 0x2892712c5790a91 0x5241814e2983aa))))) (q (q (q (q (w 0xfb42918c329c57 0x33c0bf4c3387e2 0x51437c4e2f82fa 0x17b46194e318282) (w 0x225c21c871b1166 0xd5c25384a51116 0x238630f88e09c67 0x196a71ac7790b89)) (q (w 0x22cc30f85a51312 0x385c457835706c6 0xda470988a11313 0x2b8a709c2a706e2) (w 0x6fc0b04ae383ce 0x2e3e5c782309c6f 0x14a271cc0f702bd 0x140c2944e3b8a2a))) (q (q (w 0x19fc26d86751c7b 0x5f40a386f89c7f 0x18042bf4e419c5e 0x46c7184e438aa2) (w 0x5fc0be8e0b9c16 0x22ac50086110fce 0x1a42a4854d1c86 0xf9c115822f03ce)) (q (w 0x390e424858d0b12 0x18443f38e0b02fd 0x21241f3857f00fa 0x1f46de4e0b80d2) (w 0x382c2a480411c62 0x16241f883ed07ce 0x212417e85510b1a 0xf47184e0b840a)))) (q (q (q (w 0x1f430887e702fe 0x382c2a3854d0afe 0x15442c6858900d2 0x382e102884905fa) (w 0x1694722c5151589 0x19f433d88af1166 0x391e2a882a70afe 0x1522724c6b502bd)) (q (w 0x382c11881e71c8e 0x16342c482a71c86 0x382e1bd88491c26 0x19ec45985a50b89) (w 0x1e3c3bf860b1156 0xa9c70586cd0da2 0x2a1e4de8a868eff 0x17c46a984451afd))) (q (q (w 0x163c2fc866c9aff 0x38d43c74e0b8b16 0x22cc2d28e358c0a 0x384c15388ab1c16) (w 0xa9c7224e0b8efe 0x39162ca893e9c87 0x1df2721c5a51c85 0x132c28685c513f2)) (q (w 0x163c2c4864d0b4a 0x303452484fe9c8f 0x385c1a5864d1c8e 0x163c1538e43115e) (w 0x16241f883ed07ce 0x19b2721ce0b0efe 0x390c4598e478bda 0x162c2c7877f1c16)))))))))) (q (q (q (q (w 0x19ec723477f9c26 0xbfc67d83009c17 0x1abc67d82fe9c87 0x70c64e4cfb8592) (w 0x17dc33a85031c8f 0x5d2725c58b0b1e 0x148c33a4e4d822e 0x382c4558e4b0bf2)) (q (w 0xfb43aa858f0b16 0x1dfc15f83e707e2 0xed41e847559c26 0x2a1c1cd88971c97) (w 0x16342c4857d0a8e 0x17143bb89c51c9f 0x38d445547778b4a 0x1dfc2d282a70eee))) (q (q (w 0x22823aac7551166 0x32c3bbc7550aee 0x1d54450858d0b16 0x1e415f87c88eff) (w 0x38d652083d91092 0x2a0a728c07d1655 0x38d2541c307075a 0x16342c58575075a)) (q (w 0x22ac3058791143a 0xfb41f88dbd0efe 0x1d5445085fd07ce 0x8e450088489ca7) (w 0x1b441538e53040a 0x1dfc455860b0f26 0xf9c1f683f11b7a 0x395601f83aa9ca7)))) (q (q (w 0x163471a83ad0f81 0x182c3c88a1d1ca6 0x1dfc45587551142 0xf9c1f683f11b7a) (w 0x1f44df82309c6b 0x1e4c3688e351092 0x16342c482a70c16 0xfc46de877f1156)) (w 0x1dfe72983e707da 0x4dfc58d1529 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(3,14966267936),(4,207993875794555024665588318212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(73,9887945740058838016004),(101,1121527164670107874),(102,129660319644891343849947155),(128,163423802254450953630540414980),(130,1612345298024325127),(149,954862087519273109),(151,117110136447129),(171,12987985060251046191127),(173,2582688299252784988168),(194,262466865186185465618499870747),(199,10805518423),(204,3394345040695296950284),(209,8154415732221512163463),(234,26643054691),(235,27381252195),(236,26106183779),(237,16913375373),(238,1121518367436087446),(246,6247145584145743035067464222392326),(247,1315079681447600132),(257,810742502202318980),(261,32038674249289998237229062),(262,1324114368627269638),(264,1135024764311281750),(265,8634116660276118233255),(272,1035923583082487942),(276,186922681524277),(281,8707908162161151910055),(282,17114833069),(283,815235655193903188),(285,7969961801733610061959),(293,140204713124056),(295,17114800360),(296,1806001728584532012),(323,1720444882952527919),(333,13825794191),(361,9408947487359112798355),(368,66526158282805),(372,7895967663704337744023),(381,11745435798),(382,12752044182),(386,2892057),(393,126035017979635242799349786),(396,66498963579883003948712076),(408,14314948152665208881180),(413,8633927506343123763357),(415,9335106447525364908189),(423,1148555360644874430),(431,1148546560659128482),(452,80273342496835),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459212463857246212),(469,116561924366468),(479,12027736550504854511622),(484,4686022493256701829161),(485,126457663250566),(486,126458200121478),(489,990910679572709509),(490,972895731307823239),(495,15053020595190753755202),(497,923326993851793540),(500,932334193106534532),(503,986377388634980484),(505,119860593524899),(510,11745411222),(511,127558517137614),(525,227057674674255),(526,846776247359185044),(527,1544795152240623686),(545,139654017433791),(551,9224371956933029240979),(552,981902380739747986),(560,1540300897388216390),(580,118209446748295),(587,999917878962077846),(590,3121521),(602,609136625549358436973200851078),(604,126035018123768025208995866),(612,2793593),(652,1540281106178916377),(667,15053034108739421585474),(674,1783483730447679532),(688,131407277514886),(692,127558517104804),(697,1071984270166769830),(716,1639378441399271468),(720,138554371571884),(728,314470321470415540720478142508),(729,13503584176538181550126),(734,131407076245678),(735,139654017433774),(737,24696938544),(746,1878068121400131634),(774,972895730300928153),(777,140754200355032),(788,14905536733288342437946),(794,1144052860663316666),(796,17114833134),(803,990910679572709445),(816,945894393560854486646461612094),(817,11990861078954968186946),(819,9187514495383337353363),(821,623987674226953477861527462021),(824,1153061708313116862),(825,1720444885033214014),(832,1751936540138848260),(833,153933305774088),(834,1769950938648330244),(835,1053946228801650850),(836,1787965337157812228),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,959366236768223379),(841,15385147558008749203476),(842,22079856665),(843,102767992528886346759684116),(844,62870636653085369849487502),(845,3547445),(846,23623032864),(848,3547409),(849,124826092160020613624643610),(851,69827109249049),(852,8117540288163510395037),(855,135252682383510),(857,3514649),(858,3547417),(859,136905774579798),(860,3547421),(864,3252519),(866,3350823),(867,1148557009912176828),(868,1531292598487629844),(869,720660062951104521),(870,3481897),(871,15385147554160458506269),(872,3547433),(873,14352044320389790793794),(874,15200680126069894455316),(875,14499618272979467206722),(876,7674552683927042113669),(877,1842030525603495980),(881,23019110432),(882,37480722203628425615786028),(885,855787294636114065),(886,12876304794493026664514),(887,14942340130748496445506),(889,23624146976),(891,3350845),(892,129202415255684),(893,3187015),(895,3252549),(897,3252551),(898,140754603008175),(902,59378191638545),(903,7600851279873414643848),(904,991299),(906,124826092304153396034289690),(907,77380661348778229594685602),(908,1540340484101824594),(909,572013783364026430),(910,80273342496875),(911,756685010740740136),(912,954843394345042004),(913,1134987379439861884),(915,99517748904069),(916,9482599322675955548296),(918,4612100396326377136148),(920,1661854653530554376),(922,972895731307806868),(924,3514711),(926,1143994578694602878),(927,963850593599782998),(928,139652943814862),(929,1035908187637710950),(934,562996686222671901),(935,684627416702812184),(937,810728206269186100),(938,15772033127),(939,1053969319149797526),(940,3121511),(942,3449191),(943,3481959),(946,139100369035433),(950,1148557008905191584),(954,563017031013466204),(955,136904970150065),(956,3481969),(957,14429741209),(959,15772033176),(960,1860053722890649650),(961,76171514168236915129917576),(962,9408979016952604541088),(965,3121529),(966,9408970012502665863330),(970,51177427936563469212387987540404125700),(971,51177427936563469212387987541813526534),(972,1117012568181407864),(974,423386198426517526),(975,887298197302730884),(979,1481701871268839432),(980,1116976830361927800),(988,15053020596840490975298),(989,1044962122311188646),(992,1044962122311188649),(1001,414377900465750024),(1005,9445854490153905987737),(1006,9445872513899875238061),(1015,117110136447123),(1019,1540278906014343187),(1020,1540287703248216083),(1029,37782326446705681365180436),(1031,1612349146651181143),(1033,113949376025419322718085190),(1034,9408893417772754944150),(1035,196821105041475),(1036,7859069664260307075112),(1037,1148557008368713906),(1039,544989986912116756),(1041,1324083581899038729),(1043,1044928033289609351),(1044,9371914347487110922366),(1046,1035926876180766772),(1047,8120926240),(1049,1540287703248683030),(1051,9408839397120100843670),(1055,119998505593084561080893444),(1065,1035926878865449012),(1075,959366238378991749),(1077,1315079681783144452),(1079,756688860172288040),(1081,7969808679346279424133),(1082,810732055700734004),(1083,486411302160506897),(1085,1116972980930379896),(1087,1153061704151982240),(1089,9445786911417061081233),(1117,1540287703718486098),(1118,1720444885033271358),(1119,1540282755446382614),(1120,6383316631413488566420),(1121,114860497212369227316109380),(1122,1720444882952806462),(1123,12148048020),(1124,56630687637529),(1125,188022327394326),(1126,11363577188362316300313),(1127,99517748977817),(1128,3383639),(1129,1787985130246430726),(1130,1481735960290443286),(1131,3416445),(1132,3121505),(1133,563017030879133788),(1134,4612235516961863991328),(1135,1071984270166614182),(1136,1720444885033345086),(1137,1540282755446104086),(1138,1153061709319864540),(1139,1531274456680013844),(1140,9408839395470833500310),(1141,563017029335293981),(1142,3383679),(1143,4686035995259021279292),(1144,11363464594523139842073),(1145,188022327394329),(1146,1148557009912430812),(1147,71334740735372763992096820),(1148,5172633493308538060473234124062742),(1149,3137913),(1150,3137657),(1151,140204712886460),(1152,3800443658184345960468),(1153,141303955308668),(1154,140204712886453),(1155,563001636306984982),(1156,115465034386579482186080343),(1157,572024229798330400),(1158,7969754636150751002757),(1159,141295700902008),(1160,572024230133948510),(1161,3416405),(1162,2892117),(1163,188572553150496),(1164,3468402264857373098016),(1165,3514721),(1166,235851553144864),(1167,7969961813278951940243),(1168,115465033918161135642271766),(1169,115465033918161135642271814),(1170,187473041522720),(1171,1153061709319864508),(1172,17181909223),(1173,689132662241525788),(1174,135802303979668),(1175,1053944579265732770),(1176,1148557009912316094),(1177,16712007896),(1178,9150274193224595308596),(1179,9371635122109512581172),(1180,8120745992),(1181,2891897),(1182,27649622048),(1183,262470492037476332793191841836),(1184,1107983376210641031),(1185,17181909208),(1186,103366241001619),(1187,117110606307475),(1188,10330415389651463372805),(1189,3088693),(1190,977385583885426841),(1191,990910129817165977),(1192,140200484683926),(1193,104464947265671),(1194,135252682129555),(1195,140754602655904),(1196,633901773306272447823716139170),(1197,9335025395928627650708),(1198,1053947328648847525),(1199,3416373),(1200,3136315820688974168093),(1201,391859900382445597),(1202,139100368904340),(1203,104465350074518),(1204,414377899525931028),(1205,990909029164671124),(1206,3514709),(1207,140204713124072),(1208,1134990675222896664),(1209,127554691555464),(1210,3449209),(1211,544986138151632916),(1212,10470162465),(1213,3383655),(1214,210015244476478),(1215,14161330326),(1216,140199679279254),(1217,15384967400829514850324),(1218,1819512527466643500),(1219,17114800344),(1220,9445791416667700256816),(1221,572017632124321840),(1222,572013783833624624),(1223,115465033918152339079282710),(1224,13023973324874504978454),(1225,972877035851686024),(1226,118209446723734),(1227,8597155632980245651604),(1228,1143998428126150782),(1229,1153060604640207001),(1230,563017031751532604),(1231,37783433282875301464145940),(1232,1711436586065297437),(1233,972894631594500229),(1234,77682819070750989487849650),(1235,103365838430368),(1236,38388006850642804537008153),(1237,1157562007659987028),(1238,9335106447525834768546),(1239,7969714102104837128325),(1240,140749300949152),(1241,1387154318989631508),(1242,1878091758349754388),(1243,631419243840446821342454792354),(1244,22884679688),(1245,22013321286),(1246,136904768676053),(1247,15772483780),(1248,3449175),(1249,1724930340168548422),(1250,3449161),(1251,51683221078024),(1252,23690002440),(1253,51681744388104),(1254,9445881522749001547998),(1255,1711436586065240109),(1256,262468981064678267941168398340),(1257,2150190453584585897409895756611588),(1258,102767402575405635296993362),(1259,262470492258846274375257702404),(1260,9298212983020935807172),(1261,9298226493818341236872),(1262,8120942621),(1263,959382182505381981),(1264,68727664787533),(1265,1878069772278267964),(1266,1589839396126556220),(1267,563017029805113376),(1268,76170960756907506736398469),(1269,23623360537),(1270,1139538264241840292),(1271,12148162733),(1272,16980025513),(1273,4686022485559986339872),(1274,27918041120),(1275,1126026915603955899),(1276,28790472796),(1277,25703465052),(1278,27649622108),(1279,23019110492),(1280,1333091880732508185),(1281,1720513059183648862),(1282,77077654932437604500783254),(1283,1711437685778645084),(1284,9335160511064878760114),(1285,1531270608053510173),(1286,1387199398496583700),(1287,25569230880),(1288,140754200363239),(1289,129757942677573),(1290,17047404639),(1291,4612235509265148117024),(1292,1153058409375523029),(1293,1148555905367113890),(1294,3514697),(1295,977377337749545113),(1296,1589788262325714952),(1297,810733700538114069),(1298,14610298737421724516418),(1299,114860497212360430753120276),(1300,140750106255527),(1301,13909259409475521249300),(1302,117658684162199),(1303,56494725391962349291945290659000385542),(1304,193522570068000),(1305,1261090910939324436),(1306,14020088513049064480837),(1307,9076770979996204851223),(1308,17181909161),(1309,12617949348),(1310,10330415389651463487507),(1311,7674638247921580048417),(1312,180324604911641),(1313,23623073817),(1314,12617949357),(1315,135255165288598),(1316,140754200223957),(1317,1612349146651058246),(1318,3023201),(1319,59379802308640),(1320,50582232760328),(1321,23690002500),(1322,15384967400829044949012),(1323,103366241173637),(1324,99517749108884),(1325,24696447015),(1326,3481929),(1327,9076770979996205891737),(1328,1481731012152557588),(1329,762637562979131893020652642354),(1330,66497856775238581375606917),(1331,1139548159443697837),(1332,23623090201),(1333,62267206774456981073789064),(1334,92368640614409),(1335,139104932921575),(1336,1144031964371345448),(1337,18858344480),(1338,414348759582015496),(1339,1139538264241578148),(1340,1720444882952634419),(1341,27808430166941764950343700),(1342,1531270608053706820),(1343,135251877028009),(1344,1585318751585435677),(1345,846825343151766330858523050071),(1346,135252078149695),(1347,136904970141911),(1348,153933305790472),(1349,4685887373722203504672),(1350,9445881522749001547966),(1351,15237506057473788264470),(1352,117661570228358),(1353,423376850631524377),(1355,1720444882952806479),(1356,1126035161941188755),(1357,1589852584225742856),(1358,1044959372659425413),(1359,15790975927630359339028),(1360,1121531562716471449),(1361,77379886387346209127006353),(1362,62266173671216612128178312),(1363,23018913800),(1364,1121531562716487833),(1365,12544348967910376710164),(1366,77380587633865576779522226),(1367,563017029939273757),(1368,999917878962200729),(1369,572025877991956550),(1370,7047444454062500708488),(1371,193520355237911),(1372,77380661348759536823173265),(1373,193522435866701),(1374,1153060604975915181),(1375,1720444884832018526),(1376,12544348966810663755796),(1377,135253286338695),(1378,572025879535534128),(1379,1616862093402554430),(1380,136904701427878),(1381,117657945956485),(1382,66497856833787026402869393),(1383,37480722203628425615786033),(1384,9445809430515112214672),(1385,12617949317),(1386,9150400302811999944824),(1387,118761685827731),(1388,1117010915222388856),(1389,3468402264857574031380),(1390,103915996954748),(1391,9150431836805820104824),(1392,1053946228331790493),(1393,129757539246117),(1394,139654017376430),(1395,66497856833789775383339156),(1396,108211478892378172974219302),(1397,111225750692521606310887490),(1398,1153025969956905120),(1399,8486452625797618516102),(1400,1612380483202375778),(1401,7969745628951496278151),(1402,7969808689242353901701),(1403,9445786904819991314589),(1404,1612356293946564678),(1405,9076838540034976899143),(1406,9445881521098861633714),(1407,135251876954135),(1408,135251875913751),(1409,972865490711134341),(1410,16711999704),(1411,846776246755106969),(1412,1108012514678292655),(1413,572025880273715260),(1414,3088727),(1415,544992186069606422),(1416,544987237797478422),(1417,544987237797502998),(1418,50582098542600),(1419,17114218662),(1420,572025880273731646),(1421,103366240837765),(1422,124257968619629),(1423,1035944471051493460),(1424,9076843046387410083975),(1425,9445872475961690423444),(1426,999917878961578119),(1427,1044959369370869893),(1428,572023678968700953),(1429,22013321224),(1430,124806717800596),(1431,8781690634858913120422),(1432,968391031027835033),(1433,1720444884026613847),(1434,1017921279804940452),(1435,180324470693905),(1436,1153056756483874976),(1437,8670658848408128659541),(1438,1108012513872756871),(1439,1143993478645424169),(1440,1612349146651090982),(1441,135255970693295),(1442,1153061709319389359),(1443,135252078354582),(1444,127006345150639),(1445,127006345175190),(1446,3375225),(1447,10066845735),(1448,9408965512753543889007),(1449,99517748945029),(1450,140749233717398),(1451,9408893419422022385814),(1452,945897420524478472484675240030),(1453,684626311486185496),(1454,17114243222),(1455,77380661434353220322762914),(1456,633902378211985178799935684770),(1457,1134986279256465449),(1458,954842291477291049),(1459,6494006103054195196039),(1460,136901949825159),(1461,38387453520385336395939878),(1462,1139539361270186146),(1463,4612109403525161943069),(1464,1135011022027219100),(1465,9445881522749001416894),(1466,9445881518900173586611),(1467,7969952822021810364549),(1468,138004548583588),(1469,136901949825174),(1470,17181909224),(1471,1053944579265675409),(1472,103365905481791),(1473,64079746868077093224218708),(1474,193520221249568),(1475,9445881521099733065823),(1476,14094852773213029195798),(1477,3023129),(1478,1116994974048518160),(1479,544961945942654984),(1480,186923084324932),(1481,9445881522747390746814),(1482,193520154091552),(1483,1261054627055607827),(1484,38386863175028232815902740),(1485,77078171589914098054824056),(1486,633902378470284645574051872888),(1487,9335025395928627847325),(1488,1022438075987951764),(1489,633902378470284644474674446456),(1490,1148557009710989502),(1491,841875700496584201953337819156),(1492,810740302977540228),(1493,53199119357155448965939336),(1494,1720444884831944763),(1495,119996218156275477900427289),(1496,3014763),(1497,1261030437799796758),(1498,959382182504931349),(1499,9371914346387263750270),(1500,544759510679549847462585974924),(1501,193522435792928),(1502,208924121587772),(1503,1135043458157117600),(1504,1148555360443678942),(1505,208915598762076),(1506,1711436584052031547),(1507,1711436584052023325),(1508,9408965508355497582782),(1509,1720444884831576111),(1510,66196437058138960729112723),(1511,140204713017532),(1512,66498853138074699540144136),(1513,103366241058964),(1514,12617949332),(1515,1135025313731870844),(1516,562167573797991605099480959979389916266540),(1517,1711436584051941421),(1518,10330559509787811454981),(1519,103915996545052),(1520,16980025492),(1521,544953148775759880),(1522,544953148775776264),(1523,1333088032240467993),(1524,16980025508),(1525,210015244607582),(1526,544953148775776276),(1527,990910129817288852),(1528,108312969494662),(1529,9076838520244573429910),(1530,990910129816248341),(1531,69827377963070),(1532,118210252152982),(1533,76170185763930494244798588),(1534,14508622630536774728974344),(1535,1720480069539807326),(1536,1720444884026376251),(1537,76170370389032406965518484),(1538,56826646987983072070380302455355416580),(1539,193519751372832),(1540,1589788262325731336),(1541,3468402234616977735688),(1542,981902380337037398),(1543,51681610170376),(1544,9408947493957323702462),(1545,9076798001594171441302),(1546,1589840494832894014),(1547,626468995135826796303411855517),(1548,28790456352),(1549,18858147848),(1550,14295670941),(1551,1860056473280430142),(1552,999917878961684551),(1553,139654889177183),(1554,4686035996358868434976),(1555,572025878327296032),(1556,14942434715137905098818),(1557,1121517267924459668),(1558,1148557009912430780),(1559,77078245480477032680317118),(1560,1585335794620080160),(1561,1153056760309399678),(1562,12617949347),(1563,9076798001593969074199),(1564,18858360864),(1565,423355958836756488),(1566,959366236432547868),(1567,486440442976927776),(1568,1589821251701473300),(1569,3468402263757861158932),(1570,9335178522162772680869),(1571,77380661420849021262217422),(1572,1144052860663341242),(1573,69823657410009289765077124),(1574,4686022494356213825568),(1575,1720444885033402462),(1576,66498484090639526938181777),(1577,70730019575680607756501149),(1578,180324470562833),(1579,122610379309262),(1580,9076798002144061571143),(1581,66526762467360),(1582,12148088980),(1583,23622967328),(1584,1107989973884592297),(1585,1711498163213279324),(1586,1148538315999994054),(1587,16711876777),(1588,42374132388109497791104688624585113638),(1589,563016480049487932),(1590,9408961004756541432034),(1591,140754200223897),(1592,3088737),(1593,193520354926609),(1594,515044718053547161499015979150),(1595,572025879401390172),(1596,113261375840399),(1597,544986138285875220),(1598,977398225181523992),(1599,619044376919506660841263349906),(1600,6604691074943833636904),(1601,1121515609998917656),(1602,9150292209824074612856),(1603,127005539614855),(1604,8154032906457613582396),(1605,972895727750684820),(1606,126457663250569),(1607,7268773850052505419816),(1608,463922444504399880),(1609,9076770959651415163015),(1610,1540298698834763798),(1611,3468402264857372786710),(1612,9076798002144061571225),(1613,563016480183287837),(1614,8120942624),(1615,572025878461456413),(1616,69827377405981),(1617,4686035996356855111709),(1618,131404995559591),(1619,1148557009711120574),(1620,262463237744553761983627837444),(1621,7969714102104837202053),(1622,139104933036248),(1623,38386863143490390436610077),(1624,1860043277261791314),(1625,9076770979995400323222),(1626,1612345298024448007),(1627,124255820685381),(1628,126458804101254),(1629,609136020532996765652402487430),(1630,9076870068535265902742),(1631,196819494387791),(1632,1720444883556876350),(1633,60479313936416),(1634,8154411191783882227734),(1635,972865490711117959),(1636,9482599335320339251335),(1637,135255904018601),(1638,563009333223718944),(1639,2150158272886700134584118252052486),(1640,855787294904549521),(1641,8120942684),(1642,855780697834782877),(1643,4686036011203013886039),(1644,1121524411595014184),(1645,9445872513899606540453),(1646,1860038328989663254),(1647,3357699281317466996756),(1648,5903665252851260727429),(1649,136905037242564),(1650,136904701411437),(1651,117110136520837),(1652,14295670917),(1653,9076770979996407218326),(1654,136904701427847),(1655,77078356174458871761772706),(1656,139104932790487),(1657,1076488417872036007),(1658,1540287703718486038),(1659,9445881518900173586598),(1660,614083547715527965501539106936),(1661,9076834016645147377832),(1662,140204712829085),(1663,16712057063),(1664,136905774579814),(1665,262470492037476332790507159556),(1666,9335047910074916995096),(1667,99517748977797),(1668,180325746073668),(1669,9445881505702812721327),(1670,1053947328783098033),(1671,27649425416),(1672,1148557005348339736),(1673,562999987039109142),(1674,68724644610080),(1675,572025880273862718),(1676,1126035162276708530),(1677,990910679573217413),(1678,7969754636151019479173),(1679,193520220741657),(1680,8117526774613701533830),(1681,1261037034668236822),(1682,16711999599),(1683,14094433995623429292094),(1684,1612380482732572742),(1685,23623090193),(1686,3468402264857372762134),(1687,414378999977058326),(1688,139102516584601),(1689,8523368657784919343254),(1690,8560239617486827618436),(1691,1153060608667254941),(1692,1148557009979408541),(1693,103366241099924),(1694,8120721449),(1695,9335178530960543547549),(1696,66526762467357),(1697,544996034964373574),(1698,9076770979996205965462),(1699,9408979005405785194520),(1700,972894631594926228),(1701,972863841443692692),(1702,193520355475481),(1703,1612420065151172678),(1704,9076798002144061571207),(1705,1121518367436087431),(1706,1153058410315030681),(1707,8560307180278941778052),(1708,74356907868128918665224327),(1709,8744680027829260558468),(1710,122060287959187),(1711,1261025489527685137),(1712,77380661420850670529659086),(1713,1387190602873348146),(1714,1139528917520195737),(1715,990910679572709523),(1716,1044931881915957381),(1717,127558852575396),(1718,138554371571901),(1719,9076798003793396162695),(1720,1126036811544150194),(1721,981901280825409620),(1722,8523669571),(1723,56631157776451),(1724,572017632124321824),(1725,9187469458837173674137),(1726,193520221216800),(1727,75264118773202451481403598),(1728,9076798003793396162710),(1729,2031683),(1730,17114120342),(1731,68727597678621),(1732,1044962118485704840),(1733,127005539770518),(1734,959366238378950809),(1735,1153060608667254963),(1736,7822126636516986896468),(1737,972895727280791687),(1738,139652943691981),(1739,139654017433777),(1740,136904768659609),(1741,1139547611432919193),(1742,139104932765849),(1743,12550840489),(1744,127006345150630),(1745,423385099720368157),(1746,9408911461862038323398),(1747,7822122094977765023765),(1748,4686036004055584251936),(1749,887308094182588581),(1750,108209708004949294739423238),(1751,15503769769),(1752,180326148710470),(1753,14021002745424701399110),(1754,4686036005155095937056),(1755,4686036005155095879712),(1756,9445872513899606540469),(1757,954848886466486293),(1758,981897982155882520),(1759,633901773896631326170330546338),(1760,9335173997120923631764),(1761,1711437685778194461),(1762,544987237797503001),(1763,74961296977421648721526932),(1764,1017926228882333860),(1765,1017926227338756229),(1766,1153060608667312285),(1767,16040902799),(1768,1153059509826347168),(1769,8744747577974843482260),(1770,135252682432678),(1771,8120885280),(1772,1612345298024849446),(1773,1261055726567235592),(1774,116010624778388),(1775,118211661512857),(1776,572024230268076064),(1777,572025879065755680),(1778,1130524467044843668),(1779,136904768684247),(1780,4746544413241124204738575726657669),(1781,1062977068563013765),(1782,9187437930889862357145),(1783,940927526516756041472816939028),(1784,1540300897388216399),(1785,29924124151775902954856469),(1786,14647012045846229434372),(1787,8560329705974398263431),(1788,4685896379820604104724),(1789,140754200477865),(1790,130857454854319),(1791,1139538264241643693),(1792,14610298740171107565634),(1793,631424986976139924156146090146),(1794,2150158272886700103058918511525892),(1795,136903627808937),(1796,1153061705090981983),(1797,1148555360645005502),(1798,136905708208297),(1799,130306356584580),(1800,8117526774614708363397),(1801,15772147889),(1802,1720444885033402455),(1803,140754468823228),(1804,193522435358749),(1805,193522435866653),(1806,761196308224704647),(1807,15973802153),(1808,1058450924182118487),(1809,193520221216793),(1810,1062976520820433060),(1811,24698019948),(1812,32040297801484556246286402),(1813,1108003717779865753),(1814,609136625549358436971187585158),(1815,972865490711109768),(1816,129202885156996),(1817,77380439992350196800626791),(1819,1261021641035620360),(1820,10330559516384411435016),(1821,23623360604),(1822,23624147036),(1823,58491245017801783701317114891399569493),(1824,71032361864161197623935108),(1825,9076834016644946051240),(1826,2535571103424878000936832075251758),(1827,8120942609),(1828,1950072384023330824),(1829,180326819881028),(1830,7859033637662579933320),(1831,1477317582747148391),(1832,180333127737369),(1834,116561924366485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a562c4858f0c99 0x181c45585770195 0x1d54450858d0b16 0x15246d585469c6b) (w 0x16342c482571ca7 0xeb411985729caf 0x162c4df839b07a2 0x1d54450858d0b12)) (q (w 0x395c71a8791143a 0x11042ea423385aa 0x7560ea85d4937f 0x140c28e86751165) (w 0x5241d68897090e 0x17f417e85750262 0x384c2c6858b0b1e 0x23443bf87551142))) (q (q (w 0x1be272cce350f0e 0x222c54c854d0752 0x22bc11581e71c7e 0x163c705866d194e) (w 0x21242c685890b16 0x396e08981749c7f 0x397637c8e3112a9 0x222a72fc3a90085)) (q (w 0xfc1d481751676 0x79c03481d10a9a 0x22ac115822f0582 0x16342c4825d04ae) (w 0x81471f88b31092 0x1e4c36887911236 0x87c72e82a71c6a 0x1d544508e590aca)))) (q (q (q (w 0x1ddc709877f0466 0x17d4653425d8466 0x8cc2bc825c8acb 0x38c2119c7551142) (w 0xb242fe86af16a6 0x384c3bf823310ba 0x194a119c7551142 0xf9c2c788af09fe)) (q (w 0x2bca12ec58907e2 0x42c0bd475580c2 0x25fc24c47778286 0x2bce16482fe8eff) (w 0x1c1a54aca95115d 0xed457447078d1e 0x132c26d8a9495d3 0x2cee0a482fc952b))) (q (q (w 0xf52709c07d0461 0x3562718c22100ca 0x25ec5744d5980ca 0x1b6c3b84ae991a2) (w 0x38d603283ca8ee3 0x38c271fc5a9127d 0x187c3204e318942 0x17744678c029cb3)) (q (w 0x2a8408e84a70bb6 0x1eac48989d49cbb 0x16942c484391c2a 0x16342c580cb1142) (w 0x22bc26d867b1166 0x2aa24eacb7d0cfa 0x393c72b4aa98be2 0x1eb444589c51cba))))) (q (q (q (q (w 0x2aa444b8e1513aa 0x169433e88af07e2 0x16342c580cb1142 0x1f9c5be867b1166) (w 0xed40ab848693ab 0x27143d8891b02af 0x169470a87ad1382 0x22cc286867d115e)) (q (w 0x32c45089d50cf6 0x27565be858d0b16 0x27564ea8a87112d 0x1d142e4897b101d) (w 0x14342d285311216 0x1b0e34686c2950f 0x35543f34e4f9b5a 0x395e07e80ef1116))) (q (q (w 0xfc41f38d5509fd 0x1ab44da854c9cbb 0x71427f816308ca 0x16342c483f107ce) (w 0x15f4424807d1006 0x185c72b8e5d0fce 0x1624326832113aa 0x21741a588030b1e)) (q (w 0x119633e8e17068a 0x11924dac50d13f1 0x1fc72044658be6 0x74448f88730df2) (w 0x27e61a18802923f 0x27147198a410fcd 0x38540dc87ad070a 0xed461985a5150e)))) (q (q (q (w 0x15f4424823308ee 0x275430b85771142 0x382a619c465115e 0x38ce2c5858f06c6) (w 0x6e40e289f9070d 0x14546db4e418466 0x1f22720c5a51c82 0xdfc4c481cf0562)) (q (w 0x200c3968321070e 0x390442e88eb01ee 0x2a5471988b30c3e 0x31bc25087e71116) (w 0x22bc1198c33112e 0x22842be884908ca 0x17cc30b89d50aee 0x22ec2e7880e9093))) (q (q (w 0x38543d689c10eba 0x38d43bf48eb8a1a 0xfb40a48525092e 0x225c308860f07e2) (w 0x19ec45985a511d6 0x22bc2bb88a11092 0x242a307c9d508ca 0x1f9c4c4c5150382)) (q (w 0x19ec459861f0c1e 0x22bc2bb88a11092 0x2bba232c9d508ca 0x1dfc24c849700ca) (w 0x212628685288c1f 0x22ca4eac11702f1 0x4c466e4a958a2a 0x30ce0f3823095df)))))) (q (q (q (q (q (w 0x203a4e1c9c3157d 0x270c3d685cf0eba 0x270e1da85a5157e 0xf2a66ec07f02f9) (w 0x143466b4e3380be 0x39060728d0299af 0x196272bc2c505b5 0x2272ec5110b5e)) (q (w 0x1a2c3b14009805a 0x39862a9822e8ec7 0x398e1ed83f70a65 0x57a732c359127d) (w 0x2ebc5124e6780fa 0x39ae03e83da9cd3 0x38ea736c34b0ca5 0x182c3c8891b09b6))) (q (q (w 0x2c4c0a98c7a9cdf 0x1e4448d8a689ce3 0x1f9e3f38e738c16 0x39d609a813b0d1d) (w 0x39de44b85f71781 0x39e631183250c81 0x2a4273dc5ad0a89 0x187c55f4e7d80c6)) (q (w 0x171413385c09cff 0x3a0e54b893e9d03 0x1f9e23287e71155 0x1532189c2c50625) (w 0x1f9a742c58d0b12 0x38c62e4e878a1e 0x1de42c985c09d13 0x14543f34e8b8f1e)))) (q (q (q (w 0x22cc7438e769d1b 0x140c2c5858f1d1a 0x17e45e047e78fce 0x11d25e0c58b0b1e) (w 0x4841e94e77806e 0x3a3658c88ae9d0f 0xd1469888cf04b9 0x97616487e70c6e)) (q (w 0x155a698c1151b8d 0x169455f8e8f8b92 0x6f41a588029d23 0x11944558c9d0cfe) (w 0x1f240e8837d070a 0x246c28682331a56 0x1194455860b0f22 0x31d2749c7e71166))) (q (q (w 0x212421a84cb1cda 0xfb41f3858f04ae 0x1f9c0e882330b12 0x22842fe85750536) (w 0xeb469588bb0f92 0x388446288af08c2 0xfb42c58e9306ae 0x23b4468850d0b1a)) (q (w 0x182c3c8891b0f0e 0x95e23288ab1166 0x396a2c5c4cf127d 0x148c5e04c758112) (w 0x95c23b83f107da 0x388626f853284af 0xeaa736c1b91939 0x5e40ba84a3006e))))) (q (q (q (q (w 0x14c21f3c7e707ce 0x79c2a683e70372 0x246c16e82db01c6 0x182c3c987910d36) (w 0x1194455858d0b12 0x21741618257112e 0x5242ff8bf90602 0x163612b88970fce)) (q (w 0x6e40e389f906f9 0x2a024fcc5310466 0x222c4018e93837a 0x247c1be84a30686) (w 0x246c4fc87c903a2 0x22ac119860b0f22 0x1f9c12b889708ca 0x247e1ab858c8f93))) (q (q (w 0xd8c12e8e8d1165 0x1f2448f84651156 0x734540880284bb 0x385a3e4c7e70372) (w 0x3a141f3836b06e6 0xb7416d80e303ce 0x1e1c34d88ed14f2 0x2c6430288af0f26)) (q (w 0x225c2c683631166 0x97442e891f04ae 0x1f9c0a484651156 0x2e9a12ec257112e) (w 0xf9e2c4858f086e 0x194c2c6c4cb0a51 0x35022c4c5890b1e 0x222c401858f89ba)))) (q (q (q (w 0x1194455811d022a 0xc845ea491f8fce 0x127a48fc91f04ba 0x41c1f386f9078e) (w 0x1be63f380e30226 0xf6c24f845507cd 0x1a41ec83ad0a52 0x330445086f902ea)) (q (w 0x23144578da31006 0xd8c45985251632 0x246c3e4837d06ae 0x1e4448988ed143a) (w 0x17fc30587890f0e 0x1f9c11983f107da 0x9741908257112e 0x1194455891f10ba))) (q (q (w 0xf9e13685c68467 0x22ba1f6c1cd13a9 0x1e44196891b0b12 0x128c1f686051006) (w 0x95c44b82331116 0x247c42e825d0642 0x5243f384651156 0x8ce12b88970fce)) (q (w 0x8cc2818bc11529 0x95e07f86888467 0x1204080c04f0201 0x1e1c46884391626) (w 0x2fb212ec0050c12 0xef424243f18272 0x313a232ce750d1e 0x162628d84810832))))))) (q (q (q (q (q (q (w 0x8b411882850419 0x2fa401e81288df3 0x14411647c997c2 0x194c30e86588fcf) (w 0x217631186409007 0x7bc11782490419 0x2baa0f7c6f910d6 0x4e4733488b8b4a)) (q (w 0x18a63148780912f 0x1a3435f86bd03dd 0xe741ef46bd8d0a 0x22ae5ef8bd49143) (w 0x21ae116886b045d 0x3712457c34317a9 0x17e445348b38a1e 0x1bd248fc3030bfa))) (q (q (w 0xf7a128c33304a2 0x1b040f746f5875e 0x27563698a250d76 0x25920f7c6c503dd) (w 0x1aec0f746c5822a 0x27520ecc1d903ae 0x3240ec8781096e 0xebc68141d98d7a)) (q (w 0x32c43c341ef8742 0x76225bc4390c12 0x1e1c21c83a1075e 0xfdc30487930da2) (w 0x120425b83cf009e 0x10e4304878711a2 0x361443141d99626 0x259609e8680896f)))) (q (q (q (w 0x22ba0ecc00503b1 0x22cc0ec49d5822a 0xeec103893e83b3 0x234e469854493f3) (w 0x1e0254ac6c51011 0x34443f6430f861e 0xc025d3c7d90fd6 0x18ac69c4bc186c6)) (q (w 0x22b436288009963 0x13740ec87e510b6 0x244c22c845b09b6 0x22cc21c86090f12) (w 0x3a445a78cc083b3 0x344610f8570969f 0x280e3288a030701 0x175c30e8bff0601))) (q (q (w 0xd840f0825e97ff 0x8cc180830306ba 0x13542738d029a73 0xac11844e781f6) (w 0x16143c04d418042 0x2a543f64e178b0e 0x399e35f86f8952b 0x151273ac4190b81)) (q (w 0x38c5f042a98552 0x7a413282e29d0b 0x2eb63138bac9d1b 0x3a5674682870a89) (w 0x197420c862507bd 0xf3c11844198cbe 0x10641ad854503d2 0x1a6c3688bad1d2a))))) (q (q (q (q (w 0x116c1fb88ed0f26 0x1a243c4891308b2 0x2344240804f0d1e 0x2c4c21c86090f0e) (w 0x18943c04e95800a 0x10e41ce81ef1be6 0xb435e4df381da 0x114c3008dc68d7b)) (q (w 0x3a5e589813108ee 0x27e462784d50665 0x1b0437886f90aa6 0xa1474685450d16) (w 0xb8c1168231058a 0x1b440f5802505be 0x13c47687930d36 0x2c4c3c388d10902))) (q (q (w 0x10e422c845b07ee 0x1bc630487891226 0x1be2746cbe10fb1 0x8b42a289f90d82) (w 0x2ade55b84189d33 0x13645d682af1d31 0x350422b8b91050e 0x974010802d0056)) (q (w 0x1e4c36880051d26 0x1e4448d87891226 0x120402788ed17d6 0x10e4301878711a2) (w 0x350645981d91626 0x3a4e313830b0cb9 0x2fac3dc86f70665 0xb741d78e9309b6)))) (q (q (q (w 0x7ac0f48e95058e 0x12043c9869b000a 0x10e422c8a0b11a2 0x23b45f587891226) (w 0x3a52199c6030f0e 0xccc16f82c70de2 0x2fac3c9869b000a 0xcce301878711da)) (q (w 0x1bc65f584d9156d 0x1419980030a52 0x13c47687911236 0x180c3c388d10902) (w 0x22cc6a08b130872 0x1bde45588608667 0x38a2455c5f91781 0x18a255bc3af076a))) (q (q (w 0x18a61d78ab70dde 0x2a326a0c5f9060d 0x1512714c5f906c6 0xaa274ac2af0556) (w 0xc9472b42a9855a 0xed41e786bc855b 0x395e1fc85c68d7b 0x1912450c8a108ad)) (q (w 0x17d45e043f987f2 0x22c470b889f0586 0x18a418782dc9c2f 0x10e455b81ef058e) (w 0x13643dc800308b6 0xc3e1d78439099a 0x4c40028e170a52 0x1e4448d87930d36)))))) (q (q (q (q (q (w 0x120402787891226 0x1e1c46888bb1626 0x14a2314c4390c12 0x246c3148e1789b6) (w 0xccc45986090f22 0x12dc4828a948c53 0x1b4411682050dee 0x1e4c09880210056)) (q (w 0x22cc3048b1304ba 0x132c31481d901c6 0x97619984dd09b6 0x13c06280050d79) (w 0x244c46884570902 0x1e4c3c487870da2 0x22cc21c86091626 0x76612e862903b2))) (q (q (w 0x115c240802d0201 0x1e243c3891311a2 0x1421c86031626 0xedc0f7402d8b1e) (w 0x12c3f34101873a 0x2ea20f7c13f090a 0xcce2a6825d8072 0x2e9225bce5707bd)) (q (w 0x1212314c5f906c6 0xd8c5b946bd827e 0x78417f46f78bf2 0x143c0ec47e783c6) (w 0x7a419482e283b3 0x1e2448986c8952b 0x19ba364c4390c12 0x3325d4c5f906c6)))) (q (q (q (w 0x1af2066c181027a 0x5143914181876e 0x218a72bc1410d7b 0x3ac27346f78dee) (w 0x218c33c86f689cf 0x3a662ce82028def 0x97a1afc23306bd 0x8cc4f4425f8466)) (q (w 0x1d5e119875693d3 0xcfa3c1c2330f05 0x8cc19d433f8466 0x276611989d88677) (w 0x2b82343c2330d0d 0x8cc3c24ae18466 0x2bde1198af68f0b 0x2db24aec23312b9))) (q (q (w 0x8cc4d64b6d8466 0x2d7e1198b5e935b 0x2a8a5abc23316ad 0x8cc40a4aa38466) (w 0x461198010902b 0x2ae2441c2331105 0x8cc4ac4ab98466 0x2dfe1198b7e92b3)) (q (w 0x6a00bc233002d 0x8cc629401b8466 0x33be1198cee98a7 0x1c5a3b6c2330ed9) (w 0x8cc68647178466 0x36fe1198dbe9a1b 0x305a497c233125d 0x8cc7014c178466))))) (q (q (q (q (w 0x37a61198de89c07 0x2812109c2330425 0xa242d942338466 0x14ca502c5c10b8e) (w 0x2f0c4564e9b838e 0x2f4e3438bd29d3b 0x17042d982ab0b8d 0x3a8600887529d3f)) (q (w 0x2182198c68b0661 0x139c22d46f78dee 0x76445987d69d47 0x2f4e0fb8bd29167) (w 0x25da752c1e1162d 0xd041af497781ee 0x3aa61af83809d4f 0x3a8600d80171d41))) (q (q (w 0xe041c382b906bd 0x78c0ef82ec9d57 0x3abe1b1837c9d5b 0x91a752c1e31d49) (w 0xd744974eb183ea 0x26c2759c3870702 0x3acc19c8b6d125e 0xc7c17482fe9363)) (q (w 0x17e4119825f059e 0x36b60828dac85d3 0xb6a75ac0950085 0x15e46b54eb78b9a) (w 0x3ade75b86429ad7 0x288c3e880fd0fb1 0x3aee0fc8a3a9d73 0x6ec5f64ebd86a2)))) (q (q (q (w 0xcec1af8c609d7f 0xc0a1a6cd3b069a 0x1072516c1e1145a 0xcee1b3835f0676) (w 0x107633783671b7d 0x1db24a9c14512a5 0x4e475f4c619d4a 0x3b0e1a18eba9d83)) (q (w 0x30c2762cdaf114d 0x4c456d4c319276 0x30c4738802c9d8f 0x37145d3402d8d92) (w 0x39c2016c02d1ce3 0xb6287802d09b6 0xd8c11982b919a9 0x3ae40dc81310faa))) (q (q (w 0x1b246188b1301ee 0xba2364c2d51166 0xd8c1bf82b50572 0x3ae4763823285d3) (w 0x19e4174834b0692 0x1f543f583630c56 0x10e4364897708ee 0xba2364c2d51166)) (q (w 0x1f4431586790696 0x11dc6e287d50fd6 0x1b2426e84db1166 0x371a016c50f005a) (w 0x38c48d852d0372 0x114c3018c7b0f22 0x8ca364c60108ee 0x4c4364423386be)))))))) (q (q (q (q (q (q (q (w 0x136c18746c99626 0x45419d86ae861f 0x20d440388610bf2 0x1b1441d433b909a) (w 0xd4c53346c58fe6 0x3af4408823306a7 0x2d5a618c62b0262 0x30c43fa87f10eca)) (q (w 0xcee098833b0d8a 0x4400d80170039 0x2c4c0ec833a8d8b 0x334c26e84db0996) (w 0xc3a19dc50f005a 0x1e4c34d87891226 0x23442408b13009e 0xcec21c86030f0e))) (q (q (w 0x544002850f19a6 0x7844c0402d805a 0x188425c430f83c6 0xebc0808ea28677) (w 0x362a26ac4d50872 0x41c5dc476585a2 0x30c61ae825e9303 0x3b1266ac4dd1011)) (q (w 0x2db2738c3ad076a 0x1712751ceb316aa 0x39c42404ebd8b52 0x213c304878711a2) (w 0x76421c850f005a 0x73454087f2805b 0x2c4c09881790372 0x11dc229850d0952)))) (q (q (q (w 0x1e4448d88b30c02 0xb2540c1d90c12 0x38c5404ec58a3a 0x33426a4a81805a) (w 0x233c1ab87f314f2 0x116441e82c91696 0x13c1da88450872 0x147458984810262)) (q (w 0x244c46888ed1502 0x18243c487870f22 0x76421c88b31076 0x3a343f540cd805a) (w 0x14340a9853089ab 0x29e610b8da09167 0x1abc10786871259 0x38c09c87d505fa))) (q (q (w 0x2c4c0988b1906ae 0x371426a4a81805a 0x3347628a8101c6 0x3a3609e81009503) (w 0x10e446884810716 0x1e1c269891308b6 0x180c63d8b130f12 0x27c43f544d38872)) (q (w 0x2a0426980cd1b8a 0xc7c12f44d39d8a 0x134c59487d89503 0x1a3c45044d3805a) (w 0x3ee07d80eb09ce 0x39b2273c3611861 0x12a40be48a19d8a 0x74618c0831653))))) (q (q (q (q (w 0x34c46e381090232 0x1b2458984dd0262 0x2284300847708a6 0x228676284d3019a) (w 0x1fd4364c4dd0d91 0x3b1474b8c7b839a 0x1d4a698c8a109a6 0x4c408981071862)) (q (w 0x114c3648b130fea 0x134c63d860108ee 0x22847628d31019a 0x134e1d08e04819b) (w 0x39e07380f50d1d 0xedc242804707ad 0x1e4450e878711a2 0x8642bc824281eb))) (q (q (w 0x36bc5728cca8433 0x2db41c043d78bfa 0x13c34786f08d93 0x116c24080ed01fe) (w 0x244c46888ed1236 0x2c4c3c487870f22 0xb421c860305c2 0x3a32378cec5019a)) (q (w 0x1204378838b099a 0x10e4301878711a2 0x1c52378cec51626 0x134c20c85cd036e) (w 0x115c1ce8df11be6 0x13c00188ed01da 0x10e422c88d10902 0xb43018b130f0e)))) (q (q (q (w 0x13244bb80051d8a 0xe06686f10872 0x196c44f835714f1 0x1e1c4bd88ed101e) (w 0x16142c185870c06 0x3366d7889e805b 0x81410b8557113d 0x3320dbc5850b06)) (q (w 0x211c2c28583101e 0x247a066c1d90006 0xb440780cd0e32 0x6dc16188d10b06) (w 0x10e42c387890baa 0x180c3c3897b0b0a 0xe00181d9108e 0x3acc57b82b515c1))) (q (q (w 0x2042066c1cd005b 0x15c20dbc1df118e 0x15ba0ecc57b096a 0x1fa220cc57115ca) (w 0xd3225ac80501e2 0xd3616488b70bf2 0x1712264c4ab1c19 0x3c43f6465b949a)) (q (w 0x15ec42c46f19012 0x11dc2558a870c32 0x1c661508ae48e2b 0x1ce448d88b3117d) (w 0x22ce3d48b569143 0x1322361c6c31045 0x34e2264c47708a6 0x35a2411c2c914b2)))))) (q (q (q (q (q (w 0x30421386110536 0xafc04a80b715ee 0x23443a28d2b0f7e 0x21d445f80891a3a) (w 0x1c6a4bbc1cd0262 0x362c180885906ae 0x5d4044875305a2 0x10e40e68e1d12ee)) (q (w 0xcc238dc51d0be6 0xc2c4bbc28d04da 0x22f462786430c7e 0x32b2589c61f09b6) (w 0x2c4c4308b578956 0x1f6445087a30f62 0x114c0c5851d0e36 0x1c6e2f980e308ee))) (q (q (w 0x3ea450c1311a59 0x13c1d789130676 0x246464b8747031a 0x187c0de852d142e) (w 0x3ee21c84dd10a2 0x6e42bd8a8710b1 0x218433e8ea316fa 0x147426e88a101f6)) (q (w 0x3a2442f871b0fea 0x3ee07181b70872 0x2c5c3d4820f17a5 0x22dc1a684b516ba) (w 0x1a1a0c6c2c901c6 0xd36175833b94fe 0x38c164818d0be6 0xb40e684c8831b)))) (q (q (q (w 0x1326431867b0be6 0x218c38dc67b1471 0x3ec0c6885f1143 0x3ee00180e3036e) (w 0x1ce43af87b1169d 0x4e445f818d8e6e 0x2d462818b5097a7 0x2402618c4d308b5)) (q (w 0x743a1872309d2 0x2c0a28128803b 0x2c5c45b4c7b819e 0x1a1c321820f0c3e) (w 0x332e41882c90642 0x2b044b687a31a76 0x34b65f088b509d2 0x25b43d18ccb1d75))) (q (q (w 0x1f2445a84e91582 0x33c63d887b0232 0xc4028d2d08a6 0x139c4b347c98872) (w 0x21ea665c3410d0e 0x97c10a831f01a2 0x139c2eb896705fa 0x295c51d81f11a72)) (q (w 0x201469687c91996 0xb2400184391062 0x17cc164834c863f 0xcee164833a869b) (w 0x32b430c857b0039 0xcec569812902ce 0x114c1a680cf18f6 0x76098831f0be6))))) (q (q (q (q (w 0x4a41b681670c2d 0x3c75687e7186a 0x17cc229801d0032 0x7c451d401d863e) (w 0xc0c0f0833b1a72 0x3b0c18f85f3003a 0x22fa00ec0fb0592 0x1c643e041298dc6)) (q (w 0x179c17e857b11be 0x388a18fc5f30606 0xd3622c89130e8e 0x1e8c58946e389b6) (w 0x1164392896d11da 0x73438a471989b6 0x218433e802d0372 0x62c264851d0e32))) (q (q (w 0x17cc408843908a6 0x23b44298e148993 0x1c5621c8ac10e4a 0x1c66430867d1471) (w 0x1c56001885f0e2a 0x4c428684dd15b5 0x195c38a8217063e 0x1fd4450800310be)) (q (w 0x3ec00e885f0992 0x15ec508401d8006 0x1964692885881f7 0x7d453b44c9957e) (w 0x1f26041887a8e2b 0x343a450c1c1192d 0x2be253bc41b075e 0xd445834ac18b4a)))) (q (q (q (w 0x2be62ce825e95b7 0x862583c1cf06f9 0x20c39142199642 0x18441234b138112) (w 0x34b63448e009997 0x1cea48ac9151091 0xfc707473b9c92 0x229a698c54b0a92)) (q (w 0x164c7224dc58cf6 0x228628788a09be3 0x582702c34b0fe9 0xeac4ec4c1b9836) (w 0x385652e83d89c1f 0x261a722c4bb09fd 0x85c18f4e498956 0x3a362da8a909d13))) (q (q (w 0x260a0ecc21703b1 0x199446f4983805e 0x3a5e10b8d8b05fa 0x3a5a751cac30729) (w 0xff41eb4e978af6 0x36221fec8a3042e 0x2a3c6874ead8af2 0x35a2687c5a5076a)) (q (w 0x35a61bb8ae1041e 0x4c4759c50f120d 0x21ea761c003116a 0x254c0e68c7505a2) (w 0x20142fc83631782 0x1fa433f850f1b46 0x3b0c001801d0872 0x2f0407b834c9783))))))) (q (q (q (q (q (q (w 0x22d426d801d0872 0x6cc477434d8006 0x27fc45d48ef984e 0x37145e0c50f13ff) (w 0x4c450a890698eb 0xb5c6f9490788ee 0x115c230818111de 0x244c4688dc511ce)) (q (w 0x14a43a387451d12 0x7426d843913fe 0x3acc287834d0cf6 0x141a6867b120e) (w 0x244c3a385288303 0x136c21c82d788b2 0x132c53287cc91cf 0x18446b488491a56))) (q (q (w 0x50435e8d1d0226 0x201c0e6850d106a 0x234448987451416 0x10e409888bf0e66) (w 0x14343f5834d003a 0x1cce0018181121e 0xed445d85c9083d 0x1694286841f9386)) (q (w 0x19ec74488a511df 0x16643138762920f 0x170432c8267050e 0x21242d184d90b8a) (w 0x1de43a287b119fe 0x143439b88d10e72 0x1d8e21c88ef114a 0x6044878733120d)))) (q (q (q (w 0x6061a680030872 0x1b8a399c50d11cd 0x22fa473c0f70872 0x243c28681310ec6) (w 0x741a6818111ce 0x2f4c45247638006 0x243c28687631d12 0x19ec0c088e70006)) (q (w 0x37520c0c01d069a 0x20121a6c92f06e2 0x24945054763819a 0x239e0dc81cd100a) (w 0x10e42878da30ec5 0x258a3b1c7e91062 0x1d8c00e4907838e 0x249600181810ec7))) (q (q (w 0x201427481bb14f5 0x249407b86e292c7 0xc45a801d0872 0x7662f981d88dc7) (w 0x28e2492c1410605 0x3aaa0c0c6e30302 0x2b841c346e395c2 0x7343714a7b839a)) (q (w 0xd9415a83848dc7 0x340a371c1cd0dc6 0xf6a1dec3bd0776 0x1202530c0e314c2) (w 0x22dc1fe83b5031a 0x6340a08cf8831b 0x14346d18805039a 0x1fa425484390cae))))) (q (q (q (q (w 0x243c22984770006 0x60400e80030c6e 0xff66d18804831b 0x243a5e9c7790b8d) (w 0x29a267cc6370a1a 0x347645f88d10e8a 0x6342878d698272 0x143c3a3852a831b)) (q (w 0xc3b14df39226 0x18a445b4763831a 0xba631582e89d57 0x20c44d881b90251) (w 0x1d8c094c1390a1e 0x6360c08003031a 0x1e720c0c1810cfa 0x2b9467f47639ce2))) (q (q (w 0x106c1148c309ce3 0x14c43a387451226 0x107a618c43919be 0x60451c441f8b4a) (w 0x337e07e88088303 0x29362e08a4d0a61 0x1ffa759c29312b1 0x114c2554ec39252)) (q (w 0x17cc762ccad08ee 0x120c0988b4e9d8f 0x3b26468897b11da 0x37342a6839b0fa5) (w 0x1f1c2ce84cb00f6 0x209444184e712b2 0xa4c1ae895d0aee 0xd2c4cd81cd0702)))) (q (q (q (w 0x3b1c07e8b7d1d86 0x6045be8cd90872 0x10e448a845899b3 0x1ebc2c88bd2922b) (w 0x24542658a030caa 0xd2c4cd81cd054e 0x24525e9c50d1d86 0x33645e98ecb89ba)) (q (w 0x10e44774bd39d8e 0xd7a5e9cbd319b3 0x3b363378ec7846a 0x11dc2298e490fd9) (w 0x7347544ecf97a6 0x3b4611a834b1d53 0x1f3c39b807b1c29 0xed428788830902))) (q (q (w 0xd2c0e68577114e 0x10e442788391012 0x19b2769c61501fa 0x1fc45b6835f0b6e) (w 0x18ac1a4834b0ffe 0x3b0c4128ea89dab 0x3b54493859d0aee 0x78c63f4ea98c2a)) (q (w 0x13cc1c0835f0032 0x31fe47f862b039a 0x13fc1af84bb16e5 0x8d429d8c7f0fe2) (w 0x185449386c711fe 0x31fe03d83d88a77 0x1cdc3db8a5d0fe6 0x140c1c2848103a2)))))) (q (q (q (q (q (w 0xd7c3368b73052e 0xd241a587f116da 0x18ac75483b50a76 0x10e423b84531da6) (w 0x3b0e2f9818101fa 0x13fc1f584bb1ac1 0x3b4e31586c711fe 0xa7414b894d0709)) (q (w 0x25365b6835f0cda 0x1c94468850f1175 0xa4c4ac84cb08b2 0x10e44cd81cd0702) (w 0x234450a88ba9dab 0x3b5e4048a0b0e4a 0x20e421c84771daa 0x3b541a58ed69dab))) (q (q (w 0x10e423b8577114e 0x15dc7694ed58c2a 0x6e42954ed788a6 0xa5c28183851db3) (w 0x2db41af866d16e6 0x244c3a38577104a 0x18ac30a8a0b09ba 0x3aa40c58ed70692)) (q (w 0x14ea754c6150872 0x253229dced30316 0x32b475283490c56 0x114c23b85510a76) (w 0x17cc7618ed51d52 0x2dca4a6cbd31d9e 0x2f4e315866d085e 0xbc417585e319b5)))) (q (q (q (w 0x3b0e477885899b7 0x185421c857719b6 0x3b3c66d88629d9f 0x15dc7614cdb8c2a) (w 0x336c767c34510c6 0x336e2f984390c2a 0x1984102835715e5 0x1ce43af87b10aba)) (q (w 0xed428e84810e6e 0x18542bb87e30b4a 0x18dc5d387d90be6 0x18bc1658aac8cc3) (w 0x1d7e61a8abd04be 0x15dc3af8ec310c5 0x10e41c083870526 0x18540b88ecf0c2a))) (q (q (w 0x19842f98439195a 0x19864a6843919b6 0x17b423b85770a75 0x245a29dc45312de) (w 0x21641c288bb0372 0x137433685b7052e 0x1fd45b6835f0a1e 0xd241a583451022)) (q (w 0x18ac2f68ba70a76 0x18dc21c86610cae 0x3f47654661929a 0x198633e86608ebf) (w 0x11dc22984ab0c2d 0x198633e866102a2 0x3a5248bc73b117d 0x253637c82310d82))))) (q (q (q (q (w 0x245a39dc73b1065 0x1b224b7c1390a3a 0xe2c26946c98fce 0x3dc03e896e89a7) (w 0x19862f9866092df 0x2ab617f8a291c85 0x1e5a579c29d05f9 0x4e439d4cdb952a)) (q (w 0x3b0e2d180ca8e77 0x22fc39c87b117d5 0x240475447398a1a 0x19f4768880101fa) (w 0x14ea480c6611056 0x240429dc85b068a 0x22c4768880109ba 0x198433e882b0e72))) (q (q (w 0x23bc44f47399d8a 0x19f421c86150aee 0x203c75449018cc2 0x2004505872512f6) (w 0x160c41584391da2 0x3aa6330867d0b0a 0x14ea762c29d0b79 0x22c409c87e51d52)) (q (w 0x198433e87391202 0x12ec3cc453b8be6 0x2db449388ff081a 0x2dcc2b28bd30b6e) (w 0x1986418823506be 0x239c0e684dd1009 0x19862fa86608e73 0x239e0e681151645)))) (q (q (q (w 0x5e2480c7a91a71 0x14a4071874515de 0x25642658915922a 0xd2c4cd83810526) (w 0x10e439c875f100a 0x198445b850d1062 0x2bbe23b84530952 0x17f45a981fd1201)) (q (w 0x2bbc42f82c917d2 0x14ec00188a30fd2 0x34bc0988b4a9203 0x2c8e41884e695df) (w 0x298248ac4391229 0x15340d7807b0736 0x16741378273171a 0x305a530c34b04aa))) (q (q (w 0x34ac2c887cb056e 0x23443bc87450b8e 0x305e15388310e6e 0x305c24181310ead) (w 0x634425837114c2 0x228c29c875f100a 0x10e439c89150996 0x33e423b84530952)) (q (w 0x1fa44808637121e 0x6ba530c53b0006 0x34ac3e5809b1302 0x2f6432987450c5a) (w 0x139c1ae82610b3a 0x1334530837d06ae 0xd2c48a84cb09b2 0x10e439c875f100a))))))))) (q (q (q (q (q (q (q (q (w 0x33e441887e9000a 0x12a431b8003121e 0x14ec23b890108a6 0x25146638ad48ebf) (w 0x1374402811515b6 0x24561a28003122a 0xdcc40284dd15dd 0x1d7c42f8915039a)) (q (w 0x24044878cf90952 0x114c00187e91146 0x14ec31b843908ee 0x151c74c854a8ebf) (w 0x25cc49782449203 0x2db42db8564922b 0x16dc2b745659d8e 0x1d7c00188a8928b))) (q (q (w 0xa5c2de475f8a76 0xb0425d8d0a92e7 0x26060e8837f09fe 0x29864bd88ed1d21) (w 0x1ce256ac1bd0a59 0x1f4a56dc4390a1a 0x195403d84cb1426 0x9541378275171a)) (q (w 0xe041c3857f1646 0x88c2a8843915b6 0x10e428787388fa7 0x22dc76383808e73) (w 0x1f4e39c88310fa6 0x1f4c509c18d1095 0x14ec3f488a90ebe 0x3b1c20689808fa7)))) (q (q (q (w 0x249c47f8785046a 0x114c1118cd9116e 0x212a473c83111ce 0x1f4c42f88e7003a) (w 0x14ec3f488a90ebe 0x343c0988b548fa7 0x2c8c1c28b8d00f6 0x239c3b688b691cf)) (q (w 0x284c42f87391062 0xd2419c834516da 0x1fa4454875f0fa6 0x243a39cc53b1062) (w 0x18dc21c873911de 0x37f239cc0030ebe 0x166c493475f852e 0x14ec4b7885e8fa7))) (q (q (w 0x4a442548e78e72 0xc39c853b11ce 0x4d40e08c308253 0x33e407b8d1d0276) (w 0x1ce429d88a910be 0x2ff2094c0030252 0xdfc1c082a70372 0x20c41a281fd09ce)) (q (w 0x3a145f481e700fa 0x284c29d81290e72 0x245a473c53b1152 0x284c03e8e850272) (w 0x14ec45488e719f2 0x4a600181290e72 0x1f4330873b1145 0x284c42f80f70872))))) (q (q (q (q (w 0x68c56f46619152 0x20c45f08b5d0eda 0x22dc3308905068a 0x14ec31b8453121e) (w 0xc094873902a2 0x97c10989448253 0x17f465e41a38bea 0x394c13785488427)) (q (w 0x18b427986528a77 0x1ce61da84608cc3 0x2be239dc5bd1519 0x13ec32648e78c5e) (w 0x239c32a49178b36 0xd7a473c33f0ca2 0x1cea4a2cc2d0b3a 0x1bc1ec473b97a6))) (q (q (w 0x26062d38e3e92df 0x2992509c1e905b5 0x13140c44a658226 0x37c2638450898b) (w 0x131e08b8d9081bf 0x219a41bc51f106d 0x128c55848678592 0x2b6e1648b529563)) (q (w 0x27423bbc4a30eed 0xda468649d1871e 0x146621f851886d3 0x35fa577c5f91c05) (w 0x17fc3bf4b238942 0x28b60f18a2c8eff 0x202a5a9c5151a55 0x3c6f4480b89d2)))) (q (q (q (w 0x4061c6810097b3 0x37c21c8c391156d 0xe341de4ab78b02 0x26062c18980877b) (w 0x3b025fec5e317fd 0x19e41744bff81de 0x27e61c689f885d3 0x2f621c5c38b096d)) (q (w 0xcb436744b783a2 0xe462c283908d9f 0xe2a450c1391141 0x1604517438b8b86) (w 0xc3c0b38a2c8b87 0x2d7c4a2430f836e 0x92c5a28e43061e 0xb242f982d50cee))) (q (q (w 0x251621c8c42861f 0x262a517c0751a05 0x2c125ecc50d1a4a 0x19dc6fd4c178956) (w 0x1dc63b885b29863 0xb2456d8a591165 0x16d463648b39062 0x1ffa636c5390aee)) (q (w 0x9842a24cbd81fa 0x340e35a8d5e99b3 0xc02685c5b91521 0x197a686c5d90bce) (w 0x179c2d1830706ae 0xeb409885710ae6 0x234447684610906 0x68a687c50d0bfa)))))) (q (q (q (q (q (w 0xd7c6d085e7059e 0xa841eb4d1d842e 0x126024820c87af 0x256a106c65b0a61) (w 0x14ca32dc10f0892 0xd8c5e94d7f8996 0x7be0f7894c9b23 0x37a6298830502b9)) (q (w 0x7046f8c50f0272 0x38fe2bb8a6e9c07 0x140c28686290fd9 0x1ed41a588829d0b) (w 0x6e40de81c30fa2 0x13e469b4e918faa 0x3a660e78af69a6f 0x30ea754c56511fd))) (q (q (w 0x1fa44258c3b80fa 0x38fc3f481c10a1e 0xe0c15b89589d97 0xc161828e229d9f) (w 0x2f8a510c07d1441 0x1f744724ed180fa 0xfc476547dd8c56 0x1fc427c872087e3)) (q (w 0x3b4e00c800f002a 0xc0a1f8c1c107e1 0xb7a76ac1e303c2 0x25364a68ed7858a) (w 0x139c10e82c3060d 0xc841a48b6d05ba 0x87412f4edb8bfa 0xd5c183859d1dbb)))) (q (q (q (w 0x178c30e862f0cba 0x17f43ea86510caa 0x3b7e7428c9c8c5f 0x13e4770c1bd0fa1) (w 0x3b6c742862f1dc7 0x18be09487df0faa 0x364427784f51b79 0x18bc3f688ff1dcb)) (q (w 0x3b6c09487df0bfa 0x3b8c3ef462f8faa 0x2bec2304ee38252 0x6cc230c8c50cbe) (w 0x3a1c32d874f043e 0x17f423b8539095a 0x1fb474281290fbe 0x18bc33c8ee31dc2))) (q (q (w 0x1a6c3ec81311dbe 0x1e1c47688d10f26 0xfc476586010c0e 0xa3441f85448c5f) (w 0x1fb449088c51d26 0x7ac2988e910cf2 0x238c16f82dd03d2 0x246c742862f0906)) (q (w 0x1e4434d88d111da 0x1f9430387930f0e 0xfc400287d90fae 0x7ac37c43f19d96) (w 0x1a6c368894c8c5f 0x25409081ae8cb7 0xe0475983868df3 0x85c74b831e929b))))) (q (q (q (q (w 0x76403187c0863f 0x13d43cc41d98af6 0x365c1204afb89de 0x3ace149825e9b2f) (w 0x2482712c5391c49 0x15cc46888ed0b46 0x1e7429883ad0e8a 0x1ad44a44ecb8a1a)) (q (w 0x85c2fe8e2c9dbf 0x1ac2770c5391c5b 0x19f407d4e159c2a 0x193c13d823e9dc7) (w 0xbf42f1836f09ce 0x3b9e4d882171b16 0x11dc1748ecb116d 0x3ba67718831042e))) (q (q (w 0x74c48a80811dc1 0x26c4774834b0672 0x11dc7718831042e 0xce4765890e8673) (w 0x7042bc82170c6e 0x1b1219cc3f10272 0x3272770c4ef09ea 0x132c7114ee98a1a)) (q (w 0x14e40fd8a9c9c47 0x15cc46f8a829dd7 0x231432c83570b46 0x17f42868d0f0b96) (w 0x365a2b9c8ed11a2 0xb7c3e081e70856 0x85c16185e711be 0x2a0c5908e2c9507)))) (q (q (q (w 0x1f02541c5fd0bce 0x387a3e0c399072a 0xca44c243d787ae 0x3b6c77343298646) (w 0x1ad434d815d0262 0x26c40dc86070f26 0x2a0c57f815e9a1f 0x91435a869b00d2)) (q (w 0x181c33c834d0f26 0xd3610b85fd1a1e 0x17f4516856505d1 0x218c2b98b4c85d3) (w 0xba410b8477069a 0x11dc2fe8a2d0af2 0xc1a19cc33907e2 0xb1416e434d859e))) (q (q (w 0x15d42f38da0945b 0x23141d685a306ae 0x23b424184871242 0x2d34541c5fd11a2) (w 0x1fb410b851d15ff 0x1182687c47705d2 0x180c3c388d111da 0xc0c1ab85e70a3a)) (q (w 0x1fb4687813105fa 0x85c2fe847705d2 0x1fa2174c3f10672 0xfc419c82e91dc6) (w 0xce6087875285d3 0x248a1f8c50d1a4d 0x36bc70f83ad0b46 0x5c00d83929247))))))) (q (q (q (q (q (q (w 0x343e1d483a507e6 0x1202693c1391505 0xbf21c6c38d071e 0x343c23a438f80c6) (w 0x342e68585709b2f 0x120c21b8e5108e5 0x38b6256895a9c3f 0xd2c27c86510bc2)) (q (w 0x399e3428e669db7 0x21240a984cb1c3d 0x143446880e3193a 0x85c6934e1f8fe6) (w 0x3b3e2738ece9a4f 0x1a9c4468edb1009 0x3bc071812908ee 0x143469346a785d2))) (q (q (w 0x1e1c0778e1f1a4f 0x181c3c8891b143a 0xe6c0ac83da9c3f 0x38c2568475193a) (w 0x181c3c88a1d08ee 0x387e70f84f90a1a 0x1a041fb86fd0745 0x290442483b71cd6)) (q (w 0x246c50e80e501e6 0x349c42086070f22 0x181c3c38e1f10ca 0x24f2693c2e90252) (w 0x85c0e081391506 0x120c21b8e2c9c3f 0x2344094888d08ee 0xf6c25686469c5b)))) (q (q (q (w 0x38b4384864780fa 0x13e470f884b0272 0x349c446880519f2 0x4a423b80ef0d4e) (w 0x2bfa353c2e901c6 0x1c2628e82170272 0x217c28781c51939 0x28743234aff8d4e)) (q (w 0x1c2441d86070f22 0x11dc57f87f509f2 0x4a442a82e901c6 0x2df2353c6a710be) (w 0x1a9a18fc57b063e 0x17bc5ab46a79c7e 0x1da429b8a048e13 0x1a1434784830a66))) (q (q (w 0x342407a815502b2 0x11d421b839b07b6 0x38c23b84ad12b6 0x234427c80e501e6) (w 0x1e4448d8a1d0f0e 0x2024303878f0ef2 0x1a9c2a888b71102 0x3aa2502c2e901de)) (q (w 0x246c71180ef0fe2 0x3bc40286070f22 0x28161748a0519fa 0x246c57fc1c10d39) (w 0x22345abc6070f22 0x213a502c129140a 0x1ad40b0807d1b5e 0x14c43ce8751075a))))) (q (q (q (q (w 0x70409c8477142a 0x30e40b04cf98d4e 0x7042878c3980fa 0x33f43f98d098272) (w 0x349e33b80fb01de 0x387e1f083e50a45 0x28141748d2719f1 0x281423b870899f3)) (q (w 0x13d4750470999f2 0x70464e885e940b 0x281267cc7090a1e 0x2ecc41d4a0589de) (w 0x1d4435a867701f6 0x70409c88630a62 0x1c2467c86a70a1e 0x145c21f84828d4f))) (q (q (w 0x1a0435281028e13 0x165c73d4103800a 0x289474a85c70b8a 0x1a2409f883e8b2f) (w 0x31401081028d03 0x10dc1cd8b1107b6 0x204c2378475076e 0x246c42484cb0322)) (q (w 0x12b43048791143a 0x1f7c0718477193a 0xba43f6850d0fd2 0x31671f86a70252) (w 0x1f5433c8ee51d51 0x4a43ef80c50bea 0x5043b242e98d4e 0x15d421980668d4b)))) (q (q (q (w 0xac41174067878a 0x10fc41f8596878b 0x2243e446a78906 0x1f2627387568ecb) (w 0x186a67cc5f91b21 0x3b1c5e947db8fb6 0x2ba458084869a4f 0x176c2f482fe9603)) (q (w 0x26c650f89b09c5b 0x20ea50fc0790f95 0x49c2394e7b9bf6 0x6c0088017072e) (w 0x3b6e2cd8d0f07e6 0x1fb270ace1502c5 0x1e9c1ec4ee59192 0x1f6e25387da8f4f))) (q (q (w 0x49a773c11d05d5 0x129c4a14eed819e 0x186e253861a9ddf 0x57a1f9c3f3072d) (w 0x7143f14ef181c6 0x13842994ef38ffe 0x3bde0de88089deb 0x8aa3f8c1bd0fe1)) (q (w 0x140c56a40498092 0x38161a28e049df3 0x182c3c8891b1af9 0x3bee0de87f29afb) (w 0x1e3c3bc8e271c51 0x38a647285910c16 0x38a6714834b1ded 0x13e40de8cf91dc1)))))) (q (q (q (q (q (w 0x38a427c8ef71dc3 0x6f46be4e299bae 0x33f447f87f30996 0x3b843284efd909e) (w 0x19442658d7d0c56 0x171a6bece290c56 0x16747678ee1967e 0x3b3e41c86550b22)) (q (w 0x6e476784f91ded 0x375c303878f0ef2 0x35f67148efd1afa 0x38a615b81d10709) (w 0x7044bc87d109ce 0x2db41a4834b037a 0x35f4774834b0fe2 0x2afc2e58ec88fe3))) (q (q (w 0x270c2e5841e9d93 0x270e7748d7c883f 0x253444184f912f1 0x6f47694ecf8372) (w 0x1e1c4768ecf1406 0x6e428681290c0e 0x1fc64e18d7d0fe2 0x11ca4e1cc351021)) (q (w 0x4f43404a03823a 0x1bb42764681907e 0x1bb6270852889db 0x22c2038c0711291) (w 0x30741744beb97d6 0x1d41d14c35908a 0x1b926bec3d907a2 0xed474f85b30492)))) (q (q (q (w 0x1b5c37e87691afa 0x92657585830da6 0x9222d9c6791161 0x1de43c88a1d1a7a) (w 0x375a124c60b0f1e 0x6cc24146d3837a 0x23b4468843f12fa 0x213c23b8a710f0e)) (q (w 0x23126bec7f10cf2 0x2e061a5884f1702 0x2e04241813102e9 0x171c1ed82a700d2) (w 0x35f427683fb07ee 0x106c36987f3022e 0x19e44278a711092 0x4a423b8637108e))) (q (q (w 0x23446eb81b90fe2 0x246c50e878711da 0x182c3c787790f22 0x24da369c151000a) (w 0x120440985d305ba 0x64c0c88249075e 0x1e4c34d86ed09a2 0x14a4265878711a2)) (q (w 0x1bb630587911236 0x3a7c03a883f0ed5 0x9241cd83fb07b6 0x10dc21f847d08e6) (w 0x1de450e878711a2 0x204c1da83af0f1e 0x1e4448d85290996 0x26c3e442498c16))))) (q (q (q (q (w 0x4c445388091072 0x164457182308ed7 0x1f3c770807b166e 0x924241876b167e) (w 0x204c1da88a70a72 0x20241a58117035e 0x6e409486370dda 0x1e1c46887930da2)) (q (w 0x143c78779143a 0x246c29484cb02a2 0x1a9a124c60b0f22 0xf4403a847d175a) (w 0x10fc27683f707b6 0x14e42bf447d800a 0x16440f3854d0a9e 0x2cdc2e382310736))) (q (q (w 0x165a118c2b100f6 0xf6c03a8bad0d02 0x106c00284ed07ee 0x19e45f5891b0a52) (w 0x28743c7877902a2 0x18dc09488ed0f22 0x153e305878711a2 0x120c2a781b312f9)) (q (w 0x92420d81bd08fa 0x4a431b8beb0a52 0x1e1c47688d11bae 0x1de43c8891b143a) (w 0x1b4c0a8860b0f1e 0x19e450a87f10cf2 0x1fca124c7f108ee 0x29c40e28157186a)))) (q (q (q (w 0x1e1c46884770fae 0x153e3c8891b143a 0x191c453812305d1 0x11dc3f6880902ae) (w 0x132c50e878711a2 0x1a9e3c8891b0a52 0x10dc23e8e5108d9 0x14fc69f447d8996)) (q (w 0x176c2f084750ada 0x2d645cf81230b46 0x1f8c1a5853905d2 0x48c69a46d38fa2) (w 0x1bb63ff857f1d0e 0xd5c37686af05d1 0x11b427685db12fa 0x39ac323839b07ee))) (q (q (w 0x120c1d681310da6 0x106c20f847d0902 0x2fac29484cb0d4e 0x23b446881290c6e) (w 0x1e4448d8a1d0f0e 0x19e42a7878f0ef2 0x11dc30084ad0fe2 0x11fc778864688fb)) (q (w 0x202403e8a4109f2 0x6f423e850d0fda 0x1fc433c87110a9e 0x28743c986b51bae) (w 0x1804124860b0f22 0xd6c32f424988ee 0x107c49187fe88fb 0x139a23fcc611012)))))))) (q (q (q (q (q (q (q (w 0xafc04d837d104a 0x6e40e18daf0f8e 0xeb41da834b035e 0x132c23f81171026) (w 0x32740dc88ed0a52 0x23443c8891b13ba 0x11fe124860b0f0e 0x254c11e81f509cd)) (q (w 0xf4401283a28a9f 0x1384575464787b2 0x11fe287847e8d4f 0x1704369c3fb09d9) (w 0x3cc072868e8ddb 0x1fc62dd82a48ed7 0x1e4448d86ed0a65 0x1db2376c78f0ef2))) (q (q (w 0x248e74287d51cda 0x1f8c538c8ed1d91 0xb5430480c50f0e 0x11fc49187ed1d0a) (w 0x9244f887d8818b 0x2c42062c0c508fe 0x2d5c0624249886e 0x11fe17487e2818b)) (q (w 0x107a491c3571321 0x24dc3f649918a3a 0x2b8e0778bec93e3 0x2cfe1da87f91c9d) (w 0x180c3c3851d14e1 0x4e40dd81609703 0x307e60f8786973f 0x2e7a0ddc1bb1da1)))) (q (q (q (w 0x1f430587930d6a 0xea44b58726986b 0x23444bd8b3e92d7 0x1b40398745167f) (w 0x35f61da89cb0a62 0x323a36ec68b0db9 0x16f2647c17f198e 0x1de45d84e4f8856)) (q (w 0x182c736c78f1ca3 0x15ec74b8b7c9d0b 0xbf43328a109d2f 0x19ec494466591be) (w 0x7045f64a119162 0x38c75f88009d93 0x1f9438e8727023e 0x4c40a4814b029a))) (q (q (w 0x3a144544ecf8592 0x284644f8a111d0b 0x1812769ce3505f9 0x122c4bf4ee18f16) (w 0x39403e86c292ff 0x155c5f681610772 0x2004690885b0aaa 0x132c26d84e31112)) (q (w 0x1ad446b897b1d3a 0x181c3c987890f0e 0x160c1268629115a 0x122c09888710b0a) (w 0x1c7400f81c1091e 0x216a126c14b029a 0x934508448b9d9e 0xbf2126c8951162))))) (q (q (q (q (w 0x1e1c4bd836315e2 0x1b0e2c285830c0e 0x329c67c8ec505f9 0x16ce45885b306c6) (w 0x284412686c31161 0xeb41028cb2849b 0x1e1c4bd85550aae 0x17fc2c285830c0e)) (q (w 0x256c2658e9c8d87 0x20044448e87088a 0x57469180e301ee 0x1e4c3c486b511ae) (w 0x4c424586070382 0x1b0c0a5814d0e3a 0x9365088895049a 0x16ca245c4a1130d))) (q (q (w 0x1ac22d9c15f0262 0x16ce2ff85b31ca2 0x1b0e45684db0ee9 0x1c6c423807d0b66) (w 0x1604245888901ee 0x154445885830b0e 0x222435488008b67 0x14cc26584db09c6)) (q (w 0x22b45d8877d1236 0x1aa644a81c10496 0x161c2c086770d85 0x33bc45646c38b06) (w 0x1df641584cb09b6 0x1df63be8a0f1785 0x2d7c51d85411859 0x1df4456487196fa)))) (q (q (q (w 0x128444486c310e2 0x16cc42d81c10d52 0x2254415824d1152 0x3b42126ca111162) (w 0x9343f245b38382 0x3a14252824a849b 0x1d6474e424b9162 0xeb410284db0abe)) (q (w 0x2ac424b877f1112 0x22b40a485850b06 0x20040e68b028abf 0x216c6ac8aaf0e3a) (w 0x2fe417e8ddf05a2 0x157c28183631156 0x22b40a485ff0b0e 0x22246bd88008abf))) (q (q (w 0x1aa626584db09c6 0x136c301878b1d39 0x128c25288891152 0x93412588ad0abe) (w 0x92e44a88b11422 0x195c28a88fd17d5 0xd5c281865e849b 0x33c22afc2fd0efe)) (q (w 0x159c1e546c3894a 0x126424d8d590852 0x17fc18085e91266 0x227a3acc4a50292) (w 0x160c2c28b6b160a 0x1d641ab8205094a 0x227c56385588efb 0x125c1d689330ace)))))) (q (q (q (q (q (w 0x160c2c3877d0a06 0x81425281490b0a 0x18fa2acc75906ae 0x157c3d588d70d52) (w 0x129436188ad0ab2 0x5242c185870b02 0x156412688a88ab3 0x157e1e5849e8ab3)) (q (w 0xb240a58a570e39 0x11b2354c14d068a 0x53438e47599a1e 0x14545f5477d8296) (w 0x15f4718477f8cae 0x26f45a38303160a 0x1e2e16485ff0942 0x26b451d81fd1a71))) (q (q (w 0xb242ff882b168e 0x3842354c8950d52 0x222426584450752 0x70428a8da911ba) (w 0x1df62c385810efa 0x38c47684db0da9 0x1e2c411877f1112 0x345a36ac5ff0b02)) (q (w 0x1df436a88a9150a 0x17fc2c186a9115a 0x92a354c7e5112a 0x704605424d849a) (w 0x4c42818d1b0996 0xf5424d84950e3a 0x17fc22284a115ae 0x1df607b8c3a8dab)))) (q (q (q (w 0x14540e0885b108e 0x211c03e86d51112 0x242c44f46d59152 0x36a44568ee30eff) (w 0x17a424d84a11112 0x1e2e2ff85870b02 0xd5c1028b6b113d 0x1e2c18083031b16)) (q (w 0x7042ff85850b06 0x15ec3bf45858a2a 0x3dc6f4477f8b0e 0x4c43bf89bd1112) (w 0x1b540e085150b0a 0x11622c2c8a910b6 0x2a4c42346d59366 0xf5c24982fc8eff))) (q (q (w 0x24cc485889f042e 0x1dfc32b85870afa 0x16140e08515075a 0x3dc0ae43d79152) (w 0x1aa412683d68b0b 0x225412585590fca 0x138c1968a168497 0xf5e29a8548849b)) (q (w 0x156612286110709 0xf622c3c29915d9 0x1ad450e8161186e 0x1a3a354c7930f22) (w 0x1dfe1ef8133026e 0x97a3c5cbff0ff5 0x215a415c4e717e6 0x1f7a46ec8550252))))) (q (q (q (q (w 0x4a406288dd0f16 0x31409487208f17 0x256e03c8be291fb 0x283e2a482791ca5) (w 0x178c4ac8a2905fd 0x3b72508c65106fe 0x2a1629c857503c2 0x297a03bc0771c6d)) (q (w 0x4a46b94a5f8bfe 0x23c0bf4a93981a 0x2b1e03e8c08955f 0x2bb628885ab0cbd) (w 0x19d4578c4250869 0xf3624983cc96bf 0x2f0e2da83c11b49 0x2f8e0b0802102b9))) (q (q (w 0x2fce18182cf125d 0x11d423884bd0a01 0x95412d82c0897b 0x284e1958a129813) (w 0x2a72605c5e91a91 0x318a616c201165a 0x2cb4178854d0996 0x25ae10083a912d6)) (q (w 0x1134168814b01c1 0xe541cb849481c3 0x1b6c3b38598965b 0x1d9e1b987548b33) (w 0xc0c5bd8c6f046e 0x208c2f982c90292 0x17cc4428c830292 0x2b6c3904c3782a2)))) (q (q (q (w 0xb2464988230282 0x1d9c1814c638be6 0x45411b8c7b16d2 0xb242f9894318c6) (w 0x23441da8b008ecf 0xd7c0b38a589603 0x318e16482ff0606 0x2d8263dc6571355)) (q (w 0x158c11b8a5906be 0x2d86164821f043a 0x14a427188cf0ff5 0x143c1648b010e8a) (w 0x21c44478b61110e 0x20746318c7b16fa 0x2c063b38c370be6 0x30dc4488991110d))) (q (q (w 0x2c243434b019602 0x207452c82eb09ce 0x2c262f98b010592 0x2c240b38b3d046d) (w 0x17cc16487671602 0x1d1447683f08ecf 0xfc60de850f0a62 0xd5c1f888ab1121)) (q (w 0x54464185f30602 0x87c26387fb160a 0x152a1f8c5f30606 0xf42f38b018aee) (w 0x1d9c0c5812d007e 0xb7a584c3f105a2 0x320c0f385730dc2 0x87c2bb8b051a62))))))) (q (q (q (w 0x54458487fb098e 0xb0c071876710aa 0x34c22b9c3f10bce 0x199410f8721007a) (w 0x22441f882d10bce 0x158c33646658ae6 0x18446c285e305e6 0x15cc4488b050cca)) (q (w 0x2c121f8c5f307e2 0x18521f8c3f102ce 0x2bf22b9c5f31356 0x9c412f8a1b062e) (w 0xd8c38283850702 0x15ce2bb8572862f 0x3b2c1be821d0581 0xe40e184e71b12))) (q (q (w 0x29940d787c3013e 0x10fc5124665903a 0x234420d8483107e 0x212446d87450b26) (w 0x342c46f46e18c3e 0x2b8410e82ff0bce 0x1b84265866506da 0x5ac0b68ca10ff6)) (q (w 0x222443289330c2a 0x4c41f885f3103a 0x195c0a48a15110a 0x504390801f0ae6) (w 0x15dc537888f028a 0x332c76710aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,548888),(3,14966267936),(4,207994783005536658841307095046),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,761166616981053492),(22,1153014424212340893),(36,732949363068038787095003955209),(51,609136323133350497794323972231),(56,10330415394599735599109),(59,1261030437330010129),(73,9887945740058838016004),(98,139102516093015),(101,1121527164670107874),(102,1153014424212316313),(111,117661972979867),(112,118207835963539),(115,15089819494548301324294),(122,1697904893777969159),(125,140754200354985),(128,32039855025580842439712786),(129,25388475337673277540712452),(130,1612345298024325127),(148,16979255381),(149,954862087519273109),(151,117110136447129),(171,106398091176271093642747929),(173,2582688299252784988168),(192,1121489223062052949),(194,262466865186185465618499870747),(198,1116985623434682453),(199,10805518423),(204,3394345040695296950284),(209,631419546256495266526410383522),(219,10939957300),(221,544958096846561300),(234,15386372553602887204914),(235,27381252195),(236,9187519004480455909527),(237,16913375373),(238,1121518367436087446),(246,6247145584145743035067464222392326),(247,56830500675521953608086827419430060040),(257,810742502202318980),(261,32038674249289998237229062),(262,60479448154144),(264,1135024764311281750),(265,1071984270166507670),(268,74357498236005665555644551),(272,1035923583082487942),(276,186922681524277),(280,111233277801860077956964369),(281,1148512474322190486),(282,17114833069),(283,815235655193903188),(285,7969961801733610061959),(292,950326048137601046),(293,876630),(294,4612235509262530641949),(295,17114800360),(296,37480611392548597035008028),(299,119989023840511190087385094),(302,98967322140813),(303,102266259734690),(323,1720444882952527919),(333,13825794191),(340,14610298719827592028177),(342,1387177408666705956),(361,9408947487359112798355),(363,423388948212629524),(368,66526158282805),(372,1139537711398584407),(381,11745435798),(382,12752044182),(386,154487558430745),(391,77078356174456672335863976),(393,126035017979635242799374362),(395,9445881511752878014624),(396,66498963579883003948712076),(399,136904701190294),(404,14905446626656480772125),(408,32038784983802034472189980),(409,8707881124070914588813),(412,64381941429492603098791988),(413,1107989424330055842),(415,1139514621251829917),(422,1107989974488498326),(423,1148555360644874430),(425,1139548159443574941),(431,140200551743650),(436,12819275953),(452,80273342496835),(453,15054200538293124767792),(454,188022797295683),(455,109414159007879),(456,445905846972022855),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459212463857246212),(469,116561924366468),(478,262474421489161483201370275844),(479,12027736550504854511622),(482,1333088032240312328),(484,4686022493256701829161),(485,126457663250566),(486,1035947224662728838),(489,990910679572709509),(490,972895731307823239),(491,129757942677603),(495,15053020595190753755202),(497,923326993851793540),(499,202314233544749),(500,932334193106534532),(502,972894628037730454),(503,986377388634980484),(504,9187518996779780710484),(505,65894242622850078675615876),(508,14020088496555383365692),(510,74959156740741644247777333),(511,127558517137614),(524,76775866388575340004229286),(525,227057674674255),(526,633902378470293669816945049762),(527,69825901346903),(545,139654017433791),(551,9224371956933029240979),(552,981902380739747986),(560,63477573991950504935607605853692813374),(562,8296352310013454361379438493581316),(574,1720444884026638383),(575,9334863232799689334808),(580,118209446748295),(581,140204444410069),(587,999917878962077846),(590,3121521),(602,9150287705672744869909),(603,6862968002277859770501),(604,126035018123768025208995866),(606,76170296588540364503351444),(610,122608030015634),(611,707149264137011284),(612,115461603062463553644249140),(617,32039855016569794759639046),(618,684628515542695960),(627,12819202210),(630,2515281262251981731506388558430236),(652,188022595969049),(667,15053034108739421585474),(669,8707908162161353302184),(674,1783483730447679532),(679,53198971810227206369640583),(684,616559730800388944996412424328),(687,609136020754357694537386868870),(688,131407277514886),(690,1148557008704086178),(692,127558517104804),(697,1121523315036373076),(706,10330559516384881221654),(707,140749233774752),(708,115465033918169381509677135),(709,2535563671855190644037171483623468),(710,23624130654),(711,66526762410013),(715,8032745365302281415640391833042985),(716,37480722275684918933962796),(720,138554371571884),(728,314470321470415540720478142508),(729,66523205148692),(734,131407076245678),(735,139654017433774),(737,6896328783197754171519024765239302),(746,1878068121400131634),(774,972895730300928153),(775,609136020754362200883243270294),(777,140754200355032),(781,1153058409375506585),(788,17114833118),(791,732949363068061302342146899973),(794,1144052860663316666),(796,17114833134),(803,1477358804298989638),(813,8782545832499065733899672862392326),(816,1139540462795194525),(817,11990861078954968186946),(818,9187518996779780726868),(819,9187514495383337353363),(821,623987674226953477861527462021),(824,1153061708313116862),(825,1720444885033214014),(832,14648255077280830210052),(833,153933305774088),(834,1769950938648330244),(835,103915996954786),(836,1787965337157812228),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,959366236768223379),(841,15385147558008749203476),(842,22079856665),(843,102767992528886346759684116),(844,62870636653085369849487502),(845,3547445),(846,23623032864),(848,3547409),(849,124826092160020613624643610),(850,127004935659667),(851,911161349673150516294876413981),(852,933481146750405785065978273800),(855,135252682383510),(857,3514649),(858,3547417),(859,136905774579798),(860,3547421),(862,9297848146915528573052),(864,3252519),(865,139104932782233),(866,981897982155915292),(867,1148557009912176828),(868,9445872511697697489056),(869,720660062951104521),(870,3481897),(871,1878069769794920477),(872,3547433),(873,2515288693821337065024921461604380),(874,102770058275970783923052564),(875,14499618272979467206722),(876,7674552683927042113669),(877,1842030525603495980),(878,1373656164356964396),(881,9445881476563875373209),(882,37480722203628425615786028),(885,855787294636114065),(886,62642384592533861815520203847609090076),(887,14942340130748496445506),(888,9371648634557662142485),(889,23624146976),(890,123314344715807602564980802),(891,999898081779482676),(892,66498779238544706290983045),(893,3187015),(895,3252549),(897,3252551),(898,140754603008175),(899,1472713363241877508),(900,1540300897656692758),(902,59378191638545),(903,7600851279873414643848),(904,991299),(906,1139538264241578153),(907,9445881505702007373986),(908,1121495274604167220),(909,17114800297),(910,80273342496875),(911,756685010740740136),(912,954843394345042004),(913,1134987379439861884),(915,99517748904069),(916,9482599322675955548296),(918,4612100396326377136148),(920,1661854653530554376),(921,572025877991956500),(922,972895731307806868),(924,1540300898461999186),(925,77380661434359820144066734),(926,1143994578694602878),(927,963850593599782998),(928,139652943814862),(929,1035908187637710950),(934,562996686222671901),(935,684627416702812184),(937,810728206269186100),(938,972869339471618183),(939,127006345101462),(940,8117549295912521187534),(942,3449191),(943,127558852419759),(945,76773025112531102356209686),(946,9150346253019401756792),(947,1121512867595755604),(949,15089733919008555704326),(950,140204712411296),(952,311994441502579288907440308268),(954,563017031013466204),(955,968391028141875336),(956,3481969),(957,14429741209),(958,3468370720965532057625),(959,262470492037476332790977060868),(960,1860053722890649650),(961,9298280533713791295624),(962,1148557005348421792),(965,76472454107822548023451735),(966,9408970012502665863330),(970,51177427936563469212387987540404125700),(971,51177427936563469212387987541813526534),(972,1117012568181407864),(974,423386198426517526),(975,887298197302730884),(979,315269567779880968),(980,1116976830361927800),(988,15053020596840490975298),(989,1044962122311188646),(992,70126220694607953212260484),(996,127005137059990),(1001,1153061709319610556),(1005,1153058408100176025),(1006,1153061709319733421),(1011,16510337187),(1015,117110136447123),(1016,77076658808259823610937486),(1019,1540278906014343187),(1020,1540287703248216083),(1025,945862663279975253389777682526),(1029,4612068857384486019092),(1031,1612349146651181143),(1033,113949376025419322718085190),(1034,1148515773058400406),(1035,196821105041475),(1036,7859069664260307075112),(1037,1148557008368713906),(1039,544989986912116756),(1041,135252078149780),(1043,1044928033289609351),(1044,9371914347487110922366),(1045,74357461139829146827112598),(1046,1035926876180766772),(1047,8120926240),(1049,1540287703248683030),(1051,1148538315932745878),(1060,193522570068055),(1065,1035926878865449012),(1070,1711436585125773371),(1075,117110136447109),(1077,89471283784231328468238340),(1079,756688860172288040),(1080,9445881522749202407586),(1081,7969808679346279424133),(1082,810732055700734004),(1083,486411302160506897),(1085,1116972980930379896),(1087,1153061704151982240),(1089,1153024869572804753),(1093,911162256884069097326898675778),(1099,1261055727171215380),(1104,50583374020633),(1109,17114218646),(1111,12147990676),(1113,9408956469815530389624),(1117,1540287703718486098),(1118,1720444885033271358),(1119,1540282755446382614),(1120,6383316631413488566420),(1121,114860497212369227316109380),(1122,1720444882952806462),(1123,12148048020),(1124,56630687637529),(1125,188022327394326),(1126,11363577188362316300313),(1127,99517748977817),(1128,3383639),(1129,32040297616812779986280454),(1130,1481735960290443286),(1131,3416445),(1132,3121505),(1133,563017030879133788),(1134,1139528367697461300),(1135,1071984270166614182),(1136,1720444885033345086),(1137,1540282755446104086),(1138,1153061709319864540),(1139,9445872497402972487837),(1140,9408839395470833500310),(1141,572025879535607895),(1142,3383679),(1143,69825901289554),(1144,11363464594523139842073),(1145,188022327394329),(1146,1148557009912430812),(1147,71334740735372763992096820),(1148,5172633493308538060473234124062742),(1149,3137913),(1150,9334710100518767632471),(1151,140204712886460),(1152,76473118397796776538341508),(1153,141303955308668),(1154,140204712886453),(1155,391859900382421009),(1156,115465034386579482186080343),(1157,572024229798330400),(1158,7969754636150751002757),(1159,141295700902008),(1160,572024230133948510),(1161,3416405),(1162,1044937379474096264),(1163,1153060609606656157),(1164,3468402264857373098016),(1165,3514721),(1166,235851553144864),(1167,801732003204415590),(1168,115465033918161135642271766),(1169,13024261573393068515350),(1170,1107983376009339027),(1171,1153061709319864508),(1172,17181909223),(1173,689132662241525788),(1174,135802303979668),(1175,102266461036706),(1176,1148557009912316094),(1177,16712007896),(1178,9150274193224595308596),(1179,9371635122109512581172),(1180,8120745992),(1181,2891897),(1182,27649622048),(1183,262470492037476332793191841836),(1184,1107983376210641031),(1185,17181909208),(1186,3468402264857574113300),(1187,117110606307475),(1188,10330415389651463372805),(1189,3088693),(1190,9445872497403912011936),(1191,990910129817165977),(1192,140200484683926),(1193,104464947290247),(1194,135252682129555),(1195,140754602655904),(1196,77380587498732848208527522),(1197,544953148775759889),(1198,105015844151461),(1199,3416373),(1200,3136315820688974168093),(1201,5030423856781230768170588828778516),(1202,14351958738799039660036),(1203,104465350074518),(1204,414377899525931028),(1205,14020484862255624659069),(1206,3514709),(1207,180324604911623),(1208,1134990675222896664),(1209,131407076245681),(1210,3449209),(1211,274855635860932423614562992156),(1212,10470162465),(1213,3383655),(1214,210015244476478),(1215,119311441748134),(1216,33551491928950896100589612),(1217,126033652911562739270451205),(1218,1819512527466643500),(1219,17114800344),(1220,69827176488985),(1221,572017632124321840),(1222,572013783833624624),(1223,115465033918152339079282710),(1224,8523669591),(1225,972877035851686024),(1226,118209446723734),(1227,8597155632980245651604),(1228,1143998428126150782),(1229,1153060604640207001),(1230,563017031751532604),(1231,37783433282875301464145940),(1232,1711436586065297437),(1233,972894631594500229),(1234,77682819070750989487849650),(1235,103365838430368),(1236,38388006850642804537008153),(1237,1157562007659987028),(1238,1139514621721690274),(1239,7969714102104837128325),(1240,77380587485214901963866265),(1241,1387154318989631508),(1242,235853767737431),(1243,631419243840446821342454792354),(1244,22884679688),(1245,22013321286),(1246,136904768676053),(1247,15385134050510213890067),(1248,3449175),(1249,12617801780),(1250,3449161),(1251,51683221078024),(1252,23690002440),(1253,51681744388104),(1254,9445881522749001547998),(1255,1711436586065240109),(1256,32039670540121858879045636),(1257,2150190453584585897409895756611588),(1258,12147990681),(1259,262470492258846274375257702404),(1260,1135034664614461636),(1261,9298226493818341236872),(1262,8120942621),(1263,959382182505381981),(1264,68727664787533),(1265,1878069772278267964),(1266,1589839396126556220),(1267,563017029805113376),(1268,9298203972522273767557),(1269,23623360537),(1270,1139538264241840292),(1271,12148162733),(1272,9371617095063800545304),(1273,4686022485559986339872),(1274,27918041120),(1275,1126026915603955899),(1276,17614360255194815450199064448174727207),(1277,25703465052),(1278,27649622108),(1279,463922444840394834),(1280,1333091880732508185),(1281,8117526774614708363417),(1282,9335047913926496256052),(1283,1711437685778645084),(1284,9335160511064878760114),(1285,1531270608053510173),(1286,1387199398496583700),(1287,8707908162161353228429),(1288,77380587615844031578734754),(1289,11363757328498919055401),(1290,17047404639),(1291,4612235509265148117024),(1292,1153058409375523029),(1293,1148555905367113890),(1294,3514697),(1295,1116971880478351369),(1296,1589793210597842964),(1297,810733700538114069),(1298,14610298737421724516418),(1299,114860497212360430753120276),(1300,140750106255527),(1301,13909259409475521249300),(1302,1387141674538803220),(1303,2150158270771006118232479840149510),(1304,193522570068000),(1305,1261090910939324436),(1306,14020088513049064480837),(1307,9076770979996204851223),(1308,17181909161),(1309,12617949348),(1310,10330415389651463487507),(1311,7674638247921580048417),(1312,180324604911641),(1313,23623073817),(1314,12617949357),(1315,135255165288598),(1316,140754200223957),(1317,1612349146651058246),(1318,60480388055072),(1319,59379802308640),(1320,50582232760328),(1321,23690002500),(1322,15384967400829044949012),(1323,103366241173637),(1324,99517749108884),(1325,24696447015),(1326,3481929),(1327,972895731106496665),(1328,1860056472005361702),(1329,762637562979131893020652642354),(1330,66497856775238581711151237),(1331,1139548159443697837),(1332,23623090201),(1333,62267206774456981073789064),(1334,92368640614409),(1335,139104932921575),(1336,1860056472005361751),(1337,18858344480),(1338,414348759582015496),(1339,69824827482120),(1340,127006345150633),(1341,9445525694942092173465),(1342,1531270608053706820),(1343,135251877028009),(1344,619027450555899340452879679642),(1345,124830114018639879542071318),(1346,9076870067983295660204),(1347,69825901289504),(1348,153933305790472),(1349,4685887373722203504672),(1350,9445881522749001547966),(1351,15237506057473788264470),(1352,117661570228358),(1353,9335034403677772824780),(1354,11363433064927097757716),(1355,1720444882952806479),(1356,1126035161941188755),(1357,1589852584225742856),(1358,1044959372659425413),(1359,15790975927630359339028),(1360,1121531562716471449),(1361,9445588749185166082193),(1362,62266173671216612128178312),(1363,23018913800),(1364,136904768675993),(1365,12544348967910376710164),(1366,77380329289352912798367912),(1367,534840877759355328885328756868),(1368,122060220833945),(1369,572025877991956550),(1370,7047444454062500708488),(1371,37782953658532082238308398),(1372,9445881487009235861649),(1373,193522435866701),(1374,1153060604975915181),(1375,1720444884832018526),(1376,1612358493842235462),(1377,135253286338695),(1378,572025879535534128),(1379,1589793210597842966),(1380,136904701427878),(1381,117657945956485),(1382,66497856833787026402869393),(1383,37480722203628425615786033),(1384,9445809430515112214672),(1385,12617949317),(1386,193520355475485),(1387,118761685827731),(1388,1117010915222388856),(1389,12147957893),(1390,103915996954748),(1391,9150431836805820104824),(1392,103915527094429),(1393,4464350774212094533654),(1394,139654017376430),(1395,66497856833789775383339156),(1396,1860043277261791270),(1397,111225750692521606310887490),(1398,210015244378174),(1399,9408965508355497230498),(1400,16040730828),(1401,131404391637142),(1402,7969808689242353901701),(1403,1153018272503038109),(1404,1139541010336301218),(1405,9335169515514951745656),(1407,23623032857),(1408,1121523315976470692),(1409,972865490711134341),(1410,16711999704),(1411,855787295105851537),(1413,572025880273715260),(1414,3088727),(1415,544992186069606422),(1416,544987237797478422),(1417,9297920205609078169724),(1418,50582098542600),(1419,17114218662),(1420,572025880273731646),(1421,103366240837765),(1422,124257968619629),(1423,1035944471051493460),(1424,9076843046387410083975),(1425,9187514498681872752846),(1426,999917878961578119),(1427,1044959369370869893),(1428,74961296977421648721526920),(1429,22013321224),(1430,609133602681357510002217107588),(1431,8781690634858913120422),(1432,968391031027835033),(1433,1720444884026613847),(1434,1017921279804940452),(1435,180324470693905),(1436,1153056756483874976),(1437,118210252030105),(1439,8376890211578125284713651559776260),(1440,1612349146651090982),(1441,135255970693295),(1442,1153061709319389359),(1443,135252078354582),(1444,127006345150639),(1445,127006345175190),(1446,3375225),(1447,14094924843452591824990),(1448,9408965512751395758175),(1449,23623360529),(1450,140749233717398),(1451,8120885273),(1452,945897420524478472484675240030),(1453,684626311486185496),(1454,17114243222),(1455,77078245480477032814575806),(1457,1134986279256465449),(1458,954842291477291049),(1459,6494006103054195196039),(1460,136901949825159),(1461,38387453520385336395939878),(1462,139100905914530),(1463,4612109403525161943069),(1464,1135011022027219100),(1465,9445881522749001416894),(1466,9445881518900173586611),(1467,7969952822021810364549),(1468,138004548583588),(1469,136901949825174),(1470,17181909224),(1471,102266460979345),(1472,69827109380183),(1473,64079746868077093224218708),(1474,193520221249568),(1475,9445881521099733065823),(1476,14094852773213029195798),(1477,3023129),(1478,1116994974048518160),(1479,544961945942654984),(1480,186923084324932),(1481,9445881522747390746814),(1482,193520154091552),(1483,1261054627055607827),(1484,38386863175028232815902740),(1485,77078171589914098054824056),(1486,633902378470284645574051872888),(1487,1261055726365909000),(1488,1022438075987951764),(1489,633902378470284644474674446456),(1490,1148557009710989502),(1491,684616420914790424),(1492,140754603163870),(1493,53199119357155448965939336),(1494,210015244501051),(1495,119996218156275477900427289),(1496,3014763),(1497,1261030437799796758),(1498,959382182504931349),(1499,9371914346387263750270),(1500,544759510679549847462585974924),(1501,193522435792928),(1502,208924121587772),(1503,1135043458157117600),(1504,56631023558738),(1505,9408884439714182652111),(1506,1711436584052031547),(1507,1711436584052023325),(1508,9408965508355497582782),(1509,1720444884831576111),(1510,66196437058138960729112723),(1511,140204713017532),(1512,66498853138074699540144136),(1513,9445881522749001294014),(1514,12617949332),(1515,1135025313731870844),(1516,9187518950046106632240),(1517,1711436584051941421),(1518,10330559509787811454981),(1519,103915996545052),(1520,16980025492),(1521,1261025489527685125),(1522,544953148775776264),(1523,1333088032240467993),(1524,16980025508),(1525,210023767433310),(1526,544953148775776276),(1527,990910129817288852),(1528,108312969494662),(1529,9076595314319017918614),(1530,990910129816248341),(1531,69827377963070),(1532,118210252152982),(1533,76170185763930494244798588),(1534,1720513056432185438),(1535,544983387224645657),(1536,1720444884026376251),(1537,76170370389032406965518484),(1538,56826646987983072070380302455355416580),(1539,193519751372832),(1540,102816216842384),(1541,972894631259168916),(1542,981902380337037398),(1543,51681610170376),(1544,9408947493957323702462),(1545,9076798001594171441302),(1546,1589840494832894014),(1547,1121523315171295384),(1548,28790456352),(1549,306262368525139976),(1550,14295670941),(1551,1697926886695092286),(1552,999917878961684551),(1553,139654889177183),(1554,4686035996358868434976),(1555,572025878327296032),(1556,14942434715137905098818),(1557,1121517267924459668),(1558,1044952223686230149),(1559,77078245480477032680317118),(1560,1148557009912512681),(1561,1333156202632519688),(1562,544983386419339289),(1564,423360907108884502),(1565,423360907108884500),(1566,959366236432547868),(1567,486440442976927776),(1568,1589821251701473300),(1569,3468402263757861158932),(1570,9335178522162772680869),(1571,77380661420849021262217422),(1572,1144052860663341242),(1573,69823657410009289765077124),(1574,4686022494356213825568),(1575,1720444885033402462),(1576,66498484090639526938181777),(1577,7859128224801036189853),(1578,180324470562833),(1579,122610379309262),(1580,9076798002144061571143),(1581,66526762467360),(1582,12148088980),(1583,23622967328),(1584,17114833056),(1586,1148538315999994054),(1587,16711876777),(1588,42374132388109497791104688624585113638),(1589,563016480049487932),(1590,140204444541135),(1591,140754200223897),(1592,3088737),(1593,193520354926609),(1594,77682671424685821534068818),(1595,572025879401390172),(1596,113261375840399),(1598,977398225181523992),(1599,180324604911633),(1600,6604691074943833636904),(1601,1121515609998917656),(1602,9150292209824074612856),(1603,127005539614855),(1604,8154032906457613582396),(1605,972895727750684820),(1606,126457663250569),(1607,534849642766726968072637399080),(1608,463922444504399880),(1609,9076770959651415163015),(1610,1540298698834763798),(1611,3468402264857372786710),(1612,9076798002144061571225),(1613,563016480183287837),(1614,8120942624),(1615,572025878461456413),(1616,69827377405981),(1617,4686035996356855111709),(1618,131404995559591),(1619,1148557009711120574),(1620,262463237744553761983627837444),(1621,7969714102104837202053),(1622,139104933036248),(1623,38386863143490390436610077),(1624,140204712886429),(1626,1612345298024448007),(1627,124255820685381),(1628,126458804101254),(1629,609136020532996765652402487430),(1630,8486204891529061244949),(1631,196819494387791),(1632,1720444883556876350),(1633,60479313936416),(1634,8154411191783882227734),(1635,972865490711117959),(1636,9482599335320339251335),(1637,77682671366166519336960136),(1638,563009333223718944),(1639,2150158272886700134584118252052486),(1640,855787294904549521),(1641,8120942684),(1642,1144000075715551317),(1643,572025880273805399),(1644,1783520567308533806),(1645,51177427936563469212387985891740778502),(1646,7969714099905612619911),(1647,9371648620261259255829),(1648,5903665252851260727429),(1649,136905037242564),(1650,136904701411437),(1651,117110136520837),(1652,14295670917),(1653,9076770979996407218326),(1654,136904701427847),(1657,1076488417872036007),(1658,1540287703718486038),(1659,9445881518900173586598),(1660,140754603188431),(1661,9076834016645147377832),(1662,140204712829085),(1663,16712057063),(1664,136905774579814),(1665,1950076232515371025),(1666,9335047910074916995096),(1667,99517748977797),(1668,5838807065),(1670,15235268758),(1671,119861063303365),(1672,9076843046387410583687),(1673,562999987039109142),(1674,68724644610080),(1676,1126035162276708530),(1677,990910679573217413),(1678,9408884439710558396578),(1679,193520220741657),(1681,1261037034668236822),(1682,16711999599),(1683,9445881522749001293986),(1684,1612380482732572742),(1685,23623090193),(1686,262472003526792244403747471364),(1687,414378999977058326),(1688,1044959372592316565),(1689,8523368657784919343254),(1690,8560239617486827618436),(1691,1153060608667197597),(1692,135251877003414),(1693,103366241099924),(1694,8120721449),(1695,9335178530960543547549),(1696,1148522370530853014),(1697,544996034964373574),(1698,9076770979996205965462),(1699,9408979005405785194520),(1700,972894631594926228),(1701,972863841443692692),(1702,193520355475481),(1703,1612420065151172678),(1704,9076798002144061571207),(1705,1121518367436087431),(1706,1153058410315030681),(1707,8560307180278941778052),(1708,9076770979996205637767),(1709,8744680027829260558468),(1710,122060287959187),(1711,1261025489527685137),(1712,77380661420850670529659086),(1713,1387190602873348146),(1714,1139528917520195737),(1715,990910679572709523),(1716,51682885672985),(1717,127006747730084),(1718,138554371571901),(1719,9076798003793396162695),(1720,1126036811544150194),(1721,981901280825409620),(1722,8523669571),(1723,56631157776451),(1724,572017632124321824),(1726,255045270243748630355545161753),(1727,23624130592),(1728,9076798003793396162710),(1729,2031683),(1730,17114120342),(1731,68727597678621),(1733,127005539770518),(1734,959366238378950809),(1735,1153060608667254963),(1736,1153061709319946447),(1737,972895727280791687),(1738,139652943691981),(1739,8117549295912521154708),(1740,136904768659609),(1741,1139547611432919193),(1742,139104932765849),(1743,12550840489),(1744,127006345150630),(1745,423385099720368157),(1746,9408911461862038323398),(1747,7822122094977765023765),(1748,4686036004055584251936),(1749,887308094182588581),(1750,108209708004949294739423255),(1751,15503769769),(1752,180326148710470),(1753,14021002745424701399110),(1754,4686036005155095937056),(1755,4686036005155095879712),(1756,9445872513899606540469),(1757,954848886466486293),(1758,981897982155882520),(1759,77380587633858430155210914),(1760,9335173997120923631764),(1761,1711437685778194461),(1762,1157562008867946598),(1763,74961296977421648721526932),(1764,1017926228882333860),(1765,1017926227338756229),(1766,1153060608667312285),(1767,16040902799),(1768,1153059509826347168),(1769,8744747577974843482260),(1770,135252682432678),(1771,8120885280),(1772,1612345298024849446),(1773,1261055726567235592),(1774,116010624778388),(1775,118211661512857),(1776,572024230268076064),(1777,572025879065755680),(1778,1130524467044843668),(1779,136904768684247),(1781,1062977068563013765),(1782,9187437930889862357145),(1783,940927526516756041472816939028),(1784,47830903496724),(1785,187472907264032),(1786,14647012045846229434372),(1787,8560329705974398263431),(1788,4685896379820604104724),(1789,140754200477865),(1790,130857454854319),(1791,1139538264241643693),(1792,14610298740171107565634),(1793,5838675988),(1794,139100904914972),(1795,136903627808937),(1796,1153061705090981983),(1797,1148555360645005502),(1798,136905708208297),(1799,9298203972522206658692),(1801,1333091880732491801),(1802,315269567779864584),(1803,193522435866709),(1804,193522435358749),(1805,193522435866653),(1806,761196308224704647),(1807,14967029965),(1808,193522435727392),(1809,193528878260249),(1810,129757875609764),(1811,24698019948),(1812,1153025969956790417),(1813,1108003717779865753),(1814,14161526950),(1815,972865490711109768),(1817,126457663250575),(1818,126457663250599),(1820,10330559516384411435016),(1821,23623360604),(1822,23624147036),(1823,16980582631),(1824,17614096554156082120614521895129235460),(1825,9076834016644946051240),(1826,1004424227167240348),(1827,8120942609),(1828,1148554808540168344),(1829,180326819881028),(1830,7859033637662579933320),(1831,131407076188334),(1833,8707908162161353261224),(1834,116561924366485),(1835,1134991228871409788),(1836,1711437685778645052),(1837,5903665252851260653701),(1838,1720444884832018511),(1839,7859051647112414560389),(1840,89464606292576719952224264),(1841,1585447393909014536),(1842,2576128490155799620174094440710188),(1843,6003845802397697481859374094794756),(1844,46525130010744942251767831227258896409),(1845,180324470693913),(1846,3088491),(1847,69827377963093),(1848,1144051210053542062),(1849,8120942617),(1850,202317387915335),(1851,8117540287059636330629),(1852,1711436585125765173),(1853,9445854497298515918888),(1854,117661570228375),(1855,1720444885033345118),(1856,24696963117),(1857,519972560299795235629874907678165122269228),(1860,1144051210053296278),(1861,207266331344973),(1862,9408915964910768808070),(1863,1612356293946564646),(1864,1153060603028578328),(1865,1720444882952626235),(1866,1783483730447704105),(1867,1148554809680666774),(1868,1153018272503013521),(1869,193520220741649),(1871,111234678988720772987076649),(1872,981897982156111924),(1873,9076694398458353827972),(1874,2089123),(1875,1148522921024987298),(1876,1148557008704340130),(1877,1139547060065779832),(1878,127004935749768),(1879,140200350449824),(1880,1044931882184417416),(1881,860289795288826018),(1882,59243416400319521383055493),(1883,114859316620739711664037924),(1884,810733705034899477),(1885,12617949353),(1886,202317052117039),(1887,544951499508334612),(1888,544983385614000148),(1889,1121523866068074607),(1890,131407076245671),(1891,140204712648866),(1892,66522131382292),(1894,77380661434362020241326242),(1896,544958097047887892),(1897,1035941177349095574),(1898,16510115990),(1899,1387141124380196884),(1900,193524851785820),(1901,5132036479801457706109681142038680),(1903,15975119076206586167301),(1904,3121273),(1906,9371630605863958011945),(1907,959370086871089305),(1909,1044962121438535813),(1910,6641530511650326749316),(1911,140754200207513),(1913,1035913686403563553),(1914,193519214133277),(1915,139648446742561),(1916,193529012518941),(1917,92369446043681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c10f8a471641 0x5d40d7809f0136 0x17cc3e481cd15c2 0x195c744857707e2) (w 0xfc640e86650ae6 0x8743ab82a10425 0x349462746e184a6 0x132c424874511da)) (q (w 0x15dc33286e107e2 0x313a1f8c5730a1a 0xd5c4768d0d1d86 0x1fec6e18ca30f36) (w 0x15dc3b3885507e2 0xfc62b9850d0cca 0x15dc1f88a6f111d 0xfc4554888487e3))) (q (q (w 0x188455b43f18aee 0x138c5e386430ae7 0x15ce31185728ccb 0x140c28e860f1109) (w 0x131c3fd460f903a 0x5f40bc8dc300fe 0x1de42e28b6503a2 0x39fc3d587af11ae)) (q (w 0x221c420876710aa 0x261c448860f163e 0x183e2f983f118ce 0x17cc3078cad111d) (w 0x382c2178ec48c1f 0x22ac17e85e3069e 0x2644448876786c6 0x221c0a8860f1906)))) (q (q (q (w 0x5ac2c3460f87e2 0x26ac51c86170442 0xfc444385f31322 0x183c0a48885028a) (w 0x1eae0f9823c8b0f 0xe1441fc2cf16fd 0x70c1b18b170f86 0xed44c8879d1122)) (q (w 0x143c098881d02d6 0x221c4a18149110a 0x161e2c3860f07e2 0x221c2c389911355) (w 0x183c0a4888507e2 0x161e1da879c87e3 0x121a307c9810b81 0x291e4688a8f170e))) (q (q (w 0x53a537cae10701 0xdc4ed4afd819e 0x209c04487c093b7 0x1a9635282170486) (w 0x209e0f081e50ae1 0x1484584c51f1d41 0x215c06288dc9643 0x2d8603e8be4967b)) (q (w 0x2cbe0f281e1165d 0x9640f08e711591 0x2e1e287858696cb 0x168261bc5031561) (w 0x32e424d4c63874a 0x11142ff81491562 0x166c2a64c7b8946 0x95e07682569967))))) (q (q (q (q (w 0xeb429485030929 0x31662818c589973 0x6d629481b5105d 0x2082210c4210795) (w 0x20e43ea877b1322 0xd144e14cef9d4a 0x77c2b449c39022 0x17fc3f3456983ca)) (q (w 0x1d0c4c8883899e3 0x78c00c8da1162e 0x20840f08015001e 0x1dec3ea4cf199e2) (w 0x23f439f8c9d0382 0x14541ab8b19106a 0x5467883631072 0x1c7a685c00f0032))) (q (q (w 0x2cbc2bd83ad1482 0x33042d188250ade 0x1d2447689c50cbe 0x1d3c0e085310e8a) (w 0xd5c0f281e10ef6 0x33c41b188390a2a 0x3c68588310be6 0x209200ac019002a)) (q (w 0x54410841f16ca 0x20e428a8d0b1062 0xaca00accf106c6 0x310429441e58dba) (w 0x2bae3bc8aea8dbb 0x230e1ce85931185 0x158633a8561093d 0x270a58ecb1d0c7d)))) (q (q (q (w 0x78c6c649c385aa 0x1c24f41e383be 0x2cbe00a8397072a 0x1f025b2c2c91035) (w 0x139446147c18af6 0xfbc1f4852489cb 0x126a461c657002a 0x541cb83950bfe)) (q (w 0x17fc24f4c418292 0xe5c1ca81491186 0x1bec1df48c3802a 0xe8c2c886fd1cea) (w 0x196c0f3802f0a9a 0x2cbc294815307ee 0x12bc281875308a6 0x13c24d849f0d5e))) (q (q (w 0xe4c38e83990262 0x5423b8397072a 0x2a243a7887b00fa 0x17fc1ab8a4107b6) (w 0x28743c986b500fa 0x1e3c3bc87911236 0x21ec461874f0c0e 0x1d4c45786c4805f)) (q (w 0xbc38f465b81e2 0xbe2a885770af2 0x15c42b6829d0b7d 0x22be25084708df7) (w 0x2cbe164868705d5 0xe541cc802f0df5 0x17fc32b801507d2 0x33c630e8988805f)))))) (q (q (q (q (q (w 0xe5c1cc82c90bd6 0x1d0c2ff88c30e9e 0x27aa685c015005e 0x345e30287911236) (w 0x2762690c8c30e9e 0x35ee6fd857d0cfa 0x1f471c4d898e3e 0x2cb409884a10e42)) (q (w 0x14941cb8395093e 0x541f783e90d56 0x7043be4b2d8ea6 0x32b425087210efb) (w 0x2cb44768e7f0e46 0x17fc461874f0cae 0x342c3a9802f0e86 0xf8c1f48d210f32))) (q (q (w 0xe646c4801507de 0x34843cc85ff0726 0x541f783e307d2 0x34943a1402f8a2a) (w 0x1d144768cc10cbe 0x1d3c28a81c10a62 0x127a017c02f0292 0xe5c1ca802f0a4a)) (q (w 0xfbc1f485f10cae 0x15dc37d402f802a 0x2cb62d0854c9187 0xbe0178d2110f5) (w 0x30ec07b82c90ea5 0x1c7c6b085030382 0x19ec1c98d7b1252 0x17dc2f583e307d2)))) (q (q (q (w 0x541cb802f0e7a 0x1cf424587210732 0x94c6794d0b805e 0xc0424787170ce2) (w 0x185c30a8363162e 0x19ec2fb8d0b0bc6 0x541f4802f0e7a 0x33cc6378dbc99e7)) (q (w 0xf8c1f783e90cf6 0x33ce017873d002a 0x13743918cb10d89 0x246c29484cb09b6) (w 0xbc39e85030f22 0x541f783e307d2 0x342e679887b0c0e 0x6f423a84c70d89))) (q (q (w 0x246c29485310996 0x140c1c986030f22 0xf8c1f48cf310f6 0x1c84251801507de) (w 0x140c7394d0b9a16 0x21ec685874f1a43 0x161432d4d0b99e6 0x35fc239465b81c6)) (q (w 0x35ee00a83970726 0x38c6bd865b0e41 0xf8c1f783e902ba 0xe54685849f0262) (w 0x1cf42fb8015072e 0x246c3c986b5005e 0x36f232dc1c10f22 0xfbc1f4865b0292))))) (q (q (q (q (w 0xe54685849f07c6 0x1cf42fb8015072e 0x33cc43d8607005e 0x2ea42f18300805f) (w 0xe0232dc5ed06c6 0x1e3633883850f1a 0x132c2718c3d08e5 0x1f0600a87c099e7)) (q (w 0xe64685c57d13b1 0x294403487829af7 0x71460e86c48f07 0x1c8c67987831b13) (w 0xe644c8873d1036 0x1d3c3e08743076a 0x1c7400e87211bda 0x30341c9839705aa))) (q (q (w 0xfbc1f183e9005e 0x2a1200ec2c9002a 0x296412d87839686 0x17bc3628c3d18a6) (w 0x2a6c23947c18592 0x18dc67985010a66 0x230a54dc1c50316 0x1c8a5b2c5ef16ca)) (q (w 0xe643e08b651536 0x7438f807d072a 0xe4c1cb8ded0e9e 0x541f783e307d2) (w 0x33cc6c485328f83 0x2974187874b0e46 0xed44c883d90e7a 0x1d3c03e87c10e86)))) (q (q (q (w 0x30341cb83931bda 0xfbc1f183e9005e 0x7600e871f002a 0x10e4187c4db1781) (w 0xfa40178c0d0f83 0x1d0c00a83ef07c6 0x7454987230e42 0xfa41f183ef005e)) (q (w 0x34943ba4a9b802a 0x187454d8ce509b6 0xe642f982c90bd6 0x1c8c39083970726) (w 0xfbc017801d1526 0x7600a83e907c6 0x2b9a549c2031659 0x2a6e6e9854d04ee))) (q (q (w 0x10e4094830f0e45 0xf8c1f4802f181a 0x2762573c01507de 0xe6457387430aee) (w 0xbc60681290726 0x541f783e307d2 0x2cb61378b3495cf 0xe4c1cc86371a15)) (q (w 0x2a8259ac01507c6 0x15ee2f782e90af6 0x1d0c4778c310e79 0x7457387210af6) (w 0xf8c1f4802f181a 0x2cd4391801507de 0x17b44c8873c91df 0x1c8c2bd874311de))))))) (q (q (q (q (q (q (w 0xfa40178c0d166a 0x7400a83ef07c6 0x35f2477cae70e42 0x35ea23dc5cf08f6) (w 0x2cd600a83e30726 0x140c0e0847b0b0d 0x19dc6aa8d610e9e 0x264439e85ed0c56)) (q (w 0x1d0c47782230712 0x2b9c3908b350af6 0xfa40178c0d003a 0x11ee00a83ef07c6) (w 0x26443a185ef1185 0x30341ca83990e7a 0xfbc1f183e9005e 0x19ec5ba457b802a))) (q (q (w 0x16f4110836305fe 0x2764549857704a6 0x17b41c983990c6e 0xf8c00e847b0af6) (w 0x3582461c01507d2 0x19dc48085770a46 0x15ec46187230c56 0xe4c1cc801d08f6)) (q (w 0x541f783e9005e 0x12b4711846c803b 0xc39083970726 0x303430187911236) (w 0xfbc1f183e9005e 0x1d3c00e887b002a 0x15ee2e6899c88f7 0x230e26785050a51)))) (q (q (q (w 0x1c8c30187911236 0xfa40178c0d11fa 0x21ec00a83ef07c6 0x296c11548ef803a) (w 0xc3438f8ab70556 0xe443a187810af2 0x79c32383b508f2 0x38044ec854d0dfe)) (q (w 0x14a42c885930a16 0x1c741cc86430c7e 0x1e1c00183930712 0x1e2446b87930da2) (w 0x1de43c8891b143a 0x23f439186030f1e 0xf8c1f4802f181a 0x7443d801507de))) (q (q (w 0x131c239422b91de 0x8ac26584e30d8a 0xc39083970726 0xbc60688fd0e46) (w 0x541f783e307d2 0x8ae23d801d10f6 0x1e4448d850f0a51 0x7443d830d8c06)) (q (w 0xf8c1f4802f181a 0x277c1c4c01507de 0x7443d80030e42 0xf8c1f4802f181a) (w 0x541c9839707de 0x18ec50187531ac6 0x8ac2e683890996 0x1c843c9869b08f6))))) (q (q (q (q (w 0x23f439180030c06 0xbc606801d10f6 0xe4c1f483e3072e 0x121200ec01507de) (w 0x240b1422b8b96 0x85411e400982c2 0xe462d58c4e8713 0xb245ae8061162d)) (q (w 0x42408c873e8733 0x5040a2873e87df 0x21403f873e88f3 0x20c044873e88f7) (w 0x18ee4cb82f0898f 0x1b164af88d71d6d 0x22040f681051065 0x25ec46887930d36))) (q (q (w 0x41645382230f0e 0x164c29480f51a59 0x22c429c854d0736 0x16443c8891b1102) (w 0x229c4e98dd881eb 0x2204458884f01ea 0x172c2e4878712f6 0x191413581e70c86)) (q (w 0x41207ac78911ae 0x190c2e585c90b9a 0x3a407a864504d6 0x1e4c34d8def01f2) (w 0x235c5e386c505aa 0x181c271832d0f12 0x3e407480f51c4a 0x19146f781e70b22)))) (q (q (q (w 0x138c1968bc70d8a 0x235c3c9869b05aa 0x22e2074c6070f12 0x41609480f589b6) (w 0x7b62f4863b0c31 0x129c38ecee7125a 0x1124664873c8f03 0x150c6cc48ef894e)) (q (w 0x1f6c10088ef1bda 0x150c30c47818f02 0x224449b878091df 0x1b459f478190c6) (w 0x7e443148fd80e6 0x33fc5a18b2e9203 0xb9c2f7883905ca 0x228444e42e5916e))) (q (q (w 0x11d421b84450996 0x24ca49bc7ed08e2 0xb9c49b89df8a86 0x1284772889c85cf) (w 0xb94453884f05ce 0x70461c42e5916e 0x2854427813905cf 0x24de3f684a1113a)) (q (w 0x7b649681ed05d5 0x38c6a985031875 0x1114100863b0e7a 0x18ee4a3889d137a) (w 0xb2417580e31be1 0x24dc42787ed0c76 0x218c3c0890105ca 0x7b231dc891116e)))))) (q (q (q (q (q (w 0x18ec0e288090246 0x240417289370fda 0x224445b88630f02 0x1d1c65c83d883db) (w 0x17cc03e84cb0e16 0x31242f542e5888a 0x80c161853d04aa 0x265c071803d05be)) (q (w 0xb540f38cad0c32 0xb944af88b70be6 0x22dc3f6884f088a 0x14f646488a685cb) (w 0x1c2e427863b8aee 0x18623c0cee5114d 0x1c2e2f987ed0e16 0xb96172889d116e))) (q (q (w 0x11b2480c5770ccd 0x1c2c44e844513be 0x14f2172c2e5116e 0x11a4101827b19c6) (w 0x128444e82d5007a 0x622234c84f0fda 0x1c2e23981ad088e 0x24b60608427016d)) (q (w 0xc140b14937839e 0x1fb403e80ef038a 0x1f45398dda860b 0x15dc29c89d893bf) (w 0x132c0e089de9407 0x213c3f684a1113a 0x213c501853c93bf 0x14f6250889d0fda)))) (q (q (q (w 0x6bc0dc81391835 0xe6c6d5827704f2 0x1f4250889d0a7a 0x2b8229ec84f0fda) (w 0x1be40608a03856e 0x164443b87cf039e 0x151c1ff80350072 0x213c0f388391a6a)) (q (w 0xe942398ba10c76 0x1fb4427853d07c2 0xc1201cc4a1113a 0xe4404430589c6) (w 0x213c16a88b9060a 0x277c23484a1113a 0xe417487808073 0x22dc17284a1113a))) (q (q (w 0x193a01cc84f05aa 0x46c101854104ee 0x176c30d854308e2 0x129c656867d0bae) (w 0x27e4306889c85cb 0x15542ab83ad040a 0x172431085931302 0x1e943218645178e)) (q (w 0x1b14171875b0d36 0x202413084e3065a 0x38c08d81170406 0xb540f388811162) (w 0x265c4de4305909e 0x265c6cc43a5888a 0x285448c43ff894e 0x11d41da81b90996))))) (q (q (q (q (w 0x2a8439e8543198e 0xffc2ed84370892 0x2c1445383a5113a 0x28542c343ff894e) (w 0x5fc0bd81b90262 0xe9444e83ff006a 0x129c58288a7060a 0xe416a82e51172)) (q (w 0x15f46cc4039916e 0xc1645b803905cb 0x2e1a1d2c445115d 0x143c3b143ff8382) (w 0x11a63f681c10272 0x22dc2348e071139 0x22440f683050072 0x34e4167825e8073))) (q (q (w 0xc16303803883db 0x213c40481bb0071 0x38c44881f90246 0x38c2d9884e88d3) (w 0xb0c01e873d0912 0x79c071886305be 0x7d469c453d8fda 0x20240e28ed1109e)) (q (w 0xb0c29e80cf021e 0x1e4c34d85ff05be 0x1fb42348863060a 0x38c01c81e71122) (w 0x194464d88b888d3 0x178c0dc836b0976 0xbf4394817d0a4a 0x140c1e180591586)))) (q (q (q (w 0x17fc55883d51ab2 0x1cf440484450946 0x11a40858829022e 0x11a601c8891007a) (w 0x1e4448d8c370a59 0x132c0bb81b9060a 0x11c4020882908de 0x224423484450946)) (q (w 0x1e4450e83da82ef 0x128c238839b060a 0x1a44488469088a 0x10a4687417782ee) (w 0x1114625849b0976 0x10bc24a453d8bf6 0xf422a0c5fb0ada 0xe6c2ff849f075a))) (q (q (w 0xc122aac891088a 0x34842aa45b38f22 0x287401c81770fda 0x290a182c3050f22) (w 0x155630187911236 0x11a41828bef0996 0x224401c81770fda 0x11a603e86a8860b)) (q (w 0x1f40b086b30b65 0x1fb418281c10262 0x52c5db417782ee 0xc140bb884f03f6) (w 0x13c449b801082ef 0x6e405b430589ee 0xf3c37986a88b67 0x1cf21e7c7911236)))))))) (q (q (q (q (q (q (q (w 0x2022306c947042a 0x186e4278c1d186a 0xe40bb889d03f2 0x14e43dd463b9122) (w 0x29e406c873c8de7 0x7d46d784e700c6 0x35c0d347639072 0x16c05b40d7819e)) (q (w 0x73c06b873d00aa 0x1dc13782790f9e 0x20243b1884f0406 0x1e4c35a813117fe) (w 0xb8a3b1c8630c12 0x2b2a3c0c0ef065a 0x24dc63c487782a2 0x94c1378279016e))) (q (q (w 0x139c375820284df 0x21dc0df87cf04de 0x2fb40af81b900d2 0x202435a81311072) (w 0x18243c9869b0f02 0x227406288b910c6 0x19fc016426f83ce 0x38841de88f28dd7)) (q (w 0x1d8c45386eb0372 0x180445888390406 0x1e0440487911236 0x31445c87930d36) (w 0x1e1c468851903ce 0x14c21dec8630c12 0x622375c1b9142a 0x1d8e0d784c18982)))) (q (q (q (w 0x9e437588c101ae 0x1e4448d83bd04aa 0x1e4c34d87811012 0x227406288b90c12) (w 0x3cc07280e303ce 0x544565886304de 0x1b1429b864081af 0xa0c55b426f91ae)) (q (w 0x190424284170966 0x174c16288e315c2 0x1e0416d88090b9a 0x1a6c46b86c511a2) (w 0x181c3c987890f0e 0x22e40f388811072 0x218c098889d018a 0x5dc31d80d70642))) (q (q (w 0x9ba06bc8910072 0x3cc2428465082e 0x17342e982c711c6 0x1a6c46882db05c6) (w 0x181c3c987890f0e 0x19fc375802c84df 0x1e4448d86011072 0x1e4c34d87811012)) (q (w 0x31445c88630c0e 0x9ba016c1e7113a 0x814453822d02aa 0x11cc2ed83071056) (w 0x36ac26582c301c6 0x1b1416d82e309ce 0x20e41908277066e 0x20243c486d11102))))) (q (q (q (q (w 0x181c3c9869b0f02 0x79c06288b910c6 0x4e403b4155909e 0x6ba03bc1cf0f9e) (w 0x1dc3c8891b1c46 0x22e434d87811012 0x1e4c35a81e7018a 0x38c44b40778c0e)) (q (w 0x213c12e815500ee 0x181c3c986b5005a 0x2272016c89d10c6 0x183203bc02d0c36) (w 0x139c4b382fd0d0e 0xb403b81f103ee 0xe4448883901ae 0x1654322402d82ee))) (q (q (w 0x138c4174077865e 0x7ec4cc817481af 0x285469587ce82ab 0x45c0bf81f18116) (w 0x5b40aa41f7839a 0x20240fb81cd022e 0x246c097886301d2 0x31445c86070f22)) (q (w 0x7c40ba4155913a 0x202408b81cd02aa 0x218c3c880e91236 0x31445c812f0c0e) (w 0xe44488177113a 0x6ba0aac02d0fda 0x80c40482770b1a 0x246c16a80e904ba)))) (q (q (q (w 0x31445c86070f22 0x233c70d880883e3 0x1fc39e869101ba 0x7c44318d2b0f9e) (w 0x22e430387911236 0x1fb450a8175018a 0xe44488155005a 0x35a06ec177113a)) (q (w 0xd40ba4155838e 0x37601687ed01ba 0x27c408b80e91011 0x5dc44e80c51172) (w 0xb43f680391122 0xb44cc87ec83e3 0xedc220810283ef 0x238c243848305be))) (q (q (w 0x3a40fb801f142a 0x1a6c098802d03ce 0x181c3c388d10f26 0x5dc44e80c51172) (w 0x22e2074c0391122 0x266444e80c512d6 0x1e2446b80e910c6 0x224401687ed0c0e)) (q (w 0x7c406e81770072 0x202450a8c9a81bb 0x22e406e81b9039a 0x22440bb889d018a) (w 0xb601687ed0072 0x3ad201cc5391601 0x129c0bc40dd8752 0x99413182e281d3)))))) (q (q (q (q (q (w 0x7c6460820282ef 0x217a0fbc4db105d 0xfac280425d8c0e 0x1434612426387c2) (w 0x138c495846e84df 0x2aa13bc4530996 0x2b4433642a38546 0x51c0a18752865f)) (q (w 0x11962538986877b 0x121617484a70c25 0x343c75084f508d9 0x17b44988bd30a3e) (w 0x111425088610cee 0x14de43088111d8e 0x163633b8cf91409 0x704306c1390b0d))) (q (q (w 0x1f741af89310a06 0x216477787d90b1a 0x204429b8857090a 0x2c22242c8610cee) (w 0x16741af893117a6 0x19dc2f688110b36 0x32b424782fc8a6f 0x101c671873b053a)) (q (w 0x2a345e9851f1d42 0x14dc33b85ed1262 0x23dc46e88111d8e 0x218424286570c02) (w 0x121429b88dc8b1b 0x2a82242c58d10c2 0x21642f782e90aee 0x237424288631322)))) (q (q (q (w 0x84a174c86108ee 0x84e24986e115ca 0x54475c84dd14e9 0x71438c883b00fa) (w 0xeb43d345378fea 0x17c40ee84950262 0x272a2c6c4450942 0x16342818c39146e)) (q (w 0x20ec250844500fa 0xba442b85f10e32 0x186e00581268c27 0x71429b861310a9) (w 0x129465645378fea 0x17c443085370fb2 0x218229bc2e910ae 0x6e466146139c7e))) (q (q (w 0x28441c082a70996 0x17c42ce84e706fe 0x218c42982e910ae 0xd2c33e8613090a) (w 0x18ee40888610a6e 0x218c31d8cf10c9d 0xd2c3098859090a 0x19f463787d90a6e)) (q (w 0xba6174885710c2 0x121650c853f1a6d 0x14de0a6814b0ea5 0x15242a5840913b5) (w 0x23b4264453f83f6 0x136c29484c98e8a 0x1322309c2e90c3e 0xf52264c2e90c3e))))) (q (q (q (q (w 0x136c4a2463b878e 0x19b44b9837e8d23 0x19ec0e689568dd7 0x1d4409c8d028e33) (w 0x6e40e785310f7e 0x217c33d83630702 0x143c42f87190fb2 0x216407d883a8e33)) (q (w 0x4e42878b871872 0x136c45040fb8382 0x19ec07d47818872 0x187450b40fb90be) (w 0x2dfc3df832f0386 0x1b8c42a838509b6 0x3ec3ec8465039a 0x17b433d82e90a1e))) (q (q (w 0xd9419b832110be 0x3ee408871915c2 0x136c38cc9e50a51 0x3ee07d88569057) (w 0xa0c32285730c85 0x29ea41cc32115c2 0x3ea43bc1cd10fe 0x21fe42f867b18de)) (q (w 0x185449785771c85 0x168c33685e30c66 0x2b841c081b91986 0xa9c33d85ed1022) (w 0x122c42a82e909b6 0x33da44bc85f01f6 0x17b444b82970522 0x225e1b1885f0cf6)))) (q (q (q (w 0x1d442c68bbb10a9 0x2ecc61c86b50a06 0x2e522c6c2e900fa 0x20e451287a31236) (w 0x20e60e084db175e 0x1ad441c85a71985 0x33343a888590b26 0xac426d8bbb0e0a)) (q (w 0x1efc42a832115c2 0xd8c74c848b06fe 0x204442d88510382 0x217c17480fb0cf6) (w 0x39ec44b887f0fb2 0x3ee42f867b0bda 0x14ca41cc71b10bd 0x3ae40e2887f9442))) (q (q (w 0x138c33d8c6f0fb2 0x215417480fb0fea 0x20e441d885f0916 0x24a45e088588917) (w 0x217c17484e90cf6 0x215421c80fb0fea 0x39ea41cc48b10ae 0x1d244e2882d1482)) (q (w 0x71442b89290a66 0x17b417484e30fb2 0x3ec3fa848b0cf6 0x3ee42f883908ca) (w 0x5243ec81c10b19 0xe92232c85f0262 0x303c42a80e30736 0x70403e86131876))))))) (q (q (q (q (q (q (w 0x9dc264852e8917 0x9de1748863088a 0x1fd22c6c61310a9 0x16341f68277037a) (w 0x1454232848b0fb2 0x9de07d886310be 0xba442c885311d5 0x218c13b8857160a)) (q (w 0x215a13bc85f01f6 0x216442985f111d6 0xba42be8b050c32 0x20ec07d886310be) (w 0x10e4450427784ee 0x122e28a886288cb 0x1632309c2af0b8d 0x1324534482d8a2a))) (q (q (w 0x218c250882c8993 0x20b642f827701f6 0x163425384c90fb1 0x218c41688570a1a) (w 0x3ee42f827701f6 0x9de57b8a031105 0xd32264c1c30a65 0x17aa1a6c5ff06ba)) (q (w 0x33c06984990986 0x14f406c85ea81a7 0x34c2378471097e 0x34e29c85fb088a) (w 0x34a06cc2d30345 0x3b4441d40d3801a 0x1fd43ec8d6b038a 0x13c4071811b007a)))) (q (q (q (w 0x1d4c1d48d1b08e2 0x111440880d30c76 0xf1c1de849a8347 0xb4e2fd8753024e) (w 0xb4c08581bb0fb1 0x15342bc803d1076 0x13dc20687f50a8e 0x343c6a4846d01c6)) (q (w 0x14e422281a31d42 0x20ec17387d88347 0x6ec4d183bc8377 0x12542a085030af2) (w 0x68c6a283c10262 0x68e29c85fb088a 0x29041ed81c1079d 0x1f43018791143a))) (q (q (w 0x1f642fd84451076 0x2a620ddc1a30946 0x152c68782d38c62 0x15e429c80d903ea) (w 0xb9e28a8c9c81b3 0x3621e7c1c110c6 0x14e42fd84451786 0x1f6440883cf0af2)) (q (w 0x37dc77587530946 0x6ec2bc85390346 0x31946b783ca81b3 0x6ee0aa87be8347) (w 0x1a22151c4330545 0x12fe039843380da 0x6f4417453d8d52 0x16362ff8c988a83))))) (q (q (q (q (w 0x117231dc1c10fb1 0x134a416c0e3073a 0x125241cc3b90762 0x12562f884a1088a) (w 0x349a441c6ff0c8d 0x17dc76648978bee 0x19e444b48af8cf2 0x17a417b849e9183)) (q (w 0x23ae47d865e91bb 0x1d5a47bc3e11b29 0xe7453e48fb99a2 0xf6c02583be9263) (w 0x144429443bf87a2 0x18fc4bb8c4e928b 0x1e1c18588d711da 0x180c58c8b0b0f12))) (q (q (w 0x14544c6430b8c3e 0xe0443182a706ae 0x204457086e314f6 0xd5c5fb886092af) (w 0x218c15a83851336 0x3ec40886e312ae 0x1fc455246e3839a 0x128c1f640a7814e)) (q (w 0x136c42b8855028e 0x70c695882f0a1e 0xd9448d80a70f7e 0x18dc301867f0f22) (w 0x23aa053c0fb0c02 0x1fc630488530a2a 0x19e41be886306ae 0x73405388611c0a)))) (q (q (q (w 0x20c15a80fb0fea 0x1fd442c86e3042a 0x218c33c8860814f 0x3274417851509b6) (w 0x2e1c42b48eb81f6 0x5fc0ba84a30262 0x70c47588551256 0x20c1be82bf0f7e)) (q (w 0x2b8442c86e3039a 0x29e3fa8811014e 0x7d41af87f110c5 0x29c1ab8371047a) (w 0x216437182150106 0x29e07d87f51022 0x1b8e29c85791bed 0x215c3f8c1c31bad))) (q (q (w 0x91415f86e30f7e 0x15e4041821501f6 0x55443040a7814e 0xd7c4a946e3967a) (w 0x8f40fa884910c6 0x204437187bf057e 0x29c27182150106 0x218430187911236)) (q (w 0x1b8e07d8857167a 0x5d40be84a30259 0x1b8c0058013028e 0x1b8e053818b0106) (w 0x11dc59e80d710c1 0xd3449748eb81f6 0x51c408854f1022 0x1b8c0dc88eb10ae)))))) (q (q (q (q (q (w 0x29e0418215014e 0x31522a7c1f50479 0x21443598a1d0012 0x114c0aa8079008a) (w 0x2e4a004c6030f22 0x2fbc1af84091642 0x2cf440887dd11ca 0x225c502440981f6)) (q (w 0x204467e81270812 0x3ea093c0fb167a 0x1de43534409905e 0x1444305878f0dda) (w 0x214448585070dc7 0x1bb631b80fb10b6 0x1bb431286e31939 0x214406c885910a6))) (q (q (w 0x102431b845310b6 0x49a371c0fb167a 0x4c37188630cf2 0x286a093c0a70016) (w 0xd7c2128b5f054a 0x2dc202809b086a 0x127a152c1cf017e 0x204152805f00b6)) (q (w 0x243fa87bf057e 0x3274417850309c6 0x2044093844510c2 0x3ec05387d90bee) (w 0x29c07d8601095e 0x29e1e38d328013 0x17fc168814b0605 0x140c28a86f6824f)))) (q (q (q (w 0x109608d8b76854b 0x128c1de81651ced 0x1bb608d8e768dc7 0x1efc42f81c3105d) (w 0x21401b83a50996 0x5961de81650dc6 0xf0425d88ab0a49 0x31ec55882d115ae)) (q (w 0x1d4c085846f0946 0xf521d2c4a3088a 0x272a1dec4a300b2 0x126c24c83ad0a06) (w 0xef421283a487ab 0x5960b284a3088a 0x24fa0ddc1d10375 0x132c56a43a58a12))) (q (q (w 0x343c238846d1256 0x351422987911236 0x23a428f85030bee 0x180c0a484450946) (w 0x5f40dd892a877b 0x128c0b2845302f6 0x14544ee41658292 0x1fd41de88630377)) (q (w 0x3ec0b288611aca 0xef630080fa82cb 0xe5219cc1210671 0x12546a981dd019e) (w 0x1b8e06c885e892b 0x18ea37bc5151a99 0x345c3ec463b82ca 0x1f761de885f02ca))))) (q (q (q (q (w 0xe8a30dc0130c35 0x10cc51246ff8dfe 0x214e0e48d5e8867 0x2e4c5e9851f1db5) (w 0x19e4326834906be 0x138c430862b11fe 0x218c2fb81651022 0x19363fa84cb0fba)) (q (w 0x289244bc631188d 0x3a8430384150a7a 0x216c42880c3089e 0x17dc0b287d9088a) (w 0x2fba29ec7dd10c6 0x23ae3a988e98752 0xce407d863b0a7a 0x255e19c88ea8a7b))) (q (q (w 0x255c06184bf17c9 0x18c47508415144a 0x216c42881310a7a 0x218c0b287d90c76) (w 0x24e229ec0fb0fba 0x214420a8a25097e 0x3ec0b287d910b6 0x18c42274957875a)) (q (w 0x127c06189571d42 0x1f7443185f70a7a 0x30e19c88eb088a 0x1840048b611075) (w 0x1f643ee88630262 0x182a227c0fb02ca 0x2441d807d0d52 0x3544227849f00ca)))) (q (q (q (w 0x17dc22280c30013 0x218c0b287d90c76 0x22032c0fb0fba 0x5943ec85f7088a) (w 0x2607d87dd10c6 0xf8407d80d90795 0x127c0a588ea8187 0x19400483390186)) (q (w 0x218c31d85f7088a 0x327407d40098fba 0x133c00485030c76 0x193467e886109be) (w 0x2626587dd10c6 0x30aa032c62b0839 0x11142508d1b092a 0x36630f824c8187))) (q (q (w 0x1a6c07e89b31415 0x9363a389130ea2 0xce624684910ce9 0x1c5220ecc7d08dd) (w 0xeaa227c5390af2 0x1c82248c03b0816 0x1256067803300aa 0x19d429ec5e305fd)) (q (w 0x9c4759464d8bf2 0x323424d4715862a 0xccc20947219a8a 0x1f8407787fc8667) (w 0x12042e78dac8827 0x1f764bd88d1090e 0x23ae5488429185d 0xc1a4abc1331be9))))))))) (q (q (q (q (q (q (q (q (w 0x17f410e8dfd0542 0xc5618a8bd492cf 0x35418a80db1695 0x2f540678b4a81b7) (w 0x36c2f5831b063a 0x36e16485390bfa 0x9f417781111a61 0x87412f81fd0a92)) (q (w 0x36c00c82c90a72 0x17ac3348442862b 0xb2406780d5060e 0xc542b787bb0856) (w 0xbba06ac5fd0a72 0xc6e0fe854904fa 0x97c4b3814b1521 0x15bc21580d50636))) (q (q (w 0x6406d83150f76 0xb2429c85fd0026 0x80469887268033 0x1bec10f83e881ab) (w 0x17f406a8ea30ae2 0x5400c82c90a72 0x168419e825e81ab 0x34c41d3831b05de)) (q (w 0xe54100854b0a92 0x15b46fe81e1043e 0xb2429c85fd0ade 0x26b454040db8032) (w 0x18ac2db835f01be 0x14e46ff80d51036 0xeaa06ac0db0592 0x16844ec85490402)))) (q (q (q (w 0x286c2f5845107ca 0x6416485390bfa 0x34c418d40df81aa 0x786164853903fa) (w 0x14e410f8ae50f75 0xfa437d431581b6 0x14e42fe8315072a 0x37e0f080df0032)) (q (w 0x152c2a483a70b41 0x35429c80df0402 0x39f43dd40d583c2 0x35410e85b912ce) (w 0x5406d82c90a72 0x152c54e839281ab 0x87c1ca820101b7 0x6429c856f0ada))) (q (q (w 0x37e2fe80d5002a 0x36e06d82010039 0x7f418d84630a95 0x2b94334835f0bd6) (w 0x1eec0318967060e 0xb2429c80db043e 0x17f406a80150032 0x6406d40d581be)) (q (w 0x344206dc0150a72 0x168206fc5fd078e 0xe9c1778549067a 0x14e41c9803f17e2) (w 0x152c100802e862b 0x8740f0825f062a 0xb242fe8571104e 0x35406f80db0032))))) (q (q (q (q (w 0x192c2d043158a72 0xbbc008844b0bd6 0x152c2a48d31074e 0x17f40f083950402) (w 0x37c06d80190592 0x35418a83c10a72 0x77c2b48d568033 0x37c06d8019001e)) (q (w 0x2822007c53901aa 0xe9c65940198896 0xba06ac2010022 0x6406a802f824e) (w 0x159c16485390bfa 0x661e083c7001e 0x3c2b382c91b41 0x167c050828081ab))) (q (q (w 0x49c751868703fa 0xb241b084e706d2 0x159c00a85fd01aa 0x35b42a640a1801e) (w 0x8043938a57007e 0x14e42fe81271d46 0x3c2b380150592 0xc0a00cc0190142)) (q (w 0xb242fe8ac3029e 0x2b6c4928ea28143 0x296427340d58592 0x28206dc0150592) (w 0x368418180db019e 0x542b380d50592 0x3e00c85fd001e 0x296419a87830d0d)))) (q (q (q (w 0x5416485fd17aa 0x18cc4db4019801e 0x18d41f585be8143 0x139c3438a4481ab) (w 0x15d400a82a101b7 0x3c29c85fd043e 0x17f410f82c905fe 0x7860a28c8683bf)) (q (w 0x17f45a58b4701b5 0xd043c14315802a 0x7452b83350d0e 0x640ef8315019e) (w 0x3c00a82c90bfa 0x660a68c86801f 0x33e086811f0039 0x4363ef81290fc1))) (q (q (w 0x5140a68ac90959 0x87c6c241df843e 0x17ac3348306862b 0x740ef83148637) (w 0x1d3407e880a83bf 0xcd66878546863b 0x1d343fe433d8b3e 0x110e44288571136)) (q (w 0x77c231c0630629 0xc42b41df803a 0x22622b4c85510be 0xcca2b6c88d0252) (w 0x103c208840b080a 0x11b427b861a8667 0xe2205c5e91816 0x14e468783351ab6)))))) (q (q (q (q (q (w 0x46c1f443358aee 0xb3c4ae44118216 0xbac166801c8b3f 0x19d231ac2f10402) (w 0x192e30e85c91a9e 0x19a645e828d189d 0x32b23a6c67919f1 0x18c1e647838be6)) (q (w 0x11e60a48478879b 0x12da3ddc9c31b81 0x72c53244b784aa 0x209e1b08e289037) (w 0x196a492c1251859 0xd8406d465b8cf6 0x21c633b887081b7 0x2a122c0c5810b31))) (q (q (w 0x48406e45998bfa 0x8ee0a2823a81bb 0xc72050c5df0141 0x9644d8431d865a) (w 0x1e2e23b878a84b3 0x2fca1c6c38d0d01 0x1f447e46819daa 0x8c6111823091fb)) (q (w 0x30405c82950155 0xa561af8dd48173 0x724aec01506bd 0x136c4ce49678022) (w 0xe541cb8a5e92d7 0x54c4e08482872b 0x169455f8c4d0f5a 0x52c2af41538a1a)))) (q (q (q (w 0xbfa2afc5ff0026 0xcb4478497389ce 0x2aa4252890091e3 0x25de2be8aa89203) (w 0x221a4c6c10f1acd 0x34fa4ccc129018a 0x314420433f867e 0x22b40c0499d909a)) (q (w 0x101c2068ce28303 0x2ce41108b16880f 0x1bea18bc145062e 0x71457149a39522) (w 0x26ce00188b49363 0x270e08c81090e45 0x1a5e07181150d2d 0xb245ae816b062d))) (q (q (w 0x276e2f98b7d1286 0x201c26e8df31415 0x277e21c81b9039a 0x9c41978dd10581) (w 0x9c61b183850702 0xb3c45583170c29 0x277c1c2827116fe 0x17cc41a89db10c2)) (q (w 0x19ec72483631366 0xcbe4d9845308ee 0xcbc45c850d1ad1 0x19c2df80ca93b7) (w 0x264445286e1043e 0x1c8c03f817d0c22 0x368c403827719c2 0x10e441a85e705a2))))) (q (q (q (q (w 0x22e428689b30be6 0x61c20384fc80cf 0x88408381a7035e 0x26c1a38b670e46) (w 0xaf46d1880719c2 0xc0469c830306c2 0x17cc21c845300ce 0x19e45c850d1366)) (q (w 0x34083808f02e9 0x264401c88a4830f 0x44c0ba8037006a 0x61c39144079366) (w 0xbf41ab8bd8830f 0x26cc4c888a5043e 0x61e203818693cb 0x27940c38907100d))) (q (q (w 0x213403387cd16c6 0xf9453540679172 0x6bc18c837707d6 0x25413b88490996) (w 0x2d4c08987cd010a 0x23446d18745100e 0x4c40a086bd117e 0x143421c883500ce)) (q (w 0x244c34b40679172 0x14b409887471046 0x201c26e81bd1a5e 0x10e417482c9119e) (w 0x22e428689b30be6 0x61c4ef8066830f 0x19e19789db0fd6 0x26ca0c3c9911149)))) (q (q (q (w 0x375a033c0670302 0x19fa0c0c7cd038e 0x2b74300882716ba 0x1fc0428723128e) (w 0x223c0c781750302 0x1c720c0c80700ce 0x129c3ed817906f2 0x19c4478181116a)) (q (w 0x10942f48af48303 0x19c674888e831f 0x395a174c1811cae 0x63e0bc817f031e) (w 0xcbe042807f0e45 0x14c2203cadd1475 0x50c39146979c02 0x4740c7471d828e))) (q (q (w 0x23c25d8b24831f 0x2cc422280371806 0x7340c0889b129e 0x4740bd818f03a2) (w 0x1fbc589817a8303 0x395a0c0c181023a 0xba20c0c18115b6 0x604251889b13aa)) (q (w 0x13742a04181823a 0x6044478bdf031f 0x226a174c1f905e2 0x604447806712ee) (w 0xba617488b50fdf 0x6e43f7882f1169 0x201c0c0888f09ba 0x201a3f7c2e9022a))))))) (q (q (q (q (q (q (w 0x129445a8115031e 0x46438e87ef02fa 0x226c17481091626 0x63e0c0888f00ce) (w 0x116421d843d09a5 0x308c29442e988ba 0x1fbe30487911236 0x5d408a84dd100d)) (q (w 0x2652413c181111e 0x1fbc41380570592 0x223c033889b028e 0xd439147ef8302) (w 0x5242ff8822904f 0x19c44d87ef1386 0x2d723f7c181111e 0x223c033889b0292))) (q (q (w 0x270a3f7c7ef0302 0x12940bc817d1b26 0x19c44d87ef116a 0x226c0a48181111e) (w 0x1fbe0c0888f00ce 0x2c9422688271bb9 0x2d8c61948278932 0xeb4368849b1bba)) (q (w 0x213429889cb0ea2 0x140c03481b9031e 0x1fbc0b4816f104e 0x19c44d85f1094a) (w 0xcba0b7c181111e 0x226c0b4816f1202 0x1fbc0c0888f00ce 0x39841064169916a)))) (q (q (q (w 0x2c1428188a516c6 0x1d441d686d1092e 0x1f3403d853314a2 0x45440384dd03a2) (w 0x6e40c7884d02f6 0x19c44d84a50fde 0x5a40a48181111e 0x223c033889b116a)) (q (w 0xde433741698302 0x63e0dc882e82df 0x73440384dd02d2 0x5a63f78181111e) (w 0xbec39180550711 0x9c441f83168303 0x18543b3816b070a 0x17e46fd8929130e))) (q (q (w 0xc5a1c4c67b06c6 0x18540b583850472 0x19ec1b185f9130e 0x1eaa0b5c8ab162e) (w 0x8e61ae84e7125e 0xc2a18bcca50671 0x19a2185c52d037a 0x18ec29943398a1a)) (q (w 0x2607d893b0012 0x1943fa850313b9 0x19e407d88111962 0x103459088ae8937) (w 0x381231dc62b1022 0x132c31d89270a82 0x17dc07d86790936 0x126e289852881f7))))) (q (q (q (q (w 0x246c32186450ae6 0x18ee3c4879111ae 0x246c2948b510b89 0x1c8e3c787790f22) (w 0x215c3df81c90d39 0x171c0f38cb68d3b 0x1b4429c8e131cd6 0x1de43c88a1d0f26)) (q (w 0x1a7415f883b0f1e 0x1f6415387911236 0x164c4c0880e8d3b 0x190c32285c90c42) (w 0x16a410385568f57 0x203e1d783d88fdf 0x115a413cb431c85 0x278a41fc4db0872))) (q (q (w 0x36ba45fc7470b96 0x272a249ce970926 0x10fc48c4901875e 0x23f43a249078a0a) (w 0x16f450d867491fb 0x9761de825c9233 0xf3e1de83cf10bd 0x299a493c21f0ea5)) (q (w 0x136c26e88611c0a 0x122c5fe85290996 0x524476891b0f92 0x18242b487870f22) (w 0xf3c3ec881110aa 0x122e43183bd10be 0xea423984cb1091 0x17a410f87530236)))) (q (q (q (w 0xd5c54c830105fa 0x14342fe88bd17fa 0x2cf4430886310ae 0x217c1e787d902ca) (w 0x246c2458539077a 0x180c3c3879111da 0xc2a49dc3bd10be 0x10dc48d84730996)) (q (w 0x216c3018b110f22 0xea41de885f0a1a 0x59459e886110ae 0x21d408d83bd10be) (w 0x122c431893b0262 0x1a920b2c3cf0fb2 0x1d4a185c57903ea 0x113c29f81f50432))) (q (q (w 0x8cc2f382d10af2 0x17f42a88811123e 0x86610b81650cae 0x9d404680371bd5) (w 0xc2c11f8ead0576 0x15e40318d1d03ea 0x204410c82171b5e 0x2874520408d82ca)) (q (w 0x5946d283ad0f22 0x1f6430285391076 0x86604683bd10be 0x8ce0b284631521) (w 0x2a7468782d30ea5 0x87c11681e70a96 0x1f411986f3040a 0x20ec2fe82190b6a)))))) (q (q (q (q (q (w 0x1b442b481650a72 0x217c3ec86050f26 0x16ca10cc08d077a 0x3a840b080ab0666) (w 0x18cc318813116fe 0xb442248a990636 0x17f440887530122 0x23441d807d0a72)) (q (w 0x5942da85b70fb2 0xc1c0988a888467 0x77c6878ea10816 0x4c3ec81650bfa) (w 0x2b842788acc83bf 0x57c3fa81b901c6 0x204409c8b9f02c2 0x18c44fb825f0577))) (q (q (w 0x16d411981df088e 0x1ad429c85630b6e 0x86411887bf00fa 0x1e4c368878f0ef2) (w 0x1f643028791143a 0x20440b2885710be 0x23441d83bd0ad2 0x343c6e48ea083bf)) (q (w 0x64c0cb8ed08433 0x18fc32089370fea 0xef442f859103b6 0x2cac2a6419790c2) (w 0x18c450d8219032e 0x79c1538a990c3a 0x8b450087530122 0x15d4102821d043e)))) (q (q (q (w 0x235c29c85fd03be 0x8c43df807d0f12 0x1e4c368878f0ef2 0x2cf43028791143a) (w 0x20440b2885f0fb2 0x23441d83bd0ad2 0xcc38587f48123 0x18fc0cb83270996)) (q (w 0x35b4184862310ba 0x1534345859103b6 0xa9c15582af0d76 0x8b4500886b03ce) (w 0xf842da8575040a 0x1f4430853910b6 0x65e1d4801f001a 0x58a0efc4ad08e9))) (q (q (w 0x77c0718033147e 0x15a420684030d3a 0x217c30287930d6a 0xce3ec807d077a) (w 0x27dc184843703dd 0x8b410280a1136e 0x14e42a881e703fe 0x77e2718d1e8143)) (q (w 0x3a842d082530575 0x2842a681db0066 0x216c04883a9032e 0x235c35a85390bfa) (w 0x1f43c388d10f12 0x1e3c3bc82310f7e 0x1e4450e87930da2 0x217c3ec8b3d0c0a))))) (q (q (q (q (w 0x15a4408816510ae 0xce046883b077a 0x287401983ad1481 0x23441d86050f22) (w 0xce1de885f0fb2 0x23612f8a1b13ed 0x2a441f089bb13b1 0x36942b783ad043e)) (q (w 0x287429c81650bfa 0x217c59e86030f22 0x10a43264091877a 0x2860b280910ace) (w 0x28454881451b09 0xcc0b280910ace 0x28616888aa8123 0xcc0cbc8750ea6))) (q (q (w 0x2442ba821f02ca 0x8620f7c5390bfa 0x18c450d821983fe 0x4c4455422d9022) (w 0x234167843711f2 0x204442b82190b32 0x15d410e81ef045a 0x217c2b485fd0122)) (q (w 0x8660b28539077a 0x86422384bb08e5 0x46c1d4822d0cea 0x15a4019816503de) (w 0x2442ba821d077a 0x1fd20f7c5390bfa 0x32743df81bd0db2 0x140c21184311a56)))) (q (q (q (w 0x2c7210cc3bd10be 0x286c23981ff0996 0x86433a85e10c3a 0x1e2446b88110752) (w 0x217c30187911236 0x7bc2088197077a 0x2442ba821d043e 0x21840b285fd1022)) (q (w 0x15a40198539167a 0x3a82048c3bd10be 0x1d4c54c8631067a 0x14e42fe821f0ac6) (w 0x2346c281650b6a 0x16dc2b485391022 0x21d41de81650122 0x249c18341978066))) (q (q (w 0x21d40cb85e90892 0xef42b480330bfa 0x65e2c885c08067 0x2c5a0f7c3a90a8e) (w 0x14e42f481ef0ac6 0x180c3c787790b46 0xcc1de885f0ad2 0x15320f7c1650122)) (q (w 0x7bc04681ff032e 0x1e3c3bc80330752 0x2442d185b70c06 0x217c40885390ad2) (w 0x1b8a019c165077a 0x136c5214091877a 0x65e30487911236 0x217c3ec80fb10c2)))))))) (q (q (q (q (q (w 0xcc0488855077a 0x15ac33a409182ca 0x372c59040fb893e 0x1f242f181ff01f6) (w 0x20444558ddf1b0a 0x52429c81650bfa 0x249a048c0330122 0x5944558d8505a2)) (q (w 0xd8c01980910a6e 0x4dc073403382ca 0x289425f816302c2 0x301c62f8b9707be) (w 0xa242ae4091972a 0x2c3441940e7850a 0x335c43141658c06 0x2ba409882051b0a))) (q (q (w 0x143c0198859161e 0x2cf443086070f0e 0x7be1de885f08ee 0x132210cc2a51a55) (w 0x246c10c822d89b6 0x215430182198f22 0x217c0f788570012 0xa142e24233877a)) (q (w 0x31a431d87790b52 0x2efc30283210f1e 0xcc42c8851057e 0x1efc1de885f0bfe) (w 0x215426d86370466 0x140c0f788570012 0x8ce28a886306c6 0xef442f81970fb1)))) (q (q (q (w 0x16342f183168577 0x377c4558d85093e 0xb4e1b185ff0292 0x145443182330576) (w 0x215c00488550a06 0x385c42a423383de 0x8cc0f788570012 0x31845a788628467)) (q (w 0xce01988590292 0x1f64048c1c10121 0x8cc43082a50066 0x1ad44bd88ed1236) (w 0x9743c987870f22 0x2442a885110b6 0x1022019c1ef10ae 0x73c3fa84dd0372))) (q (q (w 0x2442a80330f7e 0x972019c1ef10ae 0x2442a80330432 0x9c2004c1ef10ae) (w 0x7ec2bf403384ee 0x184a0f7c5470a9a 0x99c2c042198b2a 0x97636584868467)) (q (w 0x792152c3eb112d 0x7962e085c504ce 0x38ca075c0eb1951 0x4241754267885a) (w 0x101405142bb859a 0x1c5414f8ab5017e 0x2e6214fc6870682 0x19ec183c89d142a))))) (q (q (q (q (w 0x47444284dd01c6 0xc2e08a87fd037a 0x38c1858ab9060d 0x42423d829f06ae) (w 0x221426e882103a2 0x1ff408c81bd023a 0x46439f8b69022a 0x19f41c0429f8212)) (q (w 0x11e43574307868a 0x1a1c004430b95b6 0xc6e1a28008862f 0x602193c3f71469) (w 0x317443384070222 0x7e441a8d9f125e 0x38c7604181818a 0x201c41a868717aa))) (q (q (w 0xcce0b487eb183a 0xb2458b8b811171 0x1e4c3688be6867b 0x38c17681e70c12) (w 0xcf410281690fd6 0xd841648b49114a 0x2fea199c333109a 0xccc760433d8222)) (q (w 0x307440381690fd6 0x11cc70f85008667 0x19ec2a186310e2e 0x307441a824f1c16) (w 0x22e2127c2c905da 0x53c224824f150e 0x5a43f581c508ee 0x229419e8c1d100e)))) (q (q (q (w 0x2d245a38b430436 0x17cc164825306c2 0x36c5b4424f916a 0x20d41278b2f067a) (w 0x36c17f424f916a 0xccc45a85f3049e 0x2f5a127c2c9106a 0xcce44d82c919ce)) (q (w 0x226c19980db17f1 0x223a127c835049e 0x9c049433389ba 0x2e6a013c26d032a) (w 0x3c00440938a42 0xef65608abe84db 0x36321e7c147014d 0x3a641aa44078592))) (q (q (w 0xa44653825304b6 0xbfc4138aad1c86 0xa462fc83630fce 0x28c02a84350175) (w 0x123c565814f1c3e 0x3a64129829d05fa 0x2dfc2178dcf0b7a 0xb3c1a78e0b130e)) (w 0x1f9c14885e305a2 0x28e33d85f906c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,548888),(3,14966267936),(4,1474612),(7,1892533),(8,119860593524869),(10,163),(11,119860593524871),(12,127008022872199),(13,119860593524883),(14,9798992004),(19,1207024627612819469),(22,139649050722388),(23,118208641155204),(25,77380661402791737235341469),(28,136904701411492),(36,732949363068038787095003955209),(50,77380661434359819607441570),(51,138546787311701),(56,10330415394599735599109),(59,1711436584051908637),(70,77077544414123639885365410),(72,12987768894067009142809),(73,9408956492909435781240),(80,17113989267),(81,77078208514908198861471889),(83,8523368657784918950023),(92,62871743399174749788635270),(97,9187478468785342161058),(98,139102516093015),(101,1121527164670107874),(102,1153014424212316313),(103,99516339626118),(105,69823546729544850930417811),(106,9372081034555299414190),(107,68727597170717),(108,4686035996356250959901),(109,12819275938),(110,7859051652060552429701),(111,1044962122311327879),(112,118207835963539),(115,1612345296145489967),(116,9187437903399185727636),(117,17613995112392062015314716584002502660),(122,1144052852273684565),(125,42374213577181429352227435052864430230),(128,32039855025580842439712786),(129,25388475337673277540712452),(130,1143983580826493013),(134,1139528367697231896),(147,14429765779),(148,16979255381),(149,954862087519273109),(151,117110136447129),(169,314473646016428494198350749717),(170,68727597146129),(171,106398091176271093642747929),(173,2582688299252784988168),(178,544992185599803414),(180,138550613057660),(181,1148554806123839641),(183,77078245480477031539384481),(187,1387137825576951828),(192,7859128219849878085719),(194,262466865186185465618499870747),(195,1135033558458400855),(198,1116985623434682453),(199,10805518428),(203,68727597604889),(204,3394345040695296950284),(209,631423777459952433327488295118),(218,193522167414847),(219,10939957300),(221,8523816989),(234,15386372553602887204914),(235,27381252195),(236,9187519004480455909527),(237,16913375373),(238,1121518367436087446),(239,193522435334169),(240,127005539639431),(241,117110136397977),(242,111225234165655549600137232),(246,1107981177388810390),(247,9150648036531002441861),(248,445709195115306919975552450692),(251,68727597604896),(257,810742502202318980),(261,32038674249289998237229062),(262,60479448154144),(264,1135024764311281750),(265,76775349875229979190026406),(268,202318528487465),(272,1035923583082487942),(276,186922681524277),(277,1540298698364862486),(278,193522435792913),(280,13578280981672371757073),(281,4575283464424686755886),(282,17114833069),(283,815235655193903188),(284,7047417435764412186757),(285,972895727750684807),(292,950326048137601046),(293,876630),(294,1589817401732931613),(295,1135024216233803900),(296,37480611392548597035008028),(299,14647097636781151133702),(300,9445872495753772212377),(302,846799349549354964180848394249),(303,102266259734690),(305,138553297854620),(307,15436669071),(310,1892404),(311,4686035995259021262880),(312,9445881518895475720336),(315,1153010575787401361),(323,1720444882952527919),(330,9408947465916085747874),(333,13825794191),(335,75263528292709869007544406),(337,16040190086),(338,9445881518899636977883),(340,14610298719827592028177),(342,1387177408666705956),(349,103366240968851),(361,1148539965199941785),(363,423388948212629524),(368,66526158282805),(370,136903493230745),(371,8523816992),(372,102762605791365006471888902),(381,11745435798),(382,12752044182),(386,547233879157993619320214716549),(387,1139547607674560672),(389,1107989974085738582),(390,8120926295),(391,563006584109310034),(393,126035017979635242799374362),(394,140203235917959),(395,103915527094324),(396,66498963579883003948712076),(397,16980090932),(398,68725181423645),(399,136904701190294),(403,1711436586065436741),(404,14905446626656480772125),(407,9297848144166682435708),(408,32038784983802034472189980),(409,1135023662652170269),(410,5050891985501732191076794517225604),(412,1720444885033213999),(413,1107989424330055842),(414,9298118379386046562428),(415,76473782525628771802038429),(422,118210050703510),(423,1148555360644874430),(425,1139548159443574941),(431,140200551743650),(436,12819275953),(452,140204443975833),(453,15054200538293124767792),(454,1788117074863382532),(455,109414159007879),(456,1720444885033271375),(457,887298196832829572),(458,65289927088808932613865604),(459,950348591616016516),(460,17114243207),(465,1459212463857246212),(466,262472003194750851079660224556),(469,116561924366468),(478,14094924830806597419078),(479,12102532341912853659716),(482,1333088032240312328),(484,4686022493256701829161),(485,126457663250566),(486,126458401448087),(487,8523368657784918974599),(489,990910679572709509),(490,74356907868128915442892808),(491,129757942677603),(495,15053020595190753755202),(497,923326993851793540),(499,202314233544749),(500,932334193106534532),(502,972894628037730454),(503,7896021699202881994838),(504,136903425990740),(505,65894242622850078675615876),(508,14020088496555383365692),(510,74959156740741644247777333),(511,56630687506454),(515,117110136406169),(521,7895909108658213396501),(524,76775866388575340004229286),(525,227057674674255),(526,66498779337617298539855896),(527,69825901346903),(528,126457864577158),(530,7969952822022145908869),(537,2150158270771006118223683747127300),(545,76170222797047273213313074),(552,981902380739747986),(560,63477573991950504935607605853692813374),(562,50583374045209),(564,933481146750405785066582310937),(572,84122774044758),(573,7895895594564756512854),(574,1720444884026638383),(575,9334863232799689334808),(578,77380587629352083225354397),(580,118209446748295),(584,14228693133),(585,9408961000907243970729),(586,954846144130785364),(587,999917878962077846),(589,23623073871),(590,3121521),(602,9150287705672744869909),(603,779206857906569349),(604,126035018123768025208995866),(606,76170296588540364503351444),(607,1787965337627672585),(608,121508518387858),(610,122608030015634),(611,7895967656007152246870),(612,23623073809),(617,32039855016569794759639046),(618,684628515542695960),(626,1711554783766814797),(627,12819202210),(630,2515281262251981731506388558430236),(652,188022595969049),(669,8707908162161353302184),(670,138005219623078),(672,8120926237),(674,1783483730447679532),(679,792728653515767944),(682,8120926233),(684,616559730800388944996412424328),(687,8486502191235264528531),(688,42374213577182033815137242367451644038),(690,1148557008704086178),(694,1139547059529613432),(697,4612240021110173220910),(701,563016480049299507),(704,4575283464424686731308),(706,10330559516384881221654),(707,463922444504399894),(708,115465033918169381509677135),(709,2535563671855190644037171483623468),(711,66526762410013),(715,8032745365302281415640391833042985),(719,105015374389413),(720,138554371571884),(728,314470321470415540720478142508),(734,131407076245678),(735,139654017433774),(737,6896328783197754171519024765239302),(746,1878068121400131634),(774,463922444504399897),(775,911156513711604122249974988844),(777,202317387636777),(781,810733705035423879),(788,17114833118),(791,732949363068061302342146899973),(794,103366240927878),(796,17114833134),(803,1477358804298989638),(805,886442146226130697281895981126),(806,1148548761762906278),(813,140204444467350),(816,1139540462795194525),(817,11990861078954968186946),(818,940872212810493491212571754525),(819,9187514495383337353363),(820,1720444885033271343),(821,623987674226953477861527462021),(824,1153061708313116862),(825,1720444885033214014),(832,1107982826454958230),(833,153933305774088),(834,1769950938648330244),(836,1787965337157812228),(838,1823994134176776196),(839,1842008532686258180),(840,4612109404626821054484),(841,15385147558008749203476),(842,22079856665),(843,119696643127105574178144288),(844,62870636653085369849487502),(845,3547445),(848,3547409),(849,124826092160020613624643610),(851,911161349673150516294876413981),(852,933481146750405785065978273800),(855,135252682383510),(857,3514649),(858,3547417),(859,136905774579798),(860,3547421),(862,9297848146915528573052),(864,3252519),(865,139104932782233),(866,15385147558008749203492),(867,1148557009912176828),(868,9445872511697697489056),(870,3481897),(871,1878069769794920477),(872,3547433),(873,2515288693821337065024921461604380),(874,102770058275970783923052564),(875,14499618272979467206722),(877,1842030525603495980),(878,423388948212514836),(880,127558852403350),(882,37480722203628425615786028),(885,633902378359595182179011248316),(886,8117540287059971874949),(887,14942340130748496445506),(888,9371648634557662142485),(889,127558852591782),(890,123314344715807602564980802),(891,193522570067993),(892,66498779238544706290983045),(893,76775866388575340004491462),(895,1787975236655292420),(897,3252551),(898,140754603008175),(899,1472713363241877508),(900,1540300897656692758),(902,59378191638545),(903,7600851279873414643848),(904,991299),(906,105016045478050),(907,9445881505702007373986),(908,563017029939593276),(909,17114800297),(910,9298127371192272715900),(911,756685010740740136),(912,74357424381469331744276617),(913,113950667464191551111659568),(915,99517748904069),(916,9482599322675955548296),(918,4612100396326377136148),(920,1661854653530554376),(921,572025877991956500),(922,972895731307806868),(924,1540300898461999186),(925,77380661434359820144066734),(926,1143994578694602878),(927,963850593599782998),(928,139652943814862),(929,1035908187637710950),(934,17114833103),(935,684627416702812184),(938,972869339471618183),(939,127006345101462),(940,8117549295912521187534),(942,3449191),(943,127558852419759),(945,465521675725580317569332691084),(946,9150346253019401756792),(947,140204444532886),(949,15089733919008555704326),(950,140204712411296),(952,311994441502579288907440308268),(954,563017031013466204),(955,968391028141875336),(956,3481969),(957,14429741209),(958,423385097774112793),(959,262470492037476332790977060868),(960,68725315903513),(961,16980582616),(962,1148557005348421792),(965,9334863235002068312151),(966,77380661425339424065208480),(970,51177427936563469212387987540404125700),(971,51177427936563469212387987541813526534),(972,1117012568181407864),(974,423386198426517526),(975,887298197302730884),(979,315269567779880968),(980,1116976830361927800),(981,63145591211937754316735512923355955244),(988,15053020596840490975298),(989,1139547607070408852),(992,68726389661781),(996,127005137059990),(1001,1153061709319610556),(1005,1153058408100176025),(1006,124832438024648248009474088),(1015,1612345298024521769),(1016,8120885265),(1019,1540278906014343187),(1020,1540287703248216083),(1025,945862663279975253389777682526),(1029,4612068857384486019092),(1031,180325746073608),(1033,113949376025419322718085190),(1034,1148515773058400406),(1035,196821105041475),(1036,7859069664260307075112),(1037,8117414155484079988869),(1039,544989986912116756),(1041,135252078149780),(1043,9076874571032630280360),(1044,9371914347487110922366),(1045,563017029939535932),(1046,1531305793096949837),(1047,8120926240),(1049,1540287703248683030),(1051,1148538315932745878),(1052,32040334654437557770166290),(1055,1531292598621872196),(1060,193522570068055),(1065,153933305790481),(1079,756688860172288040),(1080,1148557009911980194),(1081,7969808679346279424133),(1083,9445881480412166070425),(1085,1116972980930379896),(1087,414353707854143508),(1089,1788109377610809414),(1093,911162256884069097326898675778),(1104,50583374020633),(1109,17114218646),(1111,9408979025751449460898),(1113,9408956469815530389624),(1117,1540287703718486098),(1118,1720444885033271358),(1119,1589839394113216572),(1120,1148557007630491810),(1121,193522435842135),(1122,1720444882952806462),(1123,12148048020),(1124,56630687637529),(1125,188022327394326),(1126,11363577188362316300313),(1127,99517748977817),(1128,3383639),(1129,32040297616812779986280454),(1130,1481735960290443286),(1131,3416445),(1132,3121505),(1133,563017030879133788),(1134,9076798001593164652711),(1135,1071984270166614182),(1136,1720444885033345086),(1137,1540282755446104086),(1138,1153061709319864540),(1139,9445872497402972487837),(1140,990910129816895621),(1141,77078245480472634096861318),(1142,3383679),(1143,1121531561642598565),(1144,11363757328498918924313),(1145,188022327394329),(1146,1148557009912430812),(1147,17047478477),(1148,5172633493308538060473234124062742),(1149,8523251549347844898961),(1150,106691504051670805502959625),(1151,140204712886460),(1152,423386199030497288),(1153,141303955308668),(1154,140204712886453),(1155,414381199336194080),(1156,115465034386579482186080343),(1157,572024229798330400),(1158,7969754636150751002757),(1159,141295700902008),(1160,572024230133948510),(1161,3416405),(1162,1044937379474096264),(1163,1153060609606656157),(1164,5172623584951930275257692554887330),(1165,3514721),(1166,235851553144864),(1168,115465033918161135642271766),(1169,13024261573393068515350),(1170,127557644492933),(1172,17181909223),(1173,689132662241525788),(1174,7637744768020833730696),(1175,102266461036706),(1176,186922681647181),(1177,16712007896),(1178,9150274193224595308596),(1179,7637744766371566289032),(1180,8120745992),(1182,27649622048),(1183,262470492037476332793191841836),(1184,1107983376210641031),(1185,17181909208),(1186,193522570068047),(1188,10330415389651463372805),(1189,3088693),(1190,9445872497403912011936),(1192,140200484683926),(1193,104464947290247),(1194,135252682129555),(1195,1787965337627713540),(1196,77380587498732848208527522),(1197,544953148775759889),(1198,17114325164),(1199,3416373),(1200,3136315820688974168093),(1201,5030423856781230768170588828778516),(1202,14351958738799039660036),(1203,981897982155833478),(1204,414377899525931028),(1205,563017031751475260),(1206,3514709),(1207,180324604911623),(1208,1134990675222896664),(1209,1107983376412098722),(1210,3449209),(1212,10470162465),(1213,3383655),(1214,210015244476478),(1215,119311441748134),(1216,33551491928950896100589612),(1217,126033652911562739270451205),(1218,1819512527466643500),(1219,17114800344),(1220,69827176488985),(1221,572017632124321840),(1222,990910679572783251),(1223,115465033918152339079282710),(1224,8523669591),(1225,972877035851686024),(1227,8597155632980245651604),(1228,1139537157682937943),(1229,1153060604640207001),(1230,6198664521646495924264),(1231,37783433282875301464145940),(1232,1711436586065297437),(1233,628947897455209185317330993286),(1234,77682819070750989487849650),(1235,103365838430368),(1236,38388006850642804537008153),(1237,1157562007659987028),(1238,1139514621721690274),(1239,7969714102104837128325),(1240,544964693916327958),(1242,235853767737431),(1243,631419243840446821342454792354),(1244,22884679688),(1246,136904768676053),(1247,15385134050510213890067),(1248,3449175),(1250,3449161),(1251,51683221078024),(1252,23690002440),(1253,51681744388104),(1254,9445881522749001547998),(1255,1711436586065240109),(1256,32039670540121858879045636),(1257,2150190453584585897409895756611588),(1259,262470492258846274375257702404),(1260,1135034664614461636),(1262,8120942621),(1264,68727664787533),(1267,563017029805113376),(1268,9298203972522273767557),(1269,23623360537),(1270,1139538264241840292),(1271,12148162733),(1273,4686022485559986339872),(1274,27918041120),(1277,25703465052),(1278,27649622108),(1279,463922444840394834),(1283,1711437685778645084),(1285,1531270608053510173),(1286,1387199398496583700),(1287,8707908162161353228429),(1289,11363757328498919055401),(1290,17047404639),(1293,1148555905367113890),(1294,3514697),(1295,1116971880478351369),(1297,810733700538114069),(1298,14610298737421724516418),(1299,114860497212360430753120276),(1300,140750106255527),(1301,13909259409475521249300),(1302,1387141674538803220),(1303,2150158270771006118232479840149510),(1304,193522570068000),(1305,1261090910939324436),(1308,17181909161),(1310,10330415389651463487507),(1312,180324604911641),(1315,8377269068686499480202566817071126),(1316,140754200223957),(1317,1612349146651058246),(1318,60480388055072),(1319,59379802308640),(1320,50582232760328),(1321,23690002500),(1322,15384967400829044949012),(1323,103366241173637),(1325,24696447015),(1326,3481929),(1328,1860056472005361702),(1329,762637562979131893020652642354),(1331,1139548159443697837),(1334,92368640614409),(1335,9445588745336875384989),(1336,1860056472005361751),(1338,414348759582015496),(1339,69824827482120),(1343,135251877028009),(1345,124830114018639879542071318),(1349,4685887373722203504672),(1351,15237506057473788264470),(1352,117661570228358),(1354,11363433064927097757716),(1355,1720444882952806479),(1356,1126035161941188755),(1357,68312426258419626032734356),(1358,1044959372659425413),(1359,15790975927630359339028),(1361,9445588749185166082193),(1363,23018913800),(1364,136904768675993),(1365,12544348967910376710164),(1366,77380329289352912798367912),(1367,534840877759355328885328756868),(1368,122060220833945),(1369,572025877991956550),(1371,37782953658532082238308398),(1372,9445881487009235861649),(1373,193522435866701),(1374,1153060604975915181),(1375,1720444884832018526),(1378,572025879535534128),(1379,1589793210597842966),(1380,136904701427878),(1382,66497856833787026402869393),(1383,37480722203628425615786033),(1385,12617949317),(1388,1117010915222388856),(1389,12147957893),(1391,9150431836805820104824),(1392,103915527094429),(1394,139654017376430),(1396,1860043277261791270),(1397,128452943622030072050450498),(1398,210015244378174),(1399,9408965508355497230498),(1400,16040730828),(1401,131404391637142),(1403,1153018272503038109),(1404,1139541010336301218),(1405,9335169515514951745656),(1406,963853893275656326),(1407,23623032857),(1409,972865490711134341),(1410,16711999704),(1411,855787295105851537),(1413,572025880273715260),(1415,544992186069606422),(1418,50582098542600),(1419,17114218662),(1420,572025880273731646),(1421,103366240837765),(1423,1035944471051493460),(1425,9187514498681872752846),(1427,1044959369370869893),(1428,74961296977421648721526920),(1429,22013321224),(1430,124257968726189),(1433,1720444884026613847),(1435,180324470693905),(1437,118210252030105),(1440,1612349146651090982),(1441,135255970693295),(1442,1153061709319389359),(1444,127006345150639),(1446,3375225),(1447,14094924843452591824990),(1449,23623360529),(1450,140749233717398),(1451,8120885273),(1452,945897420524478472484675240030),(1453,684626311486185496),(1454,17114243222),(1459,6494006103054195196039),(1460,136901949825159),(1461,38387453520385336395939878),(1462,139100905914530),(1463,4612109403525161943069),(1464,1135011022027219100),(1465,9445881522749001416894),(1468,138004548583588),(1469,136901949825174),(1471,102266460979345),(1472,69827109380183),(1473,64079746868077093224218708),(1474,193520221249568),(1475,56630687563798),(1476,14094852773213029195798),(1477,3023129),(1478,1116994974048518160),(1479,544961945942654984),(1480,186923084324932),(1482,193520154091552),(1484,38386863175028232815902740),(1486,633902378470284645574051872888),(1488,1022438075987951764),(1489,633902378470284644474674446456),(1490,1148557009710989502),(1491,684616420914790424),(1492,140754603163870),(1493,53199119357155448965939336),(1494,210015244501051),(1496,3014763),(1497,1261030437799796758),(1498,959382182504931349),(1500,544759510679549847462585974924),(1502,208924121587772),(1503,1135043458157117600),(1504,56631023558738),(1506,1711436584052031547),(1507,1711436584052023325),(1508,9408965508355497582782),(1509,1720444884831576111),(1510,66196437058138960729112723),(1511,140204713017532),(1512,66498853138074699540144136),(1513,9445881522749001294014),(1514,12617949332),(1515,1135025313731870844),(1517,1711436584051941421),(1518,10330559509787811454981),(1520,16980025492),(1521,1261025489527685125),(1524,16980025508),(1525,210023767433310),(1526,544953148775776276),(1527,990910129817288852),(1528,108312969494662),(1530,990910129816248341),(1531,69827377963070),(1532,118210252152982),(1534,1720513056432185438),(1536,1720444884026376251),(1537,76170370389032406965518484),(1538,56826646987983072070380302455355416580),(1539,193519751372832),(1540,102816216842384),(1541,972894631259168916),(1542,981902380337037398),(1543,51681610170376),(1544,9408947493957323702462),(1545,9076798001594171441302),(1546,1589840494832894014),(1547,1121523315171295384),(1548,28790456352),(1549,306262368525139976),(1550,14295670941),(1551,1697926886695092286),(1552,999917878961684551),(1553,139654889177183),(1555,572025878327296032),(1556,14942434715137905098818),(1557,1121517267924459668),(1563,118211795427423),(1564,423360907108884502),(1565,423360907108884500),(1566,959366236432547868),(1567,486440442976927776),(1568,7969961797884849471620),(1569,3468402263757861158932),(1570,9335178522162772680869),(1574,4686022494356213825568),(1576,66498484090639526938181777),(1578,180324470562833),(1579,122610379309262),(1580,9076770979996205047879),(1581,66526762467360),(1583,23622967328),(1584,17114833056),(1585,1135037412521058476),(1587,16711876777),(1588,42374132388109497791104688624585113638),(1589,563016480049487932),(1590,140204444541135),(1591,140754200223897),(1592,3088737),(1593,193520354926609),(1594,77682671424685821534068818),(1595,572025879401390172),(1597,1035946126090641542),(1598,977398225181523992),(1599,180324604911633),(1600,6604691074943833636904),(1601,1121515609998917656),(1602,9150292209824074612856),(1604,8154032906457613582396),(1605,972895727750684820),(1607,534849642766726968072637399080),(1608,463922444504399880),(1609,9076770959651415163015),(1610,1540298698834763798),(1611,3468402264857372786710),(1614,8120942624),(1615,572025878461456413),(1616,69827377405981),(1617,4686035996356855111709),(1618,131404995559591),(1620,262463237744553761983627837444),(1621,7969714102104837202053),(1622,139104933036248),(1623,38386863143490390436610077),(1624,140204712886429),(1626,1612345298024448007),(1629,609136020532996765652402487430),(1630,8486204891529061244949),(1631,196819494387791),(1632,1720444883556876350),(1633,60479313936416),(1634,8154411191783882227734),(1635,972865490711117959),(1636,9482599335320339251335),(1637,77682671366166519336960136),(1638,563009333223718944),(1639,2150158272886700134584118252052486),(1641,8120942684),(1642,1144000075715551317),(1644,1783520567308533806),(1645,51177427936563469212387985891740778502),(1646,7969714099905612619911),(1647,9371648620261259255829),(1648,5903665252851260727429),(1649,136905037242564),(1651,117110136520837),(1653,9076770979996407218326),(1654,136904701427847),(1655,10939588632),(1656,137997232955417),(1658,1540287703718486038),(1661,9076834016645147377832),(1662,140204712829085),(1664,136905774579814),(1666,9335047910074916995096),(1667,99517748977797),(1668,5838807065),(1670,15235268758),(1671,119861063303365),(1673,562999987039109142),(1674,68724644610080),(1675,8523816985),(1676,1126035162276708530),(1677,990910679573217413),(1679,193520220741657),(1680,14966267929),(1681,1261037034668236822),(1684,1612380482732572742),(1685,23623090193),(1688,1044959372592316565),(1691,1153060608667197597),(1692,135251877003414),(1693,103366241099924),(1694,8120721449),(1695,9335178530960543547549),(1696,1148522370530853014),(1697,544996034964373574),(1698,9076770979996205965462),(1699,9408979005405785194520),(1700,972894631594926228),(1701,972863841443692692),(1704,9076798002144061571207),(1706,1153058410315030681),(1708,9076770979996205637767),(1710,122060287959187),(1720,1126036811544150194),(1721,981901280825409620),(1722,8523669571),(1723,56631157776451),(1724,572017632124321824),(1727,23624130592),(1728,9076798003793396162710),(1729,2031683),(1730,17114120342),(1731,68727597678621),(1733,127005539770518),(1735,1153060608667254963),(1736,1153061709319946447),(1737,972895727280791687),(1739,8117549295912521154708),(1740,136904768659609),(1741,1139547611432919193),(1742,139104932765849),(1745,423385099720368157),(1747,7822122094977765023765),(1748,4686036004055584251936),(1751,15503769769),(1752,180326148710470),(1753,14021002745424701399110),(1754,4686036005155095937056),(1755,4686036005155095879712),(1756,9445872513899606540469),(1757,954848886466486293),(1758,981897982155882520),(1759,77380587633858430155210914),(1761,1711437685778194461),(1762,1157562008867946598),(1763,74961296977421648721526932),(1766,1153060608667312285),(1767,16040902799),(1769,8744747577974843482260),(1771,8120885280),(1774,116010624778388),(1775,118211661512857),(1776,572024230268076064),(1777,572025879065755680),(1778,1130524467044843668),(1779,136904768684247),(1782,9187437930889862357145),(1788,4685896379820604104724),(1789,140754200477865),(1792,14610298740171107565634),(1793,5838675988),(1796,1153061705090981983),(1797,1148555360645005502),(1798,136905708208297),(1799,9298203972522206658692),(1801,1333091880732491801),(1802,315269567779864584),(1803,193522435866709),(1804,193522435358749),(1806,761196308224704647),(1807,14967029965),(1808,193522435727392),(1811,24698019948),(1813,1108003717779865753),(1814,14161526950),(1815,972865490711109768),(1818,126457663250599),(1821,23623360604),(1822,23624147036),(1824,17614096554156082120614521895129235460),(1826,1004424227167240348),(1827,8120942609),(1828,1148554808540168344),(1829,180326819881028),(1830,7859033637662579933320),(1831,131407076188334),(1833,8707908162161353261224),(1834,116561924366485),(1836,1711437685778645052),(1837,5903665252851260653701),(1838,1720444884832018511),(1839,7859051647112414560389),(1841,1585447393909014536),(1842,2576128490155799620174094440710188),(1843,6003845802397697481859374094794756),(1844,46525130010744942251767831227258896409),(1845,180324470693913),(1846,3088491),(1847,69827377963093),(1849,8120942617),(1852,1711436585125765173),(1855,1720444885033345118),(1856,24696963117),(1857,519972560299795235629874907678165122269228),(1861,207266331344973),(1862,9408915964910768808070),(1863,1612356293946564646),(1864,1153060603028578328),(1865,1720444882952626235),(1866,1783483730447704105),(1869,193520220741649),(1871,111234678988720772987076649),(1875,1148522921024987298),(1876,1148557008704340130),(1877,1139547060065779832),(1879,140200350449824),(1880,1044931882184417416),(1884,810733705034899477),(1885,12617949353),(1886,202317052117039),(1887,544951499508334612),(1890,131407076245671),(1891,140204712648866),(1892,66522131382292),(1896,544958097047887892),(1897,1035941177349095574),(1898,16510115990),(1899,1387141124380196884),(1900,193524851785820),(1903,15975119076206586167301),(1904,3121273),(1907,959370086871089305),(1910,6641530511650326749316),(1911,140754200207513),(1913,1035913686403563553),(1914,193519214133277),(1915,139648446742561),(1916,193529012518941),(1917,92369446043681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68452e8b2b08e5 0x12ac62b81d30d62 0xbf4098848f02c2 0x10bc2de86eb053a) (w 0x17a41a78e0b130e 0x17e41b181510bc6 0x53e0dc85510cf6 0x1b3442183c50f89)) (q (w 0x1aac358848f15d2 0x19c40b089870a06 0xc0441382050262 0x9c40dc814f05fe) (w 0x5442a880a314da 0x28e33d85f906c6 0xcb450585cb13cd 0x136c29987471226))) (q (q (w 0x226c033888e829f 0x9c628f82a48343 0xa46090810f0039 0x1a42126c24d0a55) (w 0x13c65442a58a1a 0x27cc1958325051a 0x36dc64b80ed01fe 0xa94545861f04de)) (q (w 0x13e26d84390a1a 0x300c2fb851f1b01 0xcb4271857a84df 0xb4400e428d91e2) (w 0x181c4a5828c86ab 0xf1616389be851b 0x10260a6814b0039 0x3962205c1410039)))) (q (q (q (w 0x369a208c32d1dc2 0x2242214c0091446 0x15417e442d8006 0x1d8c0d3444f80ae) (w 0x35646c24463868e 0x12b660e80088917 0xb8a29bc2d11799 0x9ae1958e5904d6)) (q (w 0x226c0d08181049d 0x93e0b487ea8303 0x14fe26d84e30ff5 0x16fa2aec9991125) (w 0x318c2a445638cf6 0x80c2bb85390072 0x164428a88da8acf 0x15ae0798e408ad3))) (q (q (w 0x24cc6cc84a50341 0x87c1c78cec8af7 0x16361f887de871f 0xc7a2bdc57b0fd5) (w 0xcd400d41d983b2 0x2a6406a863118da 0x95412985390bde 0x394a18fc00f0ace)) (q (w 0xa8c06543358b42 0x2ec00585770a72 0x15dc29c80cb15e2 0x76424982128547) (w 0x14e410b8c671b5e 0x329410941d98aee 0xb442268d708927 0x15dc29c80df17e2))))) (q (q (q (q (w 0x27a418f83e88acf 0x158c57283e119da 0x19f400a85770a72 0x2a4218fc9290cf6) (w 0x16e41508ac9071e 0x2c14250831f043a 0xe3c1098a90863f 0x8742dc82a11592)) (q (w 0x32c494867b160a 0x305a109c5770a72 0x1c343e142a182a2 0x29b40b1438f9082) (w 0xe3c22d872f0d6a 0xa8c0d689790852 0x10dc2c8827d04ea 0x152400680370312))) (q (q (w 0x383c2488e550bd6 0x35415088dd0ace 0x276427e82550736 0xfac2178571066a) (w 0x84c2b18ae507c2 0x32c00785ef063e 0x19ec33e85770a72 0x187c2b441ad9252)) (q (w 0x320c3f6854909b6 0x2c1423b8aa90ace 0x95406a89d90af6 0x7642b183e1066a) (w 0x14e40658b43001e 0x19f433d85ef0aee 0x3470742139252 0x3542f5821308a2)))) (q (q (q (w 0xf841f5833504aa 0x3c2f78b430ac6 0x32c0ec831f0cf6 0x15dc494867d0a72) (w 0xf8400589a281ab 0xe44ec827b0406 0x15dc29c85ef19c6 0x36a45b788088073)) (q (w 0x5d40dc81cd142a 0x1644572857105ee 0xdc19a854904a6 0x17bc1d38041007e) (w 0x14e4065800f0012 0x24a433d867d0aee 0x1b842df403f83b2 0xfc707879f07c2))) (q (q (w 0x5400784ab0072 0x76418f867b160a 0x19f42bd85390196 0x3e06a85771252) (w 0x15c437d842f11b9 0x3542c6800f0926 0x19ec0ec831f035a 0x17bc0658b051252)) (q (w 0x2542007c5770a72 0x543cf801d05a2 0xfe35a8a328073 0x24fa065c40515e1) (w 0x4a43fe40d58792 0x309c12741ad8ff6 0x2d220ecc321068a 0x31643d3421386c2)))))) (q (q (q (q (q (w 0x1f41ea81311872 0xce33d803284fb 0x331c0a080850039 0x72c07482a182fe) (w 0x5e2074c117094e 0x323c23a42a18542 0xc7e26081a68547 0xcd627984fb1ae5)) (q (w 0x47e3fd811f1705 0x11b21c7c91b0121 0x1c621d3c4450942 0x2a8a1e4c4cf0c42) (w 0x14ea1eacab91d4e 0x12cc276427584ea 0x19dc03244058a62 0x4600883f280cb))) (q (q (w 0x6e00d801712cd 0xfce2da85211399 0x142c1d788d5101d 0x4600b80108853) (w 0x14b200bc5ab156d 0x12ec00d442f982a 0x18ac33b86c70ca2 0x13cc27d801a886f)) (q (w 0x13bc27a801a88a3 0x10e40a987328927 0x19a0a9c61f09b6 0x22260c1291556) (w 0x12943eb44ef8686 0x21144c888431312 0x27ec73f44f3801e 0x14ee30f84f289fb)))) (q (q (q (w 0x19f41a28db90c29 0x21144c888430be2 0x7141284345801e 0x155c299826914b6) (w 0x1de43a382df05ba 0x1cac489869b12f6 0x3dc22c872f0e4a 0x172c31383450012)) (q (w 0x13cc2e6861d0b92 0x14ec42685a5108e 0x12943eb84a11082 0x3c42289911086) (w 0x194430e84f284d3 0x132c26e87f30696 0x14ec426867d04d2 0x264442184a11082))) (q (q (w 0x191a134c00f108a 0x270447943458b26 0x1f5c2508843076a 0x3c4228841094e) (w 0x128457f884289e7 0x1d2442084a70fae 0xc3c42644f389e6 0x3c42281290872)) (q (w 0x94c38b430f89e6 0x2fe41648cfb091e 0x19ec00780a306c6 0x210c25287d70bda) (w 0x2114134884f061e 0x1c7a134c80d001e 0x264c08a8b1b198e 0x6e413482bb1df6))))) (q (q (q (q (w 0xaec1a18efa8577 0x1fcc4378d4a8577 0xc8439680e3063a 0x1f5c26d82bb0012) (w 0x1ef2187c2690382 0x5fc18780850386 0x9a4190872d01c6 0xaec00481b909b6)) (q (w 0x2ae215dc1c10fae 0x145427e430f8cf6 0x1ef4187884f0687 0x20340dc82bb0386) (w 0xaee26d800f108a 0x261a187cde3109d 0x211418784f384d2 0xaee15d84db001e))) (q (q (w 0xd0a187c7db0011 0x213c00788450996 0x45c151453b89e6 0x264442142a38fae) (w 0x158e00788451856 0x26340dc81c10545 0xaec42082690a76 0x138c6f042a39df6)) (q (w 0x3c42285a50fe6 0x1f5a2b3c84f0c3e 0x14ec2b181171312 0x213c30f82a30ace) (w 0x211415d884109e6 0x12ec59142a3801e 0x32fc174426384c6 0x13ce2e58c4c8577)))) (q (q (q (w 0x9a415187831099 0x14ee1d4873484d3 0x300a2b1c50b0a51 0xba22b3c5e10c62) (w 0x45c6cb4569999e 0x48447445778946 0x1a3c4ab8a3c8af7 0x1ad428983df144a)) (q (w 0x1aa43c9807300da 0xb4c22287d70c16 0x3074004850f1086 0x136c26f87f31082) (w 0x12cc314884d09c6 0x211c41e85030a4e 0x1666134884b0bf2 0x23441d7825d101d))) (q (q (w 0x9763c88a1d0f0e 0x36144558c8102e9 0x28941c6801f10de 0xa84251884304ba) (w 0x136c26f8841022e 0x1fcc630884d099e 0x6e40e081bd0fae 0x23442cc8847107a)) (q (w 0x34ac3de8c9d0f0e 0x182c3c8891b0b32 0x212a12ec2691096 0xb4a2aac2690aaa) (w 0x9742aa87d71c7a 0x212c30587911236 0x295c004455584d2 0x168600188428b33))))))) (q (q (q (q (q (q (w 0x212c421825d0619 0x11c212ec55504d2 0x974427430d8bc2 0x1cc079815e8aab) (w 0x1e4448d8e168b67 0xa1c2e245b58c0e 0x8ec40c42878b5a 0x17be28a85548b7f)) (q (w 0x14a426585bf08dd 0x182c3c8891b0bde 0x128c22282691096 0x16fc0dc82e68b7f) (w 0x16fe134884b0aaa 0x1a6405b80590841 0x2102133c2670136 0xc4ce44218b42))) (q (q (w 0x17be1da87dc8b43 0x1a8a091c1230011 0x133c48341838306 0x18ee25f89488c63) (w 0x22343c50b0a61 0x2dec0044115822a 0xfac28f81a28d17 0xb3616680088347)) (q (w 0x176c23a88ef1bb9 0x2b4c004447588de 0x16b45e585c48d23 0x1a8e0de87fa8d3b) (w 0xf6a352c219127d 0x187c34e46ab864e 0x1e3c3bc878711da 0x75c1e246bb8c06)))) (q (q (q (w 0x169430983310db6 0x1a943448e8b09d6 0x39645038e6d0b2e 0x235c30f86bb156e) (w 0x1de43c3841b0f12 0x1d403786030f1e 0x7520ebc07d000a 0x26142a2868d0192)) (q (w 0x107c33484830432 0x75c1ee843f0a2e 0x23b446887890c3e 0x180c3c787790f0e) (w 0x1f4002807500de 0x75617680088193 0x220ebc6af0011 0xd0400442eb85d6))) (q (q (w 0x47608e800885db 0x22177c2ef0011 0xb5409642f185e2 0x4260848008825b) (w 0x22088c1110011 0x49400441198232 0xb261648008824b 0x22165c2cb0011)) (q (w 0x7f400441f983f2 0x806100800883fb 0x22101c2d50405 0x231c004433186a2) (w 0xd463c280088683 0x221e2cb5d0011 0x26b400443dd957a 0x145e56f800889d7))))) (q (q (q (q (w 0x22352c7270011 0xb545b846af9546 0x1b1e5fc80088d77 0x22365cbe10011) (w 0x2f5400446cd97d2 0x1b8648280088db3 0x22371cc3d0011 0xda400446fb96d2)) (q (w 0x1c2e683800886d3 0x22386c7bb0011 0x34ec0044237846e 0x4be09780088e33) (w 0x4aa38fc8730011 0x2b6c004412b85aa 0x1cae41180088e4f 0x2219dc33b0011))) (q (q (w 0xb5475c472d919e 0x1cd675d80088e5f 0x11fa3a9c8b30011 0xb543c5447f85aa) (w 0x1e1649280088ec7 0x283a3c5c8710011 0x78c004479f85aa 0x1eee16a8eec83c7)) (q (w 0x223dfcee70011 0xe6400447d99bda 0x7c616a81f08733 0x110a06dc0db0011) (w 0x33c004444385aa 0x186e16a861a819f 0x2231ac6350011 0x5a400447db99ce)))) (q (q (q (w 0x1f766ee800882d3 0x22185c30b0011 0x93c0044407880e 0xfbe1f78008849f) (w 0x2214fc29f0011 0xc1c00441818302 0xcf619e8008860f 0x28a08fc11f0011)) (q (w 0x76400440a385aa 0xf561ea800883b3 0x2213ac2d504e9 0x11d400442d593de) (w 0x223400788868013 0x1f9e5aa8a6e88eb 0x1e2407f898305c5 0x8c23fac7930d36))) (q (q (w 0x28743c986d10c02 0x180c3c787790f22 0x3c60788ebe9023 0x13c627884f70035) (w 0x3b1c5e984370cdd 0x208444e86b70c56 0x1d5439f44378cfa 0x11e40bc82fd0216)) (q (w 0x11d409488928eab 0x208e35080b09033 0x178c1678af9067d 0x209e2fb8c12867f) (w 0x12ec200c4010f31 0xf4e08d83d28f33 0x19a41acc8302f1 0x17740ea40678252)))))) (q (q (q (q (q (w 0x5f4083847a9077 0x22a40c6485182f2 0xf2434f8026831b 0x40461f80b30d12) (w 0x31fc0e182b1076e 0xa840bf87cb00d2 0x20fc40287e9039a 0x368c07b80ff01da)) (q (w 0x9b43508913138a 0x1d443a3874901c6 0x27fc29482d71146 0x136c43c88a90872) (w 0x114c23b84a900ce 0x9e287818d1096 0x22dc40281bd03b1 0xb243a9872d0db2))) (q (q (w 0xc013410182a2 0x6360de8a30804f 0x38c6428df91009 0x17fc180835702f2) (w 0xb4445588b70a2a 0x37e20ecc14910f6 0x1a6234fc51501fa 0x100612980ab0802)) (q (w 0x127c21184310d31 0x26c0d784010782 0x17fc0b9808f0a6e 0x100643d844d0292) (w 0x1004218cc8502e9 0x22dc34f8805068e 0x76418083571156 0x34e412981270442)))) (q (q (q (w 0x5242ff887b05a2 0x321446283fc83b3 0x23c3a2817511da 0x7645c682bd1a56) (w 0xc041ab8d3904aa 0x22ac45b85150bfe 0x7660a4887b05a2 0x1f2c0e185a51af1)) (q (w 0x201464281750116 0x7646c588a30d3e 0x14542ff830106ae 0x21ec16888ab116e) (w 0x32bc40241d98292 0x14540ec81b9039a 0x22ac18088b706ae 0x5242ff887b05a2))) (q (q (w 0xd64191818283b3 0x29434480b10552 0x174c2e5843d0742 0x244c505845d05d2) (w 0x1d443a387450d42 0x137407e85150a56 0xec417440a580f6 0x1d2448989c507b2)) (q (w 0x87c29588a30e8e 0x22dc1698d850a06 0x21e4425807b014a 0x1f2c0dc80450292) (w 0x201426e80fd03a2 0x193c45a40b1839a 0xdac11e8ca104f6 0x7b434088b706e6))))) (q (q (q (q (w 0x1d946c289530bc6 0x2c424482fb042a 0x17fc41881cd100a 0x22da058c0130292) (w 0x1fc6c287cb014a 0x38740ba884b00ae 0x114c0c581bd025a 0x4b6022801310f2)) (q (w 0x69c1d5827f0a99 0x127c26288f703e2 0x4c229817300b2 0x299c45a40598cae) (w 0x70c5cc84cb09b6 0x1e640d541838a2a 0x24dc02f849f098a 0x2e3404d80b70182))) (q (q (w 0x5d407181830f96 0x178c2f3834700b2 0xbf4181835709ce 0x5242ff834d12fe) (w 0x20c40ec823b0026 0x1f2c5c68baa80b3 0x29843a2405f84aa 0x228c0f6805f1a56)) (q (w 0x17410f80570436 0x20c428a8059040a 0x2c409688050bfe 0x9d202bc14903b2) (w 0x7b45708bbf0afe 0x3614686821f0436 0x15c45b836318c2 0x4b440285ff1062)))) (q (q (q (w 0x15e0a481d90162 0x1d940f686810a9d 0x4c02b82fb042a 0x5242ff883103b2) (w 0x16612a846280af 0x136c666859103dd 0x269c190834b116a 0x1f240f68d0d05fa)) (q (w 0xc40e1805909ce 0x33840ba87cb006e 0x2c0068831190a 0x1454530893c80bb) (w 0x81435d8637121e 0xbf44518b55134e 0x20c427387c903da 0x22d202fc805037a))) (q (q (w 0x4b61a480b1829e 0x3a0a0c1cc610161 0xd641ad839d11da 0x2e6436e87450876) (w 0x22dc28a85311886 0x137402f82610306 0x17440280fd037a 0x15c0a485ff10f2)) (q (w 0x15341b98d0c80bb 0x7fc2ce8b790c9e 0x1d1c489845d0736 0x1454650852b116a) (w 0x17e26e80fd0372 0x17c45b82350161 0x4b40e688050372 0x17e0e688050372)))))))) (q (q (q (q (q (q (q (w 0x22dc336814f121d 0x14ac1dc89c88163 0x1ec0588515014a 0xbec14e85e31096) (w 0x7b469c82fd1146 0x137402f84e70f92 0x7440e687cb100a 0x52402b805d0372)) (q (w 0x15e2ff883110f2 0x1764af89130da9 0x22a401380571131 0x44c08383e2804f) (w 0x17e23c83c480af 0x331c41d84bb02dd 0xea41c9854308de 0xd9460684bd088e))) (q (q (w 0xc5c277831b0ace 0x19ba052c11d1042 0xe5c66383790a46 0x302c6a487db0bb6) (w 0x159c1b280a507ca 0x208418b84ef0636 0x150c3ee40a5823a 0xf841f584bd1806)) (q (w 0xc6c277811d014a 0x17e006805e814b 0x331c0e881550f89 0x17c05287850e7e) (w 0x1ff408e89871132 0x17e18d889b09de 0x31f2052c1bd0a65 0x226c271805f0a82)))) (q (q (q (w 0x544277831b0ffa 0xadc0e8837c80bf 0x226c06b87fc8163 0x19e40dc81cd1132) (w 0x35e1bf837d0cf6 0xa5c70588111131 0x97c05887c501ae 0x7f42f182cb06be)) (q (w 0x208402f82f105d6 0x17e0978843023a 0x227206bc11d0db1 0x1c7c23c412d9616) (w 0x5be0a881d1106a 0xea41bc8cc7155d 0x31f43ec830f02de 0x544271812d1132))) (q (q (w 0x17c097811d08a6 0x226c27787fd0642 0x3324187412f8636 0x4740a8889918fa) (w 0x5bc271812c82df 0x17a422487db0e7e 0x1ff4190805f025e 0x35c18d889b09de)) (q (w 0x176c2f48c9280bf 0x285406c889a81af 0x4b64c38d9b113a 0x4b2097c18f198d) (w 0x4bc44c812d8be6 0x1ff406b846f0996 0x17c66381b9039a 0x73409687fc81af))))) (q (q (q (q (w 0x20d2096c05f0372 0x114c0a8812d08f2 0x5be0dc8532825f 0x226423c818f02f1) (w 0x112423784cb025e 0x306206bc0d70e7e 0x18243e287910386 0x340c7817f08f6)) (q (w 0x4be06b83d30996 0x5fc2c880350a99 0x187c2d2812d0eea 0x366c449889d1136) (w 0x4bc44c800f130e 0x132c23885db0bca 0x35e06b83d30752 0xfac1f284350171))) (q (q (w 0x2c08980950632 0x250205cc1cb001a 0xb2408c83ef08f2 0x4b6410833b0e32) (w 0x73476c867d0421 0x1714153837d06fe 0x169453087450ee6 0xbe40b5889d142a)) (q (w 0x224c410820505ee 0x2452097c899001e 0x8e417f82cf0afa 0x208423c8089025e) (w 0x6e46bc412f9132 0xb441ab84c702ea 0x332a0bcc30305fa 0x1cfc1bf817b03e6)))) (q (q (q (w 0xae416882f3098e 0x7d42a44183842a 0xd5c5b585350afa 0x17042c881830602) (w 0x5e41028a610ee6 0x7b444e8a150b4a 0x208409782fb0ece 0x4be44c800f1126)) (q (w 0x5d418082d1098d 0x22646fd837906da 0x19f412c4179825e 0x15644864183995a) (w 0x97c0c186bb039a 0xbdc497823d03e6 0x60e04482cf05ea 0x226c0c7cc9f0ff9))) (q (q (w 0x2db4570889d142a 0x11e40c18a7f02d6 0x4b4410812f02f2 0xae4758412d9132) (w 0x59c30882fb03da 0x20840968dfb02e6 0x4b644c8c671132 0x4b2097c1c7029d)) (q (w 0x262a096c8990be6 0x8320b3c5a50562 0x16940e887c50562 0x226400788930a2a) (w 0x5ae0dc812d1086 0xc6c5b985030499 0x137421b8ec70642 0x73465687fd1906)))))) (q (q (q (q (q (w 0x1adc0dc81511042 0x5ac44c889d0cee 0x6542e1416b9136 0x235c33283b90166) (w 0x169c52886a11226 0x1ec3a887470b52 0xac42998cc3149e 0x1f14442853f0167)) (q (w 0x74433d8d550ffa 0x3c4498869039a 0x17b40dc812d1086 0x1c9c23c41739132) (w 0x5ce0b9816a82f3 0x6e40e680d90ff9 0x5cc50a889d02d6 0x17cc06d830a82d7))) (q (q (w 0x5ae0b588991042 0x24ac4428c830011 0x54426584e309b6 0x302412f41739132) (w 0xa7c1c383dd0526 0x1c3433e83070636 0x22640b5812d1042 0xe041b483868307)) (q (w 0xac4661419582d6 0x65433d889d0b4a 0x224c14f87c5038e 0x22640968843001e) (w 0x1b640c1889b02e6 0x1f140e380b2832b 0xc3c44283610d5e 0x210c007889310d2)))) (q (q (q (w 0x5cc44c816b025a 0x208418b81831136 0x285473f40b3832a 0x190c3cd81c791da) (w 0x60c44d861f02e6 0x22640078893113a 0x65419080b30cf6 0x46c3aa40b39132)) (q (w 0x224c470835701ae 0x261c44e816b001e 0x226444281511906 0x2cc6e1879b11da) (w 0x5446418987113a 0x1e0c44d41739132 0x22640a88c8302e6 0x6f42d2842e82e7))) (q (q (w 0xd5c1b18a15113a 0x8320c1c00f1126 0xa9c15b8a1512f2 0x5ac33e83850d92) (w 0x224c2d286570be6 0x110a0cac899001e 0x65444d832d1016 0x60c07e84530316)) (q (w 0x2264059817309ba 0x2cc1c4889c8167 0x35a059c8991042 0x5444428c83022e) (w 0x35e05987fd1132 0x224c32b8a1509f9 0x5ce26d8899001e 0x35a019c5f30065))))) (q (q (q (q (w 0x1ff4019889d02e6 0x2084096816b0166 0xd5c4c540d79132 0x266c1c082a7142a) (w 0x35c44d867d0696 0x2084019889d0b4a 0x4b405987fd02d6 0xce44c800f1126)) (q (w 0x371c1f7807f1651 0x744019805f0c02 0x137474d40b382f2 0x180c3c8891b0ffa) (w 0x17c44282c90e5a 0x17e05987c50066 0x7fc2a6827f0085 0x35e48e8a9e8167))) (q (q (w 0x4b644d87f10f99 0x7ac2e887ef0f29 0x5ae17182dd03d2 0x1a4a0b9c2ab1d79) (w 0x1ed20bcc32d09c6 0x111c00841838386 0x176460840118892 0x7662878898832b)) (q (w 0x7be46888ed1241 0x1b1a0f8c0db05f9 0x16946da41fd8812 0x172c45042118a1a) (w 0x120210dc5930c7e 0xeec468897b1496 0x86a11cc50b0b4e 0x143c29888d909be)))) (q (q (q (w 0x23b44688b888437 0x96668b855484ab 0x1fca13ac04b0d1d 0x1554256861f1342) (w 0x168416487bf0642 0x1f5c303878911ae 0x19fc13b427f84b2 0x73432b8d2b0f7a)) (q (w 0x20343f9850f0aaa 0x1e4448d80c50c02 0xa4e12c87d70c0e 0x9fc1498dc30aa9) (w 0x1684303878911ae 0xa4e28a8bac84ff 0x181c3c8891b03bd 0xa7e27b8c5083bf))) (q (q (w 0x1be2154c5211a1d 0xb2e27c834b039e 0x1f5a169cc371939 0x9fc42182590b7e) (w 0x9fe134884a84b3 0x17b4032425984b2 0xa8c301884a80cb 0xa8e73f87ad12ea)) (q (w 0x1fca175c5a50b81 0xc8418d834b12c2 0x172c17585910ca6 0x1de455f85cd0c3a) (w 0x18143c3878f11da 0x96442082691096 0xbae028820a84d3 0x9a615182691099))))))) (q (q (q (q (q (q (w 0x173419088cd0661 0x1552151c6591006 0x1ad41c7426984d2 0x180c178c7930f22) (w 0x3c425883d108e 0x9644208269108a 0x16d442042f38fae 0x2114007884b04b2)) (q (w 0xd2453342f584d2 0x5242aa87c917fa 0x1e1c47682f5109a 0x203417986030842) (w 0x2114007884b04b2 0x51c0ba425984d2 0x145412c407f80fe 0x180c13f42598aaa))) (q (q (w 0x296c747426992ea 0x25ec2d2869d04ff 0x1e3c3bc878711da 0xbd61ce83d085e7) (w 0xa165e582851d1d 0xbba17bcb8b02c5 0x52c24f42ef8402 0x1d2217cc5ff089a)) (q (w 0x3fc383426984d2 0xf6c1df843d0096 0xe7449882f508ba 0x132c1348e3a8097) (w 0x96612c825d109e 0x1e2212ec25705d1 0x2262134c6050d9e 0x166c00d42f599ea)))) (q (q (q (w 0x136c28782d685f7 0x107c64142d78872 0x1fa400787830fc6 0xc1e22985150376) (w 0x177c54d8491035d 0x167432a865306e6 0x7d429c82208617 0x113409382810bd6)) (q (w 0x6240cf801305a2 0x70c62d419f8bfe 0x67c0d3809b0f6a 0x19f41b883730fd2) (w 0xd8c3f685150c92 0xc2c265859d0cc2 0x139c1b08b6d021a 0x2de20cfc7d506ba))) (q (q (w 0x69e13c809f0756 0xfa400c81670fc5 0xa040fa81ff04b2 0x1640e7836f0f6a) (w 0x14541ab80e1034e 0x341427d83630fda 0x193c2f1810d0616 0x2db4273859d033e)) (q (w 0x181a070c3610faa 0xeac596410d983e 0x6240ce800d070e 0x13ec0cf8dcd01c2) (w 0x2db41ae86610616 0x1f54273859d06c2 0x1f443978df881c3 0x14541ab87df01c2))))) (q (q (q (q (w 0x1f5406d83630fda 0x26c0c18c9c81c3 0x19f41b987e9035e 0xc1c3e884f91a6e) (w 0x14541b08b6d01c2 0x139c2ce83630fda 0x15fc3cf40e18faa 0x1f8424480190356)) (q (w 0x3143a781890bbe 0x13e40878d3f067e 0x1fa433087d50242 0x43630e810c8033) (w 0xa040f38a2b0c15 0x43432984cb034a 0xdcc3f480190fbe 0xd741ab867d06e2))) (q (q (w 0x1fb428a836116da 0x139c2ce80db06c6 0x6607080e30faa 0x132c30e8e9113e5) (w 0xd5c00c88e70c9e 0x1fb428a836116da 0x1f54273859d06c6 0x1d8c6a287e08033)) (q (w 0x1e0c01e87e90f76 0x11ac2338dbd0a9a 0x177c2f0862d09ea 0x167432786550bae) (w 0x6ec3f4403d8256 0x643e8803d0cfa 0x1fb427380db01c2 0xd843ea8b6d06c6)))) (q (q (q (w 0xf64c887e28033 0x2fdc3f440e1801e 0x1faa086c7ed001e 0x320a087c7ed17ee) (w 0x43c3f48c6701c2 0x2442087c4530fda 0x1024675412b8c3e 0x264413387e118fa)) (q (w 0x1f8c5df86010be6 0x164414081ff039e 0x1ed45bf809b0256 0x1f54087825902ce) (w 0x1fac28a8ca30fa2 0x1f4457087ed0fc6 0x36c08685151946 0x139c1ae836106ae))) (q (q (w 0x1fac1b187ed0faa 0x39bc3ef410d8032 0x1fb400c87eb021a 0x385c3ef410f86c6) (w 0x33043d8891b0257 0x43c3f4800f0fc6 0xd8c3f683570a2a 0x6600c87eb021a)) (q (w 0xe92086c73504b1 0x32d2087c53118be 0xb1c0f5816b13a6 0xb7417185d1058a) (w 0xf44010827482cf 0x286c391402187b6 0xdf415382b7057a 0x5ae0e783630faa)))))) (q (q (q (q (q (w 0x73c29984dd0fa1 0xccc40341898372 0x4a444e419d8a7e 0x3a342b8419f9122) (w 0x4a43e241a58ade 0x19f455641a78f86 0x3c2f9831b01b6 0x7e412c41ff8592)) (q (w 0xf841f584fe83f3 0xcc255878284cf 0x227213ac4f90c02 0x9e647f865119e2) (w 0x3c449834b04ea 0x19f430080330fc2 0x3c13c889284eb 0x180401987e10cfa))) (q (q (w 0x71450a8c3a84f3 0xb1e30080330fc2 0x1f8400780a31125 0x104c16386010066) (w 0x180401982790636 0x28e13a87fd04b2 0x20840ff841310fd 0x9d43fe81c504b2)) (q (w 0x132c30080330fc2 0x13cc62140a38146 0x28e51c80a283ff 0x9d637d8afd0d15) (w 0x315a051c67d0145 0x19e43158ba90e9a 0x14c40c8852884f3 0x17042d186710a06)))) (q (q (q (w 0x168c31c41918ffa 0x336c2e882090aae 0xc84434889505ba 0xd2c3fe8b6d0506) (w 0x25ec3c9869b0aba 0x20842b286050f0e 0x23942c88190858f 0x9e448d8779058e)) (q (w 0xd7c30287910f1e 0x19e441083490696 0x23fc3a684928323 0x391431442798322) (w 0x6445e788ff081a 0x1d34228419184f2 0x9620c8c1911962 0x36c0fe4247848e))) (q (q (w 0x1b842068bce84f3 0x33bc41242c78636 0x52406d86c6860f 0x5d2185c05f0ef6) (w 0x139c36343318292 0xcee26e818c8667 0x50e0a1814710f5 0x3aa19fc1d119b9)) (q (w 0x2c62075c077178e 0x383412c434d8a1a 0x5fc01a801c86cb 0x78c40e4035998e) (w 0x19142b1866486d3 0x129c004436b89c6 0xdaa004c4cb0a7e 0x1e243c888d71236))))) (q (q (q (q (w 0x14fc080436b8c06 0x1b64277831b02d2 0x1a2c37d840a8203 0x6dc27387270202) (w 0xdaa080c6d905da 0xda43fd83170506 0xc2c1908151000a 0x1b64277831b02d2)) (q (w 0x40618581010006 0x17e40988b4311f1 0x190c016861d078a 0x235c1648b0b18d6) (w 0x28920dbc6030f12 0x1ffc11c83b51106 0x6dc27184df099e 0x1e4446b8a1d177a))) (q (q (w 0x1430187890f0e 0x114c277832102a2 0xc2c20382ed09ce 0xc5c109831b02d2) (w 0xb2436c810103c6 0xf1409888ca836f 0x2440243698616 0x1d4c45b400989c6)) (q (w 0x1b6418d81690c3e 0xda40c6802c86d7 0x1e6c3d188d11236 0xc84402836b0c86) (w 0x6dc004840708a6 0x13bc18d81690202 0x2618583b50db2 0x129c1bc81410069)))) (q (q (q (w 0x139c203830f0d16 0x1b64176810103c6 0xb400488a2805b 0x4040f183170426) (w 0x260db82c90db2 0x30fa016c1bd0549 0x16440dc82a70a1e 0xd44763837f0996)) (q (w 0xc6c33c86e1179e 0xc2c0a88cef02d2 0x4c40de8b86806b 0xd40aa87c3067e) (w 0x11dc25482371256 0x2449a811d0616 0xd44c88890806b 0xfc41858009023a))) (q (q (w 0x19a01ac009023a 0xc2c01a80e305ae 0x20c12c40358012 0x40616481e08107) (w 0xc2c001887b1146 0xd400481090232 0xd408088868213 0x2408e8109046e)) (q (w 0x221c071802c8203 0x11dc08e881902d2 0x2408a87ff0c02 0x40400780350616) (w 0xf5474d87c6805b 0x3404453861702e2 0x244c3a3802d1b8a 0x1ffc0b484e90982))))))))) (q (q (q (q (q (q (q (q (w 0x18041838819110e 0x47401a8101001e 0x11dc00480e3022a 0xd3a004c1510616) (w 0xe22016c67b0f1a 0xd60a8800f060e 0x399a080c71b04b1 0x3b407f86d105b2)) (q (w 0x1ec3a8882b076e 0x21242868ab30e66 0x2f0445387c70c3e 0x14066827704b2) (w 0x54400783070012 0x33626d80350872 0x3fe3ff89911011 0x7340664109801e))) (q (q (w 0x1972066c0350212 0x234447684830366 0x227c02788490e8a 0x1430f850d1322) (w 0x136c21c800f02a2 0x33421c800918ea 0x1eaa027c4db001e 0x370c4538077178e)) (q (w 0x1c944b6897b0f46 0x13c19684e91416 0x240078151000a 0x185a01ac0350872) (w 0x2c0c00e404f8cf6 0x3c0a4823b0cce 0x3360198077894a 0x261c404812f0f9d)))) (q (q (q (w 0x1de0e680768213 0xcc25280090212 0x72084c601006a 0x3c3338b03067e) (w 0x20a208ac1d1094a 0x13c40481151956 0xd401985f1094a 0xc7408481d10c02)) (q (w 0x109c055404f8012 0x94c15e84b70182 0x1ffa042c08503a2 0x145465084fd00ee) (w 0xcc007800909b6 0xd60278601006a 0xd430080670199 0x308c07e81fe809f))) (q (q (w 0x6e40e68807033a 0x114c32b85a5009e 0x1b0c00788a50012 0xd430080670066) (w 0x13c4c388b8809f 0x19c01986c3094a 0x201a01ac0350c02 0x1c74390404f81fa)) (q (w 0x1ca203bc445084a 0x11140a48c7b1ab2 0x223c03b8a490157 0x12942f886c3006a) (w 0x3c0c34077801e 0x68425389871172 0x367430080770066 0xd601a83f080ef))))) (q (q (q (q (w 0xb9401a407780ee 0x4265588032819b 0x3c0a487210155 0x111463785f1094e) (w 0x264401940ab806a 0xf4a08ac6010156 0x1d0c21281c3198a 0x5040a2817f0f8e)) (q (w 0xfb408b80e90262 0x3c01a84a7039a 0x138c4da87a28233 0xcc08c87ff1b86) (w 0x1dc30080090156 0x422055c115001e 0x2ac084c5030a1a 0x962055c0350c02))) (q (q (w 0x3a477b41158afa 0x143c69585310f9e 0x2ac01a84a7130e 0x191208cc74b01d3) (w 0x28ba097c32d09c6 0x110421f8209064e 0xf4411c83d90b96 0x235c46888bb15d2)) (q (w 0x3a43a38745142a 0x11dc4588151000a 0x46403b83b514ba 0x261c00780ab114e) (w 0x33412c8035094e 0x1c842128828819b 0x5e43a340e9888a 0x38c271852f0233)))) (q (q (q (w 0x5ec4048ef70a06 0x2441483ed03ba 0x2ac35b80e900ee 0xcc00784a7130e) (w 0x5a601a8601019a 0x35240e682630a01 0x18dc08d8d1b02fe 0x1adc074844500ee)) (q (w 0x2ac30080cd0066 0x3c01a84a7130e 0xb4c45b403582d2 0x17dc2454077806a) (w 0x5441838395028e 0x2c640dd88068157 0xbf41ab83611b7e 0xfb40a883070e52))) (q (q (w 0xd846df88b4819b 0x201439482fd01b2 0x14943a084c3019a 0x35446ac8d450a06) (w 0x2ac03b80350012 0x51c0be81b907da 0x1ddc0a88307072a 0x1ddc62083cf0bfe)) (q (w 0x2ae121825880ef 0x2e3a066ce470f8d 0x7144f340498092 0x137c63b40e989c6) (w 0x3140cf41478b26 0x147c290801a82d3 0x5e627c833482e3 0x143c28c8be31809)))))) (q (q (q (q (q (w 0x47a0bdc1c10272 0x108c3cc411f8dc6 0x6362ae881882ff 0x33820d9c5dd11b9) (w 0x17dc13841b78396 0x78e2fa83f283bb 0x19a0d1c5f70345 0x73c13b42099352)) (q (w 0x90e31588ae846f 0x157a131c2c912e5 0x3b540f64271889a 0x9de2c1877083db) (w 0x212152c5f31925 0x25418240858016 0xb5e285890085a7 0x5a142c2890509))) (q (q (w 0x72c42840178b5a 0x6962fa81a48513 0x86a07dc5f501f5 0xae412c421b8382) (w 0x7ce0f982588573 0x96215ac2b504b1 0x15e412c42bf857e 0x22e045825885cb)) (q (w 0x962044c08904b1 0x20412c4087810e 0x83e10782588103 0x96210bc21704b1) (w 0x7ec12c41f583ea 0x85610a825883f7 0x96211fc23f04b1 0x91412c423d847a)))) (q (q (q (w 0x9061208258848b 0x80a110c2230441 0x88c16042038446 0xb06111857e84b3) (w 0x2ee2047c223011d 0x36c0eb40138026 0xc162678b848447 0x152c2a3827b0405)) (q (w 0xc1e10b85708407 0x31c63584e30205 0x1b145da82e2818f 0x132c2e68a628207) (w 0x15342c886450c82 0x40e46b810303ce 0xbf2171c5fd060d 0x70462f4307842e))) (q (q (w 0x23443c986b502f6 0x181c3c8891b0f0e 0x57c01182de82f7 0x224017402381e6) (w 0x57e2ff8e2a805f 0x361445585e301f5 0x1a7449f40fb9bbe 0x187c26f85110617)) (q (w 0x3c01a87e2861f 0x1ec43b083bc864f 0xcfe10b8b16866b 0x139c54880630ead) (w 0x287c1ec434f85c6 0xda64c888a286a3 0x14e06080530179 0x104458584d7156d))))) (q (q (q (q (w 0x5f40a2801c817b 0x113c00e417d9c5e 0x2e842a6417d82fa 0x4064862e86d7) (w 0x238c011838c8193 0x1e4c34d86b50272 0x273c334854511a2 0x2fac3c488d70c3e)) (q (w 0x23b428e8bad0cae 0x2422011c6070f0e 0x1f8c1c680c9042e 0xd5c2a286c10046) (w 0x19cc73f8669139e 0x1e2446b86d10c3e 0x195c5f5879311a2 0x1e1c476851d175a))) (q (q (w 0x3143ef40238c0e 0x8c68b80c98fd6 0x179c23040238006 0x4c417e830306ae) (w 0x23442fe82171506 0x14745a6836f91da 0x403a862e86f3 0x3362000c6c1071a)) (q (w 0x1c2409887c90b5a 0x2fac00085971666 0x5432b851d175a 0x1b440a8800506f2) (w 0x106c47688d10f26 0x180c3c787790f0e 0xcb405e43798046 0x19fc11b80cc817b)))) (q (q (q (w 0x195c30080bd0ffe 0x106c0a88005002a 0x18141ac835b0f0e 0x1574452851d1632) (w 0x2644011837908ee 0x2f6083801c8047 0x7346458b030476 0x7cc11e40cd8292)) (q (w 0xd6604180768477 0xde610a814d05f9 0x11146758d451da5 0x4544de43858bfe) (w 0xe160a48384870f 0x17a422482a50039 0x4542f68618854b 0x51410a8d848713))) (q (q (w 0xe4e65d8cea871f 0xb9429c81fb1539 0x7f61b181fc872b 0x1da0cdc0290335) (w 0x1de222800b1b26 0xd621d2c74108dd 0x265a005c00b088a 0x24cc08e8407054a)) (q (w 0xd662228392854b 0xa92017c217005d 0x167c12242a58e4e 0x97a122c2fd0606) (w 0xd7c16782fd041e 0x45430a425f902a 0xe4e2e7873886bf 0x2121a0c1f90681))))))) (q (q (q (q (q (q (w 0x22411d4085812e 0xb44046801d0572 0xe3c10b85e70bd2 0xc94516423b867e) (w 0x179c47589b68777 0x85c129825b0bc6 0x17d411d833f071e 0x504050423b86c6)) (q (w 0x5062fc82948143 0xa5610b82e50de5 0x8fa122c2450155 0x12fa1eac2ff0e2a) (w 0x83c13143dd8ff2 0x125a131c2ed062e 0xbb61e58827095e 0x2fba1e5c36306f1))) (q (q (w 0x23921f1cd0f09ee 0x90c249851f05f6 0x98c08642fb9182 0xfa63ed8bd687cb) (w 0xa9c05f80cb016d 0x2de2d18dcf0b8a 0x20e04180890039 0x22610a80810479)) (q (w 0x21b444380910fc5 0xfb61d68db08197 0xfbe43480911109 0xfce0fb8dd71109) (w 0x8607684550041 0x1f82076c26507cd 0x308449c426587de 0x214c03c85030262)))) (q (q (q (w 0x246c3c986b518e6 0x6a1f3c60b0f22 0x14c05f809d0152 0x16f414e8b3a80a7) (w 0x2a63a6863906c6 0x1f3469585030ac1 0xae42f18247010a 0x20c12f895103e6)) (q (w 0x2840a48ddf003a 0x17dc05483630796 0x180c3c8891b002a 0x91e65f84d2817f) (w 0x52400e80831cb5 0x7341e580a107df 0x21411687b687fb 0x5241fe801d04be))) (q (q (w 0x9a400a83cb0142 0x180c3c8891b0012 0xd2c37540bf817e 0xd8c33c862b0e9a) (w 0x8b40c481d2845b 0x5417887eb0eda 0x180c17087911236 0x542fb83e48313)) (q (w 0x92c2fb818905c3 0x2420c4c0bf08ee 0x230400d42f19762 0x83c11e42c7858e) (w 0x7457081fb010e 0x1ed46ae82bf02d6 0x1f4409584c90a06 0x542fb84db032e))))) (q (q (q (q (w 0x9a43c8891b0796 0x4ae3018601095e 0xb820b5c1970fc5 0x2fe0c480bf0256) (w 0x8141968ef918d1 0x2cec44787fb033a 0x17dc054836307fa 0x221c30187911236)) (q (w 0x286c2d18bc88257 0xa9c15c82b50b8a 0x2fc095418986fa 0x65e0718ec88257) (w 0x73c04a89570632 0x388400f87c3144a 0x223c0ce801d07ce 0x14242658ba51aba))) (q (q (w 0x32742998c5f0a06 0x17dc1b183cb0382 0x1e4448d88651112 0x180425781a30c06) (w 0x4ae05f812b0fbe 0x133c26f863d0c1d 0x13bc0e78eae84d3 0x67468f4319857e)) (q (w 0xf9c3e183190ff6 0xb1c30187911236 0x2425781a30fbe 0x2fc40e86010256) (w 0x4ae0e689ae817f 0x4ac3fe84dd0149 0x2841c78083003a 0x1e4c35a889504ca)))) (q (q (q (w 0xc30187911236 0x2fc30084a9017e 0x4ac3518c9c814b 0x2841c7801d0a1e) (w 0x28741da83d900d2 0x5da095c6030f22 0x39c29982b302b2 0x1b7c700838b07ee)) (q (w 0xf7403685050d1e 0x1f7c0ab87f700f2 0x392c1ec80250256 0xed443288890472) (w 0x25ec46887930d36 0x1e4448d8a1d0f0e 0x2214301878f0ef2 0x180425480a5110e))) (q (q (w 0x17e41f240bf817e 0x2fc052881d01cf 0x2fe5a2873a814b 0x136c48988d7144d) (w 0x55e0e087ea8257 0x23040ee89170035 0x56600a86790c56 0x23040ee87d30035)) (q (w 0x1dfa0bbc0150cf2 0x7042c28c5f172a 0x1e4448d87930d6a 0x99615f8b0683bb) (w 0x39a159c31b02ed 0x34ac3e140e7802a 0xa042018434858f 0x30604d80c1125a)))))) (q (q (q (q (q (w 0x85c0a4802f0489 0xbe172853901be 0x8fa122c11308f1 0x16dc04682b903e6) (w 0x179c00e82e511be 0xcfc1e581271c5a 0x29400a8363042e 0x147c22884fe8633)) (q (w 0x15941218ea90fa6 0x78e33c81e3002a 0xb8e19f85e705c5 0x38b42f382350119) (w 0xd8c10b833f0e0a 0x18c0d2438b8cf2 0x85c1b182fd05c6 0x18e172833f0bce))) (q (q (w 0x8ea0d2c319014a 0xb8e1b182171676 0xb8a18cc50f1a55 0x2bcc57742e3802a) (w 0x6ca1b3c25306ce 0xbf44a88bc91c9e 0x3b146c241b386ce 0xee44b743678c72)) (q (w 0x90e00a824287bb 0x56604881590fa1 0x7760e08bdd03b9 0x18a4281858f02b1) (w 0x246c3c986b50152 0x1e2448982290f22 0x2a6094824b0c16 0x8a43c986b503b9)))) (q (q (q (w 0x6420acc7891226 0x2a60d281290152 0xf7424d85090ad1 0x136c1148e1709ca) (w 0x38c5068d3083bb 0xcbc16181d102ea 0x28445587cd1a1a 0x1fac40883630292)) (q (w 0x1a6c35a81dd0122 0x246c50e88d70f26 0x1e2448982290f22 0x694001824b0c16) (w 0x69405486010582 0x1fac60381588123 0x5663c8891b02ae 0x7721f2c5e30365))) (q (q (w 0x1e4448d8a1d11ae 0x69430587891226 0x92c05480910342 0x140c70b40918006) (w 0x22ac2f181b303bb 0x22940b583630292 0x2a400a80911126 0x182c3c8891b0006)) (q (w 0x15cc19283128123 0x14411782ab156e 0x97474f806f07b2 0x6c43778a250ede) (w 0x1b4424d81b50a12 0x1e3c3bc8a1d0f26 0x235c48984e50452 0x1e4448d8e170f12))))) (q (q (q (q (w 0x3142054c82f0c16 0x734630416b8396 0x6d60e88c608363 0x34ac2c781b10f6e) (w 0x140c30587911236 0xd8c07d41b18c52 0x87c00e40fb8292 0x201c0508d85036e)) (q (w 0x140c695858f0f9a 0x246c04881b101f6 0x6c60a4860b0f22 0x1e52054c4db0151) (w 0xecc1ec422984ae 0x8a6114831380de 0x2440d881dd01f5 0x6c630587911236))) (q (q (w 0x182c04881e302b1 0x11dc12581b1034a 0x154432b80a882b3 0x11dc12580910363) (w 0x6440acc159034a 0x6c20eec1a50006 0x6840d28003112a 0x2460ac809103ba)) (q (w 0x2e5473441598012 0x1ad40d8cc0718be 0x182c3c8891b0f26 0xace04882b283bb) (w 0x776456887d03b9 0x56432b8ba70566 0x5640ab8091034a 0x772159c1e30566)))) (q (q (q (w 0x56415987eb02ae 0x246c0d841dd834a 0x6f438587d08363 0x7dc0e082c903fa) (w 0x56604881dd02b2 0x33e27780cf0c69 0x4c406780f10ff9 0x17c1e283990fc2)) (q (w 0x2460ac80910006 0xbba087ce21021d 0xb240a68409023e 0x166c33c88e4823f) (w 0x1f7c0e0852d0996 0x246c69587c3036a 0x140c048860b0f22 0x56631481710c52))) (q (q (w 0x178c1b180fb0365 0x7207dc1491156 0x2740db8b7f16ce 0x14a40dc853f058e) (w 0x3ec2818171193a 0x182c16787911236 0x28459d81491156 0x5644478363002a)) (q (w 0x3884512409d8122 0x2fb403580e50d12 0x1e4c35a807102c2 0x1e4448d830518be) (w 0x317c182877f0c16 0x38843c986b500e2 0x70430587911236 0x223c432888900d7)))))))) (q (q (q (q (q (q (w 0x24404e87df02b2 0x65c3524071834a 0xb241e281fd0262 0x24404e87df00e2) (w 0x2760f1817680e3 0xc643e181b5111d 0x221430387911236 0x1fea07dc09100e2)) (q (w 0xa840be81bd0226 0x74430084a907e6 0x1f0c07d83630142 0x181c3c8891b0632) (w 0x3ee0488071110a 0x221407d8b570fbd 0x5ea038c09100e2 0xc945e240918436))) (q (q (w 0x317c710877e81f7 0xc143c986b51766 0x3b7c3c8891b0382 0x5660e0879300fa) (w 0x255c24f83ed1449 0x21c00e41778262 0x128c1c240818102 0x138c2bd87d082f7)) (q (w 0x83c326417d8996 0x1f4404380b715c2 0x6e40de87b50312 0x740be85330992) (w 0x1fac1e5836304e2 0x1de43c8891b0c52 0x1c455886030f1e 0x4842804189802a)))) (q (q (q (w 0xf34204846d061a 0x2f241cd85e30602 0x17dc1d6842b07a2 0x65e1f583e1088a) (w 0xafc04380951259 0x6e40de87b50fa2 0x740be85330992 0xd8c0c4819705f2)) (q (w 0x287431487eb0796 0x2ac430187911236 0xd8c48c408780e2 0x62600a82b9056a) (w 0x24e20d2c1cf0e1d 0x394219407980f2 0xc1462f81611c42 0x1e4448d81c11d92))) (q (q (w 0x182c3c986b50b66 0x16c02a870e8367 0x16e2bd801c80ab 0x14cc354807302ed) (w 0x17dc0e081b3060a 0x246c50e8071088a 0x19320dac60b0f22 0x73c0d280b70536)) (q (w 0x5843e6880700d2 0x5440ab88531a46 0x1e3c3bc87930d6a 0x69631483630c16) (w 0x69423b824b0365 0x62417681311b06 0x21c0a885f70c02 0x25449b41898796))))) (q (q (q (q (w 0x1f344038069057e 0x55c42989b102c2 0xbe424f801d0262 0x1c422285f7032e) (w 0x28743c986b502a2 0xd8c043860b0f22 0x5860c486290796 0x92c04387110369)) (q (w 0x5840c4841508ee 0x17dc1f28300810f 0x7ec06e4161802a 0x21e04382e081bb) (w 0x127c6a083c706a9 0x62610b85f70812 0x5de2998c5f02ed 0x20ba0c4c3950311))) (q (q (w 0x182c3c8891b080a 0x11141b18188832f 0x14ea043c071010e 0x55c23441898236) (w 0x11142fb86290fd6 0x21c0388ab10c16 0x16441eb85d4834b 0xc940f381eb018e)) (q (w 0xeec31182c51cf2 0x235c3c9869b055a 0x36ca063c60b0f12 0x1c422986470c96) (w 0x2adc7138194836b 0x23a427b850913d2 0x43c0de87d10242 0x10240be85290c6e)))) (q (q (q (w 0x6d41d683b1093e 0x5cc06386db0e02 0x180416087e307ba 0x92c22284530bee) (w 0x1e2446b8d3d08ee 0x246c50e878712f6 0x1e3c3bc82190f22 0x21c0388ab10c16)) (q (w 0x18f429c8102821f 0x1da41df8e9f0736 0x317c51286d70e06 0x1e24710882f060a) (w 0x246c50e87930d36 0x182c3c787790f22 0xa445f7417d8aa2 0xf041e884f10736))) (q (q (w 0x17dc24f83ad078e 0x96c18f4195888a 0xea4081808d0642 0x1e24222853911d2) (w 0x16400a87930d36 0x10240a58291012a 0x1f443da8195029a 0x5f40dc81bd0386)) (q (w 0x11dc12584450cae 0x182c3c88a1d1a7a 0x43c0388ab1010e 0x11dc125806b06c6) (w 0x1ae0438d3d034a 0x21e14884f117dd 0x1ac16487db03f9 0x6f46a3406b80e2)))))) (q (q (q (q (w 0x5433c82fa821f 0x65608d801c82fb 0x5ee0a4830702f5 0x2fba0d2c17d00e1) (w 0x77607181b59a1e 0xd8c0bd81571939 0x1ac2818071034a 0x13c414881b4834b)) (q (w 0xf2c03585210a3e 0x361c3e841e380e2 0x1c41b1817b03c6 0x34840d2806b0a06) (w 0x1c035417b80d6 0x720f1c1c1034b 0x35220f5c40912aa 0x7f622284a3023a))) (q (q (w 0x6f440384f10aed 0x96e290851f02fa 0x69412d810f0fd5 0x1d62087c06b00e2) (w 0x111425185290996 0x246c28f852100e2 0x1ac281860b0f22 0x864134816684b7)) (q (w 0x18f471342698776 0x14e410f81030aea 0xa4424682690fc6 0x343c0da846d01c6) (w 0x34f428f84450bee 0x25ec3c9869b0f12 0x1e3c3bc8bb10f0e 0x6940de87d109e2)))) (q (q (q (w 0x14a42908071021e 0x182c3c8891b04b6 0x39cc035850302f6 0xa7a081c06b0a06) (w 0x1ed43e8812309de 0x327440881b9037a 0x40c0fe817b0a06 0x1ac290851f0036)) (q (w 0x139a035c1e300e2 0x127c71a8b3b14ce 0x112c1f585ff0292 0x1e4448d85330996) (w 0x140c1a580150c5a 0x1ac3018c9d1846 0x136c28a88908207 0x1e4448d8c9d0a66))) (q (q (w 0x40e03581030c06 0x43e0418c450479 0x85c3e481270572 0x18b4228834b0292) (w 0x541f5806b1172 0x2242081c10305ce 0x40c173806b03ee 0x48e66a88908207)) (q (w 0x301c26e888b0ffd 0x1e3c3bc87911236 0x2c7c35387fa82f7 0x20bc091851102f6) (w 0x180c3c78779193a 0x2f7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,983027765271100899545273770025),(1,8120885333),(2,548888),(3,14966267936),(4,1253428),(5,7969961830870668075048),(7,2040039),(8,117112150016204),(9,544759510679549847462585925767),(10,163),(11,38388006958742391747002426),(12,12819038232),(13,14631420108),(14,9798992004),(16,123624766538589685598822421),(17,69827109249077),(19,1116976828281167925),(22,9408960995957629272224),(23,1108012516355809320),(25,117658012811350),(26,2039961),(28,9408726791182336704644),(30,1035911485702463512),(31,1950141653927010324),(36,732949363769258257375692136484),(37,56498842703776498827602396843266818101),(39,9297861642866909421589),(41,539804727765020336780639010951),(42,7600851279873817321607),(43,7563894739682481840262),(44,6383294111765480226956),(45,8117535783460613013638),(46,15384998935372755279892),(47,117658012532788),(49,140203236442152),(50,9408979025201693687970),(51,8322211925),(53,17114521721),(56,17114497145),(59,972895731307454599),(60,66525151305745),(63,7932820611758059298951),(64,80274080735272),(65,84122438541352),(66,95118024646789),(67,7933059331678589395078),(68,792723704102576168),(69,84122371432488),(70,77077544414123639885365410),(71,648593671881523241),(72,4612231012262255018009),(73,9408956492909435781240),(78,1148557007630532796),(80,17114013843),(81,139104932773974),(82,1148544363044741160),(83,8523368657784918950023),(84,311998673296368289915299340329),(85,1044926384022028328),(88,855787295038709905),(89,8338811121961370976389),(91,13577880125015747338376),(92,8117274541696071303301),(94,707149264137011332),(95,77380661434359820144066738),(96,465518653890678154859618902152),(97,9187478468785342161058),(98,139102516093015),(99,4705828549630114245512920643600390),(100,5608368711287790272536),(101,106395803338713117452222566),(102,118761685491865),(103,10537189428),(105,69823546729544850930417811),(106,1416263395848480098731970693015137576550760489),(107,37782400265207173729222676),(108,4686035996356250959901),(109,12819120180),(110,7859020120265487065128),(111,1044962122311327879),(112,1121479878622502936),(115,17113186344),(116,563017027657375769),(117,517249969057423828421257944400721447272452),(118,24696561709),(120,544982286102372374),(122,1144052852273684565),(125,1711436584052023349),(127,1144040759658995740),(128,17114800168),(129,542282724791927483239063945248),(130,1143983580826493013),(132,959350841793249375),(134,12616892456),(135,42041906513849320691311221572044472360),(136,117107988783156),(138,16712015912),(140,1589839391495528468),(142,117108257234996),(143,7932946711443818315804),(145,1144030864054665309),(146,117107988668468),(147,14429765779),(148,16979255381),(149,1878069769794977812),(150,1135024763506229369),(151,1711436585125715997),(160,1148520720860758178),(161,9150553418602596302968),(163,69827377815629),(167,562996686222524445),(169,4686036001306335420441),(170,68727597146129),(171,138548666662945),(172,113945870662115075046055961),(173,2582688299252784988168),(175,118209446723737),(176,9408875427566387183766),(178,544992185599803414),(179,59489200056007330630532099528118837268),(180,9372085517806377836631),(181,66498484090637877402304657),(183,23623639132),(184,140202699579596),(185,202317052108841),(187,32156693678367162711000789282452566962726974447620),(188,1139532215585316948),(189,5152301555824419944848279351083040),(190,140204712845525),(191,1117015317967151224),(192,1135024762164027444),(193,83572547657752),(194,262466865186185465618499870747),(195,1135033558458400855),(196,972895731307454597),(198,1139537163924963430),(199,64683287305559536688611381),(200,77078356016770753403199529),(202,959350843269857414),(203,2515318404381947818710597888114716),(204,3394345040695296950284),(205,703177750153868048357413519365),(206,138552693456989),(207,1144053407936053374),(208,138552828133500),(209,1148544363515281623),(211,1139528367697166352),(214,1139528367697264668),(216,1062237182425321885787064893465),(217,37783396452440847363022870),(219,707149264204210309),(221,8523816989),(227,15238154636845709762663),(234,97867541938228),(235,135252682129460),(236,136353804124255),(237,16913375373),(238,8117549295362765340693),(239,68727597146137),(240,127005539639431),(242,111225234165655549600137232),(245,1108003718584909956),(246,135251608567958),(247,15237582622516214161430),(248,91270337970228),(249,95118829854760),(250,11611185192),(252,11073388584),(253,11074052136),(255,38387453479849640610496532),(256,11074052148),(257,8560307171478016008233),(260,4685864854623078293529),(261,32038674249289998237229062),(262,60479448154144),(263,11745419304),(264,4686036001306670981152),(265,15503605935),(266,11208286248),(267,15503515688),(268,202318528487465),(269,68725315837977),(272,1035923583015108649),(273,135250803081268),(276,36267167117731077721864909677851926321235879075844),(277,1540298698364862486),(278,1148557009711055005),(280,13578280981672371757073),(281,4575283464424686755886),(282,17114833069),(283,140748361277585),(284,227056064061519),(285,9408879926764410970152),(286,792724804889280552),(287,1044931881714614312),(288,8560081975006121230376),(289,140204712902871),(290,707149264271351894),(291,7261365112529082334677243233714182),(292,950326048137601046),(293,876630),(294,28413151344692305395449885),(295,138546787024920),(296,37480611392548597035008028),(298,1860056472475066390),(299,14647097636781151133702),(300,797232803100098601),(302,8052958443916356020440079561826310),(303,1148512473852330024),(305,1107989423054028840),(306,855787293830684712),(307,121510263644316),(308,500955133307724468178270371087898613456916),(309,114859316629765052390809620),(310,1892404),(311,5172638436000903108288948598915220),(314,9187442423491420397620),(315,38085258954455229361668140),(316,118208372703284),(318,74356907868128908128026649),(319,13578415994544176554031),(322,14094924830806597050415),(323,1720577376318636079),(324,65289890172802787326435414),(326,563016477431799833),(329,25636626491),(330,15503769640),(336,972865490711117969),(337,520002637065065695352271441937351114924057),(338,1121515068766494772),(340,9408843900169972523205),(342,1387177408666705956),(346,11879702568),(348,11879686184),(349,7261944469374346760830251383816198),(351,11879456808),(352,136355080093737),(356,1466420),(357,1139527814250373253),(358,12013690932),(361,66801010639403517983391877),(362,11946795060),(363,47834057670664),(369,140203235942440),(370,15638257704),(371,8523816992),(372,102762605791365006471888902),(373,32039153918680209994088487),(376,13578389059256397086745),(377,207266465505327),(378,103372308125947652242915350),(379,1661845856363642888),(380,122060220711059),(381,9445881522746920968354),(382,12752044182),(387,127006344921128),(389,520012603719168187375392736952388678008876),(391,520012603719175615015812984236466160222252),(393,180325208891399),(394,140203235917959),(395,103915527094324),(396,23623032849),(397,16980090932),(398,68725181423645),(403,16710942744),(404,14905446626656480772125),(407,9297848144166682435708),(408,968361891083747464),(409,968368488757510196),(410,1927610466415919174),(412,1720444885033213999),(413,193522570010653),(414,9298118361792853803060),(415,140203236147240),(416,9932537896),(417,69827377815644),(418,12102523347359526191174),(422,572025880273674302),(423,574474002033391397286249250856),(424,12102181084233944580121),(425,1139548159443574941),(428,74357424381469331945603206),(431,140754200477736),(434,136905708208168),(435,1148557008637116566),(436,1117019159948886103),(437,8707854111820072910996),(439,15238051006223309529128),(444,118210251776040),(451,136903627808808),(452,140204444418088),(453,1148557008703864872),(454,1788117074863382532),(455,140198001303592),(456,1720444885033271375),(457,1540300898462097495),(458,127007888285736),(459,950348591616016516),(460,17113866292),(465,1459212463857246212),(466,76775017766280458648797332),(467,1121517267924459716),(469,116561924366468),(477,1387177408666705940),(478,14094924830806597419078),(482,17113989172),(484,68725785714748),(485,140202162053160),(487,8523368657784918974599),(489,990910679572750469),(490,609136623999615735608856821800),(494,180326819504135),(495,15053020595190753755202),(497,65894390228328969214861460),(500,76170259695037920412926004),(503,64985666469539169132658728),(504,136903425990740),(508,14020088496555383365692),(511,56630687506454),(516,14429642884),(524,76775866388575340004229286),(525,227057674674255),(526,66498779337617298539855896),(532,47834057588744),(534,1144030862041358423),(536,614066622311299973877240742008),(551,12751806599),(562,50583374045209),(570,116556286443604),(572,84122774044758),(573,7895895594564756512854),(574,1720444884026638383),(575,9334737104521325355032),(578,77380587629352083225354397),(585,139103053717710),(586,954846144130785364),(589,23623073871),(590,3121521),(598,14295474228),(602,9150287705672744869909),(604,126035018123768025208995866),(610,122608030015634),(612,23623073809),(618,684628515542695960),(627,12819202210),(629,1139514621251829812),(630,2515281262251981731506388558430236),(631,12684861492),(638,572025879065772124),(651,9150431820312004722740),(670,138005219623078),(671,116558702551133),(672,8120926237),(674,1783483730447679532),(686,1139537163924217958),(693,2150158270771006118239077379776518),(694,1139547059529613432),(701,990910129816969349),(704,4575283464424686731308),(707,463922444504399894),(708,115465033918169381509677135),(709,2535563671855190644037171483623468),(710,136903425425432),(715,8032745365302281415640391833042985),(716,103366039478324),(728,314470321470415540720478142508),(734,131407076245678),(759,15238334719805694337064),(774,463922444504399897),(777,202317387636777),(781,702645114753835061),(788,17114833118),(792,562999987039420448),(796,17114833134),(797,983009018435173888415909429253),(803,1477358804298989638),(806,1148548761762906278),(813,140204444467350),(816,1139540462795194525),(817,11990861078954968186946),(820,1720444885033271343),(821,623987674226953477861527462021),(824,1153061708313116862),(833,153933305774088),(834,1769950938648330244),(835,193519885606944),(836,1787965337157812228),(838,1823994134176776196),(839,1842008532686258180),(840,12617556020),(841,15385147558008749203476),(842,22079856665),(843,119696643127105574178144288),(845,3547445),(849,116558702215201),(850,97866468073524),(853,14021002745424701399048),(857,3514649),(858,3547417),(860,3547421),(862,9297848146915528573052),(864,3252519),(869,16979755060),(870,16979886132),(872,3547433),(873,2515288693821337065024921461604380),(876,12617678900),(877,1842030525603495980),(882,37480722203628425615786028),(886,8117540287059971874949),(887,14942340130748496445506),(888,9371648634557662142485),(890,123314344715807602564980802),(891,193522570067993),(892,66498779238544706290983045),(893,136901949448244),(895,1787975236655292420),(901,97867072053300),(904,991299),(906,105016045478050),(907,9445881505702007373986),(913,113950667464191551111659568),(917,135249997758516),(919,702645110458195989),(920,1661854653530554376),(921,572025877991956500),(925,77380661434359820144066734),(926,1143994578694602878),(927,963850593599782998),(934,17114833103),(935,684627416702812184),(942,3449191),(943,127558852419759),(949,15089733919008555704326),(950,140204712411296),(956,3481969),(958,423385097774112793),(960,68725315903513),(961,16980582616),(965,1148557009911824436),(970,51177427936563469212387987540404125700),(971,51177427936563469212387987541813526534),(974,423386198426517526),(979,315269567779880968),(980,1116976830361927800),(988,15053020596840490975298),(989,5756068781163868618805),(992,68726389661781),(996,127005137059990),(1005,117109934825524),(1011,9445588738739671376022),(1018,1697903792789823493),(1031,180325746073608),(1032,8120508433),(1033,113949376025419322718085190),(1035,196821105041475),(1037,8117414155484079988869),(1039,544989986912116756),(1041,15975096558207912493064),(1043,9408839394920943370390),(1044,9371914347487110922366),(1045,563017029939535932),(1046,1531305793096949837),(1047,8120926240),(1049,1540287703248683030),(1051,1148538315932745878),(1052,32040334654437557770166290),(1060,193522570068055),(1065,153933305790481),(1083,9445881480412166070425),(1085,1116972980930379896),(1087,414353707854143508),(1109,17114218646),(1117,1540287703718486098),(1118,1720444885033271358),(1119,1589839394113216572),(1121,193522435842135),(1124,56630687637529),(1128,3383639),(1129,32040297616812779986280454),(1131,3416445),(1137,1540282755446104086),(1139,9445872497402972487837),(1142,3383679),(1145,188022327394329),(1146,1148557009912430812),(1149,8523251549347844898961),(1150,106691504051670805502959625),(1153,141303955308668),(1156,115465034386579482186080343),(1157,572024229798330400),(1159,141295700902008),(1161,3416405),(1165,3514721),(1169,13024261573393068515350),(1183,262470492037476332793191841836),(1185,17181909208),(1186,193522570068047),(1190,9445872497403912011936),(1192,140200484683926),(1196,77380587498732848208527522),(1197,544953148775759889),(1198,17114325164),(1201,5030423856781230768170588828778516),(1202,14351958738799039660036),(1204,414377899525931028),(1205,563017031751475260),(1208,1134990675222896664),(1213,3383655),(1214,210015244476478),(1215,119311441748134),(1216,33551491928950896100589612),(1218,1819512527466643500),(1219,17114800344),(1220,69827176488985),(1223,115465033918152339079282710),(1224,8523669591),(1231,37783433282875301464145940),(1234,77682819070750989487849650),(1237,1157562007659987028),(1240,544964693916327958),(1244,22884679688),(1250,3449161),(1251,51683221078024),(1253,51681744388104),(1255,1711436586065240109),(1256,32039670540121858879045636),(1259,262470492258846274375257702404),(1262,8120942621),(1264,68727664787533),(1267,563017029805113376),(1269,23623360537),(1270,1139538264241840292),(1273,4686022485559986339872),(1274,27918041120),(1278,27649622108),(1279,463922444840394834),(1285,1531270608053510173),(1289,11363757328498919055401),(1290,17047404639),(1293,1148555905367113890),(1294,3514697),(1295,1116971880478351369),(1298,14610298737421724516418),(1300,140750106255527),(1301,13909259409475521249300),(1312,180324604911641),(1315,8377269068686499480202566817071126),(1318,60480388055072),(1320,50582232760328),(1321,23690002500),(1322,15384967400829044949012),(1325,24696447015),(1326,3481929),(1328,1860056472005361702),(1331,1139548159443697837),(1336,1860056472005361751),(1338,414348759582015496),(1339,69824827482120),(1345,124830114018639879542071318),(1351,15237506057473788264470),(1354,11363433064927097757716),(1355,1720444882952806479),(1363,23018913800),(1368,122060220833945),(1371,37782953658532082238308398),(1373,193522435866701),(1375,1720444884832018526),(1378,572025879535534128),(1379,1589793210597842966),(1382,66497856833787026402869393),(1383,37480722203628425615786033),(1388,1117010915222388856),(1392,103915527094429),(1396,1860043277261791270),(1397,128452943622030072050450498),(1398,210015244378174),(1399,9408965508355497230498),(1403,1153018272503038109),(1405,9335169515514951745656),(1406,963853893275656326),(1413,572025880273715260),(1415,544992186069606422),(1418,50582098542600),(1419,17114218662),(1423,1035944471051493460),(1427,1044959369370869893),(1430,124257968726189),(1435,180324470693905),(1440,1612349146651090982),(1441,135255970693295),(1447,14094924843452591824990),(1449,23623360529),(1451,8120885273),(1452,945897420524478472484675240030),(1453,684626311486185496),(1459,6494006103054195196039),(1462,139100905914530),(1468,138004548583588),(1472,69827109380183),(1475,56630687563798),(1478,1116994974048518160),(1480,186923084324932),(1486,633902378470284645574051872888),(1488,1022438075987951764),(1489,633902378470284644474674446456),(1492,140754603163870),(1494,210015244501051),(1496,3014763),(1497,1261030437799796758),(1503,1135043458157117600),(1512,66498853138074699540144136),(1517,1711436584051941421),(1527,990910129817288852),(1530,990910129816248341),(1534,1720513056432185438),(1536,1720444884026376251),(1537,76170370389032406965518484),(1543,51681610170376),(1549,306262368525139976),(1553,139654889177183),(1555,572025878327296032),(1556,14942434715137905098818),(1557,1121517267924459668),(1565,423360907108884500),(1569,3468402263757861158932),(1574,4686022494356213825568),(1578,180324470562833),(1583,23622967328),(1584,17114833056),(1592,3088737),(1593,193520354926609),(1597,1035946126090641542),(1598,977398225181523992),(1599,180324604911633),(1602,9150292209824074612856),(1604,8154032906457613582396),(1608,463922444504399880),(1610,1540298698834763798),(1614,8120942624),(1615,572025878461456413),(1616,69827377405981),(1624,140204712886429),(1630,8486204891529061244949),(1631,196819494387791),(1633,60479313936416),(1638,563009333223718944),(1641,8120942684),(1647,9371648620261259255829),(1653,9076770979996407218326),(1656,137997232955417),(1662,140204712829085),(1664,136905774579814),(1668,5838807065),(1670,15235268758),(1673,562999987039109142),(1674,68724644610080),(1675,8523816985),(1676,1126035162276708530),(1677,990910679573217413),(1684,1612380482732572742),(1685,23623090193),(1692,135251877003414),(1694,8120721449),(1697,544996034964373574),(1698,9076770979996205965462),(1704,9076798002144061571207),(1722,8523669571),(1723,56631157776451),(1724,572017632124321824),(1727,23624130592),(1730,17114120342),(1735,1153060608667254963),(1736,1153061709319946447),(1752,180326148710470),(1753,14021002745424701399110),(1755,4686036005155095879712),(1757,954848886466486293),(1767,16040902799),(1769,8744747577974843482260),(1777,572025879065755680),(1778,1130524467044843668),(1779,136904768684247),(1793,5838675988),(1796,1153061705090981983),(1801,1333091880732491801),(1802,315269567779864584),(1804,193522435358749),(1807,14967029965),(1808,193522435727392),(1821,23623360604),(1826,1004424227167240348),(1828,1148554808540168344),(1829,180326819881028),(1830,7859033637662579933320),(1838,1720444884832018511),(1839,7859051647112414560389),(1841,1585447393909014536),(1842,2576128490155799620174094440710188),(1845,180324470693913),(1847,69827377963093),(1852,1711436585125765173),(1855,1720444885033345118),(1856,24696963117),(1863,1612356293946564646),(1864,1153060603028578328),(1865,1720444882952626235),(1866,1783483730447704105),(1876,1148557008704340130),(1877,1139547060065779832),(1879,140200350449824),(1887,544951499508334612),(1890,131407076245671),(1896,544958097047887892),(1899,1387141124380196884),(1911,140754200207513),(1913,1035913686403563553),(1914,193519214133277),(1915,139648446742561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613987 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac0bd853f105d 0x17ec017417b8962 0x1fb2081c10302f6 0x1ac081817b85ce) (w 0x25fc24f4103800a 0x6962ff83c3042a 0x41e08381130e79 0x20c1ec83ad05f1)) (q (w 0x694083411380d2 0x52408980cd02ea 0x1e4450e8503039a 0x327428a806b0c06) (w 0x20ba0bdc06b02f6 0x696173806b0246 0x6e081801b02f6 0x1ac44082f11121))) (q (q (w 0x1e4448d87930d6a 0x40e305878f0ef2 0x57a00dc01b1a2e 0x166c10a86530bc6) (w 0x524089817500ae 0x22e426581cd0696 0x2874035853309b6 0x140c30180150f22)) (q (w 0x1fb464e860318e2 0xb9c00d806b1122 0x6c68b81030037 0x41c0ba401b834a) (w 0x1424512825d008a 0x44c198882d1162 0x244c281806b0292 0x143c88a1d0f12)))) (q (q (q (w 0x126c03587ed0c06 0x6e430187911236 0x198400940458a4e 0xd74044809b04f6) (w 0xd2c13282bf09ce 0x20a40ba8107002a 0x70c3e7808b1036 0x22e41a584cb0372)) (q (w 0x114669806b09b6 0xcc2009c06b0fda 0x11604581b7017a 0xde418082d107dd) (w 0x1143e340578bfe 0x43a022c217042a 0x16c45df8045024e 0x139c13082b9068e))) (q (q (w 0x133426586010386 0x189c32f8bfd09b2 0x52402b83570cba 0x1e1c47685270372) (w 0x14304801b002a 0x38ea022c01b0026 0x4c30487911236 0x60a022c01b008a)) (q (w 0xd2c044c01904ca 0x1faa05ec4db0fd6 0x224190834b1616 0x6c0098045017a) (w 0x1e1c47682868027 0x4a022c78f0ef2 0x139a009c01b0382 0x22f45fe888f06a6))))) (q (q (q (q (w 0xd5c0a484cb0a4e 0x52402b8e3b002a 0x23b400d87df0372 0x180c3c8891b0f0e) (w 0x70403580131122 0x1ac77b40138036 0x6c009851500af 0x2d3c01787fe8113)) (q (w 0x25ec26e87d10292 0x17fc301878711da 0x180c3c8891b0a52 0x6c00980570112) (w 0x4c351801b0382 0x7341be40138036 0x115c010845a8037 0xec403a89d107be))) (q (q (w 0x2e441e883db07ea 0x882010c39b0756 0xd841b8809b16ce 0x179c6868d390606) (w 0x6dc010820300af 0x73c2ff8149046e 0xbc43f64089802a 0x1ad469e8089017b)) (q (w 0x246c3c489130f26 0x1804160878f0ef2 0x1e4450e88a707ba 0x92c40887cf0c16) (w 0x226035801308ee 0x15242a380410041 0x141c26684b88043 0x27443138c010622)))) (q (q (q (w 0xe741d085810dca 0x32fc2ab822507b6 0x3a042c880210a6a 0x16940b985c50b82) (w 0x1e244898d3d07ba 0x28743c388ed12f6 0x182c3c787790f22 0x79c0718a548043)) (q (w 0xeac27d89ed02d6 0x6dc02b82030736 0xd2c0a481cb046e 0x1f1c06580150bfe) (w 0x1e2430082310042 0x28743c986d10d6a 0x1e3c3bc87911236 0x11dc12580130c16))) (q (q (w 0x22430080130582 0x204411b87cc8083 0x1ac020867f00af 0x39bc00a86010026) (w 0xf7415d40418112 0x48c66f88a7103e 0x1e1c4bd87891226 0x2263058791143a)) (q (w 0xba2010c6370041 0x6744a28e6f009e 0x1e2448983dd0042 0x182c3c8891b143a) (w 0xc8c1ce830a8043 0x11744a285cb0876 0x137454a8a0b00ba 0x34f401087ff197a)))))) (q (q (q (q (q (w 0x1e2448987930d36 0x1e4448d878711da 0xb04305878f0ef2 0x92c02080890c02) (w 0x86035801308ee 0xb0c0d781e1020d 0x79c51582df0996 0xaf42ce809b0502)) (q (w 0x52434d834b0f92 0x1de411887cf0396 0x18043c88a1d0f1e 0x1ac30587930da2) (w 0xb444d24041802a 0x26c39e81af089a 0x1f2411b81b700fe 0x72c02080e30696))) (q (q (w 0x1f3c29c85fb0292 0x28743c787790462 0x1e4c36886010f22 0x2f400a806b0c16) (w 0x246c3c986b51a7a 0x182c3c787790f22 0x2a445c404180d6 0x154423b824b0026)) (q (w 0x5d2027c06b0042 0x13a03fc1490396 0x10601080130082 0x1de43c388ed16b1) (w 0x7a4024404f8f1e 0x165c49f86c1055e 0x133426c804f0b56 0xa4c29480450996)))) (q (q (q (w 0x23b43c986d10a2a 0x1de43c8891b0f0e 0x34f41a5860b0f1e 0x842a884770496) (w 0x15a024c0130082 0x12433f8e6f002a 0x104009806b0c02 0x1fd411487b88083)) (q (w 0x11412886db0a8a 0x1a6c28a82930a52 0x28743c388ed0f26 0x14ca022c7911236) (w 0x1e4448d81231dee 0x12c191830a8093 0x251402e85cb0876 0x137407e8a951416))) (q (q (w 0x984022404b9226 0x154402581490f92 0x287448d878f0ef2 0x1a6c3c388ed0f22) (w 0x5423b87890f26 0x11468b87d0808b 0x1e3c3bc85510096 0x23b43c88a1d1236)) (q (w 0x1e243c9869b0f0e 0x8402080491cde 0x34f423b824b0c16 0x350a010c06b0026) (w 0x39742d783b10b92 0x23ec5a788868083 0x1f7c3e181b90292 0x145468b8d2b193a))))) (q (q (q (q (w 0x246c3c388ed12f6 0x1ac448860b0f22 0x16b415585c4808b 0x1161ab80448093) (w 0x3b5c128404b8042 0x1bc03a8795044e 0xfec1ed86130b8e 0x25f457684ed07ee)) (q (w 0x34f431b834b0096 0x1e1c47687930d36 0x62c4448791143a 0x1ac01088910092) (w 0x4c305878f0ef2 0x13e1c8893e8097 0x137c26783bb061e 0x34f4025888f04d6))) (q (q (w 0x1e2446b87930d36 0x124444878711da 0x1de403580211122 0x12e009860b0f1e) (w 0x116010834b0089 0x1f0c034807f0fbd 0x15e59b83db1cd6 0x1144be8aed09d9)) (q (w 0x1e1c4768d3d0c6e 0x62c03588911112 0x12c071805707ee 0x182c3c88a1d0042) (w 0xa4c02740458026 0x133c10c804f8a2a 0x15c1fb8045111e 0x34f4024804b01c6)))) (q (q (q (w 0x1e4450e878711da 0x4c305878f0ef2 0x8403588911112 0x12e6ba886c808b) (w 0x164434d88ed0545 0x14c452687510e8a 0x194a02bc5a50a22 0x287c5e8405d8bc6)) (q (w 0x1fe2c88a4c80df 0x23d4032859b02e1 0x2a652985308113 0xeb43a8803f19d5) (w 0x7201fc0a90a62 0x2a6222810b079e 0x346c3dd861b06b1 0x3c22284a11856))) (q (q (w 0x4546f340bd8be2 0x7ec59382408197 0x37c20c801d0ebe 0x85c2ff82e50a72) (w 0x2f433e848481fb 0x30ea081c4cb074e 0x15c56741078382 0x169431b8a4d041a)) (q (w 0x41e28a810680af 0xd6c119410f81ee 0x35e4526820d0c4e 0x14542d281c11312) (w 0x144457586b08227 0x13440e28c3b02c6 0x21943fd8dbb09c2 0x33c4328415f80fa))))))) (q (q (q (q (q (q (w 0x11d458f815f0696 0x19f431b800f0996 0x1944514853c82bf 0x5ae1a588e706c2) (w 0xd7c081810f02bd 0x5aa0afc67d0be2 0x1f440b5c0150cfa 0x132c0af87df09ba)) (q (w 0x41a081c1030be2 0x57e2658c2b01c6 0x1a6c3ae877904d1 0x39fc3d987ad0f5e) (w 0x143f187e50fd6 0x140c081800f02be 0x132c61580e30186 0x17c42508365002a))) (q (q (w 0x229426d888682bf 0x5ee4b887de82e3 0x5c444784d90225 0x26220c1c17b001e) (w 0x5c40c1818b8c3e 0x6ba0b8c17b001e 0x26c04081ab01a2 0x99427381f50182)) (q (w 0x34600a81cf057e 0x40e081815f02e1 0x2f61d384850179 0x48a044c0150111) (w 0x17c4265808902d6 0x18dc48784cb017a 0xe9c28f82a88113 0x70401f40bd8186)))) (q (q (q (w 0x30c28184a10be2 0x30ac07183a70736 0x224201fc4cb002a 0x88458b40c381ea) (w 0x19c40a685e31686 0x17c400781611752 0x19b207ac3630cf6 0x254417e85e31d8a)) (q (w 0x48c24786168247 0x3c1b180f50a42 0x15aa07ac67b0be2 0x30a091c3b10772) (w 0xd7a01fc03f01ea 0xe1c061815f8cf6 0x1fb201fc5f1007e 0x22401f817b017a))) (q (q (w 0xfe00a81030996 0x2fbc1cd869507b5 0x1f4265810701c6 0x2f601f87e90113) (w 0x30e07e8217024d 0x1f2c0e4851500dd 0x1be265834b01a2 0x18dc06181131145)) (q (w 0x1bc40284e10cae 0x1be01f87e9017a 0x1bc45b890f05f5 0x1be00a8637007e) (w 0x228c28a81c100ad 0x1fa443c84cb0186 0x137440284d9099a 0x195c01f806f111a))))) (q (q (q (q (w 0x1fa43be888c80af 0xfc03780570a2a 0x15c65888b680af 0x1bc44684dd100a) (w 0x16a02bc03f0996 0x49c172853901be 0x70448588a3042e 0x136c44684cb0a2a)) (q (w 0x22d430f84e3100a 0x136c044888c80df 0x1fa402b806f116a 0x13140d4406f807e) (w 0x73c37c8095066e 0x19d2044c121001a 0x2562d1839b1bca 0x2234271857b1009))) (q (q (w 0xfc02b88b509b6 0xd8c0f540bd8996 0x2f406fc5f70796 0x2f601f806f116e) (w 0x1ad41ef876b02c5 0x272c38981370a26 0x70403e8a410f4e 0x209c0a6805a81fb)) (q (w 0x77461d405b85f2 0x16c281851f0a42 0x22a40e080fd075a 0x137c265888d10f2) (w 0x136c2718805099e 0x22dc3f480bd116a 0xfe01f805700de 0xac40df82f70b89)))) (q (q (q (w 0xae4273405780fa 0x7202dc01515ee 0x107468d810b00ee 0x11dc446844518fa) (w 0x1be01f81510996 0xd40378027007d 0xe2c061403f807e 0x30a05ec01500df)) (q (w 0x53c44641038cae 0x40c45b80df072a 0x20140e280bd116a 0xbac1de40bd8fd2) (w 0x262428a82931d1e 0x23b43bc82851d02 0x330c3a2874b12f6 0x5f445b85330b4a))) (q (q (w 0x228c0e288a9007e 0x44e3f48103900a 0xfc2d2851503fd 0x22343f480ef038a) (w 0x20420180ba8243 0xbfc0e980991b1e 0x346e7829d052e 0xd8c3b68b9d0e76)) (q (w 0x22dc48780df0c72 0x18dc2ff81130242 0x5405e88a3100a 0x260413f893e8133) (w 0x16544bd8779197e 0x1d2c2e486210c46 0x34544f38ccd0e8a 0x44e43c88a90a66)))))) (q (q (q (q (q (w 0xcb445181c5007e 0x201405e8099116a 0x20405d40998fd2 0x16f414b81d3081e) (w 0x5fc722800d1b9e 0x18a406f86390eda 0x40c1338121116e 0x26440287e91146)) (q (w 0x3600a806f002a 0x3bc0e2869313e9 0x201400688b5065a 0x82a006c7e9007e) (w 0xa4c74083b914b6 0x228c2d2833514c2 0x30c47685151152 0x1d143a5891b0ef2))) (q (q (w 0xfc67e88b70dee 0x23b455f88a280df 0x310c3a280c30b96 0xfc32b85150dee) (w 0x8b2040c1c101ee 0x17fc04088b70716 0x343f4806f111a 0xeb4413406f802a)) (q (w 0x2b442983510262 0x20429080868103 0x27143e58c550736 0x1d443a482650d6a) (w 0xf2c08985330642 0x228c6f188b706c6 0x20e2040c03f0382 0xd44043c43d0876)))) (q (q (q (w 0x244c4e2826508b2 0x44c3a387490642 0x228c454853312d2 0x3dc6f188b706c6) (w 0xfc4518081111a 0x2c9c05540818382 0xcfc2f382e503f6 0x20410b80c301be)) (q (w 0x1fa4006806f116a 0xc941958544801b 0x714077887e80df 0x343f4803f100a) (w 0x21fc5fa8b148103 0xfc27c81c100fa 0x3a5204cc00d0fd2 0x271470986ab0dfe))) (q (q (w 0xc9416c86d111ae 0x3cc3a887470e92 0x21fc2998b1513ce 0x187c0e0807d1152) (w 0xfc45b8099116a 0x1fa40408453001a 0x24c29083e28133 0x2ecc0988827106e)) (q (w 0x38c3a883ad0d6a 0xfc43f853314a2 0x1fa404c81c100fa 0x21fa040c081001a) (w 0x3dc006803f0382 0x3604087e9111a 0x286a040c5090245 0x5418b4093802a))))) (q (q (q (q (w 0x2b600a8ae08133 0x2db205dc01515ed 0x5427540bd802a 0x40e00a895881bf) (w 0x1c5a089c015072d 0x545774121802a 0x53e00a84e6824f 0x25320b0c0151d51)) (q (w 0x543e4416b802a 0x5f600a878a82e3 0x34a0bfc015046d 0x5406d40d3802a) (w 0x60e00a871481b7 0x192046c0150119 0x540f84065802a 0x6a600a87e6834b))) (q (q (w 0x88a0d5c0150665 0x5401641b5802a 0x6de00a823a805b 0xbea0dfc015069d) (w 0x5413c41d3802a 0x78e00a887683bb 0x98a0f5c0150715 0x541ea41f1802a)) (q (w 0x7de00a825e83eb 0x223200ac0150281 0x9c0064141863a 0xf4c069801c83fb) (w 0x351424c84930a4a 0x54463e8445014e 0x1dc63d85fb08ee 0x223463e86570292)))) (q (q (q (w 0x7f423b800d02a2 0x140c190824c814f 0x74c4468243013a 0x29c45b890f037a) (w 0x276402803f0c6e 0xd640d1866b0285 0x11dc0a88c7d088a 0x2a413740a78bee)) (q (w 0x328445a40a98286 0x140c06b40d3900a 0x29c6018d5101c6 0x22d4196803f0346) (w 0x54463e84450bee 0x201400681bd08ee 0x29c0c480a8814f 0x340a88c7d088a))) (q (q (w 0x50406988b708ee 0x276402809d116a 0x3425180271119 0x3604e800d019a) (w 0x2762f8867d06bd 0x1d2c288850715d5 0x7fa053c1ff073a 0x1694054c5150382)) (q (w 0x27604e800c819b 0x1f7c443818b111d 0x10ec00b80a881a7 0x244c46b84590c7e) (w 0x14cc4f38747064a 0x22940e0861f01ee 0x5e07b80cd001e 0x2a63f183430fd5)))))))) (q (q (q (q (q (q (q (w 0x1284069804b002e 0x274006803f001e 0x4dc036815a802f 0x10f4123809d8772) (w 0x25ec22c85cf0876 0x25a43a387451226 0x70407b88b10a66 0x5c3f688a71122)) (q (w 0x34250800f007e 0x1a241498e94802f 0x29443a283b911da 0x39403e85331986) (w 0x221c08381c101e6 0x3c58f888910ca 0xaac1038730819b 0x3343ef40d382e6))) (q (q (w 0x35e250810f019b 0x25a2083c67d1d21 0x18dc0838533014e 0x33400787e30b4a) (w 0x3a52053c00f0096 0xe0c12b83571802 0x23b44e281cf07ba 0x1d143a482a716b6)) (q (w 0x16943f285331986 0x19f41a58e910e5e 0x1cbc00787e30096 0x128406680d7014e) (w 0x29e1a187e28097 0x3c06b804b0151 0x2a64dc845c8097 0x297422c80871481)))) (q (q (q (w 0x2a435686b11226 0x3dc03e868300fa 0x1fb445388b11122 0x3c01f80170096) (w 0x57a00bc00d0942 0x12e00b800d0be2 0x21e07b81c114e9 0x3400b80f50095)) (q (w 0x5c065800c802f 0x17c40e0827c8097 0x33444840a9888a 0x2a407a807d010e) (w 0x29c4c387ec810f 0x12c04387830fd6 0x5c006800f007e 0x205c34d8166802f))) (q (q (w 0x267c3ad87a503d2 0xfe30f86930c86 0x360068035002d 0x6fa00bc1471851) (w 0x10642b782530b72 0x14e417285fd042e 0x3444c83690097 0x342444c4087916e)) (q (w 0x29e04387e9001a 0x143426784df01a9 0x342403140a98c3e 0x29c3f4800d1132) (w 0x340ec40a79146 0x33609c83fe8197 0x29c3f4800d1132 0x14c41b78744814f))))) (q (q (q (q (w 0x22dc4c8850d1146 0x228a06ac00d1132 0x29c06a8b8705c6 0xdf206ac00d1132) (w 0x8740e88b8d017a 0x151454187cb0612 0xac0f486890462 0xb7416d844106ae)) (q (w 0x238c241898f0b5a 0x23b40f789c50ef2 0x1d2c368869b11a2 0xedc3a887450e92) (w 0x1434451879d0a62 0x22a443c88b71322 0x3444c88b5014e 0x17d46c88afa8057))) (q (q (w 0x32c2c388a302c2 0x15b406a802b0cf2 0xae0068899116a 0x2f628181091d55) (w 0x26c45187a902e1 0x206c45b81af1322 0x45c67e834b09f2 0x6f40e188050f96)) (q (w 0x2264053802b0372 0xae00688b50ada 0xdec15a83750205 0x1ea402d81a881ab) (w 0xe5464f8805039a 0x19fc41588a3111a 0x195c286861f1322 0x3444c8637014e)))) (q (q (q (w 0xd142d3866281af 0x152081c5c70b8a 0x112408986750b76 0x1566f284730bb6) (w 0x44c008842300a5 0x387c23984470892 0x3400d80ad00aa 0x46053811702ea)) (q (w 0x6e1b68acd12b9 0x1f2c00d80b90021 0x40c15380af03c6 0x137c2718805022e) (w 0x14a41cd80690996 0x1de43a28e4b07b2 0x6e439b88d114ba 0x228c2c383b505ea))) (q (q (w 0x22dc05388a910f2 0x3444c83c901ae 0x3254321401188a6 0x1d1c3a288d711a2) (w 0xb8c053401b8a52 0x4606b88b70022 0x4444684db0035 0x3444c802b0196)) (q (w 0x273c24e82188023 0x1d14476804e80a7 0x1f2c5628b530b5a 0x73405d817f054e) (w 0xf24029880509be 0x143430f8c9f0036 0x22a443c88b70cfe 0x3444c8637014e)))))) (q (q (q (q (q (w 0xed455382f480ab 0x2e43d440ad9132 0x29c2c381c30f96 0x2be00688990a1e) (w 0x70c60780950419 0x2e43e5807b0562 0x228c2fa83630f52 0x223408b8175015e)) (q (w 0x201405381cd09b6 0x143c00d84cb09c6 0x25602a800d1132 0x70c21489d7181d) (w 0x7c04487cb00f6 0x21e40ba80950f52 0x137c26583c91152 0x73426d888d022e))) (q (q (w 0x143c00d84e3100a 0x226053800d1132 0x1bb402c816d02e1 0xd8c227801d0062) (w 0x1a405688a30142 0x201408b81cd0112 0x132c26d84e3111a 0x29c02a850f0036)) (q (w 0x3444c80110056 0x6e64481ae8023 0x22d4098823503ed 0x201413d80c08057) (w 0x6f432980830f96 0xb4426581b90386 0xae429485310bc6 0x5c43a283030692)))) (q (q (q (w 0x228c1b782170bfa 0x22d428781311322 0x2264053802b116e 0x3932015c011001a) (w 0x22fc4ff40318106 0x73401840558a52 0x138c45b88050142 0x226405380551322)) (q (w 0xb8c0254031801a 0x29c01888a300b3 0x143c013888d001a 0x4c400688990056) (w 0x10c2015c0a70022 0x1bd42404031839a 0x1a62e585930d1e 0x6f440281171599))) (q (q (w 0x246c69585310f96 0x2ff418087b106e6 0x1674533865500ba 0x29c2b68349017a) (w 0x264445181710bfa 0x4c40068899116e 0x3e40cd89c68113 0x2eb44c2868d00ea)) (q (w 0x12409e813f037a 0x1d2c35c88ed0ef2 0x14a440287510e8a 0x98404484cb09f2) (w 0x22dc4c888a302e2 0x226409888a910f2 0x29c006856d017a 0x1d340b88366812b))))) (q (q (q (q (w 0x4c445a8095046a 0x6a015c02b0022 0xd1c05d835704e6 0x5c40e681170352) (w 0x20ac4518805111a 0x143430f8991193e 0x226405388b70cfe 0xe200dc637001a)) (q (w 0x5d4239844f006e 0x223440281cd022e 0xd8c26584db09c6 0x1a201bc8ab0bd2) (w 0x743218645003e 0x1d1410f88d711a2 0x15429488a30e8e 0x143c09e813f0792))) (q (q (w 0x361401b88a910f2 0x2264015801b0142 0x4409880a7001a 0x6e31e80a88023) (w 0x14c4377841b0e89 0x64c19484e109a2 0x16c1c0401f8a1a 0x16b412a402b8cfe)) (q (w 0x14c44028745003e 0x22a443c81b9039a 0x22642868011014e 0x7bc3a24037801a) (w 0x64c00f85310b5a 0x1740f0401f8a1a 0x374c04f809b011e 0xe60d7817102ea)))) (q (q (q (w 0xdf42f4821304b1 0x27c01d814f08e6 0x6bc01c87a91036 0xdc00f8805022e) (w 0x22a443c84cb0112 0x21c0088321014e 0x15b445b89911146 0x7e0068899116a)) (q (w 0xe7c01481850331 0xe3403a80f9138e 0x3b42a28251037a 0x106c3bc8e930092) (w 0x1d143a588d111da 0x22a443c801f1092 0x2264043850d0022 0x27ca00fc8b7001a))) (q (q (w 0x70c1ab8a770036 0x7343e5838100f6 0xcac33f880502fe 0x18dc30f832d064a) (w 0x29c4548879003e 0x22dc28680110642 0x6e043800d1132 0x7e04d814f06f9)) (q (w 0x243c2b6874d1745 0x44190800d116a 0x161a014c01b0cae 0x228c3e581310386) (w 0x6dc04182650062 0x143c0508363071e 0x201400d8321014e 0x22640088029065a))))))) (q (q (q (q (q (q (w 0xa3c4114031801a 0x3244106875104ee 0x1ec0e1831905ae 0x346201bc8990cae) (w 0x9c150888d08be 0x1ea464282211036 0x5416781ed00c2 0x2e3405882bd0c66)) (q (w 0x3abc15380370f96 0xc406585f906c6 0xc9400d8321001a 0xcb440281cd0656) (w 0x4605380110052 0x324200ac10b0329 0x25c72f401b80f6 0x9e045811b03e6))) (q (q (w 0xa52014c1db0a99 0x264445c4031875a 0xde007889b114a 0xe619684e313cd) (w 0x380a01dc18f1139 0xf6007803d01de 0x138c06c8055114d 0x3401d80ff065a)) (q (w 0x1ff202dc011001e 0xec286861f0072 0x61a01dc89d1136 0x44007850d00b6) (w 0x3fa02dc00d0076 0x3c00680a3007a 0x2854306403d8022 0x1fb445381c500bb)))) (q (q (q (w 0x28c00780ff007a 0xea01ec011001a 0xee3fe87e1038a 0x14cc52885c911f9) (w 0xcb427183b501d2 0xdc3f688a71102 0xf401d80ff00b6 0xde008800f001a)) (q (w 0x71477989910fd9 0x3401d80ff006e 0xd401e8011001e 0x1fc47a40378022) (w 0x12ac28184930b46 0x261c5d4874d0c72 0x34008862b0cee 0x19201dc1bd006e))) (q (q (w 0x291c28187451afe 0x18ac33b85ed0b0e 0x1ffc3e88139076a 0x4400680a3001e) (w 0xdc01d87d10382 0xec77783f08077 0x28c09480370cee 0x9fa01dc011001a)) (q (w 0x1de465f8ab71302 0x1884311859512f6 0x34543a2874b0b92 0x138c2998039199a) (w 0x1f8444d81c5065a 0x3401988691126 0x14ca01ec011001e 0x229407784e30232))))) (q (q (q (q (w 0x385202dc00f0fc6 0xed4077810100fa 0x1de452d855680c3 0x142c55b898112f6) (w 0x16542c987450e96 0x14cc02a85c90c46 0x138c01c8631199a 0x18400287eb065a)) (q (w 0xb201cc05b076a 0x138c1b180550a06 0x71477987eb065a 0xdc00780390372) (w 0xd401d803d0022 0x4c432d402d8022 0x1f44e587a70a06 0x3c3ff83b50202))) (q (q (w 0x704008800d0ffa 0xe401a87d08073 0xb601b8011005a 0x1faa01bc0350fd9) (w 0x1a2434b4039806a 0xee77a813b026a 0xda019c0330fc1 0x28c44d403d8712)) (q (w 0x27ac491837e80ab 0x5ac28680d50272 0x13e467e867d114e 0x3c45283270696) (w 0x264402a405b80aa 0x5ac0dc805c80c3 0xdc481834b09f2 0x16c02a80611172)))) (q (q (q (w 0x34008802d0202 0x634066858c80b7 0x19c007805b111e 0x16e006801100aa) (w 0x3402a8d09064d 0x15202ec01100b6 0x16c00680619192 0xda02dc05d0022)) (q (w 0x16c01c899119fa 0x4402a802d00ba 0x31cc0d34039801a 0x1434538817f0e8a) (w 0x16e007818d0cfa 0x17b46588d9102f1 0x163433e805b033e 0x19c0168039111e))) (q (q (w 0xe6006801100aa 0x392c22080250d09 0x17bc4e288bb0d7e 0x11c3a2874911a2) (w 0x2e1c1da89cb0a62 0x224c0c58038808f 0x16e0068011001e 0x17cc02d815f1139)) (q (w 0x13a02dc011001a 0x235c47689cf0cd2 0x27ac68987470e8a 0x187c09c81c10436) (w 0x3c436889f0a1a 0x264401c805b0022 0x57c453404f80b6 0x16a02ec00f1a02)))))) (q (q (q (q (q (w 0x70402340658a1e 0x13c02e80651aee 0x48a023c01100b6 0x398c0b18533099e) (w 0x2974359891b1482 0x13e03e86e70dd2 0x141c02981230f2d 0xee403e80d30c3e)) (q (w 0x1424091805680b7 0x19c40bf85a30f8a 0x16c44e867b06c6 0x224c027802d1a2a) (w 0xe44348895001e 0x13e281800d0022 0x96460d839b1659 0xdfc09885df052e))) (q (q (w 0x196c5d4867102fe 0x5c44e867b06c6 0xc84192832b130a 0x224c03e80d3005a) (w 0xe44348895001e 0x5e2818011001a 0x13c52884cf01f9 0x225403e80171a2a)) (q (w 0x5e006803910d2 0x1c040378d150745 0x3941dc876b0d12 0x30ec60789cb01e6) (w 0x22544348453002e 0x3c449807d01a6 0x5e01c800d0022 0x1e8409189c51481)))) (q (q (q (w 0x24fc19280fb007e 0x34c29385070a22 0x187c029814700fa 0x34240e08016807f) (w 0x4043f64017808e 0xcc00787e31322 0x5c00884a7001a 0xc9c4c8803c809f)) (q (w 0x3400b80330022 0x70c00d403d809e 0x3c3f1817f0f6a 0x26443f6867b0a1e) (w 0xcc016800f0fc6 0x4401e800d002e 0xc9a00bc011006a 0x6e019858d0f82))) (q (q (w 0xe4008800d008e 0xfc27e402d802e 0x1f453a8987113a 0x224c44284db01ee) (w 0x440078869112a 0x544255802d0072 0xb46848017001a 0xe4008800d0036)) (q (w 0x144432c400d802e 0x345c00640118b56 0x229c061804a802f 0x1b41ec401b802e) (w 0x12cc0bb402d8772 0x327429980730a06 0x3bc0e289b102c6 0x3400984451102))))) (q (q (q (q (w 0x3443e740338bfe 0x14cc0cb83f718aa 0xd2c27c81c118be 0x4c22980331012) (w 0x246c50e87930d6a 0x1e3c3bc8bb10f22 0x22e4440800d0c06 0xcc0b4889c8067)) (q (w 0x256a019c00d1172 0x72471080790102 0x20240bf87cf18e6 0xcc31b828d0cfe) (w 0x2ec43c8891b0c02 0x34301878f0ef2 0x5e00d80171102 0x1f440bf82cb0cfd))) (q (q (w 0x10245a981bb0f6a 0xc1c48487e10026 0x23b446886010032 0x18243c8891b0f0e) (w 0x5c10b800d0fda 0x79200dc0170fc6 0x23b43f28b530526 0x1de400d82f30b4a)) (q (w 0x1e1c3c8878f1236 0x3400b87ed0c12 0x12cc20b84ec802f 0x14cc73180f701de) (w 0x246c69e8ed1193a 0x1e4450e8a4100fa 0x224200dc00d0c12 0x6a019c00d0042)))) (q (q (q (w 0x2ec469e81590382 0x5c304878f0ef2 0x843ef4035801a 0xb9c0064039801a) (w 0xd2c20488fa807b 0x643da87d10596 0xf40dc8b530376 0x1fac23f87e10072)) (q (w 0x18243f687911236 0xf601a87e3001a 0xa4c29489e10b15 0x187c02980110a2a) (w 0x1e1c4768d3d007a 0x1243f287911236 0x18243c787790fda 0x4601a800d002e))) (q (q (w 0x2afc29486250da5 0x246c69e85150376 0x23b402087e50f22 0x1de42d285c10f0e) (w 0xe422986090f1e 0x1fb400889910fc2 0xf60068017006a 0x39fc61480c71309)) (q (w 0xe4229803d028e 0x26441608e810fc2 0x442a883dd0b4a 0xd43f287ed0092) (w 0x1e3c4768a1d0ef2 0x34f430487870f22 0x460068601002e 0x3403581eb0ab9))))))))) (q (q (q (q (q (q (q (w 0x58c039803a802f 0x1ad438880ef1362 0x180c3c8891b0f26 0xc46d84035801a) (w 0x14cc3438035032e 0x1e4448d8a1d0e22 0x226c0ab800d0c06 0x1c42298017114a)) (q (w 0x1de45d8801100d6 0x5e00686030f1e 0x6cc0988363060d 0x2ec4388806b1126) (w 0x34301878f0ef2 0x2ec438880110122 0x5c301878f0ef2 0x15744524017801a))) (q (q (w 0x201c06287fc8063 0x1ac06281908073 0x1c400d8157001a 0x1e3c3bc8bb10022) (w 0x56400680170c12 0x1e3c3bc8bb11a7a 0x5e00680170c12 0x8e401a8db1032d)) (q (w 0x1c4450e8787076a 0x180c3c8891b0a66 0x18a444d401b801a 0x114c64e85030036) (w 0x2ec4008806b00e2 0x5c301878f0ef2 0x1a3a00dc1c1001a 0x4cc1ef8a250c76)))) (q (q (q (w 0x133c71081b318be 0x1e4c35a800d0a66 0x1e3c3bc8bb11236 0x180c3c88a1d005a) (w 0xb643481c1001a 0x6c01683b511e5 0x1e1c468801100d6 0x5e00680170c06)) (q (w 0x34008806b00c5 0x1bf200dc0170fc6 0x191c243807512ca 0x28941d78313101e) (w 0x143c294800109be 0x1e1c46887930da2 0x1e4450e891b1186 0x1ac3f080c90c0a))) (q (q (w 0x3422980050fca 0x5c00880710036 0x944eb401b801a 0x894105402587b2) (w 0x16a45ed855b009a 0x17042e385c90456 0x137c2c98db301f6 0xed472583d9004a)) (q (w 0x1de4461801b0472 0x23444bd8a1d1236 0x1e1c3c8878f11ae 0x1f8406486050f12) (w 0x114c00b80050fca 0x34008807100d6 0x5e011800c8023 0x17fc0a582d11a71))))) (q (q (q (q (w 0x137c1fc83d08037 0x2d047048ae8805b 0x145423e403592f6 0xf6038819e8077) (w 0xfe404806b0ff9 0xdaa020c0711121 0x39e426581e70b22 0x1e4c34d80fb055a)) (q (w 0x1622023c78911ae 0x273a024c51b152e 0x162025ca130b9a 0xbe00885fd005e) (w 0x1ff2026ce6f0019 0x3743ff404f8376 0xc6464e87c7037a 0x246c017800d0a1e))) (q (q (w 0x20c00686030f22 0x441c780a1003a 0x168c694864c80a7 0x20cc54785030b9e) (w 0x25ec46883b5161e 0x15e00686030f0e 0x15a02cc2d30171 0x14e02983630262)) (q (w 0x7dc68683a90165 0x54041801d00a6 0x441c780a106c6 0xc84015880880a7) (w 0x164c01681b9025e 0x8e41e880251c42 0x14c45383b51186 0x287448d87791762)))) (q (q (q (w 0x1e1c3c8878f11ae 0x1430086030f12 0x314229802f02a2 0x4b2012c00d0022) (w 0x20c098817503a2 0xd8c0508057002a 0x9401888b9071e 0x4400680c5005e)) (q (w 0x5d405c8478804b 0xae08b84f90396 0xa2016c2bf00b1 0x7ec1d480431742) (w 0xb43e284c90996 0x20c1c7873f002a 0x1e4448d889d0142 0x3401280110c06))) (q (q (w 0x140c09340298c6e 0x2dc0fd83a916f2 0x16440b78529004e 0x55409784e30f8a) (w 0xe3c39f80290ffa 0x235c44e80a10106 0x1de43c8891b0f12 0x9400886030f1e)) (q (w 0x1a013c00d005e 0x226c63086290372 0x9444e800d004e 0x1e1a00bc017000f) (w 0x195c0068603038e 0x5c0178893000e 0x22c015804e804b 0x246c50a8d2b0f8a)))))) (q (q (q (q (q (w 0x1c32b86030f22 0x3401280171136 0x29421640078022 0x5e006802f000e) (w 0x1c017804d110d 0x2e0400b4025802e 0xc2012c00d004a 0xbc00b80251702)) (q (w 0x39bc44e4017801a 0x34ac01d81e4804b 0x1de450a82930b4a 0x1e443c788ed1236) (w 0x29444e86030f0e 0x5c0178893112a 0x31ea003c00d000e 0x4400680130016))) (q (q (w 0x4a005c007005e 0x44006800b0946 0x541d24007800e 0x111455880771a8a) (w 0x2e0a485ff0946 0x6ec29480450ff5 0x182c3c885151236 0x4400580330042)) (q (w 0x2892005c00d00d6 0x204c1da83af0002 0x629484cb09be 0x7a009c1d10541) (w 0xd2c01581af016a 0x180411887c50396 0x1e4450e87930da2 0x1c302878f0ef2)))) (q (q (q (w 0x13e40088117001a 0x3200bc00b1136 0x2c00b87fd0376 0x5c0c8889c802f) (w 0x221444d800d000e 0x2d4c01e40178016 0x3430287911236 0x2c44d801708a6)) (q (w 0x4c1228288803f 0x69c25480110016 0x6b40068601003e 0x2c44d801708a6) (w 0x246c44d803d0676 0x5c22986050f22 0x1c8a009c00d0016 0xa9c15b84cb0126))) (q (q (w 0x11e404280590172 0x2841b1847b02ea 0x18040bf867f0bf2 0x73408b80130c6e) (w 0x44005800d0c16 0x14402388d2802f 0x8bc1cd85530516 0x1ec59b8c7f0b8a)) (q (w 0x12c00b87c50562 0x1a6c46b8a1d0ef2 0x1e243c8878f0da2 0x1c08b860b0f26) (w 0x1ff40098895001a 0x221200bc0110016 0x3400b8071004a 0x150200bc00b0026))))) (q (q (q (q (w 0x4c00b800d09c6 0x4c4124808c8027 0x3abc47d80b1057a 0xd8c0088013001a) (w 0x180411887cc802f 0x1e4450e87930da2 0x1c302878f0ef2 0x7e0068013018a)) (q (w 0x544002850f0001 0x23443c986d10022 0x1e4448d88c30f0e 0x3400980070c0a) (w 0x2ec408b801f0003 0x34302878f0ef2 0x14e400b401f8022 0x164018850f06ee))) (q (q (w 0x5d409886bd00ae 0x19fc1b180a1065e 0x2c062860102fe 0x72c08b800d0026) (w 0x2ec400f80010022 0x34302878f0ef2 0x399200bc011022e 0xd3428680491576)) (q (w 0x440a880050672 0x12c3c388ed11a2 0x1e2446b87930d36 0x18143c8891b1186) (w 0x7e00680070026 0x9a40a283150ffd 0x429480e3002a 0x1a6c0a880050a1e)))) (q (q (q (w 0x246c3c3897b0f26 0x18143c787790f22 0x7c4048013000e 0x2c00680391002) (w 0x344ee80170022 0x2242000c0130a1e 0xc00080710046 0x1caa000c00d0026)) (q (w 0x129c15240058292 0x400440078002 0xb241f481b48017 0x444d800d8bfe) (w 0x4423b81808023 0x7e436640118002 0x5600080110027 0x2c26a812503b9))) (q (q (w 0x17fc0da40178002 0x1b2a00fc001023e 0x7c0e28ed101c6 0x4400084530636) (w 0x2d3a00ac015002e 0x7140ae8131142a 0x1b2c25680e30ffa 0x1e4c35a826d0062)) (q (w 0x182c3c388ed12f6 0x4406280150fc2 0x5e00086570016 0x17e406d8679017d) (w 0x5c44e826d0592 0x400a8011018a 0x36000800c8023 0x4366820103b9))))))) (q (q (q (q (q (q (w 0x4a006c00d002b 0x226468480138002 0x4400587e9116a 0x85419e4011801a) (w 0xb24086834103ea 0x408a81f90be6 0x3403040178022 0x3c452800b0fd6)) (q (w 0x152007c0170022 0x34008800b01c2 0x5c0be87ec802f 0x400780110016) (w 0x37c14c81f4802f 0xb24086834104ea 0x408a81f90be6 0x3c008800d0016))) (q (q (w 0x3402a80171a12 0x36c13a400d8022 0x752007c0010d96 0x4600082cd0222) (w 0x5e000805f0fc1 0x42ff811d0009 0x52c0a6874e800b 0x1f6c002801903ae)) (q (w 0x400b82c90bfe 0x7e00084ac800b 0x1fb410283930ab5 0x25ec46883c5034a) (w 0x1f8c1da86070f0e 0x1fb2010c00104da 0x156c1028b170a3a 0x4c458781650b9e)))) (q (q (q (w 0x2c3f183b50042 0xb24303878712f6 0x86000800504da 0x8fc0558183089d) (w 0x53400e4023842a 0xb540d5801b0fb6 0x9600082c90ffa 0x84006801f03be)) (q (w 0x8f200fc02116ae 0x36c04c844f056a 0x410a810d03f2 0x7c00487e88043) (w 0x8443d40098002 0xb240fc80110fb6 0x2b62010c001003e 0x17fc16a8d390fb6))) (q (q (w 0x400f82c91132 0x9b445180211192 0x260008009003e 0x7200fcac71c31) (w 0x7e408680110046 0x45400082c90fb6 0x71400f40118012 0x12b40da80250262)) (q (w 0x442f9800d000a 0x27f2002c0010012 0x138c10280350a06 0x1f4417f867b0242) (w 0x12b400c82d5006e 0x17cc00683271322 0x400480070592 0x1600880051a12))))) (q (q (q (q (w 0x1e0e086b30361 0xba2004c5a503fd 0x2c541d883a101d6 0x1d1c46b891314a2) (w 0x152006c4db0a66 0x4164401180ce 0x7e00082008033 0x1a42010c0010635)) (q (w 0x404c40238002 0x9e0008516804b 0x75a014c0010d49 0x4366402b8002) (w 0xbe00086d8805b 0x1662018c0010df5 0x438540338002 0xe60008398806b))) (q (q (w 0x9b201dc00101b5 0x4127403d8002 0x11600082d48087 0x692023c00109dd) (w 0x40fc40498002 0x13600081b48097 0x432027c00101cd 0x41a040518002)) (q (w 0x15e00081dc80a7 0x33a02cc00103e1 0x442b640018002 0x10444640118342) (w 0x2264038889c8083 0x1fa403887ec80b7 0x17e30f896a80bb 0x18602885ff00b1)))) (q (q (q (w 0x83c11e84950091 0x12c0028025056a 0x172012c05300a2 0x5c39980498016) (w 0x4c0d0805301c6 0x12e012800500c2 0x17644c805f1139 0x18e0018153116d)) (q (w 0x1740318733114d 0x144190803d0096 0x4c0d0805301c6 0x13c012800500c2) (w 0x4c2f980588027 0xc45b401380a2 0x1fa2012c0050082 0x2c3ef404b8006))) (q (q (w 0x39bc021404f800a 0x13c00587e9002a 0x2c0254051802e 0x14024404b809e) (w 0x3afa024c04b00a2 0xd401487fb01c6 0xac098814d003a 0xec022801b0bfe)) (q (w 0x640028885111a 0x21a4003404b8092 0x1e43e8006809f 0xcc003832100bd) (w 0x1e44027801500ae 0x92c00980190c0e 0x13e0ce8c26800f 0xd41908021116a)))))) (q (q (q (q (q (w 0xac0a68ad9004e 0x226401d85ff0382 0x12400c8005000e 0x2e0444340078096) (w 0xe001803d000a 0xc44687810021 0x1c23b8049000a 0x1e078803e8007)) (q (w 0x6740e0812b13e9 0x7c01680350092 0xa407180330642 0x17fc026814d003a) (w 0x6402d80450036 0x1c45a80050082 0x7400f8035005a 0x6c0268131029a))) (q (q (w 0x6402d85ff008a 0x1400180410092 0x11c25a8962800f 0x13401c8139004e) (w 0x19c21c80710bf2 0xc0208007004a 0xe0248151000a 0x7040ce8de3111d)) (q (w 0x221c442858d002a 0xc4000803d000a 0x10a003c0030076 0x5428a81bd1b6e) (w 0xc9c00b87d10b4a 0xec01880010016 0x22008c0070006 0x308c45280e3033a)))) (q (q (q (w 0x15c00a802902ae 0xf400c800500aa 0xc400086570016 0x2600380030076) (w 0xc8431b81c1009d 0x6e00280570046 0x169450a81c11b6d 0x195c01e801b1126)) (q (w 0xc01d80310002 0x1e00480070022 0x1444280f51121 0x2600380030026) (w 0x4c00b80f5006d 0x32008c0070006 0x22e403e81c1013a 0x229c44088090de2))) (q (q (w 0xa0c00580f5002a 0x642f982ff0442 0x1c1258013007a 0xc01d80310002) (w 0x2272000c0110012 0xc00280011c92 0x3132000c0070016 0x2c7c28781c1033a)) (q (w 0x68430f803d0b1a 0xbc0238005001e 0x423b800b15fa 0x17cc026803b0062) (w 0x6f410840078006 0x11c19387d102f6 0xec0188afd005e 0x3c0d085f3009a))))) (q (q (w 0x423b80030016 0x54c3ff4009800a 0xf400380090412 0xc84002800f0342) (w 0x2c57e802f008e 0xec018800108ee 0x1e00185f3009a 0xc00284ab1285)) (q (w 0x2600084770016 0x26ac0828465006d 0x400180090cf6 0x7000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h48 h52 h56 h58 h59 h64 h91 h92 h96 h112 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z929 114),(R u101 Z1933 101),Z3052⟩,⟨⟨Z173,Z4101,Z173,Z173⟩,Z1128,(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨Z480,(R (R u91 Z1390 91) u92 92),(R Z2379 u112 112),Z3641⟩,⟨(R u15 Z619 15),(R u96 (R Z1655 u92 92) 96),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z985,(R u101 Z1985 101),(R u57 Z3111 57)⟩,⟨⟨Z292,Z4149,Z292,Z292⟩,(R u85 Z1170 85),Z2252,Z3399⟩,⟨Z503,Z1500,Z2425,Z3680⟩,⟨Z709,(R u36 Z1727 36),(R Z2803 u120 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64)⟩,⟨Z405,(R Z1231 u120 120),(R u101 Z2311 101),Z3501⟩,⟨(R u91 Z541 91),(R u96 Z1537 96),(R u114 Z2580 114),Z3746⟩,⟨(R u48 (R u15 Z784 15) 48),Z1808,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2145,(R Z3237 u59 59)⟩,⟨Z455,(R Z1313 u58 58),(R u48 Z2344 48),Z3563⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 (R u91 Z1584 91) 96),Z2626,Z3791⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R u121 Z2940 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R u101 Z1937 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z181,Z4118,Z181,Z181⟩,(R u21 Z1133 21),Z2198,Z3322⟩,⟨Z488,Z1447,(R u48 (R u15 Z2386 15) 48),Z3652⟩,⟨(R (R Z670 u69 69) u79 79),Z1659,(R u101 (R u85 Z2736 85) 101),Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1010 u28 28),(R u101 Z1995 101),Z3129⟩,⟨⟨Z333,Z4156,Z333,Z333⟩,Z1188,(R (R Z2270 u100 100) u112 112),Z3417⟩,⟨Z507,Z1517,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3710⟩,⟨Z719,(R u114 Z1758 114),(R u56 Z2813 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),(R u121 Z2100 121),Z3187⟩,⟨(R u1 Z420 1),(R u121 (R u91 Z1265 91) 121),Z2325,Z3509⟩,⟨(R u91 Z548 91),(R u96 Z1541 96),(R (R u114 Z2589 114) u122 122),Z3760⟩,⟨(R u48 Z795 48),(R Z1813 u100 100),(R u57 Z2923 57),Z3913⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u21 Z1081 21),Z2158,Z3252⟩,⟨Z465,(R (R Z1336 u92 92) u122 122),Z2348,Z3569⟩,⟨Z596,(R u96 Z1634 96),Z2636,Z3820⟩,⟨Z894,(R u101 Z1894 101),(R u121 Z2944 121),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u101 Z1941 101),Z3095⟩,⟨⟨(R Z191 u100 100),Z4123,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1156 85),Z2204,Z3328⟩,⟨Z495,(R u21 Z1461 21),(R u48 Z2390 48),Z3658⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),Z2753,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1999 101),(R u121 Z3143 121)⟩,⟨⟨(R Z378 u40 40),Z4160,(R Z378 u40 40),(R Z378 u40 40)⟩,(R u56 Z1201 56),Z2276,Z3436⟩,⟨Z512,(R Z1521 u32 32),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3716⟩,⟨(R u15 Z728 15),(R u36 Z1771 36),Z2824,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2112,(R Z3207 u122 122)⟩,⟨(R u65 Z437 65),(R u121 (R u91 Z1277 91) 121),(R u48 Z2333 48),Z3515⟩,⟨Z565,Z1545,Z2594,Z3764⟩,⟨(R u96 Z820 96),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R u57 Z2927 57),Z3918⟩⟩,⟨⟨⟨Z155,Z4091,Z155,Z155⟩,(R u85 Z1104 85),(R Z2167 u122 122),Z3261⟩,⟨Z472,(R (R Z1340 u92 92) u122 122),Z2362,Z3598⟩,⟨Z604,(R u96 Z1641 96),Z2644,Z3825⟩,⟨Z920,(R u101 Z1901 101),(R u121 Z3028 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,(R u37 Z1970 37),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z286,Z4130,Z286,Z286⟩,(R u85 Z1166 85),Z2219,Z3337⟩,⟨Z499,(R u85 Z1481 85),(R u15 Z2395 15),Z3665⟩,⟨Z693,(R u101 (R u65 Z1704 65) 101),(R Z2778 u50 50),Z3871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u57 Z2067 57),Z3167⟩,⟨⟨Z401,Z4167,Z401,Z401⟩,(R u96 Z1219 96),Z2299,Z3458⟩,⟨(R u15 Z519 15),(R u96 Z1530 96),(R u121 (R u114 Z2516 114) 121),Z3722⟩,⟨Z777,(R u36 Z1775 36),Z2851,Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R (R Z2140 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z446 65),Z1305,(R u48 Z2340 48),Z3524⟩,⟨Z576,(R u15 Z1569 15),(R Z2617 u52 52),Z3784⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u121 Z2936 121),Z3923⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4097,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1108 85),Z2181,(R u96 Z3294 96)⟩,⟨Z476,(R u91 Z1384 91),Z2374,Z3613⟩,⟨(R Z614 u92 92),(R u96 Z1648 96),(R u114 Z2677 114),Z3829⟩,⟨(R u114 Z924 114),(R u37 Z1911 37),(R u121 (R u91 Z3038 91) 121),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,Z930,(R u101 Z1934 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z175,Z4102,Z175,Z175⟩,Z1129,(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨Z481,(R (R u91 Z1391 91) u92 92),Z2382,Z3642⟩,⟨(R u15 Z621 15),(R u96 Z1656 96),(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u101 Z1986 101),(R u57 Z3112 57)⟩,⟨⟨(R Z298 u69 69),Z4151,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),Z2253,Z3408⟩,⟨Z504,Z1506,(R (R Z2430 u79 79) u112 112),Z3703⟩,⟨Z710,(R Z1737 u50 50),Z2806,Z3878⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,(R Z1039 u92 92),Z2086,(R (R Z3181 u58 58) u64 64)⟩,⟨Z406,Z1235,(R u101 Z2316 101),Z3505⟩,⟨Z542,(R u96 Z1538 96),(R u114 Z2583 114),Z3756⟩,⟨(R u48 (R u15 Z786 15) 48),Z1809,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),Z2152,Z3241⟩,⟨Z459,(R (R Z1314 u28 28) u58 58),(R u48 Z2345 48),Z3564⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 (R u91 Z1586 91) 96),Z2627,Z3810⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),(R u121 Z2941 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z957 u27 27),(R u101 Z1938 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z184,Z4119,Z184,Z184⟩,(R u21 Z1142 21),Z2200,Z3323⟩,⟨Z489,(R u21 Z1449 21),(R u48 Z2387 48),Z3653⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4157,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 Z1189 56),(R (R Z2271 u100 100) u112 112),Z3432⟩,⟨Z508,Z1518,(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3712⟩,⟨Z721,(R Z1760 u100 100),(R u56 Z2814 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4031,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1045 21),(R u121 Z2102 121),Z3193⟩,⟨(R u1 Z421 1),(R u121 Z1268 121),Z2329,Z3510⟩,⟨(R u91 Z554 91),(R u96 Z1542 96),(R (R u114 Z2591 114) u122 122),Z3761⟩,⟨Z814,(R Z1814 u100 100),(R u57 Z2924 57),Z3915⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,(R u21 Z1083 21),Z2161,Z3258⟩,⟨Z466,(R (R Z1337 u92 92) u122 122),Z2349,Z3570⟩,⟨Z598,(R u96 Z1635 96),Z2639,Z3821⟩,⟨Z897,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1957,(R Z3099 u122 122)⟩,⟨⟨(R Z272 u5 5),Z4126,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1157 85),Z2205,Z3331⟩,⟨Z496,Z1470,(R u48 (R u15 Z2391 15) 48),Z3660⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,(R u101 Z2000 101),(R u121 Z3144 121)⟩,⟨⟨(R Z379 u40 40),Z4161,(R Z379 u40 40),(R Z379 u40 40)⟩,(R Z1203 u32 32),(R u37 Z2278 37),Z3437⟩,⟨(R u15 Z513 15),(R Z1524 u32 32),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3718⟩,⟨(R u15 Z730 15),(R u36 Z1772 36),Z2832,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z2117,(R Z3209 u122 122)⟩,⟨(R u65 Z440 65),(R u121 Z1280 121),Z2335,Z3517⟩,⟨Z566,Z1546,Z2613,Z3765⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R u36 Z1840 36) u40 40) u44 44),(R u57 Z2928 57),Z3920⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4092,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1105 85),(R Z2168 u122 122),Z3262⟩,⟨Z473,(R u91 Z1378 91),Z2365,Z3601⟩,⟨Z606,(R u96 Z1642 96),Z2645,Z3826⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),(R u121 (R u91 Z3029 91) 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z979 91),(R u37 Z1971 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z287,Z4131,Z287,Z287⟩,(R u85 Z1167 85),Z2220,Z3339⟩,⟨Z500,(R u85 Z1482 85),Z2399,Z3666⟩,⟨Z697,Z1712,(R u114 Z2796 114),Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,(R u57 Z2070 57),Z3168⟩,⟨Z402,Z1220,(R u101 Z2304 101),Z3488⟩,⟨Z521,Z1532,(R u114 Z2568 114),Z3724⟩,⟨(R u15 Z778 15),Z1782,Z2852,Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z447 65),(R (R Z1310 u28 28) u58 58),(R u48 Z2341 48),Z3525⟩,⟨(R Z587 u44 44),(R u15 Z1573 15),(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u121 Z2937 121),Z3926⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4098,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1109 85),Z2183,(R u96 Z3297 96)⟩,⟨Z477,(R u91 Z1387 91),Z2375,Z3620⟩,⟨(R Z615 u92 92),(R u96 Z1652 96),Z2682,Z3830⟩,⟨(R u114 Z925 114),(R u37 Z1913 37),(R u121 Z3039 121),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3958,(R u1 Z10 1),(R u1 Z10 1)⟩,Z936,(R u101 Z1935 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z178,Z4114,Z178,Z178⟩,(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨Z484,(R (R u91 Z1392 91) u92 92),(R u48 Z2383 48),Z3645⟩,⟨(R u15 Z622 15),(R u96 (R Z1657 u92 92) 96),(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R u101 Z1987 101),(R u57 Z3117 57)⟩,⟨⟨(R u15 Z309 15),Z4152,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1180,Z2259,Z3412⟩,⟨Z505,Z1507,(R (R Z2432 u79 79) u112 112),Z3707⟩,⟨Z715,(R u114 Z1755 114),(R u56 Z2811 56),Z3879⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R Z1040 u92 92),(R u121 Z2093 121),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u1 Z408 1),(R u57 Z1242 57),(R u101 Z2317 101),Z3506⟩,⟨(R u91 Z546 91),(R u96 Z1539 96),(R u114 Z2586 114),Z3758⟩,⟨(R u48 Z790 48),Z1810,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),Z2154,Z3246⟩,⟨Z462,Z1319,Z2346,Z3566⟩,⟨Z593,(R u96 Z1588 96),Z2629,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),(R u121 Z2942 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z962 u27 27),(R u101 Z1939 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z189 u100 100),Z4121,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1144 21),Z2201,Z3325⟩,⟨Z491,(R u21 Z1452 21),(R u48 Z2388 48),Z3654⟩,⟨Z677,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,Z1194,(R (R Z2274 u100 100) u112 112),Z3433⟩,⟨Z510,Z1519,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3713⟩,⟨Z722,Z1765,(R u56 Z2815 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1052 21),(R u121 Z2106 121),(R Z3205 u122 122)⟩,⟨Z429,(R u121 Z1271 121),(R u48 Z2330 48),Z3512⟩,⟨(R u91 Z558 91),Z1543,(R (R u114 Z2592 114) u122 122),Z3762⟩,⟨(R u96 Z815 96),(R Z1815 u100 100),(R u57 Z2925 57),Z3916⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4089,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1085 21),(R Z2164 u122 122),Z3259⟩,⟨Z469,(R (R Z1338 u92 92) u122 122),Z2354,Z3589⟩,⟨Z600,(R u96 Z1636 96),Z2641,Z3823⟩,⟨(R Z906 u50 50),(R u101 Z1896 101),(R u121 Z3026 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z970 91),Z1958,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z284,Z4127,Z284,Z284⟩,(R u85 Z1158 85),Z2217,Z3333⟩,⟨Z497,(R u85 Z1475 85),(R u48 (R u15 Z2392 15) 48),Z3661⟩,⟨Z688,(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3155⟩,⟨⟨Z391,Z4165,Z391,Z391⟩,(R u96 Z1213 96),(R u37 Z2281 37),Z3439⟩,⟨Z516,(R u96 Z1527 96),Z2488,Z3719⟩,⟨(R u15 Z734 15),(R u36 Z1773 36),Z2849,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),Z2135,(R Z3210 u122 122)⟩,⟨(R u65 Z441 65),Z1288,Z2336,Z3521⟩,⟨Z567,Z1551,(R (R Z2615 u52 52) u59 59),Z3769⟩,⟨Z830,(R (R (R u36 Z1841 36) u40 40) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3921⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4093,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1106 85),(R Z2169 u122 122),Z3263⟩,⟨Z474,(R u91 Z1379 91),Z2372,Z3602⟩,⟨(R Z612 u92 92),(R u96 Z1646 96),Z2646,Z3827⟩,⟨(R u114 Z922 114),Z1905,(R u121 Z3036 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z980 91),(R u37 Z1974 37),Z3105⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,(R u85 Z1168 85),Z2221,Z3341⟩,⟨Z501,(R u85 Z1488 85),(R u15 Z2401 15),Z3668⟩,⟨Z701,(R u36 Z1723 36),(R u114 Z2797 114),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),(R u57 Z2074 57),Z3178⟩,⟨Z403,(R u96 Z1222 96),(R u101 Z2307 101),Z3495⟩,⟨(R u15 Z525 15),Z1533,(R u114 Z2571 114),Z3733⟩,⟨(R u48 (R u15 Z781 15) 48),Z1785,(R Z2855 u120 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R (R Z2143 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u65 Z449 65),(R (R Z1311 u28 28) u58 58),(R u48 Z2342 48),Z3545⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 (R u91 Z1580 91) 96),(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1885 37),(R u121 Z2938 121),Z3927⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4099,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1111 85),Z2185,(R u96 Z3303 96)⟩,⟨Z478,(R (R u91 Z1388 91) u92 92),(R Z2376 u112 112),Z3632⟩,⟨(R Z616 u92 92),(R u96 (R Z1653 u92 92) 96),(R u114 Z2688 114),Z3831⟩,⟨(R u114 Z927 114),(R u37 Z1915 37),(R u121 (R u91 Z3040 91) 121),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3959,(R u1 Z15 1),(R u1 Z15 1)⟩,Z943,(R u101 Z1936 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z179,Z4117,Z179,Z179⟩,(R u21 Z1131 21),(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨Z486,(R u91 Z1393 91),(R u48 Z2385 48),Z3651⟩,⟨Z651,(R u96 (R Z1658 u92 92) 96),(R u37 (R u21 Z2720 21) 37),Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4005,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1001,(R u101 Z1988 101),(R u57 Z3118 57)⟩,⟨⟨Z332,Z4153,Z332,Z332⟩,Z1182,Z2265,Z3415⟩,⟨Z506,Z1510,(R u48 Z2439 48),Z3708⟩,⟨Z718,(R u114 Z1757 114),(R u56 Z2812 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1041 u92 92),(R u121 Z2096 121),Z3186⟩,⟨(R u1 Z415 1),(R u57 Z1245 57),(R u101 Z2320 101),Z3508⟩,⟨Z547,(R u96 Z1540 96),(R (R u114 Z2588 114) u122 122),Z3759⟩,⟨(R u48 Z792 48),Z1811,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3911⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,(R u21 Z1080 21),Z2156,Z3247⟩,⟨Z463,Z1331,Z2347,Z3568⟩,⟨Z595,(R u91 Z1597 91),Z2630,Z3817⟩,⟨Z883,(R u101 Z1892 101),(R u121 Z2943 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z967 91),(R u101 Z1940 101),Z3083⟩,⟨⟨(R Z190 u100 100),Z4122,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1145 21),Z2203,Z3327⟩,⟨Z492,(R u21 Z1456 21),(R u48 (R u15 Z2389 15) 48),Z3656⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z370,Z4159,Z370,Z370⟩,(R u56 Z1195 56),(R (R Z2275 u100 100) u112 112),Z3434⟩,⟨Z511,Z1520,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3715⟩,⟨Z723,(R u36 Z1770 36),Z2823,Z3884⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1053 21),(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨(R u65 Z434 65),(R u121 (R u91 Z1274 91) 121),(R u48 Z2332 48),Z3514⟩,⟨(R Z560 u79 79),Z1544,(R (R u114 Z2593 114) u122 122),Z3763⟩,⟨(R u96 Z817 96),(R u36 Z1822 36),(R u57 Z2926 57),Z3917⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4090,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1103 85),(R Z2166 u122 122),Z3260⟩,⟨Z471,(R Z1339 u122 122),Z2361,Z3591⟩,⟨Z602,(R u96 Z1640 96),Z2642,Z3824⟩,⟨(R Z908 u50 50),(R u101 Z1898 101),(R u121 Z3027 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z971 91),(R u37 Z1969 37),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z285,Z4128,Z285,Z285⟩,(R u85 Z1159 85),Z2218,Z3335⟩,⟨Z498,(R u85 Z1478 85),Z2394,Z3663⟩,⟨Z690,(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z2064,Z3158⟩,⟨⟨Z400,Z4166,Z400,Z400⟩,(R u96 Z1216 96),(R u37 Z2284 37),Z3452⟩,⟨(R u15 Z517 15),(R u96 Z1529 96),(R Z2511 u50 50),Z3721⟩,⟨(R u15 Z736 15),(R u36 Z1774 36),Z2850,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R (R Z2138 u44 44) u58 58),Z3211⟩,⟨(R u65 Z443 65),Z1294,Z2339,Z3522⟩,⟨Z570,Z1553,(R (R Z2616 u52 52) u59 59),Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2935 121),Z3922⟩⟩,⟨⟨⟨Z158,Z4094,Z158,Z158⟩,(R u85 Z1107 85),Z2170,Z3291⟩,⟨Z475,(R u91 Z1381 91),Z2373,Z3604⟩,⟨Z613,(R u96 Z1647 96),(R u114 Z2675 114),Z3828⟩,⟨Z923,(R u37 Z1910 37),(R u121 Z3037 121),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R u91 Z982 91),(R Z1983 u40 40),(R u57 Z3106 57)⟩,⟨⟨Z290,Z4148,Z290,Z290⟩,(R u85 Z1169 85),Z2222,Z3375⟩,⟨Z502,Z1496,Z2420,Z3670⟩,⟨Z706,(R u36 Z1725 36),(R u114 Z2798 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u92 92),(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64)⟩,⟨Z404,(R u96 Z1225 96),(R u101 Z2310 101),Z3500⟩,⟨(R u15 Z530 15),Z1536,(R u114 Z2579 114),Z3735⟩,⟨(R u15 Z782 15),Z1791,(R Z2856 u120 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2144,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z450 65),(R (R Z1312 u28 28) u58 58),(R u48 Z2343 48),Z3547⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1583 96),(R Z2620 u59 59),Z3789⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3929⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,(R u85 Z1112 85),Z2188,(R (R Z3311 u112 112) u120 120)⟩,⟨Z479,(R (R u91 Z1389 91) u92 92),(R Z2377 u112 112),Z3635⟩,⟨(R Z617 u92 92),(R u96 (R Z1654 u92 92) 96),(R (R Z2698 u100 100) u120 120),Z3832⟩,⟨(R u114 Z928 114),(R u101 Z1932 101),(R u121 (R u91 Z3041 91) 121),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
