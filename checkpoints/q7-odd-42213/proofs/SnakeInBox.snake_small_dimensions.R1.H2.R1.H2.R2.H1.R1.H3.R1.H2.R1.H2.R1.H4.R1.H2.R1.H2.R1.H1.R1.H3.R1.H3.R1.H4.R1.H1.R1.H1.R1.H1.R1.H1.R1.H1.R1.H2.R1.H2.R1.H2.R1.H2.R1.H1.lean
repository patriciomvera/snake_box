import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370312) (lf 57349) (lf 57349)) (lf 4228243495) (lf 16040714439) (lf 2023639)) (node (lf 110511187435657) (lf 105015777091735) (lf 6241869907) (lf 3252619)) (node (lf 963870385950048390) (lf 12819292335) (lf 141302345490653) (lf 3178845)) (node (lf 125905692565637) (lf 43985364631560) (lf 1007723) (lf 126454307012636))) (node (node (node (lf 1409359877) (lf 16912449603) (lf 1409359877) (lf 1409359877)) (lf 3288719377) (lf 53331750363153) (lf 2072827)) (node (lf 7674638247921714299016) (lf 136351858458776) (lf 68725987057741) (lf 3162391)) (node (lf 10404369013426501148690) (lf 1859779) (lf 8634112179769926238370) (lf 3309935)) (node (lf 127005875298439) (lf 630851) (lf 110016824868412175078228012) (lf 876574))) (node (node (node (lf 4764803079) (lf 14362214486) (lf 4764803079) (lf 4764803079)) (lf 3959873587) (lf 1728595) (lf 139105067180221)) (node (lf 29139004465157) (lf 33539064504349) (lf 139103322218653) (lf 3260715)) (node (lf 990895282651873420) (lf 8412634141899923931268) (lf 1062977070777794724) (lf 126453501706256)) (node (lf 10994736881380318609442) (lf 1053962173398220994) (lf 62129856946257) (lf 1335403))) (node (node (node (lf 40133852209159) (lf 15772467302) (lf 40133852209159) (lf 40133852209159)) (lf 103916265447603) (lf 47834326425623) (lf 16846282975)) (node (lf 47830836371463) (lf 139100905971885) (lf 123710025195735) (lf 3211591)) (node (lf 319523) (lf 118210990497927) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 4094009357) (lf 15906611405) (lf 2056439) (lf 12080513076)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 16040714383) (lf 16577650871)) (node (lf 95118293082253) (lf 9076653869361651925158) (lf 14967087323) (lf 3326211)) (node (lf 13745371906056) (lf 507964) (lf 141302345474257) (lf 3293535)) (node (lf 1026919682161262724) (lf 110514274869385) (lf 2056427) (lf 136349911810076))) (node (node (node (lf 4630683653) (lf 125357748158536) (lf 4630683653) (lf 4630683653)) (lf 7583703085) (lf 101553901283135817486237712) (lf 16846119099)) (node (lf 1543675923) (lf 4228341811) (lf 12839366271999406604316) (lf 3293463)) (node (lf 119859250946194) (lf 11953940561512800755778) (lf 59930162274341) (lf 3219847)) (node (lf 3288653861) (lf 876623) (lf 1067481769849749676) (lf 16912449566))) (node (node (node (lf 9597689991) (lf 126458870415456) (lf 9597689991) (lf 9597689991)) (lf 12550840499) (lf 1794259) (lf 139104127525053)) (node (lf 1237015) (lf 8389107765) (lf 139103053652125) (lf 3178813)) (node (lf 279240221072211982) (lf 56630687899719) (lf 60480052543526) (lf 138548129792016)) (node (lf 1925293) (lf 7315529805) (lf 62129789829200) (lf 16644333688))) (node (node (node (lf 4899020805) (lf 917611) (lf 4899020805) (lf 4899020805)) (lf 103366442524850) (lf 51682885550102) (lf 1153058959534047422)) (node (lf 84023517546408279781031942) (lf 1135011022429913260) (lf 15101321423) (lf 3162443)) (node (lf 1368227) (lf 127007486173319) (lf 128108608659657) (lf 136349643374616)) (node (lf 11879686285) (lf 1695823) (lf 2056419) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 62127843434569) (lf 140754200477928)) (node (lf 17043571204103) (lf 9076653868811560468630) (lf 16846151899) (lf 3326217)) (node (lf 101715631349911) (lf 1597507) (lf 1013431976714698912) (lf 3195245)) (node (lf 3691307015) (lf 128107132035209) (lf 62129722662957) (lf 12214255646))) (node (node (node (lf 13221568645) (lf 13422690376) (lf 13221568645) (lf 13221568645)) (lf 7583703057) (lf 123709085573265) (lf 68726792364093)) (node (lf 12013723795) (lf 16845873339) (lf 123709890977949) (lf 3227941)) (node (lf 414347110381682700) (lf 125907840344261) (lf 59380406452260) (lf 98965710602256)) (node (lf 26390829498376) (lf 1695949) (lf 62129856897071) (lf 1335363))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (lf 6863008549520194945170) (lf 14698569875) (lf 1139548160517701820)) (node (lf 17044108140551) (lf 33538661785629) (lf 53332690034719) (lf 3326271)) (node (lf 88521223381137) (lf 56630687883271) (lf 135805726957799) (lf 98966247473176)) (node (lf 1925307) (lf 7315496973) (lf 62129655382064) (lf 13087703092))) (node (node (node (lf 4899151881) (lf 16912449643) (lf 4899151881) (lf 4899151881)) (lf 1499191) (lf 1108007568553951430) (lf 17249050849)) (node (lf 118207768879239) (lf 4228341791) (lf 1843297) (lf 3293515)) (node (lf 3557138469) (lf 8486466157489704943750) (lf 128108541542600) (lf 98966515908636)) (node (lf 15906218149) (lf 5436465167) (lf 1859763) (lf 125356540198966)))) (node (node (node (node (lf 1335443) (lf 917571) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 62127843418185) (lf 140754200363192)) (node (lf 44533509398541) (lf 136901614280857) (lf 1810525) (lf 3178773)) (node (lf 101165808427158) (lf 811075) (lf 1859683) (lf 3162479)) (node (lf 56628540137479) (lf 1044945627757707400) (lf 68726792429613) (lf 14362001438))) (node (node (node (lf 882795696314450053) (lf 125358687682646) (lf 882795696314450053) (lf 882795696314450053)) (lf 1466419) (lf 123709085524113) (lf 68726725247036)) (node (lf 29139004465171) (lf 1548349) (lf 16980386013) (lf 3309863)) (node (lf 121508719763613) (lf 125907571875973) (lf 1062977070778040516) (lf 109960827043856)) (node (lf 3221520392) (lf 1794255) (lf 16040911023) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 32988906012708) (lf 1720516) (lf 17249001711)) (node (lf 47830433718279) (lf 103916399665309) (lf 52232909938719) (lf 3227973)) (node (lf 88521156264080) (lf 118211393167559) (lf 127008828350631) (lf 109961363914776)) (node (lf 4094042157) (lf 14027432077) (lf 811091) (lf 125356405981236))) (node (node (node (lf 110511187370119) (lf 138555109113976) (lf 110511187370119) (lf 110511187370119)) (lf 30239925518358) (lf 1108007568553853078) (lf 3162371)) (node (lf 819738705199775878) (lf 34638576148511) (lf 6510329948) (lf 3244369)) (node (lf 6778298373) (lf 44535120453641) (lf 1925227) (lf 109961632350236)) (node (lf 1433647) (lf 14027448519) (lf 16712130791) (lf 12214730806))))) (node (node (node (node (node (lf 286725) (lf 14362001475) (lf 286725) (lf 286725)) (lf 3154436111) (lf 13893165199) (lf 2023607)) (node (lf 900803497552822404) (lf 101717107859607) (lf 6376087635) (lf 3260675)) (node (lf 1253401) (lf 105015844192430) (lf 141302345490641) (lf 3277149)) (node (lf 125906229436549) (lf 43985364615176) (lf 1941739) (lf 10469859356))) (node (node (node (lf 2483101701) (lf 16913031292) (lf 2483101701) (lf 2483101701)) (lf 7583703087) (lf 62127843385361) (lf 16980599003)) (node (lf 7674638256168252850312) (lf 1531963) (lf 53332555702301) (lf 3211543)) (node (lf 120407060603027) (lf 1613893) (lf 1876069) (lf 3342703)) (node (lf 819750800901554310) (lf 745549) (lf 139104127590605) (lf 1925150))) (node (node (node (lf 2617434119) (lf 136353804124246) (lf 2617434119) (lf 2617434119)) (lf 3691405331) (lf 6107619411) (lf 141304224653533)) (node (lf 10182728842672787832836) (lf 68723570860085) (lf 16980353229) (lf 3309867)) (node (lf 990895282853224588) (lf 1630279) (lf 1892455) (lf 15771762704)) (node (lf 1433773) (lf 1679437) (lf 62129856946225) (lf 1925283))) (node (node (node (lf 4899020807) (lf 15435956326) (lf 4899020807) (lf 4899020807)) (lf 101716973740197) (lf 51682885648454) (lf 1153058960071049438)) (node (lf 47832447049751) (lf 139100905971869) (lf 15101321435) (lf 3227975)) (node (lf 417827) (lf 127007083520135) (lf 9076870068535266164902) (lf 10201423896)) (node (lf 7315365933) (lf 14832738445) (lf 2023651) (lf 136351522422836)))) (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 4058562945784431820814) (lf 8781650092566125265038) (lf 2039929)) (node (lf 112710479126669) (lf 9076653869361651925142) (lf 14832853203) (lf 3350935)) (node (lf 1677901832) (lf 4161241136) (lf 123709890896033) (lf 3318163)) (node (lf 1368103) (lf 128107132035271) (lf 1941613) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 401425) (lf 101553901350691461298487312) (lf 2072701)) (node (lf 1812111379) (lf 8254906427) (lf 12839492372788972978204) (lf 3293467)) (node (lf 1286173) (lf 11953832472922519257092) (lf 59380406698052) (lf 83572547584016)) (node (lf 2617548809) (lf 745539) (lf 1135037413930401964) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 15033262176) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 1728659) (lf 1153060609606910172)) (node (lf 17044108140563) (lf 4094009373) (lf 9298167940976811278492) (lf 3277117)) (node (lf 423355409148067854) (lf 47833655336967) (lf 56631426072614) (lf 85772107743256)) (node (lf 1433763) (lf 6241755205) (lf 62129789829168) (lf 16912769148))) (node (node (node (lf 1677860873) (lf 1925232) (lf 1677860873) (lf 1677860873)) (lf 101167217918116) (lf 423386199232135190) (lf 1153056760510791870)) (node (lf 100615582834835) (lf 1135011022429847708) (lf 14967070935) (lf 3195211)) (node (lf 1466531) (lf 127008023044231) (lf 136904835915977) (lf 138548666662936)) (node (lf 15906250925) (lf 5436465223) (lf 2056403) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 876611) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 62128917192783) (lf 1153058410315186360)) (node (lf 9961593105863934074886) (lf 101717107974297) (lf 14698569883) (lf 3178765)) (node (lf 101715094462601) (lf 565315) (lf 1153045214564941984) (lf 3260781)) (node (lf 6912663591) (lf 1044949476249747652) (lf 68727060930637) (lf 548894))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (lf 11879694508) (lf 123709085556937) (lf 68727664902236)) (node (lf 945853788618670227) (lf 12819325107) (lf 16980353243) (lf 3309861)) (node (lf 414364153013288972) (lf 112713432342661) (lf 130307766132933) (lf 100065222246416)) (node (lf 3221536804) (lf 1679555) (lf 13503521126143666798638) (lf 1597603))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 14832787653) (lf 1153060608667254972)) (node (lf 30238650343447) (lf 68723570810925) (lf 53332690001999) (lf 3350935)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 131407277777095) (lf 100065759117336)) (node (lf 1053944579064430754) (lf 14027432133) (lf 1007715) (lf 109963242962996))) (node (node (node (lf 79791760533807327459983364) (lf 16913358972) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 34638307581975) (lf 999917328870719638) (lf 17249018081)) (node (lf 118209782161559) (lf 4228309039) (lf 53332690051153) (lf 3342667)) (node (lf 6778363941) (lf 1646665) (lf 1117020816129425608) (lf 100066027552796)) (node (lf 12684992653) (lf 6375989319) (lf 1728691) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 1597552) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 62128917192781) (lf 2056315)) (node (lf 44533509398537) (lf 101717040857240) (lf 68725987057755) (lf 3277077)) (node (lf 101165338640520) (lf 1614019) (lf 6913040483) (lf 3211631)) (node (lf 88859811120685952352403462) (lf 1044949476249747592) (lf 68726792233005) (lf 15033171998))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 1008921229322191048) (lf 141304224768221)) (node (lf 15944596496389) (lf 4094124085) (lf 15101304989) (lf 3162411)) (node (lf 846764701413228684) (lf 15369609413) (lf 1062977070778040484) (lf 117657408552976)) (node (lf 385069) (lf 1925327) (lf 131407143362735) (lf 15301640227))) (node (node (node (lf 7305658333200028598407) (lf 15301738596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32988906012692) (lf 14765670596) (lf 17248936159)) (node (lf 47832447000599) (lf 139100906021045) (lf 52232641437727) (lf 3293509)) (node (lf 123156108116120) (lf 127007486189767) (lf 131407143297191) (lf 117657945423896)) (node (lf 7315267629) (lf 14832738501) (lf 811059) (lf 126455917625396))) (node (node (lf 84122371432581) (lf 34088551759894) (lf 9076798001593970114710) (lf 3187075)) (node (lf 963853893275631750) (lf 34638307647519) (lf 6510329936) (lf 3260753)) (node (lf 55528894275589) (lf 44535120437257) (lf 893035) (lf 117658213859356)) (node (lf 3288719399) (lf 14966989007) (lf 16712130775) (lf 136351656640566))))) (node (node (node (node (node (lf 548869) (lf 14362894422) (lf 548869) (lf 548869)) (lf 7449468967) (lf 16040845519) (lf 16577781975)) (node (lf 9887797121270329483268) (lf 105015642742935) (lf 8255168603) (lf 3293443)) (node (lf 13745439023113) (lf 4228358193) (lf 123710025113761) (lf 3162463)) (node (lf 810742502000967812) (lf 114912455614661) (lf 1958123) (lf 15771861020))) (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 401453) (lf 62128917192721) (lf 2056411)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 68725987057693) (lf 3227927)) (node (lf 102265051635858) (lf 55530505183301) (lf 59930162520133) (lf 3252619)) (node (lf 1035927981531652258) (lf 876621) (lf 139104127590573) (lf 917534))) (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 92484965266054652776169490) (lf 5839151123) (lf 141304224653501)) (node (lf 10182836929063844724740) (lf 4094074925) (lf 14832738461) (lf 3326251)) (node (lf 52231030431771) (lf 47834058006599) (lf 61029808136231) (lf 9664593936)) (node (lf 1417379) (lf 5436448837) (lf 62129856716849) (lf 917539))) (node (node (node (lf 1677795333) (lf 136354877866086) (lf 1677795333) (lf 1677795333)) (lf 103916265447589) (lf 51682885648406) (lf 1153058960071049406)) (node (lf 47832446984199) (lf 139100905906333) (lf 123710025162959) (lf 3293511)) (node (lf 811043) (lf 127008023109831) (lf 9076870067985174806694) (lf 15771828248)) (node (lf 11879686309) (lf 15906480269) (lf 2023635) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 1712209) (lf 136905775456441)) (node (lf 918828891648401540) (lf 9076626847213796245654) (lf 16846135515) (lf 3178761)) (node (lf 1677885448) (lf 507952) (lf 141302345474209) (lf 3342691)) (node (lf 3691372583) (lf 128106595147913) (lf 68727060930661) (lf 1335326))) (node (node (node (lf 2508919334607006007301) (lf 13422649416) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 925745) (lf 123709085573321) (lf 68727732019261)) (node (lf 5570207763) (lf 12819341499) (lf 15101305051) (lf 3326235)) (node (lf 51131384569877) (lf 11953940561512599404548) (lf 59380406698020) (lf 9663922192)) (node (lf 3288653833) (lf 876635) (lf 1957999) (lf 12215148598))) (node (node (node (lf 11208302727) (lf 15772418144) (lf 11208302727) (lf 11208302727)) (lf 12550856883) (lf 14698602707) (lf 1153060609606910140)) (node (lf 30238247673875) (lf 8389107757) (lf 1826911) (lf 3211583)) (node (lf 423372451913875478) (lf 56629748359175) (lf 60480052314150) (lf 10200793112)) (node (lf 1532079) (lf 7315497029) (lf 508967238280806448) (lf 100067638165556))) (node (node (node (lf 40133852274697) (lf 16643981419) (lf 40133852274697) (lf 40133852274697)) (lf 103366241173668) (lf 122609976631447) (lf 1126035162746568894)) (node (lf 118207768879251) (lf 1564735) (lf 14967038159) (lf 3244363)) (node (lf 1859747) (lf 7896134315035445444742) (lf 136904835899593) (lf 10469228572)) (node (lf 12684992677) (lf 6376005711) (lf 2056371) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 1925187) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 53331750412305) (lf 140754200477880)) (node (lf 113809185431687) (lf 136901614297269) (lf 16846119067) (lf 3326221)) (node (lf 828750302635278472) (lf 581699) (lf 1153045214564843680) (lf 3309933)) (node (lf 6912532487) (lf 936859236700815496) (lf 68727060930605) (lf 1597470))) (node (node (node (lf 13221601413) (lf 138551887888456) (lf 13221601413) (lf 13221601413)) (lf 11879694480) (lf 114912724066449) (lf 68727664902204)) (node (lf 15944596496403) (lf 12550824091) (lf 14832853149) (lf 3326245)) (node (lf 121508719730843) (lf 15369576645) (lf 130307766132901) (lf 9664225296)) (node (lf 2550431752) (lf 1794253) (lf 13503516619794991923246) (lf 13423108168))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 29140480991253) (lf 14765670596) (lf 17249034479)) (node (lf 47830836387863) (lf 68723570810909) (lf 53332690001951) (lf 3178821)) (node (lf 123705863938193) (lf 98531217785703672605851654) (lf 131407277777063) (lf 10201096216)) (node (lf 1417261) (lf 14832771277) (lf 1007699) (lf 117659824472116))) (node (node (node (lf 84122371432583) (lf 16643981424) (lf 84122371432583) (lf 84122371432583)) (lf 34088551858214) (lf 1108007568553951382) (lf 141304224751841)) (node (lf 118209782145171) (lf 4228309023) (lf 53332622934096) (lf 3178833)) (node (lf 3557072901) (lf 44535120453701) (lf 136355080093896) (lf 10469531676)) (node (lf 15906349229) (lf 7449731143) (lf 1126035161941164210) (lf 12214689846)))) (node (node (node (node (lf 873787397950718084) (lf 16643981379) (lf 873787397950718084) (lf 873787397950718084)) (lf 401455) (lf 53331750395921) (lf 8389615707)) (node (lf 6493974569610265067656) (lf 136351858475188) (lf 53332555816989) (lf 3293461)) (node (lf 101165808427144) (lf 1630403) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 127005875364007) (lf 1044949476249731208) (lf 110016382146554406048989228) (lf 15301640222))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 3959857203) (lf 941365585509941392) (lf 141304224768189)) (node (lf 29139004497941) (lf 4094124061) (lf 139103322218701) (lf 3195179)) (node (lf 990879889489084556) (lf 13758931077) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 483373) (lf 1794243) (lf 16040714415) (lf 15302156388))) (node (node (node (lf 1122313) (lf 136354743648356) (lf 1122313) (lf 1122313)) (lf 29140413874196) (lf 1802436) (lf 17248936127)) (node (lf 47830836371475) (lf 139100906021021) (lf 12913153249393756454942) (lf 3342661)) (node (lf 123156108116112) (lf 113812943986823) (lf 9076870068535266394310) (lf 123155503644696)) (node (lf 4094009381) (lf 15906480325) (lf 679987) (lf 12080472116))) (node (node (lf 110510650499205) (lf 105015777091763) (lf 1794139) (lf 3195139)) (node (lf 963870386017198226) (lf 11732412989545260630046) (lf 6510313552) (lf 3293521)) (node (lf 88255274414894044026257412) (lf 43985364631620) (lf 909419) (lf 123155772080156)) (node (lf 4228259887) (lf 16040730831) (lf 16712130743) (lf 138550679928886))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 4228243471) (lf 14966972559) (lf 16577781943)) (node (lf 86321394720901) (lf 7010591510958326464662) (lf 6376087579) (lf 3318163)) (node (lf 1677901844) (lf 4161241136) (lf 141302345490593) (lf 3211615)) (node (lf 1026915284114751620) (lf 128106595147973) (lf 1925347) (lf 10469900316))) (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (lf 7583703085) (lf 101553310987325458780586000) (lf 2056379)) (node (lf 1204243) (lf 4094124083) (lf 68725718491165) (lf 3277079)) (node (lf 119859250954395) (lf 55530236715013) (lf 55531981545509) (lf 3187075)) (node (lf 1035923583015338118) (lf 745551) (lf 130307497500845) (lf 16643981342))) (node (node (node (lf 4765048839) (lf 125359358771296) (lf 4765048839) (lf 4765048839)) (lf 12282405043) (lf 1761491) (lf 141304224522429)) (node (lf 10182836931262867980292) (lf 4094074909) (lf 16980353181) (lf 3227955)) (node (lf 52231030431767) (lf 56630151028807) (lf 60480052543558) (lf 136349106503696)) (node (lf 1532077) (lf 6241787981) (lf 62129722499121) (lf 1335408))) (node (node (node (lf 40133852209157) (lf 138553901154406) (lf 40133852209157) (lf 40133852209157)) (lf 846777897163571364) (lf 47834259308566) (lf 1153058960070918334)) (node (lf 84022336846697872777953286) (lf 851282596235411612) (lf 15101321431) (lf 3342663)) (node (lf 1351843) (lf 118211393151111) (lf 136904835916005) (lf 10201464856)) (node (lf 12685025453) (lf 8707854109071898083468) (lf 2023603) (lf 12214362166)))) (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 53331750412361) (lf 141303956185273)) (node (lf 918828892453707908) (lf 9076653869361651826838) (lf 14832853147) (lf 3227913)) (node (lf 88520954929289) (lf 491568) (lf 1153045214564942032) (lf 3178861)) (node (lf 6912598055) (lf 128106595131529) (lf 62129722662989) (lf 12080021534))) (node (node (node (lf 11074084997) (lf 15772221512) (lf 11074084997) (lf 11074084997)) (lf 7583703057) (lf 114912858284177) (lf 68727731888189)) (node (lf 10403111059) (lf 12685107355) (lf 139103322218715) (lf 3178789)) (node (lf 51131384569869) (lf 13758963909) (lf 55531914428452) (lf 10939924496)) (node (lf 3288637449) (lf 12175328519692063703106) (lf 62129856897103) (lf 548899))) (node (node (node (lf 13355786375) (lf 15033303136) (lf 13355786375) (lf 13355786375)) (lf 12282388627) (lf 14430134419) (lf 1153060609606779068)) (node (lf 47830433718291) (lf 8389107741) (lf 53332690034775) (lf 3277119)) (node (lf 423372451913842702) (lf 56630687948871) (lf 128108608643271) (lf 10939990040)) (node (lf 1925295) (lf 7315628109) (lf 62129789599792) (lf 12080144436))) (node (node (node (lf 4899086345) (lf 16644923512) (lf 4899086345) (lf 4899086345)) (lf 103366442524836) (lf 122609976533143) (lf 17249050873)) (node (lf 100615582834823) (lf 4228341815) (lf 1008928926708973774) (lf 3260747)) (node (lf 1351717) (lf 8486430125394151096454) (lf 136355080093924) (lf 10940022812)) (node (lf 11611185293) (lf 7449747535) (lf 1859795) (lf 123157516910646)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 53331750395977) (lf 136905708339384)) (node (lf 113261375774854) (lf 136901614297241) (lf 9224371956933029675162) (lf 3293455)) (node (lf 87971199107208) (lf 680003) (lf 1153045214430625952) (lf 3342701)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 68726792429645) (lf 13422362654))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 11879678096) (lf 123709085556881) (lf 68727664771132)) (node (lf 29138736029715) (lf 16845856923) (lf 15101305037) (lf 3227943)) (node (lf 121506840682637) (lf 13490495621) (lf 128108474179749) (lf 13087408144)) (node (lf 3221536776) (lf 1695939) (lf 16040911055) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 1802450) (lf 17249034463)) (node (lf 30238247673863) (lf 95509714816837451367415836) (lf 53332689936415) (lf 3195205)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 128108608413863) (lf 13087473688)) (node (lf 3288703013) (lf 15906513101) (lf 1007667) (lf 123157382692916))) (node (node (node (lf 110510650499207) (lf 16912449648) (lf 110510650499207) (lf 110510650499207)) (lf 34088551858198) (lf 1108003719927611542) (lf 141304157634784)) (node (lf 118209782145159) (lf 4228243487) (lf 53332622934096) (lf 3211601)) (node (lf 6778429477) (lf 40136939708425) (lf 136355080077512) (lf 13087506460)) (node (lf 15906218125) (lf 7449862223) (lf 2040055) (lf 15772074038)))) (node (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (lf 7583703087) (lf 62128917192777) (lf 8389615675)) (node (lf 7674566190327676371080) (lf 136351858475160) (lf 68725718605853) (lf 3326229)) (node (lf 10404369013426366930962) (lf 1728707) (lf 15504023779) (lf 3285391)) (node (lf 127005338427527) (lf 647245) (lf 110016824881924623630434348) (lf 15435874334))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 3557187603) (lf 1008921229322190992) (lf 139105067180253)) (node (lf 29138736029701) (lf 8389107771) (lf 123709890863261) (lf 3244331)) (node (lf 990895282853224602) (lf 15369543813) (lf 1062975421309026468) (lf 125353990062096)) (node (lf 876589) (lf 1925339) (lf 1076488969238724782) (lf 15436374118))) (node (node (node (lf 1677795335) (lf 138553766936676) (lf 1677795335) (lf 1677795335)) (lf 32988905898004) (lf 1761367) (lf 17248805055)) (node (lf 47832446984211) (lf 103915996946589) (lf 12913148743045081579550) (lf 3162439)) (node (lf 303139) (lf 127008023060679) (lf 9076870068535266394278) (lf 125354526933016)) (node (lf 7315234853) (lf 13758931085) (lf 67076786634802) (lf 15772057652))) (node (node (lf 110511187370117) (lf 101717107957927) (lf 6376104027) (lf 3227907)) (node (lf 963870386017198214) (lf 12819325111) (lf 123710025212113) (lf 3342673)) (node (lf 125906229502117) (lf 40136872591368) (lf 876643) (lf 125354795368476)) (node (lf 7449485359) (lf 14966972615) (lf 2023655) (lf 13422362691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a43dc2f50611 0x134c231487d8692 0x131c3c4487f869e 0x220615c82c70ca2) (w 0xa1e14385e7051d 0x4ea147c2470515 0x72441c1ed03de 0x232442c07900fe)) (q (w 0x1354234488787be 0x180427684709113 0x152c2ed82789117 0x223e1a48468911b) (w 0x224602f80650011 0x224e2f385f10abd 0x22562f285eb0cc5 0x4f40a182af0251))) (q (q (w 0x1b6036810a912f 0x115a44cc5dd08c9 0x9da44dc64b0bd6 0x227e071889d8476) (w 0xdba450c60108e9 0x228e23984750c0a 0x11e2452c0e308cd 0x1162239c4730bca)) (q (w 0x229e2f58479866e 0xb1c454c0bd04b5 0x222606a88889157 0x1f94456c66f1135) (w 0x146c2a348af8fc6 0x22ce2fb86149163 0x1c4a45ac7290dd5 0x188432747138e3e)))) (q (q (q (w 0x22e62fc8616916f 0x19c431082e10c9d 0x22f633786109177 0x214445fc5f90ad6) (w 0x2306424882710a6 0x1d643af856d0ed1 0x23161af84769187 0x1932463c32f08a9)) (q (w 0x19c445b48c98c42 0x39e35180e69197 0x80e103820304e9 0x972103c32f08b9) (w 0x162c32846a38476 0x1a1c35448cd8932 0x1aa619a87d88d0f 0xebc361870b0de1))) (q (q (w 0x17ec30a48cf8382 0x234e125826891a3 0x1b1246ac3610039 0x115a362c1c10d16) (w 0x180c14548d7888e 0x236e2ed852e91b3 0xc3246ec2e30c9d 0x1c9435248df85da)) (q (w 0x238626384568d4b 0x238e25a84c50781 0xe6a472c24704d1 0x72473c39907a6) (w 0x117240fc7c9103e 0x2372474c32f098a 0x9a246ec4c70c42 0xbfc0e948eb85c6))))) (q (q (q (q (w 0x23b62c6875e85ff 0x23be13685f308b5 0x23c62fb866f0c25 0x1e6a46ac31d11a9) (w 0x162c32948f382a6 0x23de0a9811691eb 0x23e62f285f30519 0x70247dc6030519)) (q (w 0x12e446546c38d86 0x12241ed83c091fb 0x1144091849691ff 0x3c4076801c8247) (w 0x1e343ca801c9203 0x1e6407880ed0f2b 0x1eb4304828c9207 0x23aa482c16902d6))) (q (q (w 0xd6c41248eb848e 0x8e413c490786ca 0xf6c1e0848d0bea 0x20bc0c5845708b2) (w 0x228c14187eb0192 0x18da451c617088e 0x115a484c4a505aa 0x8ec12d48e391c6)) (q (w 0x24360bb825e9217 0xf04487c3db08b1 0x244641784470912 0x115a489c2c71219) (w 0xdb422388a31222 0x155c02c85f9063a 0xf841e048a38ab2 0x14e422c845d0892)))) (q (q (q (w 0xb1c4868839066a 0x244641f87d5017a 0xbac1ce802f04d9 0xcbc22e84c307aa) (w 0x112422583c1003a 0x12342fa49158be6 0x741e0824b122f 0x116422b8337065e)) (q (w 0x70c0e68915922a 0x4ac48882950346 0x17e430b883f02d2 0x112447483c09223) (w 0x24443bd891991c6 0x246e1ea845c9223 0xf04442832f073a 0x19b2442c4490896))) (q (q (w 0xcbc1e08489091a 0xc74442845908ae 0x24760408116910b 0xc3a48fc22d0619) (w 0x126431b49218436 0x249619f84589247 0x238c19e848d0995 0x11d2493c45908ae)) (q (w 0x23fc22b4929888e 0x111c23a88ff88b2 0x111c49389009257 0x1d4414a87529203) (w 0xa5c14c87cc924f 0xbd41834927924e 0x163429d875e925b 0x5dc12c492f8b16)))))) (q (q (q (q (q (w 0x24ce1ad89189263 0x155c0b4835b1109 0x1c9c35d48858ab6 0x24de118830e926b) (w 0x1d7c49cc3350a79 0x117249dc16f02ee 0x1a4a49ec32f0986 0x1a4e04281c1126a)) (q (w 0x70c0e689191229 0xb5412c49158346 0x24d649e876b1276 0x24d449dc5d70c6d) (w 0xb1c49e876b094a 0xa5448a49358ea2 0x116248ac61702d2 0x24243b5493d8896))) (q (q (w 0x9d2311c61b0c46 0x23fc336890985da 0x11242fa82390eca 0x188c2fa827f0ea6) (w 0x1d4449a83c10892 0x185c48c874b122a 0x62c2fc831d06b6 0x15642ad855700b2)) (q (w 0x107c27d46238eca 0x118c26a874c926b 0x111c2468456927f 0x250e17a874c9283) (w 0x6cc2e8816f125d 0x1c6a497c41f045a 0x4fa4a2c3af116a 0x5bc0d9413f8252)))) (q (q (q (w 0xdb422388e2928f 0x185a4a4c059063a 0x126422a494b8536 0x1d9c497876a929b) (w 0x253e167830e925f 0x1d640c5866f125d 0x15642ab85f90c22 0x8ec13a46238c46)) (q (w 0x25463108662925f 0x19fa4a9c06f0e55 0x2435f89558e4a 0x14f40f885aa92af) (w 0xb840e949598a72 0x25760bb81b292b7 0x1bb24adc2db12b5 0x25561d7800912aa))) (q (q (w 0x17424afc33f12b1 0x107c1be49618b1a 0x259611d825892c7 0x9aa4b3c5d30a59) (w 0x8b42e84969848e 0x25b62d1853892d7 0xb7616e82e503a5 0x1a22172c1770a5d)) (q (w 0x92c05946898d16 0x25be12685f48d17 0x1fe24b8c24d03a5 0x13f24b9c7f10b1a) (w 0x17e43084975883e 0x68a4bcc55712ef 0x189c0e9497b841a 0x25fe164830e92fb))))) (q (q (q (q (w 0x1c44c0c22d036d 0x261620f83809307 0x1c41c0498780e2 0x262e1a189869313) (w 0x9e24c6c0db08d1 0x165431a498f8476 0x264e06a810a9323 0x265e3c7899580e2)) (q (w 0x42a4ccc22d12fd 0x103427e499b8192 0x1a0433f8008933b 0x26862c68838933f) (w 0x268e414858d1061 0xdfa4d2c06b0215 0xf3431949a780e2 0x6744b8828a9353))) (q (q (w 0x91c133497182d2 0x255e4ab81c09357 0x25a24d6c17f1355 0x8ac0d84969852a) (w 0x26be03889810e8a 0x1ce4116806b0361 0x13f20d8c9af1062 0x1afc0e049af8842)) (q (w 0x26c62e9852a8d7f 0x74a376c6ed075d 0x18e24d9c2df05b2 0x19bc42f49b58b1a) (w 0x26e63378876936f 0x20a4ddc22d12b9 0x7b413449bd805e 0x27060438142937f)))) (q (q (q (w 0x22424d5c2951355 0xa3a33fc6810cfe 0x169429d4681852a 0x270e069827a9123) (w 0x19e633d86790011 0x11a233dc0db08cd 0x16244be49c58192 0x271e26684f892fb)) (q (w 0x9ea4e4c0d70215 0x188433249cb85ea 0x25ee0b4897a939b 0x1e924e7c2ed04f5) (w 0x2fc08649d19326 0x2756444879093a7 0x260c48389111049 0x62c18e883f1082))) (q (q (w 0x241e2ac855700b2 0x2104488c9831049 0x276603889d093af 0x19bc4bc49db9062) (w 0xc741ad891493bb 0x15642ab80590bf2 0x277e14a8616922b 0x155c45c49e18346)) (q (w 0x119c2ee82789173 0x1e5a4f2c0db13c7 0x241c44487a51306 0x241e311818b0686) (w 0x241a4f3c33f0a79 0x19b2483c1cf122a 0x177423349e98bda 0x111c47182ea93d7))))))) (q (q (q (q (q (q (w 0x277418e890706ca 0x238e0e781cd0386 0x12342fa824b01f1 0x116423a83db0782) (w 0xd9422388ff08ae 0xc7402c85590bf2 0x72483c1cf033a 0x17cc225826d006e)) (q (w 0x5a402c845708ba 0x2824f6c8e3063a 0x26f40d880a3026e 0x132c4f4826d02de) (w 0x156c0c585f913da 0x84427889dd0c46 0xec4471820d041e 0xdb41ff83f90772))) (q (q (w 0x73c48a831d120e 0x1c4085413780b2 0x17e409b89e08363 0x4de2ab805902d2) (w 0x7d4106c2b105d5 0xc7448c836c91c7 0xd0c4ea490780b2 0x24ec12d49198fda)) (q (w 0x24661b28918937b 0x18942fa823904b5 0xb2412d49d58892 0x27a649d89e1817a) (w 0x25224f6c2c9094a 0x1dcc483c90706be 0x1ff43fb891913da 0x68a48cc9dd0c46)))) (q (q (q (w 0x1640b48907039e 0xd0c4f289d69293 0xd6c1b286230316 0x1db24a4c9191292) (w 0xbd43b649d781a6 0x62c4eb827b13df 0x22a44a486231232 0x188c48c823b0592)) (q (w 0x11d406482789153 0x111c41a8935099a 0x8ec0c585f906be 0x13543d4494993ba) (w 0x2524422898d13af 0x188c1a188a91372 0x2782454c91913ba 0x6c441849198476))) (q (q (w 0x263606a87969293 0x11724f8c0bd0219 0x264c3d449f3867e 0x27de41a89f580e2) (w 0x2774422862306b6 0x27ee116830e93f3 0x241c3c582c710ee 0x27e64ee887313f2)) (q (w 0x241c03889f10f15 0x27e41af8365106a 0x27e631189dd10e6 0x23fa4fec0710219) (w 0x9fc23a85f50b12 0xd9422386170506 0x15642ab85f9063a 0xb24491427f9152))))) (q (q (q (q (w 0x27e430d85eb08ae 0x248e03887969153 0x19b44ffc2ed0611 0x156c2fc88a91403) (w 0x22a64fc82c907fe 0x280e225824f0be9 0x1f544cbc9970fa5 0xd9409b86231152)) (q (w 0x22243c748a986b6 0x281e26a878e940b 0x1f82504c87b0f1d 0x1f942528a0b92ea) (w 0x9fc3ef89070ee2 0x277418e836d1146 0x155c4548611026e 0x1f8213fc5f900b2))) (q (q (w 0x241c3b882cf13f6 0x228e45481370fbe 0xe7419789d50781 0x43427e805d081a) (w 0x156418e80bd094a 0x9fc45482c90c46 0x9fe45185570bf2 0x188e187822d0f0d)) (q (w 0x22a4164890704fe 0x8b4435427f9146 0x9fc483c30f1153 0x1f9213fc8a30592) (w 0x277409b827f13f2 0xa6433787e4826f 0x155c2fc86170c22 0x22c21d427f826e)))) (q (q (q (w 0x228e0a8809d0146 0x26024eac07b013d 0xa5c30b49f980de 0x283e2ab85f9141b) (w 0x112c4704a11826e 0x285617a830c9427 0x1d243d48a178462 0x228c3a44a1982a2)) (q (w 0x8444c0805d00de 0xd9441a897b0346 0x1640b4818b06be 0x277409b89b909e2) (w 0x21cc49948a39422 0x28c3a44933863a 0x26044fc83f900ba 0x844499883506da))) (q (q (w 0x5a40c5897b0346 0x28444dc8059063a 0x1ff450c89dd1146 0x4dc50889dd1372) (w 0x24ce16389fa9147 0x9fc4dc88a30f16 0x155c2fc861113ba 0x228e17a892e84ff)) (q (w 0x24aa4eec58d0c65 0x17d2495c31d06ca 0x18d215ac2b7056a 0x1c1a15bc59505a6) (w 0x22d626f83af116a 0xba2508c08713a9 0x32423342e9855e 0xc2e118830a9433)))))) (q (q (q (q (q (w 0x115a50dc22b061d 0x38c2344a1d8996 0x5444af808e943f 0x1cb402e80a30142) (w 0xec41fc89f91302 0x1e9418e837306da 0x288444287969443 0x73c10789310f3a)) (q (w 0x62c4bd81a30386 0x155c02c85f902d2 0xb2431581370ab2 0x156611d827104fe) (w 0x5a42ac82110345 0x62c451827100b2 0x28c0a88a1c8ab3 0x27e44c0873300ba))) (q (q (w 0xdb43f583b107f2 0x19b444285eb0c4a 0x1fdc0d18211041e 0x22e414b897b0ff2) (w 0x17e40b4818b0ab2 0x13c42ad8059063a 0x156613f862b026e 0xa5c0d181cf1109)) (q (w 0xdb432f85f902d2 0x16418e855907fe 0x155c2fc8617026e 0x23fc480866c8ab3) (w 0x68c0e7820f1256 0x5a430b8447052e 0x155c02c831d0bf2 0x9fc31584f10ab6)))) (q (q (q (w 0x156413fc365026e 0x22e614c86168ab3 0x544047803508b1 0x1742f580a30142) (w 0x27e44c0866d0e62 0x1f4c1d883ff07f2 0xc740c5888506da 0x1f843ef855b00b2)) (q (w 0x68c0e18211041e 0x5a414b829912f6 0x156409b80590bf2 0x7b4175413784fe) (w 0x17e409b861684ff 0x155c2fc86110aae 0x156614a8612826f 0x11722adc071036d))) (q (q (w 0x162c2e548858646 0xb24496879a91ff 0x213c11688530fae 0x17e450787ef1172) (w 0x19cc09b866f0aae 0x260c427490192f2 0x24043ae835b104e 0x25e433981370316)) (q (w 0x25ee06a879a9257 0x8b4337897f10a5 0x4dc4bc8673109e 0x245648a836c9307) (w 0x24524fcc2f50f35 0x24ac4268059063a 0x25e433989830fae 0x111c22c4915826e))))) (q (q (q (q (w 0xd7c2ad88269257 0x24043ae822d122a 0x25e4339818b109e 0x21ec3cd4901826e) (w 0x9742ed852c922b 0x260e2ec854692f3 0x147c2b04a0f88ce 0x3ea50ec5f90ace)) (q (w 0x74a510c00d0016 0x13942384a238b72 0x3d42278476944b 0x111c23b4a278c12) (w 0x1c403587389453 0x28b6191853e9457 0x1b5a517c51b0a91 0x28c637b86d78e52))) (q (q (w 0xa32519c56d0c2d 0x50a51ac05700b2 0x17642a54a3783de 0x28ee28f855e9473) (w 0x69a51ec56b0c2d 0x17cc47c828b041e 0x29060c9854c947f 0x290e08e802f04d5)) (q (w 0x1932522c5d30a8d 0x3cc4824a478b16 0x292603f811c920b 0xa32525c58d0c69) (w 0xa32526c4770aae 0x1162527c18b0192 0x126422e4a518062 0x2956018845c94a7)))) (q (q (q (w 0x295e2fc85670c2d 0x9ac13482ad04fd 0x2966211838284ff 0x6741444a5b80de) (w 0x297e220846694bb 0x14ba530ca3908cd 0x1540d14a638646 0x1582142c20f050a)) (q (w 0x18142b24a65809e 0x1a26344800894cf 0x14fa534c4e708e5 0x1bc1c14a6b83d6) (w 0x29be0d0828c94db 0x1e92538c34908cd 0x1532539c7f901c6 0xc0417f4a758692))) (q (q (w 0x29de0e682ea85ff 0x199253cc18304d5 0xa2253dc2ed0b5a 0xc043328a7d8426) (w 0xa3253fc6030c42 0x2a06123828f041e 0x9aa52ec60714b9 0x139c45049bf937e)) (q (w 0x3400581009507 0x2a1e2d6866c950b 0x2a26116822b0e89 0x1742545c50d0239) (w 0xbfc1474a8d8846 0x2a460198142951f 0xd24549c51b0a95 0x2a3e3018a8e952b)))))))) (q (q (q (q (q (q (q (w 0x2a5e1238a7f12b5 0x2a6602680510139 0x3f607f801301f9 0x241207fc0550511) (w 0x12e422b490584e2 0x1ff416787729537 0x219c1678780953b 0x20d41678778953f)) (q (w 0x1ea407187fc9543 0x19a42f0866a9547 0x91c12581008cd3 0xcc0f781868cd7) (w 0x221e01a8886954b 0x2a92142c1690509 0x5a40d24aa582ce 0x9460b58250834b))) (q (q (w 0x16fa1b8c31d06e1 0xc741b745bf8b0a 0x1486190852086df 0xd021b6c31d06d9) (w 0x5a40d143418636 0x69e0b481a68347 0x16aa2d4c5830b51 0x59c0c345ab8b06)) (q (w 0x6160b38184830f 0x1a020c4c1670311 0x17ec30846818bfa 0x15662fe8558954f) (w 0x238a554c5fb0c2d 0x15ec2d046418c82 0x167e2bd859e8b43 0x66a2cec57b0b39)))) (q (q (q (w 0x58c122419b82c2 0xca61898328848b 0xd4a196c3130659 0xc541ab4353862a) (w 0xd5618a835486af 0xcaa2d9c57d0b65 0x15f42da432b8626 0x14762bf851c8b6b)) (q (w 0x23920bec15f02f9 0x54450848e3852a 0x28f62fc8a3c9423 0x25c24e5c0e31395) (w 0x179451f49718c0e 0x2aae25284f8947f 0x22342c6850011 0x1a0c004467d8cfa))) (q (q (w 0x1a0e35d81c08013 0x70235dc6bd0381 0x1b1c12241c18d82 0x1af637483ae848b) (w 0xeba360c6eb075d 0x1bc41d746c78dde 0xebe37983ae8dd3 0x1a8228ec70d0a39)) (q (w 0x1c9c36f46a18e4e 0x1bae39387048dbf 0x1a0a377c7270e31 0x1c9c35e46838e4e) (w 0x1bc639487108d7b 0x1aea33ec7290cf9 0x1ca436046bb8e52 0x1a3e392868e8d83))))) (q (q (q (q (w 0x1ada358c7250d61 0x1c9436c46b78e4a 0x1b8e39286e28db3 0x1bea122c7250489) (w 0x1c7c00446f38e3e 0x70638f81c08013 0x1a5a363c71f0d8d 0x1c2c34e46978e16)) (q (w 0x1aae38586aa8d3b 0x1b9236dc70b0db5 0x1c2c37e46e58e16 0x1bf638587088df7) (w 0x1ba2342c70b0d09 0x1b4c36846e98e16 0x1ad636986b48da3 0x1a42356c6d30d59))) (q (q (w 0x1b4c34f46918da6 0x1a5636986948d3f 0x72369c8170039 0xc7c00e43b7876e) (w 0xc6e18d801c863f 0x72188c3110039 0xc8400e431d863a 0xece1d9801c8643)) (q (w 0x721dec3bd0039 0x200400e4705901a 0x1c2e411801c8e13 0x72386c81b0039) (w 0x1fa400e4711900a 0x1c7e408801c8e33 0x72392c7570039 0x1f4400e47279012)))) (q (q (q (w 0x1cde39b801c8e53 0xf0200ec7770039 0x1ecc1e0401b8036 0x4600883c08eaf) (w 0x1d5a00bc0170781 0x1f0c36943c18f86 0x14860b685208da7 0xc82188c7b10621)) (q (w 0x59428e432182da 0x1c163de87048a3b 0x1c2a384c7b50e11 0x1f1c386470b8f96) (w 0x1c463db87108e1b 0x1c7a38cc7ad0e31 0x1d3c392471f8f7e 0x1c9e3dc87268e4b))) (q (q (w 0x1cda394c7ab0e51 0x1dbc00e472f8e5e 0x1cde4b88286803b 0x14fa3abc17712f1) (w 0x17bc31c87778b16 0x1ece22e84590932 0x14c23e8c2f5113d 0x236c12c47e982ee)) (q (w 0xcdc18f480182ee 0x12e422b845d0896 0xb1c164878a900b 0x8fc11e89569013) (w 0x97c12d8175101b 0x26fc01781869023 0x6c40f481784d6 0x206e4378011002e)))))) (q (q (q (q (q (w 0x208e07780eb0635 0x21be07780eb103d 0x236e17a80e304ed 0x5a4b8c6070ac1) (w 0x193a4bcc4e309d2 0x2abe2d48aad83ea 0x1174558c3dd0bd6 0x12e4559c89b08ae)) (q (w 0x26fc1758268956b 0x236255bc5ed0c4e 0xb1c1874ab985fe 0x8c42c68a8c9577) (w 0x1f4c1a487da957b 0x199c10a8302957f 0x267a560c62112a2 0x119423484450696))) (q (q (w 0x136c26c86e89587 0x2b1e118830c958b 0x3bc411831d0731 0xb3c3b84ac981d6) (w 0x2abc3254acb8592 0x2b36225831a955f 0x1faa567c45d08ae 0x2aba568c79705ea)) (q (w 0x226c310845507ba 0xc8c2954ad38972 0x2b5e167887a95ab 0x2b6607780eb0e51) (w 0x6e256dc2c710f5 0x1e9a56ec22f00d6 0xc8c22d4adf81a6 0x292c2eb893095c3)))) (q (q (q (w 0x2b9615c830e95c7 0x1af40bc86d50655 0x18ca573c52d0a56 0xe0a574c52d0ba6) (w 0x106c27e4aeb883e 0x2bbe0b7852e95db 0x255a578c1f10b51 0x199a579c18f032a)) (q (w 0x16b42e54af58c42 0x7c40c34af78b16 0x5bc0c581b295f3 0x2bf6124826895f7) (w 0xeba57fc0cd133d 0x1942580c4130836 0x22c13685a90bda 0x2c0e0a18aa50112))) (q (q (w 0x28ba582c0bb0219 0x23342e84b078326 0x134427c48cd89fa 0xb5c17e849d1613) (w 0x1aec58086c90d9a 0x2c2e15286c50d06 0x19b4148846d0be9 0x14b42d6818b0a32)) (q (w 0x16440b985cb0366 0x9cc0db4b0d8c12 0x13343314b0f8216 0x9044ab4b118b5a) (w 0x2c4e0da827502f2 0x2c562bd857d0b95 0x2c5e0b0815f0365 0x3a4353c0090d4d))))) (q (q (q (q (w 0x16d258dc0431633 0x1c542d04b1d8e42 0x90c13b4b1f8dd2 0x149c2ef4b21819a) (w 0x2c8e275881a8a4f 0x6e2592c16f04d9 0x7043654b2780ba 0x7dc4434b2985ae)) (q (w 0x19440a1845b1606 0x2a941364b2b898e 0x2c0a596c4c70286 0x1cfc3bf8b03898e) (w 0x1ccc5818772965f 0x2cb42f68b2a9607 0x2cb6004869a9657 0x2c6a598c0d30215))) (q (q (w 0x42c0db80b50176 0x5e41954b1b821a 0x2382599c52b0a5a 0x2cde0ad8b35888e) (w 0x1db24f7c9ef0619 0x91c5868b0b05ee 0xc3c17689ef1606 0x18ac1298b2f061a)) (q (w 0x23342128b15162e 0x27be2238b2b0c42 0x2c0e06680b5020d 0xbcc587867f0d7d) (w 0xc3c165830d05de 0x9b233fcb03162e 0x1e440b78b03848e 0x2c2c10082f70366)))) (q (q (q (w 0x2c5458b862b04a6 0xc3c165830d119a 0x188458a89ef0cfe 0x2c360f18b2893df) (w 0x2cae2788103166d 0x146c597c1930a95 0x27be59589ee966f 0x1f9a595c2f50f25)) (q (w 0x5bc1868b2b1606 0xc4c18c880b0a5e 0xbd43cc49ef93de 0xd741ca4b03861a) (w 0x2ce659281b29657 0xd8c2b24b3b8402 0x280c41d829101f6 0x16b428c851b0316))) (q (q (w 0x7742e5852d0366 0x209459d8b0b03c6 0x188430188cd083e 0x91c186830f05da) (w 0x200c41c8b030fda 0x40c58b8b1513de 0x193a4f7c62b04a6 0xd644454b0b87c2)) (q (w 0x231e26188c69677 0x2b7e0388adf0215 0x174259ec0b50d09 0xe0c59fc1b90a52) (w 0x27ba5a0c071083e 0x64413c49ef95ca 0x17c068810a9687 0x59429687ba968b))))))) (q (q (q (q (q (q (w 0xfdc2e44b4782be 0x2bfe06b8afe9693 0x13f45a5c49908ad 0x8b44f74b4d888e) (w 0x2d3e2c6852a93df 0xc4c18c880b1042 0x160431a887096a3 0x18745804b538af6)) (q (w 0x173c1fb84fa96ab 0x2d5e58a8b01075e 0x2b9e2e9861d15cd 0xd0c1af88b110cd) (w 0xf7c01a834096b3 0x18ca5adc14308b6 0x6ac2964b5d8b02 0x1704085851b0a96))) (q (q (w 0xd7c5ac80c910ce 0x180423884750686 0x13345a584f896b3 0x2d0441a8b4d16b2) (w 0xc325a6c44710be 0x2d7e2da8b598412 0x1b5438d8b330a36 0x18cc24d86bd0d82)) (q (w 0x172c209841b15ce 0x2c542c68b410ba2 0x2d5c268879c95cf 0x2c5c18782bf0d8a) (w 0x13f420d84f9162a 0xc3417b879c9683 0x187c31b4b419682 0x2d86300866c96af)))) (q (q (q (w 0x2d042ca82cd0c71 0x2d441168b4d15ce 0x2d062238b4b13de 0x20e4422822d15cd) (w 0x27be4f78b511682 0x2b9e2d8818f0a91 0xa7a5a0c07115d5 0x2d36137826d048e)) (q (w 0x17c08580430369 0x1af4387859e96c7 0x15ec0ed83c916cb 0x2d962bd8b6496cf) (w 0xa42984b6983b6 0x2db635e86f496d7 0x21a440c8b6f8852 0x1b0418c8b3296e3))) (q (q (w 0x2dce21486f70dae 0x2dd6302835f08e1 0x1b725bbc1db0b3d 0xc4c014832b0d12) (w 0x2dcc2bf8b3296f3 0x1bdc36b86f116ee 0x13443d24b738852 0x2dee1b983ed16e6)) (q (w 0x42c30480c91251 0xf2429881af0ff2 0x2dee2668b7b078a 0x2df608581ad04f1) (w 0x19429880290219 0x33406b867d02f2 0x2d1c59985db16fa 0xeac36b86f116ee))))) (q (q (q (q (w 0xeae2148b730dee 0x34c33e870709bd 0x5e45be80cd01ae 0x14ac2988b470bb6) (w 0xe841d183c50792 0xdcc1f68b7b0756 0x13e427e89ef0456 0xc5418989a68757)) (q (w 0x2cce2bf852c8de3 0x2d8c0228529134d 0x1c3c26886a101d2 0x1bc40ed859f16ca) (w 0x1c4085810d0152 0x2dce3d088b48d43 0x14c42bf832712a9 0xae45a6816f0a5a))) (q (q (w 0x2dcc0a380d10612 0xc9c35349558206 0x1bc45b1853101d2 0x1c4085810d0152) (w 0xaa412286be8d4f 0x11429389a6848b 0xae418482451632 0x1a9c0b78179169a)) (q (w 0xeb42688483090a 0x2d1c10e822512aa 0x43408580a90d42 0x20c403884170de2) (w 0xfb44f782530206 0x19e40b185de848b 0xd5c4d383270a4a 0x1bbc10e85b3160e)))) (q (q (q (w 0x1c3c24184850dbe 0xfb40ed859f16ca 0x35c08680a90de2 0x19f20b1c0710216) (w 0x15fc383852b064e 0x31a154c8b509be 0x1a1434d86c3057a 0x9cc19383090012)) (q (w 0x2605481b50a62 0x2c4c34282ef0d85 0xeb400481a902f2 0x2d1c10e82250552) (w 0x2a406b80d302c6 0x105c378810d0216 0xeac122883100e2 0x13e41f689ef04a6))) (q (q (w 0x34c3d4400989fa 0x7f40fd827a82c7 0xaa60fe8274848b 0x6d21d5c57b16b9) (w 0x18e20b0c16102be 0x120e2cc83ad83b2 0xd5a242c2bf16ad 0xc9c07489a7160e)) (q (w 0x26c431943578002 0x31a292c597078a 0x134431b82cf06ae 0x42c46780a90c3a) (w 0x16cc03886f1021a 0x1b9437d87230852 0x1b0c362869d0d0e 0x13f429283ed0756)))))) (q (q (q (q (q (w 0x28c42144357890a 0x14bc038832b0a4f 0xc0af816502c2 0x120c129821d06ae) (w 0xe27e852507da 0x24a20afcb2d018d 0x8ac00141618c02 0x2d32001c00913de)) (q (w 0xc27c400982de 0x596022854a8007 0xd5e0ff81fb145d 0x151a241c51b0a59) (w 0x592343c3f307ee 0xf1419541658086 0x1a8628d852a8d37 0x10a2353c17916d5))) (q (q (w 0x14c21d1c3a70746 0x12aa1d3c3cb079e 0x1b1c4cf8703016a 0x146c0b246fb8dda) (w 0x28c6223845a92ab 0x2cca589c9a70646 0x76431a4b2d8af6 0x26c431a4b338b32)) (q (w 0x2d762078380968f 0x57a5b1c49911ad 0xdc18d4b658152 0xafc178830896d7) (w 0xe5b1800296e7 0x2cce2cc89671665 0x27225bbc0d30f39 0x11e44144b7b80be)))) (q (q (q (w 0x3d4085870500e2 0x24a422380c901ee 0x9c0da4b7f8c12 0x215408681931703) (w 0x24a4342860500ca 0x202c3dd80c9019a 0x1943424b8396f6 0x2e0c5be810b0486)) (q (w 0x202c3dd88570d86 0x2ddc5be47bb96f6 0x2dfc3f887bb0482 0x13e42668225043a) (w 0x6c00b87048f77 0x2d8c3dd4b778022 0x76c1d640038006 0x1eee33b8666875b))) (q (q (w 0x2df610080090365 0x2dfe0bc80650371 0x2d925c1c1ab04f1 0x6dc085810d0086) (w 0x62c0db4b85962e 0x2e260b781b8970f 0x2daa5c5c0090371 0x51c58d4b6b82ce)) (q (w 0x2c5c37884f9161e 0x2c6e038830d0216 0x1aea5c5c1031715 0x121415c82cd16fa) (w 0x2c5c081830f061a 0x10a437b80030756 0x13f427c83ed0a4a 0x1bde03589ef16c6))))) (q (q (q (q (w 0x3a25bec2f70619 0x2c3c10086bf0d4a 0xeac58b830d090a 0x43405481b70086) (w 0x51c18640e98216 0x42c0dc817301d2 0x1c437b40e989f2 0x3a65b1800301d2)) (q (w 0x149e34d83c50a4d 0x2cb429882011619 0x1a961528b170366 0x1bac37983a309bd) (w 0x5cc16b86c90d96 0xe8e15283ed0d4a 0x146c35b867f0335 0x14bc10086bf0632))) (q (q (w 0xc3458b81b3165a 0xe8c16580090cff 0x2e2c02f806b0a4e 0xc3c18682b9054a) (w 0xfb45bf82530206 0x19fa004c4fd09f2 0x5bc29886a503c6 0x2e2c0358527169a)) (q (w 0xc3c18682f10572 0xfb45bf82530206 0xc4f78009168a 0x3a45b184f909fa) (w 0x1bc458d8b848013 0x2d8c129800900e2 0x1db2001c00316fe 0xf6c2654009898e)))) (q (q (q (w 0x6c3ca40e988b2 0x6c18e43a3802e 0xc4f7885a8a4f 0x19fe4f788408007) (w 0x89436140038006 0xb8c5a646a5843a 0x4400b87108dd7 0x13ea379c83f0036)) (q (w 0x1b3c17e46f7881e 0x27be038899a8d9f 0xc32586c0710705 0xbbc1844b1b85e6) (w 0xbd44e14b45857e 0xd8407b8476970b 0x146c2974b8b8c12 0x2e3e261881a971b))) (q (q (w 0xd025bac44716e9 0x2e4622b845907b6 0x15c07c8b93801a 0x17ec223847508e2) (w 0x2e5e0c9827a972b 0x13e25ccc1730a61 0x2e7622a8b9b8932 0xf6c5cfc0110681)) (q (w 0x1c625d0c45708b2 0x9c45ca4ba3802e 0x87458d4b958206 0x2e962238b9c9637) (w 0x2e825d3c2f50f39 0x153c1b285f51282 0x111c55484710ae2 0xa54123882f0bf6))))))))) (q (q (q (q (q (q (q (q (w 0x2ea633788c89283 0x250603889410fd5 0x17ec223899b08e9 0x91c5c382889757) (w 0x1fac116829511be 0x25045d54bad9062 0x2dac22c49418006 0x15c452680f712d2)) (q (w 0x17ec2238aa91726 0x1c43f58295048e 0x3dc5b589689757 0x2aa42b88ba5149a) (w 0x24d43fc8247052a 0x2eb42fd84471726 0x250426685fb1756 0x285449149418006))) (q (q (w 0x248e0388831045a 0x9c45d2cad10619 0x25025d5c831045a 0x1e925cac003172a) (w 0x248e4a089231662 0x107c598c4cd09f5 0x25045d58b951246 0x2506200866c9247)) (q (w 0x13f25cac3f90875 0x108427d441d883a 0x3241a1847a975b 0xd641b08526975f) (w 0xf6c25a83a28a4f 0x11e446b8b3b08b2 0xe8e3b687a3088e 0x1ea25d8c2cf13f5)))) (q (q (q (w 0xe8c3d28bb10cde 0x2ed600b831a9767 0x12d426284590036 0x1dcc3fb88d70f5a) (w 0x5c3864bb7888e 0x247c5dcc86b0036 0x116446b832f096a 0x1e1a5ddc44708f2)) (q (w 0xbd45dd8bbd923e 0x11e459d8bb71777 0xbd448f4bbf888e 0x2ecc14a8bbe9783) (w 0xc225e1c0031246 0x2ec43fc4bc5859e 0x26e25e4c7fd178f 0xbd448f8bcb978a))) (q (q (w 0x2ecc14a866f1792 0x2ece00189231786 0x18ca5e1c44708f1 0xb341874bcd8c3a) (w 0x2f4603b839a979f 0x15842ae82130345 0x19bc5e48bbe8427 0x2f4e3c889230006)) (q (w 0x10fa5dfcbbf0745 0x148221fc39b11ce 0x195c2fa45218b0e 0x195e51384710642) (w 0x195c5eac38708b1 0x2f0c22382471716 0x17ec5d9861717a6 0x2f2a32bc9230006))))) (q (q (q (q (w 0x1ea25d9c7a505ea 0x8b44a78bcb942a 0x9c45df866f1766 0x195e49180030cae) (w 0x6ca5d9c2b913f5 0x2f4e0b78bbf8326 0x17d4259824b1745 0x2f2431088c7155e)) (q (w 0x2cec5e187f7176e 0xbd45cb4ba3888e 0x2e5e3d2886301a6 0x2cec4a78bbb0745) (w 0x2ed21d1c22d088e 0x9845d484590b06 0x17d4259816b0496 0x185431088c7155e))) (q (q (w 0x986308856b0a42 0x2e5c11683a31795 0x111c5ea43a38ad6 0x2e8c13083a2972f) (w 0xa542238bc31676 0x18442b585210c2a 0x8542df42618bf6 0x2c2e5858ba88747)) (q (w 0x248c001865704c1 0x98615c8a468007 0x50a32bc44f063d 0x8b44b049238116) (w 0x17dc14a8614948f 0xa5454b88e29747 0x2ede4d98268976b 0x1e625dac66f1769)))) (q (q (q (w 0x19fa5ddc8411782 0xfcc27d40038006 0x42a33fc40f06fa 0x2e5c2384bc980c2) (w 0x8845be4b97888e 0x2df6122830c8443 0x1e9a5e5c3570619 0x165c2954bd585ea)) (q (w 0xbd413b4597864a 0x13ea5ecc0d317af 0x65c13a46878d0e 0x66413c4bdb85e6) (w 0x1b0c35f868515fe 0xfbc1f5854697bb 0x13ea343c68717bf 0x13ac2384be189ae))) (q (q (w 0x2f962ea863697c7 0x1574480c9010abd 0xb2431a4be78bee 0x2fae200836e97d3) (w 0x11bc1b64bed8aa6 0x13e2237c05707fe 0xcd40c34bef89aa 0x2fce33a861497e3)) (q (w 0x172a459c6731165 0x180c4e64bf58b1a 0x2fe6286845c97ef 0x2fca5fdc4cd08c5) (w 0x12e422e4bf38bfa 0x2ffe2998aae97fb 0x1162537c60714dd 0x290c0188c018be6)))))) (q (q (q (q (q (w 0x30165f686629807 0x46a532c04d14c9 0x26d2603c28d009a 0x3cc23a49b58592) (w 0x302e03d811c9813 0x13f2606c079063d 0xffc1b74c0f884a 0x113c23b84751823)) (q (w 0xd1c2a34c138bf6 0x14dc0c343478b5e 0x12c08e4c15806e 0xcdc5f84c178232) (w 0x9ac4df818697e3 0x306e26a84f49833 0x184a51cca3910f9 0x4dc2af4c1d8bf2))) (q (q (w 0x135427d4c1f8aba 0x159c28f85389843 0x29f610a8a7c9847 0x2872612cbf108b9) (w 0x3fc3404c278342 0x174207fc2470bfa 0x147c60f4681883e 0x184a614c5f90ace)) (q (w 0x1a22309c5f90ace 0xebc56180cf01b2 0x146c5a74c2b8dda 0x30be2fb8af4985b) (w 0x1152618c9bf1829 0xb7c4d64c33866a 0x30d607b8a28935b 0x30de24d84cf09f1)))) (q (q (q (w 0xc3a61cc4a112e9 0x19ea1d6c2cd075a 0x17d261dc317062a 0xb245714c3d8a3e) (w 0x9a41258b6a987f 0x2f40834c4184de 0x311661d88029887 0x311e23380e30f25)) (q (w 0x258a624c33708b9 0x115a625c313062a 0x311a249c48f0926 0x2292623c317062a) (w 0x1a4a452c317062a 0x311c40140998132 0xeb404c830e8d27 0x129416784fd0266))) (q (q (w 0xe8400288130f5e 0xc5c18a8a18800b 0x16dc1ad855c8133 0x31409843a18bfe) (w 0x4c61648308818b 0x119a3d7cc470fcd 0x19a250cc317062a 0x441884c4789d2)) (q (w 0x21ec3c94c4d8036 0x2e32627c775059e 0x22944014c5182ee 0xc4c18a837e914b) (w 0x3156302847698a7 0xb9618c831305c9 0x1eca62bc1f10309 0x16dc2b24c59866a))))) (q (q (q (q (w 0x231630288c498b7 0x194262ec33508b1 0x111c6224c5f898e 0x22ae11d88aa988b) (w 0x11da622cc4508ad 0x11d2630c47507fe 0x130c46b4c638bf6 0x30be3378c2e98cb)) (q (w 0x115a633c56b12ed 0x3a422b490f921e 0x31a6223869281d3 0xa6a635c2c904b1) (w 0x5dc6354c6d84a6 0xd944454c6f8476 0x31ce2768c6298e3 0x228a63ac22b0619))) (q (q (w 0x16b42a34c778326 0x31ee2b3897698f3 0x184263ec4b708b9 0x206263fc6730bee) (w 0x11c2640c52316a2 0x15c23a4c83888e 0xf742d44c8588e2 0x17ec2238c84990f)) (q (w 0x18b6316852a9913 0x200a645c5a70309 0xc542314c8d8f5e 0x14cc3084c8f862e) (w 0x324644d8bfd0bca 0xe8e33183a30ccd 0xcd429c4c938bee 0x17cc3238268992b)))) (q (q (q (w 0x16a64bc45908ba 0x111c46341a5834a 0x17842f58c849933 0x327650c88029937) (w 0x229264fc4bb08ad 0x22963c98457088e 0x2ca650c33508b9 0x2ce076824b089e)) (q (w 0x2312651c44b08ad 0x12ec6274ca5888e 0x205400b8c4c989f 0x329e0fb85aa989b) (w 0x2ad2654c44b18b9 0x13a46264cab8ce2 0x31a66348a9a995b 0x31a44108c4f1149))) (q (q (w 0x189424b48a58fce 0x17ac325449789c6 0x313e1e983d708aa 0x173a4c8c2cd1321) (w 0x16aa634c2310846 0x11346424caf83ea 0x313e1ea8c4e9963 0x173a659c29911a1)) (q (w 0x13543c94cb5845a 0x231265ccc8f196f 0xa6c55448c5889e 0x32f62238c5c9977) (w 0x312c3ff8c3b1006 0x229440387e71032 0x311662287e6997f 0x111c2598b3b1899))))))) (q (q (q (q (q (q (w 0x2d444018c451932 0x312c3ff8cbf1876 0x1f9c45288071032 0x312c59d87fe9877) (w 0x206422388a5100e 0x311626184b3189a 0x3232626c35b0735 0x3b41884c45988a)) (q (w 0x31146404c8d81e2 0x229427c8806988b 0x249464648a58932 0x1a4c223860108ea) (w 0x30ec3aa88a5099a 0x1a4e622880b0fce 0x200a3f3c36f08e1 0x1a4e34987af11ae))) (q (q (w 0x11d23d7c3351461 0x3cc49448a5889a 0x122422a4c3b8c12 0x14f40178310988b) (w 0xa1c2f8824f009a 0x14e2640c6930516 0x315e2f7853d18ae 0x18e2646ccb7100d)) (q (w 0x12e425d88211012 0x11742318c8d0932 0x11642f785390b16 0xc5c18a82930f9e) (w 0x32de49588030d26 0x32e64958cb91005 0x201a65fcc530ffd 0xb1c1844cb99972)))) (q (q (q (w 0x32dc04c811a9983 0x232a04cc92b1006 0xb1c41087750976 0xbb418482b90592) (w 0x32e434986031902 0x1cd2640c099196e 0xae40ab830f0456 0x1f3c12382690232)) (q (w 0x32e465b86931902 0xc4403f8cbe9903 0x174640804b01d6 0x301a025c6930132) (w 0x237c336409981de 0x301e46f82908623 0x116434986030be6 0x203c116854b0316))) (q (q (w 0xc6418a85691032 0x55c646404b8096 0x323617683069903 0x1cd42318c81022d) (w 0x1ffc629805d00de 0x200c18b83150096 0x3cc64e404b9256 0x1a4c02583178192)) (q (w 0x320630482908097 0x202a64ec66f0c29 0x32e60258cb785ca 0x226a65fc2c91001) (w 0x9aa661c4b90ce2 0x1f3c123829315de 0xc4c025880b1972 0x46a025c6930632))))) (q (q (q (q (w 0x17f45064aef8062 0xa4c65f87ce9973 0x2a3a65fc6930626 0x1f3c1238cc5937e) (w 0x1a4c40a87b105ca 0x17408d42e5997e 0x12c19a87ff18a6 0x1265fc2e51016)) (q (w 0x7f41788aab028a 0xc3c40387750f26 0xb240ab81510612 0x1402e8116800b) (w 0x1ffc629806f0e6a 0x12c172880b066a 0x32fc34982930f9e 0xf742718cac800b))) (q (q (w 0x1884338889b0cce 0x7d417f86030972 0x12e433888cb1136 0x12c34988150f62) (w 0x32da002c0051042 0x206462587ff066a 0x1600288070096 0x1f3c12382931989)) (q (w 0x1a4c40a87b1000a 0x2832002c693062e 0x46a025c5fd0ada 0x1adc0cd42e5902e) (w 0x1cd60f78184862f 0x1bc600286f10ea9 0x9e240bc07d0729 0xdac32b4a0d9132)))) (q (q (q (w 0x195e302847308ea 0x1572656c6070511 0x11fc1d74cb78bfe 0x181c4b74cbf879e) (w 0x158e2ff856292df 0x7b4662c0370309 0xdf2663c53b0a72 0x164c20c86330796)) (q (w 0x5c00d87249993 0x1a2a392c7650022 0x10cc00b4ccb8896 0xbfc5fb4ccd885a) (w 0x333e44c827697ef 0xab40e94cd181b6 0x334e327864b03ea 0x335605e84c70f0d))) (q (q (w 0x2ee643580111771 0x2f8a406c80d04b5 0x14fa226c601089a 0x3945a14be38b4e) (w 0x335e36186851687 0xb4c12c81df0c71 0x336e1f5835499b3 0xa542fe86730c29)) (q (w 0x337e20f8c2099bb 0x1f1658b822d0f89 0x116a58bc58d15d1 0x13342324a6394c6) (w 0x67451d4ce18cda 0x338e035810c9477 0x2242672c5f304d5 0x17bc49c489182fe)))))) (q (q (q (q (q (w 0x162c15c865099cf 0x1744187849919d3 0x8c42128ceb89fa 0x33be266866899db) (w 0x1852678c5eb08f5 0x179c1354cf38532 0x129427e4cf58c2e 0x25164a285b299ef)) (q (w 0x157c67cc40106d9 0x33f62d685c899f7 0x283267fc3d70a71 0xae447a4d0181b6) (w 0x2fce14b8bf291eb 0x12aa681c3fb0a2d 0x181c51d4d05878e 0x133420684fa9477))) (q (q (w 0x231607688c49a0f 0xe0a684c4471535 0x143aa4d0b879a 0xc6618c851c800b) (w 0x3fa28ec3e5194d 0x111c63140ff852a 0x318e2fb8c9c8eab 0x31ca60fc5f9183d)) (q (w 0x17e461e4c73888e 0x30d63048c34993b 0x33d2653c57b197d 0x188455b4cbf8532) (w 0x2d9e2e38b66956f 0x2c2a609c0131825 0x19c45694b0b8c42 0x2c7e2bd8b1e95a7)))) (q (q (q (w 0x2cca526c6071499 0x8a45e74b3383ae 0x1eee2ff87ba99eb 0x8d611a81c3046d) (w 0x2c2a11bc44b1725 0xf1c2924b0b8cde 0x1f1405d8b3c8a4b 0x28ac4a98758967b)) (q (w 0x2a40b2895692a7 0x97412c81fd054a 0x8ec49782790366 0x9620b2c7c50326) (w 0x8ec0b281b303b2 0x8412e41658326 0x9c4349823b02ca 0x5dc28d8193036a))) (q (q (w 0x255e583857d02cb 0x1bb45c9c6d90655 0x1afc2c885b29a1b 0x1c763e2871d0afa) (w 0x343e0ca805f0369 0x2a52688c67112a1 0x30c41354d138326 0x18542f285e708b2)) (q (w 0x33c2334c318532 0x345e1a48d15888a 0x346601b85370681 0x212268dc3490a8d) (w 0x346a583c7ef160e 0x11045704d1d8a36 0x42268fc46306fa 0x21645bb4d2181b6))))) (q (q (q (q (w 0x188430185f496ef 0x349606784649a47 0x1376360870709b9 0x1c1e06f824304f1) (w 0x5f2693c2050b69 0xd241be4d2983ae 0x34b626a888e9a57 0x34be2c684a50c71)) (q (w 0x196632c86550be9 0x292a698c58d0905 0x14c2699c58d12ce 0x10943d24d358b1a) (w 0x16145114d378e5a 0x34e62ff85651447 0x14bc29581df0b3d 0x340c2894d3b8bb2))) (q (q (w 0x34f633789509a07 0x17242e781db163d 0x205e19b88169a7f 0x350606a84d908c9) (w 0x116a6a1c6e706a9 0xf1c27c4d458bde 0x1f144084d4789f6 0x2bce3e28af29023)) (q (w 0x19f233cc7c50cf1 0x1f14344467d8f8a 0x267e3e2899e8d13 0x1b0a342c7c50d09) (w 0x1f1436246c38f8a 0x1afe3e286be8d8b 0x1aea341c7c50d05 0x1f140e046bb8f8a)))) (q (q (q (w 0x2b0e3e28ac28383 0x233a58cc7c51631 0x1f1435248cf8f8a 0x2ca63e28b288d4b) (w 0x1bea5bcc7c516f1 0x1f140af46fb8f8a 0x2d963e28b6482bf 0x2f7257fc7c515fd)) (q (w 0x1f146154bdd8f8a 0x20363e2880c9857 0x13ba3e2c7c519ad 0x103c4674cd78912) (w 0x1b1e36387029a93 0x1a143614d059a0a 0x2a4055814c9a97 0xd7c1418562829b))) (q (q (w 0x5dc41c4d4d994a 0x15ac6a68a3c9a9f 0x14b41e6859e9a9b 0x167e0bb851b18a2) (w 0x1aca6a8c6790d19 0x17dc69e4d538d0a 0x355620f85ce9a7b 0x6c00880170e4d)) (q (w 0x1a241d74d57909a 0xc3c17786a49ab3 0xd141be4d5b8612 0x176c2a44d5d881e) (w 0x3d423a4d5f84f2 0x9726b0c44f0c12 0x7d40a14d6382ee 0x1c042544d6583ee)))))))) (q (q (q (q (q (q (q (w 0x19f407344a98d7a 0x70c0e682e681cf 0x134c26786ec8e03 0x35a61498a789acf) (w 0x9da6b5c2ff0cd9 0x11926b6c23b01b6 0x5dc0dc4d6f81aa 0x160c2c4864c9ae3)) (q (w 0x160c2b48c948c9b 0x13c1b64c958b0e 0x9a46208c009ae7 0x1b8c1aa4c01982e) (w 0x64c13a4d758dda 0x19344394d778476 0x3ac07786d28c9b 0x270e0c989c28da7))) (q (q (w 0x28b26bcc193036d 0xcd42ba4a2d82de 0x35f62fd8a329af7 0x17ec64484470fcd) (w 0x14ec6bd853e9aff 0x233a6bdc5870b06 0x64c4c74d818b2a 0x34060c98d009b07)) (q (w 0x6da618cc310c31 0x11e460c406b80d6 0x361e277866c9b0b 0x19926c4c7f70c06) (w 0x1a246a14d8b8bfe 0xa441a189c49a87 0x14e24e2c6070aca 0x724662c53b198a)))) (q (q (q (w 0x14fa6c6c5870b06 0x37c2324d8f867e 0x364e02a81a29b23 0x9aa6cac4bb0a21) (w 0x30626cbc2470526 0x19326ccc2470526 0x1e8a326c2b90592 0xbcc4674d9b85ea)) (q (w 0x1624273866c9b3b 0xbb46c34d9f8b0a 0x7740f1852c9b0f 0x368e16483069b43) (w 0x369611e823f15e5 0x28e26d3c2cd119d 0x35440394a398692 0xd440728a609aa3))) (q (q (w 0x36a60c98a3894c3 0x6e26d5c2cf0f09 0x2bcc0d94dad80e2 0x367c61d83029b5f) (w 0x18040e881cf09ce 0x1c8e36287229b63 0x1641b74db38b66 0x36de2d888ce9b6b)) (q (w 0xc3a6dcc5f70c2d 0x17f43084dbb84ae 0x36fe14b86149b7b 0xc0c3324dc18bfa) (w 0x16140e881cf0bee 0x120a6dec5891b7a 0x37162c68dc382ee 0x371e3ef8d8d10b2))))) (q (q (q (q (w 0x21aa6e4c66f1b79 0x21846dc82991b8e 0x21cc2c38585183e 0x19cc4264dc79b92) (w 0x2efa6e3cdbd1b8e 0xd244c44bbf845a 0x2c042e84dcb883e 0x247c61b82f30d8a)) (q (w 0x8b416682bf1b9b 0xa543fb800313f6 0x21346dc88150af2 0x148c6e387650ce6) (w 0x21cc6de886b0b1a 0x26643ef4dbd9b92 0x21ac6e488731b7a 0x1fdc6cd891e9b7b))) (q (q (w 0x36344358db9052a 0x324a6c6cdbd10b2 0xefc1dd858909de 0x366e6c6856b09e2) (w 0xafc4718dcd0fed 0x27ec3ef82b9059a 0x8b440a85791332 0x19bc439858d107e)) (q (w 0x36342b688591b36 0x13345cb4d9b90d6 0x17ec6c68b6309f2 0x24d44174d9b9b36) (w 0xc426cdc86b1b36 0x16246cd8dbd899a 0x17dc435822d0b0a 0x366c459884c9b37)))) (q (q (q (w 0x371e1918a529b37 0xa543ef864d0611 0xbb40e881cf0606 0x366c307860d0cca) (w 0x18362c285891b1a 0x2f72326c22d060d 0x14fa6c6c0bf016e 0x126c27a4d9b82de)) (q (w 0x373611e82589b93 0x1c3a6e7c0c908c9 0x2db4215470f8d06 0x6541a88a928857) (w 0xe0c1e584fc96db 0x6a42414dd1882e 0x1943424dd3945e 0x10e42884dd5821a))) (q (q (w 0x1afc0c8899e9baf 0x376e2c18cc29bb3 0x33846eec445133d 0x354032805f0d7e) (w 0x1e8c17b899316e6 0x20542bc85850b12 0x34044304ddf85da 0x377c30185ff0fee)) (q (w 0x20fc3008d9e9bbf 0xc346cfc2ed1bbe 0x376c43985950eca 0x2f4c6bd4ddf90d6) (w 0x180c2ff87f710c2 0x377c26683110c1a 0x163442c85850b12 0x8b44358ddb10e6)))))) (q (q (q (q (q (w 0x2f3c6cf460d90d6 0x21346ed88730eca 0x2f4e435822d061a 0x267c2eb89910d7d) (w 0x19402f870704f2 0xbbc6bc80db0326 0x17fc41f87f710c2 0x82433686010c06)) (q (w 0x15e42c2858905da 0x172c5e984cd102a 0x376c439860d0eca 0x18ca306c86b109a) (w 0xc325e9c61d08fe 0x1836435822d0c1a 0x13e427d849b1601 0x64c69c88609af7))) (q (q (w 0x11a450683430316 0x7443e181c901b6 0x162422f8d890b0e 0x13c41df83bb0b0a) (w 0x3626176860d0eca 0x20fc6cfcb6309f1 0x36263068d891bbf 0x378606780d90d11)) (q (w 0x1b0a6c4cd890619 0x15242e8820903be 0x1a242ed82411602 0x6cc38382790d0a) (w 0x35e40c9806500be 0x1fdc43084cf01b6 0x180430185ff107e 0x16142c482ed0cda)))) (q (q (q (w 0x18343b288150af2 0xc346c484cd10d6 0x187c16186348af3 0x21ac11685788c1b) (w 0x1d96010815e8af3 0xc1a40ac05706d9 0x1afa6c4c2cd0452 0x19dc332468f8d1e)) (q (w 0x37961a5899e9bc7 0x34ca6f3c223119d 0xf1c2e44de982de 0xdf26f5c5930c66) (w 0x4726f6c3ed07e6 0x22a40db4def8062 0xa346f8c18b00ba 0x37ce30185790236))) (q (q (w 0x9a4521815305d5 0x7440e48df30da6 0x91c2bc82931bb6 0x34e41c6855e8da7) (w 0x1d0c1158d7910c2 0x1f0c2c281c90102 0x1742bc858703a2 0xdfc51688588e87)) (q (w 0x64c1a48a95036a 0x20bc6b9856510c2 0x160c1dd85850e86 0x160e02e845f0b0e) (w 0x64c1758b250369 0x17fc22b88610976 0x37c42c185e50bce 0x376c0e881c900ba))))) (q (q (q (q (w 0x1e120e4c6d30fee 0x15e40a987a315ae 0x15e40e481168b07 0x21cc36987f70b06) (w 0x36ac31c41c99bb6 0x11742c684990976 0x32541c3885910d6 0x15942af805706da)) (q (w 0x160e2c383bb0b0a 0x21840c989cb0f45 0x24ea2c1c45f0b06 0x64c3c28279059e) (w 0x115c43084990976 0x364c2c185e50bfe 0x21cc0e781c90192 0x213436987f71bb6))) (q (q (w 0x160e1168c8c8393 0x376c43982c9120d 0x7260e4884d0fbe 0x72441f8db10af1) (w 0x16246c341c9909a 0x180c1df83bb0b0a 0xeee0e484f108be 0xeee1dd88a90619)) (q (w 0xefe071889911b5 0x128420e458789aa 0x7242c387a2883b 0x267a1ddc3bb0fee) (w 0x1a6406146d381ca 0x66453040c38cf2 0x80410485488e87 0x24bc0d482588f0b)))) (q (q (q (w 0xeec6ef47a3860e 0x105446741c98392 0x78c2e847c38442 0x16142c48b608fbf) (w 0x72426683bb107e 0xeec0b0883e8b0b 0x16120b0c1c9099a 0x3cc0e881cf0606)) (q (w 0x15e41dd883f02c2 0x1ba40b986c282c3 0x17c06c81088393 0x10402381b68213) (w 0xfb42e741cf86aa 0x35408341d187ee 0x15e607286888777 0x119a2c2c67115e9))) (q (q (w 0x16266f0868906a2 0x1fde54983f50b65 0x18d2417c2010365 0x7ec0cd45998b32) (w 0x6d241fc1b50372 0x187c31a484d808e 0x21860dd819a90b3 0x272a435c5c910d1)) (q (w 0x34a40db48738326 0x8c42e848a9836a 0x27160d089c4920f 0x1b0a2ccc2cd0b31) (w 0xa4c4754a2d8482 0x29860be81b291d7 0x2c52592c2bf10b1 0xc5c35f4c8d845a))))))) (q (q (q (q (q (q (w 0x34a60d08560992b 0x6e25c0c0211701 0x1ff26b9c021004e 0x1cb26c3c76b0526) (w 0xfd42e44d9382ae 0x97a6d8c3eb1b57 0x17326edc171058a 0x173610f81b7040a)) (q (w 0x1afa6efc6030521 0x16826f8c227043e 0xaec6d74df3879e 0xb0c6e64daf858a) (w 0xbc417b86be9b9b 0xdde1bb81b89beb 0xaae13a82ab0bbd 0x213a6fbc5d70c65))) (q (q (w 0x1044264df98ce2 0x10c01e81b4909b 0x1cd2426c84d08ce 0x37ee29f87358066) (w 0x37f60b581690511 0x37fe1a5806306fd 0x1c2a675c22d19d5 0x16e46884e0181de)) (q (w 0x64c1aa4e038bfe 0x74e0b081d29c0b 0x1cda4afc16112bd 0x58416e473782c2) (w 0x26ce0b089b285bb 0xbfa4acc16112b1 0x5844ad42ff82c2 0x2a5e0b08a9692b7)))) (q (q (q (w 0x2ae2547c161151d 0x5840084ab982c2 0x5e0b080168023 0x25e200dc1610035) (w 0x5845d0497982c2 0x2e7e0b08b9e9743 0x2ed25dbc161176d 0x5842934bb582c2)) (q (w 0x334e0b08cd28a4f 0x33325fbc16117ed 0x5846b54ccd82c2 0xaae12082aa82c3) (w 0x17242e881ff0b69 0x381e00887289ad7 0x1fbc123829304d1 0x382e17986c29c13))) (q (q (w 0x19441f28d650b51 0x6c38c4e0d8286 0x6c3854e0f8022 0x10b466680111c23) (w 0x18847064e138866 0x5c7034e1585c6 0xb2431c4e078036 0x38662eb82589c2f)) (q (w 0x384600880171c21 0x386e15d82c50d85 0x16dc66984bd0e49 0x17fc6888af50b72) (w 0x12f633886210e9e 0x38760b5816704d5 0x1944044808b0b51 0x16b433440898286))))) (q (q (q (q (w 0x23ce479876c9c3f 0x38863b681510e59 0x22da711c2bf0611 0x310a712c67105ba) (w 0x125c00d4e2781aa 0x38ae20086629c53 0x2bd44e6840509dd 0x6c00b801c9c5b)) (q (w 0x256c3274e2f8022 0x5a447d87ac9c63 0x3543b647ad82d6 0x38ce1eb839691f7) (w 0x383a700ce010ff9 0x16c42e74e0f802e 0xbcc111830c9c6b 0x38e64d9826c9c6f))) (q (q (w 0xd2c233803d06fd 0x38f60f881d29c77 0x158271fc3c706f9 0x13543d34cfb99f6) (w 0x390e4378a8e9c83 0x3916134895b04fd 0x206a723c66f116d 0x41a724c431086e)) (q (w 0xd0c2354e4b81b6 0x26c64d889dc9c9b 0x21fc1d787430d11 0x14ec1ee85aa9c9f) (w 0x2ea2729c53d1ca3 0x11a272acb0b0b52 0x152272bc4d3069e 0x36020cbc5b1032e)))) (q (q (q (w 0xfbc2e54d818b26 0x3543d24e598ba2 0x16dc2ff8d109cb7 0x138c274881a9cbb) (w 0x398612481d29cbf 0x5a731c8b3109d 0xd0c2314e6586ba 0xe741fc83709ccf)) (q (w 0xd2c6ac4e698732 0x39ae51a831c8697 0xe526cec2ef1b39 0x1c3c2ce4e6d8806) (w 0x39be4cf8df48e1f 0x1c22738c0eb0519 0x3562739c0eb01de 0x382a73ac351069e))) (q (q (w 0x13047124e0b85de 0x39de011825e9c4b 0x12f470184af19a5 0x12be3a7862115ea) (w 0x1fc225ec58b0fd1 0x2bd23f4c7eb0ada 0x2bd63108665080a 0x287267cccf90425)) (q (w 0x37c2701c3430316 0x37c641f81b90d6e 0x23d612f88f50ead 0x1bea73cc56d0c21) (w 0x7b40c24e7b8826 0x15602a85609cfb 0x1c2273fc0d50f4d 0x3a0600d8011002e)))))) (q (q (q (q (q (w 0x6124b6c33112d9 0x79429d4e838016 0x1f443d34e85998a 0x1d9c6e087f89d0f) (w 0x4ee0fb813a9d13 0xb765fb85b905b9 0x2732745c5b917ed 0x105427d49cd8b7e)) (q (w 0x3a363428e1a882b 0x192a747c4d50f49 0x1e3a264c5a30992 0x17c0854e9185ea) (w 0x3a561eb8aae9d27 0x273274bc1530a2d 0xab417349cd95ea 0xb9e74a864a855b))) (q (q (w 0x386a74ac3791969 0x16e451d4e998446 0xbdc18b8df49477 0x36da74dc2f5062f) (w 0xfc18b4db78b5e 0xc344dd81b9058a 0xc5e0bb822d061e 0x36ba74ec17104b1)) (q (w 0x16dc44a4daf84ae 0x3a8603181b69d3f 0x375a6b4c2471ad1 0x110c6a04ea382ae) (w 0x58630181609a83 0x39a6a8c0051aa1 0xc546a140e7800a 0x35d618a8d749a87)))) (q (q (q (w 0x39d26c0c57b1b01 0x15f46db4e75862a 0x391670e8e449b6f 0x36ba257c5ff095d) (w 0x17cc22b4daf9ae6 0x3a9617184c704d2 0x11541ee8bff0c31 0x178425c864b0bca)) (q (w 0x12ba30cc6750c2a 0x1f1c5da44af8ce2 0x3aa633a8c669d4f 0x3562755c1510239) (w 0xe5a6acc41900d2 0x17b41484ead86ba 0x100440a45e18bc2 0x3abe03c839a902b))) (q (q (w 0xdfa758c1e30b95 0x38f26acc37d1ab2 0x2a5c13388c915fa 0x16d2133c29314fe) (w 0x5d412e47238e46 0x2bf6321853a94ff 0x2602133c24704cd 0x64c4314e3d8326)) (q (w 0x35a44df8e429d67 0x390e3e48293048e 0x2f9a75ac07b022d 0x3ade28f85670b6e) (w 0x1b1245ec5f71179 0x13ea75cc2290446 0x27f44194ebb86f2 0x3afe30888329d7b))))) (q (q (q (q (w 0x1e24263817711e9 0x21743f1890d058e 0x97247ac6070c22 0x33c083425d847e) (w 0x336c24084629d83 0x1d5a240c6e50dd2 0x243431088810b16 0x3b163378ec390ba)) (q (w 0x23d4762866f0fc5 0x3b164fe882891eb 0x1de2763c9fd1061 0x1c4764c64f098e) (w 0x243408682b9058e 0x3b3626a879c9d97 0x1842762cecb1d89 0x19d475f4ecb8cea))) (q (q (w 0x19bc7624ebf904e 0x3b0e761856b0c42 0x1f8c2b589fd0fa5 0x66a47ac8f51d86) (w 0x131c723419b807e 0x243415c82c70e96 0x23d43b487510ebe 0x23c42b587ea91eb)) (q (w 0x1d4c14d810d00e2 0x309247ac8f50ff6 0x184429c81f10c86 0x147c612c3351272) (w 0x156a761c5670bf2 0x380e11689871c06 0xc3c15c82c71d91 0x8b470186210cde)))) (q (q (q (w 0x3afa762cec31d8e 0x17e47628ec313fa 0x206a75fc8f50ace 0xe840e9896f0892) (w 0x14e40f886211476 0x15a44b683351272 0x1fec75e87c90a3e 0x3af619a8bfc92db)) (q (w 0x25b647a8ebf12d9 0x1f4c3eb8e030fc1 0x17e42b38c251d96 0x23d428f896d0fc6) (w 0x380e610874c92db 0x107c75fc5ad0b9d 0x30a4762c22d1d87 0x1d643ae87671d8f))) (q (q (w 0x17e42b38c251d96 0x23d428f896d0ed2 0x25b64268df091eb 0x12646f8ce8f09f1) (w 0xc3c0d7825e9d93 0x3b3e1dd878e835f 0x2ab63108aad1135 0xa32768c2bb0d49)) (q (w 0x1e92769c16b02d2 0xa2c2f6865111fe 0x131c18682ed0412 0xb1c70d876d043a) (w 0x1e8434281af0572 0x32406787930f1e 0x424086810700ca 0x182c15086070776)))))))))) (q (q (q (q (q (q (w 0x4261dd879111ea 0x162c2d287570ebd 0x1d2c1768c5f0e6e 0xc3c55d830d0572) (w 0x6be3108767045a 0x8246708443119d 0x104c2c585cb0b5a 0xbb44668c5f0836)) (q (w 0xc3415c82bb0e96 0x1d9c116830f1576 0x181c3b180050c42 0xa846ed81af0192) (w 0x74a0d7c60b0ea2 0x35543ac4737833a 0x4240d7875299c3 0x3a6418641af91ea))) (q (q (w 0x5d441f48f58612 0x3b560ba86849d33 0x3b5e28f85691271 0x3b662d1833b0a7d) (w 0x232a76dc0d50f1d 0x27ec3b34edd8572 0x12e476e81091dbf 0x42608481af0eba)) (q (w 0x1b3a0d7ce4109f1 0x12cc5c741c18382 0x12cc2618e2e8d9f 0x1e340fa82dc971f) (w 0x1884338864b0eda 0x3a2a16ec4b91196 0x12e43388e25155a 0xaf416586c28c97)))) (q (q (q (w 0xb0416886c29c5f 0xb461e983408583 0xa42745c0250a5d 0x380a770c2ff049a) (w 0x3b8e3ae8e03883e 0x36c11d8b830d45 0x2e0e0848d211d9e 0x209a767c2f51ad9)) (q (w 0x236c3a64ee598ce 0x2e0c3a881090476 0x9e402384688213 0xd0c1bf404781ca) (w 0x298e2f58a629707 0x238422e8ab11135 0x11042324ab1898e 0x3ba611581b89dcf))) (q (q (w 0xf0400b801b0635 0x1e9a775c33f0676 0x20cc776c0711326 0xe04192834a9ddf) (w 0x104234434b8706 0x12645f7876c9de3 0x3bd636a832c9de7 0x2f22749c0d91d25)) (q (w 0x5c43e24bc981b2 0x19d463d8ab482e3 0x36ee6dd81b88f8b 0x112c22483c10639) (w 0xd6c1b18337065e 0x15ac1cd839d08ae 0x29940b4831e9def 0xe242f7844b0ac2))))) (q (q (q (q (w 0x3bdc22b845d0062 0x269a77bc5f90ad6 0x8a46fa4ef98646 0xb743cd4efb8612) (w 0x2f40d880d50f22 0x8ec0b842dd8212 0x6c20b8c2710d26 0xb7616e8efd81b6)) (q (w 0x19c425c8ca11569 0x3c063be87791dff 0x2ac62638ca11561 0x2ac43f587b50c95) (w 0x82447f4f038ce2 0x3c04781879a9e0b 0x3c1e16e8109017a 0xc344cf82c51be9))) (q (q (w 0x3c1c116805f061e 0x201c05b80bf0216 0xb747808f031096 0x3c0c4bd8109017a) (w 0x42405e82dd1e02 0x2ac45688d6c92f7 0x1e6a6b6c2710ce2 0x25ec6b6823b17b2)) (q (w 0x42405e82dd1e02 0x20c46fc8ab092f7 0x42405e8f0112f6 0x329c6b542dd85ba) (w 0x1a2423289750e36 0x357471d81050cfa 0x1174220832315d6 0x2dc05f841f11c2)))) (q (q (q (w 0x104c6a1497b898e 0x17c1008e8c994f 0xc3c12b81b90366 0x2dc05f822d061a) (w 0x2f43c387750f06 0x25ee625897a9adb 0x1e9406a84d508c9 0x2384220854312f6)) (q (w 0x25ee08482dd1ada 0x107c625cc210f4d 0x38ee2db8eea9adb 0x386a52fc34314bd) (w 0xc3c3428257105e 0x20be116805f061a 0x30844448041194d 0x1e4c3d0882e994f))) (q (q (w 0x2dc05f810b194e 0x4141168dba905f 0xfac5b8482f905e 0x350444489a51a8e) (w 0x1e9406a84d51842 0xb744bd8543105e 0x10473d42dd8212 0x2fbc08584fb1a8e)) (q (w 0x35426a88891a82 0xec41da84ee905f 0x25ee59e8e0a89df 0x2cf2653c4c31c0d) (w 0x1b0c3b884cd1de2 0xbdc114864b0cce 0x264c3e682ed05e2 0x1f7443d8309061e)))))) (q (q (q (q (w 0x3542ff86210f9e 0x12e446582b90ce2 0x1e3c08487e10f56 0x3ec1484e7b85ba) (w 0x8b46b9882e81f7 0x1f843e787dd0c56 0x334617a8cd0905f 0x39ec3eb882f0211)) (q (w 0x329a417c2dd0f1e 0xc404f4ca78966 0x110c2324e7b806a 0x30e00280c29d1b) (w 0x3bc64cf80e11585 0x3c06061802704b1 0x5bc0bb8ed70ebd 0x36462228d909e07))) (q (q (w 0x1d9c3af887b062d 0x138c15c87250b46 0x12bc465874d09d2 0x1d442a18cc30972) (w 0x3b8c257c82f0ec6 0x134c1aa48cb905e 0x2a436f846508ce 0x1cc6a8868d088a)) (q (w 0x35cc0d981b9007e 0x3c0c346cced045a 0x150c3b388cb0eb2 0x1d743a886210212) (w 0x2b02084c82f095e 0x10344b544af89de 0x2b0611687a49197 0x2f5a771c035112d)))) (q (q (w 0xff400b4f078476 0x22144004f0987a6 0x1a12785c847110b 0x30616080b90182) (w 0x115a160c23b1261 0x179c6c24f0d8892 0x61c1364d858bca 0x3c3e2f285e708f2)) (w 0x2de612f823f16f1 0xd24788c8890f4d 0x33be6778a389e27 0x27bc40d09ed)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051161),(2,548888),(4,139103052218396),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(35,423386197420032007),(37,1121522214787014809),(42,74357498236005667501695111),(53,26390829408273),(54,40133852315665),(68,626473226154834526316784754833),(76,9076626847213796139143),(89,968373436022988947),(96,262463237855265752723526688774),(97,1033125766064871882756),(98,5598172847292195230233262878195716),(115,16321605477540953080250372),(116,1135030266031128732),(125,4990002658265853808806547474759814),(126,117659959230615),(127,1121500773102297223),(132,1139537711398584407),(145,9224371956933029240979),(152,8389115957),(155,1121523314164293729),(157,8744603462786767626394),(159,66498963705999737239085202),(166,423372451913834515),(175,19949194611137382822494212),(176,9224444015624163000482),(177,1134975279509479447),(178,477438192128548917),(184,2150150837085366486082543669100548),(190,10773348927599370608644),(194,98967590576260),(195,125355869642884),(196,125356406513796),(203,508963389318815791),(205,10847144912193109417993),(209,100067236438150),(210,569512266614744402236087009415),(211,126455515504774),(215,1116958684795863127),(216,4899151894),(224,32038858770779428822024222),(228,2150185509078721687468452836917285),(231,12027736546106405347376),(232,62128782958640),(233,102266259734690),(257,30239925592079),(259,14765629641),(262,1135045107491635356),(265,74357498236005667501949062),(272,3154370577),(282,1450128),(283,15302459539),(290,30239858483222),(296,837769598330101906),(302,29139474219027),(304,1153060609605869629),(307,9445872477062477136025),(319,9298019301845659697308),(322,12819161239),(323,855785096552431766),(327,9076653869361651949718),(340,247725470584791078),(341,441397847418920998),(342,860291444757594268),(346,1108009767241474203),(347,563017031214342189),(352,55529364185141),(360,1026935627428962436),(366,76473081297118850762317849),(370,8412544059460740653206),(371,9445872513899271258321),(372,1135011022027194523),(383,105015642783906),(389,62126568210449),(392,1126035162746568752),(395,34156065573279591563698207),(396,224307217989731),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(404,1459221259950293061),(405,1459208065542299652),(406,1459221259950268420),(416,1026932878649892996),(419,508963389319012425),(421,144296506903556983148246651605430898327556),(425,12027664488512367419398),(426,12027736546106405347334),(427,56631627227183),(438,963883583378350214),(439,1035941177416278150),(440,1035945575865442438),(443,328801810091737124),(464,1044962122311262409),(465,9445859000901500125390),(467,55531578957860),(469,8389484636),(470,8389361709),(471,15053020595190753755202),(473,923326993851793540),(475,932334193106534532),(477,47830836387860),(478,986377388634980484),(479,51682885427231),(480,119860593524899),(522,53332622827537),(526,68725986926609),(533,2271892347914856037619194541916176),(543,70125962606845551457730696),(550,14698602694),(567,122608969900183),(569,122060220711062),(572,14094508165),(576,4516045199375589387113056489969447148821430278),(577,59380540940324),(578,8389361723),(585,1794203),(587,1013430877135978650),(596,262472305979671133941301526556),(599,633901773749012334286785167542),(606,130298906443829),(612,9445872513899338244253),(622,262472306053458110236139733022),(631,123160269340877),(635,114905475432540),(654,16913375373),(656,15436906723),(658,68726255394893),(659,65894390187793823386845316),(684,1153058409375260853),(685,40135395950617),(689,1071984270166769830),(700,123615875086332472095555588),(705,12818718780),(706,1139545960756265150),(707,53332152868895),(708,1012666085185398941849200246788),(715,563005485335814217),(716,68727664844845),(718,13429734148748914294828),(719,110016824881921324759818284),(720,13429788191944442740780),(724,130307430383788),(725,138554371571884),(729,1648379043718479918),(730,1648378493358686254),(735,131407076245678),(742,508966136889860104),(752,1130507972356915350),(774,68726724976693),(777,1153058409308528824),(780,139104932864184),(785,10469474332),(790,4612240016713468903485),(800,138004615635100),(805,9335092956518296076445),(806,7583809596),(811,8523395679379461947524),(812,1157556511042060466),(820,140753462083774),(821,963869838073323654),(828,1751936540138848260),(829,391858252256043033),(830,1769950938648330244),(831,53331616145476),(832,508966138030923824),(833,1751958533056086060),(834,1823994134176776196),(835,56631426293839),(836,1842008532686258180),(837,945855437886111891),(838,42041906248904157464145203317413445653),(839,1193512179262144556),(840,3350793),(841,1491011),(842,3350797),(843,3318031),(845,1459210814321369092),(846,3318037),(847,3350805),(848,59380540940356),(849,30240126828564),(850,222108462825521),(851,59380406067205),(852,905331839077220404),(853,3318043),(854,3350811),(856,3252517),(858,3350821),(859,3252519),(861,1769972931565568044),(862,14352044320389790793794),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,1842030525603495980),(867,12876304794493026664514),(871,1139547059999326328),(872,3350847),(873,119989097627488584571437060),(875,3219781),(876,3252549),(877,3318085),(879,3187015),(881,3252551),(882,3318087),(884,14942340130748496445506),(885,9335169493521430454424),(886,14610298737421724516418),(887,3187055),(888,598083),(889,981902380337037398),(891,53332622827593),(893,168797668150216573936684183442075429158916),(894,3318111),(896,103915929854108),(898,1026900988382969956),(899,47832447107091),(900,900800198816596040),(901,1134987379439861884),(902,80273342496880),(903,277331515939669825596911108140),(904,963850593599782998),(905,3285357),(908,819735405523927094),(910,119687751809980541771923502),(911,1035908187637710950),(913,33551602663459632861003820),(914,981897982155882520),(915,1008886589873487968),(916,810728206269186100),(919,657604719426961424),(922,12080947341),(923,8523233532201361793186),(929,56630687752199),(938,136904097587350),(939,59380406329364),(946,19949194611137382822518790),(955,1031448572636463213),(962,56631426015279),(970,80273342496798),(977,279256165937225778),(982,101166009729078),(983,125908847091913),(985,1031432077814243388),(989,76171551124778208997392574),(993,17614238560735380151424580822768017425),(994,139104932913377),(1000,47832447229983),(1007,508950742452011053),(1011,609136020754357694537387278470),(1012,9187527987482803634230),(1019,110620845065367270690504742),(1024,55529901097013),(1026,1139534414273069190),(1028,138548934582325),(1030,2150098844208105591415719610859524),(1032,262463237818372264577114210310),(1034,1076477972109123735),(1035,936859236700397701),(1037,1117012568181407864),(1039,1116972980930379896),(1041,7268841412844082880644),(1047,9335092931777203462169),(1055,10847144912192438075398),(1062,47834259030023),(1068,68726724984891),(1072,10847144912193042309126),(1077,60480388161616),(1079,9150409303414520447096),(1081,56630687752223),(1085,4026982431),(1086,463922444504809545),(1087,463924093772251215),(1088,76473782579684608089497653),(1089,779213455983091866),(1090,120953057542197),(1091,108313439240333),(1092,436896997308620825),(1093,118211594543302),(1094,463909248217432086),(1095,463922444504735766),(1096,9335097462319832539309),(1097,1071984270166614182),(1098,140753462083795),(1099,8117549265122436989068),(1100,51682885394454),(1101,140754468831452),(1102,34088551882774),(1103,391847256133115935),(1104,122060220809366),(1105,30240126844959),(1106,1108007568822427798),(1107,16845971589),(1108,10773348927598967717892),(1109,30240126771225),(1110,139104932954332),(1111,8707854093673298853940),(1112,60480052568134),(1113,16711950520),(1114,262472003637517751443241058334),(1115,140754468700348),(1116,1121531562716209305),(1117,1139534415548293293),(1118,16980582632),(1119,139104932913353),(1120,8264699857353216622664),(1121,8596867351469420511256),(1122,1040449724912705683),(1123,139102315454665),(1124,140754468831420),(1125,14026678380),(1126,76473782309401008938811440),(1127,262470492037476332793191841836),(1128,140754200223928),(1129,103366442524819),(1130,7933005284632488460420),(1131,1802455),(1132,855785096552530070),(1133,47832447205407),(1134,140754468380829),(1135,1564720),(1136,16980263069),(1137,136901815623861),(1138,103366442541237),(1139,1044947826982305928),(1140,13758963869),(1141,1139511323186667673),(1142,8412399913481976782872),(1143,990899682778980516),(1144,139104932921528),(1145,725163659088871452),(1146,1819516378978697269),(1147,1013396238090027144),(1148,950360688727212182),(1149,702609372504858647),(1150,16980385980),(1151,130299712094256),(1152,75264709141079201391853767),(1153,689133764974657566),(1154,968375087236669593),(1155,62129655382033),(1156,105007051849766),(1157,32989040254996),(1158,55529364168724),(1159,1720525),(1160,7896107245601340833817),(1161,55528894210068),(1162,123151745253431),(1163,9076816019291618558130),(1164,562980193548083225),(1165,14027432132),(1166,905311496300576913),(1167,925758),(1168,1450044),(1169,8117490733720645378193),(1170,15369650309),(1171,1121498015665127448),(1172,135254830145686),(1173,1761476),(1174,32989040214047),(1175,34088551882790),(1176,55529364168754),(1177,7583735837),(1178,62128917299273),(1179,7583793169),(1180,1044961022799585444),(1181,68725651243059),(1182,1605779),(1183,5608247095405817937944),(1184,9224480044422792798398),(1185,83567112019992),(1186,277332120402534598015944507438),(1187,11073355814),(1188,109958679175190),(1189,9187586561771253956760),(1190,14094467165),(1191,8389001245),(1192,1153060609338491102),(1193,109961364504585),(1194,56631627014151),(1195,56631627276341),(1196,9298203974172413624516),(1197,1139514621721690274),(1198,55528894365734),(1199,9298203974172413624453),(1200,563012082606932016),(1201,508960089106333764),(1202,32989040255012),(1203,67627213692964),(1204,136901480063140),(1205,7584186448),(1206,2292174759331785761493246332403720),(1207,9224412492627606724791),(1208,8560329705973257527462),(1209,1026920778988101686),(1210,62128917282889),(1211,140754200363239),(1212,123710025072775),(1213,2150098845114873734087541073813510),(1214,138000387637410),(1215,8389042224),(1216,7583612936),(1217,60480052420678),(1218,508960089106333704),(1219,508960089106333721),(1220,43985364631577),(1221,896278454763855897),(1222,900767759061950487),(1223,30240126844950),(1224,68727664943149),(1225,47830836387848),(1226,47833655009305),(1227,900818887359496217),(1228,8389533749),(1229,10133643272),(1230,14026547292),(1231,1787965337157812228),(1232,8412679136658873753686),(1233,1026930674592751688),(1234,1677901841),(1235,40136872591385),(1236,563017029805252677),(1237,1121499673590669476),(1238,8449437548707872874653),(1239,53332488560657),(1240,4612194984565687418948),(1241,851279847053607069),(1242,563012082607030325),(1243,1157562008733712484),(1244,141303955292272),(1245,62129185398822),(1246,563000534983155732),(1247,101167217918125),(1248,8117414157133615865989),(1249,463904850170863641),(1250,4827785482278566801817604606115927),(1251,14966071388),(1252,30238247550983),(1253,47832447107103),(1254,9445872511700381974702),(1255,105007051751446),(1256,61578489831432),(1257,29138735923205),(1258,62870046267194771252543621),(1259,1134975282328625239),(1260,61578490224665),(1261,109958679683097),(1262,563017031214735452),(1263,1121531562716225717),(1264,562979093835128857),(1265,391851654179504150),(1266,391851654179504153),(1267,1044961022799282309),(1268,4612100382582011830297),(1269,47833453846550),(1270,563003283292266521),(1271,10134036505),(1272,29139004497928),(1273,15369732229),(1274,1134975281657356313),(1275,1135017065582354457),(1276,123151745278007),(1277,925756),(1278,4899151892),(1279,1564732),(1280,1126035162746568764),(1281,1126035161940942995),(1282,6641264763532747374617),(1283,810701265616691252),(1284,98960073482292),(1285,810701265415249972),(1286,423386197419933718),(1287,495452589698629654),(1288,7674552683927042113669),(1289,16979828883),(1290,3691380767),(1291,62126098210833),(1292,5839020054),(1293,491537),(1294,1121523316177813670),(1295,423386198426705951),(1296,117657945956485),(1297,1076487317018214562),(1298,9076811512392852299974),(1299,118210789040275),(1300,135254360244374),(1301,109960826658825),(1302,14905446623357811671084),(1303,60480052568102),(1304,14765711556),(1305,1121531562515046584),(1306,9076694401758298259591),(1307,8117414164280978440349),(1308,463922444504735782),(1309,1044962122512392367),(1310,136904701452472),(1311,69521019982603230599364742),(1312,60480052314167),(1313,6789217068524942598277),(1314,67627347927110),(1315,68727060865104),(1316,905324690909896837),(1317,563017031214735420),(1318,576949881706115761722038304918),(1319,9076626847213795205143),(1320,14093983877),(1321,1605725),(1322,14765072517),(1323,136904701681848),(1324,508946894630821896),(1325,62127306473489),(1326,8523251547150365376687),(1327,116011832107030),(1328,88255274414896243519307780),(1329,1130524459527847972),(1330,9076843046387410083975),(1331,8781690634858913120422),(1332,123709488152726),(1333,8449626707038779580580),(1334,43985364615185),(1335,8523224525002509566087),(1336,463918595878494230),(1337,100063075033111),(1338,495452589698654246),(1339,1135011021691650204),(1340,1031425481885761669),(1341,1153058960070008895),(1342,9076874545743393079471),(1343,29140413743109),(1344,9076626847213997645974),(1345,123709488251030),(1346,117659959222405),(1347,1126035161672564847),(1348,1179697),(1349,9482639885311252045960),(1350,508966136420106257),(1351,6789226077374270161046),(1352,8117414159882596360325),(1353,56631627399206),(1354,463926292795432998),(1355,77380587359119061139497122),(1356,6494006103054195196039),(1357,16980386002),(1358,1135007172124975158),(1359,1135033560404377661),(1360,1135017067729715261),(1361,1135007169977704471),(1362,15302172813),(1363,140754200363223),(1364,136904768676024),(1365,68725987065885),(1366,140754468700333),(1367,9445872513899271258316),(1368,140754468544669),(1369,140754468765916),(1370,140754468765921),(1371,138001058799772),(1372,6789226075725002719382),(1373,3557163037),(1374,563012082606874641),(1375,8486403092793753395252),(1376,401438),(1377,119989355976491107170304004),(1378,122407650373614628820762655),(1379,7583809553),(1380,574464933503090080909326614660),(1381,98966516506685),(1382,950367834143244420),(1383,120957151789188),(1384,109963377180735),(1385,139103523578066),(1386,108309143920738),(1387,68723167977501),(1388,6752319063033396625460),(1389,30240126787613),(1390,62124823093265),(1391,1116958683184947225),(1392,14765670469),(1393,563012082606768181),(1394,1548336),(1395,62129319985199),(1396,563009333827960868),(1397,508960089106317320),(1398,62128917282893),(1399,887310291930628229),(1400,130307430383781),(1401,262474420603587145679784525828),(1402,1153060609338237118),(1403,131407545245744),(1404,130307430064260),(1405,11208532016),(1406,77682819007702244307738788),(1407,14647012062339038109700),(1408,123314603042287727034376258),(1409,117653515984944),(1410,15944596389893),(1411,8486511180285865664608),(1412,53332488708127),(1413,139104932700348),(1414,43985364615193),(1415,283757016315535368),(1416,1153058960070008927),(1417,990910120421015577),(1418,7584178224),(1419,563012082607030308),(1420,212945636025492529259076435972),(1421,450607),(1422,1819515279198765102),(1423,307042076661112988414421516332),(1424,34088551653395),(1425,9150589481488167305336),(1426,8389492795),(1427,9194307620),(1428,307041168527758110209454997532),(1429,7674777890300112208007),(1430,7181475876),(1431,56631426072631),(1432,14966071376),(1433,68726255132717),(1434,16980304029),(1435,56631627399223),(1436,846776247693738022),(1437,118211594543305),(1438,14942159953224739758086),(1439,4169419068205819101192),(1440,508960089106317337),(1441,47832447205383),(1442,8389091383),(1443,563009333827764284),(1444,508966137896763471),(1445,1720413),(1446,1116996073828941976),(1447,563012082607079492),(1448,138553766846531),(1449,16912310332),(1450,1010196855527141268650463993922),(1451,68725651243067),(1452,7449477167),(1453,68916889231292180689322141),(1454,436892599463755784),(1455,1648378493358686256),(1456,1126030763626258622),(1457,1761373),(1458,19949194611138482535448580),(1459,37480722203630075017445425),(1460,307042983687519092713074475057),(1461,108312969494662),(1462,56631627538439),(1463,2271892346101135253292025345753104),(1464,33853243727977340482420752),(1465,8389091359),(1466,127008492937417),(1467,1026940575633997924),(1468,188188649182051792399852929030),(1469,3691192327),(1470,34088551833622),(1471,55528558632965),(1472,2550308869),(1473,109406306467848),(1474,30239120154649),(1475,11207573512),(1476,11073355784),(1477,968389382095954055),(1478,56631627382820),(1479,1139532215585308700),(1480,125358420066436),(1481,1787970838340345860),(1482,1008921229187940551),(1483,1108013616337707209),(1484,59380406452269),(1485,14831853662),(1486,115461875048542),(1487,8412697195593711812805),(1488,1026940575902449864),(1489,140754199961781),(1490,109963377180720),(1491,125351036969015),(1492,139104932954300),(1493,13422362679),(1494,53332622778385),(1495,9076798001593969074199),(1496,8389533725),(1497,1548401),(1498,1139547607204798626),(1499,6789217068525882196125),(1500,119860593524848),(1501,14362001463),(1502,10469490716),(1503,62129319632932),(1504,7583752223),(1505,14430052485),(1506,8389115933),(1507,100063947178013),(1508,47833654960135),(1509,56631627333679),(1510,68726725247067),(1511,8389001261),(1512,8560226109437932347527),(1513,68726725271643),(1514,136347495424055),(1515,30239925461014),(1516,30239925461017),(1517,56628540227631),(1518,144296838723706290810476723457673614475268),(1519,56631426162767),(1520,53331683303455),(1521,8449626711987856973988),(1522,68725651431484),(1523,1121527164670107874),(1524,68727664902197),(1525,1076486768202145926),(1526,1076488417469587590),(1527,53332488675359),(1528,110514140446885),(1529,1139547610023387289),(1530,563012083211083824),(1531,9445872507299181199522),(1532,141302345269409),(1533,122601385640006),(1534,16980385988),(1535,633901773896644844117984641221),(1536,846777897163423897),(1537,6789217058628868055173),(1538,633900867054688160109261545606),(1539,9076622340864584368176),(1540,9076798001593969991833),(1541,828750302635237509),(1542,63778253305456582278062212),(1543,62128917282833),(1544,1035950523265114246),(1545,9187514494832574906515),(1546,128106326491301),(1547,101165808427143),(1548,1026921882258391172),(1549,436899747228942367),(1550,1153058409375654072),(1551,9187550532977523703905),(1552,53332153073695),(1553,1121526065091354820),(1554,76473745677187069708615881),(1555,9187519006128649724039),(1556,1121527164602982497),(1557,17614177713508382658974751463701684228),(1558,563012082741321796),(1559,139104932839614),(1560,1153058406154018969),(1561,125908847050953),(1562,118210789040263),(1563,68725987041367),(1564,563012082338472009),(1565,122060220588185),(1566,9224480049372071608498),(1567,68727060865077),(1568,887312493034512518),(1569,29139004497942),(1570,122610245058756),(1571,1153052361591742654),(1572,14765596805),(1573,1116958684795822160),(1574,8560329696078257004680),(1575,140754468610253),(1576,56631627382837),(1577,4899495944),(1578,1040449725517054102),(1579,8560320690527531335812),(1580,1031434826593312828),(1581,9076838540037729075366),(1582,15369650377),(1583,1139548160517439645),(1584,1108003719927685270),(1585,16980582584),(1586,16980304077),(1587,140754200355017),(1588,62129789542417),(1589,68723033915428),(1590,101717040627765),(1591,68726255181877),(1592,127008023134415),(1593,136903627759766),(1594,507921),(1595,56628540252191),(1596,131398552535110),(1597,140754200355045),(1598,15101173956),(1599,16712007905),(1600,7932955736241568268438),(1601,135254830145734),(1602,1108007568553951367),(1603,130307430326444),(1604,136904097587335),(1605,8744788127965018103940),(1606,925803),(1607,6308945987),(1608,77380587629359780612243667),(1609,9445859002550767567054),(1610,262474118076966323544475885574),(1611,1157564205609975989),(1612,139102650998985),(1613,138003609215111),(1614,9224493560170953719986),(1615,15101214877),(1616,15369732297),(1617,1802387),(1618,127008023060630),(1619,1139532215585505332),(1620,15369576595),(1621,16980410593),(1622,8523251547150365376678),(1623,138554371571901),(1624,1108007568822427783),(1625,1153058408234393753),(1626,7584202832),(1627,1071984270166999238),(1628,136904768413849),(1629,9187523502030621933720),(1630,15369691337),(1631,1121523862712123545),(1632,4161183773),(1633,16980476129),(1634,8707908163813707776172),(1635,8707908163813707849908),(1636,4612235519709502054470),(1637,99516138307731),(1638,1013429776953188487),(1639,423386197889835030),(1640,423386197419876377),(1641,77380587633858430155210914),(1642,9335047858390890127381),(1643,1008928926910300366),(1644,563000534513369133),(1645,12027736547755672788998),(1646,136904298651829),(1647,508960090045882399),(1648,60451899299897103981346840),(1649,1677885457),(1650,116010826244260),(1651,1044961021792952484),(1652,1139548159443050557),(1653,1139548152262303824),(1654,1139548152262303761),(1655,77380033961255912816058406),(1656,9261373532570748764310),(1657,1153058410314768537),(1658,8389533741),(1659,68725986951197),(1660,4990064567963310287404148496711814),(1661,609136625549358436973267959942),(1662,131399223705680),(1663,8560320698774741164228),(1664,463922444504588313),(1665,1153045214430617760),(1666,2515281262251981717995589676318748),(1667,14966988897),(1668,16980386007),(1669,490936345016475656),(1670,262470492037476336092465086468),(1671,56627264954375),(1672,1139545961628704990),(1673,463926292795433015),(1674,47833453633555),(1675,463918595274121235),(1676,1049450876786745509),(1677,495452590436966473),(1678,495452590638293065),(1679,8116990778631300653126),(1680,391843405828882440),(1681,1139534964633034930),(1682,423386199231766547),(1683,1648378493358686247),(1684,74357498236005667501957255),(1685,463918595744276548),(1686,3800466176181677580310),(1687,4612194980717128024093),(1688,563012082741321764),(1689,563012082606768164),(1690,563012082606833700),(1691,79171347423262),(1692,69823804902881143901438114),(1693,110016824881920224040419396),(1694,139104932970718),(1695,2515298598550835422096582739853378),(1696,50033617788953),(1697,30830486416546749686530052),(1698,15235514564),(1699,6510329933),(1700,17614238560735380151456110419145769004),(1701,262463237744553761983627837444),(1702,9187550532426693943479),(1703,1026938368556441637),(1704,21761550277852453192908804),(1705,1319590975911280644),(1706,508967237542551600),(1707,1008926177124515936),(1708,18777495598732707600222072009180463110),(1709,222108462841911),(1710,436896997912944708),(1711,495452587550883862),(1712,122060220588179),(1713,55528894382100),(1714,1067474069577007261),(1715,119687567288493311217205314),(1716,1031424932129742981),(1717,13503525628093758308430),(1718,9150125554644139302985),(1719,423386199231815705),(1720,55528894365704),(1721,3221397509),(1722,262474119257666047147497807878),(1723,56629010030645),(1724,56628540211208),(1725,123315045795675641727402050),(1726,1121522215726686392),(1727,9187514498681872695496),(1728,309519165997544756919495245870),(1729,56628540252182),(1730,1112514465776468149),(1731,9297992278594801811480),(1732,68727060545581),(1733,1153058959534121150),(1734,144296838723706290810587421937615168020501),(1735,1062975421308764293),(1736,51682885427219),(1737,1013398437112299536),(1738,1013431975908999325),(1739,100617461989529),(1740,1026921332502372484),(1741,1062975421309026341),(1742,262470492037476332793527459884),(1743,14429200478),(1744,55531914371117),(1745,68723637919792),(1746,262474420603564631530274086916),(1747,2535563670948496279326199804018734),(1748,463922444504735799),(1749,508966136890122311),(1750,40135395934233),(1751,262474420603600661427072966674),(1752,62129655373895),(1753,33854018603818425759678508),(1754,1035941177416278183),(1755,279808000370424893023302664236),(1756,16712007864),(1757,29140279533576),(1758,1126035162745528368),(1759,1153058410314784921),(1760,140754199961753),(1761,59380540940341),(1762,563012082741321781),(1763,761925),(1764,563003286044237904),(1765,4169428084752130842649),(1766,68723436593188),(1767,83019436843090),(1768,53331481927688),(1769,495455339551694897),(1770,14942159951025380933638),(1771,8302034753246343725201),(1772,2150098843603716468584701136879620),(1773,3557138452),(1774,14647106653327127003140),(1775,855784546461073558),(1776,15089828501747556081668),(1777,76171551124786456274141374),(1778,119989097659022580941733892),(1779,2292174755704676234238832587186220),(1780,743162665576996924),(1781,563017031214809165),(1782,52232104517700),(1783,887310292400414853),(1784,61579161469015),(1785,13429788191944442880044),(1786,1783483730783207455),(1787,68726725247027),(1788,141304223629408),(1789,8707894651363544957069),(1790,1107989974287311011),(1791,47833655312391),(1792,76167972019532010070442038),(1793,5608319158497749573656),(1794,98530332314965985953374214),(1795,981897982156111924),(1796,8264988121267895533622),(1797,1819512527802261548),(1798,76473782489603824013279389),(1799,981897982156128310),(1800,1135026966690889852),(1801,9298172442926567202940),(1802,9335079442970500661405),(1803,68726725247029),(1804,67623992074276),(1805,1819512527668027438),(1806,12349513891),(1807,140752388079727),(1808,725163654659670032),(1809,8389115963),(1810,1139534412461129885),(1811,391842306719981593),(1812,68010194866584508416868499),(1813,9445859000900963131591),(1814,77380587615846232481251518),(1815,1819512527667970077),(1816,77380587633858429484122274),(1817,71637415024765417651994760),(1818,508963388110798895),(1819,7583752239),(1820,6678523091085048430749),(1821,1076487319904272581),(1822,62129319632904),(1823,418877101442646084),(1824,1116958684795887703),(1825,9150616485492067344504),(1826,7047484998006234005660),(1827,139104932823228),(1828,9150598490336890331256),(1829,47832447000596),(1830,896268008732377110),(1831,144296839352540226358780054595468219531268),(1832,76170886956420411942076580),(1833,9298203974172413362340),(1834,1139547610224754860),(1835,463924093772226582),(1836,62129655373872),(1837,61578489831447),(1838,1139537714419056847),(1839,1117016417612955768),(1840,815249950523097250),(1841,136901546606688),(1842,981896882443313287),(1843,109407715909714),(1844,70126184003803232857030790),(1845,609126650177158998776142250116),(1846,7674777890300112265352),(1847,262463237929012188374643032068),(1848,74355727132375418844422291),(1849,7379521872338403491912),(1850,262474421489161483201370275844),(1851,270245116042616837),(1852,1153058410315161801),(1853,7674732831760427630725),(1854,103915929772164),(1855,1116958684124225559),(1856,981897982156275784),(1857,98967590576263),(1858,8707908163813707776177),(1859,1116958684124471349),(1860,1153058401321140248),(1861,454917440850173957),(1862,51683154124822),(1863,61579161493591),(1864,98960274808884),(1865,5838675975),(1866,508967235931922441),(1867,9445746396615687774361),(1868,88859811120689798562496517),(1869,32040297639329678275895302),(1870,32988906012717),(1871,1153048513099751631),(1872,40135395950599),(1873,8302034753246343667857),(1874,139100570427549),(1875,1139547607204798576),(1876,1139547610426384585),(1877,828748653367795848),(1878,70125372315538792245166215),(1879,8560226109437932413063),(1880,508967235126427693),(1881,126451353837607),(1882,720660063086321797),(1883,136904701681871),(1884,1842034377115516977),(1885,436900845800972297),(1886,139103590686921),(1887,131399223476272),(1888,47830433693715),(1889,1076422439858675760),(1890,131399223615561),(1891,9187519006122944766025),(1892,121503551856727),(1893,1139547611433074913),(1894,1026875697132200023),(1895,391843407708020761),(1896,1819512527668027441),(1897,1107986675685154966),(1898,14942159966419684573190),(1899,127008962584740),(1900,1139536614974398628),(1901,810695765172363287),(1902,139103322210365),(1903,10201038872),(1904,74355837812836562566922390),(1905,66498963746517840032841861),(1906,9445854489055131861064),(1907,116004785676310),(1908,2416058376),(1909,125908712800453),(1910,1116958684124618777),(1911,1117002666804437017),(1912,982952804159415149939734495236),(1913,995381286066118684),(1914,1747451636101980164),(1915,1121523315573915849),(1916,108306794856473),(1917,14610330271414000951327),(1918,47833655205913),(1919,16980385993),(1920,148568824826156048180530266118),(1921,8523301069145355100184),(1922,1067415238322028591),(1923,30240126787606),(1924,1076480171736342663),(1925,8412724224880808525877),(1926,1802459),(1927,9113718503641095512236),(1928,9150125545847375052825),(1929,74957828498608792896348185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a78ac5d908c5 0x161c3d34f1782de 0x11242fa4f198ff6 0x5ac0b683c11e37) (w 0x3c7e4ca87ea9e3b 0x1d32790c2c70ee5 0xc0a791c0e301b6 0x3952181c1c3038e)) (q (w 0x62c54a42ad855a 0x3c7c3c84e558512 0x370c13089309e3f 0x179422b42618476) (w 0x9e42ee8a709e4b 0xa646184f278326 0x3ca606d8f269863 0x273e0c989cf185d))) (q (q (w 0x1f5c4238dc31091 0x3cb6713879a9e57 0x20ca797c7d10f35 0x21cc3cd4f31932a) (w 0x1df279ac8491e67 0x293c54a4f2d9e5a 0x355a527c34908d2 0x279279bc4b30986)) (q (w 0x12e47864f398326 0xff444a84569e77 0x1e9279ec4e90a1e 0xda42b24f3f9c4e) (w 0x143a2ddc5bb033e 0x3cf45dc4f41885a 0x143a79ec4b91e76 0xc0c1564f438866)))) (q (q (q (w 0x2bd46798dc1055b 0x36c0854f458bee 0x1f5c5da87ef1e8f 0x1df43dc807113e2) (w 0x254c0dc4f49898e 0x324454d49539512 0xf0418f4c918972 0x39762748e5c9e97)) (q (w 0xa4352884d0d09 0x97c2ee823d047e 0x5dc59689311002 0x2cb61638abb047b) (w 0xb27a6c6e90d49 0x3d3e0bc832700d2 0x13f27a8ce2f1ab5 0x3d5620b8f538946))) (q (q (w 0x3d427abc21d0619 0x1bc7744b1b9636 0xe0c5b381b89dd3 0x1a140bc80690a62) (w 0xc9637483251bfe 0x115c08b844b1819 0x31246cc4b679892 0x3d6e28d86869eb3)) (q (w 0x375659e8ec11ba9 0x66e0dc819b0365 0xe527aec5bd0cd1 0x231c04084411cce) (w 0x216c11e87e0918f 0xc3c11ec22d1032 0x364420783249ccf 0x231c3fc88311ab6))))) (q (q (q (q (w 0x2a24206862b04ce 0x216c3e388691032 0x2742133c30f045a 0x1d9c0ad80a500ba) (w 0x2abc1f283dd04ce 0x1e1c310889b093a 0x13ec206822d1512 0x2374187821b09f2)) (q (w 0x2b02133c2b91cce 0xae4187826709aa 0x2ee47ae895a84cf 0x1334116823d0f8e) (w 0xc3c18484f905da 0x126425984c30572 0x3b24327426784ce 0x126445b43258c42))) (q (q (w 0x8242e548b789f2 0x2b0658f88cf118f 0x13344648af70cd1 0x8b418682ed116e) (w 0x99e1338325116f 0x8ca733cd910185 0x11046e7423383ce 0x11c76a82589b9f)) (q (w 0x3b267058d910476 0x233c2078c331061 0x1e9423e844905e2 0x3b243fc86031c5a) (w 0xc2427d8d4705da 0x117c187821d044a 0x1e92716c8691032 0x127420788cf05e2)))) (q (q (q (w 0x89427c84fb1a8e 0x7e4418830f0612 0x23744ad8ca10f0e 0xae41338e2d0fc2) (w 0x2e6c3e388691032 0x64c6af42679d1e 0x99e5d9826691bb 0x8240e04325864a)) (q (w 0xc9413388b69abf 0x99c5d9884e84cf 0x1df4499884e864b 0x188432784c7116f) (w 0x9b2716c267064a 0xc341768af50bce 0x213c2d481f1045a 0x193c79b88c907c2))) (q (q (w 0x99c3eb83250c42 0x1ac4011817c8b53 0x64c6bc86bf0366 0x237c6c545e78b62) (w 0xb2c15e85e71092 0x16b45fb87ef122a 0x18843dc884b0b96 0x16a429185a5045a)) (q (w 0x23242c5884f1c5a 0x188432784c70efa 0x382a133c267064a 0xc9618783090452) (w 0xae47178f050ca1 0x179e187830d0b53 0xae4374841b1199 0x3d4a2f3c30f0bce)))))) (q (q (q (q (q (w 0x131c70a48c98836 0x2b0c06e8ef0922b 0x38b66cc801f1587 0x2d9a363c6c70955) (w 0x20025b3c4571b9e 0x2de60bb893116f2 0x383208ac0750229 0x8fc0614dcf898e)) (q (w 0x3b260328de09c1b 0x15e66478d910af1 0x1a242bc8899008d 0x1bea2bccd91191e) (w 0x3784083810b00be 0x22660328b048df7 0x22c2582c06513a5 0x13e276ac5af069e))) (q (q (w 0x3d3a778cc8f0d8e 0x356c2bc812d025e 0x110422b412f89f2 0x1e922bcc3eb08c6) (w 0x1f8409787f91c5a 0xebc37686e9165a 0x40c00284f9093a 0x3d42097cd4710d2)) (q (w 0x3d6463a87f905e6 0x1ba4097883116e2 0x127424c84fb1a8e 0x2cb43f0886909f2) (w 0x13ec2bc8103000a 0x233a097c4f90932 0xc3431086511e0a 0x104c15c82cb057a)))) (q (q (q (w 0x4bc4fd822d191a 0x13e427d8499093a 0x4be08180051a8e 0x20c40bb83771001) (w 0x2d9c15c87e1047a 0x1e1c3e38dcf122a 0x2d9c3bc423d8c42 0x1e3c70a83778ede)) (q (w 0x245664688688af3 0x1b1424087170b3d 0x1f8415d8e1b058a 0x884475830f175a) (w 0x1e945398a890e8a 0x119411e804502a2 0x18ac682844308c6 0x13ec48a8103000a))) (q (q (w 0x8f66f88787098e 0x5dc3ab85450d19 0x167e11685cb1376 0x2c721bbcdcf06ed) (w 0x2ca40b984830902 0x162c2e582090b3e 0x118c2328651008a 0xc3422182b9054a)) (q (w 0x18ac24c8d0513f6 0x167e20f822d000a 0xfc5bc82b906ed 0x8b44dd81770372) (w 0x388400486210af2 0x107c212859f17de 0x24543108103047a 0x8f66a3812f09f6))))) (q (q (q (q (w 0x118c3c3844111c1 0x8f427d83eb0826 0x33ac3d2412f825e 0x484062423d8c42) (w 0x5e40398085000e 0x38bc10081b3036e 0x1a7c34a82cb057a 0xc3437486ad0d22)) (q (w 0x109420d8b0113f6 0x13cc3d2822d083e 0x145968915047a 0x135426784d30206) (w 0x1b1c27e4085825e 0x134c08180050c56 0x4bc0428915099e 0x4862c7896a818b))) (q (q (w 0x4bc26a80c50f4a 0x26ec1008e1a818b 0x3c3c54385ca847b 0x7542c887710ef2) (w 0xbb411e82d71b9e 0xc3471082b9054a 0x8b420f842513f6 0x1af437486c90f4a)) (q (w 0x133408180050c56 0x245426a84cf09a6 0x4bc06280850c42 0x21420d87a4810b) (w 0x21609784d5018a 0x34ea062c6fb075d 0x378436e87170d36 0xfac207846308d2)))) (q (q (q (w 0x42c0388428825f 0x1bd46f084fd134a 0x31635e83af018a 0x323c3b38899025e) (w 0x1ba42d4412f9a8e 0x8b420989fb061a 0x13ec24c849d025e 0x18ac6478d4709f2)) (q (w 0x2264062412f922a 0x119a1bbc8190ece 0x15e66f08689088a 0x5e40e7874d00be) (w 0x8240d981b7145e 0xebc46786e30402 0x135426784d31ace 0x107c15e82cb061a))) (q (q (w 0x8b44fd82b9119a 0x18ac1bb87930c42 0x135426784d3122a 0x1e921bbc621025e) (w 0x4bc26a83771192 0x1a9a097c0850c42 0x1945bf810d16d2 0xf1429840c5818a)) (q (w 0x1e921bbc4fd0792 0x1d9c77885a99a82 0x245409780850c56 0x350c34d86a08d1b) (w 0x162c02280cf0dba 0x194423184651bc2 0x167c15c844316fe 0x24d44fd84990d8e))))))) (q (q (q (q (q (q (w 0x323c31584f909f6 0x2454097868d045a 0x22243d2459f8c42 0x1d9c27d868d87d6) (w 0x1a4420984fa8d23 0x48620d81208d23 0x2143488d470b3d 0x206406287668b3f)) (q (w 0x16445cc40c5922a 0x1b2411e869b05ae 0x359c35e86e90db2 0x107c15284cf09a6) (w 0xc3427e874d16fe 0x1e4c363822d13f6 0x134c26a8085018a 0x167c267812f122a))) (q (q (w 0x1bac3f040c58c56 0xdda11ec16f02ee 0x4843c3823d074e 0x182c042812f018a) (w 0xb2c112830e810b 0x126424e85e6818b 0x13e42678ac08243 0xaf446684130242)) (q (w 0x27ec18682b90596 0x188440588570c56 0x486042885b045a 0x1e72097c1511b9d) (w 0x18ac27c86c71a82 0x1d7c766880b10ae 0xae44668413025e 0x33b439f822d13f6)))) (q (q (q (w 0x4843bf862110b6 0x30843ce4121810a 0x21442d81210836 0xdf4034832c810b) (w 0x4be20f89850243 0x35ac2da81bb163d 0x1b5438d812f0692 0x34fc2be86bd0d82)) (q (w 0x15a41ce412f883e 0x4be378812e847b 0x2d402f85891a85 0x378423381070216) (w 0x2c9c1cb43779132 0xcd476b856902de 0x150428f85748b23 0xc8c2c5816f0a7e))) (q (q (w 0x1bc53685d10372 0x14fa2cfc373045e 0x63c2d945e78bde 0xd2451c85d90a8e) (w 0x365c3f0469190fa 0x1a4441f816f02ea 0x1c84561800100d2 0x21a437486ed0d72)) (q (w 0x135408180050ff2 0x308449a849d081e 0x3d5426a858717de 0x1a5649a87a48d23) (w 0x148c315812f0f49 0x133c2698f55010a 0x874717412f8d2a 0x4be348812e8d2b))))) (q (q (q (q (w 0x1a46267849d09f1 0x1b1434dcb1f118d 0x104c18682cb057a 0x13ec11689fb1602) (w 0x18ac41886ad9a8e 0x1e5a360c82d0d22 0x4bc36086c989aa 0x40c00280850a46)) (q (w 0x1cbc212870c825f 0xd0c1ca808100f2 0x3124619844108c6 0x13e427d8499081a) (w 0x3a3c360cca9066a 0x38ba37ac085025e 0x1ba418682cb0d36 0x232448a822d13f6))) (q (q (w 0x4bc36084d30dea 0x214291862b0d22 0x16a097c103000a 0x2ee403a80950342) (w 0x225c043808b0e1a 0x3240a88a731406 0xd0c431851f0bfe 0x110c231887d08ca)) (q (w 0x103c682874508fa 0x13e427d8d470842 0x188408180050c56 0x1e1c26388691062) (w 0x16e09780851d1e 0x1a142a281750365 0x23ac3e98e1b0902 0x40c00280dd15a2)))) (q (q (q (w 0x1e5c1048045105a 0x1194231858b0b96 0xc3415c844318be 0x1de411689fb1a0a) (w 0x351c49a8413105a 0x1431584f909f6 0x16c310812f0206 0x11f61e7896a8117)) (q (w 0x11f4363857d1a7d 0x14315841f09fa 0x133c26a87970206 0x148c02d808b09a6) (w 0x328202dc12f010a 0x16c36084d50012 0x30aa004c085025e 0x21a43b3840f1132))) (q (q (w 0x13ec3488c8f1062 0x39d46a1405b9a8e 0x264c05a83eb0082 0x1e9434883bb1112) (w 0x13ec43487671132 0x2402d83731a8e 0x2454356405b9d1e 0x22e348862b191e)) (q (w 0xb2c15e87931581 0x245411689fb061a 0x232404584d309aa 0x148c315869100b6) (w 0x16a4682405b810a 0x18ac43487670d1a 0x323c6a3805b0012 0x1ca045c4fb09f2)))))) (q (q (q (q (q (w 0x6cc01181dd0d1e 0x16443b08545036e 0xb2039c3430eb2 0x7840ee80651ae6) (w 0x1b5c35d867d0652 0x33c06d82fd0d9a 0x172c10480731a82 0x1194231858b008a)) (q (w 0xae415284430ca2 0x32344fd830d1a0a 0x10942098621045a 0x1264206808b126a) (w 0x13e427d8d47191e 0x2404285230c56 0x64c693400980b6 0x1c8417e81b30b96))) (q (q (w 0x6ec0ee81e30da2 0xa945608b010dd2 0x188446687930836 0x32344fd830d0572) (w 0x133c26a8e8f045a 0x148c315800909a6 0x3c044854009810a 0x1162c387a4805b)) (q (w 0x1ba41928e371c5d 0x1ce06f86d280b7 0x2162bd857d10d5 0xe02045ce2f0649) (w 0x10bc62641218242 0x2fc05b8688825f 0xb611d802c8377 0x14ac0b7832311dd)))) (q (q (q (w 0x146c328858b0906 0xbf6084876083c3 0x432192c011063d 0x344c3af43299cee) (w 0x11f63ac87530ec2 0x2fc2240c349134d 0xa4c1358c97137e 0x5bc531452b848e)) (q (w 0x146c3058b4d03c2 0x16461a48ef883c3 0x21f22d4c9930f1d 0x10646db844309b2) (w 0x19442c5896b0b96 0xc3c15c82bb058a 0x1884403879b045a 0x19f60048849109e))) (q (q (w 0x1a362638abb0ef9 0x24427822d0cfa 0x1c44c9879a8cfb 0x209c33e87d68d1f) (w 0x36f443e467d8012 0x91c3018d230882 0x344c68e87ef0b5a 0x18844248521108e)) (q (w 0x3ccc5728e088d37 0x1ab611680090eba 0x5bc22e86430a81 0x1c424081b90646) (w 0x8b433e869b0d5a 0x2124133884f104e 0x150630585750012 0xc3a33ec0b71b5d))))) (q (q (q (q (w 0x150234dc22d1dba 0x168c79e46ad956a 0x12e4360c69b1986 0x1a6a356c5410d5a) (w 0x19c4356469b8972 0x1a6c43145418a82 0x3c2c67484828d37 0x1c72356c84702ee)) (q (w 0x6cc3508023133e 0x65c15583230e0e 0x117422081931af2 0x14ac22b87ef160e) (w 0x146c40386ad0fae 0x8b42a08ed516da 0x244238621109e 0xf345bc42ab84ce))) (q (q (w 0x5dc62882c70906 0x8c3428f508d5b 0x35e40cb87070366 0x1f5c29587ef0326) (w 0xaac263877d0d5a 0x211c28d8b6d045a 0x213c425880706e6 0x242a082670eba)) (q (w 0xaae55d87d6832f 0x11640c985f31671 0x1df411682ab1c12 0xcd465084c70c8e) (w 0x99c2a0875d032e 0x2de20cbc009109e 0x162c2c786510572 0xaae42387d71e56)))) (q (q (q (w 0xdcc1558ae503c1 0x8b45b681030a82 0x213c0cb88470c42 0x3b0434241e18012) (w 0xb2c3c286c3167a 0x1df4187830d057a 0x8b45bf81e1098e 0x201c423851b16da)) (q (w 0x65c004884f1096 0xeec33e830e83c3 0x2442588070f36 0x343c6ea42ab845a) (w 0x38bc35f86b102fa 0x162c2e5852b8b62 0xae415e82cb0ca2 0x212c4038899061e))) (q (q (w 0x19f6310822d0a46 0x355c02e840d1d59 0x112418f81b912d6 0x14d42c585a30896) (w 0x1944619816f0306 0x19f43be82e30dd6 0x8b431082ab0fae 0x2442787b90c16)) (q (w 0x1c5a155c3350206 0x2c7c2d0844306ee 0xb2c65a85cb0792 0xb2c295822d061e) (w 0x2aec44c830f057a 0x3cdc3be83e9045a 0x78429182ab098e 0x201c425884f032e)))))))) (q (q (q (q (q (q (q (w 0x15041b980090c56 0x65c3388ab5032f 0xe74027839283c3 0x65c75e81e08557) (w 0x1a6c42441978a82 0x3cba0cbc009032e 0x2dc76041e18012 0xdde014837e857b)) (q (w 0x36606c835108d1 0x22a295c4451a49 0x375a045c107167a 0x3bac5fe454182aa) (w 0x19c4360467d9e76 0x28543cd469b8972 0x37e4360c22d0d5b 0xc5a366c00904ce))) (q (q (w 0xc5e3cd88471096 0x91c1498ae504d1 0x1b343f783170fae 0x8b40cb85430eba) (w 0xc5e00482671bf2 0x41c58d8b7b1679 0x36c14f8ea50efa 0x212c403860b04e2)) (q (w 0x65c081882f0012 0x75451081868da3 0x6cc0c58e9b0522 0x17c1768b4d02de) (w 0x40c22f8993061a 0x1b443f7879b048e 0xc5c081882f15ca 0x182c2ff8df9045a)))) (q (q (q (w 0x99c42581970a86 0x9b218bccab0012 0x1e42368c65115e2 0x36b2369c0711326) (w 0x331a36bc16f045a 0x24cc6fc46458c8a 0x1bae00487d704ce 0x5444e081a10639)) (q (w 0x16b439e855f0aba 0x19442c585cb151a 0x19163dc851f0c8a 0x1c9a37ac0a90185) (w 0x5444e084cd138a 0x16b439e85f30cda 0x172c54682ff08b6 0x19442c585a50a66))) (q (q (w 0x147c50180090f72 0x18840cb85ff062e 0x1bac3be864515ca 0x8b40f087ef1406) (w 0x4243eb82671bf2 0x18842ff83170a3e 0x8b434681970012 0x2413387d71bf2)) (q (w 0x14ce360884e83c3 0x280c54080ef063d 0xa4c31e895b0bea 0x38246b48607048e) (w 0x1b343dc851f0fde 0xc5c133882703c2 0x1d720f0c009032e 0x2441381e10d1e))))) (q (q (q (q (w 0x363a004c3170d36 0x190c13341e18306 0xcd429c8ebd1942 0xc5c0cb85690a3e) (w 0x30449840098012 0x22044fd40c19ac6 0x188443a84830b16 0x1f8c42e886502ee)) (q (w 0x65e2b888bd0012 0x3b2a133ceed0ed1 0x1fea18bcf250ae2 0x35b443a463d9a26) (w 0x11f2322c00910a2 0x15c40cb85591862 0x1fbc4c387f888fb 0x19142ac847d1e72))) (q (q (w 0x11f61a481970ae2 0x191c22d85e5149d 0xa4c1358269006e 0x91c004885d1b32) (w 0x18f413380091c82 0x11f40cb885110ba 0x99e23e866f0012 0x21946188f470ec1)) (q (w 0x2ed43f9447d8012 0x1d8403887bf08fa 0x65c00488651862 0x99c432866f04ce) (w 0x133450642678012 0x1fac0c980db139e 0x30c43ac85710ab2 0x20ac0048833032e)))) (q (q (q (w 0x99c419866f04ce 0x19c455a81978012 0x246254197832e 0x2443a8267883e) (w 0x11f6004883310a2 0x107c1168b3f15d5 0x3bf43fc87f10c7b 0x1ef45da464580e2)) (q (w 0x1c43228ea70c7a 0x1a3670187668c8b 0x12ba322c1090c8a 0x1884557864f05b6) (w 0x3a0446f8af4895f 0x8b425784b30986 0x19143da8831176a 0x42423e85f908be))) (q (q (w 0x3d242574645832e 0x3b943dc875d176a 0x17e422f81090c8a 0x2ee2257c19708fa) (w 0x3d147038b8f1266 0x30c426384b30986 0x12be257847d1566 0x17cc62f83dd0da1)) (q (w 0xb8c470845d0bd6 0x388408e4645898e 0x19bc257468f80ba 0x1f140cb447d88fa) (w 0x2ad423e419788fa 0x11c223ec47d0ce2 0x139c49444af89ce 0x21a420f80848d37)))))) (q (q (q (q (q (w 0xa1c32e8c1c810b 0x196c633465d9126 0x151a366cb751a9a 0x21c22bfc57f0afa) (w 0x1b462c0857b17d2 0x2ea4585853515e1 0x14d62ac8a971356 0x2fa22acc0851059)) (q (w 0x1ea22c0c57b0b02 0x8c0d946eb8fa2 0x249c56b878e8df7 0xa6408187710fca) (w 0x1cbe0c68dd88e3b 0x1fe23c9c6730fdd 0x20be40487c593f6 0x20fe1168809061d))) (q (q (w 0x20fc3d28adb0f0d 0x21ae43d87a890af 0xa5c38e8857105d 0x215e0798290905f) (w 0x224e5ef83ed1e29 0x231e0858baf0701 0xebc06580d10d11 0x5ac0b685f491d7)) (q (w 0x261e1ac847091df 0x33124d5c54f0a41 0x261a4e2c53b03de 0x5a439b498789ca) (w 0x344239bc51f0aca 0x5c1b74a0d8c02 0x18042574a4f87f2 0x19b41fe843a895f)))) (q (q (q (w 0x3dc07a831a94c7 0x42c010810694db 0x2a1e1128bce9503 0x2b061d684850d7d) (w 0x161630084e70b09 0x1572578c6210ca1 0x2c1e2fc851f0ace 0x117422c848b0995)) (q (w 0x1cc404087d2963b 0x2c9e040872c963f 0x2cb677584b708a9 0x243a59cc2d31d39) (w 0x126c1d74b3f8be6 0xfc020854a96cf 0x352a4aac9550216 0x2a040858241007e))) (q (q (w 0x2c845be827704f6 0xae443d879496d3 0x108c2cf4b6d8e32 0x167e15c82688847) (w 0x2aaa5b8c5670a79 0x18746c04b8f89aa 0x2c442344b998c3e 0x13ac7034b11941e)) (q (w 0x243ea4bcf89da 0x5b40b48a6697bf 0x14ec19885aa94cf 0x1f2c61f87bd0a7a) (w 0x5b40b381c5117a 0x240a5fec56d0f8e 0x17408d80c917ae 0x1c7c0c981b7001e))))) (q (q (q (q (w 0x30fc11687bd14ae 0x8ec00a800f0032 0x307617a878c9207 0x1f2c3e3845f1205) (w 0x387439489050e32 0x54007801918c6 0x1ef42b38e529207 0x59c0e2862b187e)) (q (w 0x23ba482c7c702da 0x1f2c625c621088e 0x1ca42fd87bf120a 0x3c00a89030532) (w 0x228c3ca4c4d8032 0x1ca438c8c4d0326 0x644818299052e 0x9aa481c015001e))) (q (q (w 0x31360b3816b0532 0x1f246268d770e51 0x325e00a800f0032 0x331e2fb866f1399) (w 0xd242a685ad19dd 0x393c250863299d3 0x260426780691b02 0x174c2ec87b910fa)) (q (w 0x15342a586730b5e 0x1c241a48ce90e0e 0x1f2c61f87bd17fa 0xbb417982ef198e) (w 0x1ec40e58193192e 0x1edc2a187c70f82 0x1f2462687291206 0x5400780190e9e)))) (q (q (q (w 0x325e14b8c6297fb 0x1ed40258c3f0e09 0x19cc3dc84d5111e 0x32464b87cb1b7e) (w 0x1c6414b8ed30f2a 0x240c3db85f717fa 0x543e48c4d0e52 0x1d3c3e38019001e)) (q (w 0x65c2b388bc97fb 0x1efc48287cb117e 0x1edc626872917fa 0x643a787c91206) (w 0x1c62481c015001e 0x24161768857183a 0x243c2568eeb0681 0x111c007845708b2))) (q (q (w 0x307620f8cb497fb 0x1c2460e8bfd0f71 0x1f1c00c8015001e 0x15842af83650b5a) (w 0x1efc0b681690c0a 0x5a400a8cfa97fb 0x1efc5fe85ff02da 0x313613687aa97fb)) (q (w 0x5ac64bc2b90592 0x186c5004ce982ce 0x17fc00487cb0c6e 0x11fc2314a018f7e) (w 0xf2c71f4cef8886 0x1f043d88f4c99f7 0x1f2c67483089a0b 0x1e32692c0091a23))))))) (q (q (q (q (q (q (w 0x34141874d3b85e2 0x33bc67d8d251a76 0x15941a183ff1402 0x1efc0b681690bfe) (w 0xfa400487cb19d2 0x5400780190e12 0xdb42ff85649403 0x5b40b487b71402)) (q (w 0x3442500c0150f7e 0x5a40b589051896 0x344600a800f0032 0x3442506c4e71419) (w 0x28063df8a010c0a 0x1ee2688c4e71905 0x16b468887c7183a 0x6400787090aa2))) (q (q (w 0x2ff4500801517da 0x189478e4d118f7e 0x162c29f8eeb0676 0x5b40b3822d0b96) (w 0x216430e8d049a77 0x1c142c68a4b0b96 0x32d420c84111a76 0x3c00c85b70f8e)) (q (w 0x33a42a885ad002a 0x34443db80090f96 0x643848bfd1402 0x15463df8015001e) (w 0x1c34500c22d17e9 0x3c00c8ed70e0a 0x15443df8167002a 0x5a40b5890497fb)))) (q (q (q (w 0x5400c800f0e22 0x1f1c1168009061a 0x1f2c00487110c0a 0x3c00c85ad17fa) (w 0x299a482c7bf002a 0x126431c4a6786be 0x33a42c68bfd88ba 0x15a41c387050f8e)) (q (w 0x1f2c2ff855f0aca 0x241453387b70012 0x5b40b487bf0aa2 0x154600a800f0032) (w 0x32843828a4b0e19 0x3c00c86370932 0x236c3c64905802a 0x5ac13582930e32))) (q (q (w 0x3c00c801502ce 0x3164498870494cf 0x24142eb8a670e52 0x243e5816719d2) (w 0x241600a800f0032 0x299e0b681670a75 0x243e5858d0e19 0x31660078019002a)) (q (w 0x187423183f70391 0x18d442c852d0baa 0x2a542cb820518b2 0x1f043d8851b1a3a) (w 0x243e58ce90692 0x14f419d85aa8b2f 0x165c3de8a6794ce 0x240b68167038a))))) (q (q (q (q (w 0x4842e2830e8b2f 0x1af439086d50b66 0x118c10283f70dd2 0x187467d8d1b0a96) (w 0x18d431c85d30baa 0x1f2c1a487c10f62 0x6b418745b38012 0x162c29f832306fe)) (q (w 0x5b40b38ce90b66 0x1f2c2a883490f7a 0x240c48287090012 0x6400a800f0e9e) (w 0x2f140a38794835b 0x118c67784f30952 0x283c2e985d90c6e 0xf243e087b10a8e))) (q (q (w 0x14fc191837d1126 0x59c67485b30b16 0x243e587bd02da 0xd240078019002a) (w 0x33bc279842a8b8b 0x176431b846300de 0x17040d6854b0ba6 0xdfc1e488930b8a)) (q (w 0x162c29f832306fa 0x5b40b387bd0b66 0x33a41a487c10f62 0x241438480090f96) (w 0x3c00c89030aa2 0x15ca0d6c74f002a 0x1c242cb81ad0a46 0x540078019120a)))) (q (q (q (w 0x1d3c2a885430c16 0x304423b41ad9206 0x111c30480f31876 0xc8c2948bfc8ae7) (w 0x16ce2238b908b2f 0x3c38883730a46 0x5922e2c0150032 0xa46d241658f82)) (q (w 0x31444988b331526 0xbb423b83070686 0x1c64304885701e6 0x1ec40b4816b02ca) (w 0x1c4467484470f82 0x243400a8019001e 0x2cec1e0416599d2 0x326422388d70966))) (q (q (w 0x3c00c80150e22 0x17143da81650f96 0x180462541658aa2 0x186c30088ee8b8b) (w 0x33a422b84990c6e 0x21ec3c64709888e 0x2cd400e82c70f2b 0x15cc38c87090f96)) (q (w 0x32f400a8019001e 0x15442a181650f7a 0x5400780190e22 0x9b41498b6c82cb) (w 0x5ac0b287ab04d6 0x54007801902ce 0x5963a78903035a 0x1f1a0d6c2ed1a49)))))) (q (q (q (q (q (w 0x171438845519d8a 0x3c384c0090ae7 0x19a23a7c0150032 0xbb43a786770aa2) (w 0x207c49a84cd09e2 0x154600a8019001e 0x12843188b49119d 0xc243e087b11c46)) (q (w 0xc34111822908fe 0x215c38487ca90af 0x3c00c893512ea 0x1e3242bc41f002a) (w 0x3c00c857309aa 0x262c2b24573802a 0x23be0b2816d02d2 0x15ce20f857309f5))) (q (q (w 0x15ce2b981310f95 0x235c38c8f290f6d 0x59c2b987ab12d2 0x3c0b289750932) (w 0x215c3e480150032 0x17e476288ee8ae7 0x1f242b987bf8f7e 0x1c431e457390ae)) (q (w 0x15cc3df85508f93 0x1efc6e581648f7f 0x331c4cc87ca90af 0x150c2b982ed0aa2) (w 0x2c3a3dfc1cb0f7e 0x15cc0b28071045a 0x1c6414a8dfc91df 0x17ec3df87ab11de)))) (q (q (q (w 0xbb42a888570e22 0x5400780190ae6 0x59c0e28a668aa3 0x1834626457382da) (w 0x18cc15c84a1119e 0x1ec40b3816b0c6a 0x1c2440f47bf8f82 0x1c2600a8019001e)) (q (w 0x1b1442bc6dd0655 0xa431c88590942 0xc3c5a381fd0452 0x16342a887c10612) (w 0x9b2477c7090f96 0x5ac3d588ef0572 0x371c29848ef82ce 0x165c5a3453195d2))) (q (q (w 0x1634477853104ae 0x2f32298c7090f96 0x16241d788ef8936 0xf84619844110fe) (w 0x14fc2c585ab0786 0x3b5c19a87b70e3e 0x71405f80b7197a 0x59c00a800f0032)) (q (w 0x1f2c3e087b102da 0x17940d68de28b13 0xf8430d85bf1866 0x162c2d586350762) (w 0x32f419a87b70a7e 0x13c40e5816d038a 0x64007881f0f96 0xae42b98569002a))))) (q (q (q (q (w 0x6b60b3816b04da 0x14c43de85890f56 0x1c242a887b502ca 0x15ce3bb86328a63) (w 0x1c242a881ad0f69 0x175c317825a835b 0x104c10f87be8b13 0xadc6db85c90b96)) (q (w 0x183470b849b0b12 0x14fc2c585ab0786 0x71476b83350e3e 0x1ed43d8816d02ce) (w 0x14c438487cb0aa2 0x6400781ad0e52 0x357a0b6c7bd002a 0xc345fa82bf059a))) (q (q (w 0x8b44fd8e4b035b 0x1d5c3d580030776 0x16340b285230f82 0x1c243e5853102da) (w 0x71615c863882db 0x27ea298c8bd02d9 0x59c0b587cb192e 0x1ed42b585308b13)) (q (w 0x331a298c16d0aa2 0x1624298891f05da 0x11720b6c16d0396 0x159c63f41cb8976) (w 0x15462728c828a63 0x292a2dfcea9032d 0x324455a462f8c36 0x162438fc6750e13)))) (q (q (q (w 0x377a2c4c16d0f72 0xc2438c80c905da 0x235a3d8c87b020e 0x1e5438c47b58976) (w 0x5ac5d9826c8e33 0xb2438c416782ce 0x6400a80090f96 0x27fc07d4719801e)) (q (w 0xb2438c860302d6 0x59c39480090f96 0x5a40078589103e 0x117c0b281030032) (w 0x12b41e040fb802a 0x1ec43c643c1896e 0x54007816b0032 0x327c3b7416982d2))) (q (q (w 0x5b43dc8169017a 0x1f2c1648165088e 0x1ca407d87110b8a 0x64007801502ce) (w 0x3ee2fd8470801f 0xc7c18e860108e1 0xe520b3c4e7001e 0x2a9a0b4c4711a0e)) (q (w 0x91c691416b8cde 0xc7c18d8b9c82db 0xc7423884cd001e 0x59c6ab8601063e) (w 0x3c1de83b3076e 0xece27380fa82cf 0x324085805d02d1 0x15ac109416988ee))))))))) (q (q (q (q (q (q (q (q (w 0xef62b68958876f 0x3c18f831b08b1 0xede2fc83b68b13 0x14fc0f6c1ed146d) (w 0x79453545c59aca 0x1dbe16a89e88e33 0x1e562218bd308c5 0x1ec620f84cf09e9)) (q (w 0x6a3dec5d508cd 0x147c1b285f5092a 0x7846578b4c8f7f 0x14fa3e0c51f0306) (w 0xad2132c2650c82 0x3cc215acccb0896 0x189478d46418ad2 0x241667f89589207))) (q (q (w 0x21840be49e98726 0x19e434286af0d72 0x10c01380db019e 0x156c0dc810d0216) (w 0x1c4235cc22d00e2 0x1c42430c0eb01de 0x2f2a51bc07b00ea 0x18e2533c51b0f0a)) (q (w 0x346422c4a6b859e 0x2ad61378a95921e 0x97249dc93b1261 0x1842599c0b702ee) (w 0x17942f583dd17fe 0xf7622b845d1136 0x226e0388f470005 0x13f25a4c3450dd1)))) (q (q (q (w 0x2db620b8b4d8942 0x117465080370311 0x2f416a825e8313 0x2f2e01b845c973b) (w 0x2f4e62e833518ad 0x2f2a5fec2c912c9 0x368a545c02f1516 0x134c2344bff845a)) (q (w 0x111c01b84589823 0x12241ff8eea806f 0x1814223865708ee 0x157420284709897) (w 0x10c0854c4d8c0a 0x1c4463404380c2 0x15602a821298b3 0x325e26284b50021))) (q (q (w 0x289630283651449 0x2f2c25b84ad0021 0x22c41028db2998f 0x13f267fc51b0a96) (w 0x76c187437586ea 0x1844e441db83c6 0x3416176889c9393 0x2c6a683c2c30e5d)) (q (w 0x12ec6504d11967a 0x12ec0aa85109a33 0x4f417481429a3b 0xba61e2832c827b) (w 0x2dc2691c4e11149 0x12d422b4b718a3e 0x18b62e9862c9a4b 0x15b462e85ef0a79))))) (q (q (q (q (w 0xa5c08c4d3b866a 0x17dc4808b069a7f 0x8f41b849018a3e 0x214a11ec00b00fe) (w 0x37ba6adcc631166 0x35ae22b84590a1a 0x2b326c7c4f11ab5 0x305c08e84570062)) (q (w 0x2b360a984bb0396 0xe3c0588a9504d5 0x46460b811d0636 0x369622b84590a1a) (w 0x9ac60b8c1517f1 0x17cc225831f137e 0x33946b54bf99b4a 0x115a545cbf91516))) (q (q (w 0x154c5344bf9895a 0x139c33386630502 0x2fb4140866894d3 0x17ac64d8a830766) (w 0x19cc2fe8c6714d2 0x18e2534c8b309ce 0x126425f8d6b9596 0x381c3ec850f0b1a)) (q (w 0x10042b6838b0fc2 0x1f94140866917da 0x18943108a830766 0x139c33985eb1936) (w 0xa043aa438b9166 0x17f4459838b0cce 0xe2e63f84e70ce6 0x12fe1d883b90995)))) (q (q (q (w 0x132e29383590021 0x381a293cb750fa5 0x369624483fb07aa 0x17bc20f8b4b09e9) (w 0x31f619d8c7c9b5f 0x381a6d9c4ad1c0d 0xe8a6dec4370862 0x17ac44a8bed06ce)) (q (w 0x324273847508e6 0xbd44e5827b0faa 0x1f6c6e087cd0326 0x1e3c2fb856d18f6) (w 0x25a6dfc67318fe 0xbd463a4217842e 0x37563398e9e9b9f 0x22ba6ebc5fb1905))) (q (q (w 0x10cc1eb87d3157a 0x2af65658308915f 0x3a5c55e8ab30fc9 0x40c49382f5115e) (w 0x19cc6df87d90c16 0x19cc2fb86150fc2 0x55c6de8516915f 0x376445787309bb3)) (q (w 0x1e3c70384b70ce6 0x381a457c4e309d2 0x8c44a74dd9896e 0x37be39887711bc7) (w 0x54c3c78acb1259 0x12ec6b5492d8a26 0x1f942c6892d0932 0x36fc3ec822d0e12)))))) (q (q (q (q (q (w 0x37043e687e1115e 0x3c407687288e13 0x1c263398708915f 0x112c02a80570e51) (w 0x12d438e492d8bde 0x13dc1cd471d8966 0x126438e8e0706b6 0x24b44878b9108ae)) (q (w 0x2b642fc86170226 0x1e3c45787d509aa 0x2e4227bc7090fae 0x32427b856b1dce) (w 0x1e3c45787d509aa 0x205227bc7090fae 0x147c496805518ba 0x22bc27b8c290ace))) (q (q (w 0x17e438487d715b2 0x27544d7873089ef 0x40240ac40307f2 0x381c3e988151116) (w 0x126438e8035066e 0x1f5c22b8459121e 0x13dc005800d0e12 0x17e430b81111972)) (q (w 0x31241ea839c8e3b 0x1004703836d067a 0x111c2248055183e 0x32e4089871d0bde) (w 0x17e438487d70c2e 0x1cc238ec4f70016 0x12fc40aca11181e 0x2c1b6840307f2)))) (q (q (q (w 0x1c243eb856b0932 0x101c40a492d8fc2 0x1f5c2b282850cda 0x298a40ac5f90e12) (w 0x159440a82851b4a 0x1c241d884bf0b6e 0x19b240ac4990bf2 0x1c242b2828509de)) (q (w 0x20547038cfd0bf2 0x65c3f2858d125a 0x1f542f585ef0892 0x1f6427b892b08b2) (w 0x1f4c3f0841f0ace 0x1c243eb871d0ad6 0x24b62c685c8902b 0x1e3c2b284d51b5d))) (q (q (w 0x1234244866d050a 0x16b422985f91742 0x20540cb87e5125a 0x1f5c2b587d3083e) (w 0x159c3ec87e10e12 0xa5c08042858e3a 0xa1425f8151023a 0x13dc018800b001a)) (q (w 0x1f540cb8a5b0e62 0x15ac3e988150646 0x1c742b387e10e12 0x100c50884be8203) (w 0x1cc4080836d172a 0x1c243ea819714b6 0x1f4c3f085670016 0xcf4191871d0ad6))))) (q (q (q (q (w 0x19b2080c4f7102a 0x12342fa82510566 0xd942a9846f1742 0x222c5d041978a9e) (w 0x3cc0cb84710912 0x17e440a84530202 0x15ac2b384f7001a 0x30843c741018e3a)) (q (w 0x107c08088d70faa 0x1c742b587e10fa6 0x2842080c7090fae 0x39b450841978806) (w 0x249a142c07f085e 0xace14c81031d22 0xacc237c91f0fc1 0x1f9463182710536))) (q (q (w 0x13de633847c8567 0x3bac70384c308a9 0x17dc6178af509d6 0x153e22387e50cde) (w 0x153c38ec2ed123d 0x2cd4156454f8fc2 0x1f9433788d1052e 0xa6c46842ad8a9e)) (q (w 0xab615687e50cde 0xa042fa89ab08ed 0x18842fb82ad04fa 0x1f9433788d1154e) (w 0x115a13ec54f088e 0x2bd42758e070986 0x17dc223827d185e 0x2aca13ec7e50cde)))) (q (q (q (w 0x19bc2fb8af5194e 0x2fbc3c742ad8fca 0x9f440ac7d50a9f 0x1f9425c87d70932) (w 0x12e42a787d6925b 0xacc3e6454f8932 0xab44968aad05fe 0xab63f2866f0f56)) (q (w 0x3544478e790fa5 0xbfc61784cd0f1e 0x37043a8854f155a 0x31ec3ed82b30f9a) (w 0x1eac13e87d5055a 0x9f63f2866f0bee 0xa6a156cacb1411 0xeca159c7090716))) (q (q (w 0x139c2f58c9b17da 0xece120872e8717 0x17422a7c3231255 0x2b2c1874227844e) (w 0x26ae5968e06925b 0x17d2248c4910be9 0x11642468c4b0162 0x147c302844708ae)) (q (w 0x282662488ae93ab 0x3212508c00d13a9 0xed43028447179e 0x298c492872894c7) (w 0x284622387ab1422 0x111c508890f1c0d 0x298e0d887509423 0x1f4c5318925115d))))))) (q (q (q (q (q (q (w 0xd940648c4d0ad2 0x18142238a1118c2 0x2f3c4504a118a3e 0x1134658836e94c7) (w 0x85e2048216954f 0x2ace0338061133d 0x1f5c4cec4991339 0x18246044b2d8972)) (q (w 0x312e60d878e9813 0x381c2168c4d8fae 0x1f541ea8499081a 0x313267ecda516ea) (w 0x2dd43ea8cfd095a 0x31366d28499081a 0x1f6267ec3d51b65 0x29642e885290846))) (q (q (w 0x182c117806f0372 0x33f421887310fc2 0x14a662687d3081a 0x126452cc40d1895) (w 0x320a625c5290fae 0x2e5462587d50c0a 0x31341ea8da50a52 0x181663c866c8a53)) (q (w 0x36ca625cacb10f5 0xf544ce87d7085a 0x31e644a888a989b 0x12b47038a4f07fa) (w 0x31341ea8da50a12 0x111c44545298a52 0xf54294843b172a 0x29643ea4529989a)))) (q (q (q (w 0x37ba294c4990a52 0x1f5c25d84ad1b7a 0x1f8459687e50a52 0x1f8418587308a53) (w 0xbb413e8acb0872 0x36942fb848d0cce 0x14a43f184b10a12 0x12c625687d68617)) (q (w 0x1cc43e98edb00d9 0x12c47038dbd085a 0x1f5c384875107aa 0x31e2258c5290fc6) (w 0x31fa527c3fd07f2 0x1f4a52cc37317da 0x11343318a590616 0x293c703848d1962))) (q (q (w 0x14242fb84b10faa 0x1f8c1ea8da50fae 0x1e3a185c99d0a52 0xef2258c7cd0b0e) (w 0xef662e83350bde 0x35fa284c6d90241 0x36da294c3b909c2 0x1634483499d964a)) (q (w 0x30cc21c87d90e62 0x115a21cc30b081a 0x329a483c4490616 0x2f7c22387af1676) (w 0x293e315827d0fc6 0x9f43f18b7517bd 0xbd43e64a598c56 0x5a41998a6d061a))))) (q (q (q (q (w 0x139c5e7846d0fae 0x1d44116878f14b2 0x2f7c1af86010f56 0x5a6315827d0fc6) (w 0x3cc3e68bc10f1d 0x9f43f18bdf02d2 0x90c6a541698c56 0x9ec13b81990482)) (q (w 0xbd418682290446 0x22bc3e6878f003e 0x2f7c3ee87cf01e6 0x1f8c0b487db0192) (w 0x2ca20ccc62b04fa 0xa946d086c3167a 0xc3c533810712aa 0x6643a8822d061a))) (q (q (w 0x3240b487db0a36 0x293c3ec87dd0f9e 0x326453141698c56 0x9f43f18bdf088e) (w 0x30320b4c1690c56 0x5a43f0419980fe 0xcce1b58c5482d3 0x182412780f50519)) (q (w 0x11b66ee86ec851b 0x293e3f284bb1895 0x1f3252aca55115d 0x29543c78d09149e) (w 0x293e2238a8301e6 0x126439889af0fa5 0x22bc52a807b00fe 0x111c4e388a094ab)))) (q (q (q (w 0x295652a8a598932 0x235a596c22b1259 0x2cc423a4a5594aa 0x295452787d69663) (w 0x2941858142949f 0x2b2c10d808702a2 0xbd4184830d0572 0x121c08f40878f9a)) (q (w 0x1a14048814f0292 0xc2416686c30d56 0x4ac04387310442 0x9dc12082431896) (w 0x7c3ee87cf05ea 0x134446740878f9a 0x3cc043878e8123 0x21e52780c9115e))) (q (q (w 0x115c3eb84991415 0x111c04387e51a12 0xd7c59b87da810f 0xc2c3ec83950686) (w 0x1f4c5048cbd066e 0x22bc07987cd010e 0x243c5314087949e 0xe8a043c087088e)) (q (w 0x1d9408540a58c4a 0x53e19f8a30823f 0x2da2110cab30215 0x121e184830d03b2) (w 0x233a355c65f050d 0x1d963508a6703b6 0xc3418782f71b4d 0x8544a848af96e6)))))) (q (q (q (q (q (w 0x2826310866719a6 0x2f82518ceeb1461 0x107c62c440f881e 0x29566f388ae949f) (w 0x22ca531c4ad1bb1 0x2d8c50542b38566 0x1f8c15987d7166f 0x29b46524b958fa6)) (q (w 0x25546a54bcf866e 0x224a1abc51b06ae 0x11146ac489387d6 0x175c59c49558886) (w 0x8c3514c0d9322 0xf9a4e9c9d3017e 0x2f43bd43e79bf6 0x31363ea8c4b8eb6))) (q (q (w 0x2392195c0250655 0xae417a87fd1b0e 0x8b408189fb061a 0x2502472c00910ee) (w 0x39ba4a0c36d07fe 0x89462ac0cb01a2 0x3296184830f0216 0x329e06580d1133d)) (q (w 0x334e17b82f10d05 0x2112489c0bd1225 0x2441047d18fa2 0x181c1b18d2899fb) (w 0x114622889169a97 0x17d248bc2150521 0x147c123844b12fa 0x71c0e680190c0e)))) (q (q (q (w 0x14ec0fa826c9b43 0x28ec0e94da582fe 0x147c00c8da11b4a 0x3c3e34019848e) (w 0x14f44f3831a801f 0x279e2c4870c8f8f 0x1f1e3e38da18306 0x15c1488da505fd)) (q (w 0x147c3e381a112e2 0x181c0078019048e 0x181c1b58d288033 0xa4c7388e6a92e3) (w 0x1e9a694c2471ad2 0x159c42187690c82 0x1d6c4d388248c83 0x369e4ec87669b4b))) (q (q (w 0x181c00785571a52 0x210400c85691062 0x36ce15c89fb1b5f 0x9b26dfc22d1b5d) (w 0x119c2208dd9952a 0x36cc1a182470192 0x91c60380190ad2 0x36fc30380190aae)) (q (w 0x1bbc69385ca980f 0xba429f86d50b16 0x26240b7802b0822 0x8b4191855b1b5a) (w 0x301c3ad88251b4a 0x15a428f85430a46 0x155c3038d290686 0x1bbe6d78019001e))))) (q (q (q (q (w 0x78424683e10021 0x1314093448d829e 0x1efc24a833b08b6 0xc7407a8ccb056a) (w 0xd9422385f5091a 0x147c30386ef06d6 0x289c246c00f048e 0x1c360b3870c8ddf)) (q (w 0x9b431f83e1195d 0x53e0a7818303c2 0x68423d86610ac9 0x1c3223dc60701ee) (w 0x17d423d814f0dde 0x91c28f8607088e 0xb84136414f891a 0x67448b447b82fe))) (q (q (w 0x91c30381d30e6e 0x1d1231fc48d001e 0xb7c09346619436 0x125431f817f04da) (w 0x280c1238ccb056a 0x198215ac51f0c0e 0x29f439b449593f6 0x26fc31fc2b103a6)) (q (w 0x1234007824711a6 0x198628f86071406 0x1234141800f1a71 0x181c50182b1056a) (w 0x38a2377c6610a3e 0xcec1fe815b0a16 0x7cc13280a1013a 0x112c37782df03ce)))) (q (q (q (w 0x3404180af1406 0x19841418565042e 0x4c246851f0c0e 0x15a415a80eb092a) (w 0x112c1238dd90032 0x3762041c0190ad2 0x112c12380830572 0x34e2041c0190ad2)) (q (w 0x189471d40af8c4e 0x78418d81a10aca 0x9b416f81f504ca 0x91c28f860702fe) (w 0x79e041848d001e 0x17d4246800f015d 0x996303851f048e 0x1cdc1588da104d9))) (q (q (w 0x79c13285550342 0x17d4041848d0032 0x79e303851f048e 0x79c4df863f04d1) (w 0x91c28f86070bea 0x19420f3c48d001e 0x288c39b42658986 0xa0e246800f0c0e)) (q (w 0x253c0b78e390ed9 0x1c411687a90372 0x1e943a687970012 0x20c2158c00f0f32) (w 0x117215ac841132a 0xcec0b7853f07c2 0x3241bc84668637 0xbfc2d68291196a)))))))) (q (q (q (q (q (q (w 0x6e40d9818b0aca 0x1d6c3ac8767045a 0x20d2285c00f0c0e 0x17c0048e9b059a) (w 0xc340dc81b3104a 0x245411689fb1b5a 0x150c18d850b056a 0x642b482470a3e)) (q (w 0x79c220814f091a 0x642b482470562 0x190414181cd029e 0x2f8a0a7c14f0032) (w 0x3bc0a741cd82fe 0x91c0d082ff1bbe 0x147c19d81cd001e 0xc7c6b4814e8563))) (q (q (w 0x20c00781e70562 0x53e28f833b039a 0x7362db8903002d 0x53c24681a10aca) (w 0x79e303851f048e 0xa0a158c0ef14dd 0x1f0413685a505b6 0x279c6b4818303c2)) (q (w 0x91c28f814f03ce 0x6604180190ace 0x20e12389bf1571 0x147c76c8e7d04c9) (w 0x168c310814f8032 0x996775853883cf 0x3b840e942838b4e 0x159c32e8a34856b)))) (q (q (q (w 0x15c0d08607052e 0x279c141801685b7 0x181c51d82b50a3e 0x279c02b81a1001e) (w 0x27c1ef845a856b 0xc6e28385030a02 0x8d418d8ed90ced 0x17cc12681d30432)) (q (w 0x1784148866d0cca 0x147c303818505fe 0x14c02780170032 0x68402b800f05b6) (w 0x86615a855313ce 0x5c10c85a7029d 0x279c02b81a10bc2 0x140419d83e6829f))) (q (q (w 0x19940a786770a06 0x147c30385e10cda 0x68402b82db0032 0x8642d382b50aa6) (w 0x21da0a7c9e7002e 0x28211ac91f0262 0x3ba43e9424d9236 0x1cd412682350e62)) (q (w 0x79c29f871902de 0x14c02780190a3e 0x79e2d389e706c6 0x79a11ac0a102b9) (w 0x8640a782ed0676 0xf9a0a7c9e7002e 0xf8c1f283df07b2 0xa842d38c2283cf))))) (q (q (q (q (w 0x2cfc1488e6b05fe 0x3c00c86071dd6 0x279c02b80170342 0xda462d414f829e) (w 0x2dc210cc1a10c0e 0x147c77582651916 0x8ac4a7424d8ace 0xb6e11e8184856b)) (q (w 0x18e40fe83c9119d 0xeb4242830f0612 0x10401f89e28637 0x1f845a787e487b3) (w 0x3a4c4cf43e38fb2 0x159c48043e59132 0x1f2c67489fe87cf 0x180434d448d8e9e))) (q (q (w 0x13ec24d8d488a03 0x2822281cd4709f2 0x142e26085078ce2 0x154e30d85d30c09) (w 0x181625684b71035 0x22e231fc4b91e6d 0x3cc43046418bf6 0x197625b8f428ca3)) (q (w 0x3752330c6751921 0x19bc29a469b89d2 0x1bbe2768c788a6b 0x3042057c5e9015d) (w 0x3874041470d868a 0x1cde05b825c8e6b 0x2df23a7cc8f1585 0xeac56047bf85e6)))) (q (q (q (w 0x21860388ca48f83 0x4f218dc3ab0635 0x4f2480c51d1aca 0x23cc2884903910e) (w 0xb345b4491789e2 0x123624682fe9237 0x29da4f1c01113cd 0x11fc31b49ff8386)) (q (w 0xaa40d94a238c3a 0xa9c15282768553 0x289e1f08958854f 0x22ca51ac51f08ba) (w 0x3212537c7d30532 0x3a0253bc60109ce 0x14f253ec4ad096e 0x3dc6404ac19a8a))) (q (q (w 0x2df62128c209587 0x301e10082090a99 0x30461c082e906fd 0x1f4262dccf304f9) (w 0x12b470883f91bae 0x1f4227fc4ff07aa 0x31e61e98455088e 0x13844228aa317ad)) (q (w 0x8ec2898d031c22 0x1ff46c782990fca 0x1f42289c7a91b82 0x144c08885050eaa) (w 0x1ff43d484ff18f2 0x363c14c87e51b82 0x8ec5ec87a889ff 0x44427f85148a0b)))))) (q (q (q (q (q (w 0x139c339875511a2 0xc0c17544ff8ed6 0x2a542f6862704da 0x2fb4331866905d7) (w 0x375c6448b970f6a 0x139c33985fb088e 0x144e1388c7f04fa 0x2fb23e8c4e71bad)) (q (w 0x17ec3318c7f1912 0x2a8e3e8867309ce 0x19cc551835f1925 0x2a8e1d887d109ce) (w 0x13fe27f85050a25 0x141627386730cb9 0x29a427fc4ff0ff9 0x326c63f850506de))) (q (q (w 0x139c1d887d11546 0xe2c26580fa8a0b 0x199c33485eb0c4a 0x17ec63f88b30502) (w 0x1d5427f84e70ce6 0x3ee28287cb09ce 0x316c6e086eb0ff9 0xa0607d88450bee)) (q (w 0xa021c5c07f022d 0x112470942818ce6 0x211227fcef708ae 0x1dac03880fb1e8e) (w 0xbd43d445058502 0x319c433819304f6 0x36c28288350ce6 0x2112282c2810ed6)))) (q (q (q (w 0x1416282851381f6 0x1daa0b1c16304f1 0x144c41a828113ea 0x197606a87a88a27) (w 0x1dac375c3bb0f51 0x3ee07d88450502 0x31423e8c4bb1891 0x328422e885f0646)) (q (w 0x2f43c58aa38976 0x144c140876b0fca 0xa5451e4b9781f6 0x1e2c25d84fe97af) (w 0x1dac5eb87e5017a 0x144c28287fd0502 0x2e5c43340fb81f6 0x14143fe8cdd01f6))) (q (q (w 0xa0619f892a81f7 0x30ca27fc1931119 0x84a282c449095a 0x3ac700451386da) (w 0x2e5e69687a8911b 0x21aa446c88d0ff9 0xf62435c88d0572 0x38cc29c43d9807a)) (q (w 0x3b43854bd78662 0x17cc60c470b81e2 0x28f452b8bd99722 0x2fe62248bf897db) (w 0x235c42288e50f51 0x31e607d8879096e 0x322e17a891f10ed 0x1ff461d88e51089))))) (q (q (w 0x13a407d88791916 0x214c5fc8c791c22 0x300c43548e58f52 0x21ae08c811d1802) (w 0x233c45080c9054d 0x19fc20b84cd09a2 0x126419184fd09f2 0x87446b892b088e)) (w 0x161c1868845044a 0x208443882f510f6 0x21ac47281031b0e 0x33fc8350f52))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051161),(2,548888),(4,16979533911),(7,163),(8,119860593524869),(11,119860593524871),(12,127008962437301),(13,119860593524883),(14,702641815212294172),(22,18135916674773720695455750),(27,14429757573),(33,40134791864327),(34,61579161428023),(35,423386197420032007),(37,1121522214787014809),(42,74357498236005667501949079),(45,279806488733480985624857468957),(53,26390829408273),(54,40133852315665),(57,14647106643980540108804),(65,828762948898144406),(66,7181443145),(67,118209580834868),(68,626473226154834526316784754833),(69,2292174748450272631195334898532358),(72,17614238573113873849913672600012554271),(76,9076626847213796139143),(82,9445840977706360725710),(87,9261305965379312730274),(89,968373436022988947),(96,262473816140654823666065055750),(97,1033125766064871882756),(98,368669),(108,463922444504342535),(115,16321605477540953080250372),(116,1135030266031128732),(125,138555177050236),(126,117659959230615),(127,1121500773102297223),(128,9187518979187594682420),(132,1139537711398584407),(138,6789122479188201316487),(143,163423802254455456680412069894),(144,11953940563712092479558),(145,9224371956933029240979),(151,8560329695528098078856),(152,8389115957),(155,1121523314164293729),(157,8744603462786767626394),(158,76170444013856571874582668),(159,66498963705999737239085202),(166,423372451913834515),(167,571997517196726891597939228804),(175,19949194611137382822494212),(176,9224444015624163000482),(177,9297717489743333474329),(178,1335320),(179,968354193227153521),(180,139101711269940),(181,139104932921559),(182,1139534964633034933),(184,2150150837085366486082543669100548),(190,10773348927599370608644),(194,98967590576260),(195,125355869642884),(196,120959769411749),(203,62871780468309880617443461),(204,7785431311701242953865),(205,10847144912193243693092),(209,100067236438150),(210,569512266614744402236087009415),(211,126455515504774),(214,309519165886913822726484787230),(215,1116958684795863127),(216,4899151894),(221,15089733919008555704326),(224,32038858770779428822024222),(226,103912238317660),(228,2150185509078721687468452836917285),(229,15101100189),(230,74357756490422699838292103),(231,12027736546106405347376),(232,62128782958640),(233,102266259734690),(237,892973),(240,1062975421308903557),(243,1031448573240574093),(246,990887036851585181),(257,30239925592079),(259,14765629641),(262,1135045107491635356),(265,74357498236005667501949062),(267,16040190086),(268,1040455772629557383),(272,14647043593583743647762),(275,62129655382061),(281,12685025454),(282,554660008236449403129098764424),(283,15302459539),(286,4645201700444790253693602452676741),(290,30239858483222),(294,616563963479792805475801006212),(296,837769598330101906),(302,29139474219027),(304,77380587633794102684213301),(306,8707908163813708087502),(307,9335169456133538242633),(318,136901278269492),(319,9298019301845659697308),(320,15369691269),(321,70126147164367627486863533),(322,62569327638966539927036037),(323,855785096552431766),(326,968375087236694163),(327,9076653869361651949718),(339,33539064520726),(340,247725470450499620),(341,1044949476249731207),(342,810733703222714420),(344,8523224525002509590663),(345,1121520016703258676),(346,8388845585),(347,563017031214342189),(350,47832312782867),(352,55529364185141),(360,1026935627428962436),(365,311734209167718168643649464681595873304729),(366,76473081297118850762317849),(370,8412544059460740653206),(371,9445872513899271258321),(372,1459221260285812740),(373,5111788736447619733620755172597916),(382,9334863232799689334808),(383,105015642783906),(385,12819284141),(389,121510062096436),(392,1126035162746568752),(395,76473745605127276378947784),(396,224307217989731),(397,37782326469235226186367036),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(402,65894242622850079749456006),(404,270245116378251269),(405,1459208065542299657),(406,1459221259950268420),(409,1040449725516660871),(416,1026932878649892996),(419,508963389319012425),(421,144296506903556983148246651605430898327556),(425,12027664488512367419398),(426,12027736546106405347334),(427,17614360282423148789742580149585592324),(438,963883583378350214),(439,1035941177416278150),(440,1035945575865442438),(442,436899746289344581),(443,328801257114370053),(453,905311496300576901),(464,1044962122311262409),(465,9445859000901500125390),(467,55531578957860),(469,8389484636),(470,8389361709),(471,15053020595190753755202),(473,262463237633895815540916764676),(475,75264155684696749931675782),(477,47830836387860),(478,1135044010664624329),(479,51682885427231),(480,123709890871459),(492,47832446869511),(494,140754468937948),(497,9298185932827278213172),(498,14647106643978795294738),(499,136905171460325),(519,53331616145439),(522,53332622827537),(526,68725986926609),(529,1117018609253163025),(533,2271892347914856037619194541916176),(540,557136493995595237036408053812),(543,70125962606845551457730696),(550,14698602694),(552,9076816019291618295955),(566,2150158273491347520844867620093956),(567,12080103476),(569,122060220711062),(572,14094508165),(573,1139536611954278573),(574,139103523373143),(576,463918595274473497),(577,59380540940324),(578,8389361723),(579,3911007015290383048726),(582,105015642783865),(584,9076816020391130185906),(585,1794203),(586,1179708),(587,1013430877135978650),(596,262472305979671133941301526556),(599,123709488251078),(600,819754094738202676),(606,130298906443829),(607,1135030266232430748),(612,9445872513899338244253),(613,8043748802220925706402),(622,262472306053458110236139733022),(631,123160269340877),(635,9445872513349716836439),(639,56629546901526),(640,15101255830),(641,2535563673064706745951360481869868),(642,125909182669001),(643,9335160510515324354722),(644,14647165198473687015494),(645,9335160510515323879581),(649,4990047236500344315688311944822918),(654,16913375373),(656,15436906723),(658,68726255394893),(659,8523395679380669268020),(660,9187514500331408646344),(661,51682885181459),(664,136904701681889),(665,15033172023),(666,9335173998771600531618),(672,8302034753246343700625),(679,1761349),(680,1108009217821368518),(681,9076797987844235518022),(684,13422649441),(685,40135395950617),(689,1071984270166769830),(697,69219341984054532276961372),(700,123615875104352918053109764),(703,7181492294),(704,8389484597),(705,12818718780),(706,139103322169534),(707,53332152868895),(708,80273342496881),(712,887265757279887385),(715,563005483389517861),(716,68727664844845),(718,13429734148748914294828),(719,101167217918013),(720,13429788191944442740780),(724,810695765172363272),(725,138554371571884),(729,125358755610756),(730,1648378493358686254),(733,9076838540037728886919),(735,9335174024613144043607),(738,69219342092158518741434525),(742,508966136889860104),(752,1130507972356915350),(755,1062975420302393508),(770,1117016417478754424),(774,68726724976693),(777,1153058409308528824),(780,139104932864184),(785,10469474332),(790,563017580164972605),(791,1130472233530859580),(798,508962289740226568),(799,139103053660256),(800,1121523864993964185),(802,139103523217565),(805,9335092956518296076445),(806,7583809596),(808,824242854582845526),(811,8523395679379461947524),(812,1157556511042060466),(814,1134975281656963095),(816,139104932896993),(820,140753462083774),(821,963869838073323654),(828,1751936540138848260),(829,391858252256043033),(830,139103590686926),(831,9298059832591629099132),(832,508966138030923824),(833,1751958533056086060),(834,1823994134176776196),(835,56631426293839),(836,1842008532686258180),(837,945855437886111891),(838,684600475513331736),(839,6789090886362656276489),(840,53332421566493),(841,1491011),(842,1819512527667994653),(843,3318031),(845,1121523315909484751),(846,3318037),(847,3350805),(848,59380540940356),(849,30240126828564),(850,222108462825521),(851,59380406067205),(852,905331839077220404),(853,9482630857770965188758),(854,123151745212464),(856,3252517),(858,3350821),(859,3252519),(860,279805280176636783217252663321),(861,1769972931565568044),(862,14352044320389790793794),(863,1783483730447679532),(864,123152886399031),(865,1819512527466643500),(866,1842030525603495980),(867,307041169708493860410606764060),(868,900773258164101192),(870,1121523315238314167),(871,1139547059999326328),(872,16912310325),(873,819702965836627993),(875,90717293191193),(876,3252549),(877,3318085),(879,3187015),(881,3252551),(882,3318087),(884,14942340130748496445506),(885,1134975281656963092),(886,14610298737421724516418),(887,1153052360920654022),(888,598083),(889,981902380337037398),(890,1033125767164584837124),(891,53332622827593),(893,26390829277189),(894,3318111),(896,103915929854108),(898,1026900988382969956),(899,47832447107091),(900,1121520014354227252),(901,9298127371192272715900),(902,436896997912944662),(903,277331515939669825596911108140),(904,963850593599782998),(905,3285357),(908,1031448572636569773),(910,1564785),(911,16980582625),(913,33551602663459632861003820),(914,981897982155882520),(915,1008886589873487968),(916,810728206269186100),(919,262463237744594294381683556356),(922,101167352160406),(923,29139474259987),(929,56630687752199),(935,14647138180724011819012),(938,136904097587350),(939,59380406329364),(946,2150190464163867563800249177227322),(951,563000534513197081),(955,1031448572636463213),(962,56631426015279),(969,1157562005646475318),(970,563009333156831302),(977,279256165937225778),(982,101166009729078),(983,125908847091913),(984,4169401060405856100425),(985,1031432077814243388),(986,15101255837),(989,76171551124778208997392574),(990,67625804152854),(991,3691372566),(992,217711691661358),(993,17614238560735380151424580822768017425),(994,12214304822),(995,70126147164347283568476294),(996,508962289740226585),(1000,123708548292741),(1007,508950742452011053),(1011,609136020754357694537387278470),(1012,9187527987482803634230),(1019,110620845065367270690504742),(1024,55529901097013),(1026,1139534414273069190),(1028,138548934582325),(1030,2150098844208105591415719610859524),(1032,262463237818372264577114210310),(1034,963869282814099508),(1035,936859236700397701),(1037,1117012568181407864),(1039,1116972980930379896),(1041,7268841412844082880644),(1047,1135044007711441049),(1055,138548935008309),(1062,47834259030023),(1067,1837510434241421316),(1068,68726724984891),(1072,32039227741692997560115204),(1077,9297987774997591171196),(1079,9150409303414520447096),(1081,56630687752223),(1085,4026982431),(1086,463922444504809545),(1087,463924093772251215),(1088,76473782579684608089497653),(1089,779213455983091866),(1090,120953057542197),(1091,108313439240333),(1092,436896997308620825),(1093,118211594543302),(1094,9297848146914588983350),(1095,463922444504735766),(1096,9335097462319832539309),(1097,56630687965263),(1098,140753462083795),(1099,8117549265122436989068),(1100,1946361861),(1101,8412530502475322941465),(1102,34088551882774),(1103,391847256133115935),(1104,122060220809366),(1105,30240126844959),(1106,1108007568822427798),(1107,16845971589),(1108,10773348927598967717892),(1109,30240126771225),(1110,139104932954332),(1111,309517049676330112222436392991),(1112,60480052568134),(1113,16711950520),(1114,262472003637517751443241058334),(1115,123155772080181),(1116,1121531562716209305),(1117,1139534415548293293),(1118,16980582632),(1119,139104932913353),(1120,8264699857353216622664),(1121,8596867351469420511256),(1122,1040449724912705683),(1123,609133602644441458771784572936),(1124,62128917159965),(1125,14026678380),(1126,76473782309401008938811440),(1127,262470492037476332793191841836),(1128,140754200223928),(1129,103366442524819),(1130,7933005284632488460420),(1131,1802455),(1132,855785096552530070),(1133,47832447205407),(1134,60480052191254),(1135,1564720),(1136,16980263069),(1137,136901815623861),(1138,1135006622168350816),(1139,1044947826982305928),(1140,13758963869),(1141,2150158270771006118226982751887364),(1142,8412399913481976782872),(1143,68726725288027),(1144,139104932921528),(1145,725163659088871452),(1146,1819516378978697269),(1147,1013396238090027144),(1148,950360688727212182),(1149,702609372504858647),(1150,16980385980),(1151,130299712094256),(1152,9298226487219660783773),(1153,623988277988738370696996167824),(1154,9298203974172413665476),(1155,120410550468660),(1156,105007051849766),(1157,32989040254996),(1158,55529364168724),(1159,1720525),(1160,7896107245601340833817),(1161,55528894210073),(1162,107),(1163,68010268698597895616839708),(1164,562980193548083225),(1165,309517048790814330843264393238),(1166,905311496300576913),(1167,925758),(1168,1450044),(1169,8117490733720645378193),(1170,15369650309),(1171,1121498015665127448),(1172,135254830145686),(1173,1761476),(1174,98966516506672),(1175,34088551882790),(1176,55529364168754),(1177,7583735837),(1178,62128917299273),(1179,7583793169),(1180,1044961022799585444),(1181,563005484933021749),(1182,1605779),(1183,5608247095405817937944),(1184,75566940487878873294815366),(1185,83567112019992),(1186,277332120402534598015944507438),(1187,11073355814),(1188,109958679175190),(1189,9187586561771253956760),(1190,14094467165),(1191,8389001245),(1192,1153060609338491102),(1193,109961364504612),(1194,18777495591306578706265261281877966854),(1195,56631627276341),(1196,9298203974172413624516),(1197,1139514621721690274),(1198,55528894365734),(1199,9298203974172413624453),(1200,563012082606932016),(1201,508960089106333764),(1202,32989040255012),(1203,67627213692964),(1204,136901480063140),(1205,7584186448),(1206,2292174759331785761493246332403720),(1207,9224412492627606724791),(1208,8560329705974398378119),(1209,1026920778988101686),(1210,62128917282889),(1211,140754200363239),(1212,123710025072775),(1213,2150098845114873734087541073813510),(1214,138000387637410),(1215,8389042224),(1216,7583612936),(1217,60480052420678),(1218,508960089106333704),(1219,9076811512392852299977),(1220,43985364631577),(1221,896278454763855897),(1222,900767759061950487),(1223,30240126844950),(1224,68727664943149),(1225,47830836387848),(1226,47833655009305),(1227,900818887359496217),(1228,8389533749),(1229,10133643272),(1230,2535581008457013753881659217297452),(1231,1787965337157812228),(1232,8412679136658873753686),(1233,1026930674592751688),(1234,1677901841),(1235,40136872591385),(1236,563017029805252677),(1237,69219305189670870863740980),(1238,8449437548707872874653),(1239,53332488560657),(1240,4612194984565687418948),(1241,851279847053607069),(1242,563012082607030325),(1243,1157562008733712484),(1244,141303955292272),(1245,62129185398822),(1246,563000534983155732),(1247,101167217918125),(1248,8117414157133615865989),(1249,463904850170863641),(1250,8707908163813707776141),(1251,14966071388),(1252,40135865606151),(1253,47832447107103),(1254,9445872511700381974702),(1255,9335174019656951717910),(1256,61578489831432),(1257,30240126738437),(1258,69823915677937120580886660),(1259,1134975282328625239),(1260,61578490224665),(1261,109958679683097),(1262,563017031214735452),(1263,1121531562716225717),(1264,562979093835128857),(1265,981897982155833478),(1266,391851654179504153),(1267,9798992004),(1268,76170886956420412210725060),(1269,47833453846550),(1270,563003283292266521),(1271,10134036505),(1272,29139004497928),(1273,15369732229),(1274,1134975281657356313),(1275,1135017065582354457),(1276,123151745278007),(1277,925756),(1278,4899151892),(1279,138551150108828),(1280,68727060938853),(1281,1126035161940942995),(1282,6641264763532747374617),(1283,810701265616691252),(1284,9445872511699845349538),(1285,810701265415249972),(1286,139104194666711),(1287,495452589698629654),(1288,1040457422433845300),(1289,16979828883),(1290,3691380767),(1291,62126098210833),(1292,5839020054),(1293,491537),(1294,1121523316177813670),(1295,423386198426705951),(1296,117657945956485),(1297,68725852823612),(1298,1040455223410835663),(1299,76171071437373599133704388),(1300,135254360244374),(1301,109960826658825),(1302,14905446623357811671084),(1303,60480052568102),(1304,1031445275578392782),(1305,1121531562515046584),(1306,9298226493820153667780),(1307,7895895594564756512854),(1308,463922444504735782),(1309,1044962122512392367),(1310,136904701452472),(1311,69521019982603230599364742),(1312,60480052314167),(1313,6789217068524942598277),(1314,67627347927110),(1315,68727060865104),(1316,905324690909896837),(1317,563017031214735420),(1318,576949881706115761722038304918),(1319,609133602644441476915337437209),(1320,14093983877),(1321,1605725),(1322,20771479608895015190356224149467529247),(1323,136904701681848),(1324,121510464503905),(1325,62127306473489),(1326,8523251547150365376687),(1327,116011832107030),(1328,88255274414896243519307780),(1329,1013431426019131444),(1330,9076843046387410083975),(1331,6913040431),(1332,9187528014429228294327),(1333,68726725247005),(1334,7932987261437885997188),(1335,9187491968584946090036),(1336,463918595878494230),(1337,100063075033111),(1338,495452589698654246),(1339,123709488251015),(1340,1031425481885761669),(1341,1153058960070008895),(1342,1013431426019295304),(1343,29140413743109),(1344,1677901829),(1345,123709488251030),(1346,117659959222405),(1347,1024045),(1348,1179697),(1349,77682081106389356502073497),(1350,508966136420106257),(1351,6789226077374270161046),(1352,8117414159882596360325),(1353,56631627399206),(1354,128107199135909),(1355,77380587359119061139497122),(1356,6494006103054195196039),(1357,16980386002),(1358,1135007172124975158),(1359,1135033560404377661),(1360,1135017067729715261),(1361,76170628575864652391309365),(1362,15302172813),(1363,74357424408493128867758280),(1364,136904768676024),(1365,68725987065885),(1366,140754468700333),(1367,9445872513899271258316),(1368,140754468544669),(1369,14647043593583743614985),(1370,8597128604234179608757),(1371,138001058799772),(1372,6789226075725002719382),(1373,3557163037),(1374,98966516506686),(1375,8486403092793753395252),(1376,1044961022396891300),(1377,7932955736241568268423),(1378,122407650373614628820762655),(1379,7583809553),(1380,574464933503090080909326614660),(1381,98966516506685),(1382,1013411082101039257),(1383,120957151789188),(1384,109963377180735),(1385,139103523578066),(1386,108309143920738),(1387,68723167977501),(1388,6752319063033396625460),(1389,30240126787613),(1390,62124823093265),(1391,1116958683184947225),(1392,14765670469),(1393,563012082606768181),(1394,1548336),(1395,62129319985199),(1396,563009333827960868),(1397,508960089106317320),(1398,62128917282893),(1399,887310291930628229),(1400,139104060407996),(1401,262474420603587145679784525828),(1402,1153060609338237118),(1403,131407545245744),(1404,130307430064260),(1405,11208532016),(1406,77682819007702244307738788),(1407,14647012062339038109700),(1408,123314603042287727034376258),(1409,117653515984944),(1410,3556974597),(1411,1121527164602982598),(1412,53332488708127),(1413,139104932700348),(1414,43985364615193),(1415,283757016315535368),(1416,77380476935315260978020374),(1417,990910120421015577),(1418,7584178224),(1419,563012082607030308),(1420,212945636025492529259076435972),(1421,222108462800925),(1422,1135030265091489948),(1423,6641516992599805034512),(1424,34088551653395),(1425,9150589481488167305336),(1426,8389492795),(1427,905307646935154704),(1428,307041168527758110209454997532),(1429,7674777890300112208007),(1430,98966516506641),(1431,56631426072631),(1432,9076766473643772092496),(1433,55528894177299),(1434,16980304029),(1435,968372882441314356),(1436,68723033915437),(1437,118211594543305),(1438,14942159953224739758086),(1439,1679539),(1440,508960089106317337),(1441,47832447205383),(1442,8389091383),(1443,563009333827764284),(1444,1002763471676183598563062243394),(1445,1720413),(1446,68725986951245),(1447,563012082607079492),(1448,138553766846531),(1449,16912310332),(1450,1010196855527141268650463993922),(1451,68725651243067),(1452,7449477167),(1453,68916889231292180689322141),(1454,436892599463755784),(1455,1648378493358686256),(1456,1126030763626258622),(1457,1761373),(1458,19949194611138482535448580),(1459,1010196854899879905402200621122),(1460,32038969469258819210256406),(1461,108312969494662),(1462,68725986926665),(1463,2271892346101135253292025345753104),(1464,1121523316177797284),(1465,8389091359),(1466,127008492937417),(1467,1026940575633997924),(1468,3726584616047455150086),(1469,3691192327),(1470,508960090045538321),(1471,55528558632965),(1472,2550308869),(1473,109406306467848),(1474,30239120154649),(1475,11207573512),(1476,11073355784),(1477,968389382095954055),(1478,56631627382820),(1479,563003285573984285),(1480,125358420066436),(1481,1787970838340345860),(1482,968383883128012852),(1483,76166901892176011747467286),(1484,37783470270965980770877486),(1485,14831853662),(1486,562979092895604761),(1487,8412697195593711812805),(1488,1026940575902449864),(1489,140754199961781),(1490,109963377180720),(1491,125351036969015),(1492,139104932954300),(1493,13422362679),(1494,53332622778385),(1495,9076798001593969074199),(1496,8389533725),(1497,1548401),(1498,1139547607204798626),(1499,6789217068525882196125),(1500,119860593524848),(1501,14362001463),(1502,10469490716),(1503,62129319632932),(1504,7583752223),(1505,14430052485),(1506,8389115933),(1507,100063947178013),(1508,47833654960135),(1509,14765301893),(1510,68726725247067),(1511,8523364146487838040226),(1512,8560226109437932347527),(1513,1044961021121691780),(1514,136347495424055),(1515,70126147164360480325681288),(1516,1026930678552764548),(1517,56628540227631),(1518,144296838723706290810476723457673614475268),(1519,1139528365549494324),(1520,53331683303455),(1521,8449626711987856973988),(1522,68725651431484),(1523,1121527164670107874),(1524,68727664902197),(1525,1076486768202145926),(1526,1121523313157775492),(1527,53332488675359),(1528,110514140446885),(1529,1139547610023387289),(1530,563012083211083824),(1531,9445872507299181199522),(1532,1843419),(1533,122601385640006),(1534,68723168157732),(1535,68727060545589),(1537,6789217058628868055173),(1538,633900867054688160109261545606),(1539,56629546967087),(1540,999917328870596761),(1541,828750302635237509),(1542,68727060471853),(1543,62128917282833),(1544,11953940559863398596612),(1545,9187514494832574906515),(1546,128106326491301),(1547,101165808427143),(1548,1026921882258391172),(1549,436899747228942367),(1550,62129789739081),(1551,9187550532977523703905),(1552,53332153073695),(1553,1121526065091354820),(1554,76473745677187069708615881),(1555,9187519006128649724039),(1556,1121527164602982497),(1557,17614177713508382658974751463701684228),(1558,563012082741321796),(1559,139104932839614),(1560,140754199945369),(1561,125908847050953),(1562,118210789040263),(1563,68725987041367),(1564,563012082338472009),(1565,122060220588185),(1566,9224480049372071608498),(1567,68727060865077),(1568,887312493034512518),(1569,29139004497942),(1570,122610245058756),(1571,1153052361591742654),(1572,14765596805),(1573,7895909108658213396501),(1574,7896017197252722999317),(1575,140754468610253),(1576,56631627382837),(1577,4899495944),(1578,262463237929012188375112933380),(1579,8560320690527531335812),(1580,74357129229057795260227609),(1581,9445854497296704569396),(1582,15369650377),(1583,1139548160517439645),(1584,1108003719927685270),(1585,16980582584),(1586,16980304077),(1587,140754200355017),(1588,62129789542417),(1589,68723033915428),(1590,101717040627765),(1591,68726255181877),(1592,127008023134415),(1593,136903627759766),(1594,507921),(1595,56628540252191),(1597,140754200355045),(1598,15369773261),(1599,16712007905),(1600,7932955736241568268438),(1601,135254830145734),(1602,1108007568553951367),(1603,130307430326444),(1604,136904097587335),(1606,925803),(1609,9445859002550767567054),(1610,262474118076966323544475885574),(1611,121509860581509),(1612,139102650998985),(1613,138003609215111),(1614,9224493560170953719986),(1615,15101214877),(1616,15369732297),(1617,1802387),(1619,14647012049144898576388),(1620,15369576595),(1621,16980410593),(1622,8523251547150365376678),(1624,1108007568822427783),(1625,1153058408234393753),(1626,7584202832),(1627,1071984270166999238),(1628,136904768413849),(1629,9187523502030621933720),(1630,15369691337),(1631,1121523862712123545),(1632,4161183773),(1633,16980476129),(1634,8707908163813707776172),(1635,123708883902597),(1636,4612235519709502054470),(1637,99516138307731),(1638,1013429776953188487),(1639,423386197889835030),(1640,423386197419876377),(1641,1751958533391613983),(1642,9335047858390890127381),(1643,1008928926910300366),(1644,563000534513369133),(1645,12027736547755672788998),(1646,136904298651829),(1647,508960090045882399),(1648,60451899299897103981346840),(1649,1677885457),(1650,116010826244260),(1651,1044961021792952484),(1653,1139548152262303824),(1654,1139548152262303761),(1655,51133398310982),(1656,9261373532570748764310),(1657,1153058410314768537),(1658,8389533741),(1659,68725986951197),(1660,4990064567963310287404148496711814),(1661,51132458672198),(1662,68177841807427),(1663,277330609134629154882717171756),(1664,463922444504588313),(1665,1153045214430617760),(1666,105007051874326),(1667,20771337532983820924986806187289886724),(1668,16980386007),(1669,490936345016475656),(1670,262470492037476336092465086468),(1671,56627264954375),(1672,32038969437719326892400646),(1673,463926292795433015),(1674,47833453633555),(1675,463918595274121235),(1676,125909182521501),(1677,495452590436966473),(1678,1013431975908974737),(1679,8116990778631300653126),(1680,391843405828882440),(1681,1108009218089869462),(1682,14698561693),(1684,609135717674208432355775103129),(1685,463918595744276548),(1686,3800466176181677580310),(1687,4612194980717128024093),(1688,563012082741321764),(1689,563012082606768164),(1690,563012082606833700),(1691,79171347423262),(1692,69823804902881143901438114),(1693,136904567234724),(1694,139104932970718),(1695,1121496923267866774),(1696,50033617788953),(1697,30830486416546749686530052),(1698,15235514564),(1699,6510329933),(1701,8560329705973458854023),(1702,9187550532426693943479),(1703,1026938368556441637),(1704,21761550277852453192908804),(1705,1319590975911280644),(1706,508967237542551600),(1707,1008926177124515936),(1708,18777495598732707600222072009180463110),(1709,136901546704992),(1710,436896997912944708),(1711,33551602487808252008824862),(1712,122060220588179),(1713,55528894382100),(1715,119687567288493311217205314),(1716,1031424932129742981),(1717,810733703223148636),(1718,9150125554644139302985),(1719,423386199231815705),(1720,55528894365704),(1721,3221397509),(1722,262474119257666047147497807878),(1723,56629010030645),(1724,56628540211208),(1725,123315045795675641727402050),(1726,1121522215726686392),(1727,9187514498681872695496),(1728,309519165997544756919495245870),(1729,56628540252182),(1730,1112514465776468149),(1731,9297992278594801811480),(1732,68727060545581),(1733,1153058959534121150),(1734,144296838723706290810587421937615168020501),(1736,51682885427219),(1737,1013398437112299536),(1738,1013431975908999325),(1739,100617461989529),(1740,1026921332502372484),(1741,1062975421309026341),(1742,262470492037476332793527459884),(1743,14429200478),(1745,68723637919792),(1747,83570400616521),(1748,463922444504735799),(1749,508966136890122311),(1750,40135395934233),(1752,62129655373895),(1754,1035941177416278183),(1755,279808000370424893023302664236),(1756,16712007864),(1757,29140279533576),(1758,8302016732799110881332),(1760,140754199961753),(1761,59380540940341),(1762,563012082741321781),(1763,761925),(1764,563003286044237904),(1765,4169428084752130842649),(1766,68723436593188),(1767,3691241489),(1768,53331481927688),(1769,495455339551694897),(1771,136904097587398),(1772,8597128604234179584178),(1773,3557138452),(1775,855784546461073558),(1776,15089828501747556081668),(1777,68727060275217),(1778,119989097659022580941733892),(1780,743162665576996924),(1781,563017031214809165),(1782,52232104517700),(1785,13429788191944442880044),(1786,1783483730783207455),(1787,68726725247027),(1791,47833655312391),(1792,76167972019532010070442038),(1793,5608319158497749573656),(1794,98530332314965985953374214),(1795,981897982156111924),(1797,1819512527802261548),(1798,16020148803903340054364164),(1799,981897982156128310),(1800,1135026966690889852),(1803,68726725247029),(1804,67623992074276),(1805,1819512527668027438),(1807,140752388079727),(1808,725163654659670032),(1810,1139534412461129885),(1811,391842306719981593),(1813,9445859000900963131591),(1815,1819512527667970077),(1816,77380587633858429484122274),(1818,508963388110798895),(1819,7583752239),(1822,62129319632904),(1824,1116958684795887703),(1825,9150616485492067344504),(1826,7047484998006234005660),(1827,139104932823228),(1828,9150598490336890331256),(1829,47832447000596),(1830,896268008732377110),(1832,76170886956420411942076580),(1834,4989943235330579381096770515427401),(1835,463924093772226582),(1836,62129655373872),(1837,61578489831447),(1838,139103724904655),(1839,1117016417612955768),(1840,815249950523097250),(1841,136901546606688),(1842,981896882443313287),(1843,232759023551496071958751133700),(1844,70126184003803232857030790),(1845,609126650177158998776142250116),(1849,7379521872338403491912),(1850,262474421489161483201370275844),(1852,1153058410315161801),(1853,7674732831760427630725),(1855,1116958684124225559),(1857,98967590576263),(1858,8707908163813707776177),(1859,1116958684124471349),(1860,1153058401321140248),(1861,454917440850173957),(1862,51683154124822),(1863,61579161493591),(1865,5838675975),(1866,508967235931922441),(1868,88859811120689798562496517),(1869,32040297639329678275895302),(1872,40135395950599),(1873,8302034753246343667857),(1874,139100570427549),(1877,828748653367795848),(1879,8560226109437932413063),(1880,508967235126427693),(1881,126451353837607),(1882,720660063086321797),(1883,136904701681871),(1884,1842034377115516977),(1885,436900845800972297),(1887,131399223476272),(1889,1076422439858675760),(1891,9187519006122944766025),(1892,15089828501747556081673),(1893,1139547611433074913),(1895,391843407708020761),(1896,1819512527668027441),(1898,508963389520404559),(1899,127008962584740),(1901,810695765172363287),(1903,10201038872),(1905,66498963746517840032841861),(1909,125908712800453),(1910,1116958684124618777),(1911,1117002666804437017),(1913,995381286066118684),(1914,1747451636101980164),(1915,1121523315573915849),(1916,108306794856473),(1917,14610330271414000951327),(1918,47833655205913),(1919,16980385993),(1921,8523301069145355100184),(1923,30240126787606),(1924,1076480171736342663),(1926,1802459),(1928,9150125545847375052825),(1929,74957828498608792896348185),(1931,90716957892709),(1932,1116992771199869015),(1935,900819986871140377),(1936,819740898182479925),(1937,83568722632727),(1939,463918595274366998),(1940,463918595274367001),(1942,8264843959346145959961),(1946,1035951066040688695),(1949,16980386011),(1951,504450990578311193),(1952,9445746397716005118153),(1957,65894242622850078675615876),(1963,507951),(1965,56631627620431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c63a891d0e91 0xbd42c388451786 0x21ac6c3867f0f52 0x235a33fc8e50206) (w 0x23942c3884514b2 0x361c041470b8f52 0x40c3e5870b0ffa 0xf5449080a08107)) (q (w 0x5744ff8b1d012e 0x2a945e58139097e 0x9a41358b6b0572 0x91c07580ef1ad2) (w 0x239427887fd111a 0x19fc041810f0222 0x3c415c8c4082bb 0x161c42283091256))) (q (q (w 0x4443d482f511ca 0x20e0ae867f0106 0x446076844f1505 0x9aa0aec35d0735) (w 0x432227c58d1e2e 0x2d3233fc1071d92 0x133c1d7870b9602 0x1f623e5cd7b09a6)) (q (w 0x1f6c1a18cbd19fe 0x13341f68b7508e2 0x13f41d6848509f2 0x1f745b184470c02) (w 0x205640a886b8fa6 0x1fc03c8ca30e51 0x2fbc3eb488d8fa6 0x1e3c115892d0976)))) (q (q (q (w 0x21c3ea81690fca 0x223424c87d3163e 0x3b5c57d855e911b 0x2512472c5690a3e) (w 0x347c449841f082e 0x17642218d1b040a 0x1f3c3ee887d1472 0xd24502491d8692)) (q (w 0x88c49649218ea2 0x1f3c31b86391732 0x1f643de8a4a925b 0x1b0c59e8ca10082) (w 0xbc406a83bb1326 0x2f143c782230452 0x1cc47518751129e 0x88e3e787dd1bc6))) (q (q (w 0x1c44a2c0870ea1 0x2f7c0b487d30c7a 0x281613e87e30fca 0x28143eb844715a5) (w 0x9f43f18bdf0a46 0x3be422e4a058fca 0x2dd464187d30686 0x1d442ff84e70976)) (q (w 0x271c2934a39810e 0x1dc451c87d712ea 0x2d7a293cb6314d6 0x1f7447786e90e42) (w 0xfbc116858d0f9e 0x18b24e3ca050a4a 0x18e40bc861d1a1a 0x28e62c68ae913ba))))) (q (q (q (q (w 0x187410481c90a59 0x216452583070ba6 0x14941168bf507de 0x109a0e4c58d12d6) (w 0x1aec37c8209158e 0x1e540e786e10dc6 0xb3c25482cd057e 0xfbc4e38a390392)) (q (w 0x25ac292822d17ea 0x16343ed85270faa 0x109e3e787dd140a 0xd0c1bc8b870ac5) (w 0x18b41bd81b68dc3 0x12a446789dd040a 0xdcc2bb86e10f2a 0xb3c15f82cd084e))) (q (q (w 0xfbc29289c70392 0x1f545fa896b0b5a 0x148c3e787dd0a4e 0x8b450287db0b1a) (w 0x73460f437b8c16 0x2d2c47485f30bde 0x328c394856b0bf2 0x12943b884991892)) (q (w 0x1a043e94427940a 0x8b4502858d084e 0x1c242d48750884f 0x319c3e980710a4f) (w 0x1f5c38486730ea2 0x1f6c5b187d5084e 0x1f52213c37b0fc6 0x1f4c53480710a4e)))) (q (q (q (w 0x31fc4598c670536 0x1f8c38487510ce6 0x15de1b18bd08a4f 0xe841c9851915a9) (w 0x3bdc25a8e0706b6 0x107c3e9856b11d2 0x1f8c502858d081a 0x149c3eb8d6b0ba2)) (q (w 0x8b4502858d084e 0x2fd21bdc7db06f6 0x1f5a213c58d1ba6 0x14946db88ef0396) (w 0xafc166896b084e 0x1a840e483231596 0xdec2c687cf0fba 0x23bc58041c9940a))) (q (q (w 0x107c4b5437b8b1a 0x149e76d8468884f 0x1f5a316c34516b9 0xf9c33985ad1aaa) (w 0x72411687d90c26 0x1f3479487db0fc2 0x1f621f3c1030536 0x1f842b686138392)) (q (w 0x1f4c2fb86170d03 0xf9e081829b07ce 0x1172370c9eb04ed 0x19cc28b46f9867a) (w 0x7cc09f4859886e 0x117444b8903038e 0x19cc73c8996827f 0x1c243a883e70bfa)))))) (q (q (q (q (q (w 0x7ce3f081c90fb2 0x7ce0f982b30fa9 0x1f5a159c60f1809 0x13340f983e79b3e) (w 0x265e0e487e08e13 0xce414d8d610e51 0x1f840e487d91afa 0xd86043870906c2)) (q (w 0xce44e3c9970fb1 0x11cc30b829b14da 0x1c242fd87ab06c2 0xce6340892b010e) (w 0xce619c860b1729 0x7cc3eb89850fc1 0xdd43eb436180e2 0xc8c529836103e6))) (q (q (w 0x11540c48ce686c3 0x315c01789388313 0xc2c1ce84590bde 0x1a040e487d90312) (w 0xd843e987e10313 0x1f5c20f8b0d0646 0x6221b0c7e103e6 0x1f4c3f081c90d52)) (q (w 0x11721b0c3610313 0x15b419a839d0616 0x34ba1bac05d138e 0x3aac3b84709859e) (w 0x107c02e827d19ee 0x1bc39881f30fae 0x1d443f083750fa6 0x176c597493986c2)))) (q (q (q (w 0x1f6c55f84fe93d7 0x54408b80c90202 0x24e44938cf70ee2 0x1f8420f806f0e62) (w 0x9f402e83750fa6 0xce43ea81f30fae 0x1f6a080c3610ea2 0xdd649381011c7a)) (q (w 0x3b0c614493986c2 0x8b40f987d71272 0x1aa249cc1c90fb2 0xf5c16d46a98392) (w 0x308c4ac89e903e2 0x16dc35482db96e2 0x9f4315851f1852 0x1f6419c81f30fae))) (q (q (w 0xd843a886810392 0xd8449c87d306ea 0x4044c2427d8fc2 0x295c55f81f30fae) (w 0xce43ea827d138e 0x4063f0818906e6 0x1ca20c4cbc90d11 0x72c59641f38342)) (q (w 0x45c03d80310e62 0xce602e810a84fb 0x16a21b0c5e10cd9 0x2fec336437580ba) (w 0x381a1ebc5eb0882 0x25b22d4ceeb17c6 0x34e44b782a30882 0x6040da818b015e))))) (q (q (q (q (w 0x147c2a1827102de 0xa8e20f8cf6815f 0x1a060e9897d12dd 0x265c2a187cf0d71) (w 0x1aa63a887d50fc2 0xcd44728af70a71 0x8b435487d30ad2 0x1f6428f86070fc2)) (q (w 0x289c29c46a9932e 0x1f8c5ef833508ba 0x1f6428f85690202 0x136407346b9932e) (w 0x3564233846300d2 0x29c6ff895506fe 0x257c4ac87290646 0x6841b683b107d2))) (q (q (w 0x1f7465b855f0686 0x9c428f86070f9e 0x1f543e98bdf0fc2 0x2b62073c1010fc6) (w 0x8644a085e1124a 0x40c07385570a3e 0x1f641a183d70d52 0x181c3ea86b9132e)) (q (w 0x362c271867687af 0x3bc0a785e10cda 0xf5c1b680130016 0x39c5ef86070aae) (w 0x40c35c81010fc6 0x39e4cb87d90d52 0x18942d4822d128d 0x1ca42258a030d02)))) (q (q (q (w 0x6740c587ab0fc2 0x181c07385650342 0x53e4cb87d90a3e 0x18944be81810b51) (w 0x31f433b43d78f56 0xf5c6c58bdf1c0e 0x39c2b2819d029e 0x147c08087e30c0e)) (q (w 0x31122abc9970fb2 0xf5c33685570892 0x15940ce814f067e 0x1f6428f860701ce) (w 0x24d43eb414f932e 0x15ca1ebc4cd09d2 0x25f422d81810932 0xf5c33685eb0c36))) (q (q (w 0x5f21ebc7ab067e 0x6dc03480631aa6 0x1a040ea822d0366 0xf5c39480a70896) (w 0x62c0ce81a1029e 0x1eac3f080e70aca 0x2f7c3f286070f9e 0x1f8c35c87d30a3e)) (q (w 0x18e4cb87d90202 0x280c31282831c0d 0x181c0d085550e52 0x125a073c5b70a3e) (w 0x298c47b89ab024a 0x355439880750fae 0x280c1168c690e52 0x1a040e380e70bc2))))))) (q (q (q (q (q (q (w 0x1f6428f86070f56 0x16dc2dc85ad132e 0x1ae43e980630fc2 0xa42073c6a915b2) (w 0x39c2f9844b03e6 0x39e354860715b2 0xcfc29c83e113e5 0xe474a80ae824b)) (q (w 0x32b4064811308ce 0x79c09285551bbe 0x17cc22084491c0e 0x16b428f87dd0f56) (w 0x1aa43ea87d30fc2 0xdb44cb87d9067e 0x18c2db80e70016 0x39c19f84590d72))) (q (q (w 0x271a031c9970fb2 0x188433b40af9422 0x18e057806281cf 0x18e03182ed08dd) (w 0x12643ea84f31239 0x1f545f78c21010e 0x2dcc3b240af810e 0x30cc22e87d90646)) (q (w 0x351c24c849b1126 0x1f3c3ee8bef1842 0x4043f18bdf0fca 0x1f4c04387d509aa) (w 0x1f6c3a8878f015e 0x2aac08f40af80c6 0x3541dd83510a56 0x295208fc88909aa)))) (q (q (q (w 0xeb420984d10836 0x2d8c43584f909fa 0x1f745b9811f0faa 0x1f4c0b487e50f9e) (w 0x224c1d7411f8fb6 0x53e18d84fc824b 0x1e3a0cec4a5059e 0x1f5c0578063023e)) (q (w 0x47c59b87d4823f 0x40c08f89210fae 0x18c3ed87d7015e 0x12a41f286ec815f) (w 0x1e3a08fcd1708fe 0x1f3c3ee811f09b6 0xd2467d80af09e2 0x18c3ed8b630faa))) (q (q (w 0xc3c04d8730823f 0x12a428882cf02ae 0xdf46f6837f081a 0x47c3a8894d0646) (w 0x2bc27887cf0fba 0x1f9423f8499099a 0x1f541a48cfb17be 0x1f6c08087e316c6)) (q (w 0x12e4283409b80c6 0x2afc64187d4823f 0x7fc2a641a18686 0x756603830d03f6) (w 0x2f1431b82ed0aa5 0x115c25d87711596 0x1f6c1b9809b0342 0x133408f87e500c6))))) (q (q (q (q (w 0x26e3d58603015e 0xc240fe81470381 0x1ef424283ad061e 0x261c56587d50c6e) (w 0x1f7424c8a630976 0x1f9404d87d304e2 0x180c05784cd023e 0x2b845a741a18f56)) (q (w 0x30cc3ec87e10a36 0x1f9404d87d30342 0x180c05784cd023e 0x68603187db0f56) (w 0x1f820f9cc33138d 0xc3c18481fd1732 0x2b2c31b86390f9e 0xfcc0f984990976))) (q (q (w 0x1f9404d87d30342 0x180c05784cd023e 0x2b2c496409b8f56 0x126453184bb07d2) (w 0x1f4c61986128343 0x2bc3f081a10fc2 0x1f8c0438bdf0fca 0x298c46b41f38202)) (q (w 0x2ac0a541fb930e 0x18455983e90126 0x7ec3e9836f00da 0xeb43e086c30d2e) (w 0x41c0858b7303aa 0x1e3c08f83430fca 0x139c53b84710192 0x1f743d58b630a02)))) (q (q (q (w 0x180c03187db0f9e 0x47e3a8809b015e 0x18c3ed8edb111d 0x16b40c583608297) (w 0x7ee30185470a96 0x149c1a183750729 0x26c3ea814b0fa6 0xf8a0ffc751023e)) (q (w 0x1f82141c7d90a36 0xa0c19181ff0872 0x2bc0a587d318ba 0x1f943ea87510136) (w 0x18c3ed811f17be 0x39d208fc1010fc6 0x22341ca414b9502 0x2afc1a4832f0866))) (q (q (w 0x2bc03187db0686 0x7fe08f80870faa 0x16643f0858d1339 0x118c45885d50886) (w 0x26ac1e187d903fe 0x1f3c27184e91c0e 0x2bc04d80630fb6 0x21c5ef87e50faa)) (q (w 0x2be08087e3023e 0x1764064871d03f5 0x7cc1a4887d111e 0x2bc3ea809b0fc2) (w 0x47c04380630fb6 0x9f42298c568137 0x1cc40ab8dbd0a22 0x11241b985750846)))))) (q (q (q (q (q (w 0x1f8c2238bdf0fca 0x1f840e487d90202 0x2b2c0d08222815f 0x1f4c0cc88f70ee2) (w 0x119c26680c9015e 0x112c22087ab08c6 0x111c5ef87e50faa 0x1f8c03187e10136)) (q (w 0xc2c1ca40af8202 0x15ba08fcc49066e 0x3abc0d0c395066a 0x66408f8729199a) (w 0x1eac0578343157e 0x112422580630202 0x2be04d84470faa 0xe5419183350505))) (q (q (w 0x119c1a18449199a 0x2f7c0648a710fa6 0x26c22084470faa 0x4043f180630fb6) (w 0x2b2c1858222823f 0xcdc3e883950ee2 0x112c3f0811f0e52 0x119c1a18465099a)) (q (w 0x1f940648a710fa6 0x110422387d517be 0x4043f187db0136 0x1d44064833900c6) (w 0xa8451f411f815e 0xa8447c41c98016 0x1eac0e48729009a 0x26c22580630202)))) (q (q (q (w 0xe6a0e4c11f015e 0x1eac1508e6b0342 0x2bc03185f30bca 0x1ca466681c90202) (w 0x68604d84490896 0x2af417682a10515 0x17cc2f281a10fa2 0x26c2238bdf0fca)) (q (w 0x47c08087e3015e 0x1f4c76d8a70823f 0x1f543a88441023e 0x26c22380630fb6) (w 0x281c43e40af815e 0x1f5422080630fb6 0x2bc3eb809b088e 0x6865298bee823f))) (q (q (w 0xc8c19a87650fb1 0x2fbc0d08d470936 0x21fc3c784d516e6 0x2bc3eb811f0fa6) (w 0x111c3ea8bdf0fca 0x1f3c3ee809b0882 0x18c3ed81010fc6 0x354295814a80c7)) (q (w 0x1a0a04dc4d51112 0xac0dc40af85e6 0x1654113411f804a 0x104c26984f48297) (w 0x1f5c03184b08343 0x7241f387d48393 0x5a450587d283e7 0x7243ea8b630fae))))) (q (q (q (q (w 0x34c12288ae82d3 0x1e3a0ffc8b5119e 0x7fc0f987d709a2 0x1f343e787dd082e) (w 0x12140f984fd07da 0x1d440b487e5075a 0x1f5c0e487d516c6 0x1b141bd41f380c6)) (q (w 0x205465e8e370fb2 0x12141d681f30fa6 0x2d8c27e81690fca 0x1f543e687cf0fba) (w 0x21c3eb80630392 0x2f7a043c1c90faa 0x21c08087e3141a 0x21ec069891a82d3))) (q (q (w 0x328c0a9813e8393 0x36f43988de30ee2 0x2f7c3f28087120e 0xc2c08087e30fc2) (w 0x10b44838e06827f 0x21c03687d30866 0x4fc3a887d501b6 0x36f2036c0630f9a)) (q (w 0x21c0368731120e 0x1f3468e82ac80db 0x21c5ef87e500c6 0x1b608087e300da) (w 0x1b426683bf0f1d 0x1b63ea80630f9a 0x18c3e68a170f1d 0x1b603687310fc2)))) (q (q (q (w 0x1e3c17a8d8916d1 0x2961dc80a48203 0x1f343e787dd0201 0x1b44a287e100c6) (w 0xc241658b688203 0x18c3e687cf0fba 0x16141768771128a 0x21c03681010fca)) (q (w 0x16140b482151c4a 0x21c3d581010fca 0x324280406380da 0x18e043806d00c6) (w 0x1b66b48651051d 0x20ea043c18d0551 0xf2c4d441019386 0x138c27486f2827f))) (q (q (w 0x7ce0668bdc82d3 0x34320ffcb8102bd 0x26943a442158052 0x17fc31286668447) (w 0x9160d88834844f 0x209213ec2930e69 0x13b459142838012 0xa8619989e6851f)) (q (w 0x300a154c4b70df1 0x90c1d9410f821e 0xab661880628487 0x1894275812311a9) (w 0xc2e1618b568247 0x279a18dc4991275 0xce61c5811700f2 0xd4630084eb1149)))))))) (q (q (q (q (q (q (q (w 0x24aa103c4b7040d 0x314443143619882 0x26c6a1437590b6 0x13ec6a383eb0082) (w 0x42c26a8c371112 0x2443b40419502 0x16402683948717 0x3dc07a89e680b3)) (q (w 0xeb625d8ca281ef 0x2bca1acc3590aa1 0x20c3b543b3823e 0xf5e004883a877f) (w 0x20e21f1c009106d 0xf3419543e78012 0x1e42195c483171a 0x2dc221cc41f1842))) (q (q (w 0x6142b3851f1ca2 0x14ec0fa813a88df 0x28d4611413b9106 0x1e4a0fac567066a) (w 0x7d43f58c7b1d8e 0x15419944858ff2 0x22f4242405586d6 0x3b1c42043338ace)) (q (w 0x352c4b8836b904a 0x308a242c5670a3e 0x27cc4af833f07c2 0x279c24bc5670a3e) (w 0x17e450184850963 0x159c28f8c1f0caa 0x26644ed448598f6 0x125c50189e71a96)))) (q (q (q (w 0x6403185f9090a 0x159c28f8c1f0caa 0x262c41a448598f6 0x159c28f8d4b184e) (w 0x280c25844f390ee 0x13cc258c51f0bf2 0x147c60f8655090a 0x12c2242cc7b0ace)) (q (w 0x31ec28f8c1f0caa 0x352c67044b18ace 0x12143b3822d0962 0x147c60f85ad1972) (w 0x32e43b544858ace 0x13ce2d58cc48963 0xdaa283cec71069 0x5ac00c84850212))) (q (q (w 0x147c2fc8cb9184a 0xdae19984850ace 0x12164298999109d 0x18c2b388bd0ce6) (w 0x214a293cc7b0032 0x269c413454781f6 0xccc1b585268a9b 0x18a42458c9c8667)) (q (w 0x2fc05b818886d7 0x62638683af020e 0x122e36988d70fd9 0x126425d8a6b0ee5) (w 0x122e3f8858d0916 0x1fe43f887c90fde 0x328c2c445278666 0x12644ee45519892))))) (q (q (q (q (w 0x154e19987f10aa2 0x155e1998c3f0fe1 0x2b7439988cb0aed 0x115c25a8e0e8abf) (w 0x23a42f885f30742 0x5bc2af85528ae7 0xae454e857304da 0x18ac2ab806313f6)) (q (w 0xccc3f887f90b1a 0x154e29387eb0ad6 0x155e136816f0a59 0x27ec15c8a9d0ae6) (w 0x40c2a985d30536 0x1fc43fc858d0c56 0x149c3f5856b0666 0x149c45f87fc8a4f))) (q (q (w 0xc38f87ee8aa7 0xccc2a9847d0536 0x149e29387fd0206 0x30fc3fe88bf08f9) (w 0x154e19987f10ff2 0x1ff459a89330ee5 0x157e3f887f9187e 0x15ce2db83650ddd)) (q (w 0x249c2a9855f0fd9 0x194a293c3330a4e 0x291c3fe44c18982 0x2bbc495455398c6) (w 0x157e51e83330b66 0x107c19985530fe1 0x28f43f587f90fde 0x122c3f545538a4e)))) (q (q (q (w 0x18643fe87f9147a 0x122e19985270aa6 0x18c2458a8b0ea5 0x185430b87fd187e) (w 0x1fe429385530c32 0x3c19985f90fe2 0x22ca293ccdd0917 0x30fc0314553852e)) (q (w 0x16a616686c48b33 0x25a425d8bcb1831 0x26640318247052a 0x31fa2f0c48b0666) (w 0x30fc3bf46078ad6 0x186e16a89fa8c27 0x178419986138c26 0x3b2a293c52700c6))) (q (q (w 0x3ea2f0c5f914d2 0x149e29386258e3e 0x2fcc08485e11081 0xc6e18d88848bc3) (w 0x178407d86298592 0x149c66e885b00c6 0x1e1a293c48b0666 0xbfc52e89b31556)) (q (w 0x1e9426a8bb50106 0x26fc54780f31082 0x213c007876711c6 0x29722f0c247052a) (w 0x28f44a446538602 0xc14a8e5b0d07 0x11f22f0c5e1109e 0x87428146a9947a)))))) (q (q (q (q (q (w 0x1ae65b9830f044a 0x1784031862910b5 0x1b4e43b848b0a4e 0x1ae2377c3330d52) (w 0x3dc15046b989aa 0x157e079855e8543 0x1b4a379c62910ed 0x157c24546d38666)) (q (w 0x27c447087868abf 0x111c2af876700e2 0x18c3698a3d1062 0xccc24585270bc2) (w 0x2932369c6ef1082 0xa8607b82a1049e 0x243c24484051771 0x111c22b8b751a9a))) (q (q (w 0x1e1c26386f2880b 0x1014418807113e2 0x1016223885b08ae 0x1bca244c5ef1a95) (w 0x1d9c202884105ba 0x178403186d3052e 0x149c245833310b6 0x217c3e48834880b)) (q (w 0x1f2441c45e19332 0x18c2f08109104a 0xa5414b84050bc3 0x1daa369c3330916) (w 0x1d7c3ad8c3f0212 0x101419986d30ddf 0x122c14a8063052e 0x1bce6f087ca8da7)))) (q (q (q (w 0x1be6344805f0371 0x13ec24c840d1ded 0xe9c27e472989f2 0x133c2698b01075e) (w 0xb7443886f90e52 0x5dc05b80bf045a 0x115a1d3c063187e 0x313426385510912)) (q (w 0xa5c61f83a7108a 0xe9e14a80630ad6 0x217a244c6890f95 0xe9c41c82dd1332) (w 0xe9e14a8063052e 0x200c61f82dd1041 0x1ea237cc0631016 0x1ca62bb840d1842))) (q (q (w 0x12d4262812f1c21 0x1d2402e87290aa2 0x2434671810d1012 0x18c16e856b10be) (w 0x1f2a394c295052e 0x266439447318cfe 0x2c62394c29500c6 0x41c1868c5504ba)) (q (w 0x24341628915045a 0x20e4086805f00ca 0x1be41d387291a9e 0x18c14b84050666) (w 0x1bbc369848b052a 0x18c14b84050666 0x1d2a12ec48b052a 0x30fc3b582c7166a))))) (q (q (q (q (w 0x9742a788010ebe 0xccc3af829500c6 0xe9e2458297080a 0x1b4e15c858b1751) (w 0x1dfa377c90d0eae 0x1bbe11686ef1576 0x24ac3bc83231681 0x19bc63386ef017a)) (q (w 0x18c2028333166a 0xe9c12e848b052a 0x20a461f8834874f 0x1b345b189750ddf) (w 0xa54031825d074e 0x976199848b080a 0x107c1d3c9ef1661 0x11dc09b86aa8d9b))) (q (q (w 0x17e422388d10eaa 0x2ba209bc25d0916 0x12644b4806302ee 0x1634223803708ae) (w 0x318c3b546ab8ebe 0x4dc07980f70d56 0x974202848b0666 0x1be600180628d57)) (q (w 0x25a21d3c447074d 0x318c3774729806e 0x1d4420f83a68ea3 0x10142fc872900c6) (w 0x122c09b80f70d56 0x4de199825d147a 0x4dc20281030bc1 0x1bba1d3c33304a6)))) (q (q (q (w 0x21122f0c82508fa 0x5443a446ab987e 0x18f402e806f023a 0x318c61f876b107e) (w 0xccc12e81370bc2 0x1622377c3a7080a 0x47460b80eb00f6 0x1cfa03dc1511a7e)) (q (w 0x33dc3bf807b1436 0x20e423e885f0592 0x178420f86ef0ebe 0x122c12e8137074e) (w 0x97451e84050666 0x20a4151877e874f 0x17862528a6a8b13 0x16342f087c90ef1))) (q (q (w 0x1bbc384874a8ddf 0x155433645898b12 0x2f2c14484bf19ae 0x366465c8e45156e) (w 0x28f45db85891b2e 0x2ed412386530bf2 0x28f44fb4555801e 0x3c5da8555077e)) (q (w 0x28f421388248aab 0x155441c88450b1a 0x4dc1d38063176a 0x122c007833304ba) (w 0x25a209bc4050a4e 0x211c47182b91bd2 0x974354885284bb 0x1ca4150425d906e))))))) (q (q (q (q (q (q (w 0x97612e84471552 0x20dc23e8c3f0a8d 0x211c12e80630abe 0xccc2458405147a) (w 0x1662150c1370a4e 0x211c202848b04ba 0xe9e2938333026e 0x20dc59a89130ef9)) (q (w 0x1d741d388530212 0x122c12e80630542 0x4dc1998847080a 0x153c400425d8a4e) (w 0x2cd43be42a180c6 0x4241508836874f 0xa860318c3f10a6 0x20dc15082c7074d))) (q (q (w 0x18c61f88530212 0x211c12e8297052a 0x122c2938405026e 0x26cc0a141378666) (w 0xa8631487f084bb 0xcce41a81091049 0x115a1d3c2c91275 0x92c1364405992e)) (q (w 0x122e164890a884f 0x45c75a8075063d 0x149e2678e8c80eb 0x1556191858d1361) (w 0x18e22afc4051721 0x42c55986ed0b36 0xb340df84a5016a 0x16667018758837f)))) (q (q (q (w 0x279a2cdc2c910f5 0xf4c39246a981e2 0x254a1e9cd030a2e 0x9b43a5816f02aa) (w 0xf4c76f82b9059e 0x115c22e85f30892 0x1d9c3af8c3f00c6 0x12ec535874a87a7)) (q (w 0x1d7c2c683d30932 0x14c430386730ece 0x199a1e9c71f0ed6 0xbcc391462f8c5e) (w 0x9dc121827a8e13 0x1d72121c2710d26 0x16dc62343d387a6 0x30fc2df85468e53))) (q (q (w 0x139c3ce87a50f32 0x1e7431787a48b7f 0x16fc61785470592 0x31ec17a8cf300c6) (w 0xbb409b85f90ce6 0x16fe1e9813713f2 0x213a317cc0b17d9 0x1e8a3a8c5bf123e)) (q (w 0x151c3b2c2c90476 0x1d4409b85bf0e3e 0x1aa635486568b7f 0xa6445c8a8b19e5) (w 0x1d442fc85bf00c6 0x3021e9c16507a6 0x9c434980871686 0x18a060c1770476))))) (q (q (q (q (w 0x22e416d436186c2 0xb6e28f85f90ad6 0x9c434982d31a0d 0xb6a3a8c2590b7f) (w 0x9423b8ceb7066a 0x169c7414251838e 0x2dc44ac85131172 0x147c2b38eb71846)) (q (w 0x144e09b82710bf2 0x25c21d82350239 0x27fc119800b006a 0xf6c638855f14a2) (w 0x235c2238ab517da 0x190452b83d309e2 0x1aa40768656806b 0x8ce32d8497012f))) (q (q (w 0x1d6a126c3b50499 0x18ac0fa83d30b32 0x17c428c8556876b 0x112469243a18742) (w 0x1c945d983a087b7 0x18c2c688e907b6 0x10ee2b5875f187e 0x10ec2abcbb10e95)) (q (w 0x2d1c2cb8d328877 0x10ec2cc45978b1a 0x1d9c3ad83d3076a 0x7ae0f58e84876b) (w 0x17e445c851d1389 0x18a21dc5670a3e 0x9440e645999996 0x17e465f846f04a3)))) (q (q (q (w 0x159c28f813704e2 0x169e00983d31852 0x4dc0bf8bfd00c5 0x22e40c245f182de) (w 0x18ac2fc85a70be2 0x398432c45a78ace 0x33e45f345f18b72 0x190609b82710bf2)) (q (w 0x2a62317c2990c5d 0xd8c50e843f02a2 0x159c28f85f914ca 0xe240508494887f) (w 0x10fc1db8217070a 0xb6c19884f303d6 0x20bc0318eb70592 0x17e451e843b1172))) (q (q (w 0x18ac278813704e2 0x30a42b3851f076a 0xec412641eb87a6 0x33e400585a71172) (w 0x4dc13885f903d6 0x30a42b3851f076a 0x17e445c41eb87a6 0x216a10bc567076a)) (q (w 0x28f44148c21083e 0xbd409880630532 0xf4c09b81eb0f3a 0x85c41c41eb876a) (w 0x7ac3cc421783d6 0x93417a8bfe849b 0x7ac10b80631082 0x2f0409b41eb826e)))))) (q (q (q (q (q (w 0x9363cc8841042f 0x2a5216dc96717d1 0x167c13786170be6 0x28f42fc89fb0572) (w 0x31bc03183b50532 0x18ba198c1eb026e 0x10843c3874502a2 0x28f44188c21171e)) (q (w 0x31bc3d280630532 0x9340f583b507a6 0x24aa0f5c331026e 0xd614c8a3d006a) (w 0x18ac3d2899900c6 0x30a198c74d03d6 0xd40f54385894a 0x85c19840358c56))) (q (q (w 0x30a41198c7a842f 0x1d9c1e9862b02ca 0x18a0f5c1eb042e 0x7ac42d8c6f006a) (w 0xd609b82170ece 0x8b458582b9060d 0x13ac65882b283d7 0x2e9c0f54217889a)) (q (w 0x319c10b857316ee 0x26dc63188bd0c42 0x4dc2fc885f10b6 0x22f411941eb806a) (w 0x7ac2b38c2918f6 0x9420f5c16507a6 0x1904237833b0026 0x22f43b884970a26)))) (q (q (q (w 0x4dc13885f91172 0xf4c61485670a3e 0x20e44db84f6842f 0xd40f5821710be) (w 0x9241b5872483d7 0x256c71881d31616 0x23c42dc829b1122 0x30a475b86210cde)) (q (w 0x1d7c3b5851f0ace 0xf4c09b827103d6 0x1ea20b2c03502ca 0x20d442281eb99be) (w 0x85e1e9803510ee 0x148c2238c710abd 0x18c43b89330f16 0x85c01a81650106))) (q (q (w 0x8ce0cf8d38842f 0x31942598c71173d 0x148c223892b11ae 0x1dea128c21702ca) (w 0xf744998331898e 0x210401a85f918b6 0x85c128847d0cde 0x318210bc1650a46)) (q (w 0x2c008825181f2 0x319446b8b910966 0x4dc13885f9046e 0x1dac23e875b088e) (w 0x85c0b28523006a 0x26ea1b5c8bf042f 0xd6c2db85630316 0x1e2c1ed88e91c22))))) (q (q (q (q (w 0x20c03188771266 0x59401a836b0ed6 0x193201ac2170ad6 0x33341924165859e) (w 0x210210bc433085a 0x9b415c89fb13a2 0xf541ce805d005e 0xc7c1db835b0022)) (q (w 0x15ac01a813704e2 0x111c22485ef0be6 0xc7e00784530896 0xc961b18a650731) (w 0xc7a1b5c0111e95 0x15ac2f78453064a 0x3c18e431f8bf2 0xd408180fc864b))) (q (q (w 0x29aa1c4c13704e2 0x1df442783b58b1a 0x123c1c48cca87a7 0x116419783250036) (w 0x11e41ad835f06c6 0xf4c2a34421863e 0xf4e24c84b3096a 0x182c25f862b1181)) (q (w 0xf4c00d83730a86 0x24f41978335108e 0x16340e283a08877 0x211c2a3856b109e) (w 0x10ec263893d066a 0x211c1e9801b0932 0x71649e832f066a 0x24f419a80030069)))) (q (q (q (w 0x10ee1678bbc8743 0x15ec43885e10f05 0xe2622f8388887f 0x68c21381c317e1) (w 0x16dc0748563026a 0x1a2c249801b0cde 0xcbc0e283a10712 0x4dc1388013127a)) (q (w 0x108418f856b18ce 0x10342bb8d36826b 0x15ac24c858709fa 0xc7c23c89e7026e) (w 0x70e0318607026a 0xd433781f50005 0x70e03181c318ce 0x2a242ae85e90621))) (q (q (w 0xfec21783fd038b 0x15ac2fc83d5002e 0x5c2db85628713 0xe4c1cd832f009a) (w 0x211a1c4c56b0712 0xe2425983d303ea 0x108409a81c30e4e 0x181c031831f08f2)) (q (w 0xcbc2db8016826b 0x15842b185ef08aa 0x70e2b58f0d0bf2 0x3c241fd812f0389) (w 0xe6c4738399002e 0x17e42b581c3009a 0x3c242ae412f9e1a 0x115c22e85ef0892))))))))) (q (q (q (q (q (q (q (q (w 0x4bc19083b68387 0x4dc1388c491946 0x4bc1b18324825f 0x4be09a8ca31892) (w 0x10042a682b3183d 0x33941b6832307fe 0x17ac2f7844708ba 0xd0c4f384571796)) (q (w 0x4d665180350bf2 0x19942b2820f0345 0xcf430780110b6e 0x112422e8ce50426) (w 0x115c5e585eb0bde 0x4d409b82710bf2 0xa09acca313ce 0x2c5c841a39c96))) (q (q (w 0x7d62b38135038b 0x8ca109c533026d 0x544d982df05b2 0x30540e381288467) (w 0xf7c119814104da 0x2c651845d0682 0x8ce21d83088283 0x1624119897b0f0d)) (q (w 0x8ce08182710d26 0x20c43c3870d037d 0x9142c48c370466 0xc21f81a301b6) (w 0x68e08182710d26 0x68e0d1847d0005 0x17cc22482130282 0xec01a813703ea)))) (q (q (q (w 0x4da0dfc567026a 0x2e420d1c0350346 0x2c2b381bf0bde 0x2e1c2b041bf826a) (w 0x213c1168b910bde 0xd441380710016 0x7d60df85f9026a 0x7940508a2b0215)) (q (w 0x1444d9826d030e 0xf7c2b08a65033e 0x70c2f985ef0682 0x36c0d18b9108ba) (w 0xd409b81f50006 0x4d401d800b002a 0x73200ac1bf0bf2 0x115c2f9845d0676))) (q (q (w 0x17e400a851f160e 0x3bac22e4015826a 0x153433d80028143 0xda422480a10646) (w 0x110400a8343026a 0x115c22e8035026e 0x28611781b8802b 0x115a09ac5310029)) (q (w 0x2c0a0cfc0150d36 0x68e116813709ce 0x2684287840d0ba1 0x4d411681a30b66) (w 0x16cc42080150ce6 0x33443b641a3826a 0x17bc7268140837f 0x5065c88b3f0882))))) (q (q (q (q (w 0x36c0a0894f037d 0x8b426684e312f2 0x143c168845c8283 0x6fe00a8673026a) (w 0x68c09a814118fd 0x4dc01a84f10a8e 0x50600a8ca313ce 0x13340a08cd10f49)) (q (w 0x151c09b81a3037e 0x5427880350e3e 0x11741548b9e8283 0x67c0a084570892) (w 0x18c0978135002a 0x115c5e58ce4802b 0x506167877a826b 0x1454205809502b1))) (q (q (w 0x27c0f4808e833f 0xbac331408f8146 0x9c42fc869b0e52 0x13a42db8977026e) (w 0x27e33984b90976 0x27c0d1c01713c5 0x12b43398c7b046e 0xc41b409f896e)) (q (w 0x1df41da8d5a837f 0x70e52b8975108e 0x213c00180db0d05 0x126401a81370386) (w 0x295c0978015013e 0x11f441a41c380c6 0x20a441880030dde 0xd452b81c3104e)))) (q (q (q (w 0x18c0978015013e 0x20c437788348007 0x151a0e1c8271052 0x213c423877d076a) (w 0xd40e181371136 0x31840e280f88387 0x130c0df81a3088e 0x8dc0e1847d0966)) (q (w 0x27c24c81030bf2 0x3e609b8271006a 0x6e42a3816f15f9 0x1df4038822d1762) (w 0xd404f8827109e 0x3e463d85670a3e 0x114c1318c3c8387 0x18ec3218c230a76))) (q (q (w 0x7162b3851f0bf2 0x73422483e104c9 0x147c0bf82630be2 0x141c2f08778839b) (w 0x3bf442041e59d8e 0xd409b81e51062 0x33e40e6853b0b16 0x3c09b82710bf2)) (q (w 0x30a40e285670a3e 0x279c1258c3c839b 0x19540e68c89088e 0x17e40e18c290cb6) (w 0x71424b809f097e 0x5400180f918f6 0x3baa001c063025e 0x147c2b389591d6e)))))) (q (q (q (q (q (w 0x1e943e4879c81f3 0x14cc2c381c38f2e 0x4dc2298c71037e 0x3e411b81a3006a) (w 0x27c26384b5098a 0x14cc5f781c2838b 0xd40e2892b037e 0x12d426280f9026e)) (q (w 0x27e24c809f098e 0x198c44a85ed1bb1 0x5404f800281f3 0x68a001c12f00c6) (w 0x133c6e440158036 0x4be00b836a813f 0x22b450485a302d1 0x18520d1c6750f6e))) (q (q (w 0x4dc13885f90536 0xc12980350206 0x130c00a41bf8cde 0x22ac00141c38966) (w 0x252a0e2c035026e 0x94c08182710bf2 0x15ac01a81370006 0x7962198014839b)) (q (w 0x9e20f4c0bf1ac5 0x2e7a0fac23b0ea2 0x116425684b71dd6 0x111c51281cd11ae) (w 0x1d5405881668427 0x31ec32c865b1912 0x6fc28f84971852 0x94420240b1888e)))) (q (q (q (w 0x9c42fc800d0016 0x111c01a8103026e 0x111c0e68b9082cf 0x2c443b423382ce) (w 0x6fc3c581bf0466 0x328c262801a8163 0x32ea119c9e713aa 0x94c08182710ace)) (q (w 0x8de01a81370006 0x1e740018b631369 0x2c409b82f50f4a 0x71405882370262) (w 0x59c5c840b18006 0x734109877d088e 0x59c02a82328263 0x4dc13885f9088e))) (q (q (w 0x4c475b85670a3e 0x4c4298877d0f72 0x1e6202ac1c50162 0x15412640b18b36) (w 0x4dc01a8efd00ab 0x7a459981f48263 0x20b40bb80db0476 0xd409b80030262)) (q (w 0x295a0b3c055039a 0x40c09b82710536 0x7160018253006a 0x6c40b381cd1052) (w 0x4dc01a805501b6 0x7d635e8ef482cf 0x9c434985270695 0x7a405b862d083e))))) (q (q (q (q (w 0x71442f80711ac6 0x59c2a3883510e2 0x7340df80030476 0x4dc01a805501b6) (w 0xc09888308007 0x38ac1d14003839a 0x54666815c806b 0x2be17780ae80ab)) (q (w 0x22e4734800b17a5 0xc22c85e50332 0x4c665483350ada 0x312209bc3371cd1) (w 0x12cc22b415d898e 0x6fe2fd835882cf 0xc2fb84e30149 0x7160e18a30814b))) (q (q (w 0x13b4445840112a1 0x35402041cd8c02 0x9a403140418a56 0x84e2f5845883d3) (w 0x102119cb3d0d85 0xbd40e4404189aa 0x8de3398cf28393 0x1bda122c44f00c5)) (q (w 0x13ac553424d89a6 0x92c03142518772 0x185c29b8c188497 0x179422e813519ca) (w 0x262131c4570be6 0x238c0314265852e 0x9e6004887084d3 0x386214dc0bd1bb5)))) (q (q (q (w 0x76c1878be903ae 0x10641c142a9858a 0x80c105413f827e 0xace16f80628407) (w 0x18a14cc29900c5 0xa54031426b84d6 0x9b61368062852b 0x18a137c26f00c5)) (q (w 0x91c03142938526 0x9261248062848f 0x18a0bfc17f00c5 0x94c14e41838306) (w 0x6161298184853b 0x18a168c2e300c5 0x22ec03142d985c2 0xb864b4806285bf))) (q (q (w 0x18a171c8b900c5 0x9fc03142eb937e 0xc7e4ad806284ff 0x18a190ca9700c5) (w 0x290c0314325951e 0xd2e53c8062867b 0x18a1acc66b00c5 0x3fc0314363976e)) (q (w 0xda64d6806281ff 0x18a059c0b300c5 0xb94031436b9966 0xdb61298c5685cb) (w 0x1c021c1cd6900c5 0x3a94031438984a6 0xe8672180628733 0x18a16ec25305b9))))))) (q (q (q (q (q (q (w 0x94c17e43a39b0a 0x7860f0806285fb 0x18a1dac59f00c5 0x2e8c03143b78a6a) (w 0x426129810887a7 0x4f21efc64500c5 0x234c031413d84a6 0x5b60b680628843)) (q (w 0x18a219ca8b00c5 0x337403140198032 0x113e39a80628877 0x79a237c7c700c5) (w 0x94c48141e784a6 0x11ee23d80628927 0x240224acd2900c5 0x20c031449784a6))) (q (q (w 0x1b603680628107 0x18a25fcd9700c5 0xefc03144cf93be 0x9f613e8062877f) (w 0x18a213c42700c5 0x94c5e9410f821e 0x94e129833289e7 0x18a199ccf300c5)) (q (w 0x4d403144f797b2 0x3e607c8062826b 0x18a11bc23700c5 0x974031426384c6) (w 0x976305842280c7 0x141e25a84c50029 0x19a2287c0bf14fd 0x39e2ff866d01ce)))) (q (q (q (w 0x40617a80030201 0x144e3128eff10f1 0x14c603b8817103d 0x21d429acbb10f11) (w 0x18ac65083bd0976 0x165a29bc2070a26 0x21d42a6c789059e 0x1576289853710ba)) (q (w 0x12ec2a089370e8d 0x21922afc2071cbe 0x15ba2b0c5b70906 0x12402880550aca) (w 0xd740b785610816 0x17bc10b801704da 0x15441ed85e50be6 0xae41648ca308ae))) (q (q (w 0x3c2ae84bb0abe 0x21742c682071cbe 0x12628988750a6e 0x14631382490be9) (w 0x67c04a85bd0349 0x144093859913ce 0xcdc2298387071e 0x14547a084bb02b2)) (q (w 0x279a028c4e9085a 0x100440b839500ee 0x15622c893d112a 0x3f4636815900a2) (w 0x17dc30886150006 0x12ec2168515037e 0x29400a84e91e82 0xc2908673040e))))) (q (q (q (q (w 0x10b40ac851480a3 0x542748f410976 0x2563398207014a 0x154191861306e9) (w 0x12ec02883d3012a 0x54274842d1e82 0x1240018673014a 0x12628982070a6e)) (q (w 0x9b2028c42d03c9 0x34ca02ac16f0572 0x149446740958572 0x28044b5820907de) (w 0x123c09340a58b1a 0x11bc2f78c5c81fb 0x24f41c9839d009e 0x116428e85e6824f))) (q (q (w 0x24f440f81830072 0x67e15f85a882b3 0x6c0d2c4471675 0x6e46b84b7095a) (w 0xf04008831d095d 0x12dc00d81a5002e 0x4622388d7095a 0x1bb200bc9eb04e9)) (q (w 0x6e05f899f1a8e 0x1be20dfc0090f51 0x64c00b41e58032 0xbb470f8a40802f) (w 0x7c40c24017802e 0xb1c198884483e3 0xbc73443318592 0xc2798d3b0016)))) (q (q (q (w 0x21021bac3350ada 0x24321c3c6750d56 0xcc619884c71896 0x1ba21c7c3cf0b39) (w 0x13f427c841709a2 0x154c6bc87ec8727 0x174001883b0456 0x3441b8a370e76)) (q (w 0xd661ac811a8783 0x2fcc42086ab0875 0x21121e9c11b150a 0xb1c164877b0982) (w 0x370c2c582c10572 0xa643f683870583 0xc41d83d3052e 0x64c451879887a7))) (q (q (w 0xd2a205c0031076 0xd66005829906b2 0x20e41ac840b0fd9 0xf021acc55307a6) (w 0x1fb21acc35909e2 0x20ec1c382c11b82 0xb0642188390006 0x10cc27b83a30c2d)) (q (w 0xd643db8299055a 0x68a156c8430582 0x21120d1c5f70972 0x37043f681a30162) (w 0xab433988b30532 0xae45d440b19086 0x19bc5fb85a513f6 0x23c42b88ebf0347)))))) (q (q (q (q (q (w 0x107c5e087ed052e 0x210c00187b706e6 0x210411680b1106e 0x20e413087ec8163) (w 0x209473c8c5b1b82 0x17dc001883b0162 0x210c422866f0c42 0x1942156c9990163)) (q (w 0x2f043f6844f0706 0x17cc2aa84588583 0x12641608839048a 0x210c001883b04c6) (w 0x1fb2122c0b1055a 0x91414b82990b36 0x1e6442080b11086 0x68e3db81a28163))) (q (q (w 0x9161028209125d 0x1fb2131c21f0b9e 0xb0625f82ad90f6 0x1fb4176860300d9) (w 0xab2036c87b0612 0xb0208cc1190ca2 0x45208cc1190306 0x31d413b873b0192)) (q (w 0x91c38887ed05ea 0x7a421081830472 0x45608c82b904de 0x1e6208cc6490b55) (w 0x8e615c806d80da 0x20dc77583e90725 0x38bc4228a9b0966 0x200c41e877b0282)))) (q (q (q (w 0x373c39d42ad8932 0xab422b42c182a2 0xb0462e882508b2 0x1fb40e981f900da) (w 0x5fc2f982470492 0x45411c826f03d2 0xe3a036c7b70f32 0x6f46e6860d02ee)) (q (w 0x2a1414e811a822b 0x14fc0fb8038837b 0x5840de40398302 0xffc18e85ef0072) (w 0xe742b6840106ba 0x32a40cc8335072a 0x58600785eb088e 0x60c0f0811904d9))) (q (q (w 0xc74650803902c2 0x17bc2f983b106ba 0x32a40078199072a 0x2a744fd4039866a) (w 0x288c3744119977e 0x13e458d82cf09a6 0x21043fc884f0f0e 0x2a7c4fd41618756)) (q (w 0x14fc0b781610232 0x131426183e10106 0x125465082070932 0x17bc2f28103000a) (w 0x164224812f0786 0x15a4223803906e2 0x66419a8395073a 0x8d202ccca9001e))))) (q (q (q (q (w 0x45c29f81850e32 0x8f426284b707c2 0x111c1b8805300ae 0xcd41ca839d0ad2) (w 0x1640f3800f0332 0x32a42248039025e 0x1ea201ccca10bde 0x21dc3a4885316fa)) (q (w 0x87c71a4053908a 0x1d1c117831080af 0x31d439d405990ea 0x19b417686770012) (w 0x10bc1fd80590cc6 0xf54098812f07fa 0x111c01c82171942 0x3c2f285eb0892))) (q (q (w 0x2cac00a40399952 0xcd428284b7199a 0x32a44f380791866 0x317202cc03908f2) (w 0x12e41f140398072 0x112c224812e8233 0x1fd40208790825f 0x58672088428263)) (q (w 0x267c27d841d1acd 0x5bc3bb85ca837b 0x2b1c53d85ce83a7 0x14c41168747084a) (w 0x256433b8391071a 0x131c2f285ef10a2 0x317410988e90976 0x21d419a8ca908ba)))) (q (q (q (w 0x1e2402e89f083c3 0x79e01c876903c2 0x24dc086812d181d 0x8b45c4842683ef) (w 0x1f403b881f1766 0x1e2402e81f70e8e 0x21d401c876903c2 0x14dc42841e183ce)) (q (w 0x5620f0c1e103cf 0xe5425c860506ba 0x78419a850500a2 0x7de5ea830c82b3) (w 0x2e6a0fccae503d1 0x5660ac88511c82 0x56410bccbd1085 0x170452241599942))) (q (q (w 0x21e211ac6390c6e 0x56401c876913da 0x6bc421423983ce 0x8e43c48507034a) (w 0x6ea0d7c49903ce 0x26a0ddc67f1d26 0xd0c788409b9a82 0x147c2b4895917ae)) (q (w 0x1ebc42181e1066a 0xe43b481e7035e 0xd3c4c1846283c3 0x122211cc4d30b5e) (w 0x207406cc0d91502 0x1e9c06a84d510da 0x1ebc421887510f2 0xe43b481e7035e)))))))) (q (q (q (q (q (q (w 0x56415e81e110ca 0x1ebc42180390ed2 0x13546a341af835e 0x56405f810683c3) (w 0x1da473f80390ed2 0x194086423d8072 0x85e11e82168493 0x6bc3d781a50d9d)) (q (w 0x39d420d8c20847b 0x1e9c26a88890a56 0x79c10b886d0a4e 0x6bc16e886510ea) (w 0x1da40ac823d1086 0x8f44218e7f0072 0xeda0d7c0390ed2 0x5fc13641e7852a))) (q (q (w 0x8f63008c60842f 0x2aaa156c4c51245 0x187427e819d07da 0x7120cec4a50c6e) (w 0x15b445e41c5839a 0xaf62fe84ce839b 0x8a412c81df0b95 0x10442e441df858a)) (q (w 0xb7600185288583 0xc463b48ecf0f4d 0x11f44218003062d 0x2eea18bc3730972) (w 0x9f218bc3170012 0x12fc5e5845d1046 0x27341c4864e84fb 0x1a2442b431d8c42)))) (q (q (q (w 0x14bc29680250b1e 0xbe617c889e804b 0xd3e3b389990ed5 0x14221acc97f10ed) (w 0x2421aec6ed0856 0x1d9a048c503081e 0x35c33c43718e3a 0xcc41ee40cd819a)) (q (w 0x2c441283751072 0x22b206bc66f0c16 0x353c19884830b16 0x2c4001883b1072) (w 0x3afc0d143318c16 0x8b406b841f0662 0x35e63182951082 0x35e06b871f106d))) (q (q (w 0x2c43ad81010f31 0x35e06b87ed0c16 0x40603682930fd9 0x207a0d1c5f303d1) (w 0x19b2198c0ed01e2 0x68c23b437597d6 0x13e078811b009e 0x305c08e802f13cd)) (q (w 0xac612382b08347 0xe1e00180ed1825 0xe263f880390fd5 0x104417484611ab1) (w 0x16fc13186d5131e 0x5d40bb81710cf2 0x110c222823b1686 0x2d241bf42638586))))) (q (q (q (q (w 0x1b0c0348029027e 0x98c35180870186 0x1114221802d0586 0x2ce45a180050baa) (w 0x5dc16d402d8476 0x3cc1498324810f 0x32640b384ca84c7 0x7f44064167888e)) (q (w 0xc3c01e83090536 0x2f4163810d020e 0xa6e01386f4807b 0x3bc00e88230395) (w 0x357c500401d81d6 0x1dea174cb2505b7 0x34243d443258012 0xe3e22f81e4871b))) (q (q (w 0x301c36f841306a5 0x5f40e086af00ae 0x6dc01181dd00be 0x1be4291855b0366) (w 0x15e116830d054a 0x320407b818304d9 0xc3417680570316 0x7943cf89fb0572)) (q (w 0xe343cd822d0df2 0x1e84123827108be 0x240f387a680af 0x1e343d480570f32) (w 0x2ec43040578f4a 0x62c64040bb93fa 0x1bc43ff43538192 0x233c2d68eb0871b)))) (q (q (q (w 0x13e426684d10cda 0xe4627e84130836 0x521c9c0090fd9 0x5a21d1c4eb09da) (w 0xa4c158416989ce 0xede0018d7e8563 0x942087c113021d 0x12ec2a041138c02)) (q (w 0xf060018c9284a3 0x25a03dc29700f5 0x15f43914097801e 0x9962fe82648787) (w 0x1eea1e9c57b0e1d 0xb241da43d58006 0xfb61898d0c876b 0x1c2210ac3130429))) (q (q (w 0xc07343138afa 0x360068ee281cf 0x1d21fdc85909dd 0x5d40b8407582a2) (w 0x9c43d68ab882e3 0x102e24d8b0887ff 0x37442078ca70dda 0x14f220bcb050216)) (q (w 0x2f920f8c53903e2 0x7a2056c0ad070a 0x21321c2c2470526 0x108612c8b790bba) (w 0x267c35281150f81 0x1c5c40880b70d0a 0xb240dd8e93160a 0xb1c194803c822b)))))) (q (q (q (q (q (w 0x2084438803d817a 0x2e00581368653 0x3042017c02f1581 0x2b1436141378dba) (w 0x16bc160442b8382 0x10b602e88f68583 0x14fa219c0ef13cd 0x26343ac44539a8a)) (q (w 0x11be004876a88c3 0x1d3c00080691d31 0x30fc3af447d8d6e 0x2f0c49e87268913) (w 0x93c24884ca891f 0x11d43938a290a42 0xcdc1978a6d179e 0x111c5c586090f72))) (q (q (w 0x125664b8c488923 0x125422684b50245 0xc040d34123834a 0x2314127828d11b2) (w 0x46c03f807913ce 0x13fc3f7407981e6 0x324079884900ff 0x11341a8834306be)) (q (w 0xd0c064807e86bf 0x13b44458c611812 0x1d7442481131aae 0x1fe41b8601088e) (w 0x36d4143865f0c29 0x3cc604829708ee 0x1842143c5f70006 0x5bc04a444d8ae2)))) (q (q (q (w 0x31cc4878d56812b 0x12be22380030226 0x1fba259c9b5109d 0x211c19f80f70b36) (w 0x235c24c879b0966 0xb82259c4af1256 0x1fba260c0f516d6 0xd9c26084c38a66)) (q (w 0x13144958d571116 0xc08984b308ae 0xd9e42884af088e 0x151c33784c707b9) (w 0x1ec50d873c895f 0x1e6a259c2c90fde 0x212425981931146 0x1172259c8510006))) (q (q (w 0x14ea19dc4c50676 0x130622b84970bde 0x111c638863f08ad 0x112c13289e6899f) (w 0x111c0e242658be6 0x27fc0d38288838b 0x91c1c2809904fe 0x1fba04cc6030526)) (q (w 0xd4416780f310f6 0x31c42678d5710a6 0x44a13fc79b088e 0xd4622380e906be) (w 0x30ec1168a150fdd 0xd4431f84ed109e 0x235c487879b04fe 0x2d8213fc77d088e))))) (q (q (w 0x2cbc2d685db1212 0x24121a8c1931482 0x15b451981270bc6 0x1244247435f866a) (w 0x12fc1328a94891f 0x279a248c383057a 0xb82267ce6b186a 0x32f42474037806e)) (w 0x69a247c4471716 0x3d4146828b041e 0xf1c26e40f5849e 0x34f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,548888),(4,16979533911),(5,8560325195776761331845),(6,8117549285463603519621),(7,163),(8,15101255881),(10,14631420108),(11,1153043557310316599),(12,127008962437172),(13,144295842370696156140246871919723207081990),(14,68008829591321131181178908),(18,2292162378721913613683965797933062),(22,20771479608894108680445437068150276120),(23,8560320695475333308549),(26,9445859000901500125383),(27,1121514516997251124),(28,15369576601),(30,477417847941996569),(32,37782843009597785577349145),(33,40134791864327),(34,61579161428023),(35,423386197420032007),(36,123708548251768),(37,1121522214787014809),(39,74356870853029284635795508),(40,123709689569481),(41,1135030265762152572),(42,97860628938789),(43,824226905019629593),(44,125909182521497),(45,279806488733480985624857468957),(49,66497340275413366634283060),(53,26390829408273),(54,8449572657244570042420),(57,14647106643980540108804),(58,63776814436900835064692881),(60,968384433152778393),(61,9187302793761097130097),(63,69521499688030481014243352),(65,138548733771828),(66,7181443145),(67,68726725320757),(68,626473226154834526316784754833),(69,2292174748450272631195334898532358),(71,515044717463179285298995593348),(72,20771337609740637496645279236191780895),(74,851271047671849061),(75,1040453574142926980),(76,9298194941679693406260),(77,32040334685963855008620569),(79,563003285842878544),(80,62124823027720),(82,2535581006945598166386350647361580),(86,309514329334900468891244347396),(87,1751958533391704108),(88,117658012811350),(89,968358592548855860),(93,32039227741692997560147993),(96,3911164655021236592669),(97,1033125766064871882756),(98,368669),(102,14351864157159685283844),(107,139104932773974),(108,170159960956100156623481428655716446683154),(115,1071983719941390526),(116,1135030266031128732),(122,74357424376948687874711686),(123,118209782145156),(124,633899657833720640300733923380),(125,138555177050236),(126,121508518396059),(127,1121500773101920308),(128,8449572640197643255860),(132,1139537709519003701),(135,689133765310586932),(136,123709487784083),(137,126458535796936),(138,20771459326484504401495639323222310937),(140,1139532216121892960),(143,4630904837),(144,11953940563712092479558),(145,986406529384333469),(146,1010191112391524742975638306882),(147,70126147083293487673917492),(151,14161658060),(152,55010736915381052280061977),(154,120958628175924),(155,15052993564246603268100),(157,70126147164342885387837594),(158,76170443977821177584386101),(159,4612235519709502054408),(160,963856090553565245),(165,68727060693037),(166,423372451913834515),(167,37782510945688110338949180),(172,1117018615159128116),(174,139101711081605),(175,19949194611137382822494212),(176,1117010363385913439),(177,9297717489743333474329),(178,68727060545565),(179,1139528916715233442),(180,123710025072726),(181,139104932921559),(182,1139534964633034804),(184,262469584605147276133123006482),(190,10773348927599370608644),(191,125905692565556),(193,125905155432500),(194,94569074032693),(195,125355869642884),(196,17614238560737193540185532362572111894),(203,62871780468309880617443461),(204,7785431311701242953865),(205,10847144912193243693092),(206,563003284164935709),(207,1842040974185308206),(208,508960090381541455),(209,828753051884134546),(210,14430101705),(211,2150173131190039573564844063342622),(214,309519165886913822726484787230),(215,136354811420792),(216,4899151894),(221,1842020080779960345),(222,20771337609743962300903614506176921604),(223,68177841807390),(224,32038858770779428822024222),(225,16980353230),(226,1153060608197476567),(228,4612163436275464134681),(229,15101100189),(230,139104932896969),(231,12027736546106405347376),(232,62128782958640),(233,69219341984026493723213861),(234,6912786479),(237,892973),(239,508967234589573165),(240,53332153049119),(242,8523219974117707382809),(243,1139547607204642868),(244,103366442500148),(245,9297717521632325197897),(246,990887036851585181),(248,8560320698773868150837),(249,144296838723706290810476723457673614516228),(250,262473514794756239832709087236),(251,136347495358512),(252,101167015559216),(253,67102393575601130919706694),(255,19949194656177227588321286),(257,33247747683392912806502438),(259,15101173961),(262,1135045107491635356),(265,2056388),(266,32039854985043498058162197),(267,1031427680707649588),(268,1040455772629557383),(272,14647043593583743647762),(273,1134986279256268822),(275,1153048513099817150),(281,2150098843603384418175927833501702),(282,37783101291039164658663484),(283,1121531562246217780),(284,508963389251969103),(286,118211594543254),(289,3910988997042844647428),(290,61026586763311),(291,12282388532),(292,1677885445),(293,12013690932),(294,53332153065545),(296,1013431975439212689),(297,69823362190011879207272501),(302,1031390842705223697),(304,77380587633794102684213301),(305,7932924204995788873780),(306,1121512317974159492),(307,9335169456133538242633),(308,136901815623732),(309,101167016476724),(310,103366039732276),(311,103366442385460),(316,68177841971287),(318,990892534208340020),(319,1008924524501213280),(320,15369691269),(321,1139528366891671624),(322,62569327638966539927036037),(323,75263565316831546101391513),(327,1117015317564457080),(329,101717107744820),(330,136901614297140),(332,136901614051380),(333,1365185175439756402694),(334,136351858475061),(336,1026920778987651125),(337,563012082338439197),(339,33539064520726),(340,8389042221),(341,1044949476249731207),(342,923341288442667153),(344,1040432129505288244),(345,103915459944500),(346,8388845585),(347,563017031214342189),(350,136904768413748),(352,508966138433626185),(360,139100905775156),(364,139100905906228),(365,2535581006945598044784762057752606),(366,1121520016971981000),(367,1139534415548227636),(368,136901479923764),(369,1121531562715979828),(370,8412544057809795465268),(371,9445872513899271258321),(372,2535581007550245593172348359770142),(373,101167016550452),(380,391845606865674271),(382,9334737104521325355032),(383,105015642783906),(385,12819284141),(389,68725651234869),(392,9150269673679834505269),(393,33551454981412405790564396),(395,9335079445721493610551),(396,224307217989731),(397,68726255222837),(398,633901773749039359182077394997),(399,1139514621251829812),(400,77380587359119061139341364),(402,1139528363938881564),(404,1134975279375294489),(405,11953954086055577944073),(406,1459221259950268420),(408,9150553418602596302968),(409,1153058410314539060),(412,905311496300576914),(413,15369609373),(414,6789203547829985910836),(416,1026932878649892996),(419,508963389319012425),(421,1031425481684066356),(423,138548666081304),(424,9224371954176464830519),(425,7932955736241567227927),(426,12027736546106405347334),(427,17614360282423148789742580149585592324),(428,138545981726768),(430,152464114680003253823326610698850307424272),(431,76171514145705173298987060),(432,968377286326796340),(433,6789203555527171481652),(435,67707778899177174417211488),(436,8449437548707335872564),(437,1153058408234164276),(438,8560320690527530942517),(439,1035941177416278150),(440,12819038232),(442,619044377067098620131995533446),(443,328801257114370053),(445,1010196855158174859230102298690),(449,1031424930250530868),(450,103366375186484),(451,1121514518138265747),(452,819739251532431414),(453,68177842012247),(454,1638467),(455,8523364136585521430553),(456,22838706333588153719108284735836450670865556029471),(457,1139528365683712054),(460,139100570230836),(464,9150616485490188025908),(465,14967038156),(467,68726255484981),(469,8389484636),(470,15100780691),(471,15053020595190753755202),(473,2150190454491575473080290400067602),(474,101167016157245),(475,1121518367436030152),(477,47830836387860),(478,1135044010664624329),(479,138546787024920),(480,1153058960272244942),(481,4095636594410358423596),(489,33853944789819433645621292),(490,9298285040065083850942),(491,1139537163924217958),(492,47832446869511),(493,1794205),(494,140754468937948),(495,139103523020852),(497,1139533865389334624),(498,14647106643978795294738),(499,1139536064412590180),(502,32039854985043498058162180),(509,75263860509777120109789329),(511,828762948696899734),(514,115462546628741),(517,68725987041311),(519,53331616145439),(522,53332622827537),(523,2535563673063931951167918651416584),(526,68725986926609),(528,30528587021051370249035812),(529,1117018609253163025),(531,103365100068916),(533,17614197988487021086148540720000385068),(534,1013396238090027017),(537,824242854582960260),(540,6715123802920322670646),(541,136904298651700),(543,138548934959201),(550,9445854497301872804040),(551,101167351906356),(552,9076816019291618295955),(553,1062975420906373284),(560,900803494196871191),(566,2150158273491347520844867620093956),(567,684615321202122776),(569,122060220711062),(572,14094508165),(573,1139536611752910900),(574,982955222269371850474635304991),(576,463918595274473497),(577,59380540940324),(578,138553498271797),(579,3911007015290383048726),(580,8412399913481976324120),(581,68723168157716),(582,105015642783865),(583,1008924527521357920),(584,9187509982985469501492),(585,623988277988702335302706004021),(586,113263187828869),(587,9298226487218318581813),(596,262472305979671133941301526556),(599,136899734765664),(600,9298280537012460027928),(601,554644593583536939836740730933),(606,130298906443829),(607,100616321048628),(608,623991905946968974888979898421),(609,15033876576),(612,9445872513899338244253),(613,8043748802220925706402),(615,609131485880437457292841074820),(622,262472306053458110236139733022),(631,123160269340877),(639,56629546901526),(640,15101255830),(642,125909182669001),(643,14832746653),(645,9335160510515323879581),(647,29140413784069),(656,15436906723),(659,53332421566486),(661,51682885181459),(666,1116978477884440689),(675,138555176222816),(678,9150287690829338124389),(679,1761349),(680,120959769034865),(683,702645113143042072),(684,13422649441),(685,40135395950617),(700,123615875104352918053109764),(703,7181492294),(704,8389484597),(705,12818718780),(706,139103322169534),(707,53332152868895),(712,887265757279887385),(715,68727060865084),(717,68723168157727),(718,13429734148748914294828),(720,13429788191944442740780),(730,1648378493358686254),(733,9076838540037728886919),(738,69219342092158518741434525),(742,508966136889860104),(752,68726725287965),(774,68726724976693),(780,139104932864184),(781,68727060471837),(785,10469474332),(786,16711950460),(788,8389435445),(798,508962289740226568),(805,9335092956518296076445),(806,7583809596),(808,824242854582845526),(809,1040432681274720431),(814,1134975281656963095),(816,139104932896993),(820,140753462083774),(828,1751936540138848260),(830,139103590686926),(832,69823804956922690296709282),(834,1823994134176776196),(835,56631426293839),(836,1842008532686258180),(838,684600475513331736),(839,6789090886362656276489),(840,53332421566493),(841,1491011),(842,1819512527667994653),(843,3318031),(846,3318037),(847,3350805),(848,59380540940356),(849,30240126828564),(850,222108462825521),(851,59380406067205),(854,123151745212464),(856,3252517),(858,3350821),(859,3252519),(860,309517049934625060001749106719),(861,1769972931565568044),(863,1783483730447679532),(864,123152886399031),(865,1819512527466643500),(866,1842030525603495980),(867,307041169708493860410606764060),(868,900773258164101192),(870,74356870952069440016556057),(872,16912310325),(873,139104931913789),(875,90717293191193),(876,3252549),(877,3318085),(880,391851654649405462),(881,3252551),(882,3318087),(884,14942340130748496445506),(885,1134975281656963092),(886,14610298737421724516418),(888,598083),(889,2535581006945450578922959538413572),(892,1026874047126208537),(893,26390829277189),(894,3318111),(898,1026900988382969956),(899,47832447107091),(901,1010196855158174857030609248322),(904,963850593599782998),(905,3285357),(914,981897982155882520),(916,1153048513301045438),(919,262463237744594294381683556356),(920,309519165886895822622431584276),(923,29139474259987),(929,56630687752199),(939,59380406329364),(946,68723637936181),(951,563000534513197081),(962,56631426015279),(970,563009333156831302),(984,4169401060405856100425),(985,1031432077814243388),(986,15101255837),(990,67625804152854),(991,3691372566),(993,17614238560735380151424580822768017425),(994,12214304822),(997,123315045795675641727344706),(1000,123708548292741),(1007,508950742452011053),(1011,609136020754357694537387278470),(1012,9187527987482803634230),(1019,110620845065367270690504742),(1024,55529901097013),(1026,1139534414273069190),(1030,2150098844208105591415719610859524),(1035,936859236700397701),(1037,1117012568181407864),(1062,47834259030023),(1079,9150409303414520447096),(1081,56630687752223),(1085,4026982431),(1086,463922444504809545),(1088,76473782579684608089497653),(1090,120953057542197),(1091,108313439240333),(1092,436896997308620825),(1093,118211594543302),(1095,463922444504735766),(1099,8117549265122436989068),(1100,1946361861),(1102,34088551882774),(1104,122060220809366),(1107,16845971589),(1108,10773348927598967717892),(1111,309517049676330112222436392991),(1113,16711950520),(1115,123155772080181),(1118,16980582632),(1121,8596867351469420511256),(1123,609133602644441458771784572936),(1124,62128917159965),(1126,76473782309401008938811440),(1127,262470492037476332793191841836),(1130,7933005284632488460420),(1131,1802455),(1133,47832447205407),(1134,60480052191254),(1135,1564720),(1136,16980263069),(1140,13758963869),(1141,2150158270771006118226982751887364),(1142,8412399913481976782872),(1143,68726725288027),(1145,725163659088871452),(1146,1819516378978697269),(1147,1013396238090027144),(1149,702609372504858647),(1150,16980385980),(1151,130299712094256),(1154,9298203974172413665476),(1157,32989040254996),(1159,1720525),(1160,7896107245601340833817),(1161,55528894210073),(1162,107),(1163,68010268698597895616839708),(1164,562980193548083225),(1167,925758),(1171,1121498015665127448),(1172,135254830145686),(1173,1761476),(1176,55529364168754),(1177,7583735837),(1178,62128917299273),(1181,563005484933021749),(1183,5608247095405817937944),(1185,83567112019992),(1191,8389001245),(1195,56631627276341),(1196,9298203974172413624516),(1198,55528894365734),(1200,563012082606932016),(1201,508960089106333764),(1202,32989040255012),(1205,7584186448),(1209,1026920778988101686),(1210,62128917282889),(1215,8389042224),(1216,7583612936),(1218,508960089106333704),(1220,43985364631577),(1223,30240126844950),(1224,68727664943149),(1225,47830836387848),(1226,47833655009305),(1228,8389533749),(1229,10133643272),(1231,1787965337157812228),(1233,1026930674592751688),(1234,1677901841),(1235,40136872591385),(1239,53332488560657),(1242,563012082607030325),(1244,141303955292272),(1245,62129185398822),(1246,563000534983155732),(1248,8117414157133615865989),(1252,40135865606151),(1253,47832447107103),(1255,9335174019656951717910),(1257,30240126738437),(1259,1134975282328625239),(1260,61578490224665),(1261,109958679683097),(1264,562979093835128857),(1266,391851654179504153),(1267,9798992004),(1270,563003283292266521),(1273,15369732229),(1274,1134975281657356313),(1277,925756),(1278,4899151892),(1280,68727060938853),(1281,1126035161940942995),(1284,9445872511699845349538),(1287,495452589698629654),(1289,16979828883),(1290,3691380767),(1292,5839020054),(1293,491537),(1295,423386198426705951),(1296,117657945956485),(1297,68725852823612),(1298,1040455223410835663),(1302,14905446623357811671084),(1303,60480052568102),(1304,1031445275578392782),(1309,1044962122512392367),(1316,905324690909896837),(1319,609133602644441476915337437209),(1321,1605725),(1325,62127306473489),(1327,116011832107030),(1328,88255274414896243519307780),(1331,6913040431),(1333,68726725247005),(1335,9187491968584946090036),(1336,463918595878494230),(1337,100063075033111),(1338,495452589698654246),(1339,123709488251015),(1342,1013431426019295304),(1344,1677901829),(1347,1024045),(1348,1179697),(1350,508966136420106257),(1352,8117414159882596360325),(1353,56631627399206),(1354,128107199135909),(1357,16980386002),(1358,1135007172124975158),(1360,1135017067729715261),(1361,76170628575864652391309365),(1365,68725987065885),(1366,140754468700333),(1367,9445872513899271258316),(1368,140754468544669),(1369,14647043593583743614985),(1373,3557163037),(1377,7932955736241568268423),(1378,122407650373614628820762655),(1380,574464933503090080909326614660),(1382,1013411082101039257),(1383,120957151789188),(1384,109963377180735),(1387,68723167977501),(1389,30240126787613),(1391,1116958683184947225),(1393,563012082606768181),(1394,1548336),(1395,62129319985199),(1397,508960089106317320),(1398,62128917282893),(1400,139104060407996),(1401,262474420603587145679784525828),(1402,1153060609338237118),(1404,130307430064260),(1407,14647012062339038109700),(1408,123314603042287727034376258),(1409,117653515984944),(1410,3556974597),(1415,283757016315535368),(1416,77380476935315260978020374),(1417,990910120421015577),(1418,7584178224),(1419,563012082607030308),(1420,212945636025492529259076435972),(1421,222108462800925),(1422,1135030265091489948),(1424,34088551653395),(1426,8389492795),(1427,905307646935154704),(1428,307041168527758110209454997532),(1434,16980304029),(1436,68723033915437),(1438,14942159953224739758086),(1441,47832447205383),(1442,8389091383),(1443,563009333827764284),(1445,1720413),(1448,138553766846531),(1449,16912310332),(1450,1010196855527141268650463993922),(1452,7449477167),(1453,68916889231292180689322141),(1456,1126030763626258622),(1457,1761373),(1458,19949194611138482535448580),(1459,1010196854899879905402200621122),(1461,108312969494662),(1462,68725986926665),(1463,2271892346101135253292025345753104),(1465,8389091359),(1466,127008492937417),(1469,3691192327),(1471,55528558632965),(1472,2550308869),(1473,109406306467848),(1474,30239120154649),(1476,11073355784),(1477,968389382095954055),(1479,563003285573984285),(1481,1787970838340345860),(1483,76166901892176011747467286),(1484,37783470270965980770877486),(1485,14831853662),(1486,562979092895604761),(1488,1026940575902449864),(1490,109963377180720),(1493,13422362679),(1494,53332622778385),(1495,9076798001593969074199),(1496,8389533725),(1497,1548401),(1503,62129319632932),(1504,7583752223),(1505,14430052485),(1506,8389115933),(1507,100063947178013),(1508,47833654960135),(1510,68726725247067),(1517,56628540227631),(1520,53331683303455),(1522,68725651431484),(1524,68727664902197),(1525,1076486768202145926),(1527,53332488675359),(1530,563012083211083824),(1531,9445872507299181199522),(1532,1843419),(1534,68723168157732),(1539,56629546967087),(1542,68727060471853),(1544,11953940559863398596612),(1547,101165808427143),(1549,436899747228942367),(1550,62129789739081),(1552,53332153073695),(1557,17614177713508382658974751463701684228),(1558,563012082741321796),(1563,68725987041367),(1564,563012082338472009),(1565,122060220588185),(1567,68727060865077),(1569,29139004497942),(1572,14765596805),(1573,7895909108658213396501),(1575,140754468610253),(1577,4899495944),(1578,262463237929012188375112933380),(1580,74357129229057795260227609),(1582,15369650377),(1583,1139548160517439645),(1585,16980582584),(1589,68723033915428),(1590,101717040627765),(1592,127008023134415),(1593,136903627759766),(1594,507921),(1595,56628540252191),(1598,15369773261),(1601,135254830145734),(1602,1108007568553951367),(1603,130307430326444),(1604,136904097587335),(1606,925803),(1610,262474118076966323544475885574),(1611,121509860581509),(1612,139102650998985),(1613,138003609215111),(1615,15101214877),(1616,15369732297),(1619,14647012049144898576388),(1621,16980410593),(1626,7584202832),(1628,136904768413849),(1630,15369691337),(1632,4161183773),(1633,16980476129),(1635,123708883902597),(1636,4612235519709502054470),(1639,423386197889835030),(1641,1751958533391613983),(1642,9335047858390890127381),(1644,563000534513369133),(1645,12027736547755672788998),(1647,508960090045882399),(1649,1677885457),(1653,1139548152262303824),(1654,1139548152262303761),(1655,51133398310982),(1656,9261373532570748764310),(1658,8389533741),(1659,68725986951197),(1661,51132458672198),(1662,68177841807427),(1664,463922444504588313),(1665,1153045214430617760),(1666,105007051874326),(1668,16980386007),(1669,490936345016475656),(1671,56627264954375),(1672,32038969437719326892400646),(1673,463926292795433015),(1674,47833453633555),(1675,463918595274121235),(1676,125909182521501),(1677,495452590436966473),(1678,1013431975908974737),(1679,8116990778631300653126),(1680,391843405828882440),(1681,1108009218089869462),(1685,463918595744276548),(1686,3800466176181677580310),(1688,563012082741321764),(1690,563012082606833700),(1694,139104932970718),(1696,50033617788953),(1699,6510329933),(1704,21761550277852453192908804),(1706,508967237542551600),(1708,18777495598732707600222072009180463110),(1709,136901546704992),(1710,436896997912944708),(1715,119687567288493311217205314),(1718,9150125554644139302985),(1719,423386199231815705),(1720,55528894365704),(1721,3221397509),(1722,262474119257666047147497807878),(1723,56629010030645),(1724,56628540211208),(1726,1121522215726686392),(1728,309519165997544756919495245870),(1729,56628540252182),(1732,68727060545581),(1734,144296838723706290810587421937615168020501),(1736,51682885427219),(1737,1013398437112299536),(1738,1013431975908999325),(1741,1062975421309026341),(1742,262470492037476332793527459884),(1745,68723637919792),(1747,83570400616521),(1748,463922444504735799),(1749,508966136890122311),(1750,40135395934233),(1752,62129655373895),(1756,16712007864),(1757,29140279533576),(1760,140754199961753),(1761,59380540940341),(1762,563012082741321781),(1763,761925),(1765,4169428084752130842649),(1766,68723436593188),(1767,3691241489),(1771,136904097587398),(1773,3557138452),(1775,855784546461073558),(1776,15089828501747556081668),(1778,119989097659022580941733892),(1781,563017031214809165),(1785,13429788191944442880044),(1786,1783483730783207455),(1787,68726725247027),(1792,76167972019532010070442038),(1793,5608319158497749573656),(1794,98530332314965985953374214),(1797,1819512527802261548),(1798,16020148803903340054364164),(1803,68726725247029),(1805,1819512527668027438),(1807,140752388079727),(1808,725163654659670032),(1810,1139534412461129885),(1811,391842306719981593),(1819,7583752239),(1822,62129319632904),(1827,139104932823228),(1828,9150598490336890331256),(1834,4989943235330579381096770515427401),(1835,463924093772226582),(1836,62129655373872),(1838,139103724904655),(1839,1117016417612955768),(1841,136901546606688),(1842,981896882443313287),(1843,232759023551496071958751133700),(1849,7379521872338403491912),(1852,1153058410315161801),(1853,7674732831760427630725),(1855,1116958684124225559),(1859,1116958684124471349),(1860,1153058401321140248),(1861,454917440850173957),(1863,61579161493591),(1865,5838675975),(1869,32040297639329678275895302),(1872,40135395950599),(1881,126451353837607),(1884,1842034377115516977),(1885,436900845800972297),(1896,1819512527668027441),(1898,508963389520404559),(1899,127008962584740),(1909,125908712800453),(1910,1116958684124618777),(1911,1117002666804437017),(1913,995381286066118684),(1917,14610330271414000951327),(1918,47833655205913),(1921,8523301069145355100184),(1923,30240126787606),(1929,74957828498608792896348185),(1932,1116992771199869015),(1935,900819986871140377),(1936,819740898182479925),(1937,83568722632727),(1939,463918595274366998),(1940,463918595274367001),(1942,8264843959346145959961),(1946,1035951066040688695),(1949,16980386011),(1951,504450990578311193),(1963,507951),(1965,56631627620431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa107c0031e69 0x30fc1238269012a 0x83c3f78c6310a6 0x36e4427856d108e) (w 0x93e61f884e812b 0x214c310866f04c1 0x1fbc01c8847049e 0x212404a82970532)) (q (w 0x15c465c40958006 0x209c68987ef0006 0xc4248523012a 0x356c25988b6849f) (w 0xa5c248884f0c16 0x93c423820f0fde 0xbdc7ab4095812a 0x2fd4102895c841f))) (q (q (w 0xa43514205843e 0xf0c6f5424f8056 0x119c1f9846484c3 0x52c1e185c884d3) (w 0xa3635687ee8517 0x29c443e81470611 0x21441f18484828f 0x18d2242c45f012a)) (q (w 0xed44fd44b38ba6 0x130c1dac293048e 0xf8c429884f090a 0x121604a885108be) (w 0x1e00380b71019 0x15b419a836d08a9 0x1bc1158d7886db 0x139c53b87e688ab)))) (q (q (q (w 0x3ca43fe44c38c02 0x100426144d190ce 0x139c2238c830cd2 0x1d8448c87808987) (w 0x143c61544e790ce 0x13ce43e85dd0886 0x5227bc4e90029 0x113a271c4e909c6)) (q (w 0x1a1447a450381d6 0x20da287cc550a13 0x3ae41d74513890a 0x7660ec87de8a2b) (w 0x9c43498b210a11 0xbd406984868a3b 0x11c2069c2710d26 0x19a42f58c9b17d6))) (q (q (w 0x7ca243c6010cce 0x13240b441f39bb6 0x132631086710a16 0xca63b583290f15) (w 0x41c114806718a9 0x142e184830f021a 0x2fc35f8c550441 0xbc417b82a9016e)) (q (w 0xd1c6c042218a16 0x17542ec844317d2 0xd24603814705e2 0x2fa42e18d1a8a4b) (w 0x14942ea85d91b46 0x16b45b04525828e 0x8c01086a28a53 0x2f82127c24f15d6))))) (q (q (q (q (w 0xf1c04d452d8826 0x53a1e3cc2117de 0x351c04d414f8942 0x14be289875c8137) (w 0x11fc26b84a10a29 0x24d427e830f05e2 0x13ea28ac41f0612 0x232402d841309a6)) (q (w 0x88418445318d22 0x2bfc04542218592 0x3b44184408b8d7e 0x6547504533861a) (w 0xd0c67886668a6f 0x360c00b82ed0192 0xd4200bc6011aee 0x11d423985eb0686))) (q (q (w 0x34c3d4453d8c02 0x32429e45418ed6 0x80a2a9cd830a7b 0x634122821f05f6) (w 0x37d429942038476 0x1944cf86851bb6 0x41c08680cb01a2 0x23741768528848b)) (q (w 0x168217dc19304f6 0xb5c53386cb0e26 0x172c1e481e31652 0xa945b085ad0b9e) (w 0x8b44fd830d05da 0xa9417b839083c7 0x9b216bc30d05da 0xb346fa43919522)))) (q (q (q (w 0x85e15982168a53 0x23b2159c5570ed5 0x8be1178a8d04ba 0xc3212ec53d05f5) (w 0x32d217dc30f0a52 0x10441c083f587ea 0x17c4cf438180e2 0x37d405b8dbb0a53)) (q (w 0xb14582830d048a 0x4b40834245861e 0x4b61868c5505ae 0x1bb2048cb6d0121) (w 0x2dc4cf86890e16 0x2c14085810700be 0x2bb216bc40b0a5a 0x23ac16b45338942))) (q (q (w 0x14cc582852d0816 0x41435788a885af 0xa2a066cb81019a 0x18c46d8428b8b9a) (w 0x2c044b2835509fa 0x1b140b8802d0dc6 0x287c6c884650d7e 0xbe45c785271b06)) (q (w 0x2d0c07184d50406 0x359a016c23b1672 0x36a4695896b079a 0x8c6a8899f083e) (w 0x1d0c5df8d790e0e 0x6f2101c22d0326 0x80c3838023084a 0x64c3a18bbf1af2)))))) (q (q (q (q (q (w 0x28045304023845a 0x67c6b982090402 0x1f2c39882cd0d6a 0x6f6116830d061e) (w 0x106c5808d750af1 0x36042e542038826 0xfcc26c83c305f3 0x333c120818d0326)) (q (w 0x236c4e58d890dc2 0x90611682f501c6 0x396431c81a708c9 0x16542ea861d12d6) (w 0x69e11682cd1322 0x9cc03986fb036d 0x136c2a282f884e7 0x14ac68a81b30336))) (q (q (w 0x1ac435b899f02fa 0xbec17b8a81014a 0xc3474980d51a82 0x27ec15f82cd045a) (w 0x1946b98d20814b 0xd540388b0e8337 0x1cbc6c88d1503a2 0xbbc11681930322)) (q (w 0x36c0d38e0b0dca 0x6dc1ec868485f3 0x69c70582f90e0e 0x8b40cd80db01a6) (w 0x34c0d3819b0486 0xd520cdc0db045a 0x2b120d3ccdb07ea 0x69c23584db04c2)))) (q (q (q (w 0x6440cf86c30dce 0x175c2ee818d0326 0xafc07188db1396 0x69e11d8b388323) (w 0x42a130cdf704e9 0x9d662a8df50a52 0x434083806518a9 0x279c0c58ac285f3)) (q (w 0x5f40c180a70366 0xae46b9826d018e 0x5f62918247061e 0x233c1e984b30d0d) (w 0x60c1cf814e8307 0x1abc17c817d060a 0x1be42918cd30d32 0xbdc20582f108be))) (q (q (w 0x41c0328ca6829f 0x135c0494065821a 0x329c0a680ab0292 0xd4c5404093818e) (w 0x5bc68780931702 0x196123806504da 0xbe458280b704e9 0x24e54382ed029e)) (q (w 0x452055c21d0121 0x5dc2104115843a 0x2dcc54380aa8293 0x134c20a40ab942a) (w 0x1afc13985270dd2 0x107415f82f31c16 0x2a1c1158a1b18ea 0x26946b98c54829b))))) (q (q (q (q (w 0x53e1158c7519c6 0x105a08ac2a90229 0x13c1b0417d80e2 0xdd2027c8d70c8e) (w 0x111c3008c83190a 0x9ce0648d048307 0x243c1d184750306 0x9d631084470c02)) (q (w 0x1804243827308e9 0x59c6414273888e 0x3c3008c990746 0xbb405b850885f3) (w 0x16b40648b61020e 0xf3c1a185c908e6 0x231c033806119f6 0x37ca17dc601088e))) (q (q (w 0x1c0c28d81db0e26 0x1b1c25583470582 0x24d4266847f05f6 0x1d4c20f8975007a) (w 0x1fbc48a87f30fd6 0x188431586930ff2 0x2f6c0f9810683b7 0x266c23941f38476)) (q (w 0x1e6a160c34306f2 0x1a1217dc75d01a6 0x77c1828e0b000e 0xbb433485ad1aaa) (w 0x133411d851d1c6e 0xbec3f74007926a 0x386c40641df9096 0x41c065850e85f7)))) (q (q (q (w 0x43406880671bb6 0x3c1c3d44067820e 0xb3c0ce40cb8ffa 0x242c15d81f2833b) (w 0xb041bb41f393a6 0x42c08688c716ca 0xdf2182c4470c02 0x1fcc3f58a9d046a)) (q (w 0x7243cb42358ff2 0x1dca1a3c7eb106a 0x1daa1a9c7ef13da 0x115a1b0c78b1886) (w 0xdd62238c710386 0x1e12789c9000d 0x3364467424f8cee 0x14543a643778952))) (q (q (w 0x1d9c00289150592 0x2acc1bf43798eba 0x2461548090873f 0xd1a1e6c2210f35) (w 0x6743bc43478d26 0x48c47484ca87b3 0xd4c3a94123801e 0xbc417b809086a7)) (q (w 0x1fac3c882c90612 0x3a2048c693122a 0x160c3fc40e988a2 0x2cd413a81831e42) (w 0x11d406480cb0c42 0x9ca0c1c601088e 0x18ac30580910cee 0xdbc1d8807f0306))))))) (q (q (q (q (q (q (w 0x3214641810308be 0x279c23c84470c02 0x180423a8c8501da 0x2ebc1a8407f888e) (w 0x20aa0c1c6011b06 0x16b40c18863183a 0x180431081db0cda 0x20d2139c07f088e)) (q (w 0x1dac3fe8877049e 0x218a127c6930c16 0x9cc0c182ed123e 0x1564127862103b6) (w 0x60a0edc07f088e 0x214c3f788490c42 0x1d9a0c1c44703b6 0x26643fc41db9332))) (q (q (w 0x218c003882a849f 0x1a4c0ed824f002e 0x5c42440078b02 0x182c33b80070fde) (w 0x1e0c1862b00fe 0xd841a9855309cd 0x24a423880c90246 0x180403f800705f2)) (q (w 0x371c27e4007888e 0x20d443b841f12c6 0x84c7758ba0802f 0x227417683d5044e) (w 0x5c30586770122 0x320c1a18c7106ea 0x180422384750192 0x214a00bc00716ea)))) (q (q (q (w 0x5c423884f187e 0x1c1ba80970502 0x1fac5278752800f 0x1fe22386010ff2) (w 0x1e003801703bd 0x32d42d688df16c1 0x1d64310841f045a 0x2c4a00bcc3b0ed6)) (q (w 0x27f462c8cd50582 0x180443b88310ece 0x1e5a048cc3b088e 0x5c527822d048a) (w 0xe3448a84470c02 0xd8200bc0070122 0x24a423880c90246 0x30ec223860105f2))) (q (q (w 0x36ec4fe4091800e 0x209c3ae822d00e2 0x30ec0488017109e 0xde43ac4017800e) (w 0xb5c52787968123 0x245422386010122 0x1c61d838d002e 0x25e14084888123)) (q (w 0x1d9c0bec17d0f49 0x30ec1c680911062 0x24600b8007122a 0x1db204bc0970ecd) (w 0x27b43ba878705ae 0x11c407b8123012e 0x111c30080911252 0x5c00389151876))))) (q (q (q (q (w 0x213c4cc8016800f 0x1b546084007800e 0xc240498796802f 0x30ec3ac89151056) (w 0x1fe412e88628123 0x24ac1a1832312c6 0xefc31086011906 0x107c7594097800e)) (q (w 0x6c44fe8c59019a 0x1be429184470c02 0x25c081807f08be 0x33aa04bc693000e) (w 0xdd41df40cd883e 0x34441824183800e 0x1fc03889fd16f6 0x21404b81830206))) (q (q (w 0x2e9203fc693000e 0x1fc042c831045a 0x1d9c31080cc80ff 0x12340fd4097877e) (w 0x42c16080c908f6 0x218c0b6851918b2 0x1c40f28a4f10ee 0x180422f80970df2)) (q (w 0x25e1238c3b088e 0x2264062812d0381 0xc3457381e3054a 0x146441589fb045a) (w 0x18840b6838f1062 0x25c3ff88350eb2 0x1fc1388c3b122a 0x1fe00384470c02)))) (q (q (q (w 0x32f40b386f9077d 0x180422f807f08e2 0x1fe0078007088e 0x1ccc202840d032d) (w 0x1dcc07689e706fa 0x32141a18323135e 0x24ac5a5819d08ea 0x1a4c22387531906)) (q (w 0xd9464b876c812f 0x13fc055879f033a 0xeac06480ed13ce 0x2d2c23a8c850686) (w 0x111c3008c8311ae 0x2ac3a640cd80fe 0x180404b80cd0ec6 0x1b7204bc69300fe))) (q (q (w 0x460880c70d3e 0x6c418280a90582 0x18040ce89fd18b2 0x1c43498001888e) (w 0x25c22f86f90a46 0x90a04bc07f000e 0x3b44f3801f150e 0x11d464282f50192)) (q (w 0x20b422386010f2e 0x20b43158346803f 0x1fac03f801f0eb2 0x1484074401f812e) (w 0x32f409184570496 0x2dd45e1847111aa 0x25e00784470c02 0xc3c18682f7033d)))))) (q (q (q (q (q (w 0x103c1d786e90d4a 0x2ae5b6840b16e6 0x30ec00289150e9a 0x1c3158097003e) (w 0x1c400040c780fe 0xe3422f86f90a46 0x1fc3158097018e 0x14b44574001800e)) (q (w 0x31e205822d0a66 0x1afc34b869d00c9 0xae4186821d0d4a 0x53c06380910126) (w 0x1ffc0ce891516e6 0x1d640f2882b150e 0x12343cb845f1876 0x91c0ce8779042e))) (q (q (w 0x1d6422f86f90ffe 0x25c00f80011876 0x6003807f0c56 0x13fc00a8c711091) (w 0x9fc1a184b50192 0x320c46b8475121e 0x43f784470c02 0x2c62003c00103be)) (q (w 0x77457980431d36 0xc346b980a9054a 0x27ec085855b1b5a 0x212c427822d13fa) (w 0x1d740388271100e 0x422f80071876 0x7c2478826803f 0x1ff2000c001000e)))) (q (q (q (w 0x161406540079a12 0x324003889d05da 0xa82003c0010a02 0x1d4c08889e70502) (w 0x5a00fc44714ee 0x2ff405781750356 0x320c1a185810c52 0x22744c781a70c02)) (q (w 0x14040648007003e 0x153c4d340078002 0x18046418343000e 0x5e11a83be800f) (w 0x4440ab8e7b13cd 0x5c27f87610e82 0x324008837f00de 0x100c24c87b50a02))) (q (q (w 0x24ac19189a707f2 0x545128d090686 0x1c22b84ad121e 0x111c3008c8314ee) (w 0x13fc41540078002 0x1fac22b8a7d144a 0x3242238011000e 0x180464183430a02)) (q (w 0xacc3b340078002 0x30ec68487b5002f 0x1162003c001000e 0x111c00389a70646) (w 0x1e3008c830686 0x1ed43bc8bb11061 0x446848007106a 0x21c42a040018002))))) (q (q (q (q (w 0x2dc068801a800f 0x243a00dc10d0216 0x67c187401f888e 0x13ac00f801480cb) (w 0x3252000c00109da 0xa940ee820115e6 0x156c6d6830d1ae6 0x1be4fe822d13f6)) (q (w 0x14b400d85290dd9 0x1e2449988748037 0x3d2048cb3500ff 0x4e2fd80030026) (w 0x24e21884370029 0x28c204bc02b0659 0x20ca057c4e109ca 0x106c46740cb92ea))) (q (q (w 0x32e0658874819b 0x3a616182d30d7d 0x32e5b180cb10a1 0x217417c89b510f1) (w 0x32c43a8b63035e 0x3b600782fe8197 0xc8207ac00f063d 0x3c564410d801e)) (q (w 0x48e00788048223 0x2fda0a7c00f06c5 0x3c7124167801e 0x65e007864a8307) (w 0x6620d8c00f03cd 0x3c5044199801e 0x776007868083b7 0x18a03ac00f00e9)))) (q (q (q (w 0x3c5674063801e 0x49e007812683bf 0x23520f1c00f1599 0x3c00e41e5801e) (w 0x79e007827c803b 0x13220fdc00f04c5 0x3c2674213801e 0x3e007835e844f)) (q (w 0x2d8c04889bd10f1 0x1e241638769017a 0x2443da80ca8123 0x30ec19d828e8123) (w 0x166c61f87fb10ba 0x24459a88790f4e 0x712048c87500fe 0x222a05ec1130cde))) (q (q (w 0x11641918eeb1706 0x111c03880030226 0x2e844cd8c728197 0xc22380cb0226) (w 0xc05e40cb80e2 0x44e2b888bc817b 0xd3c0e2c003017a 0x242065c0910196)) (q (w 0x26644184235838a 0x32e0658235106a 0x139405784b70029 0x217c2cd879c815f) (w 0x3cc6398286846b 0x243c1d1424b888e 0x97614089e71912 0xe8c6444263888e)))))))) (q (q (q (q (q (q (q (w 0x30fc12e885484e7 0x976223800310ce 0x1ea461f82630469 0xe1c0e2825d18ee) (w 0x92c4cc87fc846b 0x1e920e2c235038a 0xc431823598ee 0x32c0e2824b0ff2)) (q (w 0x141c2a840cb8122 0x8ec0c98162838b 0x58e00187fd10ce 0x216a125c2f90ed5) (w 0x266443187f912ae 0x31b4631800302c6 0x7143c54163997a 0x71643b885f1226))) (q (q (w 0x266412ec93b10b5 0xbe45c581c50592 0x32f40b181a5088e 0x15b44cc84b082c7) (w 0x31b42fd8e790cde 0x7160b187671afa 0x7143af8c3f0495 0x32c5b181630ece)) (q (w 0x32c01c81638122 0x30fc17c8866838b 0x92e001886310aa 0x370c49886d30f51) (w 0x8ec63b879d187e 0xbe43fe424b8496 0x92e12587f1187e 0x1e6125829700f1)))) (q (q (q (w 0x216c17c83a710ed 0x32c0b181c500f2 0xe7a03cc09116c6 0x27845ce823f012e) (w 0x24625386ed0db2 0x14fc2e280330279 0x25e4f38497067e 0x362065c07902c1)) (q (w 0x1b1a06cc107016e 0x39fc0c4413d8a4e 0x210c436881d0936 0x25d443a8c3900f2) (w 0x42443c88751066 0x58e3b480791086 0x6262c68215168d 0x6242098dab08d1))) (q (q (w 0xdcc43681070b1a 0xb240d7885d186e 0x21d403c884310f2 0x1da425081611cfe) (w 0x1e4421810910f2 0x163431c886502c6 0xb240b181af10ba 0x21d4432810910f2)) (q (w 0x210a0b0c0791086 0x58e41980791e26 0x13e46218e570279 0x21b440e80cb1a8e) (w 0x210c73f80791086 0x32c06c413d80f2 0x1e4421886d103a 0x4f4698817b0de6))))) (q (q (q (q (w 0x20740b181af10ba 0x1e4421887510da 0x1fea065c76902c2 0x36603c88430622) (w 0x11a41a48ab11065 0x133418e80791086 0x1e9c0ed80ed01aa 0x19c425c8865155a)) (q (w 0x1da403c88430212 0x36430180cb10a2 0x25c10c881a81b3 0x25e25d851f18fa) (w 0x2dc4cf8efb12fd 0x1e9c0838bc9017e 0x21d4421886d103a 0x21e416480790ed2))) (q (q (w 0x210c73f883301b2 0x214402480790ed2 0x337c43a40cb8196 0x210c06cc7a71066) (w 0x1cc121410780f2 0x200425e888080e7 0x1e24263845d0646 0x30fc43c86211266)) (q (w 0x21d408381af10ba 0x313c724843c820f 0x4f625c85171a06 0x1e43fd8e871085) (w 0x58e14e81e282c3 0x4f63388f3b0279 0x124c44b81ef0981 0x7404b80750aea)))) (q (q (q (w 0x27cc1d6845707b6 0x4f443c8c3f10ba 0x4ac0a984bb0396 0x41c42880cb00fe) (w 0x115a04bc87502c2 0x3400e83ad00ea 0x72c0a9812b0772 0x16602c885c827b)) (q (w 0x41c42881630195 0x284c437833882c3 0x25c43c816102ba 0x30fc02c41618196) (w 0x1fc0a9816110ea 0x25c065810710a2 0xc610879e80b3 0x1fe02c807901ae))) (q (q (w 0x8c402e80a30e59 0xff42e789850436 0xf042d6840902b6 0x19bc26684d51a7a) (w 0xd2427d841f0c42 0x16406b841f00fe 0x3cfc3b3407f80f2 0x1e402c80d700fe)) (q (w 0x19bc2fb8b1080ff 0x1d2c47d83490c42 0x1e406b80030f02 0x310a03fc07f00b2) (w 0x1fc3ac877908c2 0x1fe02c807901ae 0x1fe404bcadb0f49 0x337c3b640a39266)))))) (q (q (q (q (q (w 0x370405180cb8f0e 0x1e406b866f00fe 0x2b6c3cb40a380b2 0x370405187eb0ef2) (w 0x22dc02c866f00fe 0x2104151884480ff 0x1fc0f580a380f2 0x2aaa083c41f19ee)) (q (w 0x28c08388771d1e 0x32c3bd40a380fe 0x2aaa051c0790146 0x1de403c88250d92) (w 0x1fe03f80a3106a 0x28e2978f2d106d 0x211203fc07f00f2 0x1e442080d70c36))) (q (q (w 0xe442f40cb80b2 0x30442d41078ed6 0x24cc43489b91cf2 0x1fe2060c0590bee) (w 0x32c03f80c11266 0x1d8401c88548183 0x58e4998f3e82c3 0x58c49989b91d11)) (q (w 0x32c060827100b2 0x255c01c885a8183 0x186c43187f90ece 0xc060807f13da) (w 0x12c12e40cb80b2 0x1644f6861b0ece 0x30425282d500fe 0x3bcc1ee404b8196)))) (q (q (q (w 0x1e1c4cc878b0cde 0x12c03c877b00b2 0x1d6a025c0790146 0x3cfc420407f8162) (w 0x25a051c93300f2 0x13c473140979266 0x1d9c04b87f9052e 0x12c02c80a31266)) (q (w 0x28e3128058812f 0xb24311404b8096 0x2112025c0970096 0x26543cf409781ae) (w 0x32e21780148183 0x12c2638bb31c8d 0x940dc40d780b2 0x217c28d81770e6e))) (q (q (w 0x1544624803b06da 0x372c41a8821045a 0x9201dc00310ce 0x5dc39b81b900be) (w 0x13141de885f0a36 0x2084116804b0076 0xc4338dcb106a 0x9602c8079012e)) (q (w 0x9201dcc4906d9 0x12bc02c402581ae 0xbea012c04b004a 0x16c406186851bb6) (w 0x35e406f8d5500d2 0x17e002822d01ca 0x37e0018b9710cd 0x1ec3a489d71759))))) (q (q (q (q (w 0x4ac06f805f0ffa 0x1dac438800310ce 0x115c624826480bf 0x126460d87a881bf) (w 0x1ec3a4842501be 0x20d402c8079012e 0x1ec5df87fc80f7 0x17c41a810702ee)) (q (w 0x14bc06b88670ed6 0x25c0258003004a 0xf72012c07900b2 0x12c43b84c71372) (w 0x15c2012c02500b2 0x32e406f826513e6 0x28c012405f8006 0x1e47478840804b))) (q (q (w 0x28e5cd803a80f7 0x210206bc9990049 0x216a06fc07913b6 0xb2403d80a30636) (w 0x16406b884f01be 0x17c22b407b804a 0xe43ce405f8932 0x37e1c487528147)) (q (w 0x1e9426a805f09f1 0xc43182350ff2 0x1d9c03c852f00fe 0x17e03d805901ae) (w 0x183c29d81ed0309 0xf6c4f98eeb1a06 0x1ee25d84570bde 0x1ec3fc8d1310b5)))) (q (q (q (w 0x72c0f18497052e 0x20c44ec876702a6 0x17c25d80250c56 0x16400188630096) (w 0x1e603c80d71082 0xb2401d888510b5 0x17c25d80d700f2 0x96012804b00b2)) (q (w 0x367201dcde1026d 0x21da025c2770a4e 0xf5c433405982fa 0x1e6192878a80bf) (w 0x2bac1918a5312e9 0x2402c407b80e2 0xe342ac807b1082 0x16601283730002))) (q (q (w 0x214c403884b0799 0x94427800107c6 0x10444c4405980b2 0x127c048407b868a) (w 0x1a343ad40918ede 0x1643ae80250002 0x35e24d87b080b3 0x1fb403381971895)) (q (w 0x23f415c879910f6 0x4401883d108a 0x20f41104067804a 0x94072c0011006) (w 0x9409bc0010f32 0x402c883b00ce 0x142c3cc4067804a 0x20f442288fd0572))))))) (q (q (q (q (q (q (w 0x4dc01280011006 0x20e209bc059004a 0x8a41ab86030426 0xc2418787ed05e2) (w 0x23f415c879901a6 0x4401883d108a 0x1e6401280e5004a 0x4dc05f80b71896)) (q (w 0x9402c800100ce 0x1bb46f2837e80cf 0x4de09f80e583ea 0x187c20c85930515) (w 0x1ec038813701ca 0x19c00489f481cb 0x378418c4137804a 0x110c51184650bbe))) (q (q (w 0x95c12a80e50c3a 0xdcc1c68dad1ae2 0x8b405b80bf00e2 0x4dc033858113fa) (w 0x16bc66484a881cb 0x283c3de8a2317ca 0xd242bf888f14e2 0xee082803a827f)) (q (w 0x16c466482c306ed 0x4fc2ee84430b5e 0x15fc5388a0f0f7a 0xecc53a41058692) (w 0xadc2e085c70616 0x137430e879519de 0x106408284f301aa 0x1ec6e289890122)))) (q (q (q (w 0x345c2bf838d0902 0x19c09b80e50692 0x16602c84f106e6 0x2102033c0010049) (w 0x16602c806713b2 0x1d6a03dc0011081 0x9402c80918002 0x416048802481cb)) (q (w 0x4de16485250e99 0x16407282fd069d 0x9423780e4827f 0x4dc072416380b2) (w 0x1d9c002813f02c6 0x43f6405980b2 0x4de000883c81cb 0x1e6209fc0011089))) (q (q (w 0x441b41638002 0x135475d810a82f7 0x36320bec0d51112 0x440141858476) (w 0x65e00488528313 0x30420d7c3930ff9 0x1acc33c86db00c2 0x1e5409240618d5e)) (q (w 0x1b741a483d30242 0x34c0b141218d8a 0x496000883881a7 0x34a0e2c0111061) (w 0x10d406540d3826e 0x200c12281628197 0x2104012822d107a 0x94033805f0212))))) (q (q (q (q (w 0x7ae37588448213 0x350426a8d470035 0x7ac05f80b70f52 0x42442288711042) (w 0x6e084887700ce 0x1d2410384e304a1 0x65c3d480d5134a 0x211401e80790036)) (q (w 0x94c084882110e2 0x9402c806700be 0xb1415d81848037 0x8ec5ed82710d26) (w 0x75c1778184816f 0x2dc187830912ca 0x2f6c138869303e6 0x9e441e40b78476))) (q (q (w 0x82447f8af0817f 0xae416282bb0382 0x8b44fd8245061a 0x2403c84c71082) (w 0x19c05f80b7007a 0x33f40c4403d804a 0xf600d8025007a 0x1354438809b0f51)) (q (w 0x6c01e813f0f52 0x2a8c194409b804a 0xf441a809b10a6 0x209200dc0590036) (w 0x43bd403d8002 0x2de2508b668137 0x1e72084c0110fd9 0x114a0c2c4bb1942)))) (q (q (q (w 0x183424c816f0b16 0x920ebc30b1b9a 0x6c4cc81eb80f6 0x7ce1e58b9283db) (w 0x389c42d8d190f0d 0x522109c6290f4a 0xb24043893b079e 0x1641098830810f)) (q (w 0x6a0a4c1ed0036 0xd620a4c1491332 0x6c3158819022a 0x84e3d0811583da) (w 0x13ec0dd86ff0851 0xe94409884b09aa 0x3544d281150752 0x5240f680590426))) (q (q (w 0x1d6200dc01b1332 0x41208ac0590022 0x6c3a641058036 0x6c08a875c8293) (w 0x1d6c004834e822b 0x456012801b022a 0x7ca0ddc01b0ecd 0x2c5c07487570d4e)) (q (w 0x2b8c2c68d35040a 0x6c237876300b2 0x3a601281bb020a 0xe5c2208343127d) (w 0x6041f0802f03ba 0x256429c81f1120a 0x147c19a8ed71476 0x3c0c074875f0ad2)))))) (q (q (q (q (q (w 0x18ac08a80590eb2 0x9400d810508de 0xcd40eb846e805f 0x6c3ac8025020a) (w 0x2dc5e640e980b2 0x87c20d86c5119e 0x1d8c00285cb0b92 0x3a408a8239181a)) (q (w 0x11bc0dd8dc50ebe 0x60600d8025020a 0x2dc3198b5509e9 0x140c085b10d8a) (w 0x3a411c8c0d0ec6 0xbc3b08dc50ebe 0x6c012846f0376 0x454082814909aa))) (q (q (w 0x1b1405b8bee8303 0x14646cd81b283af 0x75c10f8ae7031e 0x3a40a481810b16) (w 0x371411c875f066a 0x1d8c002802f0ec2 0x303408a80590eb2 0x6c082846f0376)) (q (w 0xb43a6402f804a 0x454237802f0ea6 0x6ec0828763000a 0x399a00dc01b004a) (w 0x9c00d8103008e 0x9e11d825b04b2 0x2f9415484a70241 0x14940a38b7303fa)))) (q (q (q (w 0x40c0028abb1982 0x1e62016c2c90036 0xbe0338025037e 0x236c0338bc11081) (w 0x19c0d7802f0476 0xbd40b14047804a 0x73a02cc0250eca 0x119c70b83c91a16)) (q (w 0x2dc02581a90356 0x134c6c1898f015a 0xa6c0ba86c50dca 0xbcc1778e0b004e) (w 0xb242458c6b033a 0x6c08180050eca 0x16411d8b43034e 0xe22013c0470b02))) (q (q (w 0x19c3f6801b010e 0xc9c42680c28097 0x200412f85dd047e 0x6c08181771262) (w 0x12c35c8790815b 0x1401387ed0592 0x19c2c0801b0206 0x1ecc3bf4027808e)) (q (w 0x4744f380310396 0x29c05c88f3182e 0xbbc4b2816f02e2 0xb24245862905e6) (w 0x19c289876511b6 0xa7402c823b0036 0x94023860b0b02 0x9e023824f004e))))) (q (q (q (q (w 0x2bc2018c0a30f2d 0x107c4b5858b1766 0x21142638039104a 0x11e00d80670a26) (w 0x97c010803f1c19 0x26ec15c81b904b2 0x11c1f3808902ee 0x131c676873b02a2)) (q (w 0x6c289810300f2 0x19c422822d0c42 0x7ac49981eb004a 0xa4418081828043) (w 0x19444f388f7009a 0xf6c00685e50be6 0x54c0e583ad11c2 0x211425c801b004e))) (q (q (w 0x1dea006c02100ce 0x7ac116800d1576 0xb2450d400d80ce 0x2ac4124021801a) (w 0x20f400d8103000a 0xa1424a403f80ce 0x45c3288047866e 0x1e62025c1510102)) (q (w 0x8439d804b007e 0x19c3bd80270036 0x6c0338513001a 0x4a42ba813a8043) (w 0x1d424981c70432 0x19442f7812f0e22 0xcfc22b83ad07b6 0x18a441c803918fa)))) (q (q (q (w 0x9430581cb0976 0x1dec0a9800d0c56 0x19c00d80270042 0x360f5822d1576) (w 0x45c07580471c01 0x860a882710102 0x3201fc3db1dd5 0x14a025c0250716)) (q (w 0x3084017405380ce 0x14c0108835083e 0x9c033801b0a26 0xbe012800d0012) (w 0x5dc00e842d0141 0x6c08181070fa2 0x1e40068009004e 0x20d2029c02500ce))) (q (q (w 0x34004805314b6 0x19c03c81cb0646 0x12ec09e4053804a 0xab44e0834080b3) (w 0xfc42f88850572 0x14c3a4802100b2 0xbc0a981cb0976 0x19c00d80790096)) (q (w 0x940068009004e 0xe4043873e8043 0xb2450d801b06e6 0x1ae4396402f801a) (w 0x40c002802f0e72 0x144c01082c91436 0x24368801b00ce 0x20c2017c025001a))))))))) (q (q (q (q (q (q (q (q (w 0x14e00d803f8072 0x1402986b90f49 0x144c01082c90206 0x3400486d100ce) (w 0x1c12029c01b004a 0x45c07580ef008e 0x9c04388290102 0x11e00d8151001a)) (q (w 0x11c05686b90f39 0xb24081800500a6 0x6c03385130042 0x9400680090da2) (w 0x2b4043402f805e 0x1dfa023c2c9001a 0x84023802f00a6 0xbe01082c913f6))) (q (q (w 0xa441768a89060d 0x17942f988f7009a 0x115c00e89e700b2 0xeb41ed833f1dd6) (w 0xb2401381cb0976 0x1e1c00d802f0042 0x2664010862910b6 0xfc42d401d8042)) (q (w 0x7402582d50636 0x8600e89330036 0x129c09983d11c2d 0x1afc23e8ac5028a) (w 0xbc417b82250d4a 0x140168bc51576 0x8401382710206 0xb545a9801b0636)))) (q (q (q (w 0x940068009003a 0x72006c04b0f4a 0x13a006c00d1266 0x341b582990bf6) (w 0xa04198823c8037 0x6c22388d70386 0x6e00680830002 0x7600682d118bd)) (q (w 0x1bf423f81d109bd 0x1dec58d893509fa 0x25ac2c58621003a 0x8b4141841f142a) (w 0x76a010c0091082 0x179463e867102d2 0x84289811908ae 0x2fc0368293035e))) (q (q (w 0x6c01c80830012 0xe42484025801a 0xe406c4027801a 0xa64631402d8162) (w 0x2192016c00d005a 0x1e9c0718a711cba 0x79c41984410ff6 0x12e4330867d1536)) (q (w 0x2c401c802d0a26 0x20c00d8025001a 0xf1c3d4401b801a 0x960d7801900be) (w 0x2ca45df820303b1 0x149c298816f05e6 0xc341538a8116f6 0xa7c15c8efd04de))))) (q (q (q (q (w 0x9c406d89fb045a 0x1dac43888210c16 0x3443b813f0036 0x1dac09f845f004a) (w 0x96006801b10e2 0xea003c01b000d 0x27f41a4810b0052 0x1daa014c0710902)) (q (w 0xe52016c01b0cba 0x42c02e8c5d14be 0xcd42828051005a 0x6402f8029106a) (w 0x4fc22f8007035e 0x1dac291802510a6 0x1e00688210036 0x6c00380090121))) (q (q (w 0x1c00480d2804b 0x17cc1364025804a 0xb600682d111c2 0xb2c17988990115) (w 0x2dec186877b054a 0xa7c116839913f6 0x243ad88030c16 0x3282017c00d04e2)) (q (w 0x74c0d9403b898e 0x2b9c10085b10a32 0x2264096803f8382 0xcd401d877b018a) (w 0xa94466841f0506 0x8b44fd830d0572 0x2430186211006 0x940d7801900be)))) (q (q (q (w 0x1c004875b1082 0x3400080bf0036 0xa0c0b78dac8077 0x341688ca104da) (w 0x2d429b806e808f 0x8b4401828313fa 0x17c023877b1942 0x940d78019048e)) (q (w 0xec08c8841045a 0x6c000875b017e 0x1e00680070012 0x1dac22386cd10ed) (w 0x32f441a85470036 0x9600388790bf6 0x2f201dc013044d 0x6c3b48047997a))) (q (q (w 0x38f2025c025000e 0x2ecc136404d80e2 0x1343fd82470dae 0x340ac883310ca) (w 0x345c4826e809f 0x13c00c829f15ca 0x1c400d8875045a 0x12c00381591066)) (q (w 0x960128047001a 0x6c3b481591ddd 0x3400380251086 0x24142f78458808f) (w 0xcd42b6804b824e 0x340238835009f 0x1dac012809713ea 0x22f2029c0470036)))))) (q (q (q (q (q (w 0x14bc3b38e031186 0x25c003801b0a46 0x14c0238661004a 0x6e0e68baa800f) (w 0x340e681b10fd5 0x10e43fc401b8036 0x1c00d8f290362 0x11c012809700a6)) (q (w 0x3ca43f74059801a 0x6c33080590362 0x9404b8053000e 0x6c060800d008e) (w 0xc04b8053000e 0x49a003c025008e 0xc200dc50500a2 0x2c0a012c5230b0e))) (q (q (w 0x1ec11680478002 0x18e41798b9880a7 0x14a02cc64d0c6e 0x382c0394025804a) (w 0x2bac37686e900d2 0x19e13886931aba 0x6841a284991a3d 0x19c08f81f509a6)) (q (w 0x52c4b580678b26 0x1e94116841f01ae 0x9c434985230b0e 0x14c01c80250ab2) (w 0x6443264025800e 0x9c434982f51b12 0x20b4418803100d3 0x14c00380390a46)))) (q (q (q (w 0x13340498d1c80db 0x373c66787450f0e 0x38c1208ad705ea 0x162037c2710d26) (w 0x14443b68499059e 0x1a4c39680931a3a 0x1e942118d9304e2 0x541f4806f09d2)) (q (w 0x1b40038bf918fa 0x960298025090a 0xa0414783311141 0x14e03f8447003e) (w 0x16622f85870a25 0x347443a81650f11 0x2fe463a87471c92 0x16463e8e5f05ea))) (q (q (w 0x9402987a7000e 0x14e034874c804b 0x166000875b0ec6 0x9c434982410e99) (w 0x1b63b480010eb6 0x9ec13b818d1459 0x94036876680e7 0x2fbc3a64025800e)) (q (w 0x7240b1406d894a 0x1c01282710d26 0x7144204079826e 0x34541348e048107) (w 0x1b8c4cf84450e0e 0x21e06d82710d26 0x1c404389150d7d 0x2d145408e93150e))))) (q (q (q (q (w 0x1c06d810b0f7e 0x2ba03cc02500f2 0x7fa043c9291a46 0x2b7c4194089801a) (w 0x3403c8159004a 0x1e611681f6804b 0x400681010eb5 0x2ac3c8408b804a)) (q (w 0x1fd422f80050a5e 0x22c291802501be 0x16ec3f940a1800e 0x221c1bf80630692) (w 0xc8c08b807500ba 0x18e00685ef0bca 0x133404680930a21 0x18c0648465112e))) (q (q (w 0x77c2f98441042e 0x12ec1d6833f08ae 0x31f400a81530396 0x1f12031c00d17f2) (w 0x37c0508063153a 0x1c31585230ea6 0xffa031c08b004a 0xe0c739829302fe)) (q (w 0x341238039097e 0x27ec02a81b28073 0x91c6ef818b045a 0x1d3202ac00d06e2) (w 0x14cc15f88cf05ee 0x8b467a830d13f6 0x1d63b18007000a 0x1d2036c06d0e95)))) (q (q (q (w 0x8e402a80c90a4e 0x6401c87610ece 0x140c2194055801a 0xe0c149817f07fe) (w 0x1d60068247097e 0x67c59289fb0b39 0x1ba41d788cf0e2a 0x2db454381d5186e)) (q (w 0xcec1ed872507d2 0xd243b180070a46 0x6400280750ec2 0x1d4036800d00aa) (w 0x22c031845f0a5e 0x346400b4055800e 0x1c31580390eb2 0xa4c0f18098802f))) (q (q (w 0xc3201cc00d0c56 0x27ec11682bf0856 0x17643b38cc910fa 0x377c0c5854b0ba6) (w 0x91c0028a8703aa 0x341a483710ec6 0x1b600680190ec2 0x116c1918d590ecd)) (q (w 0xd243b180050976 0x18dc253835c80eb 0x18ac15982cf056a 0x1d43a58763000a) (w 0x110c222854b032a 0x1ef41fb84410bb2 0x3244478a71141e 0xe43b0834900da))))))) (q (q (q (q (q (q (w 0x6402a84f1002e 0x94003852300c6 0x39200bc00d0116 0x5f43c84055804a) (w 0x18c098800680c7 0x9400b87ef00aa 0x18c68c8f1e80c7 0x1560128055002e)) (q (w 0x1543b98bc7000d 0x32f44204055804a 0x31c3cc40639062 0xf468c8cbd106e) (w 0x245400380630312 0x5ec055816280c7 0x18c00386f1122a 0x3440c5808880db))) (q (q (w 0x1ed43cc80ed1bbe 0x42c06480a900da 0x91c10b812b13fa 0x15403180710de2) (w 0x123a031c00d002e 0x21040418819033a 0x26a036c7871062 0x1b6003806d1762)) (q (w 0x22a203ac011091d 0x2c64021834d00c2 0xb3c05d88990f3e 0x27f408580a90136) (w 0xdcc1c68071122a 0xa0407b4043801a 0x1b2030c609010e 0x1c29180630086)))) (q (q (q (w 0x9400b80550032 0x7540e04043801a 0xc3415f8315101e 0x1e9411689fb037a) (w 0x2a1c00c89150082 0x5c02a8043000e 0x213a031c00d004a 0x292036c8311a32)) (q (w 0x377c0e080c91432 0x5bc0d9818b0402 0xae415f82ed04da 0x1b411689fb061a) (w 0x91c5438063122a 0x10c00b802500aa 0xf62031c00d000e 0x2dcc119406d8ffe))) (q (q (w 0x8743d280878776 0x3a4c3c38819129e 0x22e0038915150e 0xafc0528335007d) (w 0xc343ba87790f02 0x22c1168bb113f6 0x1c00c8a87122a 0x9402a8063001a)) (q (w 0x1e7a01fc043002e 0x6437889950052 0x10c02a803f0a46 0x1fea00bc00d002e) (w 0x5c3b480250742 0x5c43a4019801a 0x340688b648053 0x35cc67b87a70216))))) (q (q (q (q (w 0xa411689fd083e 0x20cc038881d000e 0x1fec421806110a2 0x5c0ac8019004a) (w 0x3bb400c4025801a 0x5c0ac8833004a 0x9cc4f34017801a 0x247a00cc387003e)) (q (w 0x32f400c87671286 0x643a980170502 0x1fc00b8cbd0502 0x1e9200cc0170c16) (w 0x2140c9804d170a 0x218c3668848803f 0x1b343fc40259056 0x9400f87eb0fde))) (q (q (w 0x7e00185fb088e 0xd4181820d01f1 0x17ec33984c30c22 0x375c20080030f6a) (w 0xb74057800d076e 0x1c3158cbd003e 0x18ac027401f802e 0x960068017000e)) (q (w 0x1fb40c988411222 0xc00c801f1076 0x1ed41b34019802e 0xcd42b6801a803f) (w 0xc200dc00d002e 0x1e92014c75910e6 0x2602018ca731a5a 0xa640188cdf0d1e)))) (q (q (q (w 0x3c8c00684550326 0x148c0148f270256 0xd600c8017004a 0x46c018805d1301) (w 0xc600681930532 0xc43b382a30e95 0xa479380c9006a 0x640038523004a)) (q (w 0xa644594029802e 0x1d32018c00d002e 0xa4297803110e6 0x1e7a014c01908be) (w 0xa64459809519be 0x5843b088631056 0x5c00185230052 0x9ea014c00d0032))) (q (q (w 0xc60c980db15a2 0xc201ac065016d 0x640148f29004a 0x8b450a879e804b) (w 0xc01288630053 0x10e406f4025802e 0x9400c87f90a46 0xc4459852e8063)) (q (w 0x9400c845f124e 0x12a018c00d002e 0x148c3f587e9066a 0x9400b80070c56) (w 0x1fcc00c8dcb001a 0x1fe401880170006 0x164422e403f804a 0x1fac5d887730976)))))) (q (q (q (q (q (w 0x1fe401f87ef0036 0x1c01287f30062 0x6600c80170006 0x5c003862b001d) (w 0xec412400f801a 0x3414a82470bfa 0x112c07f89e68037 0xb841b48a9501da)) (q (w 0xaf414a82470696 0xea012c00d002e 0x3414a82470bfa 0x2104151877a8063) (w 0x6c00380250062 0xa54123834b001e 0x1e0068019002e 0x91c418822d03f1))) (q (q (w 0x6400b8295001e 0x34b43a6401b801a 0xc3b0844f0192 0x5c0138295000e) (w 0x96006801b0032 0xee0068b8905c1 0x9403889d9045a 0x5c00c80070036)) (q (w 0x1c21d8836800f 0xa54123834b0062 0x6e00680170032 0xea012c9db0ecd) (w 0x10ec297882700e2 0x1c0138025045a 0x91c1a58031001e 0x6c00b8019052a)))) (q (q (q (w 0x3c423b4007801a 0x279a007c9e703ca 0x9aa00bc07700fa 0x340f44019801a) (w 0x96006826c8037 0x91a013c00d04dd 0x3416c4031801a 0xfe00682de8077)) (q (w 0xb8a021c00d124d 0x34175404b801a 0x13e00680f4809b 0xcf202ac00d0219) (w 0x340af4061801a 0x19600686f880c7 0x2ca03bc00d029d 0x34172407d801a))) (q (q (w 0x22e00681b0810b 0x5b2046c00d07bd 0x3421d4093801a 0x286006844e812b) (w 0x12fa053c00d14dd 0x3415e40a9801a 0x2be00683be815b 0x43a058c00d084d)) (q (w 0x341cc40b3801a 0x2e60068332816f 0xa5205dc00d0525 0x3411b40bd801a) (w 0x30e00682988183 0x15a063c00d0269 0x341584057801a 0x35e00681e681a3))))) (q (q (q (q (w 0xe1206cc00d03f5 0x341da40df801a 0x3a6006850281c7 0xda04cc00d0131) (w 0x341c84037801a 0x29600680a481d7 0x302006c00d0379 0x5bc01240c18bee)) (q (w 0x1d64053883281df 0x3c60bd8850814f 0x2c207ac75d090a 0x3f40e382af030e) (w 0x1f600388d700fa 0x17ec0188037044d 0x2e6c62440138026 0x292409c80c6806f))) (q (q (w 0x31e02681868163 0x1da207bc99500ad 0x6bc3fd40f988de 0x3fe1c5887481fb) (w 0x1c42e83e710bd 0x1d7c07187f08203 0x1c41aa4105800e 0x111468a810b04d2)) (q (w 0x922067ce93019e 0x1b9c067899f0112 0x3a4c36286bf192a 0x5e474581b48113) (w 0x33e3618685192a 0x3ac01281ef030d 0x1ce3748072804b 0x9600380250285)))) (q (q (q (w 0x62075cb5b0be6 0x209200cc007018e 0x4a063c007062e 0x1fdc5174013817a) (w 0x1174197812e820f 0x34e06980e48217 0x2413c854101f9 0x34e08180d308be)) (q (w 0x26a086c3c507d9 0x235a04dc16315ae 0x16a087c1a50a0e 0x45624e84a3049a) (w 0x1a4427d841300b5 0x134c02d411b8946 0x46e34884a30236 0x1a4427e841b00b5))) (q (q (w 0x1e9202dc4f909a6 0x9a08fc78715ae 0x165c24182b902de 0x443a40278b1a) (w 0x48407f88408243 0x26e405c87668243 0x20ca090c1210bee 0x45a093c001021e)) (q (w 0x45e0958e21164e 0x49e09380451081 0x1da204dc09b10e9 0x6743b641298122) (w 0x26c07a80050b0e 0x26e07a8121024e 0x1074610840b0f85 0x1e44093ca1b057e)))))))) (q (q (q (q (q (q (w 0x4b607287f5150e 0x30842058d4716dd 0x4b43c884d5025f 0xf6c474801507d2) (w 0x3943f5819d0ee6 0x3d404d87fb0fea 0x3a04dc121000a 0x111c0878bc300fa)) (q (w 0x544040811c801f 0x1e9417a830d1512 0x1d9c06187f9023e 0x1f6090809b1062) (w 0x2ec05080f31081 0x54404e40818252 0x1dc10880b10e72 0x135401b40778032))) (q (q (w 0x8ac03b876d00da 0xae4187819d0436 0x2ec00c803301be 0x2405780a90062) (w 0x2cc04080f5000a 0x3b414480a10032 0x2ec0188603009a 0x4ba019c87500fa)) (q (w 0x82a01bc4d5024e 0x33c0c5821d05ee 0x38406e85d90522 0xfac23484630192) (w 0xdc7ad83f107de 0x9c426a8b731842 0xdc4543874d0062 0xcc3af876301f2)))) (q (q (q (w 0x180c00280f50102 0x62019c00700fa 0xde06f80990162 0x2f404588310ece) (w 0x1f401880330006 0x14427b8d948067 0x1b60a98bf9040e 0x47c3fc40779062)) (q (w 0x1dc03d8009015e 0x1434394407d8066 0x18407680990103 0x640268119198e) (w 0xc405d80a901ae 0x13c403b800100fa 0x30443a40618066 0xce3b3803300c2))) (q (q (w 0x1fe2030c00700c9 0x213c0198061008a 0x2a04295806280c3 0x3a4c06a84d50776) (w 0x41a031c12b00ae 0x6ac195407794ce 0x1043d2407780ee 0x182c032886901fe)) (q (w 0x1da020c0070066 0x1aec362871b0dba 0x83c044407794ce 0x2a1c4c98b7300ee) (w 0x4ac3cd80778066 0x65c403884b04e2 0x1040bd8061108e 0x21c3cd407d800e))))) (q (q (q (q (w 0x1f43be894f043a 0x5ec0cb8a871d26 0xcc020884b100e 0x6451080a08083) (w 0x22605e807d8062 0x40c032845f10ea 0x1c03080410066 0x7243d24041909e)) (q (w 0x21a4305806181fe 0x40c3fc80830092 0x26634980410066 0x37d418486950619) (w 0xeec05a8b3d07ca 0x24543c58057018a 0x1da04dce9319fa 0x1c3ba877f0f06))) (q (q (w 0x87450c8086813b 0x274167894f16a6 0xcc5438e9301aa 0xcc09580768067) (w 0x21d407f80090f4a 0x2064434885b0106 0x10404c809504e2 0x192019c831000e)) (q (w 0x1c07540419dfa 0x1c78c806480ef 0x21e00380408107 0x25602580030ae1) (w 0x210403d860110ea 0x11404cc0070ece 0x104427803306e6 0x106003884f0066)))) (q (q (q (w 0x218c00180ab01fd 0x1e9402680ed1caa 0xdcc3b380990176 0xc442d88691032) (w 0x11600387f90c06 0x10402289d900c9 0x1060038033109e 0x30407f806f0f49)) (q (w 0xdcc3b3809917f2 0x182c030807a808b 0x1fe402288691032 0x17dc339844c808b) (w 0x202030c0070006 0x35c0d18cc701da 0x3a401c804d0032 0xe601880a90176))) (q (q (w 0x1ec07f80451b4e 0xcc1b9806110ea 0x11c07240338082 0xc4c0394041845a) (w 0x3244778e590836 0x258450082cd057e 0x1e742cb81170b1a 0x1c116874d0eda)) (q (w 0x8c0a68587033a 0x1a4c6468009015e 0x16d2022c60b01ea 0x106c37487211c6e) (w 0x258450088ef1cb2 0x8c02288291346 0x240578693045a 0x182c07a8041191a)))))) (q (q (q (w 0x2d640cf4023800e 0x2584500837b0b2e 0x2bc64680230fe2 0x182c07a80410012) (w 0x1c3498033045a 0x1d6404a88328047 0x9c3ce4045800e 0xa4003822d142a)) (q (w 0x30c33780af0053 0x1e400185f70172 0x1cc50a874c80e7 0x9c0574073845a) (w 0x10c0018c630fe6 0x1c03987f10ff6 0x20cc2fb8044804f 0xcc01180268087))) (q (q (w 0xbc00685408047 0x40c000869300ca 0x65a013c007191a 0x1a4c013817b0336) (w 0x340724027991a 0x323401387ef035e 0x16a013c6930002 0x46c003806510da)) (w 0xa7c43c80b70f12 0x194081869310da 0x2f800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761401),(1,2040039),(2,548888),(3,229),(4,16979533911),(5,8560325195776761331845),(6,37783101304552712722464793),(7,135254360268953),(8,15101255881),(9,16711868599),(10,14631420108),(11,110510717673609),(12,12349489284),(13,12617973938),(14,139105000063133),(15,7933000757940633665632),(16,76472454197875296030171191),(17,123157516714008),(18,990895284061208733),(19,1008906380210216985),(20,1035929077754503223),(22,16979886237),(23,614073270185674106341584986137),(24,1499315),(25,112),(26,309517049934652084348292300846),(27,76170813043320236853837977),(28,123707340300413),(29,16980091053),(30,109959283654728),(31,139103322210477),(32,100063679225942),(33,109959216431128),(35,66526225293360),(36,123708548251768),(37,136905708339353),(38,12349489325),(39,16980091054),(40,123709689569481),(41,376371555044060150783491366936),(42,1153060605512843447),(43,100613635686425),(44,45943793376372018177826840),(47,1035945570361876582),(48,16711950536),(49,55314149083508115488915481),(50,125350835830809),(51,93546427860026345927706645838685071781322431744311340),(52,37783101304547214157602847),(53,26390829408273),(54,123708548292761),(55,8302016686613380653087),(58,118210990366816),(59,990901881802064029),(60,136347495833655),(62,117660093702296),(63,117655797940248),(65,1116992771199868953),(66,1026921882056859798),(67,53331213344793),(68,136903560454296),(69,16980582583),(70,16980410525),(71,515044717463179285298995593348),(72,83571004588056),(73,139103389237431),(75,136903559970902),(77,76169078846682335413985305),(79,563003285842878544),(80,12349530262),(81,110511187066910),(82,309519165886850775080480530457),(83,1013419875374792728),(84,12282265753),(86,16712007863),(87,16912449560),(88,7416442399126419873925),(93,12416639129),(94,16711622839),(95,117656066662507),(96,16711950489),(99,9335065928874358128695),(101,119860794826897),(102,18777495616067495222860172621615841324),(104,127005875183751),(105,1116992771468501017),(108,118209782317209),(111,12617965721),(113,100615582621809),(114,100063679004726),(115,1071983719941390526),(116,101167351931027),(118,12819292332),(119,12617924645),(120,136354475016278),(122,136354475016216),(123,824226907368792089),(124,1116976278793805848),(125,138555177050236),(126,1117010367546884150),(128,136353804157028),(130,563012082539610136),(132,1013420429291470902),(133,120960440713417),(134,32039854998555396451901444),(136,70125113953008977955586180),(137,1139547610359300296),(138,2292174757820849870430089658163229),(141,279806488991802962698515701789),(145,139103322054790),(146,125352446558294),(159,138546787590230),(160,963856090553565245),(165,68727060693037),(174,139101711081605),(179,1153060608801169580),(181,139104932921559),(189,123153423269974),(194,1013420427613863966),(200,20771479608894108274585545547817779231),(203,1008874494372872279),(204,950370032562618505),(205,309519165886891319022804459545),(214,309519165886913822726484787230),(215,963870384137904182),(224,32038858770779428822024222),(225,16980353230),(229,15101100189),(237,1153060609338360028),(240,53332153049119),(259,15101173961),(268,1040455772629557383),(273,1134986279256268822),(279,45943793376372018244681745),(304,4612172457768839995430),(307,9335169456133538242633),(321,1139528366891671624),(326,123157516910640),(341,1044949476249731207),(345,1134992878205804568),(365,2535581006945598044784762057752606),(371,9445872513899271258321),(372,2535581007550245593172348359770142),(380,16980304073),(393,33551454981412405790564396),(395,9335079445721493610551),(448,62127709167641),(481,4095636594410358423596),(490,9298285040065083850942),(493,1794205),(494,140754468937948),(497,1139533865389334624),(509,75263860509777120109789329),(543,138548934959201),(566,2150158273491347520844867620093956),(577,59380540940324),(616,76170812957718852141654041),(631,123160269340877),(656,15436906723),(666,1116978477884440689),(678,9150287690829338124389),(680,120959769034865),(707,53332152868895),(715,68727060865084),(752,68726725287965),(780,139104932864184),(786,16711950460),(798,508962289740226568),(809,1040432681274720431),(841,1491011),(848,59380540940356),(864,123152886399031),(962,56631426015279),(986,15101255837),(1035,936859236700397701),(1081,56630687752223),(1107,16845971589),(1111,309517049676330112222436392991),(1131,1802455),(1140,13758963869),(1143,68726725288027),(1150,16980385980),(1163,68010268698597895616839708),(1167,925758),(1200,563012082606932016),(1209,1026920778988101686),(1225,47830836387848),(1226,47833655009305),(1233,1026930674592751688),(1234,1677901841),(1255,9335174019656951717910),(1266,391851654179504153),(1267,9798992004),(1277,925756),(1280,68727060938853),(1281,1126035161940942995),(1333,68726725247005),(1347,1024045),(1350,508966136420106257),(1353,56631627399206),(1358,1135007172124975158),(1360,1135017067729715261),(1367,9445872513899271258316),(1402,1153060609338237118),(1404,130307430064260),(1418,7584178224),(1422,1135030265091489948),(1426,8389492795),(1442,8389091383),(1448,138553766846531),(1461,108312969494662),(1471,55528558632965),(1496,8389533725),(1504,7583752223),(1527,53332488675359),(1530,563012083211083824),(1532,1843419),(1558,563012082741321796),(1563,68725987041367),(1577,4899495944),(1603,130307430326444),(1606,925803),(1615,15101214877),(1621,16980410593),(1633,16980476129),(1658,8389533741),(1664,463922444504588313),(1668,16980386007),(1673,463926292795433015),(1686,3800466176181677580310),(1718,9150125554644139302985),(1719,423386199231815705),(1724,56628540211208),(1765,4169428084752130842649),(1807,140752388079727),(1835,463924093772226582),(1836,62129655373872),(1842,981896882443313287),(1865,5838675975),(1898,508963389520404559),(1940,463918595274367001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x19bc57a81c307b9 0x8b418682ed0f52 0x1522017c02f0bee 0x146c17684cd1c3e) (w 0x8b40c9830d1a02 0x20a022c00700ca 0xe6a02dc033004e 0x11406580290c1e)) (q (w 0xf6c001879d0e5a 0x33427e4029800e 0x10fc01a8a87008b 0xd0c179805d0052) (w 0x395c186806b036e 0x1a4c116819313ca 0x36c61b8b450c56 0xc3cf800700ca))) (q (q (w 0x161c013802f00b6 0x1c011803300ca 0x133408d84f88053 0x20d404689cf0ef2) (w 0x20ac416806501b6 0x112017c0070006 0x30dc241803502e6 0xbcc177802f1346)) (q (w 0xc4158e57061a 0xa4414882d1066 0xcc0138693045a 0x1c011806501b6) (w 0x21400581108053 0x244005c1990176 0x2414180931406 0x430180310c42)))) (q (q (q (w 0x1c305856f0a42 0x23bc015810c806b 0x1634616848312c2 0x32343af80911daa) (w 0x2bc18782b901be 0xcc1168543006a 0x194c027402b800e 0x2404880bb01be)) (q (w 0x401880af00be 0x396410483c2806b 0x163415f85cb008b 0x4144fd8a87061a) (w 0x182c07a802b006a 0x8c1388033045a 0x15bc501800a8057 0x188417c80930ed2))) (q (q (w 0x148430180310116 0x2ec01b400b800e 0x4c03e40358062 0x2c01a8769017a) (w 0x2c7427783d48017 0x2c445380ed009e 0x64026865316d6 0x3a406f80d1001e)) (q (w 0xc3b480a90176 0x180c01580430016 0xaaa005c0230062 0x188401f82e7190e) (w 0x19c425c8cc30246 0x5042cb400f800e 0x1c048812500da 0xd0c54980a28033))))) (q (q (q (q (w 0x35e4034805d0736 0x150c2b7822d0326 0x2fe40288c8d0c16 0x2a742cb4023800e) (w 0x3c03680230fe2 0x1c30585430ade 0x8c02c87528047 0x15bc00780af0032)) (q (w 0x8e003860b0a86 0xae35083230395 0x2bc2cb89a31542 0x401988290506) (w 0xaa01bc0070016 0xd43af82b30b1a 0xdc0078023015e 0x182c01985430ade))) (q (q (w 0x8e003800b0002 0x1e72015c0071955 0xde00387f100d2 0x245c0c6849904c1) (w 0xb3c03483130786 0x280454e82cd057e 0x13a401b85970b1a 0x1b4028801507d2)) (q (w 0x1d4a01bcbf9040e 0x64646803700a6 0x280200cc02b015e 0xc343af858d008a) (w 0x33d415c82bf01be 0xac0578019061e 0x2c0008033045a 0x1e5a00cc0070046)))) (q (q (q (w 0x38c16687eb0322 0xf414180af0b2e 0x64414882d0eb2 0x1c00280330002) (w 0x1c65580ae8033 0x1fec43987a68047 0x150c31580c1006a 0x4403f80230092)) (q (w 0xae0058019014e 0x304036854d10b9 0xc3b04035800e 0x8c01580350ed2) (w 0x2c0198019014e 0x1c032817a8017 0x18c004809a8033 0x245a88027032e))) (q (q (w 0x1c00580330032 0x33d416d88468047 0x3234138800d014a 0x27ec116830d054a) (w 0x8c006c0070032 0x9c00c800916a2 0x66003800b0066 0x209c41b82f910a5)) (q (w 0x1ff2011c00700ca 0x21e404488530052 0x8c22f80190206 0xfec0ed402b8016) (w 0x1ccc5f78499155e 0x40c06a815b134a 0x19bc2fb862108be 0x3f40468791000e)))))) (q (q (q (q (q (w 0x8c015845f0052 0x8b414680070016 0x39944f340358066 0xe6c1ce8337065e) (w 0x280c22480170196 0x1884290856f0126 0x5e003808b0c06 0xb40ae8af90039)) (q (w 0x42c22b401d800e 0x101c047402d8386 0x16dc217881701ce 0x17401683b106b6) (w 0x56c48f82ed1326 0x3544d28747002e 0x22c310801d0206 0xac01a808b0f4e))) (q (q (w 0xcc00580190046 0xbc04587ea802f 0x1ffc4138833106a 0x640058033002e) (w 0x35bc749846c802f 0x1c03284d503c2 0xb343c281c0803b 0x744fd830d054a)) (q (w 0x146c00a8b7f07d2 0x1dcc3f983db11d2 0x1fec2f08c370006 0xa43fa87f112e6) (w 0x64005822d00ca 0x1c3498033002e 0x7436087ee803b 0x106c457401d8066)))) (q (q (q (w 0x8b44b0822d0826 0x1c0198065186e 0x8c0d689fa8047 0x8b4436885d103a) (w 0x9c401980170032 0x117c04480070016 0x74005810300ca 0x1d40444017800e)) (q (w 0x40c00e801710a2 0x1faa00bc0190016 0x7600b88270052 0x7401880bd0035) (w 0x5c41989fb0572 0x4fa00bc0330032 0x34c024401991fa 0x31a00dc6250206))) (q (q (w 0x1fac4198d090012 0x6e00d8061106a 0x13c2b785b902cd 0x64338800f0076) (w 0x88a007c007027e 0x9402b815501aa 0xae404d80310976 0x8b40078009061e)) (q (w 0x5c019800b0036 0x2c00b81030092 0x3ec05e8618801f 0x20cc68482828033) (w 0x6c00c800f106a 0x422007c0170016 0x66019822d008e 0x640cd80a50f21))))) (q (q (q (q (w 0x1a4c01984f1191a 0x3c00581030092 0x1a8441d4019802e 0x17bc00a83230432) (w 0xf6c474845d0aa2 0x4441c84bb193e 0x5041874015800e 0x8b441c858d002a)) (q (w 0x1dfa008c0070022 0x7041048bf5030a 0xa941678c8d014a 0x2a1c186830f16a2) (w 0x44003862b045a 0xcc00780170016 0xba2008c01904e2 0x66c67a830d014a))) (q (q (w 0x1844d18833007a 0x44414882d0ffe 0x8b400b84f1001e 0x2e003800b0066) (w 0x3e003812510b9 0x1e400080bf0041 0x3943fd4011815e 0x45427e40118022)) (q (w 0x99c0084015883e 0x2c1b9803301ea 0xc0894011815e 0x2c1b980af0022) (w 0x35b40324011800e 0x5e003802710a2 0x19441b816b10a5 0x543c04019800e)))) (q (q (q (w 0x8b458a8f291092 0x6e6e587f2802b 0x134404680150fde 0x5c00185710032) (w 0xdcc01986930022 0x37a008c0070016 0x5604889fb0572 0x210c05d804d01b1)) (q (w 0x5601880150ed2 0x3243298d2d10c9 0x37c05087a7009e 0x5400480f90176) (w 0xcc057808b01ea 0x2600880310016 0x56003806501e1 0x2c038863d0065))) (q (q (w 0x214c1f18850802f 0x5422f8101002e 0x4c07b8096802b 0x2c0088009002a) (w 0x8b44b0800e8013 0x1fc2008c0f5083e 0x52c4b085d100ce 0x107c116809f191a)) (q (w 0x44003800b0066 0xcc07a8009000a 0x258408240058016 0x2c019841f045a) (w 0x2407a800504e2 0x8b44b0875e800b 0x12c3ae8007083e 0x1400185710bee))))))) (q (q (q (q (w 0xcc004800b06e6 0x5c42e4005800e 0x32008c00710a2 0x24008802718a6) (w 0x1400580710066 0x194043801a801b 0x7c3be4011800e 0x21247948bb1106e)) (q (w 0xc1b980110fde 0xc2b880ad0c16 0xcc0048005001a 0xe003800b06e6) (w 0x16003831701f9 0x1da004c0af1a12 0x1264535400d8976 0x210c3da88d70f12))) (q (q (w 0x24007858d0082 0x46019800b0006 0x1fc45fc806f0f39 0x4400580030012) (w 0xc4c48f4013800e 0x28045928597059a 0x344c116858d1cb2 0x3454e40158012)) (q (w 0x1ccc0ab85970572 0x8b454680150ea6 0x242c6862b06e6 0x2c01980110026) (w 0xc5c09f40098006 0x60038001035e 0x443c8d091085 0x145e087a88003)))) (q (q (q (w 0x6000845f01fa 0x2c941c083c31401 0x6dc0b98193031a 0x1c411680e50372) (w 0x1ed429a40058b1a 0x400780051086 0x32340cd8790800b 0x1434984f1132a)) (q (w 0x2c01980090002 0x3e43ad40018006 0x342447e80550176 0x32002c0af0ce2) (w 0xb3c395874b02aa 0xc3c01c822f0572 0x1da2003c373045a 0xcc002800701c6))) (q (w 0x1600080030016 0xc3c0dc82b901dd 0x14018822d00e2 0x6019800b0002) (w 0xc005837300c1 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h120 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z185,Z1373,(R u37 Z2281 37),Z3322⟩,⟨(R Z564 u79 79),(R u127 Z1597 127),Z2464,Z3742⟩,⟨Z928,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37),Z3954⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4099,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1190 32),Z2029,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z402,(R (R Z1446 u84 84) u96 96),Z2343,Z3422⟩,⟨(R Z644 u5 5),(R u101 (R u65 Z1704 65) 101),Z2537,Z3824⟩,⟨Z982,(R u37 Z1874 37),Z2778,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4129 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1248 57),Z2064,Z3193⟩,⟨Z476,Z1506,Z2371,Z3522⟩,⟨(R Z722 u74 74),Z1761,(R Z2593 u122 122),Z3911⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2862,Z4007⟩⟩,⟨⟨⟨Z150,Z4149,Z150,Z150⟩,Z1315,Z2185,(R u127 Z3251 127)⟩,⟨Z530,Z1544,Z2409,Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),Z1800,Z2644,Z3933⟩,⟨(R u21 Z1084 21),(R u101 Z1939 101),(R u121 Z2935 121),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R u121 Z3041 121)⟩,⟨Z287,Z1389,(R u101 Z2304 101),Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2475,Z3755⟩,⟨(R Z933 u84 84),Z1848,(R u101 (R u85 Z2746 85) 101),Z3958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4106,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1197 32),Z2034,(R u121 Z3150 121)⟩,⟨(R u1 Z408 1),(R u21 Z1458 21),(R Z2351 u42 42),Z3428⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1733 u42 42),Z2560,Z3868⟩,⟨(R u20 Z990 20),(R u37 Z1880 37),(R Z2802 u120 120),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),Z3204⟩,⟨Z512,(R u32 Z1513 32),Z2375,Z3598⟩,⟨(R (R Z745 u16 16) u143 143),Z1773,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u85 Z1064 85),(R u37 Z1908 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4154 u120 120),(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R Z1337 u74 74) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3261 127)⟩,⟨Z538,(R Z1548 u96 96),(R u127 Z2416 127),Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2676,Z3937⟩,⟨(R u85 Z1105 85),Z1958,(R u121 Z2939 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),Z2017,(R (R Z3099 u108 108) u122 122)⟩,⟨Z305,Z1393,(R u101 Z2316 101),Z3359⟩,⟨Z597,Z1659,(R Z2483 u108 108),Z3811⟩,⟨(R u20 Z944 20),Z1863,Z2766,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4110 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1202 32),Z2046,Z3178⟩,⟨(R u65 Z446 65),(R u85 Z1482 85),Z2359,Z3491⟩,⟨(R (R Z693 u16 16) u142 142),Z1750,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1889 101),Z2813,Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1282,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨Z517,Z1517,Z2386,Z3612⟩,⟨Z814,Z1785,Z2625,Z3923⟩,⟨(R u85 Z1073 85),(R u37 Z1915 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4037⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4158,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1341,(R Z2217 u108 108),(R u127 Z3293 127)⟩,⟨Z547,(R u32 Z1556 32),Z2435,Z3668⟩,⟨(R u20 Z894 20),Z1817,(R (R Z2696 u84 84) u120 120),Z3944⟩,⟨(R u85 Z1109 85),(R u37 Z1962 37),(R u121 Z2943 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4095 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,Z2023,(R (R Z3104 u108 108) u122 122)⟩,⟨Z369,Z1436,Z2329,Z3412⟩,⟨(R (R Z614 u74 74) u108 108),(R u37 (R u1 Z1678 1) 37),Z2488,Z3818⟩,⟨Z956,(R Z1868 u108 108),Z2771,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4125,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1235,Z2055,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z465,Z1500,(R u106 Z2367 106),Z3505⟩,⟨Z713,Z1754,(R Z2588 u122 122),Z3906⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u127 Z2850 127),Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u127 Z3242 127)⟩,⟨Z521,Z1532,Z2395,Z3635⟩,⟨(R (R Z824 u79 79) u96 96),Z1796,Z2636,Z3928⟩,⟨(R u21 Z1078 21),(R u101 Z1935 101),(R u57 Z2926 57),Z4042⟩⟩,⟨⟨⟨Z176,Z4165,Z176,Z176⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3317⟩,⟨(R Z559 u79 79),Z1565,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3691⟩,⟨(R u20 Z899 20),Z1825,Z2700,Z3949⟩,⟨Z1129,(R u101 Z1985 101),(R u121 Z3027 121),(R Z4061 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1141 21),(R u101 Z1997 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R Z191 u84 84),Z1375,(R u37 Z2287 37),Z3323⟩,⟨Z565,(R (R Z1600 u79 79) u96 96),Z2469,Z3746⟩,⟨Z929,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z3955⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1191 32),Z2030,(R u121 Z3137 121)⟩,⟨Z404,Z1447,Z2344,Z3424⟩,⟨Z651,Z1712,Z2541,Z3825⟩,⟨(R Z983 u84 84),(R u37 Z1875 37),Z2796,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1251 57),(R u57 Z2076 57),Z3198⟩,⟨(R Z481 u42 42),Z1507,(R u106 Z2372 106),Z3524⟩,⟨(R Z723 u74 74),Z1765,Z2594,Z3913⟩,⟨(R u85 Z1060 85),Z1905,Z2863,Z4008⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z4150 u120 120),(R u20 Z151 20),(R u20 Z151 20)⟩,Z1316,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3258 127)⟩,⟨Z531,Z1545,(R u127 Z2411 127),Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),Z1801,Z2645,Z3934⟩,⟨(R u21 Z1085 21),(R u101 Z1940 101),(R u121 Z2936 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1154 u151 151),Z2009,Z3052⟩,⟨Z288,Z1390,(R u101 Z2307 101),Z3328⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2476,Z3756⟩,⟨Z936,Z1850,Z2753,Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 (R u20 Z1199 20) 32),Z2035,Z3158⟩,⟨(R u1 Z411 1),(R u21 Z1462 21),(R Z2354 u42 42),Z3447⟩,⟨Z671,(R Z1734 u42 42),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3895⟩,⟨(R u20 Z992 20),(R u37 Z1882 37),(R Z2803 u120 120),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),(R Z3205 u122 122)⟩,⟨Z513,(R u32 Z1514 32),Z2379,Z3602⟩,⟨(R (R Z746 u16 16) u143 143),Z1774,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3918⟩,⟨(R u85 Z1065 85),(R u37 Z1910 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4014⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4155 u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R Z1338 u74 74) u122 122),(R (R Z2196 u59 59) u171 171),(R u127 Z3262 127)⟩,⟨Z541,(R Z1550 u96 96),(R u127 Z2420 127),Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2681,Z3938⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),(R u121 Z2940 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),Z2019,(R Z3100 u122 122)⟩,⟨(R Z323 u5 5),Z1423,(R u101 Z2320 101),Z3372⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),(R Z2484 u108 108),Z3814⟩,⟨(R u20 Z945 20),(R Z1865 u108 108),Z2767,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4111,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),Z2048,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z455 u74 74),(R u85 Z1484 85),(R u106 Z2361 106),Z3495⟩,⟨(R (R Z695 u16 16) u142 142),Z1751,Z2579,Z3902⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u101 Z1890 101),(R Z2830 u63 63),Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,(R u106 Z2148 106),(R Z3210 u122 122)⟩,⟨Z518,Z1518,Z2387,Z3613⟩,⟨Z816,Z1787,Z2626,Z3924⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u57 Z2923 57),Z4038⟩⟩,⟨⟨⟨Z163,Z4159,Z163,Z163⟩,Z1358,(R Z2218 u108 108),(R u127 Z3296 127)⟩,⟨Z548,(R u32 Z1558 32),Z2437,Z3670⟩,⟨(R u20 Z896 20),Z1818,(R Z2697 u84 84),Z3945⟩,⟨(R u85 Z1110 85),(R u37 Z1969 37),(R u121 Z2944 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4096 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2025,Z3105⟩,⟨Z372,(R (R Z1441 u84 84) u96 96),Z2332,Z3417⟩,⟨(R (R Z615 u74 74) u108 108),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3820⟩,⟨Z962,(R Z1869 u108 108),Z2773,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u57 Z1239 57),(R Z2058 u120 120),Z3187⟩,⟨Z470,(R u32 Z1501 32),(R u106 Z2368 106),Z3517⟩,⟨(R Z718 u74 74),(R u106 Z1755 106),(R Z2589 u122 122),Z3908⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),Z2851,Z4001⟩⟩,⟨⟨⟨Z139,(R Z4144 u120 120),Z139,Z139⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u127 Z3245 127)⟩,⟨Z522,Z1533,Z2400,Z3639⟩,⟨(R (R Z826 u79 79) u96 96),Z1797,Z2639,Z3930⟩,⟨(R u21 Z1080 21),(R u101 Z1936 101),(R u57 Z2927 57),Z4043⟩⟩,⟨⟨Z178,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2222,Z3318⟩,⟨(R Z560 u79 79),Z1570,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3692⟩,⟨Z903,Z1831,(R u37 (R u21 Z2710 21) 37),Z3951⟩,⟨(R u21 Z1130 21),(R u101 Z1986 101),(R u121 Z3028 121),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨(R Z270 u5 5),Z1384,(R u37 Z2290 37),Z3325⟩,⟨Z567,(R u32 Z1608 32),Z2470,Z3750⟩,⟨(R Z930 u84 84),Z1845,(R u101 (R u85 Z2742 85) 101),Z3956⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 (R u20 Z1193 20) 32),Z2031,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z405,(R u21 Z1449 21),Z2345,Z3425⟩,⟨(R (R Z665 u69 69) u79 79),Z1724,Z2547,Z3854⟩,⟨(R Z984 u84 84),(R u37 Z1876 37),Z2797,(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1256,(R u57 Z2080 57),Z3199⟩,⟨(R Z483 u42 42),(R u32 Z1511 32),(R u106 Z2373 106),Z3525⟩,⟨Z740,Z1770,Z2613,(R Z3914 u120 120)⟩,⟨(R u85 Z1061 85),(R u37 Z1906 37),Z2869,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4151,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1325,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3259 127)⟩,⟨Z532,Z1546,Z2413,Z3649⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,Z2646,Z3935⟩,⟨(R u85 Z1103 85),(R u101 Z1941 101),(R u121 Z2937 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),Z2011,Z3087⟩,⟨(R Z296 u69 69),Z1391,(R u101 Z2310 101),Z3351⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2477,Z3774⟩,⟨(R u20 Z941 20),Z1854,Z2764,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4108,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u32 (R u20 Z1200 20) 32),Z2042,Z3167⟩,⟨(R u1 Z415 1),(R u85 Z1475 85),(R u106 Z2356 106),Z3449⟩,⟨Z690,(R Z1737 u42 42),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3897 u79 79)⟩,⟨(R u20 Z995 20),(R u37 Z1885 37),Z2806,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨Z515,(R u32 Z1515 32),Z2382,Z3608⟩,⟨(R (R Z747 u16 16) u143 143),Z1775,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3919 u79 79)⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),(R (R Z2882 u52 52) u184 184),Z4034⟩⟩,⟨⟨⟨Z159,Z4156,Z159,Z159⟩,(R (R Z1339 u74 74) u122 122),Z2209,(R u127 Z3263 127)⟩,⟨Z542,Z1553,(R u127 Z2425 127),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,Z2687,(R Z3940 u79 79)⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),(R u121 Z2941 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),Z2020,(R (R Z3101 u108 108) u122 122)⟩,⟨Z333,Z1424,(R u101 Z2322 101),Z3380⟩,⟨(R Z612 u74 74),(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3816⟩,⟨(R u20 Z946 20),(R Z1866 u108 108),Z2768,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2050,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z460,(R u85 Z1490 85),(R u106 Z2362 106),Z3496⟩,⟨Z707,(R u106 Z1752 106),Z2580,Z3904⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u101 Z1891 101),(R Z2832 u63 63),Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1296,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u127 Z3239 127)⟩,⟨Z519,Z1519,Z2389,Z3632⟩,⟨Z818,Z1788,Z2627,Z3926⟩,⟨Z1076,(R u101 Z1933 101),(R u57 Z2924 57),Z4040⟩⟩,⟨⟨⟨Z172,(R Z4162 u120 120),Z172,Z172⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2219 u108 108),Z3302⟩,⟨Z554,(R u32 Z1559 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u20 Z897 20),Z1819,(R (R Z2698 u84 84) u120 120),Z3947⟩,⟨(R u85 Z1111 85),(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 (R u20 Z1187 20) 32),Z2026,(R u57 Z3111 57)⟩,⟨Z400,(R (R Z1442 u84 84) u96 96),Z2333,Z3418⟩,⟨(R (R Z617 u74 74) u108 108),(R u101 (R u65 Z1698 65) 101),Z2511,Z3821⟩,⟨Z980,(R Z1870 u108 108),Z2776,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1242 57),(R Z2060 u120 120),Z3188⟩,⟨Z471,(R u32 Z1503 32),Z2369,Z3519⟩,⟨(R Z719 u74 74),(R u106 Z1756 106),(R Z2591 u122 122),Z3909⟩,⟨(R u21 Z1046 21),(R u101 Z1898 101),(R u127 Z2852 127),Z4002⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u127 Z3246 127)⟩,⟨Z525,Z1536,(R Z2406 u63 63),Z3641⟩,⟨(R (R Z827 u79 79) u96 96),Z1798,Z2641,Z3931⟩,⟨(R u21 Z1081 21),(R u101 Z1937 101),(R u57 Z2928 57),Z4044⟩⟩,⟨⟨Z180,Z1368,Z2276,Z3319⟩,⟨(R Z561 u79 79),(R Z1579 u63 63),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3694⟩,⟨Z908,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 (R u21 Z2716 21) 37),Z3952⟩,⟨(R u21 Z1131 21),(R u101 Z1987 101),(R u121 Z3029 121),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1143 21),(R u101 Z1999 101),(R u121 Z3040 121)⟩,⟨Z284,Z1388,(R u37 Z2291 37),Z3326⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2471,Z3752⟩,⟨(R Z932 u84 84),Z1847,(R u101 (R u85 Z2745 85) 101),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4105,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z1195 20),Z2033,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z406,(R u21 Z1452 21),Z2349,Z3427⟩,⟨(R (R Z668 u69 69) u79 79),Z1728,Z2551,Z3866⟩,⟨(R Z985 u84 84),(R u37 Z1879 37),Z2798,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4133,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),Z3200⟩,⟨(R Z484 u42 42),(R u32 Z1512 32),(R u106 Z2374 106),Z3557⟩,⟨Z743,Z1771,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3915⟩,⟨(R u85 Z1062 85),(R u37 Z1907 37),Z2875,(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,(R Z1336 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3260 127)⟩,⟨Z533,(R Z1547 u96 96),(R u127 Z2414 127),Z3651⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,Z2675,(R Z3936 u120 120)⟩,⟨(R u85 Z1104 85),Z1957,(R u121 Z2938 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),Z2016,Z3096⟩,⟨(R Z298 u69 69),Z1392,(R u101 Z2311 101),Z3353⟩,⟨Z596,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z2482 u108 108),Z3810⟩,⟨(R u20 Z943 20),Z1860,Z2765,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4109,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1201 20),Z2044,Z3168⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2358,Z3488⟩,⟨Z691,(R u106 Z1749 106),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3899⟩,⟨(R u20 Z1001 20),(R u37 (R Z1888 u5 5) 37),Z2812,Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4137 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨Z516,(R u32 Z1516 32),Z2383,Z3610⟩,⟨(R (R Z749 u16 16) u143 143),Z1782,Z2623,Z3921⟩,⟨(R u85 Z1068 85),(R u37 Z1913 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4036⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4157,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1340 u74 74) u122 122),Z2214,(R u127 Z3291 127)⟩,⟨Z546,(R u32 Z1554 32),(R Z2430 u79 79),Z3666⟩,⟨Z883,Z1814,(R (R Z2695 u84 84) u120 120),Z3942⟩,⟨(R u85 Z1108 85),(R u37 Z1961 37),(R u121 Z2942 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),Z2022,(R (R Z3102 u108 108) u122 122)⟩,⟨(R (R Z352 u69 69) u79 79),Z1430,Z2325,Z3388⟩,⟨(R (R Z613 u74 74) u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3817⟩,⟨Z954,Z1867,Z2770,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),Z2052,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z462,(R u85 Z1493 85),(R u106 Z2366 106),Z3501⟩,⟨Z712,(R u106 Z1753 106),Z2583,Z3905⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1894 101),(R u127 Z2849 127),Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u127 Z3240 127)⟩,⟨Z520,Z1525,Z2391,Z3633⟩,⟨Z821,Z1791,Z2630,Z3927⟩,⟨(R u21 Z1077 21),(R u101 Z1934 101),(R u57 Z2925 57),Z4041⟩⟩,⟨⟨⟨Z174,(R Z4163 u120 120),Z174,Z174⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2220 u108 108),(R (R Z3316 u96 96) u120 120)⟩,⟨Z558,(R u32 Z1561 32),(R (R (R Z2457 u16 16) u44 44) u176 176),Z3690⟩,⟨(R u20 Z898 20),Z1822,(R (R Z2699 u84 84) u120 120),Z3948⟩,⟨(R u85 Z1112 85),(R u37 Z1972 37),(R u127 (R u121 Z3026 121) 127),Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4098,Z35,Z35⟩,(R u20 Z1189 20),Z2028,(R u57 Z3112 57)⟩,⟨Z401,(R (R Z1445 u84 84) u96 96),Z2339,Z3420⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3823⟩,⟨Z981,(R u37 Z1873 37),Z2777,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1245 57),(R Z2061 u120 120),Z3192⟩,⟨Z473,(R u32 Z1504 32),Z2370,Z3521⟩,⟨(R Z720 u74 74),(R u106 Z1758 106),(R Z2592 u122 122),Z3910⟩,⟨(R u21 Z1048 21),(R u101 Z1901 101),(R Z2855 u120 120),Z4004⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4146,(R u20 Z149 20),(R u20 Z149 20)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,(R u127 Z3247 127)⟩,⟨Z528,Z1543,(R Z2408 u63 63),Z3642⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,Z2642,Z3932⟩,⟨(R u21 Z1083 21),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4045⟩⟩,⟨⟨Z182,Z1369,(R u37 Z2278 37),Z3321⟩,⟨(R Z563 u79 79),(R u127 Z1592 127),Z2463,Z3696⟩,⟨Z927,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37),Z3953⟩,⟨(R u21 Z1133 21),(R u101 Z1995 101),(R u127 (R u121 Z3036 121) 127),Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
