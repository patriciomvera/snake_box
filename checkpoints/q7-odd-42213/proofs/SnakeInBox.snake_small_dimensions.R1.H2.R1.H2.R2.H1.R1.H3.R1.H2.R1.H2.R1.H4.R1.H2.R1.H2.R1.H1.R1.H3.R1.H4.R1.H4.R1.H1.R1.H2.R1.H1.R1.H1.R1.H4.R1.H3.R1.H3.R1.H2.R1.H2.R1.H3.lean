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
private def s2720568 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15906513101) (lf 98967321215016) (lf 141838207991812)) (node (lf 117110136283283) (lf 123709890928845) (lf 117110136283283) (lf 117110136283283)) (node (lf 8560118009301034123428) (lf 7047274537) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 68723839311925) (lf 8389558332) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 13221666949) (lf 15101206673) (lf 116561118134336) (lf 13221666949)) (node (lf 2147647496) (lf 15101321431) (lf 2147647496) (lf 2147647496)) (node (lf 12819226791) (lf 139654017630414) (lf 12819226791) (lf 12819226791)) (node (lf 140200686117039) (lf 9445881521099197104318) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 9740061023700435124228) (lf 522468140014665748) (lf 1753174) (lf 9740061023700435124228)) (node (lf 4362346513) (lf 53332622934048) (lf 4362346513) (lf 4362346513)) (node (lf 1466419) (lf 2023635) (lf 1466419) (lf 1466419)) (node (lf 15369609413) (lf 3178761) (lf 15369609413) (lf 15369609413))) (node (node (lf 10403094675) (lf 9076798002144061472918) (lf 2080894) (lf 10403094675)) (node (lf 1368103) (lf 9003074085041039229092) (lf 1368103) (lf 1368103)) (node (lf 9002839869819446395028) (lf 16980549861) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 127007486173319) (lf 3162463) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 1409359877) (lf 15906611405) (lf 126455112319016) (lf 1409359877)) (node (lf 188435) (lf 1008927827197329612) (lf 188435) (lf 188435)) (node (lf 12483674284) (lf 15638257833) (lf 12483674284) (lf 12483674284)) (node (lf 139101174472891) (lf 9445872513900345000124) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 2617434119) (lf 5839151123) (lf 126456722931776) (lf 2617434119)) (node (lf 4093911061) (lf 140202699612375) (lf 4093911061) (lf 4093911061)) (node (lf 8781505959783715618958) (lf 852016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 35738154827808) (lf 141304359002305) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 147335631970308) (lf 8117540287063797563540) (lf 126458870415456) (lf 147335631970308)) (node (lf 15100813457) (lf 9445746397716005191888) (lf 15100813457) (lf 15100813457)) (node (lf 12550840499) (lf 1859795) (lf 12550840499) (lf 12550840499)) (node (lf 15369543813) (lf 3309861) (lf 15369543813) (lf 15369543813))) (node (node (lf 172051) (lf 15101272279) (lf 172051) (lf 172051)) (node (lf 6912532487) (lf 6980165670) (lf 6912532487) (lf 6912532487)) (node (lf 4228276247) (lf 16443547829) (lf 4228276247) (lf 4228276247)) (node (lf 14564253893) (lf 3285391) (lf 14564253893) (lf 14564253893)))) (node (node (node (lf 4630814725) (lf 16040730831) (lf 116560312827956) (lf 4630814725)) (node (lf 712727) (lf 69825498701911) (lf 712727) (lf 712727)) (node (lf 15906250925) (lf 139104127590573) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472877) (lf 2089087) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 11208302727) (lf 14698602707) (lf 123159530176596) (lf 11208302727)) (node (lf 12819112087) (lf 14967038159) (lf 12819112087) (lf 12819112087)) (node (lf 4362477585) (lf 7785300018) (lf 4362477585) (lf 4362477585)) (node (lf 9445602264933595480224) (lf 3162371) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 13892722831) (lf 9003002018649834291348) (lf 126459138850916) (lf 13892722831)) (node (lf 55528088969221) (lf 9445746396616225063072) (lf 55528088969221) (lf 55528088969221)) (node (lf 270245118056103956) (lf 1024117) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 56630687883271) (lf 3350935) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 172037) (lf 1810525) (lf 172037) (lf 172037)) (node (lf 127005338427527) (lf 9076843046387410583718) (lf 127005338427527) (lf 127005338427527)) (node (lf 3355754518) (lf 16577781975) (lf 3355754518) (lf 3355754518)) (node (lf 1044949476048404616) (lf 98965710602256) (lf 1044949476048404616) (lf 1044949476048404616)))) (node (node (node (lf 13221568645) (lf 6510223377) (lf 126455917625396) (lf 13221568645)) (node (lf 14429642887) (lf 140202833862875) (lf 14429642887) (lf 14429642887)) (node (lf 15906349229) (lf 140203773452495) (lf 15906349229) (lf 15906349229)) (node (lf 8523358271) (lf 8523595838) (lf 8523358271) (lf 8523358271))) (node (node (lf 1122313) (lf 46734814781461) (lf 138552693194836) (lf 1122313)) (node (lf 532513) (lf 53332690051153) (lf 532513) (lf 532513)) (node (lf 106114751766697) (lf 2007251) (lf 106114751766697) (lf 106114751766697)) (node (lf 55531042021381) (lf 3260675) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 7674638247921714299016) (lf 9076798002144061571270) (lf 1884262) (lf 7674638247921714299016)) (node (lf 125906229469349) (lf 63778654560324) (lf 125906229469349) (lf 125906229469349)) (node (lf 522450545680875540) (lf 8389566565) (lf 522450545680875540) (lf 522450545680875540)) (node (lf 15503843527) (lf 3227975) (lf 15503843527) (lf 15503843527))) (node (node (lf 5704425477) (lf 8389369941) (lf 5704425477) (lf 5704425477)) (node (lf 22542605918217) (lf 7047274597) (lf 22542605918217) (lf 22542605918217)) (node (lf 12886417576) (lf 17114816731) (lf 12886417576) (lf 12886417576)) (node (lf 1695949) (lf 123154966773776) (lf 1695949) (lf 1695949))))) (node (node (node (node (lf 1204357) (lf 14832738501) (lf 105564391079976) (lf 1204357)) (node (lf 117110136283269) (lf 139103322218709) (lf 117110136283269) (lf 117110136283269)) (node (lf 8560118005452542083208) (lf 860261) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8389140541) (lf 68727262117948) (lf 8389140541) (lf 8389140541))) (node (node (lf 1105927) (lf 1728595) (lf 117660629778496) (lf 1105927)) (node (lf 18924920850) (lf 140202833862863) (lf 18924920850) (lf 18924920850)) (node (lf 16040452263) (lf 131407076245678) (lf 16040452263) (lf 16040452263)) (node (lf 17114341567) (lf 9445881518900173848766) (lf 17114341567) (lf 17114341567))) (node (node (lf 11342520455) (lf 121510599237781) (lf 138552827412566) (lf 11342520455)) (node (lf 6509830161) (lf 53332622835744) (lf 6509830161) (lf 6509830161)) (node (lf 434227) (lf 2023603) (lf 434227) (lf 434227)) (node (lf 13758931077) (lf 3178765) (lf 13758931077) (lf 13758931077))) (node (node (lf 10403111059) (lf 9076798001593970114710) (lf 139654889193596) (lf 10403111059)) (node (lf 2751782919) (lf 9003056068993060733092) (lf 2751782919) (lf 2751782919)) (node (lf 9002857884217955877012) (lf 16980549845) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 127008023044231) (lf 3244383) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 2483101701) (lf 15906480269) (lf 1376296) (lf 2483101701)) (node (lf 5838659603) (lf 1135030266232520908) (lf 5838659603) (lf 5838659603)) (node (lf 11879686309) (lf 15638241449) (lf 11879686309) (lf 11879686309)) (node (lf 139100906021045) (lf 9445872513899808129212) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 4764917767) (lf 14430150867) (lf 1572928) (lf 4764917767)) (node (lf 6241394709) (lf 14967070935) (lf 6241394709) (lf 6241394709)) (node (lf 1450033) (lf 6979977264) (lf 1450033) (lf 1450033)) (node (lf 7121298999747529801888) (lf 141304358772929) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 112161729912964) (lf 9003002018649834406036) (lf 1835104) (lf 112161729912964)) (node (lf 15101075617) (lf 8302034753247350751392) (lf 15101075617) (lf 15101075617)) (node (lf 12148170899) (lf 1859763) (lf 12148170899) (lf 12148170899)) (node (lf 117111747289221) (lf 3162407) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 3556941843) (lf 15101272277) (lf 3556941843) (lf 3556941843)) (node (lf 1324114368224616454) (lf 57181517430822) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 4228177943) (lf 16443416757) (lf 4228177943) (lf 4228177943)) (node (lf 15638077639) (lf 3252619) (lf 15638077639) (lf 15638077639)))) (node (node (node (lf 9463472261) (lf 16040714439) (lf 117659824472116) (lf 9463472261)) (node (lf 5838659603) (lf 192422991364191) (lf 5838659603) (lf 5838659603)) (node (lf 12684992677) (lf 138554371768492) (lf 12684992677) (lf 12684992677)) (node (lf 139100905971885) (lf 1040478) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 13355786375) (lf 14430134419) (lf 125358553464916) (lf 13355786375)) (node (lf 999887088542466190) (lf 17114587351) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1369129474381381648) (lf 2023669) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9445602264933327044768) (lf 3187075) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 113811198713999) (lf 1761367) (lf 1867876) (lf 113811198713999)) (node (lf 1315106069458231300) (lf 15504023779) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 522450545680990244) (lf 958565) (lf 522450545680990244) (lf 522450545680990244)) (node (lf 179226167271430) (lf 3178821) (lf 179226167271430) (lf 179226167271430))) (node (node (lf 434197) (lf 68725987057749) (lf 434197) (lf 434197)) (node (lf 95668787273862) (lf 9076870068535266164902) (lf 95668787273862) (lf 95668787273862)) (node (lf 106115288703145) (lf 17114833147) (lf 106115288703145) (lf 106115288703145)) (node (lf 1044953874094915720) (lf 105562780467216) (lf 1044953874094915720) (lf 1044953874094915720)))) (node (node (node (lf 10000375941) (lf 184724396580880) (lf 1474612) (lf 10000375941)) (node (lf 2147663892) (lf 15101321435) (lf 2147663892) (lf 2147663892)) (node (lf 15906218125) (lf 140203773452463) (lf 15906218125) (lf 15906218125)) (node (lf 12953575611) (lf 9445881521099734106334) (lf 12953575611) (lf 12953575611))) (node (node (lf 2751537159) (lf 51132995510293) (lf 139652204838996) (lf 2751537159)) (node (lf 794657) (lf 53332690051105) (lf 794657) (lf 794657)) (node (lf 106114751766673) (lf 2007219) (lf 106114751766673) (lf 106114751766673)) (node (lf 178126521409540) (lf 3293443) (lf 178126521409540) (lf 178126521409540))) (node (node (lf 7674638256168252850316) (lf 8191327264458147414166) (lf 138553901154406) (lf 7674638256168252850316)) (node (lf 125905424130181) (lf 63778654560292) (lf 125905424130181) (lf 125905424130181)) (node (lf 6936804533563976614036) (lf 8389566517) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15503909063) (lf 3342663) (lf 15503909063) (lf 15503909063))) (node (node (lf 5704687637) (lf 123709890978005) (lf 5704687637) (lf 5704687637)) (node (lf 26940786647049) (lf 7047274597) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819341499) (lf 17114816699) (lf 12819341499) (lf 12819341499)) (node (lf 1794255) (lf 126453501706256) (lf 1794255) (lf 1794255))))) (node (node (node (node (lf 1204359) (lf 15906480325) (lf 117659019165736) (lf 1204359)) (node (lf 98966046916740) (lf 139103322218701) (lf 98966046916740) (lf 98966046916740)) (node (lf 8560118009301034107016) (lf 860201) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8389107765) (lf 9445872513900345131228) (lf 8389107765) (lf 8389107765))) (node (node (lf 2617319431) (lf 5839167571) (lf 123158187999296) (lf 2617319431)) (node (lf 14698111123) (lf 15101321423) (lf 14698111123) (lf 14698111123)) (node (lf 12819226767) (lf 139654017433774) (lf 12819226767) (lf 12819226767)) (node (lf 17114325167) (lf 9408965512754617893054) (lf 17114325167) (lf 17114325167))) (node (node (lf 11342520453) (lf 121510330671253) (lf 139652339056726) (lf 11342520453)) (node (lf 6510092321) (lf 53332488618016) (lf 6510092321) (lf 6510092321)) (node (lf 3557187603) (lf 2056403) (lf 3557187603) (lf 3557187603)) (node (lf 15369674949) (lf 3277083) (lf 15369674949) (lf 15369674949))) (node (node (lf 7748434236364146507923) (lf 123709622509781) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6912548903) (lf 1892455) (lf 6912548903) (lf 6912548903)) (node (lf 9002857885867424645268) (lf 16980549813) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1035945575865442438) (lf 3318163) (lf 1035945575865442438) (lf 1035945575865442438)))) (node (node (node (lf 4630585349) (lf 8707854109071898083468) (lf 139649252048936) (lf 4630585349)) (node (lf 188423) (lf 1135028616763703500) (lf 188423) (lf 188423)) (node (lf 12685025453) (lf 128108541542568) (lf 12685025453) (lf 12685025453)) (node (lf 106115557138605) (lf 9335178535360133824700) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 4765048839) (lf 14698586323) (lf 138551351017536) (lf 4765048839)) (node (lf 414364153214615564) (lf 17114587355) (lf 414364153214615564) (lf 414364153214615564)) (node (lf 4362477609) (lf 958515) (lf 4362477609) (lf 4362477609)) (node (lf 9445602264933595545776) (lf 141304224555201) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 9731956871) (lf 9002984002601856041108) (lf 138553498501216) (lf 9731956871)) (node (lf 1351717) (lf 9445746397716005191840) (lf 1351717) (lf 1351717)) (node (lf 12550824083) (lf 1728691) (lf 12550824083) (lf 12550824083)) (node (lf 125908377182341) (lf 3309863) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 5704425491) (lf 16846135515) (lf 5704425491) (lf 5704425491)) (node (lf 127005338443943) (lf 9076870068535266394310) (lf 127005338443943) (lf 127005338443943)) (node (lf 4161159206) (lf 17114783975) (lf 4161159206) (lf 4161159206)) (node (lf 1044953874766020804) (lf 3187075) (lf 1044953874766020804) (lf 1044953874766020804)))) (node (node (node (lf 10000343173) (lf 16040845519) (lf 123157382692916) (lf 10000343173)) (node (lf 5838659591) (lf 192422991355990) (lf 5838659591) (lf 5838659591)) (node (lf 15906218149) (lf 130307430383788) (lf 15906218149) (lf 15906218149)) (node (lf 864795044787683500) (lf 1040446) (lf 864795044787683500) (lf 864795044787683500))) (node (node (lf 11208417415) (lf 14698569875) (lf 126458065109076) (lf 11208417415)) (node (lf 999903581619568790) (lf 17114587343) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106114751783081) (lf 2056437) (lf 106114751783081) (lf 106114751783081)) (node (lf 9445602263833815416992) (lf 3227907) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 927837190414786694) (lf 51682885648406) (lf 138553766936676) (lf 927837190414786694)) (node (lf 99517413531813) (lf 15436906723) (lf 99517413531813) (lf 99517413531813)) (node (lf 522450545680990228) (lf 958549) (lf 522450545680990228) (lf 522450545680990228)) (node (lf 179227241013254) (lf 3227973) (lf 179227241013254) (lf 179227241013254))) (node (node (lf 696341) (lf 6510321749) (lf 696341) (lf 696341)) (node (lf 126455515504774) (lf 9076870067985174806694) (lf 126455515504774) (lf 126455515504774)) (node (lf 12886417588) (lf 16980599003) (lf 12886417588) (lf 12886417588)) (node (lf 1044953874766020744) (lf 116557896908816) (lf 1044953874766020744) (lf 1044953874766020744)))) (node (node (node (lf 13221601413) (lf 15101206735) (lf 138550545711156) (lf 13221601413)) (node (lf 1476558856) (lf 123710025162959) (lf 1476558856) (lf 1476558856)) (node (lf 11879702695) (lf 131407143362735) (lf 11879702695) (lf 11879702695)) (node (lf 140200686117051) (lf 9445881521099734106302) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 2751537157) (lf 522468140014780436) (lf 123159664394326) (lf 2751537157)) (node (lf 6509830161) (lf 53332689952801) (lf 6509830161) (lf 6509830161)) (node (lf 106114751733905) (lf 2056439) (lf 106114751733905) (lf 106114751733905)) (node (lf 178127595151364) (lf 3326211) (lf 178127595151364) (lf 178127595151364))) (node (node (lf 7674638256168252850312) (lf 9076798002144061571222) (lf 139653412798566) (lf 7674638256168252850312)) (node (lf 125906229436549) (lf 522474738158174244) (lf 125906229436549) (lf 125906229436549)) (node (lf 9002857885867424759972) (lf 7852564533) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036103) (lf 3178833) (lf 14430036103) (lf 14430036103))) (node (node (lf 3556941829) (lf 139103322218715) (lf 3556941829) (lf 3556941829)) (node (lf 57727112224777) (lf 57731273498665) (lf 57727112224777) (lf 57727112224777)) (node (lf 1548349) (lf 2072701) (lf 1548349) (lf 1548349)) (node (lf 14631420108) (lf 1179664) (lf 14631420108) (lf 14631420108))))) (node (node (node (node (lf 9798992004) (lf 13758931085) (lf 125355600674856) (lf 9798992004)) (node (lf 1237015) (lf 139103053717709) (lf 1237015) (lf 1237015)) (node (lf 1433773) (lf 15638257893) (lf 1433773) (lf 1433773)) (node (lf 106115557187765) (lf 9445872513900345131196) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 4764803079) (lf 5704933395) (lf 125357211287616) (lf 4764803079)) (node (lf 14698373275) (lf 17114603743) (lf 14698373275) (lf 14698373275)) (node (lf 16040583343) (lf 852048) (lf 16040583343) (lf 16040583343)) (node (lf 1581121) (lf 141304359002337) (lf 1581121) (lf 1581121))) (node (node (lf 11342585993) (lf 9003002018649834406084) (lf 125359358771296) (lf 11342585993)) (node (lf 12953329809) (lf 141302345441441) (lf 12953329809) (lf 12953329809)) (node (lf 417811) (lf 2056371) (lf 417811) (lf 417811)) (node (lf 14295801989) (lf 3178789) (lf 14295801989) (lf 14295801989))) (node (node (lf 1220629) (lf 14564384981) (lf 1220629) (lf 1220629)) (node (lf 56627600613383) (lf 6980165702) (lf 56627600613383) (lf 56627600613383)) (node (lf 4228276263) (lf 16443547861) (lf 4228276263) (lf 4228276263)) (node (lf 14027382981) (lf 3342687) (lf 14027382981) (lf 14027382981)))) (node (node (node (lf 4630683653) (lf 14027448519) (lf 105565196386356) (lf 4630683653)) (node (lf 5838659591) (lf 1826911) (lf 5838659591) (lf 5838659591)) (node (lf 11879686285) (lf 139104127590605) (lf 11879686285) (lf 11879686285)) (node (lf 139101174472885) (lf 9445872510601273245884) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10134560903) (lf 14295916691) (lf 139650862661696) (lf 10134560903)) (node (lf 10805797015) (lf 140202699579599) (lf 10805797015) (lf 10805797015)) (node (lf 3288670225) (lf 679987) (lf 3288670225) (lf 3288670225)) (node (lf 9445602264933595545760) (lf 141304291885280) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 11745239183) (lf 9003002017000365523092) (lf 139653010145376) (lf 11745239183)) (node (lf 55528894308389) (lf 9445746397715736690848) (lf 55528894308389) (lf 55528894308389)) (node (lf 1482805) (lf 9224480056518695862450) (lf 1482805) (lf 1482805)) (node (lf 1630279) (lf 3326257) (lf 1630279) (lf 1630279))) (node (node (lf 3556941843) (lf 9224371956933029675162) (lf 3556941843) (lf 3556941843)) (node (lf 127004935774343) (lf 8781695141208057757862) (lf 127004935774343) (lf 127004935774343)) (node (lf 4161159190) (lf 17114783959) (lf 4161159190) (lf 4161159190)) (node (lf 972891882010476680) (lf 92368640737296) (lf 972891882010476680) (lf 972891882010476680)))) (node (node (node (lf 11074084997) (lf 1712209) (lf 125356405981236) (lf 11074084997)) (node (lf 14429642899) (lf 123710025195735) (lf 14429642899) (lf 14429642899)) (node (lf 12684992653) (lf 138554371571884) (lf 12684992653) (lf 12684992653)) (node (lf 1564735) (lf 8523595838) (lf 1564735) (lf 1564735))) (node (node (lf 13355901063) (lf 1744981) (lf 1736788) (lf 13355901063)) (node (lf 1318945) (lf 1843297) (lf 1318945) (lf 1318945)) (node (lf 106114751783057) (lf 2007267) (lf 106114751783057) (lf 106114751783057)) (node (lf 1613893) (lf 3252619) (lf 1613893) (lf 1613893))) (node (node (lf 7674566190327676371080) (lf 47834259308566) (lf 139653278580836) (lf 7674566190327676371080)) (node (lf 125905692598437) (lf 1876069) (lf 125905692598437) (lf 125905692598437)) (node (lf 522446697188851732) (lf 958517) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 14430101703) (lf 3342661) (lf 14430101703) (lf 14430101703))) (node (node (lf 3556941829) (lf 8389402717) (lf 3556941829) (lf 3556941829)) (node (lf 1384489) (lf 1908841) (lf 1384489) (lf 1384489)) (node (lf 12416614568) (lf 16980598971) (lf 12416614568) (lf 12416614568)) (node (lf 1044953874766004360) (lf 117657408552976) (lf 1044953874766004360) (lf 1044953874766004360)))) (node (node (node (lf 11074183301) (lf 15101206733) (lf 139650057355316) (lf 11074183301)) (node (lf 2147663880) (lf 140202833862871) (lf 2147663880) (lf 2147663880)) (node (lf 16040468655) (lf 140203773255855) (lf 16040468655) (lf 16040468655)) (node (lf 12953575599) (lf 9445881521099733975230) (lf 12953575599) (lf 12953575599))) (node (node (lf 2751602697) (lf 522464291522641940) (lf 126458199326806) (lf 2751602697)) (node (lf 6510092321) (lf 53332622934096) (lf 6510092321) (lf 6510092321)) (node (lf 864788446912544936) (lf 2023651) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295867589) (lf 3350935) (lf 14295867589) (lf 14295867589))) (node (node (lf 10134659219) (lf 9076770979996205891734) (lf 2064508) (lf 10134659219)) (node (lf 1026915284316102788) (lf 9003074085041039229124) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9002857885867424759956) (lf 7852433461) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15503777927) (lf 3244369) (lf 15503777927) (lf 15503777927))) (node (node (lf 5704687637) (lf 139103053766869) (lf 5704687637) (lf 5704687637)) (node (lf 6789194545579406164104) (lf 860263) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4362575925) (lf 8389558364) (lf 4362575925) (lf 4362575925)) (node (lf 14027432133) (lf 139647641436176) (lf 14027432133) (lf 14027432133))))))
set_option maxRecDepth 65536 in
private def p2720568 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56e0ad833b02c9 0x4220b2c22504a9 0xe2a0cec19d0342 0x96212ac38f066a) (w 0x26a19dc36f055e 0xd141cd438b8122 0xa6c0fe438f8682 0xce41244465854a)) (q (w 0xdcc1c2424984a2 0x89411e425186c6 0x11a61b7825c88cf 0x96e12d834104c1) (w 0x932130c29d03ae 0x552235c083038e 0x11be0bf846d80e6 0x66e0cd819f0211))) (q (q (w 0x67e1b983a90711 0xbc2238c18f06ca 0x76c12f447383b6 0x11de0a1815688eb) (w 0x9d4120c3550481 0x11ee0df824688f3 0x96a23ec373070d 0x6641cb447f83ba)) (q (w 0x4e609c8108872f 0x922240c35708ed 0xcb40a84483837e 0xd8c208415182b2) (w 0x774003415986ca 0x12160c78388865b 0x6740d6448786ca 0x422244c18f01aa)))) (q (q (q (w 0xdd4137448b86ee 0x123e197823e891b 0x6a2136c26d069d 0x71417144918262) (w 0x12561b9839a8927 0xb7c1718115062d 0x62c0c98108862f 0x125e18782de8317)) (q (w 0x5360a68377069d 0xef20b6c14302d9 0x6640b6434f877e 0x9d403f823c82db) (w 0xdec08443bd86be 0xefe10c82c286f7 0xed61db83b50001 0x4221dbc0870135))) (q (q (w 0x1ec23b449981da 0x126e0c3810888ef 0x57a247c48f02ad 0xc4417041138226) (w 0xecc1d88000893b 0xece13a82c08763 0x27a24fc0bb0581 0xdcc1ce44a1811a)) (q (w 0x12960a181708947 0x129e12b832f02e1 0xdfa254c1cd05c5 0x1dc05044ab86b2) (w 0x1014148840c895b 0x12be033823c880b 0x126a258c22b04b9 0xa84165449b831a))))) (q (q (q (q (w 0x60c05c81a88967 0x6bc09b849a896b 0x4ec0ce44b78366 0x57225cc1af036a) (w 0x4441c383470216 0x12ee13c823c8217 0x12f6118829704b1 0xb2225fc06702bd)) (q (w 0x87c168428d851a 0xb3a261c2850983 0x4740d944c58542 0x131e0c6849b0336) (w 0x6bc0da813b0335 0x4dc02781288993 0x63424d84c70336 0xd441c141298992))) (q (q (w 0x66e13284b0831b 0x9e411283510479 0x48401a80f28963 0x131e01982f08243) (w 0x57225dc3550975 0x219bc3370696 0xa7c12d434b869e 0x132e0ef81f4869f)) (q (w 0x11a2089c11302c1 0x71406f4469853e 0x4be09783fa899b 0xdea1fdc2830495) (w 0x624084411f823e 0xcf41d1437b8322 0x9a413043a18742 0xe8e1af847684c3)))) (q (q (q (w 0x127223bc3670925 0xd9c254449386c2 0x42e0c9810a893b 0xba20c9c0c70991) (w 0x31c09444a985f2 0xeee1dd80008253 0xf2a000c3b90001 0xfb41f043b987da)) (q (w 0xf561f583d48797 0x21ecc3eb07b1 0xf941dd400187d2 0xf3e1e883ce8777) (w 0x1222085c3650215 0x33c16d43d182e6 0xf960e3800687c3 0xa0c1258249045e))) (q (q (w 0x5fc0d443e986c6 0xd661ac838087d7 0xfb618a81190711 0x10ca244c14302a9) (w 0xe12219c35506a6 0xd5c20b43ed87da 0x43408f44c986a6 0x6cc0d7839f0742)) (q (w 0x4361b782b30346 0x47e067835d02a5 0x6a20a9c1b7049d 0x45418a41af82fa) (w 0x122a267c2090367 0x122e12a83890222 0xca2268c373073d 0x4dc08444d3825a)))))) (q (q (q (q (q (w 0x39417441378276 0x135603880a08277 0x196119809700c9 0x26a26bc075047d) (w 0x2341a544d980ea 0x27c03c806d09b7 0x1b404d44dd8142 0xec1a5406d8112)) (q (w 0x1b603684dd007a 0xca226ec36f09a1 0x14402d44df860a 0xacc0d184dc89c3) (w 0x81c02544e38752 0xb6c06881ba840f 0x26a272c35305b2 0xe22273c08900d2))) (q (q (w 0x75c19d44e98412 0x13b6143847a89d7 0x5c2277c2a903f9 0xea426840e381c6) (w 0x13ce0d181b089e3 0x2840b482390661 0xb6c16c80fb013e 0xb020b4c453072a)) (q (w 0x1b41f38275052a 0x10dc18284df02d2 0x972036c0bb0866 0x27a0b4c22b04ce) (w 0x3ec06883d709b6 0x114c16d84e509ce 0x114a068c305046e 0x1b426f80d106a6)))) (q (q (q (w 0x26423f406d8176 0x8e61c0845e81a3 0x92a1f3c27306fd 0x9dc1bf443384ce) (w 0x11ae1b5846a88ff 0x56a26dc3a908f9 0x76c12c44df82f2 0xd2c1eb44e586e2)) (q (w 0xbaa1ebc00f0376 0x10ca014c0290056 0xd1c1c4402b8456 0xd940c7843382c6) (w 0x10ac238846089cf 0xd9421944f588be 0x13de1b584388867 0x135227cc1db05d9))) (q (q (w 0xec25044d5807a 0x8ac13384748943 0x13ee07c817088eb 0xb7227bc36509ed) (w 0x28c05642dd819a 0x934101828a8147 0xa2e0df81ee815b 0x1396133822b09c9)) (q (w 0x4a425b81270935 0xbc2094c0c70326 0xfd20c9c2630692 0x75c0fe41298252) (w 0x12de04080068937 0x7b2235c22b08d5 0x93200cc1f50032 0x49c19144fd8102))))) (q (q (q (q (w 0xc8e26e8495024f 0x1a26ec02f03dd 0x13c02d44ff8466 0x12ee03a84ba8a03) (w 0x5c2016c02d03a5 0x6041c041d381d2 0x174009804a8303 0x2fc1d9401380b6)) (q (w 0xa9410e82ce8767 0x2cc09280548a07 0x1560fd829b016a 0x131a059c2830491) (w 0xc0c20340318062 0x4961d484a2816b 0x342251c2190589 0x71c26644c7851e))) (q (q (w 0xec41e981bc899b 0x141e17f83288a0b 0x92212fc22b04bd 0x4ac19444cd899a) (w 0x142e11582468a13 0x143613581c5048d 0x584266c26b0999 0x144614182548a1f)) (q (w 0x95a17cc2f905b5 0x8412545138122 0x1cc04d4515848e 0x26a28cc0bb0a2f) (w 0x1d423c451b818a 0x14760a1833088f3 0xd5c28fc17f02a9 0x76417645218286)))) (q (q (q (w 0x147a0ecc36d0632 0xd540a1851f80fe 0xd9c0e2824c8a47 0x149e15a83a08a4b) (w 0xd841b98191070d 0x50c23745298622 0xfee1b183fa88df 0x92a237c35708dd)) (q (w 0xdc12e40ad815a 0x264131403784b2 0xe6c093839e8133 0x14ae048809e824f) (w 0x13b21cbc291072d 0x13b6115826706c6 0x127a296c2b101a1 0xa84068452f84e2))) (q (q (w 0x14ce06c81608a63 0xb8a29ac1c50491 0xa5c246453785a6 0x12161d68484891b) (w 0x5be0a1819902dd 0x11b60a1835708d9 0x972285c1c50a15 0x78c27f45398462)) (q (w 0x78e1b8825b04ba 0x13fe06c814902b9 0x79209cc1350271 0x7b40fb82130066) (w 0x11d61b8847483cb 0x4361d580cb0219 0x123613e82310919 0x14ee10e821f03f9))))))) (q (q (q (q (q (q (w 0xe1408c817b0211 0x5407f417b8712 0xd9c28540ff803e 0x11ee140847a8a17) (w 0x26a235c26708d5 0x1d4258453d8172 0x14fe1aa84668963 0xe1a2a0c34d02c1)) (q (w 0x14922a1c285062a 0xcaa2a2c22b04ce 0x13e2195c1310432 0xa3c1c944f985a6) (w 0x152614883928a8f 0xe7a233c27308cd 0x61c27f454b86da 0x93a0c3c17306d2))) (q (q (w 0xbc227fc367038a 0xb7a2a6c0ef03be 0x44418a454f8402 0xbee17d82ea8aa3) (w 0x14a2298c2690a61 0x99c28545298752 0xd9e1b3850c8a17 0xfa2242c3650909)) (q (w 0xc0409d43e984d6 0xf461d483d08603 0xf82191c36f0645 0x44c287435d86ba) (w 0xbbc19f82f28a1b 0xbce17e813a85df 0x143217ec3570911 0x33c240448986d6)))) (q (q (q (w 0x14361d38494819f 0x95a102c20504a9 0x272045c2290116 0xea42a5450f8122) (w 0x20c25b454b86e6 0x93c0f4824a896f 0x8c413141e9896e 0x51c0b8455386de)) (q (w 0xc6c1d240938126 0xbc019825a8aab 0xa8404b81e28aaf 0x76c25e40038006) (w 0xf6c0ea41e386e2 0xeec1e680ea8ab3 0x13e618384f8879b 0x10602083b10781))) (q (q (w 0x34c1ddc3bb0791 0x81610182048783 0xf2608c81110361 0x147a1c1c2790705) (w 0x540f7451f86be 0x128a2adc1c70492 0x1ec04e40c38186 0x59604881648947)) (q (w 0x1562035c06b07ad 0x1cc067434b8696 0x4961b681248ab3 0x860108061000d) (w 0x572030c1d105d5 0xb2a175c3330686 0xbea2aec2a104ca 0xaa073c0e703a2))))) (q (q (q (q (w 0x9a4259402b86c6 0x12ce0a3833085f7 0x127a27cc37109f1 0x94253455f84ee) (w 0x145a253c091004e 0xd5c1c145178122 0x18607480608ac3 0x3a628f832f0779)) (q (w 0xb6a197c3a709a1 0xbcc1a5809301f2 0x8fc28781b9094e 0x1d4112851306aa) (w 0xbce0d1854a8373 0xc9a0dcc1b90815 0xf541dec3df0436 0xf401f82bb037a))) (q (q (w 0x8fc048809d0136 0x6e41128355047a 0x6e6205807502ca 0x6f60c783ad0369) (w 0x106a15dc2dd0865 0xe9c21242dd89ea 0xc6c28643d58752 0x3940ea43df86da)) (q (w 0x107c179841883ab 0x4ac0d542f3881e 0x13d613c837e8867 0x6e21c1c3550705) (w 0x52409c41b981ee 0x63c0ad815f07a2 0xddc2a1414986ca 0x42c09c848b030e)))) (q (q (q (w 0xd940c781bd026a 0x1fe03f841c8217 0x155209ac1a50741 0x7f20afc36d034a) (w 0xb6a0d2c2ad056a 0xeb408541bd819a 0xab606c85368217 0xca215ac1970865)) (q (w 0x42c11c817d0866 0x112c21581730196 0xe5414881970332 0x6e420583550726) (w 0xd5427a42398836 0x114c033853286ef 0x141211fc2d9047e 0x19c0078161037a))) (q (q (w 0xa4c1e583dc82c3 0xc9c09882b90436 0x86e29f81bd8652 0x117c1b2823f02c2) (w 0x106c0dc840b06ee 0xcc40a381410472 0x114a0a3c22506aa 0x58616c823f06d2)) (q (w 0xd541bf823b0a1d 0x8f40c584be8477 0xdcc1b281bd02be 0x9c22c823b08be) (w 0x51c04a825703a2 0x584147823908c2 0x6e420583310282 0x9e20d8355044a)))))) (q (q (q (q (q (w 0x117c13884af0291 0x9c21584f505ba 0x6e42058355044a 0x9e11c84610836) (w 0x10ac11c80750435 0x102c20d802702e6 0x1472013c1650372 0x9e0138355044a)) (q (w 0x50610f81c303dd 0x1520a3c0d70925 0x3d407f4055814a 0x57e01283cc81ff) (w 0x58618c836d0a19 0x59613e828503f9 0x6e6199833f05c5 0x54207ac11d01e9))) (q (q (w 0x14a40ce411d8016 0x13420e1c39f037b 0x7461b9839d042a 0x2d210dc35f0a39) (w 0xc1420440b5860a 0x8ee182840c8473 0x111a092c31b0249 0x1264080423f8606)) (q (w 0x61c06c81470272 0x674092410185a6 0x9a092c37b0322 0x34c1d14139860a) (w 0x89410d841a828f 0x11640808452830f 0x9c17b840b02e6 0x9c17f8303030e)))) (q (q (q (w 0xbfc22841018272 0x7060e084968437 0x10a415681b709ad 0xc0c17f8403084e) (w 0x8940c38365060a 0x40401382f706aa 0xb3426184648203 0x8962818165030f)) (q (w 0xa161c2820107d9 0x78a00ec01d040d 0xaa42a941e384d2 0xa4e1a8837e840f) (w 0x522156c30509a5 0xdc40c9414982e6 0x42e0b9810a8327 0x1520c0c35b0301))) (q (q (w 0xdac0f44055800a 0xae60c2856083d3 0x5ea18dc3570a39 0x6d20bdc4d107be) (w 0x11f20dac3870aa2 0x2e41c5433f89d2 0x40603a810106b7 0x106210dc3030435)) (q (w 0xa1c0fe438785fe 0xa44179439d84fe 0x4940cf42f3851e 0x127400f8248873f) (w 0x152420f401f839a 0xb4c1838476839b 0xeb413582248797 0xe9c153817a844b))))) (q (q (q (q (w 0x103a0bdc37306da 0xc2408142a786b6 0x5c428780e10072 0x2440a18481019a) (w 0xcc2153c175054e 0x2c25383cd0452 0x12041ab81710a1e 0xe4a1e6c0910286)) (q (w 0x2dc112841505e6 0x69c04882e50136 0x2120d3c1010822 0xa0c1b38249045e) (w 0xa9a179c1c504d6 0xb9407b83cd034e 0x7f40d181d0834f 0xdb41cf827f050e))) (q (q (w 0x5640d3841f0752 0x3dc15383cd0822 0xf320d3c2e50202 0x2440a1848109f6) (w 0x8940e68414854f 0x24404d80b70722 0xa9c20781010822 0x12e20e6c2e50a1e)) (q (w 0x73420f83a9024a 0xfc1f8835b081e 0x26c05b82a70802 0xb940d381770a1e) (w 0x9ac29a41a78122 0x69e03981a6839b 0x106a112c4a70081 0x8440fe41a7834e)))) (q (q (q (w 0x25407141ff83fe 0x38e0a1811e812b 0xd8c13f822d048d 0xa9e05d8516823f) (w 0x5721e8c0bb0715 0x91a06ac17301aa 0x54c15d43dd868a 0x121c1a2818f06c6)) (q (w 0x26c04983d682a7 0x396073809101ca 0xc7407881e105e9 0xbf4030806a81cf) (w 0x572035c2d90202 0x5cc24380d9068e 0x17c04240f1831e 0x35418a851082bb))) (q (q (w 0xa0c1f68347031e 0xa8c0b040d586c6 0x16c08b801282c3 0xe7c0358408822f) (w 0x101c201840d0802 0x132405a817d06c6 0x7861f0845280d7 0x40407242a3816a)) (q (w 0xd8c207839f0832 0xa8c20b82d9083e 0x1ae26480b500d6 0xfbc072c1370a01) (w 0x100c0c4837b017a 0x3941f842bb816e 0x103c0c4837b017a 0x2dc15d82a301cb)))))))) (q (q (q (q (q (q (q (w 0x82c10084c900d6 0x16a035c119062a 0x13e09b804f018e 0xefc0c4837b07de) (w 0xfc202dc2910806 0xefc0c4837b009e 0x132402d82a3081e 0x46418a820b0402)) (q (w 0x392027c06b0522 0x13c05b82bb03c2 0x46418a82010416 0x107a027c4c9016a) (w 0x152422b840d06ba 0x1ae1ae845280b7 0x2d4027825100b5 0x13c0c7842a809f))) (q (q (w 0x68418f8526809f 0x4dc029801280b7 0x2dc05e821707de 0x16c20282c1057e) (w 0xe740c4819106f6 0xa1c13882530806 0x67418f83a08027 0x107a029c19106f6)) (q (w 0x7f4029845707c2 0x38c207405b8992 0xa3c148805b084e 0x4d202dc49f02fa) (w 0x127a05ec31f034a 0x62c05e842f0522 0x4c02d818f03fa 0x13c138827f050e)))) (q (q (q (w 0x2dc2794013816a 0xfbc06384e0809f 0x13c16282170432 0xe7418a81110236) (w 0x11f40cf820904e2 0xe4c206405b86c6 0x100c129805b080a 0x54c03383d080b7)) (q (w 0x115c1a9835d083e 0xf22071c363033e 0x5dc0d640e58346 0x11f418a81110346) (w 0x115c2ac841e826b 0x38c1438363026a 0x79209ac0b500b6 0x58c1868243048a))) (q (q (w 0xe84278834306da 0x11f418a811504a6 0x85c0d1828706c6 0x5de1478271058a) (w 0xc540bb80b701c9 0x14bc143836308fa 0x2d402d80e3026a 0xe4295405b88c2)) (q (w 0x8641f9805100b2 0x2ec02cc2c5042e 0x9c413f811103fa 0xe2410483150236) (w 0x16c217837308fa 0x4e009854906c6 0x16e0d4812d0815 0x4e00982ad0815))))) (q (q (q (q (w 0x19c18d822309fd 0xb72071c17d05fa 0x31c08b40e586fa 0x38e07180e4822f) (w 0xf0c1e280490145 0x1f403783b10002 0x8640a182fd012a 0x12609b81168003)) (q (w 0x2037c0e30025 0x7f2000c2c502fa 0x2f40c5405380a6 0x4029840f03fa) (w 0x122000c2c1051e 0x7f41ff818900a2 0x85c10c8001085e 0x9c413f8287058a))) (q (q (w 0x605d840b00de 0xfbc06385090361 0x13a024c2c50432 0x102417f80490a12) (w 0x9c41ce81d106da 0x100c20681bd033e 0x4ec097404986c6 0xca409581b1018e)) (q (w 0xa3c0d184d106da 0xdcc1c482710582 0x4024830506c6 0x37426f40498026) (w 0x4fc02c804b0106 0x12420781fd017a 0x9c423e830f0622 0xd8c1b9838904fe)))) (q (q (q (w 0x2ec0098001054e 0xe2a000c54908c2 0xf741c4404980ce 0x39c0fe404b86c6) (w 0x5f402d8000809f 0x892028c001017e 0xf4404f807100d2 0xab419580bf0122)) (q (w 0x7641ce40538002 0xdcc11c838905a6 0x14c17b823b05fe 0xe5c028801306c6) (w 0x1182000c44b0002 0x10ac1d480138726 0x11841d4842a80a3 0xadc00080510522))) (q (q (w 0x106a000c40b055a 0x26c033842b0292 0x415380bb0122 0x24034804080a3) (w 0x146c04f84a70656 0x14400080f70122 0x1182028c051017e 0x4e02880130522)) (q (w 0xe1a028c30b08ed 0x14e0d38013054e 0x114a02cc0730799 0x1be009805b8606) (w 0xf2c22c82ff0025 0x14c000806f01b2 0x51404783c08003 0x1cc0aa809b02a2)))))) (q (q (q (q (q (w 0x282009c35702fe 0x5fc0398013023a 0x14e18184268027 0x1be1e580d9034d) (w 0x102a03ec0010895 0x5e4244408f8602 0x23c22c4095869a 0x63c0df804a811f)) (q (w 0x9ac1d6828301aa 0x28e0cc83948097 0xf4c1d882290965 0xbe416c80110376) (w 0x86c03083530202 0x2e400940bd88a6 0x7c042401381ee 0xd9c0e68349045e))) (q (q (w 0x7e141826b0616 0x142042c3ad01e1 0x364028c3670692 0x4e16b8012817f) (w 0x31e17980db00a1 0x7e03e814f003d 0x31a06ac0bf081d 0xd8c00f80d5010a)) (q (w 0x23c05e807d0506 0x1a40988040803f 0x14f4038809f0652 0x3dc03080910172) (w 0x7da00fc01f011e 0xbfc00f40618a76 0x1c607b8058803f 0x42c0a980b70091)))) (q (q (q (w 0x23c1d680710832 0xd4c00084490506 0x95a024c01f08a2 0xfec01182230696) (w 0x19c004806907d2 0x9ac05c853d013e 0x112402484290122 0x1062004c001003e)) (q (w 0xa0c1b1808500e2 0x400f84490012 0x4c0474023811e 0x7c00480230852) (w 0x4c05f84188027 0x1124141808f0012 0x86c004c001003e 0x1c02180608027))) (q (q (w 0x14408f822f01b6 0x4c13581c506ce 0x1124141800905ee 0x6000808f003e) (w 0xc242a64009834e 0x58a009c3490682 0x62a00fc38d0366 0x93a011c3e9009e)) (q (w 0x4541a28315040a 0x63c273848504aa 0x2541418363075a 0x126135828307f6) (w 0xa0c20183ad030d 0x14ea027c0b704d6 0xeb424282d106ea 0x72028c26b0506))))) (q (q (q (q (w 0x17402b81ef021e 0xfcc0ef8221009a 0x13c01f8051000e 0x143c1c58039016e) (w 0x12403380810106 0x7603e826b0002 0x8b40df8023003d 0xd041a2834d0692)) (q (w 0xa0c1b183fb0166 0x74004401f84d6 0x8e033835a803b 0x1f40048001003e) (w 0x85c193401d803a 0x1c0ef804303ea 0x9ac00f80810106 0x2403e80010612))) (q (q (w 0x4c1f4401d803a 0x14a009c26b07f6 0x2d4009804b0046 0x403e8009003a) (w 0x14ec0ef81ec8027 0x133408f8081000e 0x37403e828304d6 0xb7c03783110012)) (q (w 0xb4c1e581c5060e 0x61b180010026 0x2614f826904b1 0x4e115826504b1) (w 0xc8a00ec33904b1 0x6bc1c4401f874e 0x8c1f581588047 0x421083f50262)))) (q (q (q (w 0x8e13e83750202 0x6e4024c0dd000d 0x96c0f381eb0a72 0x12441fb404b8a62) (w 0xa14025804d8846 0xb2406480b70046 0x65405780a502fa 0x46416680cb014e)) (q (w 0xdd413e8389070a 0x12c246804c8097 0x8c1ba838902fa 0xb3406480b70196) (w 0x5fc248404b84fa 0x97421183f70826 0xce41b2826f015e 0x324011804b0666))) (q (q (w 0xb3405b83750196 0x75c12c402384fa 0xbd2025c29d04d2 0x1361b882590692) (w 0x8a027c36f0a19 0xccc00e4051852e 0x261b78008803b 0xcba029c18508d9)) (q (w 0x96202bc36f053e 0x10c202ec343069a 0x13ba030c1010002 0xa7c0274069855e) (w 0x1be113823c809f 0xa4a038c2810981 0xb4173407d84ee 0x9cc149402d85d2))))))) (q (q (q (q (q (q (w 0x21606584c48107 0xc92047c27b0599 0x25617882ed0246 0x91a053c265048d) (w 0xa3c1cc40af86d6 0x2d614e80368167 0x8a05cc297006d 0x153c18b4023874e)) (q (w 0x84c10a825a817b 0x8bc1b584fc817f 0x8bc040824a818f 0x2c416740c986d6) (w 0x83c1c7833a8163 0x60c1c140d58422 0xa601481d281bb 0x38e15582b103f9))) (q (q (w 0x3961b781bd03a1 0x39e1d4836f0385 0xb9a072c3a901c9 0x3c61118259039e) (w 0xb4c183812305e1 0xc84192837103b6 0x7e14f801e8217 0x9ba087c28f0abd)) (q (w 0xe02010c2470042 0xde4093411586a2 0x4660c18358822f 0x12b403b800b0901) (w 0x47611a826c8237 0x126024849d000d 0x8a075c0eb02e1 0xd840e040238532)))) (q (q (q (w 0x4be135847a823f 0x35205cc2310171 0xbfc22d40d5855e 0x12c4080845e8263) (w 0xc1c0e482e2826b 0xb4c1838472826f 0x421a413f86e2 0x6320a2c43f0202)) (q (w 0x23a054c0a90156 0x9ec1b3408f8536 0x29405640ab845a 0x52619c8540814b) (w 0x30a0a8c2750871 0x2a404f40c384ee 0x54e0e582488153 0x45a096c12d0969))) (q (q (w 0x63c20d411783f6 0x566000845e82ab 0x7f20b1c2a10335 0x54a05ac0b9016a) (w 0x145400340b98502 0x110c09a843882a7 0x5de154811682e3 0x61e1af807b08cd)) (q (w 0x120a0c4c531000d 0x25c130418b8502 0x11c4267815a831b 0x7da0c7c18f09b6) (w 0x156c00a81db061a 0x9a410f82810172 0x9ac0c540b9838e 0x64600a80068317))))) (q (q (q (q (w 0x7d2030c0610879 0x6560f982ef03fe 0x5b404380e10325 0xc426540e182de) (w 0x5b629d80188063 0xd601780350329 0x108a0c9c1830845 0x12520cac4210202)) (q (w 0x2fa0cdc319055e 0x7c02780d50162 0x844146401f853e 0x45c093839b03f2) (w 0x2c61b78116809f 0x9fc1b180210495 0xa7c09340bf86ea 0x35619c833509d6))) (q (q (w 0xabc19d82130929 0x25c12d411786de 0x52e0a5841a824f 0x67622f8001086d) (w 0x2820d0c101086d 0x56c20d41a38016 0x206040841a82b7 0x106a0d2c3650835)) (q (w 0xda420d41a986d6 0x5ce0b9841a835f 0x5d206cc0d90835 0x44c20d4175829e) (w 0x6c619b841a8227 0x106a0d9c4f70835 0x4a420d41b988e2 0x6ee235841a8253)))) (q (q (q (w 0x106a0dec1e90835 0xbac20d41c1896e 0x69e0a781a68387 0x106a0aec14f02b9) (w 0x2bc20d40c98192 0x31e063841a815f 0x106a03fc14f00fd 0x52420d40498092)) (q (w 0x53e0c7841a8293 0x36006800b091d 0x7a09bc2d3026d 0x7e02b83a704d2) (w 0xb3c29d81e30161 0xd242924057853e 0x7dc01981c10092 0xe92019c0c703da))) (q (q (w 0xc64184804d0242 0xd241a2825b03b2 0x1260ed837104b2 0x9a42ad84bd0a75) (w 0x2c60f18458809b 0xccc125805f0311 0x87402581d70ab6 0x31e115826904c2)) (q (w 0x5bc21480cb0ab9 0x48404381628243 0x9a40df80af043e 0x486115812f0666) (w 0xeac17e81830851 0xccc090845d01aa 0x4bc22d80af00ce 0x9a427681bf0316)))))) (q (q (q (q (q (w 0x2c40fe40d58456 0x31e06a80b1818e 0x17c0f7802f000d 0x31c23a81db009a) (w 0x6fc0c5812f0666 0x8ac13480b1043e 0x77426e825e809b 0x4440ba80fe8163)) (q (w 0x157418980cb020e 0x1c00d80b9041a 0x134172850b00be 0x2c4057818b09da) (w 0x6fc115812f0666 0xccc0b18269043e 0x7f200dc22b025e 0x14540ae82610042))) (q (q (w 0x8ac1348333067a 0x7f414b85390036 0x14064805f04c2 0x54a010c01b04d2) (w 0x14c411582690666 0x86c17340218042 0xa840108013039e 0x4e02682e50a16)) (q (w 0xccc05a83e50491 0x6c11580130496 0x18c137402184d2 0x840fe82970a72) (w 0x92c19983350096 0x8ac134801b0026 0x9ec0c681fc8027 0x64200dc0130502)))) (q (q (q (w 0x8612281ef0aae 0x8412681c70311 0x14ec24d829d003a 0x9ec115826903fa) (w 0x4e00d80130502 0x15140dd8081000d 0x8629d82c88037 0x1362025c2270965)) (q (w 0x151c078404d82d6 0xe9c011802080bf 0x212010c269053e 0xeb413480510a76) (w 0x404000843a8047 0x682028c023088a 0x8c22080638002 0x22404683b08047))) (q (q (w 0x128c01280ea810b 0xf1c1dc8085094a 0x9dc0a84025828e 0x260ed8008810b) (w 0x53a012c1430049 0x41420540af834a 0x6e410484da8163 0x102a05ac1a502aa)) (q (w 0xbfc01340b981b2 0x326081840a818f 0x8ac27680bf0935 0x23402040bf83ba) (w 0x10604d80a10112 0xcfa044c0c507f1 0x4d40ce408d86e6 0x226060808881ab))))) (q (q (q (q (w 0x1c2060c36f02ed 0xdb40cd407184d6 0x126157804881b3 0x39a02bc26900ad) (w 0x1e400640e786e6 0x1e609e840a801b 0x102a075c30b0815 0x5cc20540ff8612)) (q (w 0x11e023840a8207 0x102a021c0430815 0x3bc20540ed81da 0x35e06b840a81df) (w 0x102a06dc0db0815 0x3dc0794045808a 0x37e07b80de81e7 0xb8a07bc0f702f1))) (q (q (w 0x1ba082c1af0172 0x2c0ab406f86aa 0x282005c077013a 0x8ac05340778112) (w 0x6ac16381ac8113 0xc400c8006813b 0xc1c169810b0422 0x660ed837109f2)) (q (w 0xf540cf81170739 0x5fc226842506c6 0xbf4115817d030a 0x17c198403180e6) (w 0x2c407a80c880bf 0x440078480814f 0x462718060801f 0x7f2064c0230841)))) (q (q (q (w 0x14ea047c08f054a 0x9ac16782cd04f6 0xc4406b82e081eb 0x138c22640d786c2) (w 0x42e29d82fa820f 0x3a403081810899 0x65415c817081d3 0xa541d941118a46)) (q (w 0x9c01683d907c6 0x10ac22c844b0722 0x9e0138440822f 0x45c00f80dd08bd) (w 0x10a407884ba8243 0xdbc00f8121085a 0x3c608b8269053e 0x9a08bc1930705))) (q (q (w 0xbfc22c40f181e2 0x512078c0f10243 0x3c421b412f85fe 0x30404681fc81e3) (w 0x3961d480e506c2 0x3c06980290775 0x394042824100de 0x50c17e848102fa)) (q (w 0x1d416b80f105fe 0x394226400f88b2 0x3c17e82b902fa 0xc9a007c0f100ea) (w 0x1ec08d80410432 0x41a014c21b0176 0x3c400780290572 0x10fa014c027001f))))))))) (q (q (q (q (q (q (q (w 0xbfc0978131030e 0x10f2014c00f0052 0x3c0148449018e 0xd141db8468801f) (w 0x15c05b8075009e 0xdbc00f829f04d2 0x3c1d581350882 0xae4226400f81e2)) (q (w 0x10609a84408053 0x2c2027c15501c9 0xdfa037c079008e 0x1d6042845f06aa) (w 0x1d603a83770899 0x2d40dc80c10511 0x3c400780750752 0x3c40078103021a))) (q (q (w 0x3c0908026801f 0x36c09b400f886e 0x424118814d000e 0x47c1b080d703fa) (w 0x3b407782d301fe 0x3140d14027827e 0x1ec2268481004a 0xb4c0ec80270302)) (q (w 0x3fc1b682e505ae 0xe4023807680eb 0x1dc28480b080ef 0x1ec07f8481019a) (w 0x34181802480ef 0x1dc11f80c50142 0xb9403a817500f6 0x36007842b06aa)))) (q (q (q (w 0x20c216402581d2 0x340128425032a 0x8cc01a8006801b 0x76c004834f02da) (w 0x444012c26903c6 0x3600780ff001a 0xe7c04682a90511 0xea4092836101ce)) (q (w 0x34271845e806b 0x92006c0410572 0x764013407581fe 0x9e07f836d05a6) (w 0x1a03bc0dd0849 0x7c2021c043008a 0xff410b81b7008e 0xcac229832705b2))) (q (q (w 0x3c01381db01fe 0x3c013805b06aa 0x9e22f844b0856 0x10401380770106) (w 0x3c01a845e804f 0xedc1034045804e 0x3640fe8067016e 0x5540d280af036a)) (q (w 0x117c1d48373016a 0x76c0068103008a 0x1041bb8027001e 0x9c03a800e804f) (w 0x5840b2817a808b 0x9c006800f034a 0x3c08b8170801f 0x102007c135008a))))) (q (q (q (q (w 0x9c0078103021a 0x10aa006c437001a 0x1104007c4e30a46 0xae422d40278202) (w 0x114180800c808b 0x442124027804e 0xa629180290023 0x117a022c0f90901)) (q (w 0xa41aa83e7001e 0xa61838024801f 0x9c0b081650041 0xa422a4021801e) (w 0x9c010807f019e 0x110415c800d001e 0x32007c00d0272 0x13c2154021855a))) (q (q (w 0x3c010825300da 0x9e0108011001a 0xa6003832d0131 0x10aa013c02708bd) (w 0x34010806d006a 0x42013c02704a6 0xddc22f80270042 0x116c06e84288023)) (q (w 0x15c00f83ab0276 0x7e0068011060a 0x1c00a80170291 0xb2c10181ef005e) (w 0x8cc29d81fd01ee 0x78c02483ab04b6 0x9a402b81db0012 0xa7c007800d003e)))) (q (q (q (w 0x4ec22c40158022 0x7e0068017860a 0x524089814101bd 0x26c04f80670072) (w 0x7418381fd010e 0x78c024825b00ba 0x7c0ed80250012 0xa7c006800f01ee)) (q (w 0x441348015016e 0x110400880150196 0x2621b800d0272 0x13b403480bf04b1) (w 0x36133822b06de 0x21c13385190061 0x24009836f02d2 0xb5408e80ac801f))) (q (q (w 0x6c0e081bd0296 0x6ec01b8259065a 0x8ac1b7826709ca 0x3400440118352) (w 0x4c00780090022 0xf6a006c2b30012 0x116a007c133079e 0x8c2154011828a)) (q (w 0x1184009c45f0146 0x760118422802b 0x110a00fc0c90871 0x34221401d803a) (w 0x34211402188c6 0x342304025885e 0x7421e40278882 0xbe00f8430803b)))))) (q (q (q (q (q (w 0x740068051089d 0x8cc02140218042 0x14ec150825903ea 0x3fc1b8826903c6) (w 0x13b4071403183b6 0x2c0af403589ca 0x21c02584a50946 0xa3c2728263086e)) (q (w 0xdc419882230726 0x1104013814303b6 0x382005c35708b2 0x2a01bc1990166) (w 0x3ec194400b80b2 0x120405d80a101fa 0x1411180288073 0x48c10a80f30636))) (q (q (w 0x13e409b8307012a 0x341698361027e 0x1606681db06e2 0x111a006c0730071) (w 0x33c00284270046 0x34017807b0746 0x160058459006a 0xdc17b830700d5)) (q (w 0x2c22c800503b6 0x1622f8253004e 0x1400881a70881 0x1294022850e801b) (w 0x3422180730122 0x3a002c00b000a 0xc9c194802d0432 0xc04031800505fe)))) (q (q (q (w 0x1102002c46f000a 0x54225400b81aa 0x7a007c391001b 0x18400e81350002) (w 0x3c01080248003 0x14290800104a6 0x23a000c45f00e6 0x1613580f500e2)) (q (w 0x2007c0090875 0x32c002400180a6 0xc00c40058756 0x14b409380068007) (w 0xe740e3849b0562 0x99c015824d04fe 0xa008c3630456 0x13b4008400384d2))) (q (q (w 0xc1c05e80328023 0xb4c0d781c504d6 0x14b41ce40158002 0x117c285801b04ce) (w 0xca005c00b0002 0x3ac055826b0a76 0x2a00cc001038a 0x64225801d80fa)) (q (w 0x64096800a8033 0x24c0ea808a803f 0xe4a010c3d9076a 0x400d8267098e) (w 0x143a00dc0270882 0xef2011c0910152 0xfc01d803d0042 0x8618285490046))))) (q (q (q (q (w 0x6e00d80190016 0x117421480050891 0x8c00a844a8047 0x7c1be801d0602) (w 0x2e00c801b0016 0x28c2304015886e 0x4a200cc00b0012 0xadc21c83af0186)) (q (w 0x6e00081030012 0x541aa847f08bd 0x6dc0758104803b 0x56c0d880670482) (w 0x9d421581550206 0x141200fc0010172 0xaf426a84790942 0xc1419383930096))) (q (q (w 0x7400f835505ae 0x242308019002a 0x404040198016 0x7e000814a803b) (w 0x6ca011c0010351 0x40dd40258002 0xae00081c28053 0x40a016c0010171)) (q (w 0x6422540018002 0xe4400c800c805f 0x2c1bb8420801b 0x10c04b80548033) (w 0x14c406580a70216 0x4037829304e2 0x34051802f0032 0xe44001802d01d6)))) (q (q (q (w 0xe440018017005e 0x10400a4003805e 0x4d401380038006 0xe0058003001e) (w 0xa413380d1000d 0x13b400e80e30017 0x28c215400d8022 0x7f410b828a8023)) (q (w 0xa3c15882ab0586 0xa4021832d0016 0x294032400b84ce 0x2c00ac01f003a) (w 0x8ac133800d0176 0x342005c437004a 0x54003400d821e 0xdf40148267001a))) (q (q (w 0xdf400d822b0046 0x1b422580110016 0x114a003c44b0006 0xaf4026400b8006) (w 0xe4c19384a9072a 0xc10d800b08b2 0x33403783fc801b 0xc0c19382db0432)) (q (w 0xd5400680ff0016 0x112c00380110002 0x112c001806c800f 0x564003c441000e) (w 0x4d421b400d80fa 0x1e2258007001a 0x59c02f400d8026 0x4ac066809d0056))))))) (q (q (q (w 0x12a428382f902fa 0x10ac000800b06b2 0x1c1ca82ff032e 0x4e00683510146) (w 0x4c2288031000d 0x8c04440038006 0x1c16c8437036e 0xc181829304e2)) (q (w 0xa4c13c800d06a2 0x32c17d4003801a 0x9c40088327042e 0xc182800b0956) (w 0xe220800d000e 0xe5400080cb0569 0x5f4003842b0652 0x340058303022a))) (q (q (w 0x8400640018146 0x9c000c0030002 0x1182003c1590007 0x1c004800d8002) (w 0x562003c00b0232 0x4007800300fa 0x1e003842a8007 0x1c00280030895)) (w 0x6000800d001e 0x3400082370011 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720568 : (runProg 5 (evenMask 217) (s2720568,get4 s2720568 0) p2720568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h44 h53 h56 h60 h64 h76 h79 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1934 101),Z4017,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z495,Z2366,Z495,Z495⟩,⟨Z1037,(R u56 Z2654 56),Z1037,Z1037⟩,⟨Z1513,(R (R (R (R Z3180 u54 54) u61 61) u64 64) u190 190),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z2055 100),Z4068,(R u65 Z70 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u79 Z2415 79),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1166 85),(R (R Z2853 u117 117) u120 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1588,Z3261,Z1588,Z1588⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z2143 u44 44) u170 170),(R u53 Z4127 53),(R Z164 u36 36)⟩,⟨(R u12 Z794 12),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1235,(R u121 Z2937 121),Z1235,Z1235⟩,⟨(R u100 Z1750 100),Z3351,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u65 Z437 65),Z2221,(R u53 Z4160 53),(R u65 Z437 65)⟩,⟨Z936,Z2589,Z936,Z936⟩,⟨Z1338,(R u121 Z2977 121),Z1338,Z1338⟩,⟨Z1810,Z3750,Z1810,Z1810⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1939 101),Z4027,(R u1 Z37 1)⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z2377 u78 78),(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2683 100),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1530,Z3207,Z1530,Z1530⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z2080 57),Z4072,(R u1 Z102 1)⟩,⟨(R u14 Z683 14),Z2420,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨Z1180,(R (R (R u56 (R (R Z2881 u54 54) u55 55) 56) u64 64) u184 184),Z1180,Z1180⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3294,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z2165,Z4134,(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨(R u79 Z812 79),Z2482,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u121 Z1268 121),(R u121 Z2942 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z1754 100),Z3495,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u100 Z2254 100),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u27 Z956 27),(R (R (R (R Z2616 u49 49) u55 55) u59 59) u179 179),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u27 Z1353 27),(R u121 Z2981 121),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u100 Z1846 100),Z3823,(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1987 101),Z4039,(R u1 Z45 1)⟩,⟨(R u27 (R u12 Z522 12) 27),Z2388,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u85 Z1106 85),Z2797,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1541,Z3211,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z2102 121),Z4115,(R u65 Z117 65)⟩,⟨(R u79 Z756 79),(R u79 Z2426 79),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u56 Z1202 56),(R (R (R (R u57 (R Z2929 u49 49) 57) u59 59) u61 61) u185 185),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1656,Z3317,Z1656,Z1656⟩⟩,⟨⟨(R u79 Z335 79),Z2169,Z4141,(R u79 Z335 79)⟩,⟨Z899,Z2487,Z899,Z899⟩,⟨(R (R Z1309 u28 28) u154 154),(R u60 (R u57 Z2947 57) 60),(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩,⟨Z1785,Z3613,Z1785,Z1785⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z2329,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z981,Z2644,Z981,Z981⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z3039 121),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1867 100),Z3901,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 Z2031 56),Z4043,(R u65 Z65 65)⟩,⟨(R u79 Z556 79),Z2411,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1111 85),Z2849,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u27 Z1560 27),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨Z141,Z2126,Z4122,Z141⟩,⟨(R u14 (R u12 Z789 12) 14),Z2437,(R u14 (R u12 Z789 12) 14),(R u14 (R u12 Z789 12) 14)⟩,⟨Z1219,(R u121 Z2933 121),Z1219,Z1219⟩,⟨Z1732,Z3323,Z1732,Z1732⟩⟩,⟨⟨Z402,Z2217,(R u53 Z4148 53),Z402⟩,⟨Z924,(R (R (R Z2562 u49 49) u54 54) u178 178),Z924,Z924⟩,⟨(R (R Z1314 u28 28) u154 154),(R u57 Z2951 57),(R (R Z1314 u28 28) u154 154),(R (R Z1314 u28 28) u154 154)⟩,⟨(R u100 Z1797 100),Z3645,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u12 Z474 12),(R u14 Z2348 14),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z992,(R u56 Z2648 56),Z992,Z992⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),(R u121 Z3143 121),(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R (R Z1445 u76 76) u91 91) u124 124)⟩,⟨(R u101 Z1889 101),Z3909,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1936 101),Z4019,(R u65 Z21 65)⟩,⟨Z505,Z2367,Z505,Z505⟩,⟨Z1039,(R u60 (R u56 Z2658 56) 60),Z1039,Z1039⟩,⟨(R u14 Z1516 14),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨Z88,Z2064,Z4069,Z88⟩,⟨(R (R (R (R Z644 u5 5) u15 15) u29 29) u45 45),Z2416,(R (R (R (R Z644 u5 5) u15 15) u29 29) u45 45),(R (R (R (R Z644 u5 5) u15 15) u29 29) u45 45)⟩,⟨(R u85 Z1168 85),(R (R Z2855 u117 117) u120 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u79 Z1589 79),Z3262,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u100 Z177 100),Z2156,Z4131,(R u100 Z177 100)⟩,⟨(R u12 Z795 12),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u121 Z2938 121),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u100 Z1751 100),Z3372,(R u100 Z1751 100),(R u100 Z1751 100)⟩⟩,⟨⟨(R u65 Z443 65),Z2222,Z4167,(R u65 Z443 65)⟩,⟨(R u27 Z944 27),Z2591,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1339,(R u121 Z2978 121),Z1339,Z1339⟩,⟨Z1811,Z3753,Z1811,Z1811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1941 101),(R u53 Z4028 53),(R u1 Z38 1)⟩,⟨(R u12 Z516 12),(R Z2379 u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u85 Z1103 85),(R u100 Z2689 100),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1533,Z3208,Z1533,Z1533⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z2093 121),(R u53 Z4073 53),(R u1 Z103 1)⟩,⟨(R u14 Z684 14),(R u79 Z2421 79),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1182,(R (R (R u56 (R Z2885 u54 54) 56) u64 64) u184 184),Z1182,Z1182⟩,⟨Z1653,Z3300,Z1653,Z1653⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z2166,(R u53 Z4135 53),(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z813 79),Z2483,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u121 Z1271 121),(R u121 Z2943 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1756,Z3498,Z1756,Z1756⟩⟩,⟨⟨(R u12 Z462 12),(R u100 Z2260 100),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R (R Z2618 u49 49) u59 59) u179 179),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u27 Z1358 27),(R u121 Z2982 121),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u100 Z1850 100),Z3854,(R u100 Z1850 100),(R u100 Z1850 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 Z1996 101),Z4040,(R u65 Z62 65)⟩,⟨(R u27 Z528 27),(R (R (R Z2406 u15 15) u39 39) u45 45),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u85 Z1107 85),(R (R Z2801 u117 117) u120 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1544,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z1544,Z1544⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z2106 121),Z4116,(R u65 Z118 65)⟩,⟨(R u79 Z772 79),(R u79 Z2427 79),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R (R Z1203 u22 22) u23 23),(R u121 Z2930 121),(R (R Z1203 u22 22) u23 23),(R (R Z1203 u22 22) u23 23)⟩,⟨Z1657,Z3318,Z1657,Z1657⟩⟩,⟨⟨Z336,Z2170,(R u53 Z4142 53),Z336⟩,⟨(R (R Z906 u17 17) u22 22),(R u121 Z2516 121),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨(R (R Z1310 u28 28) u154 154),(R u60 (R u57 Z2948 57) 60),(R (R Z1310 u28 28) u154 154),(R (R Z1310 u28 28) u154 154)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z3632,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z2341,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z983 u81 81) u91 91),Z2645,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1431,(R u121 Z3132 121),Z1431,Z1431⟩,⟨(R u100 Z1868 100),Z3903,(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z2033 u36 36) u38 38) u39 39),(R u53 Z4044 53),(R u65 Z66 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z2412 79),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1112 85),Z2850,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u79 Z1582 79),Z3258,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u12 Z149 12),Z2135,Z4123,(R u12 Z149 12)⟩,⟨(R u14 (R u12 Z790 12) 14),Z2439,(R u14 (R u12 Z790 12) 14),(R u14 (R u12 Z790 12) 14)⟩,⟨Z1222,(R u121 Z2934 121),Z1222,Z1222⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z3325,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩⟩,⟨⟨Z403,Z2218,Z4152,Z403⟩,⟨Z925,(R (R (R Z2563 u49 49) u54 54) u178 178),Z925,Z925⟩,⟨Z1335,(R u57 Z2953 57),Z1335,Z1335⟩,⟨(R u100 Z1799 100),Z3651,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u12 Z475 12),Z2356,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1001,(R u60 Z2649 60),Z1001,Z1001⟩,⟨(R u85 Z1475 85),(R u121 Z3144 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1895 101),Z3911,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z1937 101),Z4024,(R u65 Z25 65)⟩,⟨(R (R Z506 u76 76) u78 78),Z2369,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1041,(R u60 (R u56 Z2665 56) 60),Z1041,Z1041⟩,⟨(R u14 Z1519 14),Z3205,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z2067 57),Z4070,(R u1 Z91 1)⟩,⟨(R u79 Z657 79),(R u79 Z2417 79),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u85 Z1169 85),(R (R Z2856 u117 117) u120 120),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u79 Z1599 79),Z3263,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u100 Z183 100),Z2161,Z4132,(R u100 Z183 100)⟩,⟨(R u12 Z796 12),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u57 Z1245 57),(R u121 Z2940 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z1752 100),Z3446,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨Z455,Z2250,Z455,Z455⟩,⟨(R u27 Z945 27),Z2594,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1340,(R u121 Z2979 121),Z1340,Z1340⟩,⟨(R Z1817 u97 97),Z3756,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1957,Z4033,(R u1 Z39 1)⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z2380 u78 78),(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u85 Z1104 85),(R (R Z2695 u120 120) u124 124),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1537,Z3209,Z1537,Z1537⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z2096 121),Z4077,(R u1 Z104 1)⟩,⟨(R (R u14 Z695 14) u142 142),(R u79 Z2424 79),(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,⟨(R u56 Z1200 56),(R u57 Z2918 57),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1654,Z3306,Z1654,Z1654⟩⟩,⟨⟨(R u79 Z331 79),Z2167,Z4139,(R u79 Z331 79)⟩,⟨Z883,Z2484,Z883,Z883⟩,⟨(R u121 Z1280 121),(R u121 Z2944 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1758,Z3505,Z1758,Z1758⟩⟩,⟨⟨(R u12 Z463 12),(R u101 Z2310 101),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z969,Z2641,Z969,Z969⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z3036 121),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1865 100),Z3866,(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1998 101),Z4041,(R u65 Z63 65)⟩,⟨(R u27 Z532 27),(R (R (R Z2408 u15 15) u39 39) u45 45),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u85 Z1109 85),(R (R Z2802 u117 117) u120 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1547 u78 78),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z2109 121),Z4117,(R u65 Z128 65)⟩,⟨(R u79 Z773 79),(R u79 Z2428 79),(R u79 Z773 79),(R u79 Z773 79)⟩,⟨Z1213,(R u121 Z2931 121),Z1213,Z1213⟩,⟨Z1658,Z3321,Z1658,Z1658⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4146,(R Z349 u69 69)⟩,⟨Z920,(R (R (R Z2537 u81 81) u97 97) u117 117),Z920,Z920⟩,⟨(R (R Z1311 u28 28) u154 154),(R u60 (R u57 Z2949 57) 60),(R (R Z1311 u28 28) u154 154),(R (R Z1311 u28 28) u154 154)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z3635,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u14 Z2342 14),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R Z988 u81 81) u91 91),Z2646,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),(R u121 Z3137 121),(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨(R u100 Z1869 100),Z3907,(R u100 Z1869 100),(R u100 Z1869 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z2042 100),Z4048,(R u65 Z68 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2413,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1156 85),Z2851,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1583,Z3259,Z1583,Z1583⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z2140 u44 44) u170 170),Z4124,(R u12 Z155 12)⟩,⟨(R u14 Z792 14),Z2444,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨Z1225,(R u121 Z2935 121),Z1225,Z1225⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z3327,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩⟩,⟨⟨Z404,Z2219,Z4153,Z404⟩,⟨Z929,(R (R Z2567 u54 54) u178 178),Z929,Z929⟩,⟨Z1336,(R u57 Z2955 57),Z1336,Z1336⟩,⟨(R u100 Z1800 100),Z3689,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨(R u14 Z476 14),Z2358,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1005,Z2651,Z1005,Z1005⟩,⟨Z1500,Z3158,Z1500,Z1500⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u53 Z3912 53),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1938 101),Z4026,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z512,Z2372,Z512,Z512⟩,⟨(R u85 Z1060 85),(R u100 Z2676 100),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1527,Z3206,Z1527,Z1527⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z2074 57),Z4071,(R u1 Z92 1)⟩,⟨(R u79 Z660 79),(R u79 Z2418 79),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u85 Z1170 85),(R (R (R u56 (R (R Z2880 u54 54) u55 55) 56) u64 64) u184 184),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1606,Z3293,Z1606,Z1606⟩⟩,⟨⟨(R u100 Z186 100),Z2164,Z4133,(R u100 Z186 100)⟩,⟨(R u79 Z811 79),Z2480,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u121 Z2941 121),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u100 Z1753 100),Z3488,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨Z459,(R u100 Z2251 100),Z459,Z459⟩,⟨Z946,(R (R (R (R Z2615 u49 49) u55 55) u59 59) u179 179),Z946,Z946⟩,⟨(R u27 Z1352 27),(R u121 Z2980 121),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u100 Z1845 100),Z3757,(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1985 101),Z4035,(R u1 Z44 1)⟩,⟨(R u12 Z521 12),Z2382,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u85 Z1105 85),Z2796,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1539,Z3210,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z2100 121),Z4078,(R u65 Z116 65)⟩,⟨(R u79 Z751 79),Z2425,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u56 Z1201 56),(R u57 Z2928 57),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z1655,(R (R Z3311 u120 120) u124 124),Z1655,Z1655⟩⟩,⟨⟨(R u79 Z334 79),Z2168,Z4140,(R u79 Z334 79)⟩,⟨Z898,Z2486,Z898,Z898⟩,⟨Z1288,(R u121 Z2945 121),Z1288,Z1288⟩,⟨Z1765,Z3551,Z1765,Z1765⟩⟩,⟨⟨(R u14 Z465 14),Z2325,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z972,Z2643,Z972,Z972⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u121 Z3037 121),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1866 100),Z3900,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2011,Z4042,(R u65 Z64 65)⟩,⟨(R u79 Z551 79),Z2409,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u85 Z1110 85),(R (R Z2803 u117 117) u120 120),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1553,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z129 65),Z2117,(R u53 Z4118 53),(R u65 Z129 65)⟩,⟨Z777,Z2435,Z777,Z777⟩,⟨Z1216,(R u121 Z2932 121),Z1216,Z1216⟩,⟨Z1712,Z3322,Z1712,Z1712⟩⟩,⟨⟨Z401,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4147,Z401⟩,⟨Z922,Z2541,Z922,Z922⟩,⟨(R (R Z1312 u28 28) u154 154),(R u60 (R u57 Z2950 57) 60),(R (R Z1312 u28 28) u154 154),(R (R Z1312 u28 28) u154 154)⟩,⟨(R u100 Z1796 100),Z3641,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u12 Z473 12),(R u14 Z2345 14),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z989,Z2647,Z989,Z989⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R u121 Z3138 121),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨(R u100 Z1870 100),Z3908,(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z2048 100),Z4049,(R u65 Z69 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2414,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1159 85),Z2852,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u79 Z1587 79),Z3260,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z2141 u44 44) u170 170),Z4126,(R u12 Z158 12)⟩,⟨(R u14 Z793 14),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R Z1230 u120 120),(R u121 Z2936 121),(R Z1230 u120 120),(R Z1230 u120 120)⟩,⟨(R u100 Z1749 100),Z3328,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u65 Z434 65),Z2220,(R u53 Z4158 53),(R u65 Z434 65)⟩,⟨(R Z932 u81 81),Z2588,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1337,(R u57 Z2956 57),Z1337,Z1337⟩,⟨(R u100 Z1801 100),Z3691,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩,⟨⟨(R u14 Z478 14),Z2361,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1036,(R u60 (R u56 Z2652 56) 60),Z1036,Z1036⟩,⟨(R u14 Z1512 14),(R (R (R (R Z3179 u54 54) u61 61) u64 64) u190 190),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u101 Z1932 101),Z3917,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720568 ok2720568)
