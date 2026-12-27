import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2676426 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (lf 24741763391493) (lf 106115691421873) (lf 196819963920422)) (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 1417379) (lf 8560226109437932765320) (lf 2056439)) (node (node (lf 29139004465171) (lf 15033720928) (lf 29139004465171) (lf 29139004465171)) (lf 12953460909) (lf 15101206735) (lf 3195139)) (node (node (lf 87971199107208) (lf 15302418532) (lf 87971199107208) (lf 87971199107208)) (lf 68723839311931) (lf 12839492372788972978204) (lf 3227955))) (node (node (node (lf 2483101701) (lf 3506535) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 680003) (lf 876643)) (node (node (lf 7379382255801213173892) (lf 10469269532) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 5436448837) (lf 140754200477928)) (node (node (lf 10268876933) (lf 109962437656616) (lf 10268876933) (lf 10268876933)) (lf 12148170899) (lf 5839151123) (lf 3244301)) (node (node (lf 33537051025429) (lf 14362173526) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472891) (lf 123710025195735) (lf 3211583))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (lf 100616656707719) (lf 13490495621) (lf 16980484269)) (node (node (lf 25840603766799) (lf 286750) (lf 25840603766799) (lf 25840603766799)) (lf 4228243495) (lf 15906611405) (lf 1711436586065690716)) (node (node (lf 47832447000599) (lf 12080472116) (lf 47832447000599) (lf 47832447000599)) (lf 103366241058964) (lf 188022327492678) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 16913358972) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401632412) (lf 123709890896033) (lf 3227975))) (node (node (node (lf 1122313) (lf 9663922192) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 118210990497927) (lf 17248886993)) (node (node (lf 7674638256168252833928) (lf 11275624488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 16040714439) (lf 25636585534)) (node (node (lf 963870385950048390) (lf 13087801408) (lf 963870385950048390) (lf 963870385950048390)) (lf 9076653868811560468630) (lf 12765696388745191374874) (lf 3326247)) (node (lf 123708011454609) (lf 4228243487) (lf 128108474425541) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 141300197744801) (lf 15638241449)) (node (node (lf 110512261111943) (lf 105563317338136) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 12175328519692063703106) (lf 2056419)) (node (node (lf 29139004465157) (lf 1925155) (lf 29139004465157) (lf 29139004465157)) (lf 11879653521) (lf 14027432137) (lf 3293443)) (node (node (lf 32437673631771) (lf 2031811) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977629) (lf 14832853149) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 1728707) (lf 1925347)) (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (lf 12684992677) (lf 6241755205) (lf 2056315)) (node (node (lf 12147990677) (lf 11275165736) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 1794259) (lf 3178773)) (node (node (lf 10478164998020038606868) (lf 125359358771296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557138605) (lf 123160269340878) (lf 3408193))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (lf 819750800901554310) (lf 15369543813) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 12214255646) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 5436465223) (lf 1711436585126035516)) (node (node (lf 84022336846697872777953286) (lf 105565330604086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 1540278906820018198) (lf 3391773)) (node (lf 1288063580369010710) (lf 35738356244511) (lf 1153045214564941984) (lf 3424585))) (node (node (node (lf 40134925950983) (lf 98965710602256) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915957412) (lf 963883583311200390) (lf 1153052362330144944)) (node (node (lf 1812127763) (lf 12215148598) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 16040714383) (lf 141304224751841)) (node (node (lf 1261021641035644936) (lf 125357211287616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228341811) (lf 16846151899) (lf 3457321)) (node (lf 1008911880453062800) (lf 105565935583414) (lf 128108474179749) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 88255274378863047984037892) (lf 1153027620231151792) (lf 16712016073)) (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430754) (lf 1925325) (lf 1859763)) (node (node (lf 99516071190675) (lf 2031779) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 14027432081) (lf 3416479)) (node (node (lf 10404369013426366930962) (lf 123158724870216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 15101304989) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 55530236715013) (lf 68726792429613)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 15906349229) (lf 100344827939109294114897932) (lf 1007707)) (node (node (lf 17044108140563) (lf 100067638165556) (lf 17044108140563) (lf 17044108140563)) (lf 1387137825643986964) (lf 14698569875) (lf 3277079)) (node (node (lf 103914654638229) (lf 138553498501216) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472877) (lf 193520556802128) (lf 3522881))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 5839069255) (lf 7449731119)) (node (node (lf 1187857) (lf 13422362654) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 5302181903) (lf 139104127525053)) (node (node (lf 100615582834823) (lf 117659958689846) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036613654) (lf 999917328870719638) (lf 3490079)) (node (lf 106113677893785) (lf 4362592311) (lf 1053967672365564066) (lf 3162443))) (node (node (node (lf 40133852209157) (lf 117657408552976) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915941000) (lf 1477224663142154308) (lf 1153051262549885104)) (node (node (lf 14161191059) (lf 1597475) (lf 14161191059) (lf 14161191059)) (lf 11879702697) (lf 53331750412305) (lf 141304224555201)) (node (node (lf 153933305774088) (lf 138551351017536) (lf 153933305774088) (lf 153933305774088)) (lf 16845873339) (lf 1810525) (lf 3195179)) (node (lf 417827) (lf 1581121) (lf 1044961022799544484) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 1153027620096835744) (lf 1117020815994978472)) (node (node (lf 110511187435657) (lf 15771828248) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 1794243) (lf 16712130743)) (node (node (lf 86321931657349) (lf 100066832859176) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 15101206673) (lf 3547567)) (node (node (lf 119857237680274) (lf 16644636744) (lf 119857237680274) (lf 119857237680274)) (lf 68723570745373) (lf 14832738461) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 3691307015) (lf 11953940561512599404548) (lf 16980484325)) (node (node (lf 918820095555379332) (lf 10469859356) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 14027432077) (lf 16980598971)) (node (node (lf 30238650343447) (lf 109963242962996) (lf 30238650343447) (lf 30238650343447)) (lf 103366241173668) (lf 14094467220) (lf 3424537)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 193520556802128) (lf 3260741))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (lf 1333091880732491784) (lf 5839052807) (lf 17248919785)) (node (node (lf 7674566190327676371080) (lf 1925150) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 14966989007) (lf 1139548160517701820)) (node (node (lf 118209782145159) (lf 15772074038) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220161190) (lf 9076798001593970114710) (lf 3309861)) (node (lf 123708011454621) (lf 4228341791) (lf 1603340847750594596) (lf 3293515))) (node (node (node (lf 40134926016521) (lf 138548129792016) (lf 40134926016521) (lf 40134926016521)) (lf 876591) (lf 114912455614601) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 53331750363153) (lf 17248821441)) (node (node (lf 720660063086346376) (lf 14362894422) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227824150620029082) (lf 68725987057741) (lf 3326251)) (node (lf 1466531) (lf 175926223028284) (lf 7449665575) (lf 3293533))))) (node (node (node (node (node (lf 286727) (lf 3440993) (lf 286727) (lf 286727)) (lf 55528357437477) (lf 106115691421857) (lf 1612349146315407398)) (node (node (lf 110510650499207) (lf 92369177608216) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 1044945627757707400) (lf 2023651)) (node (node (lf 15944596496389) (lf 15301640227) (lf 15944596496389) (lf 15944596496389)) (lf 11879686289) (lf 123709085573265) (lf 3227907)) (node (node (lf 87971199090824) (lf 1925187) (lf 87971199090824) (lf 87971199090824)) (lf 33539064504349) (lf 15101305051) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 811075) (lf 1007723)) (node (node (lf 7379454313395251101828) (lf 10940022812) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 6241787981) (lf 17181909238)) (node (node (lf 12147957909) (lf 117659019165736) (lf 12147957909) (lf 12147957909)) (lf 12550856883) (lf 6107586579) (lf 3211535)) (node (node (lf 51129237069845) (lf 15772336214) (lf 51129237069845) (lf 51129237069845)) (lf 103916399665309) (lf 123710025162959) (lf 3309887))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (lf 100617059360903) (lf 125907571875973) (lf 15906480301)) (node (node (lf 43432789811215) (lf 1335326) (lf 43432789811215) (lf 43432789811215)) (lf 7449468967) (lf 15906480269) (lf 1711436586065690684)) (node (node (lf 47832446984211) (lf 15772057652) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 188022327492630) (lf 3277083)) (node (node (lf 34636696870935) (lf 16913465468) (lf 34636696870935) (lf 34636696870935)) (lf 9298010295745849426076) (lf 141302345474209) (lf 3293511))) (node (node (node (lf 13745036271623) (lf 9663963152) (lf 13745036271623) (lf 13745036271623)) (lf 128104984289445) (lf 118211393151111) (lf 17248886961)) (node (node (lf 1204243) (lf 12080021539) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 13893165199) (lf 25636487230)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (lf 4228358203) (lf 14967087323) (lf 3375401)) (node (lf 864779649611399312) (lf 96111964126363120197550110) (lf 130307497681093) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 106115557105825) (lf 136904835899593)) (node (node (lf 84122371432581) (lf 10201096216) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 1695949) (lf 2056403)) (node (node (lf 10182728842672787832836) (lf 1335403) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12953460881) (lf 114912724066449) (lf 3318163)) (node (node (lf 50029859676187) (lf 16912449603) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311925) (lf 139103053766813) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 1859779) (lf 2056427)) (node (node (lf 42333143965709) (lf 105563585773596) (lf 42333143965709) (lf 42333143965709)) (lf 11611185293) (lf 7315497029) (lf 1024123)) (node (node (lf 12147925125) (lf 15771959336) (lf 12147925125) (lf 12147925125)) (lf 33538661834773) (lf 1728659) (lf 3277077)) (node (node (lf 10478164998020038557708) (lf 15033262176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115557138589) (lf 122610177982670) (lf 3440961))) (node (node (node (lf 79187223900077411688054791) (lf 3506557) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1384489) (lf 8412634141899923931268) (lf 1957999)) (node (node (lf 113811198713999) (lf 12885426206) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 7449747535) (lf 141304224768221)) (node (node (lf 84023517546408279781031942) (lf 12214362166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036711974) (lf 135804653068487) (lf 3490077)) (node (lf 1288063580369010702) (lf 4362592315) (lf 1153045214564843680) (lf 3457353))) (node (node (node (lf 13745036271621) (lf 100065222246416) (lf 13745036271621) (lf 13745036271621)) (lf 8560081976655523119240) (lf 1646665) (lf 1071986469257216176)) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 8781650092566125265038) (lf 141304224751809)) (node (node (lf 153933305790484) (lf 12885778496) (lf 153933305790484) (lf 153933305790484)) (lf 94905178124558541550665754) (lf 14967070875) (lf 3506473)) (node (lf 1335331) (lf 105565935583406) (lf 130307497435301) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 88255274414894044026257412) (lf 1153027620231151776) (lf 16712016041)) (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 1695939) (lf 1728691)) (node (node (lf 10268876947) (lf 16912449571) (lf 10268876947) (lf 10268876947)) (lf 3959857203) (lf 15101206729) (lf 3449251)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 33538661785629) (lf 139103322218701) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 3691323431) (lf 55530505150469) (lf 68726792233005)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 14027432133) (lf 1007675)) (node (node (lf 30238247673875) (lf 105565196386356) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 14832672917) (lf 3293463)) (node (node (lf 121506840682645) (lf 15301697636) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472861) (lf 23623114844) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (lf 1333091880732508196) (lf 47833655336967) (lf 16040714415)) (node (node (lf 44533509398543) (lf 14362001438) (lf 44533509398543) (lf 44533509398543)) (lf 12819226767) (lf 7449731087) (lf 1153060609606910172)) (node (node (lf 118207768879239) (lf 123157516910646) (lf 118207768879239) (lf 118207768879239)) (lf 11437260579116744491030) (lf 1108007568553951382) (lf 3522847)) (node (lf 123705863938201) (lf 4362592303) (lf 1876069) (lf 3195211))) (node (node (node (lf 40134925950981) (lf 125353990062096) (lf 40134925950981) (lf 40134925950981)) (lf 385069) (lf 1477220814650114056) (lf 1007715)) (node (node (lf 10403111059) (lf 1335363) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 53331750395977) (lf 17249018081)) (node (node (lf 88520954929301) (lf 13422362691) (lf 88520954929301) (lf 88520954929301)) (lf 16845889723) (lf 68725987057755) (lf 3244331)) (node (lf 811043) (lf 35738356260913) (lf 1062975421309026468) (lf 3391835)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 1597507) (lf 1925227)) (node (node (lf 110512261177481) (lf 16644243480) (lf 110512261177481) (lf 110512261177481)) (lf 4094009381) (lf 1925339) (lf 16577650871)) (node (node (lf 99516339658901) (lf 105564391079976) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 8265082710607389065360) (lf 3383707)) (node (node (lf 119859250954395) (lf 138551887888456) (lf 119859250954395) (lf 119859250954395)) (lf 95509714816837451367415836) (lf 16980353181) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 13758963909) (lf 15906676941)) (node (node (lf 918828892453707908) (lf 15771861020) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 14832738501) (lf 1135045110511911098)) (node (node (lf 47830836387863) (lf 117659824472116) (lf 47830836387863) (lf 47830836387863)) (lf 103366241173652) (lf 120960373522580) (lf 3473689)) (node (node (lf 8117288054694580748428) (lf 2031723) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 141302345490653) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (lf 92919941079177) (lf 98530627489893313900199942) (lf 15906709681)) (node (node (lf 7674638247921714299016) (lf 2031646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 16040730831) (lf 1153060608667254972)) (node (node (lf 819738705199775878) (lf 16644489270) (lf 819738705199775878) (lf 819738705199775878)) (lf 1107989974220161174) (lf 1794139) (lf 3211559)) (node (lf 106113677861009) (lf 34638307647519) (lf 1603336999258325028) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 483363) (lf 128106595131529) (lf 811059)) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 12396576851988690042896) (lf 1157563659344150720)) (node (node (lf 720660063086346376) (lf 15033172035) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 53332555702301) (lf 3391789)) (node (lf 1859747) (lf 1441187619047702576) (lf 196819964149830) (lf 3342685))))) (node (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 106115691323553) (lf 16712016101)) (node (node (lf 92919001325703) (lf 98966247473176) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 1044949476249747592) (lf 2023635)) (node (node (lf 29139004497941) (lf 15302156388) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 14027448465) (lf 3252619)) (node (node (lf 1269787) (lf 1597547) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 139103322218715) (lf 3391797))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (lf 8412490009117514285188) (lf 1614019) (lf 1941739)) (node (node (lf 7379454317793297612932) (lf 92369446043676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12685025453) (lf 7315529805) (lf 16712122600)) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 12470404365078690807826) (lf 3326223)) (node (node (lf 51131384569883) (lf 16644751446) (lf 51131384569883) (lf 51131384569883)) (lf 139100906021045) (lf 123160269373654) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (lf 819750800968704162) (lf 15369609413) (lf 139104127590605)) (node (node (lf 9961593105863934074886) (lf 11274616862) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243471) (lf 8707854109071898083468) (lf 1711436586065559612)) (node (node (lf 47832447049751) (lf 16644472884) (lf 47832447049751) (lf 47832447049751)) (lf 34638307680295) (lf 1540278906820018198) (lf 3293467)) (node (lf 34636696838159) (lf 1564735) (lf 1153045214564942032) (lf 3375433))) (node (node (node (lf 22541666164743) (lf 10939924496) (lf 22541666164743) (lf 22541666164743)) (lf 128104447385737) (lf 927851487757353094) (lf 17248690353)) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 16040845519) (lf 210014909087806)) (node (node (lf 13745439023113) (lf 117660629778496) (lf 13745439023113) (lf 13745439023113)) (lf 4094124083) (lf 16846135515) (lf 3408169)) (node (lf 1008894837687255184) (lf 106115691405495) (lf 130307766132933) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 141300197728417) (lf 136904835899561)) (node (node (lf 92918464454789) (lf 13087473688) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 1679555) (lf 2056371)) (node (node (lf 10182836931262867980292) (lf 1925283) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7084346957107568115856) (lf 15101206733) (lf 3326211)) (node (node (lf 10404224882845128286226) (lf 16913031292) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221912093) (lf 15101305037) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 1613893) (lf 1941613)) (node (node (lf 9887797121271134789636) (lf 10469531676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218149) (lf 7315628109) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 16644374568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136125476) (lf 14698602707) (lf 3326229)) (node (node (lf 88521223397525) (lf 15772418144) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472885) (lf 1843297) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 26940786663461) (lf 1630279) (lf 909391)) (node (node (lf 113811198697607) (lf 548894) (lf 113811198697607) (lf 113811198697607)) (lf 12819226791) (lf 5436465167) (lf 141304224653501)) (node (node (lf 100615582834835) (lf 13087719478) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711958) (lf 135804653068439) (lf 3522845)) (node (lf 1288063580368977934) (lf 35738356211759) (lf 1153045214430625952) (lf 3490121))) (node (node (node (lf 22541129293829) (lf 105562780467216) (lf 22541129293829) (lf 22541129293829)) (lf 1044928033423917192) (lf 44535120453701) (lf 1153052362329948336)) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 1712209) (lf 17249050849)) (node (node (lf 1261021641035644936) (lf 15772155968) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819341499) (lf 16846119067) (lf 3522857)) (node (lf 303139) (lf 105565935550638) (lf 1062977070778040516) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 9445602264933595480224) (lf 15638012073)) (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (lf 3288703013) (lf 1794255) (lf 1126035161941164210)) (node (node (lf 10537312403) (lf 16912769148) (lf 10537312403) (lf 10537312403)) (lf 3557187603) (lf 123709085524113) (lf 3482023)) (node (node (lf 120407060603027) (lf 13422649416) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810925) (lf 139103322218653) (lf 3473719))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (lf 2751782919) (lf 11953832472922519257092) (lf 13429720636300764741676)) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488437388) (lf 14832771277) (lf 8255135803)) (node (node (lf 47830433718291) (lf 12080144436) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 14765670596) (lf 3375385)) (node (node (lf 121506840682637) (lf 15772450916) (lf 121506840682637) (lf 121506840682637)) (lf 103915996946589) (lf 193520556802128) (lf 3178821))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (lf 1333088032240467976) (lf 4899528711) (lf 131407344681134)) (node (node (lf 10035389073414974177288) (lf 15033171998) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16040583343) (lf 12322920481182758518798) (lf 1153060609606910140)) (node (node (lf 118209782161559) (lf 125356540198966) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 1108003719927611542) (lf 3178789)) (node (lf 106113677893777) (lf 4362592287) (lf 55531981545509) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 15771762704) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 1477224663142154248) (lf 1007699)) (node (node (lf 12013723795) (lf 1597603) (lf 12013723795) (lf 12013723795)) (lf 12953460911) (lf 44535388905489) (lf 17249018049)) (node (node (lf 88520954929289) (lf 13423370312) (lf 88520954929289) (lf 88520954929289)) (lf 12550824091) (lf 53332555816989) (lf 3260715)) (node (lf 1351843) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 565315) (lf 893035)) (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 1053962173398220994) (lf 141303956300009)) (node (node (lf 10537345173) (lf 11274838056) (lf 10537345173) (lf 10537345173)) (lf 12282405043) (lf 1728595) (lf 3490055)) (node (node (lf 119859250946194) (lf 123159664394326) (lf 119859250946194) (lf 119859250946194)) (lf 106115557187765) (lf 139103053652125) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 125907840344261) (lf 15906676909)) (node (node (lf 1171471) (lf 16644276252) (lf 1171471) (lf 1171471)) (lf 3288719375) (lf 15906480325) (lf 2072701)) (node (node (lf 30238247673863) (lf 123157382692916) (lf 30238247673863) (lf 30238247673863)) (lf 99517749035156) (lf 14765555860) (lf 3490073)) (node (node (lf 8117414157133615939732) (lf 2031851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 123710025113761) (lf 3342661))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (lf 128104447402149) (lf 118211393167559) (lf 17248919761)) (node (node (lf 7674638256168252850316) (lf 16912449566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 14027448463) (lf 25636585582)) (node (node (lf 963853893275631750) (lf 138550679928886) (lf 963853893275631750) (lf 963853893275631750)) (lf 1107986125593821334) (lf 6241869851) (lf 3227943)) (node (lf 123705863905425) (lf 4228309039) (lf 13134568224772871192612) (lf 3391821))) (node (node (node (lf 79791760605864921497911300) (lf 10200793112) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 1044949476249747652) (lf 679987)) (node (node (lf 15944596496403) (lf 14362632278) (lf 15944596496403) (lf 15944596496403)) (lf 11879686313) (lf 123709085573321) (lf 3162371)) (node (node (lf 87971199107220) (lf 15033983072) (lf 87971199107220) (lf 87971199107220)) (lf 35738222026805) (lf 68725987057693) (lf 3178801)) (node (lf 1351717) (lf 175926223028272) (lf 196819964149798) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 141300197744817) (lf 15638241481)) (node (node (lf 110511187370119) (lf 100065759117336) (lf 110511187370119) (lf 110511187370119)) (lf 1433763) (lf 1044949476249731208) (lf 2023603)) (node (node (lf 29138736029701) (lf 876579) (lf 29138736029701) (lf 29138736029701)) (lf 12953460905) (lf 123709085556937) (lf 3260675)) (node (node (lf 17044376608787) (lf 2031683) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977645) (lf 16980353243) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 8412526037914533249156) (lf 1630403) (lf 1958123)) (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 5436448781) (lf 17181909224)) (node (node (lf 10537312389) (lf 125355600674856) (lf 10537312389) (lf 10537312389)) (lf 12550824083) (lf 1761491) (lf 3522833)) (node (node (lf 33537050976269) (lf 138552827412566) (lf 33537050976269) (lf 33537050976269)) (lf 139100906021021) (lf 123160269373646) (lf 3375425))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 13758931077) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 12080021534) (lf 96216999387271) (lf 96216999387271)) (lf 7449600047) (lf 1695823) (lf 14020088513050138345532)) (node (node (lf 47832446984199) (lf 138550545711156) (lf 47832446984199) (lf 47832446984199)) (lf 30239992635415) (lf 188022327394326) (lf 3326235)) (node (lf 1288046537603203086) (lf 35738356244535) (lf 1013431976714698912) (lf 3408201))) (node (node (node (lf 40133852209159) (lf 92368640737296) (lf 40133852209159) (lf 40133852209159)) (lf 792726454291169416) (lf 963880284776317062) (lf 1153052362330144976)) (node (node (lf 3422724115) (lf 12214255651) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 14966972559) (lf 17249050873)) (node (node (lf 1261021641035644936) (lf 123158187999296) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124059) (lf 14832853147) (lf 3424553)) (node (lf 1008911880453062808) (lf 106115691372719) (lf 130307766132901) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 869299194305052832) (lf 128108474212521)) (node (node (lf 110510650499205) (lf 109961363914776) (lf 110510650499205) (lf 110510650499205)) (lf 1925307) (lf 1794253) (lf 1859795)) (node (node (lf 86321931657363) (lf 2031651) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 123709085556881) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 117661166649416) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311917) (lf 16980386013) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 3154452519) (lf 55530505183301) (lf 68726792429645)) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 7315496973) (lf 8389615675)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 1387141674136125460) (lf 14430134419) (lf 3211543)) (node (node (lf 121506840682651) (lf 16644833376) (lf 121506840682651) (lf 121506840682651)) (lf 106115557073053) (lf 193520556802128) (lf 3506497))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 47834058006599) (lf 909359)) (node (node (lf 113261375774854) (lf 1597470) (lf 113261375774854) (lf 113261375774854)) (lf 11745419407) (lf 7449731143) (lf 141304224522429)) (node (node (lf 118207768879251) (lf 109963377180726) (lf 118207768879251) (lf 118207768879251)) (lf 1396146124410372118) (lf 1108007568553951430) (lf 3359007)) (node (lf 88521223381137) (lf 35738356211743) (lf 827491) (lf 3539273))) (node (node (node (lf 22541666164741) (lf 13087408144) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957384) (lf 40136939708425) (lf 1153052362061512880)) (node (node (lf 12013707411) (lf 548899) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 53331750412361) (lf 17249050817)) (node (node (lf 153933305790472) (lf 16644571200) (lf 153933305790472) (lf 153933305790472)) (lf 12685107355) (lf 9224371956933029675162) (lf 3162411)) (node (lf 319523) (lf 105015844192430) (lf 1062977070778040484) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 1153027620231053472) (lf 136904835670185)) (node (node (lf 92919001391241) (lf 10201423896) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 1925327) (lf 16712130775)) (node (node (lf 12147925139) (lf 98967321215016) (lf 12147925139) (lf 12147925139)) (lf 3959873587) (lf 14027399313) (lf 3514795)) (node (node (lf 102265051635858) (lf 15772221512) (lf 102265051635858) (lf 102265051635858)) (lf 68723570810909) (lf 16980353229) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (lf 3691372583) (lf 11953940559313576148996) (lf 13429788191944845393964)) (node (node (lf 774704907479523460) (lf 125354795368476) (lf 774704907479523460) (lf 774704907479523460)) (lf 1433647) (lf 15906513101) (lf 16980599003)) (node (node (lf 17044108140551) (lf 13087703092) (lf 17044108140551) (lf 17044108140551)) (lf 103915996881045) (lf 14765670548) (lf 3408153)) (node (node (lf 121508719763613) (lf 16644866148) (lf 121508719763613) (lf 121508719763613)) (lf 139100905971885) (lf 23623114832) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (lf 1333091880732508168) (lf 5839118407) (lf 17248936169)) (node (node (lf 6493974569610265067656) (lf 15301640222) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14027448519) (lf 1153060609606779068)) (node (node (lf 118209782145171) (lf 12214689846) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 1108007568553853078) (lf 3227941)) (node (lf 123705863938193) (lf 4228341815) (lf 1603340847750594628) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 16644177936) (lf 40133852274697) (lf 40133852274697)) (lf 385059) (lf 1477224663142137864) (lf 1007667)) (node (node (lf 14161207443) (lf 13422362659) (lf 14161207443) (lf 14161207443)) (lf 11879702673) (lf 53331750395921) (lf 141303956119745)) (node (node (lf 88520954912905) (lf 14362001475) (lf 88520954912905) (lf 88520954912905)) (lf 16845856923) (lf 68725718605853) (lf 3309867)) (node (lf 1368227) (lf 1441187619047702576) (lf 7449894951) (lf 3277149)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 581699) (lf 909419)) (node (node (lf 6198790635083801870468) (lf 10469228572) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 1679437) (lf 140754200477928)) (node (node (lf 99516071190661) (lf 13087604776) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 6107619411) (lf 3178761)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 9298167940976811278492) (lf 3277117))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 15369576645) (lf 16980484301)) (node (node (lf 17043571204103) (lf 138548935098396) (lf 17043571204103) (lf 17043571204103)) (lf 7449485359) (lf 13758931085) (lf 68726792364093)) (node (node (lf 47830433718279) (lf 125356405981236) (lf 47830433718279) (lf 47830433718279)) (lf 846776247694688404) (lf 1761367) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 16912449643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401697964) (lf 141302345490593) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104984289447) (lf 113812943986823) (lf 17248919729)) (node (node (lf 7674638256168252850312) (lf 11274616867) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189333009) (lf 14966972615) (lf 210014909087806)) (node (node (lf 963870386017198226) (lf 12885450816) (lf 963870386017198226) (lf 963870386017198226)) (lf 1107989974220062870) (lf 6107586587) (lf 3309863)) (node (lf 123708011454617) (lf 4228309023) (lf 1603340847750348836) (lf 3457359))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 936859236700815496) (lf 1666398938913718322)) (node (node (lf 29138736029715) (lf 15033172003) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 14027448521) (lf 3187075)) (node (node (lf 84122707067016) (lf 15301640259) (lf 84122707067016) (lf 84122707067016)) (lf 35738222026781) (lf 68725718491165) (lf 3211569)) (node (lf 29140078370853) (lf 175926223011888) (lf 196819158614054) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15024e2c3cf07f1 0x115c2a049c788a2 0x272e2cd88bc9393 0x27361bd83890db2) (w 0xd5e1ab868706bd 0xd7e39c883b1005 0xc741ad49cf8b66 0x274e35586e093a3)) (q (w 0x19d437049d587be 0x203e422880e93af 0x276638d87e50a8d 0x27760b789db8e6a) (w 0x1f924efc3ab0675 0x278e3e289e190a2 0x279622884730a8e 0x1e5c2ff867b069d))) (q (q (w 0x1fb438a8717103e 0x114411985470fd6 0x279e428878e8e2b 0x5ac1a689e98e6a) (w 0x211442149eb8622 0x1b044f7c80113db 0x15e44f9c5b313e3 0x32406d49f58c5e)) (q (w 0x112a4fbc49d0176 0x14d429b86390076 0x27e629486b70da6 0x27ee0d680ed032d) (w 0x6ec0e0836f0339 0x27fe4f0873493fb 0x19dc1a64a018a86 0x21543cb8a038dc2)))) (q (q (q (w 0x1fa43f687130e2e 0x281e33e8542940b 0x1b4c504c68b0a6d 0x2836188834c9417) (w 0x21444274a0f828a 0x1b84509c8411423 0x155a50ac6ab0d8a 0x11742a8c5510d0a)) (q (w 0x110429c45578b46 0x1a2c50cc12b142f 0x2876082832e9437 0x151a50fc67d0712) (w 0x1ba44b34a218276 0x1bdc4b84a238dd6 0x1b4a511ca231362 0x173c2fd4a258d02))) (q (q (w 0x1d264228748944f 0x1ea2514c1230a6d 0x21443ff4a2b908a 0x16dc517c84f145b) (w 0x1c6c418867e9463 0x1e1e41d87869063 0x1faa519c46100bd 0x1e0a51ac81f105e)) (q (w 0x185c3534a3793ce 0x28ee3ff85b09473 0x1f9251ec60f0bd9 0x28fe2a08a2d945a) (w 0x1ebc403c809100d 0x1e12521c5b71483 0x201c2da4a459456 0xcc2524c859148f))))) (q (q (q (q (w 0x1b72525c7110f0a 0x1c5c42c4a4d8cea 0x294621d8534949f 0x1e9a529c3d10dc1) (w 0x1cbc0a44a5590a2 0x295e4f387a68e5f 0xa4252cc6110d4d 0x48c4534a5b842a)) (q (w 0x297e343833a94bb 0x14f2530c2f90521 0xc1c20c4a638876 0x299e3c7834a94cb) (w 0x245a534c5130b99 0x1a643524a6b8246 0x2512537c61714db 0x18e436d4a718246))) (q (q (w 0x1c2e385873294e7 0xff2399c68d0da9 0x1c5c3a54a7594ae 0x29de09189468e97) (w 0x12243bb87fd0fb1 0x1a5c3514a7984fa 0x29f634c86a294f7 0x29fe08b83210675)) (q (w 0x6a540c6170d49 0xeb436b4a8388c2 0x9f43878778950b 0x2a1e29385368ef3) (w 0x176a544c9d70a81 0xee436b4a8b8cf6 0x2a3e35c8290951b 0x14da52ec11d14b9)))) (q (q (q (w 0xc7419d4a918b36 0x2a5615182909527 0x6a54bc8450f09 0x1b6a4c4c9111312) (w 0x1e2a54cc59d0c7e 0x45429e4a9b9012 0xcea54ec43b0b32 0x2a860948a9f8772)) (q (w 0x213a551c23d06ad 0x2a961fe8a5594aa 0x2a0a553ca4507fd 0x77c4b24a83884e) (w 0xc1c1384aa9933a 0x7d40fb826c9557 0x2abe31686da955b 0x2034558c8511031))) (q (q (w 0x2ad635886e09567 0x2ade342869306b9 0x171255ccab30bfd 0x1ddc13e4abb8b26) (w 0x2af627086548eef 0x137c2b184bb0939 0x9c255fc5cb0b9a 0x19c217cc2f9042a)) (q (w 0x1b5a560c64105fa 0x275c2a14ac38d02 0x1c6c3f2884f158b 0x164177826e8fcb) (w 0x3d418f81610522 0x60a17cc2f9155a 0x6a563c1d10236 0x53c467c8c3119e)))))) (q (q (q (q (q (w 0xd72564c8d302a6 0x7e44748acb8d36 0xc7454f4acd83ee 0x1854183826e953f) (w 0x7441d98418959f 0x2b4e52b83f895a3 0x2b5638d878f069d 0xcbc3c3c787108d)) (q (w 0x4142be83970d8a 0x2b6641d884695af 0xcd456dc7870d89 0x2b7e2be86c495bb) (w 0x21c2531c59914c5 0x15c43624ae185d2 0x2b96293855295c7 0x1a52509ca130d85))) (q (q (w 0xf441a546cb8d96 0x2ba63d383f895cf 0x2b4e1e88ad30695 0xfe4515ca2b1085) (w 0x1e14422876495d7 0x2bbe07d817e95db 0x1eaa578c1190305 0x17c2579c7671076)) (q (w 0x2b6c1964af5887e 0x2bde1cb857d15b7 0x6a57cc38915a5 0x14dc2a9803b01d6) (w 0x149c2b285690a6a 0x21543f68a8895f7 0x1e4c3cb87130e2e 0x1fa238bc3d10696)))) (q (q (q (w 0x2a2642a87e99076 0x19f45298afd8a82 0xff238bc7170cee 0x20ec3e44aff87aa) (w 0x11d4581c8031603 0x1e4a583c5b7160b 0xd2c3c9c8551076 0x1f2423a4b098dc2)) (q (w 0x1c4e40180790e26 0x1c3b988390e05 0x2c2e1db82908f93 0x2c2a3b3c83b0ecd) (w 0x18b43614b0b874a 0x27c64f885ae961b 0x1b0a587c9ef0d89 0x296c19e4b119082))) (q (q (w 0x2c4e188832c94b7 0xcf258ac6730bb1 0x19142f64b17863a 0x2c6e1e883fc9633) (w 0xa4258ec3110695 0x176a1d3c3a70776 0x28bc3704b1f840e 0x2c8e1ea85b71643)) (q (w 0x3e2386c70f0e19 0x197c138470f8642 0x2752592c21d0bde 0x20243f64a499492) (w 0x94a594c797164f 0x49454f4b2b840e 0x2a7e1e88b1c824b 0x1b12596c3d11611))))) (q (q (q (q (w 0xf7c5844b2f8d56 0x27bc2dc4b318d56 0x2cce1f2841293df 0x2cd62d98a4107f1) (w 0x1b1251fca3f0b65 0x29141fc4b3795d6 0x16ca59dc32f1673 0xa9c3334b0f961e)) (q (w 0x2ca42a34b3d8cde 0x199c59e8648967f 0x2d0651586c2967b 0x2b4a5a1c38b07fe) (w 0xd3a5a2c3110716 0x4ec4ee4b479652 0x1cda5a5c8cb1693 0x20243e64b4d93da))) (q (q (w 0x1c6439f4b4f8ed6 0x1a5a8c1710e7f 0x299a381c7050e06 0x1cdc0b847058e36) (w 0xb34164841094cf 0x273e4e7817096a7 0x19a433784b70c91 0x2d5e03a816e96ab)) (q (w 0x19aa5acc07b08e5 0x12ac3604b5b8c5a 0x229403d88b096bb 0x2d8618e833896bf) (w 0x1e623b6c7190ed9 0x2d8e1a587998e32 0x9f238cc7190f19 0x2c0c2dc478d8f92)))) (q (q (q (w 0x1dce3b9827c8f93 0xa423eac7d50911 0xe8c1484b65873a 0x28ac3644b67876a) (w 0x1a341b88a5a96d3 0x211439b4a5b8c56 0x203c3e34b6b8f0a 0x2dbe407876496db)) (q (w 0xcea5b8c0390675 0x29d45734b738552 0x20bc3e54a7587a2 0x294a5bac73b0f97) (w 0x213c5738b778cee 0x1ffc38dc71b0f1e 0x1eac1fe478f8b6e 0x1ec03b886696f3))) (q (q (w 0x2dee1af85b890cf 0x1b825bec13906a1 0x2e065738b7f8cee 0x1a5c1c9e902dd) (w 0x2df237ec6ff0dfa 0x1ea41ff46ff87be 0x2e1e07b8694970b 0x1cec3b4c82f0ed1)) (q (w 0x2d1e5a385449713 0x1ce25c5c13d02dd 0x4ec46447399076 0x5c45b58330971b) (w 0x2e460388170971f 0x5ba5c9c311069d 0x15c429b4b9580c2 0x17c25ccc0fb172f))))))) (q (q (q (q (q (q (w 0xf7c50a4b9b8892 0x2e7e33e8544973b 0x2cda5d0c07b02dd 0x5c25d1c6ab07a2) (w 0x81c12a4ba5820e 0x2ea633b86c4974f 0x1e144218bab865e 0x2a6c19747118e22)) (q (w 0x28b42db47858e7a 0x2dd40b748438a8e 0x2dd6224853c9537 0x2eb6468807b1189) (w 0x1a525d7c07b174d 0x202a5d8c52b064a 0x2d462d980fb16a2 0x2eae425878b1755))) (q (q (w 0x1d8a06cc08b01b1 0x1b9c3374bb390a2 0x2ede2958a90976b 0xcb25dcc06108e9) (w 0xe5c5874b399672 0x2ef62b886c09777 0xdd61bb83750d29 0x3625dfc3111661)) (q (w 0x2740c140d9815e 0x2f0e1cb88aa9783 0xf025b2c3a916c9 0x28dc1974bc58552) (w 0xff452b8350978f 0x2f2e216853c9793 0x14e25e6c13b11a9 0xe441ff4bcf8a4e)))) (q (q (q (w 0x2f4e428880c97a3 0x17625eac3d50dc1 0x2df25ebc3310cf6 0x2f661e881391706) (w 0x95a5edcb8902e1 0x19cc3724bdd80f6 0x4c0ae4bdf8bf6 0x11442a34be1802e)) (q (w 0x151433c85fa97c7 0x104c1798b6497cb 0x179c19c4be7882e 0x1a8c34086870daa) (w 0x27fc0b445e78d4e 0x3ec0b449ff97c6 0x6240c58a7897d3 0x213e5e9884e97d7))) (q (q (w 0x274a5e9c83b10a9 0x1bcc3504a4f949e 0x9fc14183ea97db 0x2c004815c97df) (w 0xc8418e815e97e3 0x89c11282a90676 0x29ea0afcbf117c2 0x2b644084bf38dee)) (q (w 0x2dc45b04ad98d86 0x14bc2aa4b71863a 0x15525fac69b02ae 0x55c4c44bf78a4e) (w 0x2fee37b8a7c97f3 0xebe1cf83af0521 0x1a925fec73f02d1 0x89419c4bff8c16))))) (q (q (q (q (w 0x1062600c283063e 0x1bdc3534c0383b2 0x16c02e835c980b 0x3ac01c8988980f) (w 0x302618e833b16c2 0x302e326864f14f1 0x91a606c6790bfd 0x1a4c55b835b059a)) (q (w 0x60c018833c981f 0x2e7c1a94c11823e 0xeba5cfc7950fd6 0x304e20b841907ce) (w 0xbd414883af1665 0x2e7a599cc130602 0xcf25cfc3df028a 0x20ec4084c158246))) (q (q (w 0x305e30889969023 0x1b5260cc8091029 0x2f4c40e4c1b8c5a 0x30762fd86e517a7) (w 0x2b3240fc82f103d 0x168c2e54acd82aa 0x2ecc40c4c1f8a02 0x2bc60498af09033)) (q (w 0x1e325d9c0c117d5 0x6240c380bf0182 0xd72610c1c9039a 0x204a611c22b025e) (w 0xbc0be4813905e 0xcc29c4c258302 0x30a60908183184f 0xcf419d836d1789)))) (q (q (q (w 0x30ae091833a978b 0xcea616c2c9082d 0xc041484c2f8d1a 0x104c20c83e507ce) (w 0x30ce1f282909863 0x176a61ac58f0db5 0x18e436a4c37885a 0x2a561658a949873)) (q (w 0x106419d8341063e 0x20243e684749877 0x30f609185388f9b 0x30f261fc6910679) (w 0x130c05d4c418a4e 0x1c3638680068987 0x6a40d580a917d5 0x31162d085509887))) (q (q (w 0xbd420b82d50cd9 0x312617a8b64988f 0x312e1f38c2d06b1 0x106420b83e716c9) (w 0x313e1b683ea989b 0xf02628c3d51429 0x88419e4c538512 0x315e168835898ab)) (q (w 0xc744e882cd06b9 0x316e52a86e298b3 0x1a0435c8c590521 0x317e2e785fc98bb) (w 0x313e4e88c59189d 0x5825b9cb730679 0x60a630c00b0012 0x1ecc3d84c638b86)))))) (q (q (q (q (q (w 0x319642d83fb0f63 0x319e22885cf0bfd 0x31a65ea8a890a85 0x313c19d4c6b8d56) (w 0x10fc1124c6d863a 0x1fb2637c33d0a72 0x306439e47ed949e 0x30660788694949f)) (q (w 0x1b8a638c05906b1 0x20ec40e4c7397a6 0x7d40fc8c14903b 0x31d62c785369077) (w 0x31de1d883a10521 0xf0e13f82890785 0x30a263cc9e308e9 0x31945ea4c298d0a))) (q (q (w 0x1d4a63dc3d50d56 0x284c4e947538f66 0x31f635586de9427 0x22a263fc6ab17a9) (w 0x2a92640c95d0722 0x2572552cc7f07aa 0x30c2641c8dd028a 0x1062624cc4d1892)) (q (w 0x17ca626c3a90602 0x1b52642c6d30d12 0xcec61d868d0c4a 0x58261dc3ad0826) (w 0x892643c31d0642 0x32260fa80350556 0x1aea122c1f70489 0x189c32a46bb8c56)))) (q (q (q (w 0x11a621384688cab 0x1742232c42708c9 0x109422545d18856 0x9260fb82488897) (w 0x119a123c1f7048d 0x18943244467884e 0x8960fa82248c93 0x89a111c1f50445)) (q (w 0x7d4114422783ea 0x2af63138abc8453 0x1a7a645c69913a1 0x1a643504c8d8d2e) (w 0x324634b86a4991f 0x296254ac1f51529 0x46c4ef4c938de6 0x18de30e863693bf))) (q (q (w 0x8ea31ac61d0c69 0x7c418d423b83de 0x10de20e84368637 0x10e2292c4210a49) (w 0x107c22d4439883a 0x83e0f6820e88b7 0x84221ac41d0869 0x7b4109421183da)) (q (w 0x3660e780d88427 0x2afa64ac13b17c5 0xa346004abf884a 0x303e3428c0e9803) (w 0x2bea4fcc49913f1 0x15f45dd4afb8932 0x302e30f8c0a9777 0x1a4fbc01513ed))))) (q (q (q (q (w 0x1c0400347098e12 0x1e38380068e03 0x9f2025c71d0095 0x1dc413e47078ede) (w 0x9f63ba827c8e3b 0xc6a150c77b0541 0x1e6c1b5431b8f02 0xdae3ce836a8edf)) (q (w 0x12223b8c7d10911 0x1f5c24447758fa6 0x1e063ec84888ef7 0x12c2244c7db0911) (w 0x1f7c26a44b18fba 0x14963f1852489ab 0x15823cdc7f10ac1 0x20cc33f45618fe6))) (q (q (w 0x1f4641b867e8f3b 0x1d3a33fc8350cfd 0x21443b7474f90a2 0x1e6e428879a8edf) (w 0xdaa150c8450541 0x2114258436b908a 0x158642285608963 0x13523cec8450f39)) (q (w 0x202439e44d5905e 0x1d4640487508e7b 0x1d32025c8090095 0x1ecc393474d8f66) (w 0x1c1e41e87068e4f 0x1c023b8c83d0ee1 0x20fc38e4701907e 0x1dd641f87748e3b)))) (q (q (q (w 0x1d723abc8390ead 0x20e43db475d9072 0x1ede41c87c08f67 0x1ee218dc8390635) (w 0x20b400347b9905a 0x9f6416827c800f 0x1d123bdc82d0ef5 0x1ff43dd47458ffa)) (q (w 0x1f063fe87c28f77 0x1c223e1c7fd0ff1 0x1ff43c047098ffa 0x1c963d287248f03) (w 0x1d823a3c7a50e8d 0x1e9439647618f4a 0x124e249801a8e5b 0x6a214c4290035))) (q (q (w 0x23c400d4425884a 0x1f4e4c2801a8f4b 0x6a20dc41b0035 0x10ac00d4427884e) (w 0x1236246801a8857 0x6a24cc4990035 0x260400d47d7923e 0x1f6e4ba801a8fb3)) (q (w 0x6a3eec9610035 0x25e400d47df931a 0x1fc64a6801a8fc7 0x6a3f9c88d0035) (w 0x24dc00d47f992fa 0x2026437801a8ffb 0x127200dc8af0035 0x23d424e40198032)))))))) (q (q (q (q (q (q (q (w 0x3e007849c905b 0x20b200ac0150939 0x7ec2e8449d921a 0x1e960f587a48ba3) (w 0x106a3e9c90b0fa5 0x7ec215441b91e6 0x1f5e47087d68857 0x1f6a3ecc9050fb1)) (q (w 0x23b43ee47db91f2 0x1f7e48a87de8fbb 0x1fc23f1c8fd0fc5 0x22043f947f191d2) (w 0x1fe648087f88fe7 0x20223fec8e50ff9 0x228c00d480990ca 0x20b624789f88037))) (q (q (w 0x2c92417c68115f5 0x244fb48338c1a 0xbe618e82f8906b 0xfd241bc20717ad) (w 0x20e61e78a0f14ae 0xcb22efc2070bbd 0x10a241ec2071516 0x14dc29e852b0882)) (q (w 0xe2c45f483f8b1e 0xc4c3c648458712 0xcbc1028851862a 0x10fc2434865866a) (w 0x2236289886f8c0e 0xcf45b980310449 0x2a5c407883c915f 0x5400c8988907b)))) (q (q (q (w 0x1092478c9bd001e 0x262247ac151029a 0xd32486c151029a 0xd3248fc3cf028a) (w 0x275449bc85b0f32 0x25360a2831107be 0x17bc18f863d0781 0x87461f8341067a)) (q (w 0xc8419e49618c12 0x12124bcc21d12eb 0x29e24bec5130c2a 0x176c30e82990956) (w 0x114449c49818bb2 0x14842298702930b 0x12c24c6c5430a8e 0x15fc21780ab09ea))) (q (q (w 0x86c19e44b18c5e 0x229a4fbc31d09eb 0x17124fcc38b0722 0x14ac2124a578a02) (w 0x2c9629e8a2915f7 0x2f5e46883cf129d 0x30c0e48bb30399 0xe2441c4bb3839a)) (q (w 0xc445e38a0e9073 0x176264bc3cf178f 0x1b6a64cc7891026 0x4e446d4c9b8b36) (w 0x30ca64fc34d193b 0x106420982f305fe 0x32861f384169867 0x328e6198c7705e6))))) (q (q (q (q (w 0x94a652c42d0a75 0xdec1ff4ca795e6 0xb2c16980d69953 0x32b601c83389957) (w 0x702600cc01063e 0x1b02657c3411912 0x203c4f685d90ce6 0x1f263e484769963)) (q (w 0x1b6c36b82a7151d 0x8bc11a878c854f 0xe41568224951f 0x1b5c34683390676) (w 0x300419d4cb38db6 0xbcc1484c01863e 0x4cc3814cb585fe 0x32e63458554996f))) (q (q (w 0x317a65dc10302e1 0xc5c3c64cbd8466 0x32fe12a834b0412 0x52e0a580070e61) (w 0x1c32398c1591811 0x16ca604c06f00ca 0x4cc1a64cc1945e 0x8b43bc870d062e)) (q (w 0x95c10482030462 0xc641a64cc384b2 0x330a663c133198b 0x1e72604ccc71812) (w 0x96412b83470baa 0x7f419f434782de 0x1ae436b4cc381f6 0xe6c13e879e9993)))) (q (q (q (w 0x5c4661825884fb 0x1caa1cdc7670e72 0x15d42d94007800e 0x330e25f80ba8f3f) (w 0x14da665c03d0895 0x333e2cd8ccd8252 0x334609980fd02d5 0x1222669c2330bfd)) (q (w 0x117c23f4c099812 0x335e1ef88da99ab 0x294266cc4bb11e1 0xf5446d4cdb8b2e) (w 0x14da66fc3fd19bb 0x3f43844ce18256 0x339642b86dc99c7 0x382673c231069d))) (q (q (w 0x1b82674c0af011e 0x4dc0b74ceb87b2 0x4f465b4ced80ca 0x33be09c834c996f) (w 0x33c642d87530391 0x1ffc3cc8a111405 0x1b0c4df4a039016 0x112a679c61d0c46)) (q (w 0x70429d84bf006e 0x149c6664cf58252 0x33e635786c499ef 0x22f267dc8070b65) (w 0x33f62b8857d19ee 0x1b7a5fcc15917f1 0x1b8a67fc2bb057e 0x19b2680c2bb057e)))))) (q (q (q (q (q (w 0x3ec0b84d038c96 0x5bc02382549a0b 0x341e3b6873f00ca 0x18743b888250c6d) (w 0x1df2685c2991a13 0x1f82176c2ed0e0e 0x18da27dc4fb0ee2 0x1c343de47e18532)) (q (w 0x10740148d0d886a 0x344631085d89a1f 0xda61b4831b0ee5 0x952689c67b0bfd) (w 0xaec1a54d158412 0x34662e7879c9a2f 0x346e0f781ed04a9 0x43267cc38119f1))) (q (q (w 0x7f41a04007800e 0x347e02485fe9a3b 0x348615f82b918bd 0x347a691c3ad1525) (w 0x173c2eb4d1f808e 0x349e0c881ca9a4b 0x1f52694c07b04a9 0xeb45b04d2b89de)) (q (w 0x1fdc07e85809a5b 0x34be3ea877b0e06 0x18743f087791055 0x188c30f86dc8fc3) (w 0xf2c35986e09a63 0xaec15e81cc9a67 0x34de0c881c89a6b 0x14ea69cc5cf1a3d)))) (q (q (q (w 0xd9c0e54d3b8a4e 0x1c0c3b983c907f2 0xdec1fc43c999da 0xf261e4814a99db) (w 0x1b7269ec07b08e9 0x344269fc5b70996 0xa5c3614d118c3a 0xf2c1fc4d418c62)) (q (w 0x351607280069a87 0x349a6a3c03d0849 0x2c546a04d27857a 0x19041124d418c62) (w 0x2e2e0328b8a9a93 0x9626a5c02704a9 0x1f7a6a6c20900de 0x2e2412c4d4f8256))) (q (q (w 0x19cc69f4d5182e2 0x96407d8d1c9aa7 0x4a429d4d1d82e2 0xf143704d558a4e) (w 0x351e0fa8d469aaf 0x347639f876d1a39 0x167a6acc139069d 0x109a6adc5390976)) (q (w 0x20a431a4d5d8032 0xd7c0b748298f02 0xe046a14d5f8b66 0xb7417187769a87) (w 0x3c00a87e29ac3 0x10426b1c9a30032 0x2c0c23b4d6587ce 0x1ec46a14b038b6e))))) (q (q (q (q (w 0x1e9c50886e09acf 0x35ae67e89a49ad3 0x35b61fe8af304ad 0x284466f83f313a5) (w 0x2c3c40587ff0f62 0x35ac66fc6ab0b66 0x34543814d6b92de 0x35b21a4c3490ee6)) (q (w 0x63a68ac22d079a 0x1ce40b781390266 0xfe43d387ab0ede 0xe0435783c7062e) (w 0x1dbe6608a52831f 0x35b634d8bf90aa5 0xc8408b8b7318dd 0x5642aa4c6f9432))) (q (q (w 0x33626b7c69b08c2 0x14dc29c856b08ba 0x55c08b80f917ea 0xc746b68d6f1312) (w 0xfe266cc5271432 0x32a468e4d718f62 0x2c142dc4ca98f62 0xf4c1c68776960b)) (q (w 0x34761fe83ff0796 0xdfc6b9cd6907f1 0xf2c35985811aeb 0x35de3b88a790fea) (w 0xd846bcc22b04a9 0x8943e78bef0eda 0x10b40fe803d08e6 0xee40948d55067e)))) (q (q (q (w 0x13bc6bb8575117a 0x15642268b070946 0x261c4dd890f0496 0x15c418e869b1386) (w 0x149c4b782e305ba 0x6941b3827c9af7 0x1d3c3d581c907f2 0x236c39a873907aa)) (q (w 0x26ec487812f02de 0x1cfc6828d3a86cf 0x16dc581880b085a 0xcfc2458cca9a0b) (w 0xee40948d550b4e 0x35dc2ad8575117a 0x35ec68284a309de 0x261c4dd890f0b5a))) (q (q (w 0xd9c2b8831d1386 0x266403d82dd05c6 0x34ba1b3c32912de 0x5c46a68257008e) (w 0x1eac39c876702de 0x1e043fa85811a3a 0x2de2665c07b0ee2 0xee446d839b07aa)) (q (w 0x243c6658575117a 0x26dc4e189871376 0x16dc25184ef00f6 0x1ec1b38ca91016) (w 0xd9e4b7831d1332 0xf2439184d10189 0x2c1421880490e02 0x3943a987b10f92))))))) (q (q (q (q (q (q (w 0x202c39f816f02e2 0x29e21cdc07b0b66 0x6143cd43c99a66 0xf5464489d7037e) (w 0xee42cd88db067e 0x17fa268c6b11422 0x341c02484730baa 0xf541b0814b0456)) (q (w 0x1a6c4c3890f078a 0x4bc4ad831d134a 0x1cfc0b7817101ca 0x6843cd404980f6) (w 0x40c02489d707f2 0x5c45088ab10f62 0x126358807b0e7e 0xf2402484d11179))) (q (q (w 0x3ec1cd84ef09e6 0x5c417482dd05c6 0x1cfc6548a111602 0x16cc40587ff1006) (w 0x92c4ad831d06ce 0x26944c389bb121e 0x26dc6b589c312de 0xfe2024c99900f6)) (q (w 0x35da1b3c7390f56 0x327a1cdc2e305ba 0x216c5508799061e 0xe6c2ba8ab5117a) (w 0x270c4c389bb121e 0x1d9c604439b87a2 0x1e9c3d58ab513ce 0xe6c65483fd10b6)))) (q (q (q (w 0x15c468284a309de 0x26dc4c389bb121e 0xe6e4b783d100f6 0x9f46b081030e11) (w 0xb741718a530d66 0xfe46638b8b02e2 0x1e6439f8ca91422 0x16cc40587ff0f62)) (q (w 0x1ec02483d10736 0x26ec48783291332 0x35ac4b789a5130e 0x9f650886e28093) (w 0x1b621cdcc5b07f9 0x1c8c06244d18d72 0x1f2666c895a8bab 0xfe2024c049134a))) (q (q (w 0x1d3c3d581c9034a 0x4e40b587350e72 0x15c429b80fb11b6 0x8cc5734b798a4e) (w 0x1e645088a530cee 0x2de42d9880b0ffe 0xf442938ccf117a 0x26946b589c30092)) (q (w 0x31cc65e404992de 0x28445bb834c96f3 0x206412b4b7793ce 0x316e34585349813) (w 0x95264fc43108e5 0x173c11985db16de 0xeac0948a9296df 0x332e2be88bd1953))))) (q (q (q (q (w 0xd041ae81fd1af1 0x5c40b780fb025e 0x202c1bd873f0eda 0xc7466585b3161e) (w 0x75443b4ccb8d36 0x34141d58cf509f2 0x15c42be88bd0a4e 0xf5c1a44cd99332)) (q (w 0x274c0998631058e 0x2e2c0b786c10dba 0x1cfc3b689ed1422 0x16cc40588010ffe) (w 0x1aac665895b19b2 0x26944c389bb121e 0x266403d89b70092 0x2e2e2cb88f08693))) (q (q (w 0x954115873106b9 0x7f40b8873b0ed2 0xc746918d2d01f6 0x952398c3ad0d36) (w 0x8cc37f4ccb8466 0x4e40b7873513ce 0x256c67ac8db19b3 0xd244e187311a0f)) (q (w 0x1244d2899900f6 0x32f43168d028693 0x2e0e5c183508e63 0x173c65e84cf0bfd) (w 0xf6c3c64d038466 0x35641a883170632 0xa642ec43db8272 0x203c1ed820304a6)))) (q (q (q (w 0x208c40d87990eda 0x28444ea88da87b7 0x33f42d987ff1a3b 0x34ce3e486ef1386) (w 0x27b455887310d81 0x33f42d988010ffe 0x20d44c447318d56 0x1b5c32081170d6e)) (q (w 0x333c4de86db0a6e 0x1b546a4833e9ad7 0x11fc34086870a66 0x161c478845d0a9e) (w 0x270c1d68cdb1ad6 0x149c50c8d330e62 0x1843e489b70496 0x1d443b85170616))) (q (q (w 0x34ce1a48049134a 0x35de0e687250189 0x17fc097844d0aa1 0x1ffc39f8ab102de) (w 0x33f44e14d799016 0x16ca6bdc6ef0b66 0x11744784d7d99fa 0x35fe34086b70a9e)) (q (w 0x27a60b789e90dfd 0x11742a8812f11b6 0x35fc36b858711e2 0x35f44e183ad19b6) (w 0x173c1198d791af6 0x4e44f44d798a4e 0x34cc6bc89a493d3 0x1244d289b70f92)))))) (q (q (q (q (q (w 0xf142084d338692 0x1f043bb4d7986f6 0x18c4327845b07ae 0x32f468185ff0dc2) (w 0x27b45588a110d82 0x20043ff86ab19fa 0x243c3778d7b1386 0x173c23589a51376)) (q (w 0x190405d47c18466 0x1394273866d01b6 0x333c6b585870b4e 0x1cc44e183ad19b6) (w 0x16b42938a190f82 0x26dc28b830b134a 0x1844d28d330f92 0x1d443b804900ca))) (q (q (w 0x142447840498692 0x12467a473189fe 0x1264d283490f92 0x1bfc1a4c79313a9) (w 0x1f2605780dc8f83 0x109c35d837116e1 0x1a540ac8157105e 0x149c37385530a9e)) (q (w 0x20be18e869714f6 0x265c47c8cfd8ba2 0xdc46004d3380f6 0x174434a85690d76) (w 0x1a5c53d85270dce 0x92c18e8d3306e3 0x112a699c07b132e 0x35ae29b85390976)))) (q (q (q (w 0x2cba6bdc00b022e 0x1ae436a4aeb95d6 0x16c6bd815a9afb 0x1a5c29385530a9e) (w 0xff412786fe9aff 0x274a127c7b10f32 0x58c6bf4cc19982 0x2754127885a9aff)) (q (w 0x1efc6688700849f 0x340c3cb845b0e7a 0x8cc1ed83510bfe 0x266c6678b5f0b9e) (w 0x1bc1258527049e 0x25cc4ca88f700ca 0x2eb45eb813900f6 0x34cc03d894f0496))) (q (q (w 0x1ec4b189930092 0xc741b88cfc849f 0xa341f5835887b7 0x20ba5afc1f7050e) (w 0x1a5c5af83db0c52 0x5c21edc24b063a 0x8945b0482f949e 0x8925afc1250772)) (q (w 0x1b525d6cb6116e2 0xa445858bd78c82 0x153c02d815a99a3 0xf6c6bf4cfd8aa6) (w 0x1aac58743db8092 0x18ac31486949a67 0xc7434b852706e2 0x313c5f78bac86e3))))) (q (q (q (q (w 0x92c1b84c4f9916 0x2d462b88b5086e3 0x2c3a6bfc0151a8d 0x36064548c810afa) (w 0x2c3a6c1c00f0895 0x14e42b881291902 0x25726c2c95d0a6a 0x56c2aa4d819b02)) (q (w 0x169c22584df0012 0x4a429b85630976 0x25743558d851b02 0x36062938d7b0b5a) (w 0x36046c2c6e714f5 0x36064a4869702c6 0x14dc29c84bb1b05 0xf6c1b88d809b07))) (q (q (w 0x1e6441143718092 0x15f41c88b3687b7 0x2d065a083f8966f 0xd1a68ac2dd1a29) (w 0xc5c39f876d1ac2 0x2c2442d88530cfa 0x13bc3ea86b1156a 0x10bc65b87090f1e)) (q (w 0x2e0c09e81330862 0x80c65f434787a2 0x1e643b6880f0bb6 0x2c2442d88530cf6) (w 0xa5c53c4cbf8dc2 0x1acc3588ad314ea 0x13bc2798cbf0cee 0x4cc09e83470f1e)))) (q (q (q (w 0xd1e68a83d11706 0xfd2382c7050ec5 0x9f43ff478f95e6 0x279c5088b8084fb) (w 0x2e062b88a8694eb 0x34562d98cbf81f6 0x29d439a87ff02e2 0x216c3714a7587a2)) (q (w 0x29d61198a749b03 0x232a6c3ca1113a5 0xdc41278a7519b2 0xdc652085b2849f) (w 0x173c1198c090bfd 0x29d65c4816e9483 0x2744115812f04ae 0x16ca5c4c31d06b2))) (q (q (w 0x200c0e483f9034a 0x1cd439c874f0f56 0x33662b885b29813 0xa426c4c57d0b65) (w 0xce26c5c30105ea 0x29ea6c6c1f903ea 0x1241278d8f8dea 0x36460ea8418849f)) (q (w 0x5c46c9c35f0b6d 0x4a4095801a9b2b 0x36661d583409b2f 0x1dba6cdc30b0831) (w 0x11846ae476f8d56 0x279c1a64d5d88ba 0x149c50c4d9d8f4e 0x2da65b483fe9b3f))))))))) (q (q (q (q (q (q (q (q (w 0x365a515ca2b07fd 0xf445bb4d97822e 0x20c28b848496ef 0x174631485d09b43) (w 0xf445bb87a707f9 0x368e1ea839a8c53 0x14e26d2c2331791 0x18443524da7822e)) (q (w 0x1246d5c6971b53 0x32b419d424f849e 0x306e1bd8c1a995b 0x28be2d98a2f0db9) (w 0x16d26d6c6f50d45 0x1aac36e4daf89da 0x57e0af8b169b63 0xf5459b88b30252))) (q (q (w 0x1aac4b288d3189e 0x2d9c19d4db38d32 0x58c6d94db58252 0x8cc1a34db38496) (w 0x93c6d98950868f 0x30240b74db38092 0x234c62783d5025e 0x25944c7807b0496)) (q (w 0x22cc0248699049e 0xc746d989a71542 0x23ec1a3824f12a2 0x263c03d89a112ee) (w 0xd1e1278965133e 0xdec0b78b4d0d89 0x18441a34aa1825e 0x254434c86a50092)))) (q (q (q (w 0x358a5a6c049049e 0x1224294843b098e 0x15e42b985370a7a 0x30264d089770ae2) (w 0x14a4214845f1ac5 0x1dba6d9c8fd0a56 0x11046d985370ae2 0x145c24384850876)) (q (w 0x36ce030807510e2 0x1efc6b0845b1481 0xfc26387750f02 0x11040c787e31ac6) (w 0x1d1c29585290876 0x15cc60485370a7a 0x25dc47d85710af2 0x36cc3b7846b1342))) (q (q (w 0x2cdc45983470252 0x2d341e8899f0d56 0x93c4d3824f12ca 0x63e1a380490c22) (w 0x1a9a3b7c533067d 0x63c02487758dce 0x63e02483470c22 0x254411987c111a5)) (q (w 0x1241278c8f068f 0x322c55084108f7f 0x2d361e28cc09543 0x2d345c482db1541) (w 0x15f437a86990d56 0x263c03d8ca91166 0x63c37a87bf0c22 0x234a3dfc24f0092))))) (q (q (q (q (w 0x1efc1a34aa18272 0x352419c4347849e 0x1a0434386d5195a 0x269c1d686a30f7f) (w 0x93c12586f5068e 0x1a8a024c049031e 0x34841fe418f8dd6 0x10bc31785d6849f)) (q (w 0x175e25e844a868f 0xf361e682370695 0x1c2465b8239069d 0x17ea5c4c7770ee6) (w 0x30262db84cb0992 0xd626d9c2e707fd 0xe2c3614db7847a 0x36ee27084649b73))) (q (q (w 0x1aea079c0f30339 0x1bd43534dbd86e6 0x16da6e0c6111b7f 0xb405d4dc389f2) (w 0x16d2016c0dd01be 0x4bc1ab44f789ee 0x4840c14dc58456 0x372637486a29b8f)) (q (w 0xfa61f4828907d9 0x11fa1f6c4df08d1 0x47c0c14dcb8a66 0x170c29e4dcd8126) (w 0x374637686d29b9f 0x14f26e9c6991b91 0x18e43694dd58b1e 0x31dc6c58ca09baf)))) (q (q (q (w 0x30f26eccc310742 0x30440198ddb8d26 0x377e0aa817c9bbb 0x5fa6f0c451160d) (w 0x150a6f1c35d00a2 0x28b42a14de58cea 0x198406d4de78b66 0xfac24780bb0596)) (q (w 0xd5c2d38bef03d2 0x118c02e80570646 0x149c2aa8553180e 0x37ae3558bba9bd3) (w 0x28526f6c24306ad 0x2c3a6f7c57d072e 0x1bbc6ec4df18cea 0x37ce04581829bb3))) (q (q (w 0x15526fac6e70d45 0x10a26fbc155156e 0x11444214df9810e 0x37f626f84649bf7) (w 0x6026ffc5550aa6 0x15c46f34e0182a6 0xf42f482249c07 0x5f402781829c0b)) (q (w 0x60c20683409c0f 0x379a704c033007a 0x38365878e0b8cea 0xcf4707cb730449) (w 0x384e60689c69c23 0x150a70ac4ed01bd 0x1cb42444e1793c2 0x386630286a08e5b)))))) (q (q (q (q (q (w 0x386e08c808b02f1 0x322a62bc2d518ad 0x31c618e869918e2 0x385a70ec6e71c31) (w 0x16dc59187ff0cea 0x387e276866c9c2f 0x16ca710c059048d 0x15c43548b219642)) (q (w 0x1bac53d4e238daa 0x389e32d84109c4b 0x263409a813f0e19 0x17ea4c6c7d50912) (w 0x3872714c547146a 0x17fa715c639144a 0x8ac2a38e2d946a 0x38be1ad8359025e))) (q (q (w 0x14d2718c42d0a69 0x2dcc7024e338a4e 0x38de21f85349c6b 0x2f964f08ab117c9) (w 0x38e65b083e51529 0x328a71dc5130ce1 0x5645fb4ca383c2 0x38fe2e785d89c7b)) (q (w 0x15cc720c51f1bcd 0x39160a085449c87 0x391e29a803b0a6d 0xd0419d83211a8d) (w 0x392e082816a9c93 0x2a12726c3d11409 0x144c2e24e4f8dd6 0x49c220853c9ca3)))) (q (q (q (w 0xf444188ae89ca7 0xc4421184210d56 0xe445974e558716 0x6660e881989caf) (w 0x3966211841d163d 0x1b6a72dc2ad0445 0x2740bf4e5d8766 0x108c20f8cd29cbf)) (q (w 0x398e1d986d69cc3 0x14e2732c21d0681 0x166c36c4e67887e 0x39ae28185ca9cd3) (w 0x14e2736c719102d 0x137c2aa4e6f8d0a 0x1a5c2a94e718aa6 0x4e450185b29ce7))) (q (q (w 0x1e0c1974e75879e 0xc4467748319062 0x39de2cd8a8699df 0x14e273cc76504b1) (w 0x14da73dc5370976 0xcc0c14d5b9ab6 0x1e2440985da9cfb 0x3a064078e589cff)) (q (w 0x5f26cecd9d07f1 0xba41fe4e8383a2 0x3a1e3558a529d0b 0x1a8a744cbd30bf5) (w 0x27544664e8b8de6 0x3a3e1ef8cee9d1b 0x153a748c58d0a79 0x16c2a94e938a4e))))) (q (q (q (q (w 0x15ac0ce4e958a9e 0x118e23185509d2f 0x3a5274cc3cf07f9 0x1e5a74dc6970a4e) (w 0x1a5c5f64e9d8ea2 0x3a8631c85ee9d3f 0x112a751c0590aa9 0x5ba752c6390c7e)) (q (w 0x107c7224ea780ee 0x3a1c4af4ea98842 0x262c2a08a890dea 0x3aae210841f0dce) (w 0xcba756c311065d 0x2141374eaf81f6 0x3ace2938cda9d63 0x149c75ac11d1521))) (q (q (w 0x3ae627f84869d6f 0x3a5275dc68b0dad 0xd3275ec6810d16 0x14f274ec1c91d3a) (w 0x3b060918ebf887e 0x3e2761c52b0851 0x53c08883210a5e 0x3b1e29585369d8b)) (q (w 0x3b2613482cd082d 0x118a6bec6391af9 0x14ac733446382a6 0x3b363788a849d97) (w 0x1b4a767c79d0f21 0x12dc29a8ed18d16 0x77c2e54ed38966 0x3b5e34286a29dab)))) (q (q (q (w 0x3b6618883d10699 0x14b474a4edb8282 0x3b7e089841a9dbb 0x3b8637986130d3d) (w 0xcb2769c4b51da5 0x1f2c2384ee38716 0x1e646c04ee58fd6 0x3b9e51886e29b03)) (q (w 0x252a76fc1211dbd 0x2744574e559caa 0x1a143438e671dd3 0x4bc352812302fe) (w 0x1fa475485491116 0x395449a8e8710aa 0x25dc3088421083e 0x296272ac94b1b56))) (q (q (w 0x39544c58ea98dce 0x39546e0895e9cab 0x29ec4e389769cab 0x24747308821164e) (w 0x108437a86a70c26 0x395672a89731296 0x107c53d871712ed 0x252c1198e5512be)) (q (w 0x262a72ac613123a 0x215c72a86e71d1a 0x184c48e8e61103e 0x4745434e559296) (w 0x3a3672a8c909cc3 0x252c7468eab12ed 0x3a3611987169297 0x252e72a894b0d4d))))))) (q (q (q (q (q (q (w 0x395633884db0cd1 0x261a755c3111439 0x10fc23e494b9296 0x117427f86071dd7) (w 0x3bbe12586189ddb 0x158c778c4650a9d 0x3bce73d859f092a 0x38ca77ac123150d)) (q (w 0xf141b04ef7887e 0x3bee29685529df3 0x2b9277ec12102fd 0x17b277fc69b02aa) (w 0x396c2f64f018d1e 0x3c0e3478e5b8be2 0x3b2a782c513090d 0x5446f14ecb8226))) (q (q (w 0x3c1e3d883fe9bc7 0x6041ab84091bd1 0x3a6c029805d0b76 0x16ee0a886991c7a) (w 0x252a6f4c6ed14e5 0xc3c7174f0994fa 0x274c35583c50f3a 0x216478486e71316)) (q (w 0x107c2a087e7164e 0x252c34c84230842 0x3c2637386a09c5f 0x313a717ce2f130d) (w 0x3c2e0aa869b0dea 0x48408e85bb1dbd 0x1a9429385390a6a 0x261c4a5869b14f6)))) (q (q (q (w 0x3a2a2ddce2f12ee 0x184c48e4e2f8d32 0x14d2786c97f1cb2 0xec0bf4f0f8b1e) (w 0x14c6fb4f118066 0x169a6fbc69b00a2 0x107c2a04f13891e 0x2bbc19a44218842)) (q (w 0x1f1c239871900c2 0x3c3441e8973102e 0x261c34c86a50c22 0x252c20e841f040e) (w 0x184c3524aef8ba6 0x261c78ac6991e1b 0x252c577891d1e2f 0xf478b822495df))) (q (q (w 0xc740918c1516e6 0x16ec4a58aef126a 0x1a646d64aef8ba6 0x2a4a78cc9871e2f) (w 0xe2c1c8893514ba 0x257a549c37b1296 0x252c5778a931e32 0x2bbe30286a49527)) (q (w 0x25fc4c38f198d32 0x348a549c94b1526 0x1a646fa4f1b8246 0x262c4a589871e3b) (w 0x3c544a54a939526 0x27644064f1f930e 0x24d478f891d1cb2 0x3b7c224897f162e))))) (q (q (q (q (w 0x53447a89771a8e 0x2a4c097815502a2 0x16ec4a588f3083e 0x276634c8bfe8b77) (w 0xcf2549c2e907e9 0x5fa76fc21d0222 0x65407c4ee99dd2 0x87458b41958a62)) (q (w 0x3c7e1c583f88a63 0xd3a047c08f08fd 0x1a6c5774f21940e 0x29861778a609e47) (w 0x121c270805308d1 0xf7453c4f2588fa 0xf41114f2787ae 0x17bc2f682a91e53))) (q (q (w 0x17fc161823a9e57 0x4a419e4f2d8bf6 0x1bbc36d4f2f863a 0xe9c2684f318766) (w 0x643f944d18522 0x3cce44c800f002a 0x3cd629581170e1d 0x3cde27e85070029)) (q (w 0x279c0a08a070699 0xdb41484f3993c2 0x3cee36b86d30562 0x3cf601c802f04cd) (w 0x14e2428c851065d 0x2b7a79fc6850226 0x2dca56fc6ab072e 0x16345284f41823e)))) (q (q (q (w 0x21c19087a494a3 0x3d0e0c18dcd115e 0x3b8e0f681f11dc5 0x2b27a2c69918d9) (w 0x1e9c1fb40ad895e 0x1e0c5088c7e895f 0x230437389131dc6 0x22827a3c6f511d6)) (q (w 0x33b419d4f498722 0x239c42d831d0f62 0x7bc1ea8b3118fe 0x230437a88eb03e2) (w 0x1b9c4898f4711c6 0x1bcc53d4ced81f6 0x1247a5c8ff1e8f 0x1e9462a821b11be))) (q (q (w 0x2c5c47d815902ae 0x28d42a34f4d863a 0x36a27a7c45118ce 0x1a640c74f518d32) (w 0x3ec0978f449ea7 0x1cf47aac17102de 0x237c03d82550ed6 0x1dae0f681ef0c26)) (q (w 0x3d5e39d87691a35 0x5ac69f872d0219 0x2c9c39f87ff10b2 0x15e42be87ef13c2) (w 0x140008de70a86 0x390c355890711de 0x112c259866a821b 0xdec5cb8b0e8e5b)))))) (q (q (q (q (q (w 0x1aac18e81290676 0xe445874b979226 0x2e5c4508f598afa 0x244c355810d0a3a) (w 0x1dac784410d8652 0x23da3b5c3f10d32 0x22823b5c76b1ea2 0x1ec41fc83911b6a)) (q (w 0x31641e289d310b6 0x244c086812f1916 0xc7448481eb0ed6 0x2f54460410d8d32) (w 0x278450885430cea 0xcec07587a48ed7 0xd6411e8b0b16e2 0x24240f58c8b18e2))) (q (q (w 0xfea5cbc699063a 0x3140c881a501a6 0x23040e681c901a7 0x1fbc3a187250ea6) (w 0x132c2a1877b0912 0xc37189d7156a 0x23bc13d8277000a 0x1e9c5cb83c5120e)) (q (w 0x1ffc2d985b70946 0x1c94069476b8ed6 0x15743bd84890e86 0x16dc2d984a3099a) (w 0x9ec13b80050006 0x7340e4890711de 0x21643d88753100e 0x3cf44fb400390b6)))) (q (q (q (w 0x9de7a788f681a7 0x23ec30686171206 0x7bc027815904de 0x185c13b427b825e) (w 0xc3b5427783de 0x9dc35086e911fe 0x23ec48180038d32 0x1e940ab80eb12f2)) (q (w 0x34e09780d304f6 0x12213bc6991c39 0x3d0c47b410d821a 0x36c43181e909f2) (w 0x13b458b88af006a 0x23ec3d28e17023e 0x21fc0aa8151029a 0x2d7c6e488ff021a))) (q (q (w 0x230406988df04ee 0xb4c16588eb025e 0x9fc1f38c59059a 0x34e1e28699063a) (w 0xfc41f580031801 0x23040978903078a 0x3ac3d2815911f6 0x2c2c5b8831d0676)) (q (w 0xe0f5890901a6 0xe0018f5311d5 0x1e942e883731831 0x7ac10a82410522) (w 0xdce34c831d1212 0x21fc0868dc911fd 0x23ac46f81230d32 0xc1ae83731ea6))))) (q (q (q (q (w 0xcec5b883390d32 0x7ac48480d31616 0xe34c8e1d063a 0x3ac069c12b0f49) (w 0xd427680da86e7 0x385c0f482cf0592 0x30445858b17115e 0x1e945b8811f024a)) (q (w 0x5540a688c111f6 0x23fc475810d10fe 0xd6463886e90dd6 0x322c0978699063a) (w 0x24240f5827711be 0x1a643518003172e 0x4361b3816a8007 0x49602c826304f5))) (q (q (w 0xe4407d812f0219 0xc48981291142 0x3ac0698c71078a 0x1ec53a8d1a821b) (w 0x9de30988df04c7 0x3d5213dc12f04c5 0x1eac137873900c2 0xf141b683f9152a)) (q (w 0x1a6418e890906b2 0x2e1a167c37b07e2 0x8f43d28a5b0ba2 0x14c410d82cf00b2) (w 0x1a640f5827b11be 0x43458b833b04ee 0x23da086c31d025e 0x43634c810d1b52)))) (q (q (q (w 0x23da0afc53f02bd 0x2d22131c60b04c6 0x9ee03d827788a2 0x3d340af826314d9) (w 0xdcc125812f02c6 0x201c6c4415f80b2 0x274c09488591142 0xb3e5fd88fe84c7)) (q (w 0xf9c5b2833b04c6 0x7ac0af8359078a 0x244c34c831d1212 0x57e08688eb0006) (w 0x1640928e3904dd 0x3ac3d28c71009e 0x24245b8833b0672 0xf9c6db4125863a))) (q (q (w 0x237c0928b6504c7 0x7ac08688eb02be 0x43634c831d1212 0x322c5b381171789) (w 0x7ac62c890916ca 0x1a6418e810d0006 0x2f141ae824101a6 0xc5b2831d16ce)) (q (w 0x43462c81eb1916 0x5c2069c9090d32 0x184447b807b1eae 0x3ec06988df0d4a) (w 0x7ac5b28b67178a 0xc7462c80031212 0x34e0868c8b0d32 0x1eb40948f4907f1)))))))) (q (q (q (q (q (q (q (w 0x49603d8d1b0ed2 0x4940afc61111ed 0xd74352825d11be 0xc74069833b0672) (w 0x1a640018913078a 0x23aa092c10d1916 0x23ea1b3c1250dea 0x11b42db437394f6)) (q (w 0x207440385db0bfe 0x214c42a8859101e 0x7cc0f681ef0dc2 0xf1430888f7059e) (w 0xa4410f89030d56 0xce462c81eb07ca 0x323c0018913063a 0x43464583670d32))) (q (q (w 0x494475890901a6 0x7bc22885fe81a7 0x10b461e410d83e6 0x203c3ce85db0a3a) (w 0x4960f981ed03e2 0x43447d8f0b14f5 0x240c47b81251036 0x21fc30986050c22)) (q (w 0xc48986ab01a6 0x1552001c6990d4a 0x7bc69440d382aa 0x4ac27a41eb83da) (w 0xe001890e859f 0x17621b3cc370a75 0x29342a144f58c5a 0x1c962ed89028a63)))) (q (q (q (w 0x6023a1c07502e1 0x163c77a476b9bee 0x57e086815e8f5b 0x2302431c6930679) (w 0x183435348c1828a 0x241e30986a691df 0x24263ca881f02bd 0x1a9a526c10d11ed)) (q (w 0x23041a749099212 0x7c40f789091183 0xdce1b9800311ce 0x2bd2484c5271ccd) (w 0xdcc4874a5b8d1e 0xdcc373890e86e7 0x2d7e63985fc86e7 0x21fa5c3c7930dbd))) (q (q (w 0x237c4818049024a 0x14fc35286130c0a 0xdcc48986ab0d2e 0xc4738ae70f22) (w 0x4967a581ef03e2 0x4945cbcd8f11d5 0x30663cc88c0824b 0x4363ca881f0219)) (q (w 0x239c0f881ef1181 0x43409288fb0006 0x184447b812511f6 0x1a943438c14824b) (w 0x7bc3558b2c986f 0x244c00188e703e2 0x4946df400386e6 0x49400188ea824b))))) (q (q (q (q (w 0x13e45834003921e 0x77c0918bc0824b 0x2cb62958c6e86e7 0x47419983971141) (w 0x238c0f681f101f6 0x18bc21a4c6f8006 0x7b400085db0bb2 0x42c39587b903e6)) (q (w 0x40f883970662 0xc47181ed000a 0xcb454b8163101e 0x7c447b8e671206) (w 0x31bc00188e303da 0x4341a74001952e 0x7c40f78e83025e 0x3c5c487400591d6))) (q (q (w 0xe5c450800511ce 0x4771832d11d6 0x147454b81ed18de 0x7cc00188e30f3a) (w 0x3b8c471400183e2 0x3c5c47540058006 0x4364878a97000a 0x14e4733842d0e49)) (q (w 0x207c52681f303da 0x7bc0a0834f0f2a 0x239c19880fb03e2 0x1474000887f021a) (w 0x7cc0f681f10f3a 0x203c54b800311c6 0x1654b80048003 0x23aa000c6ab0001)))) (q (q (q (w 0x1a6437a88e7153e 0x7bc0af86a50d4e 0x206c3c8800311c6 0xcb2000c90f0002) (w 0xdec557410d8e32 0x1b5c2cd88a08e4b 0x7ae0f588f68e57 0x448986eb0d4d)) (q (w 0xdec1c4872a8f73 0x2b9c3c88a97065a 0x7bc340869911ce 0xc47181ed03e2) (w 0x1ee447580011226 0x1a2c29d472b8d3e 0x2abe53688e6949b 0x1e425e5c0fb1795))) (q (q (w 0x7c40f78ae71496 0x2abc00188e303da 0x1ee4475872b19da 0xcc438c88228e57) (w 0x238c0f681f102be 0x1a8c676872b0006 0x7bc60c415f8d32 0x1ee60af88e703e2)) (q (w 0x448986e71dad 0x1e0c4f388c08003 0x429c80fb0662 0x1ee440b85db085a) (w 0x7cc0f681f103de 0xc471815f11ce 0x430289028003 0x3aec63a40018e56)))))) (q (q (q (q (q (w 0x13642e6415f8b1e 0x1ee61ea83f88e57 0x1602460c6b10f39 0x19d42a048eb8946) (w 0x243a525cd3f0992 0x35bc0f540018002 0x47408a887f0f4a 0x2cbc2b88a871c8e)) (q (w 0x2bdc473884d1142 0x1aac56987190eca 0x23fc1c58ee3000a 0x7bc37386f31226) (w 0x23ec29381ed03e2 0x1600188e30002 0x9542ed846f0bfd 0x1e2455887691026))) (q (q (w 0x7cc0f681ef0f06 0x3ec54888a083d7 0xcb419889130712 0x240c47b81eb1dc6) (w 0x1464686050c22 0xc47181ed03e2 0xe00088fb0a4e 0x237c002c6131921)) (q (w 0x2e5c00088fb0006 0xd5a000c00111f6 0x136c32a400387ce 0x31d20f5c6690ce2) (w 0xecc54c41ed8a4e 0x7c616d866883df 0x7ce16d837b0831 0x136e0c0840906ad)))) (q (q (q (w 0x222a000c001121d 0x149c73945bb8b76 0x7be37781ee8f4b 0x38aa43fc69b1c79) (w 0x161c416488b8dce 0x228600b8b2c905b 0x382246fc1231649 0xbbc76448e38076)) (q (w 0x23de3788ca291cf 0x16a247dc2951a81 0x3b7a2d2c5a5092a 0x14ac6bd45a98642) (w 0x240e34c8c4e91ff 0x243e49680891311 0x2c7a489c2151a59 0x40c6714aaf8b9e))) (q (q (w 0x646bf4af78002 0x4a45048a8c964b 0x347c3c64a8d8b36 0xcb415d836301ca) (w 0x2c741a782530662 0xc443cc876d0e32 0xcb23c6c0010466 0x1c643c68253052e)) (q (w 0x1e3611983110eda 0x3484163870504a5 0x1c22382ccbd0466 0xd3c0148d1f01ca) (w 0x203c4f383310bb6 0xc443b28763152e 0x81c2e783431296 0xcc2596c0010466))))) (q (q (q (q (w 0xc4438c878d003e 0x10d23c6c3431296 0x1764011846f0956 0x9543c688170bb6) (w 0x17fc3bb87bb165a 0xc4438285cf0466 0x465e861f040e 0x1ad429187d08e0b)) (q (w 0x1f543d984348a47 0x34323e8c4ab0d6b 0xa6438287d10a46 0x176c2ec846f0956) (w 0xd0c4a5878d102e 0x94c65e861f1a06 0x8cc2ff82550086 0xcc2021c0010b9e))) (q (q (w 0x19412a446f841a 0xc0c3384523846a 0x184c784478d8c82 0x2cb625e86da8fa3) (w 0x1c525cbca7b12c9 0x29f44a44c198282 0x2e5c2288b4a989f 0x18444b1807b0dce)) (q (w 0x2d2e44486131236 0x1a1c61e8e351829 0x2e5e09186a30d0a 0x2d2e37386131696) (w 0x31be4f389e11e41 0x2d2e3738b4b0d4d 0x1512639c5150b99 0x1144645c521026a)))) (q (q (q (w 0x338e3098c8e9947 0x9a2676ce7f0661 0xd941a54d038c1a 0x17a4225436586c6) (w 0x30f473d8d0d807a 0x2142144d1b8246 0x7d43498031115e 0x17ee22885fa915f)) (q (w 0xedc36d4d218b9e 0x3946874d298c82 0x396000817102de 0x17326a0c1350a85) (w 0x1be4289859103b2 0x35fe22885449af7 0x36de63383db069d 0x38260a18319069d))) (q (q (w 0x37ca109c2950425 0x383c60a4df3823e 0x4bc7a74e0f8246 0x38d60ef81829c57) (w 0x391c0bf8ef318c1 0xc7434380910012 0x86c1a083ab075a 0xb3c3498a190246)) (q (w 0x10942cf853a9c7b 0x22bc739c48d0932 0x151a457c1f50246 0xf7c5624a2d945a) (w 0x8fc1334e7f828a 0x1fe42d488fe9d07 0x3b260918e071782 0x26c40a68b9d12a5))))))) (q (q (q (q (q (q (w 0x15c41bd83ad1dd2 0x16a446f833b11fe 0x240409180110642 0x346a480ce3d11aa) (w 0x99c3518a390d0a 0x2e76205840d04de 0x1a4c17c8a811a35 0x2e7419d83410d0e)) (q (w 0x5fc0a98059135e 0x3b2448087f9010a 0xbe671e8123135a 0x2740bf8059159d) (w 0x39ec29c844b084a 0xcec6c686930642 0x2922480c1231cca 0x18544cc8a4989f2))) (q (q (w 0x256c4e188bd0afa 0x2e74486887711b6 0x9940c1817f03b6 0xeac1d6812304ba) (w 0x97671e82f91202 0x38f41378eb1115d 0x99610e83ab075a 0xbe620582610305)) (q (w 0x9bc132809d11fd 0x99609182f9043a 0x26f414882d116a9 0x96c0c1840d0d4e) (w 0x87412e82f904ca 0xeb41d4812303ea 0x97671e8901073a 0x2145308e830521)))) (q (q (q (w 0xc846ad8e730936 0x97419e81f90d26 0xea41d6839d0756 0x97671e81231202) (w 0x20da132c72b0b91 0x25e447f42f9901e 0x14c2a8472b822e 0x5141a848af809e)) (q (w 0x1104047490187be 0x25e609d8542811f 0x16ca5cec13b02dd 0x3c2268dc5b70946) (w 0x46104e3d8d2e 0x2fae0008bea9843 0x302a621c0011885 0x44324c0b8002))) (q (q (w 0x2a3e0008a8e90cb 0x1bf24c0c0011301 0x438046fd8002 0x1c36000870c8e03) (w 0x1c22381c0010e05 0x43bb47098002 0x2ece0008bb28eef 0x1dca3bcc0010ef1)) (q (w 0x438347738002 0x1c76000871c8e0f 0xf220a5c0010295 0x453c43c98002) (w 0xda6000836894f3 0xbb26b0c0011ac1 0x468742ed8002 0x34be0008d2e9a1f))))) (q (q (q (q (w 0x3512003c001000d 0x43f04d458002 0x32de0008cb68fc3 0x26325c4c0011711) (w 0x4793498d8002 0x600088509ccb 0x338a428c4ef14f1 0x4644c44e738dce)) (q (w 0x2dfc59d4e83821e 0x346c2444eb187aa 0x1fde3bd87f69d93 0x1143864ed791d6) (w 0x68c08081c90396 0x1140e54edf8212 0x3b7c47540458392 0x132c24487710fea))) (q (q (w 0x187c2d985b71a36 0x1ebc40387a70e9e 0x1dc62b185a68997 0x29e23fac7090eed) (w 0x25da475c4fb05ce 0x201c21085b31702 0x1e9c3d784cb13c2 0x2ad475880fb07f2)) (q (w 0x132e1ea86e313a6 0x248a5c0c0fb150d 0x21e2758c99f040e 0x17fa76fc99b09f2) (w 0x203c2e785db08da 0x3b8e42a881d10a6 0x216a779c6550cd5 0xf542658d719ae2)))) (q (q (q (w 0x176425586368997 0x12ae10385cf155e 0x19aa785c19d037d 0x1c7a790c2ad0546) (w 0x1d6203ec07d0dfa 0x349a108c2110e12 0x1c2438187770e82 0x3c00a87f88e3f)) (q (w 0x12223acc9ad0032 0xebc6014d278e1a 0x10560ea84149807 0x2ac41a7867b0bf9) (w 0xf745c38b1c9e4f 0x154a79ec2370c9e 0x3d0e297869b02ae 0xcc2596c4bb1659))) (q (q (w 0xc41344f49840e 0x1a343694f4b84de 0x3d5623285509e9b 0xcb419780270421) (w 0x32d405880d68423 0x1c043974f578116 0x9fc14483bc8e5f 0x1104090853c9eb7)) (q (w 0x3d7e017847e9ebb 0x14ea7b0c4410a7a 0x5041a64f638256 0x81c12c4f658622) (w 0xcec7248dda9ecf 0x60a6edc1231c0e 0xfba7b4c18101d6 0x3dae147828b0686)))))) (q (q (q (q (q (w 0x3dac7b6ca7d12b1 0x2c72203c407137a 0x51c6934f6b8466 0x8cc5be4f6f8286) (w 0x3dc630286a696fb 0x3dd64de8f738dea 0x26d27bbc69717fd 0x149c7784f759eea)) (q (w 0x1a9a778c6971d36 0x91c1ac4f798c16 0xf5c14f87049ef7 0x2a5c1888f6b065a) (w 0x17643b18ab113ce 0x173c1038765101e 0xd64710835a9efb 0x126c6c78d629c43))) (q (q (w 0x3dfe4de8491092e 0x1a64638831d1ef5 0x2e5e5cb86a69ef7 0x1ec5204f818dea) (w 0x3e047998c1708a2 0x126c24b84910d4e 0x3dec4ac86f51efe 0xb6c495828b080e)) (q (w 0x286470744079eea 0x101e20389bc9483 0x392a7bdc1211c69 0x3c5c4de4f7f8e7a) (w 0x3e167be82529f07 0x81c7c189590466 0x3dd416d84071286 0xdcc12e44079256)))) (q (q (q (w 0x101e183840686e7 0x31ba7bac1e10b99 0x5042a34f838282 0x270473488ba9f0f) (w 0x3e2e0fe85ee9f13 0x3ca62f78f290bd9 0x150a7c6c5210f39 0x44c0bf4f8f8286)) (q (w 0x3b42134f91829e 0x50431440ed8076 0x3e4e72685468c53 0x3e563d88aff11b1) (w 0x5ec08c810f084d 0xc7460a4119839e 0x383e18e8e0e9f2f 0x3e665088b7f0695))) (q (q (w 0x18ac1c583891f11 0x3c3a315c37b0c4a 0x149c7234f898a4e 0x11a27cec58f1f37) (w 0x18ac1fb405b80b6 0xa6c14f85d89f3f 0x3e861638a788537 0x3e8e1be83870ef1)) (q (w 0x278450889d7138d 0x291652283f69f4b 0x256464886291345 0x26f44b682db14da) (w 0x6dc1e04fa7880e 0x9840c1833b0d9e 0xa1461b81231452 0x1a143538407051e))))) (q (q (q (q (w 0x27027d4c6a50d0e 0x1e9c5088e870dce 0x3ea44a1862b07ee 0xb6c536895907a2) (w 0x3ea6353840712da 0xce419e811b0781 0x3e9c7d488989f57 0x29b44ac4fa7937a)) (q (w 0x8cc1038f849f53 0x3eb604c84849f0b 0x11342288899132e 0x1a5c4d187170c52) (w 0xb6c35386a50cca 0xa14186840712da 0x24ac20382330516 0xc4c18a8a8e8c53))) (q (q (w 0x3e9c3148fa88e2f 0xe041c78a788c53 0x18a631489bc932f 0x384a7d4c64f0ee5) (w 0x51438a4e1388a2 0x344e689834a9f5f 0x275c315810d10b5 0x1ec47cf410d8a82)) (q (w 0x250c103810d0fde 0xd741e2830f063a 0x3a344ac82db06ae 0x436203896d08a2) (w 0x4bc2a38f950fdd 0x25b422882db021a 0x1a6430289b5080e 0x305c2288e8d12b2)))) (q (q (q (w 0x101c4b6892b0c52 0x18a43318a7a821b 0x18a4309810d1346 0x101e3438338821b) (w 0x26f2314c07b04b1 0x174751410d821a 0x27845588e129d47 0x3e5602e84649c27)) (q (w 0x97e086825f1f4d 0xa2c122866314d9 0x1a8c12f89bd021a 0xa2c12f82450d32) (w 0x1b8a086c9bd021a 0xf447268a07126e 0x132c46c425f8282 0xa2e6df896d0c56))) (q (q (w 0x14dc42c8571148d 0x48c4ac86851d0e 0x27044b68a6d0d4a 0x36fc3ba866b09da) (w 0x18ae3128627021a 0xa2e315828b1285 0x1a9c14586f31359 0x3cb4384875e8517)) (q (w 0x281c2fc8b088c57 0xf4412f8e4d1f26 0x25644d1825f8282 0x1aac35286990d2e) (w 0x1dd44e08dbf12da 0x302a145c28b1132 0x1a4c29b4f9f8ae6 0x112c29a4fa78676)))))))))) (q (q (q (q (q (w 0x13b403d8de09f63 0x305c309866d1256 0xa2c08686250c4e 0x1f145dc81809f67) (w 0x2264709812f03b6 0x146c7d982330e2a 0x1844228892b09da 0x189c60b86130cda)) (q (w 0x43431284970922 0x1a644ac828b0d3a 0x36b434b89a30b5a 0x1e43e688208a37) (w 0x146411988750bfe 0x19b4228892b09da 0x18943138c170c26 0x26b42e7828b021a))) (q (q (w 0x1a5c4ac89a30a36 0xa2c6d6869d0d32 0x43430289b4821b 0x19e42fd410d8516) (w 0x1fa440e851b938e 0x3bc2312cdb110aa 0xf1458446278b4e 0x167a34ec37b081e)) (q (w 0x1f3629a8539023a 0x21d614586131255 0x4344b68e8d1ed9 0x305c4d1845110ea) (w 0x250a495ca7b0516 0xa141bd838b175a 0x21d4125810d12da 0x1b9c4e0828b0c0a)))) (q (q (q (w 0x2db45ac49439256 0x1c0c10484310bb6 0x4d458785730faa 0x1ec4ee89f5027e) (w 0x6fa30dc9830c36 0x3c4401b83bf01e6 0x14f4702844b1e5e 0x15c42be88bb023a)) (q (w 0x126c248828f050a 0x186c44c86110496 0x193474689591286 0x270435584510c4a) (w 0x24ac37989ad0dce 0x305c30289b50b9e 0xa2c086896d10ea 0xa1608e817c81e7))) (q (q (w 0x250c0798c5111b1 0x25b42288e8d12b2 0x270460b8875021a 0x3ce145892b0dce) (w 0x1bcc07986271345 0x126c24b86111256 0xdc41ff40f38516 0xa2e5038936821b)) (q (w 0x504743828f940a 0x1fc0c0437187a2 0x3dac51b832c877f 0x81c19644918622) (w 0xffc5798258892f 0x186e02b84648937 0x349a313c0ff1711 0xc4c196487581fe))))) (q (q (q (q (w 0x22ee32686dc9133 0x1fd246cc0291a89 0x147c2a047f591f6 0x1c1c412492b88a2) (w 0x24de3848d60904b 0x250e10182e304b1 0x13cc23b84a90b71 0x19c380877e92b3)) (q (w 0x11da3bfc2eb00e2 0x8c4381496d80f6 0x148438142318ee6 0x4d409f870c9307) (w 0x1abc1c286c29347 0xdae189836a935b 0x1dda4dac42f08e1 0x26f24e0c3d30796))) (q (q (w 0x49c5ba40f381e6 0x2db628c866c937b 0x384a5bac6730bf9 0x281c48f4bad8466) (w 0x51c3814bb9828a 0x1bf4394810a982f 0xb0416385fc8217 0x2c74126832c8583)) (q (w 0x1ec43cc871907ee 0x1ca60e88284849b 0x15126a2c1470e19 0x133c6d8454588b2) (w 0x18c43614f6d8a82 0xeb43788cb29f67 0x3ede0ec88d49f6b 0x84e12a821304ad)))) (q (w 0x3ee61c3820b0669 0x1f7a7ddc38f1f65 0xeac6574fbd810e 0x1bc420c411b8236) (w 0x8bc53c4caf875a 0x74408d4fbf88ae 0x31760798c5c8237 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177427936563469212387987540404125700),(1,869295345141858454),(2,16711868585),(3,19949194611137382822494212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,515044718053547161499015979150),(33,7261835529137961282731621747032068),(34,1288063580369010695),(36,8412530502476195242009),(37,129659876868988179732037639),(45,117661570228375),(62,178283314408939000453610389508),(71,936859236700397701),(86,9887945740058838016004),(105,9076766473646994022553),(108,7674552683927042113669),(114,84627611602420354080899078),(118,7342691439533838475398),(121,235),(133,19948309149407446254534660),(134,436899745752383536),(140,492749102924242514252317917318),(141,68916889154720540321357977),(146,436889300727111688),(165,212945636025492529259076435972),(175,1153060607928795284),(199,139104933036225),(202,8080475631340185878675),(204,8043649699386536173714),(245,1153051262549622958),(246,139103322169492),(247,139101979811997),(248,1153052362330144817),(249,1153027618216845361),(263,10773132750418941878276),(264,51177306242105847302383458256748167174),(265,732948758531360015135107252228),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(276,1026919682631049348),(280,17613609726801645310645872814238875652),(285,10846928735012546469894),(290,100067236446375),(291,95668787273862),(292,100067236438150),(294,1072075721353374567144484126761),(295,13209309964186497302575),(302,1008912431551160473),(303,549486987657535513),(305,9076667379610442653865),(306,1153045214430617760),(315,391853301836226568),(317,391853302507364377),(318,23690330174),(322,87971467567254),(325,14131746239366994255894),(327,1724926490199908374),(333,1603336999258267693),(336,126034501461787381667758092),(339,633901773306272447823716139170),(352,196819158556719),(359,99517749076101),(374,32038895664264827462058000),(380,126041880375618785197236244),(397,14646976032994075500562),(419,13134644785966536564809),(420,170982447177759),(427,104465886920854),(431,2892057),(434,1396149423549374502),(435,107602515458931721138618404),(436,262462330902642123870004674578),(437,126035017979635242799374362),(440,562997786539647001),(441,905329640121639065),(442,1108009767241474203),(461,60477502111792),(467,9335106447525364908189),(471,8633945525139679756445),(479,720660063086321799),(481,1135011022027219100),(484,7748142939086975578280643652861996),(486,1396151622304153647),(493,2941239),(500,12886466742),(502,122609909424262),(515,135802303979684),(522,77378373754336014173970577),(525,80273342496835),(528,22951944259),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(538,1459208065542299652),(539,1459221259681832964),(540,1459221259950268420),(549,1026932878649892996),(557,12027664488512367419398),(561,999917328669024391),(562,113263121064070),(563,117661167575174),(564,117661570228358),(567,11363649242107861958661),(580,15053020595190753755202),(582,923326993851793540),(584,2287666511357753499684),(585,932334193106534532),(587,11363649245956354228265),(588,986377388634980484),(589,2398346971950914764808),(590,119860593524899),(597,110025384225213618787287081),(599,1855518784765788208),(600,126035128835749417312296977),(609,1067447680156934276),(613,436884902009806879),(616,626468995135826796303411855517),(618,15680227902597896912910),(621,77680605177702377904586888),(634,1603411766250586148),(635,1585320401323008017),(637,262470492148165809933201719312),(653,1612476690469675081),(657,1333088032106160135),(658,1801489334743490578),(664,1720563081526566934),(674,1540278906819624967),(680,122060220711062),(683,1013428127551529110),(688,15385134047211947704346),(722,15034212566),(724,1031423831812808851),(733,548888),(744,1868003),(746,14462598659849064669190),(747,1067478469435760772),(751,13134568224770857803817),(755,9445872513349582291125),(765,1612349146315546697),(781,113263121064079),(786,68726859423817),(787,3456759796463128546018536984818365511252484100),(788,10920801280799883427865),(789,7261345295513635002997107725484036),(794,1639370194458083372),(795,1639378441399271468),(804,1135037413527748780),(810,16040706222),(831,1927607717301207090),(846,477898053803727406075140784166),(858,262470492037476336092465086468),(861,138555311210682),(869,77682819070750989487849650),(894,1751936540138848260),(895,1396146123605008409),(896,1769950938648330244),(897,1787965337157812228),(898,108202587359051218980012073),(899,1751958533056086060),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(903,7748447747163028619411),(904,15385147558008749203476),(905,13023761644146005450769),(906,391853303446970390),(907,262463237560108839246212947972),(908,3547445),(909,227053513662502),(910,1769972931565568044),(911,26125523829298031266073451462563738204488008253444),(914,1153060607592603709),(915,3547409),(916,106113409425558),(917,109963310866579),(918,589330793883514454853947883652),(919,163424406791147737239764647940),(920,136354073288905),(921,1153060608666992819),(924,3449113),(926,3514649),(927,3547417),(929,1261030437329993745),(930,3318043),(931,3350811),(932,3416349),(933,3514653),(934,3547421),(935,3383583),(936,3514655),(937,3547423),(939,3252517),(940,1008926177124515936),(942,3252519),(944,3350823),(947,3449129),(948,3481897),(949,7932924198398115102855),(950,3547433),(951,8154348193072454975652),(952,123160269398222),(953,1783483730447679532),(954,16980582632),(955,1819512527466643500),(956,1842030525603495980),(957,14794766178158820032578),(959,12130544221903226470881691335905116169),(960,14942340130748496445506),(962,1265544484197122068),(963,3121461),(966,9445872504002324045969),(967,1337604827618181168),(969,3137847),(972,3547447),(973,15237560094622271291418),(974,1878068121400131634),(975,193520556793885),(978,136904097587350),(982,1139534415212748953),(984,3547457),(985,3252549),(987,3252551),(988,175926223011871),(989,3318085),(991,77380587620352029118341288),(992,562980192541466649),(993,3318109),(996,62870636594536924620898437),(997,3481929),(998,76170591758966841065111705),(1000,139104933036201),(1001,80273342496875),(1002,14610298737421724516418),(1003,756685010740740136),(1004,1026900988382969956),(1005,900800198816596040),(1006,864771401797632064),(1007,1134987379439861884),(1008,37480722140567033904218156),(1009,963850593599782998),(1010,227054990114838),(1012,3449175),(1014,23019364414),(1016,819735405523927094),(1017,684627416702812184),(1018,4237626170582651432904893260144566382616428548),(1019,12876304794493026664514),(1020,1008886589873487968),(1022,810728206269186100),(1027,3514721),(1028,657604719426961424),(1031,3416421),(1032,3449189),(1033,3481957),(1036,2941225),(1038,3449191),(1039,3481959),(1042,1643872141999194156),(1044,269902968788186869195566759980),(1046,140754468692168),(1047,196264503443464),(1048,36875853429412795251048468),(1049,77682671420237203461447816),(1050,38884340957047103400135936313234882695),(1051,107605761626495690282967060),(1052,26296534901074886576562205),(1053,12148039833),(1054,15385039458423552778281),(1055,9335065921724982919302),(1057,436896997980028950),(1058,1134992872366907445),(1063,3137893),(1064,17614238560735380151456110419145769004),(1073,116010624778388),(1074,51177427936563469212387987541813526534),(1075,756683907134595081),(1079,125908041670792),(1082,17614096554156082120614521895129235460),(1087,118210789040263),(1093,139104932896988),(1094,125909182521480),(1100,1387141674538803236),(1104,110513066672275),(1111,122060220211335),(1117,25636585551),(1120,1878054926790836274),(1127,80273342496798),(1132,20856405592772658254225414),(1135,8117382633035467374724),(1137,9482513769128321556613),(1139,77379812613877415105822880),(1141,144294679032498808326202026140991415001134),(1143,140754200338601),(1144,136354073264332),(1146,7268841412844082880644),(1147,76473192180267822683013265),(1149,14021128846212858257453),(1151,125357748822163),(1152,1396163716931960863),(1153,75264044851100023598153878),(1155,17181909161),(1156,125908511432852),(1158,1116993323170717828),(1159,9150490364358582894632),(1161,9334921796642577686697),(1167,11437373174605322534943),(1173,188022595969097),(1179,2150098845719447346883892655210500),(1185,10920927390935567114248),(1189,1491011),(1190,562997785868541983),(1196,12987985061900783788040),(1200,76170776109298042581254292),(1206,12101424440460393652249),(1210,99516809379987),(1212,1540278906819698713),(1214,1013420430365892744),(1216,59152694578462176571797440854736879652),(1217,14647106653327127003140),(1218,900818887359651892),(1220,136349240836228),(1222,56826646978078644729682147108987281412),(1227,2535563670948496279326200072478766),(1233,15089828501747556081668),(1238,1711436585125765173),(1242,12101519019901463371846),(1246,125908846616709),(1248,1819512527936544812),(1250,1441187618913443871),(1251,188022327492681),(1252,188022327492687),(1253,139104865722396),(1254,76473782579684604398510133),(1255,436899743067701256),(1256,1107989974220185750),(1257,25636610110),(1258,210015109963807),(1259,25636266046),(1260,136904567234743),(1261,154487222747158),(1262,391851652166107144),(1263,869294245831483545),(1264,3383639),(1265,2810185),(1266,391853304319229960),(1267,3383607),(1268,247718872306884616),(1269,2287643992258225815572),(1270,3416445),(1271,209463475404880),(1272,4612235516962065317968),(1273,563017030879158364),(1274,563017030409396301),(1275,824258248953725061),(1276,810733703222796349),(1277,102265387180181),(1278,66498963579883003948712076),(1279,3210062245343631933448),(1280,154487222845462),(1281,194067963502614),(1282,188570405363734),(1283,188022327238678),(1284,16846127252),(1285,1153060608667254932),(1286,1396149973036736534),(1287,11437373172956055117855),(1288,3383679),(1289,563017030878871612),(1290,68725651259452),(1291,115462211010693),(1292,115462211281029),(1293,138002199650437),(1294,11363464594523139842073),(1295,11363568183911840456729),(1296,1540278906014392345),(1297,1157562001754161216),(1298,1153060609405583580),(1299,196819964174406),(1300,120960373399705),(1301,209461327659056),(1302,194069641347094),(1303,67077592064092),(1304,25703489616),(1305,64987179143083960426365063),(1306,2941271),(1307,2548021),(1308,140754200109225),(1309,226505905635408),(1310,8707894651363880632489),(1311,436899747228958790),(1312,68916520255867863820468377),(1313,21542740048),(1314,1391648023146627120),(1315,235851754471504),(1316,37782510945678762946322449),(1317,115465403821309382422569039),(1318,138003474841748),(1319,2924825),(1320,123709152665801),(1321,210014908719159),(1322,3137857),(1323,1153045214564942031),(1324,17181909193),(1325,1044961021792952484),(1326,84122639171612),(1327,135802303979668),(1328,8633945523490613698722),(1329,112713432014996),(1330,1153027620096778400),(1331,228700096462856),(1332,1153045214430568608),(1333,756688860037414952),(1334,16712007863),(1335,136902688039081),(1336,136349710721076),(1337,1153060608197492924),(1338,163279154626568),(1339,1134991228737126452),(1340,262470492037476332793191841836),(1341,17181909207),(1342,17181909175),(1343,12617949331),(1344,136905708085417),(1345,7933005284632488460420),(1346,9445872513898734166197),(1347,14765711508),(1348,3137879),(1349,1603336997244919844),(1350,140754468380829),(1351,262463237744544753136515039236),(1352,139102315061396),(1353,11806208975238779445265),(1354,1053947328648847525),(1355,3416373),(1356,1153060606586618013),(1357,180871340670984),(1358,112713432014995),(1359,1396151622304178214),(1360,963817602948472855),(1361,855784546259771542),(1362,68723839205407),(1363,169878909059120),(1364,7895931627206777421888),(1365,1044941227764777096),(1366,127554691555464),(1367,1603336997244936233),(1368,3383655),(1369,2941285),(1370,25636331582),(1371,116010759012502),(1372,196269402800166),(1373,9445872500154973159629),(1374,16040648878),(1375,77379886544987041975279776),(1376,9445872504002324045993),(1377,1153060609405452476),(1378,1720563079982858262),(1379,869294244422164616),(1380,689133764974657566),(1381,968374537145335958),(1382,968374536138596406),(1383,905329639316308104),(1384,9445872482559699689625),(1385,292766964819312678),(1386,1860016886029533206),(1387,37783433305389451108917273),(1388,1607853794636169276),(1389,37783433282875301464260644),(1390,37783433282875301464145940),(1391,1711436584387518493),(1392,7895855029177391915049),(1393,1711489362825265212),(1394,135254830145686),(1395,1396151622304153638),(1396,226503757905980),(1397,563000535318773820),(1398,2531625),(1399,16712122597),(1400,905311496569036933),(1401,2629929),(1402,1044961022799585444),(1403,14942159953224739758086),(1404,2398324456702160977949),(1405,950367834143244420),(1406,210562315862086),(1407,175926222913567),(1408,3449161),(1409,436893149219553288),(1410,3579082725450735730696),(1411,436893149219569672),(1412,549473243091058726),(1413,9335106447525834768546),(1414,1711498158918287420),(1415,563017030140919868),(1416,1855551774141546556),(1417,1387141674270367780),(1418,1603349094557589540),(1419,100617461989524),(1420,9335097462319832735940),(1421,175926222970928),(1422,1396149973036736550),(1423,13134536697924198768681),(1424,67076719607870),(1425,549492486222389279),(1426,8634058124478226407589),(1427,3514711),(1428,2810167),(1429,10920927384338698674214),(1430,1153060606586691772),(1431,208915598639164),(1432,562980193346830367),(1433,77379886400858107520745629),(1434,436899745752399932),(1435,4612235510912603635741),(1436,2398355985748044693540),(1437,2398355985748044693524),(1438,633901471222454571343560704204),(1439,170979897163798),(1440,4612235516959917588540),(1441,4612235516959917514800),(1442,562985691240636454),(1443,26297162157928486757777430),(1444,391851652568784904),(1445,1139547607808778304),(1446,105011749855324),(1447,2695465),(1448,995377437774913544),(1449,1153027620096827559),(1450,633901471222454571343560442028),(1451,1261030437330010129),(1452,12101392913613734617113),(1453,1071984268623085677),(1454,14020088513049064480837),(1455,60479716704294),(1456,103366375415972),(1457,1950092727203282982),(1458,8633945525140149616802),(1459,8633927506343123763357),(1460,4612172457769041362992),(1461,2531609),(1462,9445804952208077619345),(1463,3726548577903312142344),(1464,103366375415941),(1465,99517749108884),(1466,196820836663334),(1467,227053513662486),(1468,495451488509157417),(1469,154487894016080),(1470,11437260579116140453913),(1471,25636094003),(1472,14765711381),(1473,2287643984011888607240),(1474,228702781145136),(1475,170982246301758),(1476,421967748591690496340042742049644080152580),(1477,1139547059999424718),(1478,819702964561322007),(1479,1955580071587468181512),(1480,1261048029516038149),(1481,1396146124611698710),(1482,153940822007830),(1483,1153058405952585881),(1484,14093623317),(1485,1044961022799282309),(1486,1261055726500126728),(1487,15643230826159879274527),(1488,1261048030589820950),(1489,563000535318757431),(1490,1261037034399662085),(1491,10920927384338228887560),(1492,1711436584052031539),(1493,15790975927630359339028),(1494,1860034479759220777),(1495,89464237222577360865640473),(1496,1126035161940942995),(1497,47522050972915565068371924547673440273),(1498,9335174028461703037104),(1499,139098758217875),(1500,12618969110134936494111),(1501,563017030140600349),(1502,1711489362825265260),(1503,562980193548156959),(1504,905316444572688532),(1505,7084252354570109820981),(1506,76169411045732989051043988),(1507,26296424243129542303277076),(1508,2398355982998929981462),(1509,14764515349),(1510,1008859098927800343),(1511,14430011540),(1512,1441220604597764125),(1513,3137895),(1514,210014908719135),(1515,1153060609606516909),(1516,2398324448454548594696),(1517,163279154610184),(1518,10920801280799883444249),(1519,1720571877619449918),(1520,117658684162199),(1521,188022327418902),(1522,1860047125082587158),(1523,633896029395861152452834492561),(1524,1261089810957910024),(1525,2150128559605231334346751075393563),(1526,136905708339425),(1527,12886466733),(1528,117657945956485),(1529,136904298913985),(1530,118210789040275),(1531,135254360244374),(1532,1117010917370028164),(1533,136904298733751),(1534,1950072384023330824),(1535,136905708314825),(1536,1026924081684324520),(1537,633896030576466281221154160797),(1538,136904768757953),(1539,1107994922022486151),(1540,1612482187222589519),(1541,4095582550115855319084),(1542,196818151981094),(1543,7785350250207089180806),(1544,815249399827603589),(1545,633896029395829624506663829661),(1546,99517749035161),(1547,119989097627488584571437060),(1548,391853303446970393),(1549,1153060609605869629),(1550,549499634255970366),(1551,1153045214095073440),(1552,47522050948155554692703369871835144196),(1553,1107986125592780823),(1554,87971199107205),(1555,115458654150789),(1556,135800424702085),(1557,103366241173657),(1558,9445602264932722991264),(1559,138001327235220),(1560,77379886400860857709117600),(1561,633896029395852146353091379345),(1562,1153060608667295932),(1563,1121523862712123545),(1564,1153060609606852796),(1565,77380587377131808972079252),(1566,115461875736729),(1567,124806717800596),(1568,118210654806169),(1569,3166850113202627131669033295454382120826470417),(1570,1013430327111630998),(1571,9445795929613512597664),(1572,77379886400858108795830432),(1573,77380329122715877623849120),(1574,1153027619627049120),(1575,1153058406689931318),(1576,563000535318757407),(1577,9298023808193663434908),(1578,1031423832416747653),(1579,1108016912255041711),(1580,1107986125795221654),(1581,16846127300),(1582,76473819180408546650243222),(1583,196819964174374),(1584,117659959222405),(1585,9482639885309171630216),(1586,1724914395572043824),(1587,1612344197774909478),(1588,4501397412237050896406),(1589,4612077876679308206102),(1590,9076662876011016405140),(1591,1860034478551121942),(1592,1121500773102297223),(1593,9445746396615218036881),(1594,139103322128532),(1595,9335106449725394895010),(1596,1544778657552711688),(1597,562985691576139807),(1598,210015110414398),(1599,210015110045727),(1600,9297978754048064987190),(1601,1135007169977704471),(1602,77380587570812985120686244),(1603,963869838073323654),(1604,125355601207437),(1605,1540278906014343187),(1606,140754200363223),(1607,140754200363191),(1608,16712007895),(1609,16711950537),(1610,1540278906215718937),(1611,26296534923593984560586772),(1612,1391671665264181284),(1613,1153060608666992797),(1614,136343133036567),(1615,12101519016052702380037),(1616,9445602261084499468448),(1617,1540278906215669779),(1618,120960373129285),(1619,1445681871416770596),(1620,106115154485405),(1621,7047444454062500708488),(1622,103366241173637),(1623,9335065917328211706016),(1624,15385147566807594008612),(1625,77380587534779238151790760),(1626,8633945523490613641361),(1627,14647012062339038109700),(1628,1130538760830238870),(1629,1261023840260128773),(1630,1612349146516611113),(1631,14429167637),(1632,68725987049534),(1633,887303695062114436),(1634,1396149973036482579),(1635,1396149973036507155),(1636,1153060607593251003),(1637,1333095729023189000),(1638,120960373399709),(1639,139102315258013),(1640,633901773896631307477961785506),(1641,1612342547366469673),(1642,7674777890300112208007),(1643,16643514423),(1644,23624130657),(1645,139102315454665),(1646,16643530815),(1647,1116961433574932545),(1648,120960373399685),(1649,140754199961769),(1650,28455157870),(1651,11437229051169969717255),(1652,62871559003799854209179781),(1653,210014908669983),(1654,30528992813381748808515604),(1655,11437260579116945760281),(1656,1724912744223948822),(1657,208924121587772),(1658,1116922946909315080),(1659,120960708944029),(1660,1711436584052072507),(1661,28790497372),(1662,74357129229057802105979026),(1663,210014908588079),(1664,25635987503),(1665,9187509969790390550692),(1666,66498852615649448935235592),(1667,1116992765897678856),(1668,37480722203628425615786028),(1669,37480722203628425615786033),(1670,1049450876786745509),(1671,2804229396311583113222),(1672,195720251220004),(1673,13209264911147591983142),(1674,193528475688981),(1675,11437229051170506792998),(1676,1878068121601458226),(1677,23623114829),(1678,227065795158071),(1679,196819158228999),(1680,1612349146516873289),(1681,1139516820879220884),(1682,195720318328900),(1683,262470492037476332790507159556),(1684,1153060607593193645),(1685,980480551227314684194674253890),(1686,1139516820879220900),(1687,168797668150216573936684183442075429158916),(1688,3129451),(1689,68725987049532),(1690,1288056434617212950),(1691,5801467372029653294544076086099986),(1692,196819359555591),(1693,120960709066900),(1694,12101424440460527869977),(1695,1720568579890094159),(1696,1540278906819649555),(1697,175930249584699),(1698,123615875086332472095555588),(1699,108312969494662),(1700,9335119979764321132676),(1701,10920657160112907026437),(1702,10920927381589449711621),(1703,9297974246605583335548),(1704,1771072098453726330888),(1705,1720568578346590287),(1706,990910128676315293),(1707,25637150842),(1708,11437229051169768464409),(1709,9298167939327006572692),(1710,579421832775745762476176982148),(1711,436899743067717640),(1712,14905446628855839596585),(1713,981902380337037398),(1714,9445602263833748308143),(1715,238052656554043),(1716,21542944830),(1717,1026936177184374916),(1718,9150584977888808198276),(1719,968389382095954055),(1720,210560839303228),(1721,67074571878460),(1722,549474892828336157),(1723,8296213653172345526844703732006918),(1724,1153027619290603581),(1725,123708548587677),(1726,1153060608197230779),(1727,1540278906820042774),(1728,20871757886),(1729,70730573144653599589597332),(1730,16980582615),(1731,27716984894),(1732,193522435891229),(1733,1053948428160475298),(1734,12617949347),(1735,16711868609),(1736,9445602263833278390417),(1737,18858385488),(1738,436893145997934600),(1739,99515802632220),(1740,869294244891959444),(1741,1153027620096704657),(1742,2398355985748178911254),(1743,118210990350469),(1744,1044945627757289607),(1745,60477501997087),(1746,2398355982998930006038),(1747,115461875736723),(1748,16712122569),(1749,16711868617),(1750,16712122561),(1751,193528073035868),(1752,25636610158),(1753,1441187618913361937),(1754,8633891475896837357725),(1755,30528587007531224846876694),(1756,14020088513050138124341),(1757,131405062922374),(1758,138555311210687),(1759,16712007873),(1760,16711753921),(1761,193520556646417),(1762,104465885880343),(1763,87971198992517),(1764,139104933036257),(1765,8154397739816322244744),(1766,905323041642455173),(1767,1157548812446998676),(1768,1139548160517742812),(1769,139104932864183),(1770,139103322013844),(1771,1153060609606852828),(1772,9335106449724992143520),(1773,103366241026201),(1774,815239503753060485),(1775,968374535937269908),(1776,436896997980053512),(1777,9076622340863711936647),(1778,188024743452694),(1779,436899747228958742),(1780,1139536614907412668),(1781,68725986730013),(1782,855784546259615879),(1783,563003283896442909),(1784,563003285909954620),(1785,815239503753126021),(1786,16980582646),(1787,968374535467376775),(1788,63778253305456582278062212),(1789,436896997980053526),(1790,122608969900166),(1791,9076766473647127969926),(1792,968361891083649159),(1793,995348849801969686),(1794,1049447026616762533),(1795,87971199090823),(1796,1396163716931960851),(1797,553996086655246358),(1798,4612122918174616682518),(1799,8412539555860442194052),(1800,8412530547011919970436),(1801,227054990204966),(1802,6493974569610265034833),(1803,3579060207452061687830),(1804,140754200477925),(1805,5903665252851260727429),(1806,139104933036261),(1807,1153052362329686097),(1808,9076653868811560534184),(1809,77380587570808584925880382),(1810,139104932782273),(1811,9445800446957035438268),(1812,495449840919560214),(1813,680099074909216806),(1814,188572821405734),(1815,16711950519),(1816,14765670469),(1817,14765711556),(1818,1013416029299310728),(1819,125908847050953),(1820,70729281750959153810415793),(1821,9445795942809799827632),(1822,139104932921559),(1823,195720318328868),(1824,436899747497435158),(1825,563003285842878486),(1826,12617964804669589348377),(1827,14765670533),(1828,887312492832915590),(1829,1261037034668236822),(1830,188570606690326),(1831,9335178538107838931125),(1832,1153045214564942025),(1833,120959769223301),(1834,1153051262549876912),(1835,1711436584052072477),(1836,1603336997177827369),(1837,70126147164355531113824388),(1838,9445872506202152771741),(1839,905316444102901908),(1840,120960708747417),(1841,9445872513898734166173),(1842,262470492037476332793527459884),(1843,125908175888532),(1844,1139548160517439645),(1845,9445746397715132317841),(1846,2924853),(1847,16577495188),(1848,1108003719927685270),(1849,139104932520105),(1850,3579082717203190243353),(1851,139102650605716),(1852,1873523836016951304),(1853,14094540948),(1854,887297097791078533),(1855,1720563079982800927),(1856,1878056574447427625),(1857,1116979029519540358),(1858,1441187619047546897),(1859,210015110045751),(1860,210563859497030),(1861,16712122593),(1862,391851654850732073),(1863,1396146124611641369),(1864,123708817047700),(1865,135254830145734),(1866,1108007568553951367),(1867,122608030015634),(1868,1441187618577842207),(1869,136904097587335),(1870,2287643990609361059862),(1871,136904768757975),(1872,1139538264443338916),(1873,1108003719927357575),(1874,1139541011276013700),(1875,1261048029516054545),(1876,16980582601),(1877,11363464595622852796441),(1878,1387141674270367764),(1879,1387190602873348146),(1880,8412679160296561352741),(1881,139102650998985),(1882,139102315061401),(1883,139102650605721),(1884,1044948926493917320),(1885,1153060607593439420),(1886,138003609215111),(1887,125908846977172),(1888,1031445274437263513),(1889,116009349464196),(1890,968373436022988947),(1891,14765162643),(1892,123323420585954960200024130),(1893,125907571515539),(1894,9335178524913699397813),(1895,1400686560898859058),(1896,1153060608667254995),(1897,140754468610253),(1898,9445746397715199697049),(1899,2515281262251981717995589676318748),(1900,1396151622304178198),(1901,11437373174605322559513),(1902,1108007568822427783),(1903,9298059812248247607377),(1904,136905708282025),(1905,14130660868559001141284),(1906,1544778657552711748),(1907,60479649742910),(1908,68916188124400893555818644),(1909,1044961021591625926),(1910,125908511482057),(1911,1117020815994978345),(1912,1121518367436030152),(1913,8707908152267493474478),(1914,120960708944025),(1915,125908847091913),(1916,9076622340864584368191),(1917,1108007568822427798),(1918,84122706968709),(1919,122060220588185),(1920,1062977070777917636),(1921,70126147096801536703266948),(1922,1044958822098567304),(1923,238048629981232),(1924,139104933036264),(1925,544759510679549845812714553484),(1926,16712122537),(1927,139103322128580),(1928,108312164221061),(1929,123160269275341),(1930,16711606441),(1931,16711688375),(1932,16711983287),(1933,1139516820879220889),(1934,16980582583),(1935,1441220604597878837),(1936,1071984268623061157),(1937,136904567349431),(1938,8818588620008420090052),(1939,15238406781245405315094),(1940,71335183677961894102401192),(1941,71335183677961894706446504),(1942,108209707982415902366040070),(1943,100617461989533),(1944,1139540462862344349),(1945,981897982155882520),(1946,99516138307731),(1947,8634089656273023344775),(1948,1860034479021023257),(1949,633901773896631326170330546338),(1950,67073900716079),(1951,135802840621203),(1952,815249400700018821),(1953,122060220588179),(1954,9187343340453273714836),(1955,16711950551),(1956,11363649242107862130708),(1957,1044931881915957381),(1958,1153060608667254963),(1959,454911396019486742),(1960,16711753911),(1961,139104932602039),(1962,8191322755910046236806),(1963,38883833842328280688153713251624009861),(1964,563017030140698653),(1965,864795044384989340),(1966,120959769190533),(1967,7674750867053080649861),(1968,990906280721301637),(1969,990907379897245829),(1970,11437373172956055117849),(1971,10920927384338698674184),(1972,87971199082632),(1973,1396149973036736553),(1974,14094852772111974023247),(1975,2150158273491163044391432973639684),(1976,17181909221),(1977,16711983297),(1978,9445746396615688069265),(1979,136904567349449),(1980,140754200338633),(1981,1013416029299212421),(1982,1337624618357661737),(1983,1932073379146440726),(1984,1121502422235414681),(1985,1860034478551121945),(1986,454893802491346985),(1987,1540278906014588953),(1988,139103322169540),(1989,1062977070778040357),(1990,15385134050510213890067),(1991,1540278906819895315),(1992,118207768846472),(1993,391851654850732054),(1994,113263121064103),(1995,100617461989529),(1996,1860157074567520294),(1997,14765711493),(1998,139103322169477),(1999,309518561091926601535249137708),(2000,2251609936497372893390938420232236),(2001,15089914069593136472110),(2002,227054990204990),(2003,120958897004692),(2004,1783486482448072748),(2005,623979815102177205570130706585),(2006,8560226109437932413073),(2007,391853303446970399),(2008,8412706204991989809284),(2009,14020088513049668321325),(2010,76472970819353782246613160),(2011,869283249305419806),(2012,11363649248705133256724),(2013,14020088513049668362285),(2014,76169742915970285777748092),(2015,17614096576439003012277372519050453031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676426,get4 s2676426 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676426 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a043548d5706b5 0xf9c0fb82909f83 0x3cc1ad835d07ca 0x352e00f8d4a9f87) (w 0xcd2657c1df195d 0x33aa7e2c1ff070e 0xa6412c4ceb8d66 0x1acc1b186e09f8f)) (q (w 0x3f2e0e98a689f93 0x3f3645483b31291 0x3f3e31c86070be9 0x3f2a44cc3851131) (w 0x7dc1ac4fcb8b2a 0x8cc3004fd183f2 0x3f4e0a887de8c03 0x33127eac6890bd9))) (q (q (w 0x3cc1484cc58286 0x20d607988348523 0x2d5255fc0f3157d 0x3cc1d34b5581e6) (w 0x2d9e0798b66874f 0xeba5b2c0f316c9 0x3cc59e43af81e6 0x304e0798c12967b)) (q (w 0x2a52624c0f31891 0x3cc6184a9581e6 0x31de0798c769863 0x2f9a585c0f31615) (w 0x3cc0074be781e6 0x30ce0798c32801f 0x32d2153c0f3054d 0x3cc00a4cb581e6)))) (q (q (q (w 0x660798018802b 0x360a668c0f319a1 0x3cc6da4d8381e6 0x362e0798d8a9b6b) (w 0x2cca6ecc0f31bb1 0x3cc6ae4b3381e6 0x23de07988f69abb 0x3cea71cc0f31c71)) (q (w 0x3cc5304f3b81e6 0x3cde0798f3694c3 0x2c92268c0f309a1 0x3cc6014b2581e6) (w 0x3ce0798f569807 0x1ff27abc6f91891 0x643f84fd7801e 0x643ef4fd9801e))) (q (q (w 0x6400a8fd69fb7 0x86431e85f49faf 0x239c5b24fdd8c12 0x643eb48e7843a) (w 0xeb45324fdf801e 0x104c1f28a609fc3 0x29846504fe38832 0x32867f183a118ee)) (q (w 0x1b227f2cd1f1e59 0x19dc19646c98716 0x3c00a8fda9fcf 0x84414a83f69fb7) (w 0xe1c3bb4211865a 0xe444524fe986fa 0x3f9e7f386c49fd7 0x3fb60fc81f50679))))) (q (q (q (q (w 0x21827f7c5cf0bb5 0x38ea7f8c89f039e 0x18541374e3b8c2a 0x2f841ae4ff38612) (w 0xbf41484be183ee 0x4ec7254ff585e2 0x77c0e988aa9fef 0x3fee10e8b609ff3)) (q (w 0x6a7fec5cf1e59 0x3ffe0078019002a 0x19ba2b0c6ad0ac1 0x2572800c5130c2a) (w 0x31dc2084fd39fa6 0xe1c105832ca007 0x3f7e00a8fdea00b 0xa427ecc0151fb1))) (q (q (w 0x1bc47f0500787ca 0x185479290009fc3 0x34b448a5009860e 0x30bc542500b83ea) (w 0xf9c8034c2f875a 0x8fc0428266a00f 0x9bc3048228a01b 0xa74196500f84ce)) (q (w 0x404e37c8b32a023 0x3f5280accff07ed 0x8a41344fd58c72 0xbbc1d750179e96) (w 0x31b27f1cfe31826 0x406618e8b731f86 0x2f1280dc13b18d5 0x31fa80ec33b1616)))) (q (q (q (w 0x26c7f9501f95fa 0x140c28788f09fe7 0x38b67168e448a1f 0x3916178823f04dd) (w 0x1732810c14102d5 0x194c33650238a32 0x409e3768dd6a04b 0x1522247c48f0b55)) (q (w 0x7542075029889a 0x40b637986a6a057 0x2143ef502f8c26 0x28d469050318122) (w 0x40ce3098774946b 0x87419e86871dc1 0x317e1ed8c5e9dc3 0xd0418f82150521))) (q (q (w 0x1a8281acb670676 0x393e3758e4f0d02 0x2c9c40f885917bd 0x115c32685410fd6) (w 0x3f8e0ec8fe297bf 0x40de31d843d0be9 0x11a280ac3d32029 0x40e6241848709ae)) (q (w 0x122281dc4571c51 0x114c693503d9346 0x410634185f0a07f 0x271a821cb6b02d5) (w 0x301c2134a35946a 0x411630686a4980f 0x105a412c8250c69 0x14342e6504785a6)))))) (q (q (q (q (q (w 0x412e3068c8ea093 0x41360fa81f704d1 0x413e22c84571a4d 0x214a828c02108e5) (w 0xb841cd48c19182 0x16142c988f0a0a7 0x190480384108b27 0x4ec0b55055860e)) (q (w 0x41661d386d6a0af 0xa9a82dcab10085 0x18144aa505d8596 0x20343b6905aa0bf) (w 0x173c10385d9102e 0xeb43df505b8622 0x2d4c71047bf8dd6 0x1c9441b506186b2))) (q (q (w 0x182c34f5063866a 0x24f46498938a0cb 0x41a65a58932a0cf 0x2622835c14511b5) (w 0x8842f8506d810e 0x13e42d8506f8886 0x2c9427f8670a0e3 0x17b435b8d8b087a)) (q (w 0x30e46be86890bde 0x2745564b258c72 0x1aa45844aad91f2 0x6ac0558c42a0e7) (w 0x41d609d88da8157 0x401a592c6071649 0x13c05049139226 0x2e360a08b8ca0ef)))) (q (q (q (w 0xcd280bc23d202d 0x35f46c5507996d6 0x2c6621e8b18a0f7 0x41b283ec6410521) (w 0x2dfc198506d8126 0x42064098e3ea0ff 0x2dfa841c6530ccd 0x421e1fc908594aa)) (q (w 0x30e2844c3d115a6 0x18e434086831e56 0x1b62795c6050dce 0x302a2c5c6b70b16) (w 0x422e37086dd0796 0x3a326abca111aad 0x3264196508d88a2 0x344264cc37b0c5a))) (q (q (w 0x1b4a847cd31109e 0x3ca22cec6450b3a 0x150a794c6d30d12 0x1940b74b299652) (w 0x424e03d8d94a123 0xef284ac1d30b99 0x290c57f43bd86da 0x425e0ff832c9487)) (q (w 0x95a842d0851675 0xdc661509980d2 0x372634b8dc89987 0x3f2a81bc607206d) (w 0xa643f04fcb8dda 0x38e62008e388fc3 0x1cba4bcc51f12f1 0x7e45f0472f8b76))))) (q (q (q (q (w 0x404e0ec901297c3 0x3ca81acfed2069 0x107c82740f3801a 0x41563779054a09f) (w 0x40727e0c68d1f81 0x81c0214fed9fda 0x107e20f8fbe8087 0xee4094859b1f4d)) (q (w 0x391c52c844a9f4f 0x14d425e86a70bca 0x1a042c786d30d0a 0x3ca2f2c6e90d46) (w 0x184478440f383b6 0x40760e781829f7f 0x2d7c42d867b16c5 0x426e1158e1296c7))) (q (q (w 0x1b5c36d86b920f9 0x19ba1d3c3a720fb 0x1e2284ec4ff0ca6 0x28dc7b55081a102) (w 0x2ac43b48042a13f 0x1a043468360a143 0x42960438484a147 0x18da2ffc3db0bfd)) (q (w 0x2b5439a46379056 0x284454b907e95ab 0x60a83fc7a70f52 0x42141fc50a79b96) (w 0x38b433d8b46a10b 0x279c7cc4e2d8282 0x42a61d28c009f33 0x2ca60a28b291201)))) (q (q (q (w 0x31a2855c79306a1 0x207c6894c698276 0x344e3f787eb0f32 0xf443278d810799) (w 0x1a0c348835a879b 0x42b61e286e29b03 0x33265858cc90521 0x5400c800f0855)) (q (w 0x415c09d8a00a15f 0x42ce66e9084a163 0x256485ac37d0fc1 0x1f2c4058335106e) (w 0x1cfc16e8a97101e 0x5c46a887370e76 0x266241bc07b040e 0x81c5c750b78d3e))) (q (q (w 0x203c8314b8f80f6 0x236a831c207152e 0x42e6831873720ae 0xff2500ca0102d5) (w 0x410c198507fa0fe 0x3f12821c315026a 0xf4c4e08fe9154e 0x194821907f0e12)) (q (w 0x4d45004aa780de 0x276c0b54a018a42 0xcd4106800093b7 0x270484240019f72) (w 0xbe654b82f8a0ff 0x42da85dc9c107f1 0x23c285bc9910dd2 0x4545db50bd8a52))))))) (q (q (q (q (q (q (w 0xc4c15c87e0976f 0x202c1988ba712b2 0x2a5c17c87690f96 0x354439b873b0e7e) (w 0x2566103807b02e2 0x24f285fd06314cd 0x5aa860c9311ba6 0x430e09d85b706be)) (q (w 0x14f272ec59b1cb9 0x11245cd90c58072 0x228e2cd88a2a18f 0x43260fc81f706b9) (w 0x21f2525ca4b0b6d 0x133c7d050cb8f72 0x2bc09381c0899f 0x433626c80de9f43))) (q (q (w 0x4176209905d0831 0x8a2867cde517a9 0x3d2e1348f4b055a 0xa425c5c5871715) (w 0x336c47850d18596 0x4212869c68b0d6e 0x415433850d587aa 0x165c7ff50d7860e)) (q (w 0x1dda7ffc59b0b0e 0x1dda86cc37f071a 0x2a2a1c1c3830726 0x2a2e106846f0862) (w 0x176a86dc4b30895 0x1a2c6e850dd8046 0xcba66dc63f19b6 0x398c09650df8626)))) (q (q (q (w 0x38dc29e868b0a56 0x438621f86f10b1e 0x2622871c1150ff9 0xa541ff50e5822a) (w 0x1b82873c387066a 0x4162874c79910b6 0x122c24750598b36 0x43ae08288bc891f)) (q (w 0x127400a80190849 0x40fa876c449088a 0x11de23b8475085e 0x40fe033845313b9) (w 0x43be4f08a11219d 0x43c6277892b1319 0x424282ec1d920b9 0x4fc81f5091827e))) (q (q (w 0x433e86788daa07f 0x43ce3cc885b1589 0x41761d986f120b9 0xf4476c8e4d21e5) (w 0xfe41e58d609db3 0x364c0b750f387fe 0x43d628f85429b27 0x3e3a085c5bb0215)) (q (w 0x1e7c6954f8f8a42 0x2c72695cd1b0b6e 0x27f287bc3dd045a 0x216c73f50f9806e) (w 0x339e0a38ce69cff 0x127421484251e1d 0x143400a800f0032 0x29a42e68265105a))))) (q (q (q (q (w 0x329287dc6ed0b1e 0x3296831883d01f6 0x2f2e41e8bcb0669 0x43f608081090e11) (w 0xcd287fc44b1e1d 0xfc4324aed95da 0xe0e87e838290cb 0x125a522ca45092d)) (q (w 0x2a5c7a450fd8622 0x68674e87910342 0xdec1c489cb0dad 0x10641668c769397) (w 0x1647615101882e 0x2e2a761c17f0a6e 0x3b0c1249103a13a 0x24440bf8c6100b2))) (q (q (w 0xfbc141822880b3 0xdec11f8b250822 0x44c09080ab1312 0x304061805901f6) (w 0x1e5c3a48751039a 0xf7c0a283530f22 0xca429f895b0622 0x8ac46d82711376)) (q (w 0x76c43b8ad1117a 0x27430a826f2202 0x1cc202cc911060e 0x415486b86d50d6e) (w 0x9bc02c823d18ee 0x24b430a8307013a 0x25bc488889b0b76 0x2c941d88f2880b3)))) (q (q (q (w 0x362c63b91030c72 0x181c4888b250742 0x3b0e08985368e93 0x24344888989181e) (w 0x31dc2018dec981f 0x1a043468fc29bdb 0x37b436d86d70c82 0x37647ae890d181e)) (q (w 0x102c8124c0f9222 0x401a794cc770da2 0x435e20886710c82 0x440a6824706ad) (w 0x1ae419183790332 0x376417a8d8b080a 0x18b44078e3e8333 0x286413f8224880b))) (q (q (w 0x42a4346869319a2 0xeb459283410676 0x1a1c520510384ba 0x3c047334a418d0a) (w 0x3c0631c843f0c0e 0x161c882c5290a69 0x44261198c6ea20f 0xc441198ad502d5)) (q (w 0x424021510b8282 0x2a5c3b4881f1e92 0x443618887910f2a 0x42c439b8a97143d) (w 0x19b2858c1051fee 0x2dac756510f89b2 0x387c2d8511182d6 0x28b270fc5710da2)))))) (q (q (q (q (q (w 0x194c4cc8e1f08a2 0x1662b88b8b00b2 0x26da567c09d159d 0xc1c20851138e92) (w 0x4143c2816aa22b 0x27fa3c2c3110282 0x3fcc807899900c2 0x226c0f28bf1020a)) (q (w 0x4bc45e83290a7e 0x99c01e853c93ff 0x5d40b9890d00b2 0x2a8c09789ff02c6) (w 0x16b41258ca1047a 0xec48038c7707e2 0xecc48883a11b16 0x2784503832e80b3))) (q (q (w 0x27fe39b8735152e 0x445e0828ff39c96 0x446e44d91198276 0x1ffc16c909b1331) (w 0x3ca470f84dd09fe 0x362c63b8b8b0ca6 0x151a88ec9110742 0x1f143f58e131b8a)) (q (w 0x1e427c84750f96 0x4474607899908a2 0x446c6ec81db10ee 0x22f48038059125a) (w 0x24441bd83b30762 0x2074690405991b6 0x1b944cc89b710aa 0x2b0432586150c12)))) (q (q (q (w 0x308c2a34ac18cda 0x1ffc22889e11c26 0x13b427f85b11332 0x1aa41e290071582) (w 0x15c45c586810d1a 0x415436d86d50822 0x444a560c911060e 0x325450389991e92)) (q (w 0x1cdc39a8a9713c2 0xca449681051c96 0x13aa607c89b0276 0x194c066845f0e62) (w 0x391c47884250bae 0x29cc34586b70a6a 0x3cc45db83a70dae 0x336488859b03de))) (q (q (w 0xbd40cc8587054d 0x30842198aae8333 0x214c3a9880f1766 0x19b432586e510b6) (w 0xca43a48731136e 0xa9e49689bb130e 0x1e427c8c790a8d 0x24b4153899908a2)) (q (w 0x13e47098a3a854f 0xad411387491332 0x8ac12380090172 0x1aa4153812f06ba) (w 0x161c2cb86810d1a 0x190436d86d50ae2 0xf141f390070526 0x76c43b81990822))))) (q (q (q (q (w 0x33445e8c0f1bb2 0x169446d80591582 0x244419485ad0a7e 0x2e64ff816a80b3) (w 0x336342869306b1 0x1e5a0ccc1452211 0xa9e0a28f651efe 0x2482219c1052215)) (q (w 0x5142a3819908a2 0x2cfc507419993c2 0x26d23a4c3df028a 0x19e41b349b589e6) (w 0x2cfc48f43678a3a 0x1e0a48fc311028a 0xc4411984971c26 0x1dbe3b785f293ff))) (q (q (w 0x28ee4f389e11771 0x2b0643b80771331 0x11da59fc51f0911 0x2c040e48f8f0316) (w 0x200c00e875313c2 0x16c4112880b0ffe 0x13e403c89b70c82 0x21dc61c86d5098e)) (q (w 0x2e2c4cc83df028a 0x256c0ed868d0ae2 0xcec61791030682 0x16b40918f1b1876) (w 0x22f448889bb130e 0x11de49683ad151a 0x734327864d0ba9 0x1d4442d86e50e02)))) (q (q (q (w 0x1484037806500ea 0x27a43cb87990cea 0xf7c1198b7d1652 0x20c30c45d58276) (w 0x141406490d701b6 0x34a410f82ab1716 0x26241858411200e 0x312408b812b03ca)) (q (w 0x17544ad8d231a5a 0x236c5468911130e 0x11dc44d892d075a 0xfba064c8db0b5a) (w 0x247a23bc27f0506 0x247e462892108a2 0x175a4f4c783092d 0xa943364b298016))) (q (q (w 0x247c48d4bb98c82 0x303e22889dc923f 0x30be4a483891151 0x30ee45287851105) (w 0x31e644f878510f9 0x37160a2814110f9 0x247e0a28715123d 0x50445b8c6f13d1)) (q (w 0xc4461d87850466 0x10a4096853a8f0b 0x127400c800f002a 0x14d2322c64521da) (w 0x27a63698e470bae 0x248478dc4510e91 0x6644684f7f918a 0xc4424b89ff0f06)))))))) (q (q (q (q (q (q (q (w 0x235c78d89928333 0x389e71386d493ff 0x6667bf819913fd 0x387c43584ed0e25) (w 0x105c32981db1e52 0x253c6c58c7708a2 0x6647ec88e91232 0x1a04713837b0742)) (q (w 0x1b5420287908e27 0x27fc1bd8f6b040e 0x66634081991efe 0x202c07d874d0155) (w 0x141470f853910d6 0x311c15b82d50896 0x100c2008c771852 0x58c2dd837b0da2))) (q (q (w 0x131c4ab88e90ae2 0x27a42cb882d1fb2 0x29f44548a590d02 0x2ae0c786851d6a) (w 0x76c403907110d5 0x196c71f8419102a 0x81c05586d50c5a 0x23244aa8919129e)) (q (w 0x29f438983c50332 0x165c2b8882d0d4e 0x63c340868513d2 0x3e1448240ab94b2) (w 0x66616d8d8b11c2 0x2aa200d10d1ed5 0x2402055c18f1e56 0x21ec44a8405a21a)))) (q (q (q (w 0x30ec63c87850466 0xa9a32dc37b0766 0x352c7a442a787be 0x38fc40b876d0e32) (w 0x8cc188820720b6 0x29647bf89ff0e27 0x1a0432d86d50c5a 0xdec88b8fcc8f0b)) (q (w 0x38fc5278e4a93ff 0x1b542cd862d1152 0x4ec10389ff0dae 0x232444389551232) (w 0xfc434086990f0a 0x229415388828f0b 0x101443d42a7918a 0x227a202c23310fa))) (q (q (w 0xd0c4a584330baa 0x27fc202889493ff 0x392c5b58f48880b 0x101415349ff820a) (w 0x3dfc308909c854f 0x10164708fdf074e 0x1c4c46b85d51129 0x66420283431296)) (q (w 0x1b5c31686b90d6e 0xa9c2cd81ef1e62 0x325449041998cb6 0x392c39a8fbf13c2) (w 0x231445288830276 0x101633e8540854f 0x203438c89e1092e 0x8ac71545d5902e))))) (q (q (q (q (w 0x3ca232dc35906b6 0x161c2cb8f330a0a 0x38fc316865b1e9a 0x81c1bd84030baa) (w 0x293e22888811bb2 0x1414336864b1839 0x161c2cb86a91e66 0x401c32086db0daa)) (q (w 0x11445278411078a 0x3efc0f2888f0616 0x225444385cf1bb2 0x281a527c5ad1102) (w 0x4ec39a89ff13c2 0x296445849ff9fee 0x3d2260ec27b13fe 0x1cd454b89e1080a))) (q (q (w 0x114403d81710e6e 0x227c0828fbf11a2 0x3efc4c94c1d983a 0x293c60e88d704f6) (w 0xa9e3c28199054e 0x2464527d00720c1 0x293c4434c1d91c2 0x184434f4c3b9102)) (q (w 0x232413d894e988f 0x31e45f08a4e98f3 0x1a3460e8c3b188e 0xecc79886d70c82) (w 0x1e140cc82a70b36 0x3cac34f41998a7e 0x2ac0cc8605054f 0xbb403687028333)))) (q (q (q (w 0x43dc14c83d70ee6 0x2c7412a8e0919ce 0x3df47c2910d0e26 0xd0c4a583110466) (w 0xae41764785840e 0x114474688ca949f 0x306c24b491f923e 0x1b5a60ec3110e26)) (q (w 0x428c1878f4d1932 0x20645d34c3b86c2 0x41e40b84c9998ce 0x387e1c4810519cf) (w 0x189a713c59b1cc5 0x3d940b59005078e 0x1c43cc873f0e32 0xc442a389dd0fde))) (q (q (w 0x27a21e3c4510282 0x11d2313c6810d0a 0x19e42ff49e99536 0x19f42ffcb47069e) (w 0xf6c65e4a9b9c5a 0x1a8c2f387be968f 0x1efe5a585e7875a 0x177a5a5c1df21f5)) (q (w 0x18b429d85df885a 0x13d46e84e2b8d16 0x329424b868b0cf6 0x19ee103880f0b1e) (w 0xdec61a8e2b0dad 0x163c83180fb0cf6 0x4bc851467b901e 0x38ae7368334994b)))))) (q (q (q (q (q (w 0x4092716c4e50cd9 0xe861d08c771b16 0x2a4a33dca970cf5 0x77446d887707aa) (w 0x1ec5ce4a93a1f6 0x8cc6334e639332 0x383c01e8c149cdb 0x51411983509e53)) (q (w 0x3d34794895a9e9b 0xf5454987a713ce 0x375446d869306f6 0x24b40918a2902be) (w 0x31c06d415f8b1e 0x176a041c2f70106 0x41f2549c2090862 0x308c6334f2998ee))) (q (q (w 0x11444f08ab10a8e 0x3d360a091109847 0x1d662c385970eb1 0x18545f89077201d) (w 0x401c80b823d1546 0x2a8e13f830711ee 0x43fa7b2c13b0171 0x2a6a7bfc58f1c8e)) (q (w 0x3f361198a9b8282 0x349a7fbc1df04c9 0x13f42e250178a3e 0x4156075812ca04b) (w 0x416e71b90252179 0x2e7679c87351739 0x3aba79cc2071c3d 0x1a2c7bf4eaf86f6)))) (q (q (q (w 0x24843898938a0c3 0x20e61748838a0e3 0x43b43228ed11e1d 0x12742144ed18b1e) (w 0x1a2c2ce801520ef 0x3b447878bb7137a 0x30722cec58f21da 0x2e72768c8230e32)) (q (w 0x34a4664507987a2 0x41f617a8c769993 0x376260ed09f1839 0x18fc016509d83b6) (w 0x13cc2bd85b8a13f 0x42f616e83fca147 0x293286bc62d1c7d 0x43fe83186d301f6))) (q (q (w 0x514502828b1589 0x173c604428b87be 0x2b161e990bc940b 0x42f606e82af0059) (w 0xcde64283370a75 0xa42642cbd5118d 0x316c36b510385ee 0x36366c688e498b7)) (q (w 0x1602884c28b11a9 0x1bc4d147f78fee 0x10847c78d44a217 0x32ee0378cba9a8b) (w 0x292a7c7c06f1749 0x3d22525ca1113c2 0x132457e51139a1e 0xffa57ec5b71a7e))))) (q (q (q (q (w 0x1ed269fc38d05c6 0x38c423947b58dfa 0x38c64e384510a3a 0x114433c8fe50a8d) (w 0x47444f511b938e 0x15d42bd8d2ea23b 0x2a2e0848a8aa23f 0x1b8a890c4f30911)) (q (w 0x9c085512387c2 0x1d7445d87d4804f 0x271c88d86750a3e 0x28446988ab113c2) (w 0x305e0a18c168ebb 0x1c32725c1411c95 0x120288dc10701fe 0x4372240c60f087e))) (q (q (w 0x445286ecba5041a 0x44561d689130dde 0x17b2761c52b1d85 0x397225bc4b70966) (w 0x44964b188b10dde 0x24e2893c00f0851 0x245c498893f1cda 0x44ae2288b58a253)) (q (w 0x27845ea8675138d 0x1484397512d9422 0x44be89688d48e5f 0x3c0a66dc58f19b5) (w 0x2bdc86c51318242 0x121c029847ca267 0x11c42528d08a26b 0xe241fc44719a4a)))) (q (q (q (w 0x13fc284800e9a13 0x327e0388c9ea26f 0x151a89cc1070e11 0x350289dc13f08b2) (w 0x328c3154d418a42 0x2f4c2fd462b88a2 0x2bdc5c887088bf7 0xa341448cc89723)) (q (w 0x26dc3898944a27b 0x245c055891aa27f 0x2662055c925125a 0x1bbc4b751418d4e) (w 0x1a9c89f51438dce 0xe0a89fd1430156 0x2cac7a484970576 0x1db438c80691ed6))) (q (q (w 0x208c64c88bd0f32 0x39b411983111cba 0x26dc496894512de 0x2cae7688e6c8707) (w 0x16ec8a086a70705 0x44fc30e862d02c6 0x1644ad4383a286 0x1a9c4d7894512de)) (q (w 0x2cd202cd1430706 0x249445283d10712 0x3b461c48b388707 0x245a89fd08d0705) (w 0x264a89fd13f211a 0x42344965071a0e2 0xf4460e51419332 0x30764c989211272))))))) (q (q (q (q (q (q (w 0x189c75a8571227e 0x450434f86810d0a 0x1b9c8a0462780b2 0x189e02c8627227f) (w 0x151c11583c51949 0x27847098fa51396 0x272e228880d0baa 0x271c2a38d390e5d)) (q (w 0x1f9c40d885317aa 0x114436990ff0d52 0x34e4039872e994b 0xfcc12c89c70a8e) (w 0x2784558912d1f4a 0x205c40685d50eda 0x3c1a1f9c451040e 0x15d43f7864d1a16))) (q (q (w 0x114451f8541146a 0x3c1e26588da8e5f 0x8d408550ff8712 0x125c19a8c67062a) (w 0x1fac4e68719103e 0x14ec2a0868b0fde 0x22f42cd811d06ce 0x38fc216862d21fe)) (q (w 0x11441f985db1526 0x24b44a285cf040e 0x58c4d78999136e 0xf2c1e9898086cf) (w 0x131c842851f021a 0x22a47ec80fb0e5e 0x166c2cb8539185e 0x1a7c65286850ae2)))) (q (q (q (w 0x20b4216842f0c5a 0x176c5498e3f0dce 0x25542e7820707e6 0x254c4988919129e) (w 0x1af4313836714da 0x1641f881630b76 0x2ac0cc891e80b3 0xd9e02c86190dce)) (q (w 0x259c5958681031d 0x1b9c05583671352 0x4492055c0590c32 0x248483887850c5a) (w 0x2ae0558993132a 0x8cc40f8b9f118d 0x2ac48b89852252 0x16430c86e714fa))) (q (q (w 0x254c0cc89308157 0x2ac3738a7d1292 0x2ad2055c0590c32 0x3dba1b3c51f1182) (w 0x3f7c106842f098e 0x18b431f85d91a4a 0xe0a313c5cf1252 0x282a1c1c5710b36)) (q (w 0x189c1c186db1d5e 0x3e943c1880d06ce 0x249c2e783d11db2 0xf6c54f43838622) (w 0xe0a313c2331cda 0xe0e0b185bb211a 0xe0c48b89851d19 0x16430c86e7105a))))) (q (q (q (q (w 0xf4483943838156 0x24e460e82330622 0x186437383831242 0x342a1c1c0ab00b2) (w 0x1cbc263810d0a3e 0x30bc4548fd90e5f 0x32942b8859b0b2e 0x2a4c216842f0c5a)) (q (w 0x81c1f98aaf1c7e 0x24c448c894f0b9e 0x1af41c1905f12a6 0x29f441681630b76) (w 0xfc402c86190dce 0x66448d40598156 0x2ae8a18925125a 0x226c44981991111))) (q (q (w 0x397445843839832 0x41c4447862d0866 0x164055838312c6 0x306448b4383a286) (w 0xe0c219c8851272 0x9ec465438380b2 0x236a460c8890f0b 0x230248fc89b04f6)) (q (w 0x450c02c891f0332 0x3d4c4a940ab8156 0xe0c05589af12ce 0x26440cc89628157) (w 0x2ae8a180ab1332 0x24e448b827b118d 0x1640558199910a 0x220c1e683c68157)))) (q (q (q (w 0xd0c4a58929124e 0x50476c43838622 0xe0e8468382878f 0x223c60e86a904bd) (w 0x44fc02c80ab0706 0xe0e02c84330156 0x10ce4f08ab10c55 0x16dc03380710ffe)) (q (w 0x1df2315c451160e 0xf4c175c2eb0e0e 0xfe41ff820b0796 0x1b5c316837b0bb2) (w 0x268c31b47078da6 0x3ec692816b1f72 0x437429a8537085a 0x15c4383868b0b9e))) (q (q (w 0x1e0c3ff880d0b66 0x13e43ae87a70e6a 0x220c2e7862b09e6 0x1af44948927123a) (w 0x3ccc1c4872e8c6f 0x166c2c3859710f6 0x10b42178ca50ae2 0x38fc2ed8a930c5a)) (q (w 0x22542e7820707e6 0x282a1f9c6bd0b76 0x3ec45e862d0b36 0x20dc79c89cb1c7e) (w 0x1af44db895b040e 0x250a383c3f300f6 0x150425587ef0eda 0x1f547f4851f0baa)))))) (q (q (q (q (q (w 0x1c2427784f3104e 0x8d41178b070e06 0x20dc64c80ff020e 0x11444a5895512ae) (w 0x42d471f44ab80f6 0x1e9c40683f907fa 0x326411782071f4a 0x1ec2288b0709e6)) (q (w 0x28fc45690168bab 0xf1461d85710b36 0x13cc097908f0baa 0x114458389dd09de) (w 0x3fc79c82070b9e 0x8ac35e8837020e 0x235c03d8c99046a 0x9ec38384ab0d32))) (q (q (w 0xfce31b86bd07e6 0x1ec255cb4911a9 0x249444985d588a2 0xe0c02c80ab07e6) (w 0x18de373889a87e7 0x8ac0978ab71521 0x326407d89dd117a 0x81c03d89591c3e)) (q (w 0x1b9c4db892d12b6 0x2ac31b84510d7a 0xe0e1f9838300b2 0xfcc1c186e7135d) (w 0x3fa426588d08707 0x3fc083870907e7 0x42fc15b8973132a 0x3ce4458859b074e)))) (q (q (q (w 0xadc1f9463791f2 0x22c4384859b074e 0x26544c8810501fe 0x41fa1f9c97311f2) (w 0xb7417187091fd2 0x1bc1f98aa72086 0x81c4b989950c6e 0x27721f9c991111e)) (q (w 0xfcc09f806508b2 0x1644c98921111e 0x266437380ab0706 0x15d451f40658706) (w 0x40c4d184890a3e 0x250c3cf8c0a8157 0x1da44058d210796 0x1cec39f8ab11f4a))) (q (q (w 0xe0e05581710e6a 0x16602c80650331 0x25ba032c5e51259 0x1e473c41998bca) (w 0x21dc103867b05d2 0x6642f286ed136e 0x2d2c87d81dd00ca 0x18de2f2889a87e7)) (q (w 0x236a1f9c05907e6 0x26dc33d87371cc6 0x16437680650bca 0x17944cc43f387e6) (w 0x25121f9c05907e6 0x16602c83f30bca 0xfce4968b971105 0x196c61183c515d1))))) (q (q (q (q (w 0x43432981f08cf7 0x3d8c2b88b8b0da2 0x32b41bd867b0d0a 0x30546a38291063a) (w 0x2c0048f412152 0x3a344ad8e0f063a 0x186444d80c912de 0x11444d78911136e)) (q (w 0x292064c05907e6 0x79c5f880df009e 0x217462c82d30596 0x15c427684f91992) (w 0x308c3ff85b30b6e 0x221c18e86990cb6 0x224c44a88811d1a 0x3245cb87bf0bce))) (q (q (w 0x2a34228853f07e6 0x2a4c87840c980b2 0x1cdc39a880f13c2 0x13cc4ee80ab02e2) (w 0x173c03d8b0709de 0x26ec4db892d117a 0x2a3422889af130e 0x3e4a055c0c900b2)) (q (w 0x336465941f18282 0x308c33d837b0ffe 0x7c448c831d0d32 0x1efc2288925124e) (w 0x255c1c188a883e3 0x13bc4ee8fcd1296 0x1ec2288b0709e6 0x11444ee812f1206)))) (q (q (q (w 0x12ac03d8059151a 0x7c4228807b0bce 0x16405587bf0192 0xe0e53e89548597) (w 0x2ac0f88fcd0596 0x2ae22880590192 0x1b3c29d86850cf5 0x305419d803d06f6)) (q (w 0xc744db81231c1e 0x24b4746895b123e 0x450c22880590dce 0x39346f240ab8156) (w 0x29e2064c14104be 0x29f44a741f18796 0x2e5c44787bf0192 0x3244a7425f9332))) (q (q (w 0x2ac12f80588597 0x2ae05589990dce 0x226c0af8b4b0331 0x236a02cc0ab00b2) (w 0x66603d815f9692 0x2664228892d00b2 0x2ac37680ab0bca 0x2ae14588da80b3)) (q (w 0xc4c59c425f92b6 0xfce1718d611382 0x1e9a255d0d907f1 0xf4448c46199476) (w 0x1c1e41e8b848cf7 0x1cbe35983d70dc1 0x2f7c605842f08e1 0x114439789d70dc6))))))))) (q (q (q (q (q (q (q (q (w 0x1d767d2880d0f8a 0x11c421784311edd 0x215440e8d210c9a 0x1f1440690050eba) (w 0x3b641b38fa50f06 0x173c228831107a2 0x11c60958c5486cf 0x344440988491b71)) (q (w 0x1d76311861d040e 0x1f4c3bec0931df9 0x22e23dfc35b064a 0x209e2b8857d1cc2) (w 0x20de4a08db912d5 0x6040878df70fa5 0x22e47fc817d184a 0x188c30e8db9072e))) (q (q (w 0x42b41ab483d82aa 0x137c3df84649183 0x1a4c2a985551d46 0x1efe0aa869b06b6) (w 0x8ac30f862116bd 0x26aa3dfc7bf078a 0x33cc360883d104e 0x2504460885313da)) (q (w 0x26fc3df835d063a 0x187c311861d1b0a 0x255c4dd81550d36 0x209e62b866c8f7f) (w 0x20f64ab8e2f1375 0x357a460cbd31a61 0x1f4c0978e470ae2 0x149c5fa887f0aaa)))) (q (q (q (w 0x14494807b0d36 0x3a24698491f9376 0x247c22686210c3e 0x2304513491f932a) (w 0x11347bb89b30c3e 0x289c5598d109183 0x391a4acc61f040e 0x34c442989ed177a)) (q (w 0x188c30e8d6f0fa6 0x272e29388c117ea 0x3c29c84d91ebd 0x1f4c7598441220e) (w 0x26fc2938d6f0a9e 0x230434d8bf51396 0x20f44d589bb123e 0x255c4d087bf112e))) (q (q (w 0x20f634186a48f7f 0x8c2460c43f0bda 0x15dc0854231845a 0x42e2dd87030faa) (w 0x14d24e5c6f31361 0x362a4ebc53d2262 0xb346164aa7873a 0x2cae289882c9567)) (q (w 0x27ea0cbc28d032d 0x14a463a856f06de 0x1adc36b85850d6e 0x1a524fdc5850b92) (w 0x65a5afc1f903f6 0xec436d4197802e 0x16844fd43b18c82 0x26925c2c6f113f7))))) (q (q (q (q (w 0x2e165c28bbd8bca 0x236a5e9c5e51179 0x43044a24bdf8bca 0x2f7c31b9119183b) (w 0x16b436b837b17a6 0x1adc2c28a850686 0x2e165c281df0de2 0x1bc45c28b2b0b99)) (q (w 0x2d2c44d45858b0a 0x1adc71385849657 0x29a402c45858de2 0x1bc465086f10b1e) (w 0x87c8038412970b 0x19125e9cd2d075a 0x163c71386d304ca 0x1bc42c28b8517a6))) (q (q (w 0x1a046258c768c8b 0x163c6f486f10d1a 0x9948694b858c8a 0x2e142c780591ba6) (w 0x19163788ca10c8a 0x3ca25c2cdd31221 0x163c37891151546 0x30d42f58c5a9547)) (q (w 0x163c3788d2d075a 0x2f7e26f8f6097a7 0x1bc482d90e109fa 0x303a611c48b0b1e) (w 0x1674611899900ee 0x226c2c286f117a6 0x42e44964c0f9ba6 0x1bc460e81051546)))) (q (q (q (w 0x22f42c7853f0686 0x4ec60789b703b2 0x21dc44d85ad11b6 0x374c5c2864503c2) (w 0x1ae453084109547 0x3b347da83ad1226 0x21dc09d8c0f1546 0x163c6e988db1136)) (q (w 0x2e1432281e10de2 0x2f4c2c78fb48c8b 0xd7413f82469227 0x4434d81571f86) (w 0xc7944a61864a 0x59c12a812f0456 0x41483187370eca 0x1d482e88b30007))) (q (q (w 0x21c44cf8eb10b1e 0x298449d88911246 0x23dc48986450de2 0x2a8e22e854e94c3) (w 0x149c7ce812d18e9 0x3ac403a8002970b 0x248c438899f1166 0x41745c2893b1122)) (q (w 0x1bc447b8a610b1e 0x1272001c9130c8a 0xecc0ec8b2d04ca 0x23f47c48b850b1e) (w 0x96247bc6f1002e 0x81c03d8ba70572 0x244c47b800294c3 0x1672001c5850c8a)))))) (q (q (q (q (q (w 0x149c7ce8d6d0b46 0x1bc42c28dd3134a 0xe32289130006 0x244e3228dd31349) (w 0x2f4e35e900b2229 0x168c2018b2d0031 0xc940ab8f4306b6 0x23dc7f18ca1170a)) (q (w 0x244c34d8f8917a6 0xc32285850de2 0x1616270866c8007 0x34a322c5a31545) (w 0x58c59540d38d36 0x1192001c0031ba6 0x39aa47bc4d7002a 0x1a0465c49138b46))) (q (q (w 0x17d2595c6d31547 0x1092307c43f0c1e 0x3aaa5c2c15902ae 0x7c0b54c0f872e) (w 0x116454d4c1d82de 0xe3c24d4a9b8472 0xc0c070449b85c6 0x78406f4c238a2e)) (q (w 0x21a404c8938985b 0x234404c88609877 0xe5484b48618306 0x88461f8b9a9897) (w 0x2e6e2b984888443 0x3e227dc2e109f5 0x14be297832502ae 0x30fe34386930a9d)))) (q (q (q (w 0xdec1c88a5d0675 0xe242654c558652 0x2cce37a8b329943 0x962652c38b0995) (w 0x1e3e17480790f1e 0x3bca65cc1d11665 0x35fa685c48b0966 0x1cd454b89e1143e)) (q (w 0x3446082816b0e6e 0x396a555c6131555 0xe2c59c4d2d8c0a 0xf4418882071673) (w 0x374e309904c9aff 0x3eaa6f2c3072099 0xa340fa81f90502 0x39761e788c29cb7))) (q (q (w 0x1fc2248c3d10921 0x4c0068017159a 0x1f5c1038490959b 0x5c30286130fb2) (w 0x12461c58013001a 0x32442488e5b11c9 0x3400b87dd0d7a 0x2452248cacd0026)) (q (w 0x12462488acd9b0a 0x3dac72dc3db1cd9 0x3e941c584ae9cd7 0x23846e982db06ce) (w 0x242c47983d11cd6 0x1a641f58fd086cf 0x4c00680170fe2 0x24521f5c28d050e))))) (q (q (q (q (w 0x2ab437387d71afe 0x4c006801714b2 0xfac1b388f90c22 0x1ff424888fd0fba) (w 0x5c00680131076 0x8e410843679222 0x1c6454f8cc51ed6 0x1b0c42687b10f32)) (q (w 0xfac1e886ab0622 0x18b431c89150716 0xd9c48286050bde 0x1f7447981fb03ea) (w 0x20ec3fe849111fa 0x5c00680131222 0x37f42aa42119102 0x149c34d81551dfe))) (q (q (w 0xfae73d844a86cf 0x7ec0fa86390be5 0x7d43038af48923 0x1e1c56f44af83f6) (w 0x63c59889148f0f 0x39fa0c7c2110d2e 0x1e5c3cc88fd164e 0x1f5c1198f6b031e)) (q (w 0xc44009800d002e 0x1bd4108418f87be 0x2624461818f120e 0x63e0098017001a) (w 0x8423ebc4d708c9 0x4c00687f11e2e 0x5c0c78989002e 0x23920c7c013001a)))) (q (q (q (w 0xeb46c6483b9076 0x305447248f391ca 0x22040fa81f9031e 0xdec1c58d8c831f) (w 0xcf409483c0920b 0x7e414088e51b1a 0x1aea0fcc28d03ea 0x1a5c7788b5f092a)) (q (w 0x1fc2140c527051a 0x242e34c83c18192 0x1e22556c8f311d9 0x331618887832142) (w 0x14f26bfcc910fc5 0x168435d4d8d8b22 0x149c5af828d0502 0x168c74942818d2e))) (q (q (w 0x374e72e83fc851b 0x37f62d085830b91 0x367272ec59119ed 0xcea73cc3110716) (w 0x106273fc31d16ca 0x14d254ac413152a 0x1b2c53e4e898b22 0x15f46cb853a8d97)) (q (w 0xc743654d978ae2 0x168c74a46cb8d32 0x3abe2d08e949d57 0x23660b788d902e1) (w 0x3b3637c85191ee9 0x1f8a779c1210a71 0x1f8a7a0c111023e 0x1f8a7afc14d02a2))))))) (q (q (q (q (q (q (w 0x1f8a7b0c08b00fe 0x1c027b1c0850122 0xb04127470181fe 0x343429c424f8b9e) (w 0x34361a082c19cf6 0x125a7b7c4e10cd5 0x2ea654b89ed1752 0x3dd654b89ed1fcd)) (q (w 0x30f27c9c5a509d5 0x19c21943eb87d6 0x29d412c443380e2 0x13cc2bc85b89f57) (w 0x364e03d8d929f6b 0x7aa7dcc0610909 0x7ae13f82a3055a 0x1a9434986111a19))) (q (q (w 0x89a151ca5f0676 0x3f4629e8ebf007a 0x182c21f8f031c6d 0x3f467e88039044e) (w 0x43125c9c2331725 0x10fc7814fd9807a 0x3f9e1c58ce69fc7 0x75407084dd01ad)) (q (w 0x401637a8e189ff3 0x5045898b6b02dd 0x413634c9004a017 0x399a82dc2f3075d) (w 0x11442ff4fe39fc6 0x318c7ec45ff8466 0x36fa631c1210062 0x173c676505d8c26)))) (q (q (q (w 0x41ce2778842a0e3 0x19c11c8ad502dd 0xf401c853895ab 0xc8c148507f8a4e) (w 0x13942a8508f9f86 0x1ec665509789c2 0x1ec53a8ba69997 0x16247fc800e94eb)) (q (w 0x162400750a18b32 0x163482450a98b32 0x4141cb8334a093 0x6762b3819ca15b) (w 0x330a6d3c52b1b4d 0x128421c50b58556 0x42e63798f708943 0x3bea838c20720e1))) (q (q (w 0x1bcc2e250bf8b42 0x110477950c18a02 0x43162c485369de7 0x173c55782331571) (w 0x2ae42188cc49573 0x405a55cc311092e 0x1b9c15350178a42 0x4746c642a78c0a)) (q (w 0x14ac08b85369b1b 0x43863088e3ca1bb 0xfe43d38a111d0d 0x44561c890f187a2) (w 0x344c40f8c0d0a91 0x5144978233173e 0xf54817854988a2 0x39f25cfc5e51336))))) (q (q (q (q (w 0x303672385390b86 0x2574689c9cb14f9 0x344a5cfc5e5173e 0x324c5cf4d138b5a) (w 0x17940ef897111ba 0x279c7b54e7d8b5a 0x326485c89b8a233 0x21c497899b0466)) (q (w 0x44c53b87df2062 0x6040be8c2500c2 0x26e273ec5e51cfa 0xd344cd910d1ef2) (w 0xf7c188892f0a92 0x4bc46e902f0a93 0x288c53d89a71cfa 0x47445f8a770b5a))) (q (q (w 0xc4459d4f798bca 0x211407d8b3b87a2 0x179408e8a771ef2 0x24bc73589a69ef3) (w 0x40bc53d899b1372 0x16b44e58a592172 0x2bea735c3d10bca 0x381c0c185370066)) (q (w 0x2bee0e985911b1a 0x39ac689cd1312b9 0x2e7c4d34e6b8bca 0x60c2e188dd150e) (w 0x1a8c540872b2062 0x39ac53b89470b5a 0x170c51c4b9f8bca 0x30f4167844b1782)))) (q (q (q (w 0x1a143438e7b0a6e 0x29dc4a38ee1173e 0x2e5a53bc5e51cd6 0x16b473589471396) (w 0x305253bc5e514ee 0x109423d80f50582 0x170c0be8e070306 0x373a5cfc537187a)) (q (w 0x2dcc60a8e071c0a 0x2e7c349852b0852 0x318c4318c0c973f 0x15244a34b9f973e) (w 0xb04306833d11ba 0x4bc45f847b1ad6 0x39f429c8afb1c6a 0x30a434286871ef2))) (q (q (w 0x77c35189a712ba 0x288c53d8a7d180a 0x179448a8a7712e2 0x12542cf45498b5a) (w 0x182c7754a238916 0x30367058a2e94ef 0x318e6ae845d001d 0x15c42be8a5d0a6d)) (q (w 0x373e2228e909abb 0x24024fcc9f91745 0x24ec63f8e058f26 0x8cc30288c71d3e) (w 0x29f449888ef122e 0x39ae26b85509c17 0x18146028e0b1265 0x30141538946980b)))))) (q (q (q (q (q (w 0x33a153c6f311de 0xdb41f742d785ae 0x382e34b8e92980b 0x2a9273ec39118a1) (w 0x396c8334aa585d2 0x396e2d682331202 0x408a57dc11d15f5 0x53c3fe4e9183ba)) (q (w 0x29f472d89309d27 0xa9c49f8a7b1276 0xa9e463902f122e 0xa9a72dc1531d25) (w 0x148476742a78de6 0x251a704c3191c12 0x251a749c9391d52 0x38744a34ecfa066))) (q (q (w 0x11ac76780591e56 0x38f2749c9471d26 0x240964ecf8c26 0x3a4c6c2893a9dc3) (w 0x7546cd4e93928e 0x14042868fd69b37 0x2d1e5a38b7c9dd7 0x3de633382f50ca9)) (q (w 0x19c2833ca7b1275 0x2d8c36f4f799ef2 0x24e4312906696c7 0x251474986f51b82) (w 0x271c6a28b3ea0cf 0x2c9c5498347167f 0x384c7a78821101a 0x173c53d893b1cda)))) (q (q (q (w 0x1a9c49c8605127e 0x419c32686f51b82 0x3a4c4a089350466 0x3c5c4984d45928a) (w 0x245a6a2c9451a8a 0x35164a28d4520ba 0x504147c28f13a5 0x304c82d8c32a0cf)) (q (w 0x1a542b686ba9827 0x31dc83d437586ea 0x31944e9505b85ea 0xc9e19380f898cb) (w 0x1a5283dc19f14b9 0x3ac07785530ad2 0xb5e27482d6a24b 0x13a603880670e05))) (q (q (w 0x3baa894c5891fad 0x1ffa775c93d0b06 0x231c1ea85b51b0e 0x2514749857109da) (w 0x361e6a289331dd6 0x1ec84888d912d9 0x1a64743893091b3 0x272453c496d9d26)) (q (w 0x12542d08ef09393 0x44c674989449dd7 0x37e282dc6ef20b5 0x122c7894df98126) (w 0x105618584149e27 0x16ba898c6bd2261 0xabc05d513f89de 0x451652e8bc0a283))))) (q (q (q (q (w 0x1a6c192815706b9 0x3ca63778f28a28f 0x1206044845f0901 0x2db618586f916d9) (w 0x19344e389830fa9 0x155434b89449307 0x452e29384612293 0x34d43bb8c1d0e11)) (q (w 0xff46a18cc7071e 0x1cd43cc875307f2 0x3a1c5bb885b0f4e 0x24d41ef8d451266) (w 0xfc89889471282 0x4bc4428d6f1262 0x149c49c914b118e 0x251c0a99148928f))) (q (q (w 0x251e49c852708c2 0x21a2613c121184d 0x138c06cc0d91492 0x24c40a984651446) (w 0x361c2b886bd02aa 0x24f474985271c8e 0x110449c88c7054e 0x396c0908945179e)) (q (w 0x167c27380d888cb 0x11942a785630b4e 0x11042b88d871272 0x391c35e8e7b127a) (w 0x3a4c34b82a7179e 0x396c0908527128a 0x3660aa8931118e 0x11960ed830b01c1)))) (q (q (q (w 0x292652e87710a6d 0x24c44208d5706ad 0x18447ca89f9165e 0xe4474986ab0d4a) (w 0x24f46ae8a49033e 0xa9c49985551ce2 0x351474986970f4a 0x36629380d9128a)) (q (w 0x250c2d985732115 0x1cfc50887691016 0x1aac4fa87350e76 0x2926789844a93f3) (w 0x16cc2b88e470a6a 0x3212663c93d0a4e 0x331c69ac7ff1422 0x29ec3798e930d56))) (q (q (w 0x438a663cd451266 0x13943354d57824e 0x158c69285a70c5a 0x14e429b842d1b0e) (w 0x203c57f82db1aae 0x229c42d88530f62 0x231c1ea8b3713a6 0x331c2358611128e)) (q (w 0x351449986ab0a4e 0x24fc53d86f3127a 0x2d641074cc79d26 0x203c58087570bb6) (w 0x200440183810ee6 0x16cc587829f0c9e 0x173c35589f3145e 0x318c49c8d6b003a)))))))) (q (q (q (q (q (q (q (w 0x24f474988e51282 0x3644428a7b0de6 0x113449f8d451266 0x15c429c842d1cf6) (w 0x1ff2107c5270a6e 0x3bc434a844101ea 0x14dc10784950aca 0x174434b85270a72)) (q (w 0x331c3d28e9b1c16 0x3bc4308848681eb 0xec0178d871446 0x3d46ab90551c8e) (w 0x149c6638e9b0f4a 0x1bcc74986bd01b2 0x158c77d40f594f6 0x1304017859f20aa))) (q (q (w 0x355c6c388c1090e 0x242477b843f128e 0x1af434b80d908d6 0x83e30286f31d26) (w 0x3a6c3d280eb084d 0x3c5448b45659c16 0x5c4529807b1262 0x202c3ff873f1422)) (q (w 0x24cc74986ab0b66 0x34d42d947579a8a 0x24cc74986ab0ae2 0x29ec379893d1a8a) (w 0x4c4038871e8f4b 0x1ee40b58171052e 0x1cfc3a98d4315fe 0x355c42d803f0f62)))) (q (q (q (w 0x15cc1ea88a70dc2 0x3ec3ab88c70afa 0x83c49c87a5150e 0x1aac4a0893501ea) (w 0x29ec379893d1d26 0x351449980d9110a 0x29e41c783e281b3 0x1b846d882c71f92)) (q (w 0x3d63c087a30d56 0x3b82107c6f92091 0x3b42b7471f8022 0x3644a240ed8a6a) (w 0x1d5e2248d3a81b3 0x149c7238565150d 0x1e960eb85c68f47 0x3a123fec4ef0b6d))) (q (q (w 0x41c38048c187a2 0xdb415290d08e03 0x224408288b2854b 0x147c69c898286db) (w 0x176c4e385470862 0x203c3f4881d068e 0x11442e7885310aa 0x10c482848c78c4a)) (q (w 0xd1c023851f1306 0x319c4e38d210a8e 0x214c4078451118e 0x215440e8b010fd2) (w 0x8c21a48c78b9e 0x150433c8fe4928f 0x2d6655889e10a8e 0x331e09881370e05))))) (q (q (q (q (w 0x31ce0eb859118e5 0x18a269ac117067d 0xedc19f462995e6 0x27b45714af3843e) (w 0x34e687685ec95c7 0x14e429a85890e3d 0x4842494d578a52 0x16347ef4e0b8226)) (q (w 0xba45e84e5b8b06 0x10ec28484869d37 0x3e5654b84969dc3 0x1c0a489c1e11225) (w 0x17ba7e4ccbb2122 0x7ec0fa86390c0e 0x16dc2b9885083f7 0x29e2428cd1b0b66))) (q (q (w 0xa643614fdf9f6a 0x36c27f2c38f07ee 0x23c2828c9d3058e 0x1d62868c5830b1a) (w 0x5547af47598b1e 0x3ce14180f29ebf 0x3aba110c12b0441 0x1bbc592452d8a5a)) (q (w 0x3abe0fb9100964b 0x10a3b5c1510ed5 0x193481d40438622 0xe8637783a0a077) (w 0x342a6f6c0131bd9 0x48c1f54d0b897a 0x41ce227907287d7 0x1b6a821c0ff2085)))) (q (q (q (w 0x128c76b4337866e 0x9e613c84fa8947 0x2b5201dc03b21f1 0x1ec21944fb827a) (w 0x9e613c88ea8867 0x20da07acd3101e9 0xc940ca48378c3a 0x23ae1c78db2832b)) (q (w 0x314a275c50109d5 0x34c3f84ad584fe 0x1ee2069c4270852 0x408a629cc7f14aa) (w 0xa542ec4ed78de6 0x408e8038358852b 0x2872129cd1704a5 0x54c3fc4a1d872e))) (q (q (w 0x7c6764d17829e 0x2c4c12a8cc50046 0x173c18882331efa 0xb3c1f5401f840e) (w 0x1a8c343868511de 0x24e43798b971272 0x438e3768c3491df 0x3a7a763c1151d8d)) (q (w 0x1bdc20950f98c0a 0x35a43dc51018756 0xdec54c4d6987aa 0x11d425084729533) (w 0x12863088e9e88eb 0x24ba74fca6d12b9 0x41e446e5131a05e 0x152444e913100f6)))))) (q (q (q (q (q (w 0x12847758fdaa0f3 0x16b44e59049183e 0x1c6e38d87629397 0x266c83c89cb134d) (w 0x170c3d149cb9926 0x269c34b86a30b7e 0x170e4e5891520f2 0x266a4e5c64b1679)) (q (w 0x170e2e18fdb9926 0x227460c8bf3134d 0x44c42e189710a92 0x3d2408380428a93) (w 0x207c3b48791152e 0x41e61a785c38f2a 0x152668985491fb5 0x3c123dac7b508e9))) (q (q (w 0x16447294abf957e 0x14a42c18e369a27 0x44c62fc85309fb7 0x40c28a4c6f519c5) (w 0x202c525514b8e56 0x3ef28a6c7350e7e 0x5347e94fbd8126 0x19aa4fbc9f71fa7)) (q (w 0x19540f485170612 0x28a45e086491446 0x85410d83eb1cf6 0x1a9461b8ad50d0a) (w 0x97430989610546 0x27dc4ae49618a92 0x453e4b089c293ef 0x2dcc1b78ad50521)))) (q (q (q (w 0x14ac190870f14fe 0x30f423d82c08e1f 0x297c1a086930d4a 0x5f40bf840d1856) (w 0x11ee8a789c3172e 0x3e068a78f811385 0x1f7a7e9cfd312b9 0x45464508dcd1c0e)) (q (w 0x454e045807f0fbd 0x45560a9814f0fbd 0x27141bd82a31385 0xf3c1a889e70f4e) (w 0x24bc46e812f0466 0x27167e9819f229e 0x453e29485831451 0x455e4d885491385))) (q (q (w 0x48c5e0914b0305 0x369c21689e4a297 0x266c8aa87df134e 0x454409780611bba) (w 0x48c0be8e070306 0x22847de514ba296 0x397e091817f1cbe 0x21e41bd8a7f22a5)) (q (w 0x1c3a7dece8507f2 0x1c3e86e8a7f036e 0x324429381b71a19 0x7a451d89a71dea) (w 0x3ef43d3870f22a6 0x24541f883cf1386 0x397c8a591570b5a 0x48c0bf892f11ba))))) (q (q (q (q (w 0x452c0e8847a9477 0x28ec4b8447b8246 0x40c40bf4a3b88f6 0x269a7dec1230e56) (w 0x454c34d8edf1bc2 0x11ec030870f18da 0x3ef451d895d02fe 0x48c48a8e5f1336)) (q (w 0x388223dd14b22ae 0x1a147c08bc515aa 0x351c7ec8539036e 0x5340a88cad182a) (w 0x25744fb8fd3063a 0x1c3e8a5847b0246 0x288c6ad85631de1 0x45542208e49036e))) (q (q (w 0x3bd4620852702a6 0x11ec8ab85ad0246 0xba45e449f7a296 0x22fc0e7823310f2) (w 0x270c4fb8c61138a 0x23740918971079e 0xd0c8a5847b025e 0x3e024e2c92f0e1e)) (q (w 0x5d409189c5158e 0x237a4e2d14b08f6 0x185c1518e45036e 0x37ea151c123206a) (w 0x73c151899b1dbe 0x27dc4d38c6112c2 0x1c3c1a189c51386 0x245423d812f02ea)))) (q (q (q (w 0xa8e8a591570246 0x48c613803110c5 0x1c3e18e8aca88f7 0x273a46fc59b1aa9) (w 0x442c0b8496180f6 0x18c45b449c582d6 0x251a4e7c2e3071e 0x343c07289c50f7a)) (q (w 0x39bc35249f7a122 0x24cc1b88e929477 0x14f2563cd451262 0xc0c8814447888e) (w 0x2b2e2708b3c8607 0x2c825b4c095090d 0x26408c4bc987aa 0x1ec4460411988c2))) (q (q (w 0x1cfc5ab4d5590b6 0x38860178bce9ab7 0x24f406c8a3f1275 0x2e446b04e45854e) (w 0x5c467c8bd101fa 0x1cfc4f68b0111b2 0x202c40088030f62 0x2504229846d0b72)) (q (w 0xa9c49e8e93126a 0x114e03d8d451266 0x147429c80fb12c1 0x114c153893d1c8a) (w 0x114e06c893b085a 0x1cd44f085711c61 0x1ec0b8873b0f96 0x14f407d80d91276))))))) (q (q (q (q (q (w 0x114e21684530ae2 0x45344fc806f0d69 0x3c0c49f8a0113ee 0x24ec12589351282) (w 0x3ec29a85790ae6 0x229c729842d0a7a 0x3646a289330afa 0x24e4153893d1d26)) (q (w 0x3f5a236c57108a6 0x361c26b850b220a 0x1d4243848310d2 0x296a285c61100c2) (w 0x2bd2401c5351fa2 0x23663478f030062 0x268c4fa87bd086d 0x5c40b780e50052))) (q (q (w 0x16cc405873f2122 0x1844236850b0d56 0x3a4c49a84531272 0x36449d82a7127a) (w 0x2b1c49d4437885a 0x245c229cf1501b2 0xda468c4437886e 0x16cc1e981351002)) (q (w 0x1aac4e78b211bce 0x3eec7b683c886d3 0x27b44f08a11158a 0x202c40087ff0f62) (w 0x359c42d446d8d56 0x3eea4fbc3c914f2 0x27e61c782e31456 0x27dc4e98a551589)))) (q (q (q (w 0x11b457e87811382 0x24d44a083690ae6 0x27e44fa8ac70686 0x24cc153893d0d56) (w 0x41421b4ce931a8a 0x292a236cac514aa 0x28ae3d387af100e 0x3ec29b8e7b2251)) (q (w 0x1dcc381806f02e2 0x45348488a2b1a86 0x148423689f7098e 0x27e41b4851d0a3e) (w 0x1aac4fa8f59114e 0x245c49d89351282 0x3646a2893308a6 0xda674982a7127a))) (q (q (w 0x260c100c2010935 0x44ec58384f314f2 0x200a290c5410a3e 0x24e421f8e6716a2) (w 0x25042a0851d0a42 0xf2c4f0846d126a 0x24ec6d888bb13a6 0x24fc3028a110d56)) (q (w 0x24cc229891706d2 0x24f474980d91a8a 0x361c4014521854e 0x11344c28a77087e) (w 0xda449f86050a42 0x148606c893b08a6 0x14f421f912b1271 0x5c42d980fb0ae2))))) (q (q (q (q (w 0x148439a87c50ffe 0x245c1b4893f086e 0x24ec153893d08a6 0x10fc285443781b2) (w 0x24fc21b807b1272 0xda6229891706d2 0x1aac1e88d5d1641 0x10de35289310d0a)) (q (w 0x114e4538a5d2039 0x114a285cd551d0d 0x24c428588691876 0x35144998e9314da) (w 0x24e43088369110a 0x13847fa8b5a88a7 0x12147eb83790d82 0x6dc0d789ed0d56))) (q (q (w 0x214c1f48d870b12 0x25b48a28d5d0a6e 0x29b434086850d0e 0x185c352811d14c6) (w 0x24e42298917013a 0x3a4c153893d11ca 0xda44428d451266 0x231c6424379914e)) (q (w 0x3a4c49a89410d56 0x24ec1bc8d451266 0x10da06cc93f01b2 0x24f406c860514da) (w 0x35144998e93054e 0x16ca06cc369110a 0xe446994369945a 0x3642be8d451266)))) (q (q (q (w 0x366153893d1d26 0x2c1a153c3d107f1 0x28fa1bcc4ef089e 0x10cc3ff43e98a3e) (w 0xe041c78c0a8867 0x16bc25286c0886f 0xacc26144538af2 0x129602882488567)) (q (w 0x2512261c5910f49 0x138c30d40d981b2 0x148624e8c6289c7 0x32ac06f84b90175) (w 0x105a179c27f05e6 0x12e637a8413154e 0x16be82d8c011b15 0x77c1d68caf1fc2))) (w 0xc37 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51177428023221085793878941840464576518),(1,139103321989303),(2,16711868585),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,454896551404675113),(19,1365185175439622160390),(22,515044718053547161499015979150),(29,66498963746517840032841861),(33,108209781782894749682049028),(34,1288063580369010695),(36,8412530502476195242009),(37,129659876868988179732037639),(44,1139536063473451095),(45,117661570228375),(50,139103321784360),(62,178283314408939000453610389508),(65,7674750854405274304647),(71,936859236700397701),(85,16643711031),(86,9887945740058838016004),(92,3210003713941840248852),(100,47833118335001),(102,116011228913830),(105,64985740238497216365363254),(108,1474612),(114,84627611602420354080899078),(118,5071152112789361013403091452731526),(121,7121222419309793493125),(122,7748189980808468422731089551212574),(133,20771337599837721755763337266649415684),(134,436899745752383536),(140,532374972757682964120619630737),(141,68916889154720540321357977),(146,436889300727111688),(165,212945636025492529259076435972),(175,1116940541041516552),(199,1335320),(202,8080498149338322731155),(203,10940022939),(204,9149976913864391204889),(206,121508518387858),(208,423328047210754673847215404663010769477654),(245,140753059029157),(246,139103322169492),(247,139101979811997),(248,2150158270771006118245676999884844),(249,1153027618216845361),(252,138551351337012),(253,139103590490275),(256,4611978777144930140165),(263,123708817023136),(264,12886237208),(265,732948758531360015135107252228),(272,127558718234757),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(276,1026919682631049348),(280,2150098843603716459575852614696964),(285,10846928735012546469894),(290,100067236446375),(291,95668787273862),(292,100067236438150),(294,1072075721353374567144484126761),(295,1612464595237609519),(297,767612286896954306927079505956),(302,1008912431551160473),(303,16644489303),(305,9076667379610442653865),(306,1153045214430617760),(315,391853301836226568),(316,17614096561584327188257083269163991089),(317,391853302507364377),(318,23690330174),(320,9298280533166317437091),(322,87971467567254),(325,5838921759),(326,1108009217821368518),(327,562997786338320406),(328,102266259734690),(330,13134568224772871036973),(333,1603336999258267693),(336,126034501461787381667758092),(337,138550613057660),(338,105016045478050),(339,175926223011895),(345,130302598029444),(352,1049454175321366676),(357,7379517332449590255641),(359,99517749076101),(363,16040190086),(373,32038674262801896899411984),(374,32038895664264827462058000),(377,3914977999496187675971710406951044),(380,15385071001762416369684),(385,102266460979345),(397,14646976032994075500562),(403,7748474768760792842387),(411,633901773380099974109601497269),(419,13134644785966536564809),(420,170982447177759),(427,104465886920854),(431,2892057),(434,1396149423549374502),(435,968383883329609862),(436,436899747228860438),(437,126035017979635242799374362),(438,7895909108658213396501),(440,562997786539647001),(441,905329640121639065),(442,9298267022916855414939),(444,436896997912944648),(449,1153058409106145334),(461,60477502111792),(464,76473265890690621108625570),(467,9445872497402972487837),(471,869298643609600157),(472,1153060607593291949),(478,7084410015749225414812),(479,720660063086321799),(480,55011511845290074312286233),(481,1135011022027219100),(483,391848905400557593),(484,7748142939086975578280643652861996),(486,35737819299887),(493,2941239),(500,436899747497435206),(501,8412661163496614076548),(502,122609909424262),(505,1000287590675154024491852832804),(512,3726521556306353266717),(514,188022327394355),(515,135802303979684),(522,9445602264933595324561),(525,80273342496835),(527,2150158273491089234892741214019623),(528,22951944259),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(537,874015289628121300379329830921),(538,1459208065542299652),(539,37783027445507277564944445),(540,1459221259950268420),(547,120960037585029),(549,1026932878649892996),(553,14021110831815758454861),(557,12027664488512367419398),(561,999917328669024391),(562,7674714813513627435144),(563,117661167575174),(564,117661570228358),(566,68723839197225),(567,11363649242107861958661),(568,125906229543045),(570,99143871148959455724503044),(571,12819284141),(573,99516071092357),(576,8449545648294411444359),(580,15053020595190753755202),(582,923326993851793540),(583,14967029965),(584,139103590449315),(585,932334193106534532),(587,11363649245956354228265),(588,986377388634980484),(589,4611978777144930369544),(590,119860593524899),(592,136904298913993),(593,307041169708493862060008423452),(594,100067236438153),(597,122113314174702019548659741),(599,15369576611),(600,126035128835749417312296977),(603,1044961022799651021),(604,9187347847901191880864),(609,1013431975908974737),(613,436884902009806879),(615,2251609936497299083896645445173292),(616,76473265944715673285705885),(618,15680227902597896912910),(621,77680605177702377904586888),(625,13423403151),(628,14647043593583743614985),(629,8781663611061588770958),(634,1603411766250586148),(635,1585320401323008017),(637,328793012723458055),(645,562985691240538129),(647,1117016417277452433),(653,1612476690469675081),(656,8043748803320638677191),(657,1333088032106160135),(658,1801489334743490578),(662,1108009218089869447),(663,968374535534575763),(664,1720563081526566934),(674,1540278906819624967),(676,138555177050236),(680,122060220711062),(683,1013428127551529110),(688,15385147558010829815834),(690,9187478466033005797508),(706,9445795929614452318384),(709,1139540462795194525),(713,1139547060267884750),(718,633901773121827541579378098328),(722,15034212566),(724,1031423831812808851),(727,76471679380613994814701730),(733,548888),(737,93997708965067427582124057),(744,1868003),(746,8264573738419761782809),(747,1067478469435760772),(751,13134969048988199067689),(754,16980582625),(755,9445872513347166314664),(765,1724939136999809097),(767,3210062261838185570326),(768,1612349144436236329),(775,1062975419631083684),(780,1445703313504264223),(781,9335065917328211591321),(786,68726859423817),(787,30528587007536722740682793),(788,11843138484485361008665),(789,1987916327822573449789199440216089),(794,1639370194458083372),(795,139103321653272),(802,9076811512392852299977),(804,1135037413527748780),(810,16040706222),(813,74355948493304298996424777),(829,819747495520755752),(831,1927607717301207090),(846,477898053803727406075140784166),(858,262470492037476336092465086468),(861,138555311210682),(868,14020088505352482988085),(869,76473745587109028571832501),(894,1751936540138848260),(895,1396146123605008409),(896,14499438108649850052614),(897,1787965337157812228),(898,108202587359051218980012073),(899,30527885995230375845429289),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(903,968374537346662550),(904,15385147558008749203476),(905,486444288784637993),(906,391853303446970390),(907,262463237560108839246212947972),(908,3547445),(909,163281839251494),(910,1769972931565568044),(911,810733705035423879),(914,1153060607592603709),(915,3547409),(916,106113409425558),(917,109963310866579),(918,589330793883514454853947883652),(919,25636069431),(920,136354073288905),(921,1153060608666992819),(924,3449113),(926,3514649),(927,3547417),(929,1261030437329993745),(930,3318043),(931,3350811),(932,391851654179627039),(933,3514653),(934,3547421),(935,3383583),(936,3514655),(937,3547423),(939,1031445275376517253),(940,139103053660256),(942,4612167959117216260137),(944,3350823),(947,3449129),(948,3481897),(949,968374535937269895),(950,3547433),(951,584376917884796147473245946020),(952,123160269398222),(953,1783483730447679532),(954,16980582632),(955,1819512527466643500),(956,1842030525603495980),(957,14794766178158820032578),(958,110511187476613),(959,12130544221903226470881691335905116169),(960,14942340130748496445506),(962,7083941577608518770713),(963,1391681010844213277),(966,9445872504002324045969),(967,22065294563952729677660177),(969,3137847),(972,3547447),(973,15237560094622271291418),(974,1878068121400131634),(975,193520556793885),(977,1121518367771648162),(982,1139534415212748953),(984,3547457),(985,3252549),(986,6652877960071084024494451570294788),(987,3252551),(988,175926223011871),(989,3318085),(991,7181353014),(992,562980192541466649),(993,3318109),(996,62870636594536924620898437),(997,3481929),(998,76170591758966841065111705),(1000,139104933036201),(1001,80273342496875),(1002,14610298737421724516418),(1003,114912388505734),(1004,1026900988382969956),(1005,900800198816596040),(1006,864771401797632064),(1007,1134987379439861884),(1008,4575283464424686755886),(1009,963850593599782998),(1010,227054990114838),(1012,3449175),(1014,23019364414),(1016,819735405523927094),(1017,684627416702812184),(1018,4237626170582651432904893260144566382616428548),(1019,307041169708493860410606764060),(1020,1008886589873487968),(1022,193520556695625),(1027,3514721),(1028,657604719426961424),(1031,3416421),(1032,3449189),(1033,3481957),(1036,2941225),(1038,3449191),(1039,3481959),(1042,32947139744644019507281964),(1043,633899657759821052573258219695),(1044,269902968788186869195566759980),(1046,140754468692168),(1047,196264503443464),(1048,36875853429412795251048468),(1049,77682671420237203461447816),(1050,4422080338314117699579800034803847),(1051,14020390286112150470763),(1052,215421213909605466986906886161),(1053,10939998260),(1054,16712007907),(1055,9335065921724982919302),(1057,436896997980028950),(1058,1134992872366907445),(1063,3137893),(1064,7139717697535322551235190590914604),(1072,5903647235698736742416),(1073,116010624778388),(1074,51178016225478991900676069276831260692),(1075,756683907134595081),(1079,125908041670792),(1082,17614096554156082120614521895129235460),(1087,118210789040263),(1093,139104932896988),(1094,125909182521480),(1100,1387177408666705956),(1104,110513066672275),(1105,139103053307932),(1111,122060220211335),(1117,25636585551),(1120,1441187618577784849),(1127,80273342496798),(1132,574473397017020715468198314121),(1135,1139528916379541661),(1137,9482513769128321556613),(1139,5192871331931180512407868379775136),(1141,1441220604597739537),(1143,9187491968584946090036),(1144,136354073264332),(1145,139101174259764),(1146,7268841412844082880644),(1147,981899631423717575),(1149,14021128846212858257453),(1151,125357748822163),(1152,1396163716931960863),(1153,75264044851100023598153878),(1154,89618586804285),(1155,17181909161),(1156,125908511432852),(1157,616568796120533404698165125145),(1158,1116993323170717828),(1159,9150490364358582894632),(1161,9445746393866841890961),(1167,7933000772233076678681),(1173,188022595969097),(1179,2150098845719447346883892655210500),(1185,10920927390935567114248),(1187,1459208065542299657),(1189,1491011),(1190,562997785868541983),(1196,481940690163900457),(1200,3579082721600297181204),(1210,99516809379987),(1212,1540281106178498585),(1214,1013420430365892744),(1216,59152694578462176571797440854736879652),(1220,136349240836228),(1222,56826646978078644729682147108987281412),(1227,2535563670948496279326200072478766),(1233,15089828501747556081668),(1238,1711436585125765173),(1242,12101519029247312207942),(1246,125908846616709),(1248,1819512527936544812),(1250,123622995624126564679229460),(1251,188022327492681),(1252,56826646978078644877256095849836298284),(1253,77380550659309888631046255),(1254,76473782579684604398510133),(1255,4612140932571649646633),(1256,1107989974220185750),(1257,25636610110),(1258,210015109963807),(1259,70126147137333933349601433),(1260,136904567234743),(1261,391851652166107156),(1262,391851652166107144),(1263,869294245831483545),(1264,3383639),(1265,2810185),(1266,391853304319229960),(1267,3383607),(1268,2951807853050911178760),(1269,2287643992258225815572),(1270,3416445),(1271,209463475404880),(1272,4612235516962065317968),(1273,563017030879158364),(1274,563017030409396301),(1276,4612235513111626752041),(1277,1153060607929049303),(1278,66498963579883003948712076),(1279,30528586917451534442930201),(1280,47830433693715),(1281,194067963502614),(1282,1612482187423916111),(1283,188022327238678),(1284,16846127252),(1285,1153060608667254932),(1286,1396149973036736534),(1287,11437373172956055117855),(1288,3383679),(1289,563017030878871612),(1290,68725651259452),(1291,115462211010693),(1292,115462211281029),(1293,138002199650437),(1294,11363757328498918924313),(1295,11363568183911840456729),(1296,1540278906014392345),(1297,1135030266232430748),(1298,1153060609405583580),(1299,196819964174406),(1300,120960373399705),(1301,176478126530639),(1303,67077592064092),(1304,25703489616),(1305,64987179143083960426365063),(1306,495451490187100233),(1307,2548021),(1308,140754200109225),(1309,136904768520340),(1310,8707894651363880632489),(1311,436899747228958790),(1312,9113718503640625643673),(1313,436893148682518559),(1314,250083535267882063511752671273),(1315,235851754471504),(1316,8412724226537056411780),(1317,1860180166660776015),(1318,138003474841748),(1319,32038895664264827327799312),(1320,123709152665801),(1321,210014908719159),(1322,3137857),(1323,1153045214564942031),(1324,17181909193),(1326,84122639171612),(1327,135802303979668),(1328,89464237222577361268318233),(1329,112713432014996),(1330,1153027620096778400),(1331,228700096462856),(1332,1153045214430568608),(1333,756688860037414952),(1334,16712007863),(1335,136902688039081),(1336,136349710721076),(1337,1153060608197492924),(1338,30528070408617471045214230),(1340,262470492037476332793191841836),(1341,17181909207),(1342,17181909175),(1343,12617949331),(1344,136905708085417),(1345,7933005284632488460420),(1346,9445872513898734166197),(1347,14765711508),(1348,3137879),(1349,107605761594955099728486405),(1350,140754468380829),(1351,262463237744544753136515039236),(1352,139102315061396),(1353,13134536697924534214661),(1354,9445602263833949544608),(1355,3416373),(1356,1153060606586363965),(1357,47832447000583),(1358,112713432014995),(1359,1396151622304178214),(1360,963817602948472855),(1361,138003139313814),(1362,562985690300932113),(1364,7895931627206777421888),(1365,1121502421430075528),(1366,139099160182836),(1367,1603336997244936233),(1368,3383655),(1369,1153027619224346784),(1370,25636331582),(1371,116010759012502),(1372,30528070485189111212056617),(1373,9445872500154973159629),(1374,16040648878),(1375,633895426113624041646550417544),(1376,1117002668414541833),(1377,1153060609405452476),(1378,175926222905385),(1380,689133764974657566),(1381,633901471001066607665733009607),(1382,136903627399292),(1383,905329639316308121),(1384,9445872482559699689625),(1385,292766964819312678),(1386,1135012671898640540),(1387,37783433305389451108917273),(1388,1607853794636169276),(1389,37783433282875301464260644),(1390,37783433282875301464145940),(1391,1711436584387518493),(1392,7895855029177391915049),(1393,1878122549037973564),(1394,135254830145686),(1395,1396151622304153638),(1396,226503757905980),(1397,563000535318773820),(1398,1337602078234935316),(1399,16712122597),(1400,905311496569036933),(1401,9335083925129450070164),(1402,1044961022799585444),(1403,14942159953224739758086),(1404,2398324456702160977949),(1405,123705931047065),(1407,175926222913567),(1408,3449161),(1409,436893149219553288),(1410,3579082725450735730696),(1411,436893149219569672),(1412,549473243091058726),(1413,1139514621721690274),(1414,1711498158918287420),(1415,563017030140919868),(1416,1855551774141546556),(1417,1387141674270367780),(1418,1603349094557589540),(1419,100617461989524),(1420,9335097462319832735945),(1421,175926222970928),(1422,1396149973036736550),(1423,13134536697924198768681),(1424,67076719607870),(1425,549492486222389279),(1426,9335083936125573103778),(1427,3514711),(1428,1067478469435760787),(1429,77380587570808036982833302),(1430,1153060606586691772),(1431,208915598639164),(1432,562980193346830367),(1433,9187347844051626098845),(1434,436899745752399932),(1435,4612235510912603635741),(1436,4611978786491584626724),(1437,292766964819337236),(1438,77380550686333686760734924),(1439,56826646970648284337075241601200218116),(1440,4612235516959917588540),(1441,4612235516959917514800),(1442,562985691240636454),(1443,33249186560958607852298265),(1444,391851652568784904),(1445,139103321989273),(1446,105011749855324),(1447,2695465),(1449,1153027620096827559),(1450,77380550686333686760472748),(1451,1261030437330010129),(1452,15238334711007990431784),(1454,14020088513049064480837),(1455,137455463973027),(1456,103366375415972),(1457,549499631839928358),(1458,869298644079460514),(1459,851279847053607069),(1460,8560226109437798326405),(1461,2531609),(1462,1071986468787331217),(1463,3726548577903312142344),(1464,103366375415941),(1465,99517749108884),(1466,196820836663334),(1467,227053513662486),(1468,495451488509157417),(1469,154487894016080),(1470,11437260579116140453913),(1471,25636094003),(1472,14765711381),(1473,2287643984011888607240),(1474,7932987261437885997188),(1475,170982246301758),(1476,421967748591690496340042742049644080152580),(1477,139104865722574),(1478,100061396803607),(1479,30528070408622419048865812),(1480,1002816059322052934992117514246),(1481,1396146124611723286),(1482,153940822007830),(1483,1153058405952585881),(1484,14093623317),(1485,1010196854899879905402200621122),(1486,3210012722241009295368),(1487,636371608423528090519278395540),(1488,1261048030589820950),(1489,563000535318757431),(1490,1261037034399662085),(1491,10920927384338228887560),(1492,126035128835757662777286697),(1493,15790975927630359339028),(1494,1860034479759220777),(1495,89464237222577360865640473),(1496,1126035161940942995),(1497,47522050972915565068371924547673440273),(1498,9335174028461703037104),(1499,16979828883),(1500,9445872507300859060397),(1501,563017030140600349),(1502,139103322161238),(1503,562980193548156959),(1504,905316444572688532),(1505,7084252354570109820981),(1506,76169411045732989051043988),(1507,26296424243129542303277076),(1508,549492487027695647),(1509,1032535088169139764695795048484),(1510,1008859098927800343),(1511,14430011540),(1513,1139516820879220905),(1514,210014908719135),(1515,1153060609606516909),(1516,2398324448454548594696),(1517,163279154610184),(1518,10920801280799883444249),(1519,8228238763155584000133),(1520,1108003168359571608),(1521,188022327418902),(1522,1860047125082587158),(1523,77378373754332164943773841),(1524,1261089810957910024),(1525,2150128559605231334346751075393563),(1526,136905708339425),(1527,12886466733),(1528,117657945956485),(1529,136904298913985),(1530,118210789040275),(1531,135254360244374),(1532,1117010917370028164),(1533,136904298733751),(1534,1950072384023330824),(1535,136905708314825),(1537,77379554359460933263442077),(1538,105016045519022),(1539,74356280534697629862477956),(1540,1612482187222589519),(1541,4095582550115855319084),(1542,495449291499429910),(1543,11363757329598631878681),(1544,815249399827603589),(1545,77378373722796522057474193),(1546,99517749035161),(1547,14647106643980540108804),(1548,391853303446970393),(1549,1153060609605869629),(1550,153933305790469),(1551,1153045214095073440),(1552,47522050948155554692703369871835144196),(1553,7416370328337436999816),(1554,87971199107205),(1555,115458989695109),(1556,135800424702085),(1557,103366241173657),(1558,68009752068149049088393352),(1559,7084369465202650300469),(1560,9445602263833748193440),(1561,77378373745326065200660625),(1562,1153060608667295932),(1563,1121523862712123545),(1564,1153060609606852796),(1566,115461875736729),(1567,122060220711091),(1568,118210654806169),(1569,3166850113202627131669033295454382120826470417),(1570,1013430327111630998),(1571,140754200477897),(1572,9445602261084834906272),(1573,11363757328498919055401),(1574,1153027619627049120),(1575,1153058406689931318),(1576,563000535318757407),(1577,68723839303711),(1578,6678523079537558298685),(1579,1108016912255041711),(1580,1107986125795221654),(1581,1153060607593316540),(1582,76473819180408546650243222),(1583,170981440921638),(1584,117659959222405),(1585,8043748802220925706402),(1586,562985691710455856),(1587,1612344197774909478),(1588,4501397412237050896409),(1589,4612077876679308206102),(1590,9076662876011016405140),(1591,1860034478551121942),(1592,1121500773102297223),(1593,1153045213155139729),(1594,139103322128532),(1595,1139516821281816738),(1596,7379517332448382099481),(1597,562985691576139807),(1598,210015110414398),(1599,210015110045727),(1600,9297978754048064987190),(1601,1135007169977704471),(1603,963869838073323654),(1604,125355601207437),(1605,1540278906014343187),(1606,140754200363223),(1607,140754200363191),(1608,16712007895),(1609,16711950537),(1610,1540278906215718937),(1611,26296534923593984560586772),(1612,30528587007530124731269128),(1613,1153060608666992797),(1614,136343133036567),(1615,12101519016052702519301),(1616,436884901539864605),(1617,1540278906215669779),(1618,563003284097769503),(1619,1445681871416770596),(1620,106115154485405),(1622,103366241173637),(1624,15385147566807594008612),(1625,77380587534779238151790760),(1626,869296994543485073),(1627,14647012062339038109700),(1628,9187347844051626074265),(1629,1261030437598470149),(1630,1612349146516611113),(1631,14429167637),(1632,68725987049534),(1633,108313439338637),(1634,11400542731354994188292),(1635,14647012049144898576388),(1636,9445872497403442348194),(1637,10920801284648174125081),(1638,120960373399709),(1639,139102315258013),(1640,77380587633839737786450082),(1641,1612342547366469673),(1642,7674777890300112208007),(1643,16643514423),(1644,23624130657),(1645,139103322087625),(1646,16643530815),(1647,1116961433574932545),(1648,120960373399685),(1649,140754199961769),(1650,28455157870),(1651,2213847999418284015624),(1652,62871559003799854209179781),(1653,25636069407),(1654,30528992813381748808515604),(1655,11437260579116945760281),(1656,1724912744223948822),(1657,208924121587772),(1658,1116922946909315080),(1659,120960708944029),(1661,28790497372),(1662,74357129229057802105979026),(1663,210014908588079),(1664,25635987503),(1665,9187509969790390550692),(1666,66498852615649448935235592),(1667,1116992765897678856),(1668,1441187619047645213),(1669,1044947826713690286),(1670,8597128604234179584148),(1671,2804229396311583113222),(1672,26296830094016060927975446),(1673,123708548292741),(1674,193528475688981),(1675,8265109703064537825376),(1677,23623114829),(1678,227065795158071),(1679,196819158228999),(1680,1612349146516873289),(1681,1139516820879220884),(1682,195720318328900),(1683,262470492037476332790507159556),(1684,1153060607593193645),(1685,119696643127111071534956573),(1686,75264081897717705106325636),(1687,168797668150216573936684183442075429158916),(1688,3129451),(1689,68725987049532),(1690,846776247694688403),(1691,5801467372029653294544076086099986),(1692,8707908163813708087502),(1693,120960709066900),(1694,12101424440460527869977),(1695,1441187617906696221),(1696,188022327025683),(1697,175930249584699),(1699,108312969494662),(1700,9335119979764321132676),(1701,1333088032240345093),(1702,10920927381589449711621),(1703,9297974246605583335548),(1704,1771072098453726330888),(1705,1720568578346590287),(1707,986396082614501511),(1708,11437229051169768464409),(1709,1950081180317696017),(1710,7748321630426986422324),(1711,436899743067717640),(1712,14905446628855839596585),(1713,981902380337037398),(1714,9445602263833748308143),(1716,67074571862047),(1717,1026936177184374916),(1718,9150584977888808198276),(1719,968389382095954055),(1720,210560839303228),(1721,67074571878460),(1722,549474892828336157),(1723,8296213653172345526844703732006918),(1724,1153027619290603581),(1725,123708548587677),(1726,1153060608197230779),(1727,9187523464094249156694),(1728,124807321936022),(1729,8412697197792869286036),(1730,16980582615),(1732,193522435891229),(1733,106115355779234),(1734,123708212748441),(1735,16711868609),(1736,9445602263833278390417),(1737,3579028678404768735254),(1738,436893145997934600),(1739,63475837468670134038831197),(1740,869294244891959444),(1741,1153027620096680081),(1742,2398355985748178911254),(1743,118210990350469),(1744,1044945627757289607),(1745,60477501997087),(1746,2398355982998930006038),(1747,13154820243),(1748,16712122569),(1749,16711868617),(1750,16712122561),(1751,193528073035868),(1752,25636610158),(1753,1441187618913361937),(1754,815249400767201437),(1755,30528587007531224846876694),(1756,14020088513050138124341),(1757,131405062922374),(1758,138555311210687),(1759,16712007873),(1760,16711753921),(1761,193520556646417),(1762,83568722632727),(1763,87971198992517),(1764,139104932864215),(1765,8154397739816322244744),(1766,905323041642455173),(1767,125909182554260),(1768,1139548160517742812),(1769,1441241495318749232),(1770,139103322013844),(1771,1153060609606852828),(1772,1139516820879065248),(1773,103366241026201),(1774,815239503753060485),(1775,968374535937269908),(1776,436896997980053512),(1777,9076622340863711936647),(1778,127556302217379),(1779,436899747228958742),(1780,1139536614907412668),(1781,68725986730013),(1782,76471679385118692879810695),(1783,563003283896442909),(1784,563003285909954620),(1785,815239503753126021),(1786,16980582646),(1787,968374535467376775),(1788,7785431311701242953865),(1789,436896997980053526),(1790,1153045214363574432),(1791,9076766473647127969926),(1792,968361891083649159),(1793,995348849801969686),(1794,1724926489730007071),(1795,87971199090823),(1796,4501446954581060010003),(1797,932334193576419462),(1798,4612122918174616682518),(1799,8412539555860442194052),(1800,8412530547011919970436),(1801,227054990204966),(1802,6493974569610265034833),(1803,3579060207452061687830),(1804,140754200477925),(1805,5903665252851260727429),(1806,139104933036261),(1807,2398315440155648008200),(1808,118210654445701),(1809,77380587570808584925880382),(1810,139104932782273),(1811,1153060609606557853),(1812,495449840919560214),(1813,1607818055877165076),(1814,9445795937860856701104),(1815,16711950519),(1817,14765711556),(1818,1013416029299310728),(1819,125908847050953),(1820,869299743725363377),(1821,9445795938959898312873),(1822,139104932921559),(1823,195720318328868),(1824,436899747497435158),(1825,563003285842878486),(1827,14765670533),(1828,887312492832915590),(1829,10330568524685056909337),(1830,188570606690326),(1831,9335174025162362724533),(1832,1153045214564942025),(1833,120959769223301),(1834,1153051262549876912),(1835,1711436584052072477),(1836,1603336997177827369),(1837,1013431426019033128),(1838,123709488013469),(1840,120960708747417),(1841,84633957858852359148658713),(1842,262470492037476332793527459884),(1843,125908175888532),(1844,1139548160517439645),(1845,999917328803684502),(1846,13208323668172058583081),(1848,1108003719927685270),(1849,139104932520105),(1850,3579082717203190243353),(1851,139102650605716),(1852,4611978786491718869014),(1853,14094540948),(1854,563000535318519837),(1855,7121267470701176307860),(1856,1878056574447427625),(1857,1116979029519540358),(1858,1441187619047546897),(1859,210015110045751),(1860,123709152592029),(1861,16712122593),(1862,391851654850732073),(1863,1396146124611641369),(1864,1153045214430175377),(1866,1108007568553951367),(1867,122608030015634),(1868,1441187618577842207),(1869,11806479192864413949969),(1870,2287643990609361059862),(1871,1135044010865295414),(1872,1139538264443338916),(1873,1108003719927357575),(1874,1139541011276013700),(1875,1261048029516054545),(1876,16980582601),(1877,9076811512392852299911),(1878,1387141674270367764),(1879,9445872482559699771552),(1880,8412679160296561352741),(1881,139102650998985),(1882,139102315061401),(1883,139102650605721),(1884,1044948926493917320),(1885,1153060607593439420),(1886,138003609215111),(1887,125908846977172),(1888,1031445274437263513),(1889,14765203603),(1890,968373436022988947),(1891,14765236371),(1892,123323420585954960200024130),(1893,125907571515539),(1894,123709823656081),(1895,139104932782249),(1896,2398355981899552555037),(1897,140754468610253),(1898,9445746397715199697049),(1899,1121520017038639249),(1900,391848905400557590),(1901,11437373174605322559513),(1902,1108007568822427783),(1903,9298059812248247607377),(1904,127557107785864),(1905,14130660868559001141284),(1906,1544778657552711748),(1907,60479649742910),(1908,68916188124400893555818644),(1909,1121520016971981000),(1910,125908511482057),(1911,1117020815994978345),(1912,1121518367436030152),(1913,115462211051653),(1914,120960708944025),(1915,125908847091913),(1916,9076622340864584368191),(1917,1108007568822427798),(1918,84122706968709),(1919,122060220588185),(1920,139103590490260),(1921,70126147096801536703266948),(1922,1044958822098567304),(1923,1116946038264397877),(1924,139104933036264),(1925,544759510679549845812714553484),(1926,16712122537),(1927,139103322128580),(1928,108312164221061),(1929,15034212557),(1930,16711606441),(1931,16711688375),(1932,16711983287),(1933,391853303447068703),(1934,16980582583),(1935,1441220604597878837),(1936,1071984268623061157),(1937,136904567349431),(1938,8818588620008420090052),(1939,15238406781245405315094),(1940,1139531664957227170),(1941,9335174033409303806120),(1942,108209707982415902366040070),(1943,100617461989533),(1944,1139540462862344349),(1945,981897982155882520),(1946,99516138307731),(1947,1013429776953188487),(1948,30527775260712291088408584),(1949,77380587633858430155210914),(1950,67073900716079),(1951,135802840621203),(1952,7896021699202881994838),(1953,122060220588179),(1954,9187343340453273714836),(1955,16711950551),(1956,11363649242107862130708),(1957,71637415128336662732808358),(1958,3210003715043230949396),(1959,454911396019486742),(1960,16711753911),(1961,139104932602039),(1962,8191322755910046236806),(1963,8301904128514842706080),(1964,563017030140698653),(1965,864795044384989340),(1966,120959769190533),(1967,824242854582845526),(1968,7895895594564756512854),(1969,7895967656007152246870),(1970,3210003713942242926612),(1971,10920927384338698674184),(1972,87971199082632),(1973,1396149973036736553),(1975,8707908152267560771760),(1976,17181909221),(1977,16711983297),(1978,15385147558008749203492),(1979,136904567349449),(1980,9445795942808659017921),(1981,1013416029299212421),(1982,1337624618357661737),(1983,9335079445721226248392),(1985,1860034478551121945),(1986,454893802491346985),(1987,1540278906014588953),(1988,139103322169540),(1989,1062977070778040357),(1990,15385134050510213890067),(1991,1261037035473543173),(1992,118207768846472),(1993,71939351372300141133873294),(1994,15385039454025036480553),(1995,100617461989529),(1996,227053312335910),(1997,14765711493),(1998,139103322169477),(1999,309518561091926601535249137708),(2000,8117414157133615865989),(2001,15089914069593136472110),(2002,227054990204990),(2003,16980025501),(2004,1783486482448072748),(2005,1771072098453726347272),(2006,8560226109437932413073),(2007,391853303446970399),(2008,8412706204991989809284),(2009,14020088513049668321325),(2010,1585335794821341257),(2011,869283249305419806),(2012,1044949476249747465),(2015,139104933036233),(2016,210023566729366),(2017,9076667379610442629270),(2018,11363487112520941248532),(2019,10920963408737201324040),(2020,983009019209995691254937231378),(2021,1139534414273028249),(2022,391851654179528729),(2023,1139536613296603300),(2026,1139548710005153988),(2028,14765301893),(2029,125909182669001),(2030,125907236135081),(2031,479138343962291101425352960164701283926060),(2033,70126147051756743531069572),(2034,114859759342613973703311405),(2035,37781330178397317089099784),(2036,14905446628856040955950),(2037,6198808639032118452264),(2038,58035486812987758201766036),(2039,195719848296484),(2040,725163654659670032),(2041,26296350424613754543194132),(2043,9445746396615620960409),(2044,62569032400989367489888392),(2045,1031427681043259561),(2046,108209707995926701248151558),(2047,139103053660188),(2048,9445804946159153053865),(2049,77380587377136757714043042),(2050,136905708314817),(2051,869299743725289634),(2052,633893310087611346423683489961),(2053,26296350433634148675690504),(2054,6494042136800291659911),(2055,54408155911284314405404804),(2056,11363685274753373192237),(2057,1013416031312691357),(2058,14094753691269427855407),(2059,262469585527588075255755751428),(2060,1107986125795016852),(2061,4612077876679308206105),(2063,4612077876679644028959),(2064,1261055728110739476),(2065,74356059173768746019111074),(2066,9445746397716005118153),(2067,1139548160047980764),(2068,1540340479806816278),(2069,7121298999746992775313),(2070,16712007905),(2071,16711950505),(2073,16980582569),(2075,125907840344228),(2076,8560253131035562279046),(2077,53881908879382),(2078,2150158273491163044391430960373764),(2079,47833654960135),(2080,1112516666678870180),(2081,391842307055493139),(2082,136905708314793),(2083,9445602257236141539471),(2084,140752589529248),(2085,1153058409173934249),(2086,136904567169207),(2087,32039855025575894636969988),(2088,25636610095),(2089,495431697299791889),(2090,6641530511650326749316),(2091,1261055726500126740),(2092,9445872513895646904477),(2093,1139536612759576738),(2094,16711688361),(2095,1121524412534521910),(2096,9335183030162929844424),(2097,1032519373351505834276999733268),(2098,1153058410315161801),(2099,562997786338320409),(2100,1139547607807819828),(2101,136345280765975),(2102,1117003218775326857),(2103,8560320698774204096645),(2104,3726548576804404535316),(2105,436896997912944662),(2106,136345280520215),(2107,65894242622850078675615876),(2108,250080512621246591017895010326),(2109,86321931657268),(2110,1139516821281841314),(2111,14429757573),(2112,169881795076132),(2113,9445795942808659026095),(2114,292768064666509332),(2115,35738289143859),(2116,35738154885158),(2117,115456917184116823649951788),(2118,391853304118173737),(2119,74356059173766546995822742),(2120,1261055727171215367),(2121,3579028678404768735252),(2122,9445746396615687774361),(2123,131406069620886),(2124,10920801280799883444231),(2125,227060359028809),(2126,9334921796641302454417),(2127,5132036476173130536090726915252366),(2128,547227834528895546174341185669),(2129,1585320400316342301),(2130,8560226109437932413063),(2131,66800826284575312567279752),(2132,121509860581509),(2133,1724912745834659862),(2134,11363757328497979400217),(2135,124809201172684),(2136,3210026231940379811865),(2137,1116928445742751764),(2138,108312969576589),(2139,76473745677187067761393736),(2140,16711983329),(2141,14906410421716555104300),(2142,515044718533180521813973803150),(2143,1108009218089869462),(2144,1121520017173348559),(2145,3579060207449779937300),(2146,120410617389204),(2147,1044961022799741061),(2148,135252212474006),(2149,1441235448004837400),(2150,67405252188283597323616392),(2151,14094852839731938992150),(2152,136354543149262),(2153,1139548711078707401),(2154,292766964684939284),(2155,195728975372324),(2156,14905446628856040898589),(2157,1026935627428962436),(2158,14765432979),(2159,1387141674538803220),(2160,139104932782281),(2161,139104060448956),(2162,1116979029250982020),(2163,11807303351597028188180),(2164,20871856190),(2165,1116978473051824149),(2166,125908712800453),(2167,1860034479222153238),(2168,68723839303735),(2169,14906410421716555104297),(2170,188022595969046),(2171,1396146124611772457),(2172,136904567431383),(2173,16980385952),(2174,11363649245956488470569),(2175,1116946038264340509),(2176,75263934175143029258846365),(2178,14765744324),(2179,16980336836),(2180,123151745474615),(2182,11474329707649832394781),(2183,9445804952207943655600),(2184,2213857015963387609108),(2185,51177326549277879107529656045695811590),(2186,68723839262749),(2187,3210003713942108708886),(2188,1860020734655897641),(2189,15089733919008555704326),(2190,84122638991388),(2191,168797668231353639991157475904853425307652),(2192,1010191112170163810792387452994),(2193,210014103265311),(2194,74357276821027540949966995),(2195,65894242622850079749456006),(2197,12101455965657785245721),(2198,1860034479759302687),(2199,15238019463983017828417),(2200,14094852751220179001366),(2201,2150098845719558013830939430526982),(2202,1044949476249731207),(2203,119860794826885),(2204,122406174444903459155230726),(2205,188022327025671),(2206,1153060607593242805),(2207,1585320401323024457),(2208,918838238302544004),(2209,17249050688),(2211,118209782268051),(2212,136902151168169),(2214,154487893975119),(2215,123709756448921),(2218,9298127371192272715900),(2219,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676426 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16be18383ad0b5d 0x1e963778b971349 0x1e92401ca731965 0x186e47e861b04ba) (w 0x29943d2c1df04b9 0xc1c4738b5490d3 0x23fc7b148858752 0x1824091825d1c6a)) (q (w 0x2acc16a8acf110a 0x21a45b287a5082e 0x1e96183861b11fa 0x1e963d286f904b9) (w 0x8b43cc876d04a5 0x94e1d086d4845b 0x389a434cb6501b1 0x144c8044885949a))) (q (q (w 0xb9405482a0914f 0x203c318829b0406 0xa6e1d680d88153 0x353a150c4a916b9) (w 0x3aac00a42e5822e 0x352c003452d8a5a 0x1ad601486b4918f 0x31b2472c6ed1575)) (q (w 0x281c6ce48e78d0a 0x9405649179c9a 0x111a012c29f034e 0x5d46ee40ad8b1a) (w 0x2c7488688b0834f 0x104420c83c503a2 0x3e1416d801f06f6 0x36214fc9210466)))) (q (q (q (w 0x184c14f8447972e 0x1bd435386051326 0x1a7214fcf17129e 0x3e14119801f05b6) (w 0xa7a34ec6ab0622 0x5cc4e8429f9b82 0xc74204840d0676 0x266a204c69914fa)) (q (w 0x24842f382330f82 0x253c46886a70c26 0xeb42d784189263 0x17e62fc8f869267) (w 0x284a49ac07505d9 0x8cc83c49398d56 0x24f607f8a8e9277 0xa6487b83651269))) (q (q (w 0x170c00f82550c3a 0x81c3898f851efa 0x3daa1b2c2330622 0x23422e1c3110b86) (w 0x234249ac2330f82 0xd944c9493f8272 0x370444749418c0a 0x25b6671894e928b)) (q (w 0x41437a83971d5a 0x14416682489307 0xdec55582690822 0xc44198832f03fa) (w 0x260c4cd8e73129e 0x41430983070dea 0x41449f816a8493 0x9244b6878b0e7a))))) (q (q (q (q (w 0x1a0471342498dea 0xa3a49fc6f51e12 0x263c4a7814107be 0x24fc4cd8c8d19c6) (w 0x184c12488b111a2 0x25044a742498dea 0x92449083f114fa 0x3a3a124c6f50d4e)) (q (w 0x4204856493f8692 0x370412449418c5a 0x2c82124c29f128a 0x24c24b6cde70cea) (w 0x370437a894514fa 0x92612480d9053e 0x24ea3c3c7872159 0x177c29e49318622))) (q (q (w 0x11f22efc5710d7e 0x39245e7493b88be 0x260e18a8f8c928b 0x19224c2c5911d8d) (w 0x149c52844c18982 0xa3622e828c93a3 0xd5a4fbcc4901b1 0x318a509c051009e)) (q (w 0x1a6c0ab8bf5217e 0x29362d08e50945b 0x36252dc30b1859 0x334406c4a659952) (w 0x2f4c1d6880294ef 0x2ca478543ad8dde 0x1a2c2b683770a76 0xa7419a41bf837e)))) (q (q (q (w 0xdde1f08a78853b 0x14dc86e8fd90851 0x14ac0ae90188adb 0xa8c44e48038d0a) (w 0x2aae0178492954f 0x3e7a559cd1b0fed 0x1e841f14abb8af2 0x329446443e38e3a)) (q (w 0x1e8608388748e3b 0x1c643f484050659 0x10166d8885b10aa 0x21d65628fe921e5) (w 0x21f2563cca511a5 0x1ba44fd4afd994a 0x2d4633b8db89653 0x23525adc5491361))) (q (q (w 0x177a5aec38b18a6 0x203c65882f901f6 0x35047e442f9840e 0x16562ca86da8bbf) (w 0xcba1c7c38f0ef1 0x17942a44b5196a2 0x81c54b8bca96cb 0x2e5c2b88ba8972f)) (q (w 0x19d47ac80069797 0x1cfc6f38c1d02d6 0x1ffc4f08d411016 0x12406c4bd18b66) (w 0x2afe2898abe8093 0x22a25e9c38b18a5 0x42a47234bf59eb2 0x1f7408a8d6a9803)))))) (q (q (q (q (q (w 0x29544e94c019802 0x2bf444e4a559e3e 0x30b6158864895fb 0x33b261dc3211a69) (w 0x10a2624c311040e 0x32160bd8e1b00fe 0x362654c8630a6d 0x4a46cc48e391c6)) (q (w 0xe2c7564cab81b2 0x32c650889d4995f 0x22d2126c3110499 0x251406c4cb39d6e) (w 0x33461ef8b20928b 0x4312671c28b10f9 0x3cd406c4ced8a52 0xcee19d80d899f3))) (q (q (w 0x36268cc6ab1791 0x2c546dc41238246 0x34d61e78e78962b 0x449a550c1411541) (w 0x13f628384fd1e6e 0x25b2283c00f20ed 0x3fac4974d4587a2 0x4ac7ec88629a9f)) (q (w 0x1a4c7084ce199c2 0x1cfc5f44d559ad6 0x353e6a7891a97d3 0x359e4b283911165) (w 0x35126c3cb770e69 0x4a406c4d458282 0x141e00a85068253 0x2cda6ccc5751c81)))) (q (q (q (w 0x16ca6eec6ab07a2 0x2dac237427d84fa 0x3b9a237c071174a 0x41c23746518ca2) (w 0x10be21787d488df 0x2dae7478a371e91 0x3a3a6f3c24912c5 0x386e0b5873513ce)) (q (w 0x2c52718c93f1195 0x1e2438c8813109a 0x2e8a196c38b065a 0x18b47c54b158ae2) (w 0x2ce61c58b411672 0x39061ca90110d85 0x2d0a722ca6d1291 0x160c8824b438d56))) (q (q (w 0x25d608b89749c9b 0x2a7a72fc3d11cf1 0x182c51d4c5f98be 0x325c4624a3b887e) (w 0x28ec07d8a6b0716 0x3b5a4ecc9d91232 0x110481c41d783ae 0x325e2cd8e5294d7)) (q (w 0x362737ca7d1231 0x14141d043ab8756 0x23141458e6e8743 0x1bd4737ca7b1246) (w 0x396c87685349cf3 0xa3634b828c9cb7 0x3a4e10f83a90671 0x36258ec7991639))))) (q (q (q (q (w 0x43b47194ddb9bb6 0x30360a08c0c9d57 0x36276bc11d14c5 0x32b406c4d979b2e) (w 0x3c263458538995b 0x3c2e20b907d0825 0x3cd64e98e6501e9 0x28de6778a37181d)) (q (w 0x275a5acc45116b1 0x397406c49d7887e 0x353c1c58128981f 0x4302677c91b0d7a) (w 0x14344724e5d8b46 0x5047a2891891cb 0xfa279bce79025e 0xaec4e443e98ae6))) (q (q (w 0x3c7c1ff867d0626 0x1ebc19790e70ae6 0x1cf454b871113c2 0xaee1c587370e6a) (w 0x33bc48d8c531189 0x1c424e4c92f1cf2 0x3c7e39b82bb0af2 0x23127a2cd0d0d49)) (q (w 0x39e448d892f1a32 0x3db64e48a870ae2 0x28fa190c32101b1 0x297c7a24df19be2) (w 0x28fc28e8df106f6 0x37c606c892108a2 0x384635285e91c21 0x28a429e86850d26)))) (q (q (q (w 0x32a606c8ca919c2 0x14f46708e1110c5 0x218e29b86930d0a 0xaec0b84e1181b2) (w 0x1ab42b98b0e8577 0x27645208da89e8b 0x246c65485711be2 0x2f424ecc0d91cf2)) (q (w 0x218a5e8c36908b2 0x220c79b8bd10ae2 0x246c48e80d913b2 0x246c4628ca51cf2) (w 0x3e9457448639cf2 0x114443389e893b3 0x3db4431892290cf 0x362431c92f1392))) (q (q (w 0x18fc87149c996e2 0x2ba609080ac93d3 0x17fa1d8c6ef0761 0xed406c4b71828a) (w 0x85610a80d8876b 0x3624efc9df01b1 0xcf406c43398672 0xe761ce80d8867b)) (q (w 0x3621d4c3a901b1 0xd0406c433f867e 0x4b6194812c8683 0x362088c11101b1) (w 0x47c06c4117822e 0x4ae09580d8823f 0x36210dc21b01b1 0xc7c06c431d863a))))))) (q (q (q (q (q (q (w 0xe8e1d180d8863f 0x3621d2c3a501b1 0x87c06c421d843a 0x286e50d80d8843f) (w 0x89a111c3290445 0xca411442278652 0xee61dc80d88453 0x3621dbc3b701b1)) (q (w 0x2d8406c4a299452 0x20ce41980d896c3 0x3625b3cb6701b1 0x313406c4b17962e) (w 0x30f661e80d897a3 0x362620cc4101b1 0x2f1406c4b7396e6 0x2c2e58580d8978b))) (q (q (w 0x362626cc5901b1 0x2f9c06c4c119822 0xf0e19483c297cf 0x36262ccccf01b1) (w 0x348c06c4c87990e 0x23fe47f80d8999f 0x362450c8a101b1 0x36d406c4a199432)) (q (w 0x31c663880d89a47 0x362481c90301b1 0x33dc06c4db59b9a 0x373676080d899ef) (w 0x3626f8ce4901b1 0x38e406c4a85950a 0x392676280d89c73 0x3623d6c7ad01b1)))) (q (q (q (w 0x305406c42cf859e 0x3b0677480d8982b 0x362762c3291e05 0x3bd406c4d9f9b3e) (w 0x16a62d480d89dd3 0x36277acf2f01b1 0x30dc06c4d299a52 0x97612e80d8986f)) (q (w 0x3626f9cdf301b1 0x1cac06c4a8d951a 0xdce1b980d88e57 0x362203c40701b1) (w 0xca47ad4e0f9c1e 0x317662e80d89e07 0x36208dc11b01b1 0xca48074f2fa032))) (q (q (w 0x3d6e7f680d89e6f 0x3627c0cffb01b1 0x297c06c4f579eae 0x393e72780d894bf) (w 0x3caa7c5cfa701b1 0x41bc06c4f2b8652 0x30ae61580d89f1b 0x3622f3c5e701b1)) (q (w 0xca41de476f8ede 0x3d2e1948f4a877b 0x362520ca4101b1 0xca42ce4337866e) (w 0x3e7e89e80d88b3b 0x362664ccc901b1 0x88406c4c5598aa 0x34b61948d2c8443))))) (q (q (q (q (w 0x3627d3c32920a9 0x437406c43eb87d6 0x343668680d89f77 0x36273fce7f01b1) (w 0x29fc06c4da79b4e 0x1b2e36580d894ff 0x20da5cfcb9f01b1 0x31b406c48378652)) (q (w 0x2bce57980d898db 0x1c7a6abc3291aad 0x11c406c471f8652 0x3ef68a780d888e3) (w 0x3627e8d10101b1 0xa8c06c470f8e1e 0x237e46f80d88547 0x36246cc32911b1))) (q (q (w 0x3e5c06c447b88f6 0x102620480d89f2f 0x362553caa701b1 0x12e406c49339266) (w 0x186e30d80d88973 0x3627a0cf4101b1 0x239c06c47a58f4a 0x30ee61d80d891cf)) (q (w 0x3620d3c1a701b1 0x15b406c42e585ca 0x16be2d780d88adb 0x3f8a1d6c3ad01b1) (w 0x200c06c4fd38652 0x35566aa80d89007 0x362670cce101b1 0x25d406c4ccd999a)))) (q (q (q (w 0x36674980d892eb 0xcfa194c32913ad 0x51469a49d783fa 0x3a4e37b85ca9a6b) (w 0x5f40c080871e81 0x1be48538a689e83 0xcd2534c1df0a26 0x3cac34f4fd783fe)) (q (w 0x3f5461c4fe18c0a 0x35644694fd58c0a 0x3f8e5048e269ab3 0x35663b189e71ab1) (w 0x3dce1258f731d61 0xc441248d591995 0x248a6accf730466 0x3dce37a8d59120e))) (q (q (w 0x269256bc6ab15ad 0xcea7f5c99d17f6 0xdec19f4fed8d26 0xcfa363c6c703fa) (w 0x66a7fac31f0746 0xe041c7419b8ace 0x8c484c8708871f 0x159e1888ad68463)) (q (w 0x23c256bc5a321a1 0x2b7a7fdc563096a 0x43924f7c57d13de 0x1ce42ef50099ca6) (w 0x177e3d387ab13c2 0x177c1fc8d3f1381 0x15ec2ba87810faa 0x1c0c57b8a00a01f)))))) (q (q (q (q (q (w 0xf2c4e087732122 0xfe469f8ac51976 0x2bde8078a2b229a 0x202c3cf8d1b0791) (w 0x1cd439f914d1422 0x2802807cac51a7e 0x403c7e4501181fa 0x40444c389bb0bbe)) (q (w 0x403e33a8f588bbf 0x28444f0812f219d 0x2a5c4f68b50a033 0x2da62208b6896a3) (w 0x407600b89d11459 0x35bc7cd84a11311 0x627cdd01d0a4e 0x155c2a8801701da))) (q (q (w 0x1a047238fa7025a 0xce2076c9d10a4e 0x198c06d9141216a 0x1a1c2a88da100aa) (w 0x144c2968461115e 0x42fc2908554a03b 0x1486322852d02b6 0x65c24e85a10add)) (q (w 0x1a040ad84250aae 0x311400a41978a42 0x78a24ec4610aae 0x39442e386f9203a) (w 0x14d472389d10a26 0x65c24e854d0a4e 0x14847238535025a 0x65e4e88f9b0a4e)))) (q (q (q (w 0x642d080ed1df5 0x447dd80eb0aae 0x1272076c19713a2 0x63c29a842502a6) (w 0x149c0b18f5d0226 0x13ac00a419793a2 0x12140d686570ade 0x1542898e510b8e)) (q (w 0x118424e854d009e 0x65c07689d10a4e 0x394c34b89890d02 0x14840cb80ed022a) (w 0x149c0cb80ed022a 0x149c29b89d11f36 0x270c1ef8a3681db 0x256c45e819791b6))) (q (q (w 0x1b1c2ee41ad9136 0x29e224ec9ed101e 0xc5c11b8beb0ac2 0xd241a686ff0cfa) (w 0x252c24e86310c5e 0x10b40d68c3f098e 0x168c293812f0a72 0x226c4dd857118c6)) (q (w 0x173c2c888bd029e 0x1aac0758909136e 0x236c1ef858f1386 0x64146895b0aae) (w 0x3b42c68a2d0b06 0x2e544be41ad802e 0x1e4439b8b7d125a 0x226c0978c63035a))))) (q (q (q (q (w 0x155c46d83df029e 0x160c00c828d12b6 0x5c076858d145a 0x1be41838e3a835b) (w 0x11fc4578aaa851b 0xf7c5a343178a66 0x256c4db88db125a 0x56c027897d1136)) (q (w 0x155c77684a1035a 0x149c322869b08ba 0xc5c50b84928693 0x56a18bc45d0a4e) (w 0xd2432584eb00aa 0x11742d18557035a 0x56e29386450d36 0x58c231818f062d))) (q (q (w 0x6b407685a302b6 0x3b425090d10a26 0x56e14c829481db 0x20a20d6c1451e9d) (w 0x1b0c45d85790ae6 0x2c5214ac6ab0d8a 0x3a947c4431786f6 0xd2607690e31f3a)) (q (w 0x41c3818d1b0fa9 0x12860ee8df2893b 0x3f1a275c6870679 0x164c2e6452183fe) (w 0x181c2f6452d983e 0x5ea21ec43d0c76 0x3c2a2a6c08702a6 0xe246ce45578dde)))) (q (q (q (w 0xab4111456f8622 0x41042f685390072 0x11d22e3c6830d0a 0x1c2422a8523169e) (w 0x18a2322c07b0f76 0x3fc322887507e6 0xfce03d8ce7020e 0x1ea450889ed0529)) (q (w 0x12b431a42958f4e 0x18a61c586c51b72 0x18a4425880710a1 0x2b146a187791056) (w 0x1aac1f981ff052a 0x8cc5a242958716 0x18a668686a487e7 0x18d63039137090d))) (q (q (w 0x191629c86851b59 0xcf232bc4eb0d45 0x279c54f8ae7061e 0x3182363c2570ec6) (w 0x269a3ddc17f1c5e 0xe241c588b30b2a 0x4843dd459586f6 0x18417486c68f77)) (q (w 0x3d844388031005e 0x38bc4a882330016 0x1b1e3dd80911246 0xbc363864512c9) (w 0x2aba322c7bb0066 0x1da440982550046 0x165487e8789198a 0x8e11987130c5a)))))))) (q (q (q (q (q (q (q (w 0x1bcc0118a7d12a1 0x40bc4cf89231d62 0x29043524023934a 0x111c0918b9f1aaa) (w 0x191447e902f0b2b 0x1652011c9a50046 0x165632288fd0f4a 0x248c00f81f31f09)) (q (w 0x2aa44cf8595205e 0x25947f589510dee 0x42e44d285ad0046 0xf445b14023934a) (w 0x3d8c41941f38466 0xc4459c45958b52 0x269430986ab07a2 0x184c41e89a50b2a))) (q (q (w 0x3c344d24595934a 0x21046588ac88b53 0xb3c1f58b2f1d82 0x1a1c3428c550246) (w 0x35744b285950b52 0x8c2d48685133a 0x2594011899d158e 0x165648389a4859f)) (q (w 0x1a9c32b86850581 0x16522d4c1230d46 0x40cc4d342cf859e 0x2692167c9a5059e) (w 0xb3e16789511e2a 0x26922cac6a31349 0x267a167c2cf20ba 0x3dac88686459fc2)))) (q (q (q (w 0x1bac16789230c36 0x744459861b934a 0x23047cc87a68caf 0x248c119865712ca) (w 0x1b9c2234657859e 0x25944598ca10d8f 0x195c43881db039e 0x267416789a507be)) (q (w 0x3c744a846578046 0x195e4d389a50cae 0x27bc37bc4f90491 0x7440ed88b310e2) (w 0x195c4d28ac712ca 0x2b823d2c023133a 0xdec6448c6501b6 0x7344e48b17017a))) (q (q (w 0x4bc7af817302ea 0x181433086631206 0x216c3a986a30d4a 0x10244b283d513a6) (w 0x1e9432b82cf1246 0x16d205ec9a50d32 0x22cc438857d0dee 0x201c4d281d103b6)) (q (w 0x2f44a889d510b2 0x198e011899d0cae 0x422443881cf1acd 0x1ec433189651182) (w 0x254411989d510b6 0xb3c4918657017a 0x3c744d240bd91a6 0x2abc01480428caf))))) (q (q (q (q (w 0x1914014c3111e92 0x203c3b4881f0dce 0x2a7c3c88795152e 0x269432b89510466) (w 0x269a021c2cf1246 0x8c4ce8043158e 0x2b1469f81f08087 0x1b1c4d341f187f2)) (q (w 0x19164d28043059e 0x15c42be8a5d1c21 0x26941678023133a 0x32c3298f928caf) (w 0x28c2338d630a0a 0x381c5b38599034e 0x33b4708817d0306 0xb3c01188fd1bb6))) (q (q (w 0x10c83d89a5017a 0x8cc56941a788d6 0x10c187831d12a2 0xfc46b382cf1246) (w 0x383a233c1a70c8a 0xb3c02180bd1822 0x119c4d2869915de 0x119c5d1895088cf)) (q (w 0x195c1f881a71ace 0x42aa0d3c0430c8a 0x25441ea89d50466 0x36d40978f5f1592) (w 0x19140d3898f1e82 0x10c05e82cf1246 0x269416784468087 0x69e4b289a50dea)))) (q (q (q (w 0x1a744cf44678086 0x3c5c35389510c0a 0x2f416789230dea 0x2694021896508ce) (w 0x186c1e28f0a88cf 0x254437580bd11fa 0x259423389a71ea6 0x1062233c9a50086)) (q (w 0x277c1d5831f1b16 0x44643b1461b8dea 0x1e42098257078a 0xc2c6c58871073e) (w 0x104e11988fd05b6 0x104c5688bbf134d 0x254446982330c36 0x23f412486f51972))) (q (q (w 0x259405e82cf1246 0x119c45989a50086 0x248c6ac89a48087 0x47473340bd92a2) (w 0x104e62888da859f 0x2572233d0ff1179 0x21ba30dc8a9072e 0x191676584af1bf2)) (q (w 0x2eaa32bc4b50b3d 0x15f4331c397148e 0x182c4e189af117a 0x3afc07d84ed0652) (w 0x14a432284fd0cae 0x1cc2194c4af1d96 0x191429486851502 0x47451d87308c17)))))) (q (q (q (q (q (w 0x182c29486450652 0x195e26b800e8653 0x1a761cb857d0e21 0x120c7628b190cad) (w 0x10fc19486070d1e 0x14a425786451bf2 0x141a194c60b1d96 0xca46e684b509fe)) (q (w 0xca676585290c8a 0x26bc45e89ef1385 0x22f433189c28c17 0x21c2134645935e) (w 0x34b232bc48708fa 0x26242158483013a 0x30f476584af084e 0x181c1948ef3087e))) (q (q (w 0x28e43328f368cc7 0x171c35246659fba 0x3bcc32b8c3d0cca 0x17419484af1d96) (w 0x10fc30380870906 0x199407d86448ccb 0x30f433180150b0e 0x13b42b88e67059e)) (q (w 0x13fc2898e37096a 0xca477986070cae 0xb3e257843f1d96 0x167c85786391a71) (w 0x22f41cb8d328653 0x197451c89c3135e 0x191621f8513147a 0x311c4e18deb1179)))) (q (q (q (w 0xe5c80546578cba 0x226c4e188bd12b6 0x7f412d8bff06ba 0x18416786570c1e) (w 0x183e35289a484b7 0xe5c4b38ba312a5 0x26c445a824914de 0x11ac307825b135e)) (q (w 0x191434185130c0e 0x27c7d380ef0aa2 0x161c733802f025a 0x13fc19485290ac6) (w 0x11f425a85130a2e 0x181c167843f0906 0x441c19440ef8ae2 0x3bb4303843f1d66))) (q (q (w 0x12d637c88a684b7 0x784733802f013d 0xfb425a85cb11b2 0x144c30382cf087e) (w 0x399a04fc6f9111a 0x10fc04a802f11b2 0x12d6130822287db 0x13b432e8c8d0c15)) (q (w 0xbc01c84870bea 0x3b44848607087e 0x22f42b3895a8b97 0x3d0c44d89c3135e) (w 0x12bc2e584270aca 0x15960768909059e 0x167c81b81fd0f0d 0x26bc076825b0ac6))))) (q (q (q (q (w 0x2ffc44d89c3117a 0x3b412d85650a96 0x1b2212dc0ef059e 0x1c64335884d0c5a) (w 0x25bc11190ad04c2 0x288c270809f1e42 0x40e4234847907da 0x3bc2b88607087e)) (q (w 0x22f4167889b04b6 0x19aa130c9c303fa 0x138481c8f21096a 0x18e45c587310072) (w 0x10fc13091071e02 0x98612d80ef0c0e 0x1aac4298bd511b5 0xe5c08285710e22))) (q (q (w 0x270c511809f12de 0x22f41308fcf08d2 0x3bc167843f1136 0x171c623409f84b6) (w 0x181c21f902f0de6 0x18e4373866684c3 0x11e427082611446 0x96c04f903908d2)) (q (w 0x27e303843f01de 0x22421e888d0b3d 0x399c7808fd30d1e 0x27c004871f1aae) (w 0x27e30382cf087e 0x1a3c29590c70259 0x10fc04f85350a7a 0x5204fc607059e)))) (q (q (q (w 0x10a421e80891d72 0x3b1c34785291d8a 0x10fc2578535137a 0x1202077c09f0c0e) (w 0x141c762842909fe 0x181c21f84af0a56 0x5427f893a84b7 0x197452c898884c3)) (q (w 0x109c215847d0bda 0x12bc12d8e67022a 0x3bc2cc858904c2 0x96e21f8607013e) (w 0x162412d83ed0c69 0x181c21f809f01de 0x9847c68492813f 0x399c676868f0a0e))) (q (q (w 0x181c257812914c6 0x3be21f809f1b4e 0x11f429a85130651 0x109c24684930852) (w 0x27c6d38607095e 0x44d2077c0ef087e 0x286212dc2610a12 0x3ba130cf8d0d1e)) (q (w 0x27c130843f04b6 0xd7c81040ef8c0e 0x226c4d7895b0b72 0x2542194c2cf0c1e) (w 0xca21f6cb8d1542 0x399c07d8fdb180e 0x1a4489a84ed0ae2 0x98424c86831d2a))))))) (q (q (q (q (q (q (w 0x158c6d384af0c0e 0x14a421f809f0a6a 0x181c34186a501de 0x10f65bd87428653) (w 0x243c44d89af10ee 0x1a0c35283290906 0x399c07d8fdb059e 0x13b429485350ae2)) (q (w 0x3bc24c91350a2e 0x27c6d384af04c2 0x226a194c43f0c0e 0x26bc43b892d087a) (w 0x17b410e865d14b2 0x13b428b832915ea 0x14d407d8571226a 0x3f6c29484991cce))) (q (q (w 0x27c6d3826101de 0x181c167843f095e 0x14ac2948506813f 0x3e0c8988f8681df) (w 0x98650889e10282 0xca636790831615 0xffa21ec6530cd5 0x2844298443f84f2)) (q (w 0x424488d447993c2 0x1da42914481938a 0x120e240870d0e76 0x1dda25ac21f067d) (w 0x16ca270c7090e5e 0x361449645078ae6 0x246c62888c48a13 0x16446a78571125e)))) (q (q (q (w 0x3db449288e10f46 0x14c6284892d1cf2 0x360c4e98cef1ae1 0x23141ea85a11cb6) (w 0x39e448d85310b46 0x2494076892f0a4e 0x142649685091eda 0x219a298c1231951)) (q (w 0x171449084ed0a32 0x248c09d86f31ca2 0x152e462892d0a12 0xf3e1e781450add) (w 0x22941e78e2f1231 0x152c441853103a6 0x14244918e791236 0x17221e7c8c5125a))) (q (q (w 0xf3e49683cf0de6 0x246c2c88d4f18a5 0x163c497892d1cf2 0x1621e7c8c5079e) (w 0x3efc34f85318c0a 0x159634c854b8dce 0x142449180c91232 0x24b473c891b10c6)) (q (w 0x24b42b288628acf 0xf3c49285091246 0x42410584e08acb 0x1e9c59d8ed11422) (w 0xfe40a18147079a 0xe242b78311124e 0x1b9c2a584471e56 0x220c2b289190cf6))))) (q (q (q (q (w 0x246c48e89290ace 0x218c28489231cf2 0x138649683cf124a 0x1b9c4458a5900b1) (w 0x218c27088a50b36 0x142449183cf124a 0x14242d243cf925a 0x24b2032c065079e)) (q (w 0x218c49286f31cde 0x2dd2032c92d00ca 0x226a1e7ccff0572 0x13862358b4b0492) (w 0x2ff2284c4770821 0x1b8443b885b00ea 0x50413283df03c2 0x13844d288f111b6))) (q (q (w 0x10ec35b86a901da 0x1a04351829b18b6 0x2a14345853701f6 0x152e032858f0de2) (w 0x394480084e50029 0x152c5568307084a 0x316c35b8a1b0876 0xfc414d8fbb150a)) (q (w 0x40022a5c58f0de2 0x40942728565860e 0x16722b3c58f0de2 0xb447a5456f9fb6) (w 0x4b436b801718ee 0x3bc5b486b70a6e 0xa3418385650b56 0x144c6bd8cdb0c2a)))) (q (q (q (w 0x1bc42b3856f1ca2 0x163c07684e102c6 0x24c44db428d8a96 0x11ac1a1824907da) (w 0x1942a580ed09c2 0x2f7c096428d851a 0x14ac27e90251c4e 0x3f6c75f856f0d16)) (q (w 0x152c14684af1c6e 0x1bc427081630b1e 0xfb41bd9110851b 0x168c6f482d18686) (w 0x1bc42c78a570b1e 0xb4436b44e181f6 0x13847bf868b0a4e 0x163c245828d01f6))) (q (q (w 0x43ac88842d18de2 0x1b5c1f6837b0bca 0xb4429b868b0a4e 0x163c1a1826503b2) (w 0x2ac4d242d18de2 0x26645f189a489c3 0x3fdc168863689fb 0x2242168c6f10b1e)) (q (w 0x8e4d280231ee6 0x8c2a5c5e50155 0x15962d088f08047 0x18fc3368dbb1655) (w 0x23c438f8fa71da6 0x27ec63a83b305ea 0x3e7429383491e52 0xa3437889110b26)))))) (q (q (q (q (q (w 0x37240118b4b05a2 0x37a47bf40238046 0xa6c61a828d0c7e 0x8c2c78a850d16) (w 0x352436a428d8de2 0x32c14842d19872 0x1dda065c48b005a 0x8c61a1894b0462)) (q (w 0x2ef22b3c14113b5 0x2cb4830454b8a96 0x15be2c78c5b0dae 0x3f6429e88f511cd) (w 0x164e7cb81231452 0x21d22cec1391c35 0x3ff22d2cf8f0e12 0x29f444d45c58ebe))) (q (q (w 0x171c37a889a8b8f 0x172e5cc86c48b8f 0x1bf2303cf8100c9 0x1b5209ec133027a) (w 0x181437385ef0d12 0x163c445460b8c72 0x148c40c8d1e8c1f 0x25dc1a184cb0296)) (q (w 0x3fc083899f0b9e 0x18444c7807b19ce 0x1814024824b1d62 0x17944ce80431122) (w 0x18d66628b128297 0x41c31a814b12a1 0x18444c7807b19ce 0x2674024824b1d62)))) (q (q (q (w 0x2244302899f0bca 0x1c5c7ca414b8086 0x3eac5d082e30e6e 0x339c083814b14ea) (w 0x3ac44cf89771342 0x1ec12586050092 0x17944ce8611131e 0x2e9a0a5c0431122)) (q (w 0x1db40b88f8f127a 0x18b42ec88170e7e 0xdec1be83870db6 0x3ce4459859b0296) (w 0x263c2e78eb100f6 0x1814308899f0092 0x267437389771342 0x10c448824b0bca))) (q (q (w 0x41c0378ce68297 0x1db429185a48c6b 0x1dd231bc7b10e7e 0x2f6c665414b8296) (w 0x32dc695464580f6 0x201c0b8816b00e2 0x40cc03246578e7a 0x16520a5c14b0cc7)) (q (w 0x165637386d70d02 0x194758807b19cd 0x39cc7b989508ccb 0xa6c1d9836d0cca) (w 0x924445859506f6 0x10c448814b12ca 0x2a2c38b8bae8b2b 0x203c3b48b8f0726))))) (q (q (q (q (w 0x1cec4cf8665152e 0x2f40b8904d0e6e 0x1ec4bb89a106da 0x92403280431122) (w 0x259437385e71166 0x16542cd90330296 0x52e06181ca817b 0x2fda1b6ccf10dc1)) (q (w 0x3b42128d1708c2 0xb3c52088a11432 0x149c620883b06e6 0x13ac35189ae86e7) (w 0x309c01e88e31c6a 0x310429381231ad6 0x39221b9c04306e6 0x10941d5839d0336))) (q (q (w 0x3104774883b1be2 0xa6c2cf43938246 0x22bc5fb856314be 0x5fc39481df00a6) (w 0x12ec09181531c0e 0xdca230cee91882 0x310423083930892 0x44dc23f43738086)) (q (w 0x9c613880648977 0x1922cac29b0675 0xbd420c421d843a 0xc8419e459f8df2) (w 0x24ca088c1110bcf 0x11844a246658dde 0xa8c14d867b8246 0x1b261ed8cd28d8f)))) (q (q (q (w 0x31321c9c4610725 0x27544ad869b02aa 0x1b144208a1111b6 0xeac43488bd0afa) (w 0x19ec355891106f6 0x10c36383730086 0x2664541855486e7 0x11864c481531222)) (q (w 0x19ee0a781531311 0xe4c53d88e31881 0xefa1b9c04306e6 0x3fb42aa439383b6) (w 0xefe0a9817f00a6 0xcea363c2ef2019 0x67408d46f18d1a 0x1d4c610411b8372))) (q (q (w 0x1a4c52f8628833b 0x411403241b99856 0x1bde18e8c2a8c53 0x7441a08c890235) (w 0x235414589528237 0x22f42be8cd08eeb 0x1e96355895b11b6 0xdcc6ed81d10eea)) (q (w 0x5144b647bb863a 0xf144ad89af11b6 0x1bbc36b84110ae2 0xc746c587bb0546) (w 0xd040fa86f1063e 0x6e60dc8c2b06e6 0x1e923ddc77506e5 0x30ac167831f0236))))))))) (q (q (q (q (q (q (q (q (w 0x37043dd825d14fe 0xb4208dc6f70372 0xfbc5a98acf1432 0x16542088693063e) (w 0xa8c37785af199e 0x7d437881b90236 0xc7c615411b8682 0x46c0ef86f9152a)) (q (w 0x22840b0411b8682 0x381c0be83730a7e 0x42f20dcc1df1782 0x14e473d90ed0a06) (w 0x12847de8c15044a 0x21a465a8be705a6 0x584643801701ee 0xea41d583730a7e))) (q (q (w 0x5f4703811b073a 0x381c05140f783be 0x3dc0ef8e3508f6 0x582051c6f90372) (w 0x5f41b9853f0e56 0x6e405181df1c0e 0xeac3d289ae8147 0x28c08d829b0546)) (q (w 0x3dc12e844681ef 0x28c3dd40f78146 0xeac37a87a48147 0x3dc08d829b0546) (w 0x15c470840a38146 0x58620484b881ef 0x3de2be80f71179 0x46c14d86ab0545)))) (q (q (q (w 0x97407b837b161e 0x46c1d5829b0546 0x20ec803816081ef 0x46e051811b0752) (w 0x3de08d80f7135d 0x28c0ef883b1ead 0x21403240a381ee 0x28e09180a2810b)) (q (w 0x3de18885ff00c9 0x3cc07084dd019d 0x22c0ed827f05fe 0x3ce235829e819f) (w 0x266c82e8c8301ed 0x1bd453e895d01e6 0x3ce6c780430146 0x363c02185312066))) (q (q (w 0x370407986eb0d4e 0x8b4176823081e7 0x1cc03c83850eda 0x326455c88230286) (w 0xc442288e6d1b6e 0x1c4c31882070466 0x1b145cc833281ef 0x27b42e58eac8237)) (q (w 0x11245e74161952e 0x2554167894e8373 0x4746148d6a845b 0x1814351868503a2) (w 0x22a2118c6f50d4e 0x8c46f5889f1f5e 0x417453d80650086 0x3cc05186f51e2e))))) (q (q (q (q (w 0xd9a12ec29f08d6 0x2ae445b42d18ed6 0x2ae43ec42ff9152 0x2ae443943738fe2) (w 0x2ae44d4439d90d6 0x2bb47b3440992a6 0xf7c5e34447840e 0xe72250d05f11ae)) (q (w 0x8bc3168c4316da 0x1d2c6338e3f068e 0x1e243c58ab11026 0x256446483350f06) (w 0x12842e7801f040e 0x131c2808e9309ca 0x3ec1b98571002a 0x35ac7268f3f0a6a))) (q (q (w 0x77c8248c290896 0x58c2dd82ff0812 0x3c5c12e80a301e6 0x4174032846b0462) (w 0x1a9c30286a30d0a 0x1bd453d804308a2 0x22e407b425d853e 0x9741cb861b116e)) (q (w 0x1a9c03280430c0a 0x3c5c82e823114f6 0x1af405183f10dea 0x3ce14f846b01e6) (w 0x270a07bc63d0cd9 0xd5c4f783e71e76 0x21dc4d784f909b6 0x15a445e846112b6)))) (q (q (q (w 0x3a8c73885a70ee2 0xe4c07980a31d2a 0x54c0c081df0e52 0x3e440b1818f01a6) (w 0x161c299825a81a7 0x1b1a118cf290c2a 0x976051827f0452 0x3cc069869b12b5)) (q (w 0x22f44f780a281a7 0x26bc4cc84f90e52 0x3cc43b818103be 0x20b214fc1530726) (w 0x169c1f882ffa286 0x137c14f89c306e7 0x3cc0a9818103be 0x17c2738372853f))) (q (q (w 0x1ca445e89ef1386 0x77c4d7899909f2 0x604051839310ee 0x1b6202fc0f302a6) (w 0x18e41b9c6d3081a 0x202a1cec5350896 0x236c1ef85b5163a 0x3cc051899909f2)) (q (w 0x17c1ce85710456 0x2a8c78989ef1386 0x22f406980a3053e 0x26bc4cc84f90e52) (w 0x3cc43b818103be 0x19202fc1530726 0x12f41ce429f84da 0x270c5c5853506e6)))))) (q (q (q (q (q (w 0x3af423183df1bde 0x22f446d89af00be 0x1ca406980f30146 0x17e0a9818103be) (w 0xdce2cb85870029 0xb3c0bf825d0461 0x236c1ef8def1386 0x22f40c081df135e)) (q (w 0x54c00980a30e52 0x1004032423181e6 0x236c4db83df0462 0x1ca402f82cf117a) (w 0x34c07980a302a6 0x34e0b0879080bf 0xffc1e582e30ef1 0x8c65628fa307f2))) (q (q (w 0x9765c590d30dad 0x36321c9d0e91419 0x5340a8801b11ea 0x234c6e488d4873b) (w 0x387403280590092 0x236c34c8fbf1ce6 0x43844c443e791ba 0x41c40b28b6e8803)) (q (w 0x12410383111262 0x30643ed44098fb2 0xb6c6e9440d80ca 0x216c36f864b0cde) (w 0xd444f387990f4e 0x23b411986ab07a2 0x244437982490c22 0x504206846b0a26)))) (q (q (q (w 0x103621280650fc6 0x1186001828d0fe1 0x109435e82811311 0x36144c4428181da) (w 0xa062128281122a 0x152c4888e7311d1 0x184c33344a180b2 0x1bcc0c78655081a)) (q (w 0x26241408425050e 0x12f4259848b0fe2 0x1f8c21d84a10fbe 0xa0622284250502) (w 0x10941408e2f1221 0x103630289888503 0x2442250c2491311 0x1094140844b1926))) (q (q (w 0xa0621289112172 0xcd418a91391ac1 0x2264482811b0e0e 0x1c6442488ed0a46) (w 0x205c4098f170eda 0x1024557820711d2 0x1f4c00280650092 0xa043fc842d0836)) (q (w 0x149c5af86a90fb2 0x10943f189110d2e 0x1f8c2128911159a 0x102607989888237) (w 0x46c259c8810422 0x12cc212411b884a 0x12e623584a08967 0x18440648a6d11d1))))) (q (q (q (q (w 0x109425c88ed1222 0x2f8225cc11b0966 0x109460c88e90d32 0x12cc0b1811b0a7e) (w 0x12e625c87db1312 0x7dc6a3806104d9 0x244425c80650c26 0x20146e1426d884a)) (q (w 0x11cc18487cb1012 0x1f6c22584511a16 0x1943098287085a 0x9b421289110972) (w 0x9b608d82810ff2 0x9243f880c911d9 0x46c136846b14de 0x244425c80650966))) (q (q (w 0x197c681411b884a 0x230a136c8e92096 0x1f8c6f288ed1a6a 0x3a843ef8425000a) (w 0x10ac6a3811b0c0a 0x17bc21281f704da 0x351c215811b0c0a 0x413414a88ec800b)) (q (w 0xa043fc841b0fa6 0x3a843ef818f0ba6 0x1f6c6a3842b0c0a 0x19408d8425095e) (w 0x30646bf41f7800a 0x1403281f70fe2 0x12bc3ed818f0c0a 0x7e2002c11b084a)))) (q (q (q (w 0x10ac6a38ea11b7e 0x1408d84250c0a 0x46e34d8ef8800b 0x38ca002c0051311) (w 0x12403d8f391146 0x14fc4768f890ff2 0x1424887d90422 0x7dc20088f883ef)) (q (w 0x35143fc41f780ca 0x14d478787f10ae2 0x24447df86850d32 0x1424887e300b2) (w 0x1f7c0fb821111da 0x1f7c767891083ef 0x39cc1e0426d83ee 0x7dc13687e31222))) (q (q (w 0x7de3ef821111da 0x7dc4c486131bc9 0x140968bce8423 0x1f8c0248163033e) (w 0x14248846b00b2 0x128423087f900ca 0x9b4204888084db 0x228c1d98c5a84db)) (q (w 0x1bbc002826d0036 0xa062cd888484db 0x7dc3ef821104d9 0x846024806483ef) (w 0x167402c82630fe1 0x1a0434680fb0fc6 0x3ca45398e33119e 0xecc7138a8d0502))))))) (q (q (q (q (q (q (w 0x11ac37780050b36 0x124c24c88f10492 0x98e3ef81f7091a 0x1fc4826914900b1) (w 0x15c422883690282 0x145e7853b0fc6 0x23c4124846b0852 0x7dc24684930932)) (q (w 0x9b63ef84610ff2 0x38943f1903300b1 0x9b4096829b1faa 0x23c4124846b04c6) (w 0x1264249800502c6 0x1f7c37781f7091a 0x1642048f3280b3 0x7dc24684990926))) (q (q (w 0x8cc8868a9e80b3 0x14d43f887d91ffe 0x40cc53e80651a5a 0x1421588f10dce) (w 0x123424c84930852 0x1643ee87df03ee 0x7dc2148005187a 0x1d646a287f084c7)) (q (w 0x10ac29a86cb0ae2 0x1643ee8429000a 0x1f7c47882630fe6 0x7dc2498499091a) (w 0x14d42cd812c84db 0x1413682818a72 0x98c3ef81f70852 0x184c140821084db)))) (q (q (q (w 0x26243738c8d0c0a 0x7dc21482630fe6 0x1f7c0028f890ff2 0x1920fbc26d0fc6) (w 0xf347f442118c2a 0x9b63e8806484c7 0x2c92140c4d91ff5 0x188c41b41fb83f6)) (q (w 0xa560ec8fd0850f 0x296a1e0c0a311cd 0x23cc2d743cd8a32 0x10260ea8c128803) (w 0x15b2212c31d2045 0x4324847446183ea 0x128634c8de28923 0x33a257c61d1049))) (q (q (w 0x3c489240cf8012 0x12ce30e882881e3 0x1ad225cc3d1122d 0x2bc85044bd883a) (w 0xbce16982f289b7 0x2d421e7c2bf079d 0x28c2c944dd8716 0xee005803a89bf)) (q (w 0x3212281c6ab2029 0x1bbc1294531839e 0xca6368832884a7 0x2f2a2b4c5271005) (w 0x184c03242f985f2 0xbee17d80648adb 0x19217ec2fd00c9 0x8540324217842e))))) (q (q (q (q (w 0xbbe1778064842b 0x192182c30500c9 0x18340324307860e 0x165630b80648b27) (w 0x1922d7c60900c9 0xbc403243098612 0x25e04b806485e3 0x19204dc09b00c9)) (q (w 0x244032409d813a 0x23604680648123 0x192040c08100c9 0x86c03240898112) (w 0x8f611e80648437 0x19211fc23f00c9 0x25403242198432 0x9061208064812b))) (q (q (w 0x192134c26900c9 0x9bc032426784ce 0x196135806484df 0x91a122c24b0489) (w 0x92c11242478496 0x88e1258222844b 0xc32113c24b044d 0x92c052426b8496)) (q (w 0x92e1c58f1e814b 0x17c2186cd311e69 0x197423e45cb843a 0x88a23ec69720ca) (w 0x18262f685f1055a 0x3bc2306c30704dd 0x126487c85a70926 0x10ac2f6847d0926)))) (q (q (q (w 0x14213840d1312 0x25a41678962881b 0x11f681687cc884f 0x2624309c56d0d4d) (w 0xdc453687f08c2b 0x1f8c30a86f50fba 0x26242b681f71922 0x172e2d785ca8c2b)) (q (w 0x1f3430bc56d2059 0x10a40fb86bd000a 0x26240c78499091a 0xe445d1461b82c6) (w 0x1af4002847c8c3b 0x1264246842903ee 0x11f60b18989031e 0x63c21480051879))) (q (q (w 0x3a2c3e6462382c6 0x1400f87f10d32 0x126424684290d7a 0x18143ec8163031e) (w 0x188c0fb838b08fa 0x262407987dd0c36 0x11f63028608831f 0x12360fb8c51119d)) (q (w 0x1232304c56d1921 0x323437a87dd0716 0x14719857103ee 0x3c5c32287f0891b) (w 0x1f6c03d8fe70fba 0x1f64103848d0c22 0x2f3c07d860908fa 0x1fcc215800503ee)))))) (q (q (q (q (q (w 0x11c3fa448d831e 0x2ebc5308f671132 0x293a023c07b040e 0x186e12c825511f6) (w 0x3a22311c48d1311 0x764107826501de 0x99637c80050b22 0x1f8c467813b1fe5)) (q (w 0x63c3f981050c46 0x99400d81f7072e 0x81c03d8e1e84cb 0x18142b687db0fb2) (w 0x1bcc342869f188e 0x4b400d89890a72 0x1f740c787f3000a 0x1abc418453984ca))) (q (q (w 0x322c64f8717151e 0x32642e787c70fce 0x2e5c22382e308a2 0x15b43ed87d900f6) (w 0x147434f8c470c0a 0x106c3798e890d0a 0xe2c31187e30fa6 0x1fcc13287dd03ee)) (q (w 0x164429e80fb031e 0x9964c480050a72 0x233a223c8eb2175 0x11440c787f31442) (w 0x75420b45398492 0x274c40483c50616 0x2c9c3ff88591b86 0x2eec00d853913c2)))) (q (q (q (w 0x92437a81f70d56 0x1a8200dc6230fc6 0x233a29cc6f50ada 0x6c4c4464584f6) (w 0x6e13287f90fba 0x122438b862f0659 0xfa424d8c9906f2 0x410c241845100f6)) (q (w 0x120e1c582070c6a 0x1a64030900b0fe1 0x1f6c30886a52072 0x11f43ec82070906) (w 0x10ac00287d30836 0x9943fc86230fc6 0x6c1c5818f0fe6 0x242c352426583ee))) (q (q (w 0x9942b6818f0fe6 0x6e31187e30036 0x1ea439b90910b49 0x6e00d898884cb) (w 0x19a45aa82ad04d1 0x18947a7864b0456 0x1f7418382490dea 0x15b42e587d90192)) (q (w 0x7dc35e842b000a 0x63c3f981410036 0x9241b887dc8837 0x1fcc0fb841b1832) (w 0x19143ed441b831e 0x1fc4647856d14b2 0x11f60c787f30836 0xd6414482470c29))))) (q (q (q (q (w 0x126434a8dbd0d76 0x11f437a81f90852 0x106c3f8831d0d32 0x1fcc0fb86bd0856) (w 0x7de00d8989031e 0x26240fb86090fc5 0x18140fa85f083f3 0x26242158005081a)) (q (w 0x1fe2002c1f70fc6 0x63c3f98f470092 0x7dc3f1801b1312 0xbaa002c00503f2) (w 0x32474f41f599fe 0x266c124861112e2 0x5b4010833083ef 0x2741374021820e))) (q (q (w 0x103604e829e83f3 0x2ec420dc2410009 0x10ae34c8d8106ae 0x25aa23ec5af0cd5) (w 0x94a241c9bb0492 0x26dc4888aa321ae 0x13c02c4499813e 0x2f3c23f80eb005e)) (q (w 0x270c24c8aaf085a 0x1934513402f840e 0xbf4178829080b3 0x12668a18a7281d7) (w 0x121224dc00914d5 0x26922e5c09d0422 0x15922f8c999192a 0x35bc80445658b46)))) (q (q (q (w 0x1856293859b1522 0x216c3cc8e8f12b6 0x328445e8ca51386 0x5400780048c47) (w 0x16bc338400f8032 0x325200ac3070df2 0x18ec00a401993c2 0xac3da40158a1a)) (q (w 0x328c5ee8259046a 0x1ec22887e90ece 0x37212ccb012256 0x88a026c0e1009a) (w 0x17cc26282ab006a 0x269201ac50d0c76 0x44c0be425f84be 0x19160488f7a8be7))) (q (q (w 0x3da40c081510009 0x17ce0a685f28d2b 0x1a8634a8a130009 0x1abe34a80850009) (w 0x30943b5810f0009 0x43e0aa81d11bbe 0x1ad609381150009 0x3bf235dc21704cd)) (q (w 0x21402f46c78122 0x9040ac83568d97 0x1b7e00188868da7 0x1b82375c1130009) (w 0xcbc0d486770386 0xd941e885c28387 0x3fc18a833086cb 0x19de8548e528b87)))))))) (q (q (q (q (q (q (q (w 0x5460a8814d0009 0x32420c9c193064d 0x22400243278b26 0x165435246e1812a) (w 0x14ac25080048de3 0x91c1ac47078d26 0x1d2e10d8f968e57 0x17a3acce471f4d)) (q (w 0x17e29380091bee 0x3a5423183731449 0x139488743738a4e 0x18e482d83730b4e) (w 0x2429386ca86e7 0x1b263648f6a8d97 0x26c2224c4491881 0x371c34a476b9966))) (q (q (w 0x1e2610e8c368d2b 0x47e08f821b0681 0xb023c4c5930f11 0x29b40918f970e0e) (w 0x301c43f80048e0f 0x4ac83f8b168f6b 0x96e6ab825a8f77 0x19406d82ab0451)) (q (w 0x3684184805700ba 0x37fa02ec0090a2e 0x14c5fb47cd8a4e 0x1f4e0198e208fa3) (w 0xcf23e8c04f0fa1 0xc8647f8321043a 0x451c1ad82cd048d 0x1bc2166c32502ae)))) (q (q (q (w 0x15b453647d98d32 0x8f414847db8eea 0x1a9434c87748fbb 0x31ac4d847df8c22) (w 0xb0409786cf0a3a 0x1bdc79788d519c2 0x29b409187071f2e 0x1f7c079896714fa)) (q (w 0x182a3bac7750d32 0xcc44d8837b03fa 0xcc61888caf065e 0xff4589825108e9) (w 0x1c243868fe90f7a 0x180432783311a96 0x1da43e5881f0f4e 0x279c0a38143152e))) (q (q (w 0x26a42ff87910f2a 0x189c1e88311153e 0x11444d5897b0466 0x94478c895284a3) (w 0x1f6c3ef89910eea 0x125c4d480f312ce 0x26c2198c7db0eea 0x259c1c584759e3a)) (q (w 0x9444a9833101e6 0x1dd407989671322 0x11d2198c7db0fbe 0x114433e88d5203e) (w 0x259c4c8825112a6 0x1f6c3ef877501e6 0xcc4897878284a3 0x259c3ef899104a2))))) (q (q (q (q (w 0x87458b425181e6 0x11d612889ae8663 0x437a058c0b1019d 0xb0413340cf870a) (w 0x12b625684ae8c03 0x9a2305c1170009 0x31f2313c359054a 0x36c23bac3d30c9e)) (q (w 0x82c2ec47db9816 0xe543188ad90c62 0x135e26b85848bb3 0x135c2828e2d0ab1) (w 0x1f7e1838ad08b0b 0x10923f1d0ed1a75 0x10961d48869047a 0x22410882410c19))) (q (q (w 0xa4410a82708fe3 0x6fa3f9c23f00a2 0x1f441334037806e 0xc7c0028a77047e) (w 0xd0419c812b0d1a 0xc1c14d8c3b080e 0x1b5614d86d4837f 0x19b23fac5a314ad)) (q (w 0x9ae32a8bb904d6 0x199c3368eef01d5 0x200e26b854e8ff3 0x19c2111c03d0445) (w 0xbf62d7863d05fa 0x17d62d7821d0be9 0x1a3c05b803505f9 0x18ec29a84c50246)))) (q (q (q (w 0x2ba474890ed1b9e 0xd682481d30a1a 0x28205bca931319 0x1fcc13440a1847e) (w 0x1434321866c85fb 0x18ee824800e898b 0x17242808583001d 0x18f60ef8ed52092)) (q (w 0x2461483230e55 0x105c35083071b16 0x191435746438be6 0x18ea322c1df0be6) (w 0xad231dcc1f1bfa 0xbee10c80b305f6 0x6e04280910035 0x1c3a042c21516c1))) (q (q (w 0x212048c24102b2 0x11d44ce4085876e 0x11d67d18488876f 0x2272347c287137d) (w 0x191c17d46a18dbe 0xc16182902a85f7 0x2740ef8abf14d1 0xedc44946478422)) (q (w 0x1abe286800e876f 0x12d236fc31f0671 0x1d5410943b5876a 0x4f66a5813d02ca) (w 0x5964a480a3110d 0x225225ac3111895 0x2b6a387c9690146 0xe2c126472b8716)))))) (q (q (q (q (q (w 0x1b3c1df8944849b 0x1dfa1dfcee90246 0x161c007477f80ee 0x8742d780648fe7) (w 0x340098004900b 0x49c3ab400d802e 0x9d425989ac8027 0x9d6779818e802f)) (q (w 0x39ea0c7c121031d 0x1daa3abc5270246 0x3b823b5c38b0712 0x2f0a404c211013a) (w 0x3a40c848138716 0x1f7a074c1cd0396 0x16bc11441918dde 0x1bbc1d984148fbf))) (q (q (w 0x206611e8c76882b 0x2dfa412c1d1081d 0x29e208dc30f0236 0xf8a414cc0b2246) (w 0x125c25742c7858e 0xc8c3ee482b9896 0x1f761ad83570526 0x20b63d8871921cd)) (q (w 0x216c15e875301d1 0x9cc32788290736 0x13bc3268ee681d3 0x18e417d84d084e7) (w 0x302215ec00d136e 0x202c411885b1aa6 0x194c25b800e85f7 0x12de33886690d12)))) (q (q (q (w 0xe1c7d189c10ca1 0x13bc3fd87c31e0e 0x261c4dd87f70b02 0xe1c1be82ea8ca3) (w 0x201c1fc83fd1b86 0x2ad442d88590f62 0x2b0427c8d048ff7 0xaf2418c99910ee)) (q (w 0xadc3d8881d049e 0x2ad43fd885b10aa 0xf54265837b1376 0x226c4cc883111b6) (w 0x193c175424f9d6e 0x3b9c1c3837d01a2 0x26ec2658a431062 0x3adc44d88db07aa))) (q (q (w 0x2664127865109e6 0x3462b8819f0d7a 0x13fc2c5865d04b9 0x2cec242837b0e62) (w 0x3ec4878a8312b6 0x325c10886151d8e 0x15c4068800d150e 0x93e2b68c8c81a3)) (q (w 0x34606882bd8dce 0xbae15386570f5d 0x3c2068c0d108cd 0x3bdc078c00f0ba2) (w 0x4b43e68e711d66 0x17462938fa70e3e 0x391c19386f11491 0x1a5c29387a31c66))))) (q (q (q (q (w 0x342d6857101a2 0x270c65288da81a3 0x34630480d10ca3 0x270232bc16110a5) (w 0x1f7600683c50fba 0x1fee1038e2b155d 0x7fc10384b309b9 0x5c467384ef0e6e)) (q (w 0x2344466807b2126 0xe2c54380fb194a 0x15c406885790ae6 0x27e4427908a83ff) (w 0x233446b86ab155e 0x38cc77b842d194a 0x3442bc857303fe 0x447443e41ff8ae2))) (q (q (w 0x15f40ff8a87194a 0x358452141ff8ae2 0x1fdc2c084ef0f86 0x128c2548b028b03) (w 0x1cfc2d244a98b02 0x4dc09885818f62 0x157455a836d10b6 0xdf413984a90d62)) (q (w 0x12a603d84cb07aa 0x26ec068899911b6 0x31222d2c1ff130e 0x256c29a85cf085a) (w 0x2a1c30a89b701f6 0x15c445e85a5013e 0x7fc4e1852701a2 0x1ebc17d81f08b4b)))) (q (q (q (w 0x1ec0b8873d0e7e 0x1f0e4c389bb1332 0x26dc29a842d0ff5 0xe2408287c3013e) (w 0x149c2d2857b0aea 0x119a2d2c0d10ae2 0x226c0ff89c31d6e 0xb2412245a58b4a)) (q (w 0x3a8411185ec8593 0x46a111cdd70d12 0x3a8c2f6c80d1422 0x25748388aaf02b2) (w 0x3b1c1b2842d091a 0x22742938e331c8e 0x32fc2b88d850d2e 0x398406881ff0b4a))) (q (q (w 0x12a446e47c38ae2 0x26e444e809f1336 0x67c6c2898b137e 0x1f0c06881ff0b4a) (w 0x1f0e3028e3c8953 0x12a62b88e610951 0x149c5438e470ba1 0x2be2419c6970ba3)) (q (w 0x417c45b83110466 0x1b9c71e8a7d0c0a 0x20ee3028c90906f 0x1fea41bc8371372) (w 0x10b407d8c49185e 0x29f42e78e33150e 0x1fea41ec3f10dce 0x38cc543842d01f6))))))) (q (q (q (q (q (w 0x12a441b883d108a 0x16940ff80d10ae2 0x181431c822281a3 0x6c41a441ff8dce) (w 0x88e4d481ed0c76 0x112c07d8a990ff5 0x38cc5438e47085a 0x9fc0ff90e10a4e)) (q (w 0x88c00686e7074e 0x1b9c1d3827f03fe 0x15c4373824f001a 0x435446a422381a2) (w 0x435446b44a98716 0x1fec1c584a921f2 0x38cc543842d01f6 0x293477544a98716))) (q (q (w 0x1bcc84a86af0de6 0x12a430445a59cba 0x15c411184a996b6 0x44166422381a2) (w 0x10ec07840118d2e 0x4b43e68e711dee 0x2a1c723871f1f4e 0x3c634b85271c66)) (q (w 0xa4432a83030989 0x3744781826b0d72 0x3c31f850d13d2 0x3459486e91cba) (w 0x9ae2b880f0825b 0x20ec4d4443b8446 0x1824216876b0ff6 0x13167198a8701f6)))) (q (q (q (w 0xf441ea8a7d1191 0x1abc5c090848d5f 0x13146e488450de6 0x16fc00d8e00898b) (w 0x391c3518113000a 0x1a5c29387a3150e 0x131421d45bf801a 0x88e06885710446)) (q (w 0xd2437681b10c75 0x35a446d41b183da 0x1316355838b0877 0x88c06881b1135d) (w 0x1abc26289c28d5f 0x284463e46af8446 0x172428685648dd3 0xef2296c6ed0a5a))) (q (q (w 0xe2485943bd97de 0x1fee45e889b020a 0x23944fd87f5001d 0x1abc3fd48378dda) (w 0x1d6429b483d8446 0x1ae432a87f88eb3 0x1bb407680351ba2 0x14b42de85a10b46)) (q (w 0x3441b85650c7e 0x20dc2b289e91e06 0x1abc2b8803587e2 0x34411189af107a) (w 0x1b8c269810a81a3 0x1d3c50881cb008a 0x40408481a30f4e 0x236c1ea90851a12))))) (w 0x20f40b183891376 0x22f406889c30afe 0x22c2230d5e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51177428023221085793878941840464576518),(1,139103321989303),(2,9798992004),(3,19949194611137382822494212),(6,163),(7,14631420108),(8,1121514516997365801),(9,1031445275376590981),(10,1031448023484866600),(11,7707625164623922361790234163109941),(12,1860034479759024153),(13,689131016530862120),(15,454896551404675113),(16,93097618525725993520513029),(17,1139534413735321653),(18,1207024627612819469),(19,1365185175439622160390),(20,886472673890805449248135880745),(22,515044718053547161499015979150),(23,3969870241173658130634219244242961453262741545),(26,5132063715993553054950019880722485),(27,41709335863394957172044573948503031941),(29,8117549285463603519621),(33,14362550358),(34,118203741642805),(35,2329659641079797842109455791073690168321062950500363812868),(36,8412152194057900466201),(37,129659876868988179732037639),(38,7674638256168252833927),(44,196819360014406),(45,117661570228375),(46,574473094416378695769211183144),(47,968380035038912647),(50,8560081975006121230376),(62,178283314408939000453610389508),(64,79723788034088),(65,7674750854405274304647),(66,1139511322648936488),(68,110510113611816),(70,79723788017704),(71,936859236700397701),(72,968374534258720808),(74,110510113595432),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,1876169),(80,495228912380657396922425835560),(81,12953264180),(82,7379382251952721133609),(84,1032479775422553786822154231825),(85,16643711031),(86,123708816654469),(88,869289846107152517),(91,32522225002338045732412879869077845176071775133721),(92,3210003713941840248852),(94,139104932773974),(100,47833118335001),(101,4219253760957356236317245979197585),(102,116011228913830),(103,1387177408666705940),(105,94001730670565404002672693),(108,1031430429486719028),(114,84627611602420354080899078),(116,3144549367671789509581268793495295169998872604),(117,102266460979240),(118,15101255881),(119,14161658060),(120,9187469458833348427829),(121,16711688345),(122,7748189980808468422731089551212574),(123,9445804948358646071469),(134,436899745752383536),(135,968380035038945433),(136,90170222338100),(139,10000425012),(140,532374972757682964120619630737),(141,14094280846850437333043),(143,846760851511083048),(145,10268876852),(146,436889300727111688),(148,10537312308),(149,10000310324),(150,5132066191873631625730361089499177),(158,49183464248426962298819205536252354581),(165,10551893428619366842385),(168,100615582834820),(173,1603336999258169389),(175,1116940541041516552),(176,126038264890353077132386357),(178,819690320177823768),(199,84122639941766),(200,1139516819134160936),(201,7748474770410060284051),(202,8080498149338322731155),(203,9298275936097328668697),(204,9149976913864391204889),(205,121508518396059),(206,71946615370703383857310824604486475780),(208,423328047210754673847215404663010769477654),(211,963854438668697652),(214,3726634156192776372255),(216,139103322169501),(220,125908510998661),(223,633901772605174562637667008552),(225,63476884484065407467442492165276753940),(235,1121520017038614673),(245,140753059029157),(246,139103322169492),(247,139101979811997),(248,53171269989667405922270528088012300317),(249,549499632041254953),(250,945823066162499755558559875088),(251,9298280477632389251097),(252,8560194570494497988648),(253,1139536613296578748),(255,76473745600619275146928169),(256,4611978777144930140165),(263,123708817023136),(264,15638011944),(265,732948758531360015135107252228),(266,95118829191208),(267,95118829854760),(268,125905692565544),(269,90718635196456),(270,125905154768936),(271,125905692565556),(272,127558717841460),(274,1026915284114505769),(275,1026911433608568873),(276,1026915284114505781),(278,819739251532431414),(280,15090877862453650563113),(285,10846928735012546469894),(286,100617059360808),(287,96218475716648),(288,100616522227752),(290,100067236438057),(291,95668719894569),(292,16711688264),(293,5699666615676054014185331002613780),(294,130870831952070099880812585),(295,140754200223784),(296,1121519462786007127),(297,76473782525626025237815458),(300,1042375739433842825079795556377),(301,8560194581488674594869),(302,9445872512798283079868),(303,16644751542),(304,227054990057497),(305,122105418783588687645417522),(306,8437744864703995236579364948877330),(307,792724804889280552),(308,1044931881714614312),(309,9187446908399349637173),(310,139104933036072),(311,1044931881714384936),(312,1044931881580167208),(313,53331616145470),(314,945866432935248006),(315,391853301836226568),(316,17614096561584327188257083269163991089),(317,391853302507364377),(318,60479649841214),(320,136354408931537),(322,87971467567254),(323,1711473419906539573),(325,5838921759),(326,139103321989175),(327,562997786338320406),(328,102266259734690),(330,9187491964739139117108),(333,139101174472756),(334,11363685274753373151252),(335,1044926384022028328),(336,1711436586065436741),(337,138548733771828),(338,105016045478050),(339,175926223011895),(345,130302598029444),(349,170158797699022537960076802108947137986568),(350,139104932782120),(352,1049454175321366676),(355,274854727617041208801543684126),(356,100067437764649),(357,7379517332449590255641),(358,9076766458800164093993),(359,15369576601),(360,968383883329667225),(363,16040190086),(370,1134989028707237940),(373,17614238518640884938042703747144163348),(374,32038895664264827462058000),(375,106114751782952),(376,11879702568),(377,477902587829124472164515381380),(380,15385147566807593689129),(381,28991823951),(382,574460399773021121163970379816),(383,139102919393344),(385,102266460979345),(386,7121298999745717608488),(387,12953460776),(388,11879456808),(390,7748189980808468422731089551130654),(395,995399429886844983),(397,14646976032994075500562),(398,12282388532),(399,12550823988),(400,900801299199983656),(403,136904567349288),(404,626467785730337810705343070260),(406,37782916814576383022219300),(408,1031424929914322984),(411,633901773380099974109601497140),(412,103366039732276),(413,103366039601204),(414,97867541938228),(415,846774597487591476),(416,103365100077108),(419,13134644785966536564809),(420,139103322169532),(427,104465886920854),(431,2892057),(434,454893802491289625),(435,968383883329609862),(436,436899747228860438),(437,126035017979635242799374362),(438,549473241480249366),(440,562997786539647001),(441,42540427881791277687890465892122960007),(442,9298267022916855414939),(443,2150158270771006118244577152696351),(444,436896997912944648),(449,1153058409106145334),(455,15089999660526313381934),(457,549473243091083286),(461,60477502111792),(462,68008829591321131181178908),(464,76473265886179324631203985),(465,103916399468596),(466,139100906020916),(467,9445872497402972487837),(468,106115557072948),(469,106115556941876),(470,1139531664957300788),(471,869298643609600157),(472,139102986444973),(474,8449410521610939695156),(475,123159664394264),(476,139100905775156),(478,864796144500441141),(479,9482765999846794141748),(480,7785350241959946649652),(481,1135011021691519029),(483,391848905400557593),(484,7748142939086975578280643652861996),(486,1013416028762390664),(487,210030746279983),(493,2941239),(497,262462633466165444101101944862),(499,824226905019629593),(500,563003285842878534),(501,8412661163494734856244),(502,117659958190103),(505,562985691240636457),(512,139101174374452),(514,37782990538505032326094884),(515,135802303840308),(516,9445602261083559796881),(518,8560194564996805632040),(521,1116961433239167036),(522,1139516821348786321),(525,824250550828695592),(527,2150158273491089234892741214019623),(528,22951944259),(530,74356059200793091890380840),(531,864775247806136384),(532,950348591616016516),(533,75567051060247575357587496),(535,980480551374888635134881865794),(537,874015289628121300379329830921),(538,1459208065542299652),(539,37783027445507277564944445),(540,1459221259950268420),(541,136347629658172),(542,8707908152267560583343),(543,435579043755362817560307754595932474671162),(547,122113314260292952658509841),(548,1031442522436575284),(549,1026932878649892996),(553,14021110831815758454861),(557,12027664488512367419398),(560,990882637664010292),(561,999917328669024391),(562,7674714813513627435144),(563,1116978476004941877),(564,117661570228358),(566,68723839197225),(567,3726571094802541256709),(568,125906027847732),(570,2150158270771006118245676865724462),(571,12819284141),(572,227056533823510),(573,84121834528820),(574,8781713154505847472168),(576,123622995624126565484666905),(577,7181238336),(580,15053020595190753755202),(582,9187446902900583858229),(583,14967029965),(584,9076667379610174193814),(585,932334193106534532),(587,11363649245956354228265),(588,1139536614571606080),(589,1044952774784123013),(590,479135186863242091029519513687367696400390),(592,9187302805305969246343),(593,307041169708493862060008423452),(594,100067236438153),(596,76171514105180467327672373),(597,122113314174702019548659741),(598,4021840619162602684460),(599,4021840609816753848364),(600,126035128835749417312296977),(601,32946918338680239438708780),(602,11363757329598632009769),(603,633901168917203682542235287727),(604,391848905736118294),(605,8043685748527271575685),(606,32039854985043498058162197),(608,1135037413527888044),(609,1013431975908974737),(610,136347830984757),(613,436884902009806879),(615,2251609936497299083896645445173292),(616,76473265944715673285705885),(618,15680227902597896912910),(619,1153051260872089776),(621,66800272769640569601327237),(622,15385147566805177770004),(623,990892534208340020),(624,16644751415),(625,13423403151),(628,14647043593583743614985),(629,135800693096500),(634,1603411766250586148),(635,1585320401323008017),(637,328793012723458055),(638,1540367426365489174),(641,14094753692918695297071),(643,193522435891291),(644,9445602263833681199277),(645,562985691240538129),(647,1117016417277452433),(653,1612476690469675081),(656,10920963413135516311560),(657,1333088032106160135),(658,1801489334743490578),(663,968374535534575763),(664,522459663867091640850098307217),(668,136905708019752),(674,1540278906819624967),(676,138555177050236),(677,139103322161207),(678,7933005263191407755399),(680,122060220711062),(683,1139516821348827296),(688,15385147558010829815834),(690,1117016417613045964),(691,391851654179397652),(692,7785350241410056503348),(694,16712015912),(695,9445872501804441862332),(704,8782545821619176133271723962417158),(706,5192905996368712438710296126865553),(709,1139540462795194525),(713,136904835899432),(714,136904835670056),(718,247727118644092948),(719,1013416031648342176),(722,9187491979584223813785),(724,1153058407227531316),(727,15638241320),(733,548888),(735,75263934296753961213272104),(737,1387137824704372755),(738,122114716104736371579879430),(739,106115154247704),(741,936859236700463144),(744,76473634879619686391283765),(746,8264573738419761782809),(747,1067478469435760772),(748,4612235513113841410093),(751,982999348172468244482850267161),(754,16980582625),(755,90169886793780),(758,13171943643164959752243),(760,12618689956786087387161),(761,100616052613267),(762,1062975419294580776),(764,12618072893808418545689),(765,1724939136999809097),(767,3210062261838185570326),(768,576943534292007330422300147752),(771,1031427681042202664),(772,16711868456),(773,81922609938484),(774,1044941227563221032),(775,139104932896993),(777,17181909032),(778,9335169512215611367581),(779,16711950376),(780,1445703313504264223),(781,4237626198995285220979918140378386581743075336),(782,563000535318716445),(785,7768776961445254153276998128230425),(786,68726859423817),(787,4990047223805036627592787354992680),(788,136905708314664),(789,1987916327822573449789199440216089),(794,2213848002167801323525),(795,8782545821619176133271724700672018),(797,140752589611168),(798,1153045214564720793),(801,633883637795498109015854153881),(802,1013416031312617512),(803,9445746386169320644648),(804,1135037413527748780),(808,1135043452049301557),(810,16040706222),(811,115762395423628729147383861),(813,74355948493304298996424777),(817,16980582440),(818,1139516819469762612),(827,113263187828869),(829,1117010915356762244),(831,1927607717301207090),(839,1711506409751666741),(842,100616052613256),(846,15385147560757058314260),(848,8301904111468586385432),(858,10537312390),(861,6494033127949890265128),(867,84122706944040),(868,3615877124509539934249),(869,968380033025499176),(873,968378385771323432),(874,9445872513899807907892),(879,103366643712052),(880,110510717607976),(884,227057540644926),(885,84122639843460),(888,136905708085288),(891,103366375186484),(894,1751936540138848260),(895,1396146123605008409),(896,14499438108649850052614),(897,1787965337157812228),(898,108202587359051218980012073),(899,9187379369248413483060),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(903,1026875694917255192),(904,15385147558008749203476),(905,486444288784637993),(906,391853303446970390),(907,262463237560108839246212947972),(908,3547445),(909,163281839251494),(910,6715177846114374565941),(911,702645114753835061),(914,1153060607592603709),(915,3547409),(916,106113409425558),(917,37783433282878050243330084),(918,589330793883514454853947883652),(919,25636069431),(920,136354073288905),(921,1153060608666992819),(924,3449113),(926,3514649),(927,3547417),(929,1261030437329993745),(930,3318043),(931,3350811),(932,391851654179627039),(933,824242853374230568),(934,3547421),(935,3383583),(936,3514655),(937,3547423),(939,118211258556468),(940,8117513234126059266101),(942,4612167959117216260137),(944,3350823),(947,3449129),(948,3481897),(949,67707778687474452799135797),(950,3547433),(951,584376917884796147473044504628),(952,123160269398222),(953,1783483730447679532),(954,210015110045743),(955,1819512527466643500),(956,1842030525603495980),(957,14794766178158820032578),(958,110511187476613),(959,1480779323962796200058800211902473),(960,14942340130748496445506),(962,7083941577608518770713),(963,4612122896730717134873),(964,1121522211564716072),(966,9445872504002324045969),(967,22065294563952729677660177),(969,3137847),(972,3547447),(973,15237560094622271291418),(974,1878068121400131634),(975,193520556793885),(976,2150158270771006118239077379776518),(977,1121518367771648162),(978,1116992773616017505),(982,1139534415212519476),(984,3547457),(985,3252549),(986,74356870830507988568129668),(987,3252551),(988,175926223011871),(989,118209781997620),(991,7181353014),(992,562980192541466649),(993,139104932896983),(996,62870636594536924620898437),(997,3481929),(998,1108003719256129670),(1000,135254359744647),(1001,14429528197),(1002,14610298737421724516418),(1003,114912388505734),(1004,136902688038952),(1005,115457027864581265907204140),(1006,1000329907432677491013017133096),(1007,8596957448203126874152),(1008,4575283464424686755886),(1009,8449599697538193670292),(1010,227054990114838),(1012,3449175),(1014,23019364414),(1016,905329640255578152),(1017,139103053660364),(1018,1153045214430683343),(1019,307041169708493860410606764060),(1020,5192910948734107334355150771273890),(1021,1116978479695929397),(1022,193520556695625),(1025,633899657759884120562375188656),(1026,8449401510561984184360),(1027,3514721),(1028,112713431982120),(1031,3416421),(1032,3449189),(1033,864776898751209525),(1036,76471679385118693282562088),(1038,3449191),(1039,3481959),(1042,7121298999746992775321),(1043,633899657759821052573258219695),(1044,7748142939086975578280643183083551),(1045,51177813408813617934255669873480155177),(1046,1950094376336465940),(1047,196264503443464),(1048,74961518351883321746399257),(1049,76473745560084128648593461),(1050,4422080338314117699579800034803847),(1051,1139534415682830551),(1052,215421213909605466986906886161),(1053,16711983319),(1055,9335065921724982919302),(1057,436896997980028950),(1058,1134992872366907445),(1064,7139717697535322551235190590914604),(1072,5903647235698736742416),(1074,51178016225478991900676069276831260692),(1076,869298643609600052),(1082,14906410421716555046953),(1087,118210789040263),(1100,1387177408666705956),(1117,25636585551),(1120,1441187618577784849),(1123,6003756666483628574841076931772422),(1135,1139528916379344948),(1143,9187491968584946090036),(1144,136354073264332),(1147,981899631423717575),(1151,125357748543540),(1152,1396163716931960863),(1158,1116993323170717828),(1161,9445746393866841890961),(1167,7933000772233076678681),(1173,188022595969097),(1176,3726490030008644608022),(1178,7379260619023351881753),(1179,2150098845719447346883892655210500),(1180,68726725001276),(1183,562980193548099609),(1184,71633466953077907827957785),(1185,10920927390935567114248),(1186,968377283910877236),(1187,1459208065542299657),(1189,1491011),(1190,562997785868541983),(1196,481940690163900457),(1200,3579082721600297181204),(1206,436899747228794902),(1210,11007057972),(1212,1540281106178498585),(1216,59152694578462176571797440854736879652),(1217,15385134050510213914643),(1218,15100780691),(1220,136349240836228),(1227,2535563670948496279326200072478766),(1233,15089828501747556081668),(1242,12101519029247312207942),(1248,1819512527936544812),(1251,188022327492681),(1253,77380550659309888631046255),(1254,76473782579684604398510133),(1255,4612140932571649646633),(1257,25636610110),(1258,210015109963807),(1259,846774596413063205),(1260,391853304118231100),(1261,391851652166107156),(1262,391851652166107144),(1264,3383639),(1265,2810185),(1266,391853304319229960),(1267,3383607),(1268,139103322087612),(1269,2287643992258225815572),(1270,3416445),(1272,4612235516962065317968),(1273,563017030879158364),(1274,563017030409396301),(1275,9445602261083559821364),(1276,4612235513111626752041),(1277,1153060607929049303),(1278,66498963579883003948712076),(1279,30528586917451534442930201),(1280,47830433693715),(1281,194067963502614),(1282,1612482187423916111),(1283,188022327238678),(1284,16846127252),(1285,1153060608667254932),(1287,11437373172956055117855),(1288,3383679),(1289,104465886683271),(1290,68725651259452),(1292,115462210887732),(1294,11363757328498918924313),(1295,11363568183911840456729),(1296,1540278906014392345),(1297,1135030266232430748),(1298,1153060609405583580),(1299,196819964174406),(1300,120960373170228),(1301,176478126530639),(1303,67077592064092),(1304,25703489616),(1305,64987179143083960426365063),(1306,495451490187100233),(1311,436899747228958790),(1313,436893148682518559),(1314,250083535267882063511752671273),(1316,8412724226537056411780),(1317,1860180166660776015),(1320,123709152665801),(1321,210014908719159),(1322,68723839320117),(1324,17181909193),(1327,135802303709236),(1329,112713432014996),(1330,106115154288692),(1331,228700096462856),(1334,16712007863),(1336,136349710721076),(1340,262470492037476332793191841836),(1341,17181909207),(1342,17181909175),(1343,12617670708),(1345,7933005284632488460420),(1346,9445872513898734166068),(1347,14765711508),(1348,3137879),(1350,140754468184116),(1351,262463237744544753136515039236),(1352,139102315061396),(1353,13134536697924534214661),(1355,3416373),(1357,47832447000583),(1358,112713432014995),(1359,1396151622304178214),(1362,562985690300932113),(1363,138546787024920),(1367,1603336997244936233),(1368,3383655),(1369,7139715221655244070559828821950492),(1370,25636331582),(1371,116010759012502),(1373,37783027477041820805316652),(1374,16040648878),(1376,1117002668414541833),(1377,1153060609405452476),(1378,175926222905385),(1379,7895769466833195245621),(1381,633901471001066607665733009607),(1385,292766964819312678),(1386,1135012671898640540),(1387,1117016417613095127),(1390,37783433282875301464145940),(1391,1711436584387518493),(1393,1878122549037973564),(1394,135254830145686),(1395,1396151622304153638),(1397,563000535318773820),(1400,905311496569036933),(1401,9335083923479846879284),(1403,17614238568164833406926900441416704025),(1405,123705931047065),(1406,9297843613623650787352),(1407,175926222913567),(1408,3449161),(1410,3579082725450735730696),(1411,436893149219569672),(1412,549473243091058726),(1413,1139514621251829812),(1414,1711498158918287420),(1415,563017030140919868),(1416,1855551774141546556),(1417,1387141674270367780),(1419,100616321007668),(1421,175926222970928),(1423,13134536697924198768681),(1424,67076719607870),(1425,549492486222389279),(1427,3514711),(1431,208915598639164),(1432,562980193346830367),(1433,9187347844051626098845),(1434,436899745752399932),(1435,4612235510912603635741),(1438,77380550686333686760734924),(1439,56826646970648284337075241601200218116),(1440,4612235516959917588540),(1441,563009331411722288),(1444,391851652568784904),(1445,139103321989273),(1446,105011749855324),(1450,77380550686333686760472748),(1451,1261030437330010129),(1452,15238334711008191758376),(1453,138555176222816),(1454,1008875042450710581),(1456,103366375276596),(1457,549499631839928358),(1458,16711950460),(1461,250080512621246591017425248276),(1462,1071986468787331217),(1464,3210062261838185570335),(1465,97868145918004),(1467,227053513662486),(1468,495451488509157417),(1470,11437260579116140453913),(1471,25636094003),(1473,2287643984011888607240),(1474,7932987261437885997188),(1475,170982246301758),(1476,421967748591690496340042742049644080152580),(1477,139104865722574),(1478,100061396803607),(1479,30528070408622419048865812),(1480,1002816059322052934992117514246),(1481,1396146124611723286),(1483,15385575404921151725609),(1485,1010196854899879905402200621122),(1486,3210012722241009295368),(1488,1261048030589820950),(1489,563000535318757431),(1490,1261037034399662085),(1492,126035128835757662777286697),(1494,1860034479759220777),(1495,89464237222577360865640473),(1497,47522050972915565068371924547673440273),(1498,9335174028461703037104),(1499,16979828883),(1501,563017030140600349),(1506,76169411045731338307141684),(1507,26296424243129542303277076),(1508,549492487027695647),(1509,15385147562956551528489),(1510,1008859098927800343),(1511,14430011540),(1512,1153027619090071604),(1513,68723839246367),(1514,210014908719135),(1515,1153060609606516909),(1516,2398324448454548594696),(1522,1860047125082587158),(1524,1950140553945595912),(1526,136905708339425),(1527,12886466733),(1528,117657945956485),(1529,136904298913985),(1530,55011880739633654969933878),(1532,1117010917370028164),(1533,136904298733751),(1536,564564134120622557243135541312),(1537,77379554359460933263442077),(1538,105016045519022),(1541,4095582550115855319084),(1542,4058720595963330093081),(1543,123709487816756),(1547,14647106643980540108804),(1548,391853303446970393),(1549,1153060609605869629),(1550,153933305790469),(1552,47522050948155554692703369871835144196),(1553,7416370328337436999816),(1555,115458989695109),(1558,1135037413527748797),(1560,9445602263833748193440),(1561,77378373745326065200660625),(1563,1121523861571182644),(1564,1153060609606852796),(1565,103365100068916),(1566,115461875507252),(1568,118210654576692),(1571,140754200477897),(1572,30528992813382848521510932),(1573,11363757328498919055401),(1575,1153058406689931318),(1576,563000535318757407),(1577,68723839303711),(1579,1108016912255041711),(1580,139102315061300),(1582,76473819180403598176731188),(1583,4058738595516285100070),(1585,8043748802220925706402),(1588,4501397412237050896409),(1590,9076662876008936013876),(1591,1860034478551121942),(1592,1121500773101920308),(1593,1153045213155139729),(1594,139103322128532),(1595,1139516821281816738),(1596,7379517332448382099481),(1597,562985691576139807),(1598,210015110414398),(1599,210015110045727),(1600,9297978754048064987190),(1607,140754200363191),(1608,16712007895),(1609,16711950537),(1610,1540278906215718937),(1611,139101711081605),(1612,30528587007530124731269128),(1613,1153060608666992797),(1614,136343133036567),(1615,12101519016052702519301),(1616,436884901539864605),(1618,563003284097769503),(1619,1445681871416770596),(1621,106113879220276),(1622,103366039478324),(1624,227057540194335),(1627,14647012062339038109700),(1629,1261030437598470149),(1630,1612349146516611113),(1632,68725987049534),(1633,108313439338637),(1635,14647012049144898576388),(1636,9445872497402972487732),(1637,10920801284648174125081),(1638,120960373202996),(1640,549492487027613727),(1642,7674777890300112208007),(1643,16643514423),(1644,23624130657),(1645,139103322087625),(1646,16643530815),(1647,1116961433574932545),(1648,14765039668),(1649,83568722632728),(1650,28455157870),(1651,2213847999418284015624),(1652,62871559003799854209179781),(1653,25636069407),(1654,14698127508),(1657,208924121587772),(1658,1116922946909315080),(1659,120960708747316),(1660,84672462872628),(1661,28790497372),(1662,74357129229057802105979026),(1664,25635987503),(1667,1116992765897678856),(1670,8597128604234179313716),(1671,2804229396311583113222),(1672,26296830094016060927975446),(1673,123708548292741),(1674,193528475688981),(1675,8265109703064537825376),(1676,563003285909807135),(1677,23623114829),(1678,227065795158071),(1680,1612349146516873289),(1681,801736402056486964),(1682,195720318328900),(1683,262470492037476332790507159556),(1684,1153060607593127988),(1685,119696643127111071534956573),(1687,168797668150216573936684183442075429158916),(1688,3129451),(1689,68725987049532),(1691,5801467372029653294544076086099986),(1693,120960709066900),(1694,12101424440460527869977),(1695,1441187617906696221),(1696,188022327025683),(1697,175930249584699),(1698,3579082729298489434137),(1699,108312969494662),(1702,10920927381589449711621),(1704,1771072098453726330888),(1708,616558824216299311820578299929),(1709,1950081180317696017),(1710,7748321630426986422324),(1711,436899743067717640),(1712,14905446628855839596585),(1714,9445602263833748308143),(1715,7896071240446439505981),(1716,67074571862047),(1717,1026936177184374916),(1718,9150584977888808198276),(1719,968389382095954055),(1721,67074571878460),(1722,549474892828336157),(1723,8296213653172345526844703732006918),(1724,1153027619290603581),(1725,123708548587677),(1726,1153060608197230779),(1730,16980582615),(1731,154485746229270),(1732,193522435891229),(1733,106115355779234),(1734,123708212748441),(1735,16711868609),(1736,9445602263833278390417),(1737,3579028678404768735254),(1738,436893145997934600),(1739,63475837256996001871011892),(1740,436899197472710678),(1741,1153027620096680081),(1743,118210989957172),(1745,60477501997087),(1746,2398355982998930006038),(1748,16712122569),(1749,16711868617),(1751,193528073035868),(1752,25636610158),(1753,1441187618913361937),(1756,14020088513050138124341),(1759,16712007873),(1761,193520556646417),(1762,83568722632727),(1765,8154397739816322244744),(1770,139103322013844),(1771,1153060609606852828),(1772,1139516820879065248),(1774,563003284097785885),(1776,436896997980053512),(1779,136902620020800),(1780,1139536614907412668),(1781,68725986730013),(1782,76471679385118692879810695),(1785,720660062750679092),(1786,16980582646),(1789,436896997980053526),(1790,1153045214363574432),(1793,995348849801969686),(1794,1724926489730007071),(1795,87971199090823),(1796,4501446954581060010003),(1797,932334193576419462),(1798,4612122918174616682518),(1801,227054990204966),(1802,6493974569610265034833),(1803,3579060207452061687830),(1804,140754200477925),(1809,77380587570808584925880382),(1810,139104932782273),(1811,1153060609606557853),(1812,495449840919560214),(1815,16711950519),(1816,7084112709445952643097),(1817,14765711556),(1820,869299743725330484),(1822,139104932921559),(1823,195720318328868),(1824,114859316620756203868667949),(1825,563003285842878486),(1826,1121523863449501750),(1827,14765670533),(1828,968358592548855860),(1829,10330568524685056909337),(1831,9335174025162362724404),(1832,1153045214564942025),(1833,120959769223301),(1834,1153051262549876912),(1835,1711436584052072477),(1836,1603336997177827369),(1838,1121520017039089871),(1839,562985691240636438),(1840,120960708747417),(1841,84633957858852359148658713),(1842,262470492037476332793527459884),(1844,1139548160517439645),(1845,999917328803684502),(1846,13208323668172058583081),(1848,1108003719927685270),(1850,3579082717203190243353),(1851,139102650605716),(1854,563000535318519837),(1855,7121267466852080189492),(1856,1878056574447427625),(1857,1116979029519540358),(1858,1441187619047546897),(1859,210015110045751),(1862,391851654850732073),(1863,1396146124611641369),(1864,1153045214430175377),(1867,122608030015634),(1868,1441187618577842207),(1869,11806479192864413949969),(1870,2287643990609361059862),(1872,1139538264443338916),(1873,1108003719927357575),(1875,1261048029516054545),(1876,16980582601),(1877,1031445275578392782),(1879,9445872482559699771552),(1881,139102650998985),(1882,139102315061401),(1883,139102650605721),(1885,1153060607593439420),(1888,68916188110876350577016884),(1889,14765203603),(1891,14765236371),(1892,123323420585954960200024130),(1894,123709823656081),(1899,112713432015001),(1900,391848905400557590),(1901,11437373174605322559513),(1902,1108007568822427783),(1903,9298059812248247607377),(1904,127557107785864),(1905,14130660868559001141284),(1906,1544778657552711748),(1908,120960708714548),(1911,1117020815994978345),(1912,1121518367436030152),(1913,115462211051653),(1914,100616321081396),(1919,122060220588185),(1922,1044958822098567304),(1923,1116946038264397877),(1924,16845930644),(1927,139103322128580),(1928,108312164221061),(1929,15034212557),(1931,16711688375),(1932,16711983287),(1933,391853303447068703),(1937,136904567349431),(1938,8818588620008420090052),(1939,15238406781245405315094),(1940,1139531664957227170),(1942,108209707982415902366040070),(1943,1107986123714625588),(1944,1139540462862344349),(1950,67073900716079),(1954,68725987041340),(1955,16711950551),(1956,11363649242107862130708),(1958,3210003715043230949396),(1959,454911396019486742),(1960,16711753911),(1961,139104932602039),(1962,8191322755910046236806),(1963,8301904128513567621172),(1964,563017030140698653),(1965,58035486799474759088373812),(1966,120959769190533),(1970,3210003713942242926612),(1973,1396149973036736553),(1975,8707908152267560771760),(1976,17181909221),(1978,15385147558008749203492),(1979,136904567349449),(1980,9445795942808659017921),(1982,1337624618357661737),(1983,9335079445721226248392),(1986,454893802491346985),(1987,1540278906014588953),(1988,139103322169540),(1989,16979828788),(1992,118207768846472),(1995,100616321048628),(1998,139103322169477),(1999,1153060607593242676),(2000,8117414157133615865989),(2002,227054990204990),(2004,1783486482448072748),(2006,8560226109437932413073),(2008,8412706204991989809284),(2009,14020088513049668321325),(2010,1585335794821341257),(2011,869283249305419806),(2012,1044949476249747465),(2013,14765154356),(2015,139104933036233),(2016,210023566729366),(2017,9076667379610442629270),(2018,11363487112520941248532),(2020,983009019209995691254937231378),(2021,1139534414273028249),(2022,391851654179528729),(2027,11363464594522804396052),(2031,479138343962291101425352960164701283926060),(2033,9445872497404247515284),(2034,114859759342613973703311405),(2036,14905446628856040955950),(2039,195719848296484),(2040,725163654659670032),(2042,842263300809064500),(2044,62569032400989367489888392),(2049,77380587377136757714043042),(2050,136905708314817),(2051,869299743725289634),(2052,9150575962989415014534),(2055,563003285305827357),(2056,47830702170131),(2057,1013416031312691357),(2059,262469585527588075255755751428),(2060,1860122995680010305),(2061,4612077876679308206105),(2067,1139548160047980764),(2068,1540340479806816278),(2076,8560253131035562279046),(2077,53881908879382),(2078,2150158273491163044391430960373764),(2079,47833654960135),(2081,391842307055493139),(2083,9445602257236141539471),(2086,136904567169207),(2087,32039855025575894636969988),(2088,25636610095),(2089,495431697299791889),(2091,1261055726500126740),(2092,9445872513895646904477),(2093,1139536612759576738),(2097,1032519373351505834276999733268),(2099,562997786338320409),(2100,1139547607807819828),(2101,136345280765975),(2102,1117003218775326857),(2104,3726548576804404535316),(2105,436896997912944662),(2106,136345280520215),(2109,86321931657268),(2111,14429757573),(2114,292768064666509332),(2115,35738289143859),(2116,35738154885158),(2117,115456917184116823649951788),(2118,391853304118173737),(2120,1261055727171215367),(2123,131406069620886),(2125,227060359028809),(2126,9334921796641302454417),(2127,5132036476173130536090726915252366),(2129,1585320400316342301),(2130,8560226109437932413063),(2136,3210026231940379811865),(2139,76473745677187067761393736),(2140,16711983329),(2143,1108009218089869462),(2145,3579060207449779937300),(2149,1441235448004837400),(2150,67405252188283597323616392),(2152,136354543149262),(2154,292766964684939284),(2155,195728975372324),(2156,14905446628856040898589),(2157,1026935627428962436),(2160,139104932782281),(2163,11807303351597028188180),(2166,125908712800453),(2167,1860034479222153238),(2168,68723839303735),(2170,188022595969046),(2171,1396146124611772457),(2172,136904567431383),(2173,16980385952),(2174,11363649245956488470569),(2175,1116946038264340509),(2179,16980336836),(2180,123151745474615),(2182,11474329707649832394781),(2185,51177326549277879107529656045695811590),(2186,68723839262749),(2187,3210003713942108708886),(2189,15089733919008555704326),(2191,168797668231353639991157475904853425307652),(2192,1010191112170163810792387452994),(2197,12101455965657785245721),(2198,1860034479759302687),(2199,15238019463983017828417),(2201,2150098845719558013830939430526982),(2205,188022327025671),(2207,1585320401323024457),(2209,17249050688),(2211,118209782268051),(2214,154487893975119),(2218,9298127371192272715900),(2219,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676426 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c36e8c4b1575 0x1f1438c8a11019e 0x1aac03d84730f9e 0x25c4444844d0c12) (w 0x35bc4b3896312be 0x10b478b8b8510fe 0x3a8c54380fb1c66 0x391c0788ec7091a)) (q (w 0x3429386970ae2 0x2224718894881a3 0x11ac52440f192e2 0x34407890050492) (w 0x15c42938e331c8e 0x3466c280450d2e 0x11a078c6f50c25 0x1db438c880f13da))) (q (q (w 0x202c400810701fe 0x13e46e18d951b26 0x375c31c84b6808f 0x15c406887a28203) (w 0x1c9400f40d1801a 0xe547eb410b8e26 0x2abc03d882e8237 0x88e2ca86a68347)) (q (w 0x236c09c83df0725 0x236a1c9ce270d52 0x22f4082848d8b3a 0x134e34d85d0896f) (w 0x20c2177c2ef1ac9 0x14b600686150812 0x15c4296839312b5 0x26bc8a1804512de)))) (q (q (q (w 0x1adc0804393808a 0xc1c6eb85af0203 0x14b600691431e52 0x3a7454b81a5065d) (w 0x3a3c09c83df0f22 0x256a0d2c1050622 0x15c446d81a509a6 0x34444d8393117a)) (q (w 0x165649f88da8727 0x28c445d459d9136 0x32dc0b745d189de 0x14c306463f89d2) (w 0x23dc23e46af8482 0x178c0ca8445157a 0x14bc69d8375047a 0x1408a8325228e))) (q (q (w 0x1a6c18385270d5e 0x401a357c0130b5e 0x90436982690432 0x136423e4219801a) (w 0xdd447885e309ca 0xc9429781951a76 0x3c4c10c8005022a 0x4c5fc86af0ab2)) (q (w 0x1a6c293809f0b5e 0x2b040924219860e 0x1f22357c99910ee 0x138c3eb86af03aa) (w 0x1832271c009089a 0xebc070823d0cc2 0x10247d080af011a 0x386006830703aa))))) (q (q (q (q (w 0x173c67585d90fb5 0x1ffc1d7ca110d56 0x261c07088771b86 0x1abc0ea80d681c3) (w 0x14c13390070556 0x904369844d00ae 0x3845fc80050ab2 0x236c34d85271332)) (q (w 0x34183859512b6 0x394c541854e81af 0x256c34d852701ae 0x3ec206bc00d0b2a) (w 0x236c293899901c2 0x3864db859512b6 0x38472987f10009 0x16544ad80d71e26))) (q (q (w 0x180a06bc9b7135e 0x3b8c189845b1816 0x14943db820d0f3a 0x12243bd87d50e1a) (w 0x201c0e585b7099a 0x216409b8753103a 0xdb442d885310aa 0xa4c1e285cf13a6)) (q (w 0x3f0c1ad822b030a 0x55c19291470a5e 0x26dc06b80e3022a 0x256c34d88db0432) (w 0x261c4dd853f0b2a 0x15c44e189af0d56 0x15cc2bc804512de 0x26bc4e1857d117a)))) (q (q (q (w 0x386729899881af 0x3852023c075008d 0x1abc58381d50616 0x266403d805700a6) (w 0x1f5c7b74053889a 0x362c3f185e10bc6 0x64c0ca8d3b06ea 0x1408a83250a5e)) (q (w 0x4c5fc855900a6 0x3434d8527013e 0x1a6c271855880a7 0x226430d405788d6) (w 0x2a5c40789ed0ed2 0x2e84071c7370e76 0x21dc1858057025e 0x1144b7807b008e))) (q (q (w 0x81c29389871376 0x270c2be88bd136e 0x15f445e857101c2 0x2fe457240579386) (w 0x25bc2b8805300ae 0x35c2be88bd008a 0x236c49f895b0d36 0xe4c4e189af1136)) (q (w 0x46c414405381a2 0x1cd454b8a11019e 0x122488d81710e6e 0xfc03d86ab0ba2) (w 0x19aa02bc9871376 0x17842f184e509b2 0x34ec1ba8d8b0fc6 0xc942978193032a)))))) (q (q (q (q (q (w 0x2fe402b8005022a 0x149c04f80131332 0x270c49f895b0d36 0x3a5c0dd4013801a) (w 0x7547d080af073e 0x382005c1270016 0x26ec0058877008e 0x139c866400b930e)) (q (w 0x29408a81950b4e 0x7541858057000a 0x26ec235804710ee 0x24fc4ad8bf9130e) (w 0x15e4d7889b11b6 0x2a0c052c19518c5 0x26642aa8d6f2012 0x26dc0058bf900ae))) (q (q (w 0x1a6c0298f130026 0x15c446d893f12b6 0x15cc2bc804512de 0x35c293857d117a) (w 0x26bc44d83931386 0x256a005c00d01a2 0x3aaa001c28d0006 0x3d52009c5a10b46)) (q (w 0x149c29b87590e3e 0x1be42b887f500a7 0x15e022896f0016 0x18ea067c00d2025) (w 0x1be402b80d183b2 0x11ac022896f0016 0x19b462b865480af 0x1b0c50e862d061e)))) (q (q (q (w 0x1aac1d788410f06 0x6944ad869b072e 0x168c18386f9130e 0x236c2bb850d093e) (w 0x226c00189c3117a 0x15c2b28015136e 0x344022896f0016 0x2c022896f0df2)) (q (w 0x81c4a08f78802b 0x4c2de89b71dde 0xc4e1889b00a6 0x1be43fa863b117a) (w 0x3b44cc80150ae2 0x344005804512de 0x2c022896f0df2 0x14e0058bf3002b))) (q (q (w 0x2c7a02bc00d0f45 0x2e1475190710bda 0x3b4600842d01f6 0x149c7198a871c8e) (w 0x25a42e785710d2e 0x93c1b28949001a 0x14c444896904d6 0x5487c8e5d0de6)) (q (w 0x2e02285710016 0x14dc72386cb0dd5 0x14e2b880158a4e 0x35e022896f0016) (w 0x14d4876867b1ce1 0x289434586b71c8e 0x450c2b886391bae 0x173c624895a81c3))))) (q (q (q (q (w 0x44c002842d00be 0x14dc723853501f6 0x25bc00585710a4e 0x15ac478411b808a) (w 0x26da093ce710aa6 0x270c02980e10236 0x14e022896f0016 0x22f2070c14f0035)) (q (w 0x26bc029857d1cc2 0x1722029c00b0ae2 0x7c4db80130df2 0x77c2b882d112b6) (w 0x270c076839701ae 0x1144b7800b1696 0x1be431d405380a6 0x22f42b88e6081af))) (q (q (w 0x25c2029c00b00a6 0x259c455857d1b0a 0x2c02980f3008a 0x46e00585711cc2) (w 0x313a0a7c5710b7d 0x25a42a48813003e 0x15c487c86f3025a 0x46c2d2814f01e6)) (q (w 0x15c4022800b00a6 0x18e472a8b8a8017 0x450c183852d0b5e 0x2064208404587e2) (w 0x2e2a029c00d06ae 0x401c1d886410b0a 0x450c34d830700a6 0x46e006852707e2)))) (q (q (q (w 0x34ec5c586d10741 0x8f41338039007a 0x2fe4046830718ee 0x1aea096c00d0236) (w 0x4b4208900706aa 0xc1c08d8bf9011a 0x79400683f12286 0x400a046c00d1bb2)) (q (w 0x18343c6823d200e 0xc1c10885170136 0x37ac4e1409b801a 0x26bc25b895b011a) (w 0x39da046c89b117a 0x226c046848d01f6 0x14120835c8237 0xad4297821717f2))) (q (q (w 0x6cc0da81af0e66 0x104480383b10c82 0x46c4ad869b1bb2 0xc1c1f883b32286) (w 0x3a08dc00d011a 0x1dca096c5990b12 0x270a0a7c385072a 0xad20c9c11b0b3a)) (q (w 0x124400280b5042e 0xd5c1ad823d064a 0x4bc5a6869b0da6 0x18b4405873f02d2) (w 0x34cc4f885b706f6 0x2b0427c83070d56 0xc1205ac99910ee 0x1cc43354195969a))))))) (q (q (q (q (q (q (w 0x28bc414864b0ab6 0x26ec4db89f51176 0xe541c28307130e 0x1aac4f9862d1a66) (w 0x69604f82110016 0x16cc3ff8a11016a 0x236c699837b032a 0x30406a40b58016)) (q (w 0x331c390814f004a 0x266456084f91d4e 0x41c43b89871376 0x28440ca80b5034a) (w 0x202c3ff873f0e4e 0x34cc2d989f306f6 0x9635588db0016 0x122c78986771ad9))) (q (q (w 0x117425d40b58a4e 0x19dc04a8441092a 0x64c012895a812b 0x226c046811b1386) (w 0x13cc23a4025935e 0x2c6c2dc913f0572 0x202c54f8ab507f2 0x1cfc4f38a110f5e)) (q (w 0x2361e887350e7a 0x236a08dc3d11669 0x64e4b7800b1cea 0x5c415f81310efd) (w 0x1ec439f83fd02d6 0x16cc1c3827d1016 0x2c46d84cb07aa 0x5ba098c999130e)))) (q (q (q (w 0xafc3bf8773198e 0x202c3d8873f15fe 0x16cc1c3837d04fa 0x3fc46d84cb07aa) (w 0x26ec0058131020e 0x26644d7896f130e 0x25ba098c89b004a 0x2a740524195a1fe)) (q (w 0x2fe40028555022a 0x64c4ad869b1ade 0x65445e8527012a 0x26bc44d8131001a) (w 0x25844cc4025804a 0x26bc01280958016 0xba052c89b020a 0xdec276825d08ba))) (q (q (w 0x203c40583350b6a 0x2c39b873f152e 0x1af404f89b7040e 0x134c7388b8a805f) (w 0x4bc09c895b0d36 0x2fe208ac5271136 0x2e2c6318e71011e 0x256c34d84d30b0e)) (q (w 0x1d443b85171262 0x236c08a802f02ce 0x149c012896f2286 0x26dc44d8105135e) (w 0x22f40528eb3013e 0x22f44d790ff001a 0xbc3c389c2805f 0x29404f89b7040e))))) (q (q (q (q (w 0x944d7889b117a 0x26bc04a889a805f 0x42c4ad40a5804a 0x26dc30a859b2286) (w 0x745fc4115813e 0x2abc47884351ce2 0x29e40a7855b0f66 0x16d431783e109e2)) (q (w 0x202c7a486c116fe 0x2a5c40789ed1422 0x26ec39b87350e7e 0xe541c28527130e) (w 0x2c10386ab15ba 0x14bc00241318d36 0x49c3b886772012 0x2d434d8ae51ce2))) (q (q (w 0x59a093c5271ade 0x23c03088770262 0x110422e84ff08fe 0x49c0978bf90cee) (w 0x270c49f895b016a 0x27c4db88db022a 0x26bc44d80a508d6 0x256a052c02f004a)) (q (w 0x188c30a8b7f16d6 0x236c65283d51386 0x29404a809f136e 0xbc01289af1136) (w 0x29610380e2812b 0x34ec71380370895 0x450c1d984991e62 0x274a01bc1ef0b36)))) (q (q (q (w 0x2e84663814f07c2 0x202c3ff873f1422 0x2d608385b31a66 0x266446d80371386) (w 0x3ec4c389bb0016 0x33ac547403792de 0x38e3b2885304aa 0x157c3b1874f038d)) (q (w 0x343c3ce8255017e 0xcac3178a8f097a 0x2ea417c8899155e 0x17640718a97101e) (w 0x23c03088770b9e 0x131c22e84ff0976 0x2fe433b8441092a 0x24fc4ad8127025e))) (q (q (w 0x270c10386ab11b6 0x11ac04f8115136e 0x261c4dd800b006e 0xde07f8107135e) (w 0x1602047c38b1a65 0x16cc6af880b026e 0xdc548865081c7 0x149c017809501f6)) (q (w 0x9601289af1136 0x37f4868850f0b99 0xa42017c1e11226 0x344344037801a) (w 0x45600689f6812b 0x31da093c00d1861 0x345854131801a 0x6560068c328327)))))) (q (q (q (q (q (w 0x10a20d2c00d107d 0x3424941af801a 0x6d60068d228367 0x37620ddc00d1b15) (w 0x3426841cb801a 0x8660068c0283df 0x401a127c00d18b9 0x347ab426b801a)) (q (w 0xa4600683a6851b 0x416215cc00d1e51 0x3484e42bf801a 0xbe60068cc885a3) (w 0x39fa182c00d0811 0x3482d432b801a 0xd560068e0a866b 0x2cca152c00d0549))) (q (q (w 0x341814375801a 0x46600681188607 0x14c21c9c00d0cc9 0x34129439f801a) (w 0xe86006855684a7 0xca21d3c00d15f5 0x340654329801a 0xe76006839c8197)) (q (w 0x190a1d7c00d09bd 0x343da43e1801a 0x3ae00680ea8813 0x1fe217ec00d05f9) (w 0x340df4429801a 0xdce0068372837f 0x189a212c00d0849 0x1d40b3400d801a)))) (q (q (q (w 0x25bc0018196886b 0x22f20cbc89b004a 0x25bc37c819701a2 0xbc56040d1804a) (w 0x1be446d81c302ce 0x1c6439f889b020a 0x2104508884d0e9a 0xe5c00586ab0d8a)) (q (w 0x944b780031386 0x3444ad80cf117a 0x2db2068c02512de 0xac402680dd05ae) (w 0x65420b826b055e 0x37637c851903c2 0x34601280ed01a1 0x4c41b41958ff6))) (q (q (w 0x2c20941978b1e 0x960d880248387 0x270c068838b0385 0xd9a012c195004a) (w 0x4840dc40d180be 0x1b2c7c88274832b 0x210213ac09d0a4e 0x163c01a42af9a3a)) (q (w 0x3fbc1058c20806b 0x1e443cb880f0ea2 0x76c115887706a6 0xf40c1812f04ce) (w 0x7461386c7085a 0xf7c1aa8d6b179e 0x11446d8b8b136e 0x26ec18386cb002a))))) (q (q (q (q (w 0xc444b788bd130e 0x26da00ac0250a4e 0x165c0858535088a 0x3dac67d87968417) (w 0xa0433642b187be 0x135c50590970aa2 0xcd431c83550cf6 0x44344db8373032a)) (q (w 0x23c446d83df1ed6 0x450c17f80150416 0x149c4ad896f117a 0xabc56f4015804a) (w 0x26bc45e80151386 0xe4179401592b6 0x10640bc82670262 0x76c04b8eaf0742))) (q (q (w 0x3440124039860e 0x35a00ac96f002a 0x944b7801503be 0xd601a8024802b) (w 0x52068d1151385 0x35e4d788bd21fe 0xd606b80350029 0xe2401a81c31385)) (q (w 0x9d400ac8bd002a 0x3daa01ac96f004a 0x27c4db910d19ae 0xd44ad8015117a) (w 0x1df4166898881af 0x35c34d815500be 0xd44b78025002a 0x5407689af08ce)))) (q (q (q (w 0xa140708182802b 0x9400a81d1023a 0x2cc446d403592de 0x8cc75b89c300bf) (w 0x256c188810f12b6 0x25bc00a8025021e 0x3adc3284035806a 0x26bc01a8015004a)) (q (w 0x13fc22e85ca806b 0x2ad427b882881af 0x1ebc3268a11100e 0xba47428da30f4e) (w 0x164473040e187aa 0x560128015006a 0x9611783cf04ad 0xd638888010b65))) (q (q (w 0x168c009858d001d 0x6cc0a98e708027 0x9344268b2e821f 0xa9a0d9c3d10716) (w 0xe2c62841c38712 0x8be34b86f08417 0x26e44aa8f5312d1 0x95e0768952849b)) (q (w 0x330213ac6090029 0x9c2153cd331af2 0x52157c269094a 0x1da45d742cd9b1e) (w 0x10c414b873b0e2e 0x339c6a88171171e 0x68e03d82070346 0x25c44b080b51195)))))))) (q (q (q (q (q (q (q (w 0x25ac4af800b1b0a 0xb344b1888904ea 0x3d1c4b340b5802a 0x2d600a82cd016a) (w 0x1c408d870904c5 0x2344f581710266 0xc4427d89bf07a2 0x2341c58034811b)) (q (w 0x23638e895c806b 0x258407f80e311b9 0x193c11b8c5e81c7 0x3fc08d87091fd2) (w 0xc4427d803508de 0x252c4dc895d137e 0x361400a4035811e 0x23c4c580e28237))) (q (q (w 0x2c03d8035123e 0x1d942918708806b 0x3dd408380ff1382 0xe2c3558add15d6) (w 0x264c4cd8207139e 0x46c01a8973132a 0x2c00a86091076 0x163c4194035816a)) (q (w 0x3964547408f8362 0x250c44c85c31526 0x235c10385cf175e 0x1db438c88110f72) (w 0x213442387bf0f62 0x2d6c1c58b2f0366 0x2c29f807b0236 0x82c5ad40e3802a)))) (q (q (q (w 0x38c4c888d1011e 0x2c00a86091076 0x12a201ac035016a 0x2bf2071c0150b22) (w 0x46e05a80350236 0x22744228c5110f9 0x46c449808f01c6 0x2c00a80b5006a)) (q (w 0xd46d58014806b 0x18140148968806b 0x2a5c4078769103e 0x25c43c887951c7a) (w 0x8cc1ef8b310696 0x1dc47d8408f8622 0x3bfc73880091e26 0x55434b852706ce))) (q (q (w 0x23c4a480b59e46 0x16b407986091196 0x1b243398b0881c7 0x8cc1888555089a) (w 0x207c38288b68237 0x1e541c3837d0712 0xf441198f6b15a6 0x328445441338622)) (q (w 0x29f430281331192 0x149c3738eb51c7a 0xfcc15888dc8417 0x16b410580b5011a) (w 0x46a071c60901c6 0x43f44d481951a2e 0x254c7b58791152e 0x259c05a83d50ed6))))) (q (q (q (q (w 0x1a5c2938f4711aa 0x2d6071860901e6 0x23c46540e3845e 0x3cc4a480f301c6) (w 0x4552047c0b51ea2 0x3eb424381190886 0x21e445f80990a2e 0xa446081c31372)) (q (w 0x203c3b4881f0f4e 0x1e443ca89e7152e 0x43840d98233153e 0x38c04780b50c22) (w 0x3d44047808d0053 0x95a046c0b521c2 0x2d40468f510052 0x2e0058015006a))) (q (q (w 0x2b040b4401589c2 0xd662988da8053 0x25e44e9905107c5 0x2692046c9e11422) (w 0x23e46d800b1eca 0x41cc244911b0171 0x92c0b540b5a07e 0x4661c4911681c7)) (q (w 0x842fb89831711 0xc441a7872f1c82 0x866d889ed0d56 0x210208dc30b01b9) (w 0xd7c6e1419597ca 0x450c02941b39d4e 0x453453c4053860e 0x5ac72189f5072a)))) (q (q (q (w 0xf7435581411e9a 0x44ea105d06707ae 0x2e243848797164e 0x21043c18e410eee) (w 0xc4408380ff04c2 0x419c1eb83dd0d56 0x8de1e29066845f 0x10144d1864d0911)) (q (w 0x27d47a2904f13ba 0x95e355820700ea 0xe1416f808d14f1 0x339c6a88735229a) (w 0x3d2130c0750e86 0x1db4508808d05f6 0xe1454782550ec6 0x27d4130810704ae))) (q (q (w 0x176410380752086 0x1712046c5cf0d56 0x41cc6cc89b70f02 0x26ec4c380452146) (w 0x13bc69340f588a2 0x16c40c58187094e 0xe5c2be81a90356 0x19c03880f51386)) (q (w 0x261c0828e4b02d2 0x226c09d896f1376 0x3d600589a511b6 0x2694228874911b5) (w 0xbbc14841878016 0x6a68a183b30b36 0x18b4318847d136d 0x2aec27683950d86)))))) (q (q (q (q (q (w 0x210c3558ceb0c96 0x6a44e185b31b62 0x3d445e818712b6 0x4ec4b78987060e) (w 0x269422888db1136 0x1ffc42c827b0016 0x1cfc3a689ed103e 0x1f9c3f589e1164e)) (q (w 0x236c44d85f10fde 0x3d60058999134a 0x6a40e5809b03c9 0x26e4b789c32286) (w 0xccc67583951051 0x413c1068457130e 0x2c4d289bb1a36 0x350468d904f020e))) (q (q (w 0x202c5108a0712f2 0x1cfc54b89e11422 0x4ec4dd87370e6a 0x26c4d288db1136) (w 0x16b407a801512b6 0x22f20c3c9b70016 0x3d42d6809b1776 0x7541558c228353)) (q (w 0x1ac13888770452 0x74083816900c2 0x19d40d489f5209e 0x28844bc8d410a86) (w 0x236c44d813b1376 0x25bc4d283070422 0x16b400a895b0136 0x27c0c389b70016)))) (q (q (q (w 0xe547d9418781ea 0x1aac6d88ceb1816 0x1ffc42c8e431a36 0x1f9c4f08b2713da) (w 0x261c04f89b7030e 0x269446d889b0276 0x3d400a895b0136 0x21da04dc00b0b5a)) (q (w 0x38fc20a88171ab6 0x3cc41d8862d04d6 0x18bc88941878b36 0x2abc71f913b140e) (w 0x1cd454b880f13c2 0x12220d4c2070e6e 0x390c355903b13ea 0x61c4e181a90902))) (q (q (w 0x256c82189ff117a 0x26dc49885cf040e 0x25bc4dd8987013e 0x269446d889b0276) (w 0x26c07a846b0016 0x269478d89988137 0x1cd207ac8db0016 0x22f408280290032)) (q (w 0x3d44ad80cf01ba 0x2c4d288db0276 0x266404d89af1136 0x256a00cc96f060e) (w 0x226c00589a51832 0x2e200cc0191332 0x236c09d8105072e 0xc4e1800b134a))))) (q (q (q (q (w 0x226c4b7809b135e 0x26c06789ae8053 0xa445e801912de 0xa46bd88bc8033) (w 0x6404d89af12de 0xa627390d08033 0x2a5c4f08a1f138d 0x3e9204dc7370e6a)) (q (w 0x202c3ff882d1382 0x5c45c884e91a56 0x4d409f81050136 0x92c5d2409b9a22) (w 0x2d44d1911b00e2 0x174481f85790912 0x3d61c586ab1a66 0x71c0e482c50189))) (q (q (w 0xda468d87f70aba 0x3164dd898720e6 0xe2c7218d1b0169 0x1d4c3ff8723018a) (w 0x1fbc4f080770e02 0x28845a4903f13b6 0x114446d813b2162 0x26644d289bb130e)) (q (w 0x226c00c89af0016 0x122488d8960816b 0x1fba062c4f30946 0x4d4062892b0b02) (w 0x114481f89dd160e 0x1ee2062c07b06f2 0x1ec438482b71fd2 0x1fbc03880ff0522)))) (q (q (q (w 0x40fc4ee89db117a 0x236c09d90b10be2 0x226c00c89bb130e 0x114405a86ed0b1e) (w 0x266400589a51386 0x12b2038c019098a 0x13743d790e70002 0x1cdc39e8a970e22)) (q (w 0x24da05ac38b02e2 0x10e489541878796 0x1eac4fc86331602 0x358443a89c11686) (w 0x3fc88d87090f7a 0xf4c1e580b5020e 0x1aac1c5903f1ae6 0x292c3cf843e8357))) (q (q (w 0x201c3d485b71a36 0x43c1878b152e 0xe2484283d30796 0x22f483a81188003) (w 0x226c00589a50032 0x128c4f090f4838f 0x415c4b68735229a 0x75609d90c307aa)) (q (w 0x1dcc4e0864f20a5 0x83603587030e12 0x26ec4c381d511b5 0x226c00c81c7033e) (w 0x59a125c00b134a 0x214c39f8983041a 0x1b5c3548bd510b6 0x43541bd838706fa))))))) (q (q (q (q (q (q (w 0x21dc46d803f0276 0x344c4c28c73000a 0x173c12589af0dda 0x270c2cd809f136e) (w 0x2c4d289bb130e 0x71c038889b0032 0x2d0c54b829c8497 0x1dcc22382e70f52)) (q (w 0xe2c03587030e12 0xe2c047889a80d7 0x3b22047c0190496 0x2784405911b21ea) (w 0x1cd439f914d08b2 0x2702125c16f13ba 0x83212bc3f91b66 0x343c557406380c6))) (q (q (w 0x202c40b913b1a36 0x3fc10386370fde 0x1fbc3a981cc841b 0x18c03e913b0082) (w 0x132c125838706fa 0x83446d813b07aa 0x41c23589bb130e 0x23c04f89b701fe)) (q (w 0x226c00589a500e2 0x1acc69b40418032 0x1e9c6b9874f0d62 0x1d0412b813b07aa) (w 0x1c2446d887706f6 0xfc63986d70e06 0x26ec4c381a50dda 0x1644504819f134a)))) (q (q (q (w 0x18c5e989c280c7 0x2c02089af11b6 0x3ec0e380710032 0x226c04780ff020e) (w 0x10648681788033 0x1e0c4f38cd70699 0x18e4db831121fa 0x25c0ed904701bd)) (q (w 0x16dc15c887709da 0x25b43ff85711b86 0x1c64cc83070fca 0x5cc066860104dd) (w 0x4c4029823d02ea 0xf7c1d0841112b6 0xc1c8a18071078a 0x8a2038c96f11b6))) (q (q (w 0x844138849b03d6 0x450c4d28071013a 0x25bc0228019060e 0x13e46fd40718016) (w 0x256c168887700fb 0x269400c8999002a 0x27c031408f8016 0x14a481484ba80c7)) (q (w 0x37e77984410a3a 0x97429984ff19a9 0x44c0028ded0dae 0x37c486817f1f82) (w 0x37e0e589e11422 0x4842348f0904a5 0x117c12e41218012 0x5fc08980051bda))))) (q (q (q (q (w 0x1cc423f8121121a 0x38fc216862d220e 0x269406f880d155e 0x2c04f89b7040e) (w 0xd5a06fc0190396 0x66c14483e5048e 0xc9429580f90a6e 0x21c0bb81751312)) (q (w 0x72c0e880df0126 0x18c4ad80938032 0x270c8a18071011e 0x7443d2406392de) (w 0x21044f084fc811f 0x22f206fc00b15be 0x114c41541218e52 0x21043c187ff0d86))) (q (q (w 0x13f42168ee48263 0x13b4294853b08a2 0x2bc26d846513fa 0xc2c0bc890d029a) (w 0x256c43b81d1023a 0x37c145807d117a 0x269446d89990032 0x2b8c29d40af8016)) (q (w 0x13f44f287e7085a 0x26242958999134a 0x21dc08e807f0116 0x37c355807d117a) (w 0x269403089990032 0x1ca203ec0af0016 0x22f40e88af1121a 0x26941458deb12b6)))) (q (q (q (w 0x1f446d80190016 0x2692031c96f00c6 0x3e9203ec00b20d6 0x370c02987ff078a) (w 0xe40a2887712b6 0x270c8a1819111b6 0x64031812f12de 0xe600589a51332)) (q (w 0x18404b812510ed 0x22f40e8811d02f2 0x114400c812f1bd6 0x266401c800b134a) (w 0x256a01cc06312de 0x44c0a289890fe2 0x26943be817f11b6 0x6404e812f0016))) (q (q (w 0x18c4b7803900a7 0x1e427c8de08073 0xb44057c87700ff 0x48206fc96f1386) (w 0x256c06f81218afa 0xe44cc896f00fa 0x269400c8063025e 0x426c1ab41738016)) (q (w 0x210450889d3078a 0x37c35581730d8a 0x26944cc812f0032 0xe403e895b0016) (w 0x3b0c4c4407d80c6 0xae413583570486 0x18b412941738762 0x203c5088e3f1f82)))))) (q (q (q (q (q (w 0x4bc2d988010ffe 0x5cc2b88b8b09fe 0x236c103814512b6 0x270c04f877d136e) (w 0x2c4d2812f0032 0x4bc0908d3282e7 0x18c4b781730032 0x43da01cc07d0072)) (q (w 0x1c2031d0510f26 0x1f600589a520d6 0x1fa446d814509f9 0x103c1e289d310aa) (w 0xc1c03e89c3011e 0xdec4b780190686 0x1f600589a50072 0x9ac15c86411c45))) (q (q (w 0x450c20882ef078a 0x23e4b783071386 0x21dc04b80b10081 0x21644038dc3023a) (w 0x20941e2826b13a6 0x23c1cb88bd03a2 0x6403e895b060e 0x266401c837b12de)) (q (w 0x1f606f89988083 0xc2c059826b081d 0x41cc1bb836c811f 0x3540e289d28163) (w 0x1ffc05887271422 0x1e427c8dc31016 0x29c46d808f10ee 0x4740de81c1030a)))) (q (q (q (w 0x261c2b885730af2 0x74435589991376 0x70404780ae814f 0x22f40e88999023a) (w 0x544ad807d072e 0x25bc01c837b0082 0x2be00589a50032 0x89c2e9892b0965)) (q (w 0x114c360862d056a 0x21644f687e9100e 0x22c4e9885310aa 0x103c7fc83c504d6) (w 0x1fc43b830b011e 0x29c057812d098e 0xe141ca88bd03a2 0x256c03e86ab072e))) (q (q (w 0x644c38041002a 0x266401c837b12de 0x1c2020c00b134a 0x270c020896f00a6) (w 0xf7c0d0834c80a7 0x7ec4db88db028a 0xe41bd80411386 0xc4400589a512de)) (q (w 0x4747f1407180a6 0x5cc049407d8b36 0x22f4029807112b6 0x270c8a1804100fa) (w 0x2e4a029c01912de 0x236a038c70507b6 0x14c00589a5129a 0x17cc836869480fb))))) (q (q (q (q (w 0x10403e895b0117 0x14c1cb88bd03a2 0xe600c896f0072 0xe2020c113031d) (w 0x1ff42444053a1fe 0x1ffc11890a30f3e 0x3c1c01c407d8f4e 0x13e41748a42811f)) (q (w 0x24ac5448ab48127 0x1ffc2d985b70946 0x236c1ea912d04e6 0x2664029808f0716) (w 0x269401c89bb130e 0x196485240538016 0x3aec4e6845f0cba 0x3b5c34580ef035e))) (q (q (w 0x166c75a8bb7192e 0x132c4e188bd06f6 0x6446d8ca51942 0x28fa01cc0530072) (w 0x1582029c57d201e 0x2c12f408f8316 0x26bc3228018814f 0x112a057c0a70072)) (q (w 0x3c3c1de85af13d2 0x90455b835704de 0x74c363817f0082 0x6743f740b18d2a) (w 0x4bc48684fd003a 0xfec16d82e70162 0x261c1ea8fa50f4e 0x236c00589a51376)))) (q (q (q (w 0x22f41c481dd10ee 0x26bc053869503a6 0x2bc4b780190072 0x1f7c13740b19332) (w 0x2fbc63d82db04ce 0x9041ab88db12de 0xe24363817f0082 0x29c34a81d3117a)) (q (w 0x25bc00c8039135e 0x1d4c5d940b3815e 0x31ec42d857f05ce 0x4bc1ea8c7f18a2) (w 0xe2405889c30166 0x7740e98877117a 0x25bc4dd89870d2a 0x26bc05388db015e))) (q (q (w 0x29e2058c0190072 0xb9c3a9814b06d6 0x214c2bb857f05c2 0x31443558c7b10b6) (w 0x22f41c583d518fe 0x5f44e1818503a6 0xc9443b8c7501f2 0x25c089852b029a)) (q (w 0x261c46d80b10036 0x29c01c89af1376 0x6e057896f0032 0x8a204bc6f90c8d) (w 0x904206835717de 0x5fc04b809f0082 0x27478280a71e22 0x84401c89af0032))))))))) (q (q (q (q (q (q (q (q (w 0x110448640418036 0x2741088f050082 0x26bc00c80a70036 0xa4016401b8072) (w 0xc2c28c8ecd01ee 0x1b944db88770c96 0x216c87e84b51842 0x1e640848a970ea2)) (q (w 0x283c5e387910f2e 0xe5c46d814507be 0x83c4e1863d0d56 0x261c0ef80030df2) (w 0x6c00589a51376 0x22f400c8039135e 0x236c41c88768053 0x6400589a503ba))) (q (q (w 0xb600d8039135e 0x25bc01690fb01a1 0xe44d788bd0052 0xfd489687a6805b) (w 0x21dc1c483d505d2 0x77c0ee896f11b6 0x6c00c800b134a 0x1352020c039135e)) (q (w 0x13b425980c30c9a 0x27b45cb85cd0d86 0x215c2b885770afe 0x274c50a829310a6) (w 0x236c1f083c504d6 0x261c37c81270786 0x1aac1cb8451014e 0x269400d90fb1386)))) (q (q (q (w 0x266445e80410016 0x25e00c8039135e 0x14842bb857f2115 0x28444f68767165e) (w 0x2d0c3d387a90f56 0x25c4b782e91d36 0x43ec4e183970d56 0x10401c89af130e)) (q (w 0x266400d8079117a 0xe5c01a407990ee 0x22f402090fb1386 0x1e408d896f1332) (w 0x10601c89af014e 0x1e608d803512dd 0x43ec4e18aa511b5 0x33c4b7801b03a6))) (q (q (w 0x29c01c89af0082 0xe7c29b40978032 0x125401d839d130a 0x4746c681d3033e) (w 0xec67685aa8077 0x10405384c3023a 0x26bc28c800b0032 0xee04b88770072)) (q (w 0xe2c01d85710825 0x25bc0e990fb1386 0xe44d78041019e 0x291201dc019014e) (w 0xe2417483d5210e 0xc04f896f136e 0xec01c89af0036 0x10643b88bd11b6))))) (q (q (q (q (w 0x77c045802912b5 0x1044e18aa512de 0x6401d801b11b6 0xa643b8039135e) (w 0x236c5528d7b12dd 0x21dc0148fcb1386 0xe44d7801b0032 0xb44ad40298076)) (q (w 0x270c45e839700f2 0x26bc01481dd21f6 0x3a0a016c0190072 0x24340bd80fb10ca) (w 0x3f9416d82dd19d2 0x1ec438c89ed07ee 0x31fc1ea885b10a6 0x256c067896f0716))) (q (q (w 0x1aac01688db002a 0x2640ee90fb1386 0x26ec4c380290a2a 0x26bc00c803b0036) (w 0x1a7453340158072 0x18d200cc10500f6 0x3cc4b5401b840a 0x3cc4b84029912e)) (q (w 0x3cc4b4402d913a 0x4fc0c34039912a 0x254201dcb35021a 0x8c350404197f6) (w 0x8e2d68b5b01e6 0x269a03cc0431121 0x9ec46e408b817a 0x2acc2d940979336)))) (q (q (q (w 0x15e42798b048133 0xfa42409120814f 0x1222057c07b1bc2 0x200440d8481140a) (w 0x3cc46540b18e6e 0x258a068c87d0167 0x2dc206ac88f01e6 0x1fc43640df8622)) (q (w 0x3e6116888681ef 0x42630f8195050d 0x540058d5912c9 0x10602089648227) (w 0x17fc06f80b31b89 0x2fec44340b38622 0x50472f411b81e6 0x49e12c87aa8243))) (q (q (w 0x5400580f112c9 0x540458ac70297 0x1ea41fc414d8016 0x1a644a883d102c2) (w 0x2674379869f0d0a 0xe2c2b686ab029a 0x2c0a580150116 0x267c02388708297)) (q (w 0x24fc4a8904d060a 0x25dc00c88b311a6 0x92437a808b1342 0x6600a800b12ca) (w 0x644ce81130081 0x660a580150016 0x2c00a8ac70115 0x7c4cf40418032)))))) (q (q (q (q (q (w 0x44e00580152172 0x2f2c3d487b911a5 0x1a6434f8605133e 0x22c1c5811312a2) (w 0x2674379814b0032 0x6600580150082 0x10642f807713b9 0x25ac43680770495)) (q (w 0x2372089c01912ce 0x44c29c86811c4e 0x15b4647894b0082 0x1d240a08105002a) (w 0x3642020c01908a2 0x237444f88cb0766 0x11443a480410612 0x25c2020c1050032))) (q (q (w 0x276a089c6e70dea 0x64005845107da 0x257471388a88297 0x1a040a581050082) (w 0x44c2b68c8f0a72 0x1042b3414d802a 0x640a6894908a2 0x542b68113191e)) (q (w 0x1de03b81248083 0x278423c85f918dd 0x92452c8962824b 0x540898041029b) (w 0x1042020c01516ca 0x33ca0b0c37b046e 0x1af4092822f1082 0x640b08f4d0282)))) (q (q (q (w 0xc1c2b68c8f1296 0x15e43d04161802a 0x40fc83989db1c86 0x255c2288b8d054e) (w 0x64183816112a6 0x542b68c8f1296 0x1e6442c802082c3 0x1f9c59387350f06)) (q (w 0x5047c381250fde 0x25ac4a484511e7a 0x252c00c86ab02c2 0x53400a856d191e) (w 0x1da010c041002a 0xe54586414d88a2 0x33ac32588510cd6 0x1ffc42c8db120a2))) (q (q (w 0x278459384ed13da 0x4ec64a88430fce 0x53443683091196 0x25ac4af856d08a2) (w 0x259c00c86ab002a 0x2524117820a829b 0x258c04f87d912d2 0x259c4af896b029a)) (q (w 0x6400a80210dea 0x3c400a40218082 0x11443a488ca829b 0xf7c5c38e8e82c3) (w 0x294459e864b1196 0x5844b18513013e 0x1a1434c89490d56 0x84379814d0d3e))))) (q (q (q (q (w 0x15b400c80410d7a 0x325446a4021802a 0x841e380188083 0x20340ad83fe829b) (w 0x56e2e78e130f4e 0x56c4aa81011bad 0x3fa411d89d91382 0x3fc38087090eb6)) (q (w 0xadc178814b020e 0x26c454859b0522 0x255c4a5856d207e 0x644a980150042) (w 0x8fc11480648203 0x1b84002827f05e2 0x27c64b8bb7057e 0x46409f800080cb))) (q (q (w 0x1a0403288a9020a 0x253c04f8c4712aa 0x644a5856d0202 0x54010895312ae) (w 0x1aa000c14d12ba 0x21ac05a80659402 0x14dc01f805d01f6 0x3b1c34286e1000a)) (q (w 0x253c04f8c471ca6 0x15c41e983cb01ea 0x34cc52a8f451152 0x644a5856d1bd6) (w 0x841c5801512ae 0x60a689530002 0xe2c76d86ab01a5 0xdec07d80b880d7)))) (q (q (q (w 0x1a0434286d718ea 0x15b400c869f0b1e 0x50400080150a92 0x1a1403540b58032) (w 0x15b400c869f00d7 0x2d605a8021002a 0x3ec1bd90d51191 0x842c78c750dae)) (q (w 0x15b434f86850d02 0x314c46440b9802a 0x2e45ad838b0203 0x5400085ad016a) (w 0x542b68c8f0042 0x2d61e3895c8003 0x2e622883e901e9 0x34cc2bc80650575))) (q (q (w 0x29541e583d30716 0x122426380ee80cb 0x19407d911b0a6e 0x3b8401f805d10d6) (w 0x394c76386e1000a 0x15c42bc894f013e 0x34cc05c88a91e8a 0x4844ab89531bd6)) (q (w 0x2d41c5894b0ada 0x6400086e70de6 0x237202ec021002a 0x1964c589bf03aa) (w 0x12746808a891255 0x1e9c3ff8fe907fa 0x1f747d2827313b2 0x3fc0838709025e))))))) (q (q (q (q (q (q (w 0x1ac463440f5a07e 0x210c25188dd0a3e 0x19407a907306d2 0x1f644cd84510136) (w 0x845ad89bf1316 0x1a6400c80010dce 0x10aa032c01500ba 0xd6c384868d003a)) (q (w 0x1084845401d8fba 0x1e0c14989e11422 0xc8c11e832f006e 0x4bc1ad8357061e) (w 0xa640fa409b93b6 0x27b442c83ff1b72 0x1f9c59381090f62 0xfc42a381b30fde))) (q (q (w 0xf2c22886ab0716 0xcc13840f594aa 0x14ec0758037042e 0x1a4c191823d0856) (w 0x4bc1ad83570d1a 0xf1404d80fb01ea 0xfa452a85710af2 0xe2c34c856d1a66)) (q (w 0x17403284510d56 0x2d7400c80150042 0x8400a80010de6 0x22ec13c403380ca) (w 0x2c9c3d8885907fe 0x413c42185470fde 0x1aac071810701fe 0xe2c69985791e8a)))) (q (q (q (w 0x265404dca550796 0x4fc00e40e392e6 0x25cc071812f026a 0xcc34c87d9132a) (w 0x29541e2801500ba 0x7600c802100ca 0xcc00e87d91321 0x17400a80010de6)) (q (w 0x9ec60c88c88003 0x8600c8001003b 0x504498809f12d1 0x8412489631292) (w 0xce0008019002a 0xbec7a283d30791 0x29544fa85d910b6 0x410c31b838b0d56))) (q (q (w 0x1b9c10385cf016a 0x253c04f8a5912aa 0x644a580c912ae 0x40198021002a) (w 0x179452c899080bb 0x26a2032cb5b0dce 0x254c4c88365013e 0x1a8c035894e816b)) (q (w 0x19405a86f31926 0x4019802100ba 0x2322010c0150032 0x2bdc4b0403384f6) (w 0x21d202ec1050712 0x1ae24487091456 0x1a34135840317ad 0x3264115835d06ae))))) (q (q (q (q (w 0x72c4ee812f11ae 0x1ec0108699209a 0x64000827b08a2 0x7fa05ac0150dce) (w 0x1b9c2cd8c9b0776 0x232a071c639002a 0x64000827b016a 0x2942e880ae816b)) (q (w 0x237446686ab008e 0x1ec228895904f6 0x8400a904d11ae 0x232c00c800104f6) (w 0x64000827b016a 0xdd45a48fb6808f 0x1ec0d18105116a 0x26ac00c84510002))) (q (q (w 0x8482689a912f6 0x11c0108bfb002a 0x400c8785002a 0x17602e80c4808f) (w 0x107421089e32255 0x18842fd8d30815f 0x2e402e40b58c3e 0x386202ec0af016a)) (q (w 0x5437380210d32 0x1ec2288b4911ae 0x10ba057c0190002 0x1c0c895892b00b2) (w 0x41c3e787ef1046 0x68c8218637046a 0x1ec05782071932 0x11c00c84510002)))) (q (q (q (w 0x2be288800e80b3 0x12ba05cc07b0355 0x140c4e985210796 0x27b442c8db90542) (w 0x1f9c59387b10eda 0x11444f285470fde 0x2d6a062c6ab0716 0x17400a80590172)) (q (w 0x16600c8001008e 0x18144078b1f12fd 0x44ac379869f0f8e 0x6420e842312f6) (w 0x5401086990002 0x26cc3798e188173 0x2e402c89ab12b2 0x4228804700ba))) (q (q (w 0x6400a80210d32 0x410c0d4816e808f 0x141c0584059840e 0x17640a880f100e) (w 0x4ec072808d0149 0x40e40308059027e 0x1742ed842d04b6 0xd0c0b1800b13ea)) (q (w 0x81c308895f0906 0x27c4b485cf0002 0x259c7df89710d56 0x1a644b18c470de6) (w 0x5402382490042 0x6c01d40598032 0xe2408c901115ee 0x264c07188b08077)))))) (q (q (q (q (q (w 0x8434c80011f7e 0x268c035405d802a 0x6c09a813f0af2 0xe2c04d8d331e8a) (w 0x410c831826480d7 0x22c4103820d0b36 0x1a643738fbf00ba 0xec02380150042)) (q (w 0x7dc00c800100b2 0x11c000801500d6 0x25fa01dc0590032 0x108404f87e71d02) (w 0x27b4347405d92e6 0x26546988fbf10a6 0x1a64000805d0076 0x11c12480190042))) (q (q (w 0x1ee4468403b802a 0x15bc1bd8b970f52 0x2644302858f1326 0x43738fbf216e) (w 0x11c00a80210d32 0x264202ec03b00b2 0x1ae04f860517da 0x26a4046c6f3188d)) (q (w 0x1c22035c06b1326 0x18dc4e087ef2276 0xe2c00d90431ae6 0x176410380190d56) (w 0x1ac2e7800100b2 0x1aac0108699008e 0x5401d805d16b6 0x25cc046897a8033)))) (q (q (q (w 0x6c3ae80188037 0xec02e8b5b00d6 0x1a64000804700b2 0x2c4a000c0150042) (w 0x66188832f004e 0x3e940a181470f06 0x14c1c583d11db2 0x2c000807908a2)) (q (w 0x1a9c37a8e448037 0x1e406884510e92 0x542b6800b0002 0x9e30980148043) (w 0xee46e828b12b9 0xec652801b1191 0x1e401386e714da 0x542b6800b0002))) (q (q (w 0x2a4c547401b8042 0x1c6440789831132 0x151c7a787ef0fce 0x403c84510b76) (w 0x862e782070016 0x444485c7110d 0x5f40e780f6804f 0x4742ec8021025e)) (q (w 0x1aac01c88ab0b9e 0x29b408986051bd6 0x9c079894914fa 0x1e400a80df0052) (w 0x54068800b0002 0xc0a010c01b0002 0x192c1b086690646 0x151c28d822b025e))))) (q (q (q (q (w 0xf144f08ab11c26 0x21ec1c489d900fa 0x16ec30280e30c72 0x1fc42e8451112e) (w 0x1e484688870d32 0x5437380010016 0x15cc50883c8804f 0x125c395862f0f06)) (q (w 0xe2c00085bb065a 0x1f9a01cc2070d56 0xc4c2a08abb1752 0x173c2ec80390cfa) (w 0x2c00080790b76 0x193432786ab0716 0x4c40738fc4808f 0x1f5400b84b30e06))) (q (q (w 0x1b1436184530ae6 0x278438c89ed0ffe 0x1a403987ef0fce 0xe2c2dd80c50a8e) (w 0x11c326864f0d56 0x403c84510c4a 0xf143f640178016 0x326c10390d680b3)) (q (w 0x21ec1bd880d112a 0x132c89686e7004e 0x5443e8afd1942 0x9e005800100f2) (w 0xdec2cd8ebb1d69 0x232465084cb1152 0x17600a86e714fa 0x2b1468d87e11c7d)))) (q (q (q (w 0x1ffc406820715fe 0x44b44dc837d0f4e 0x29b446e86050996 0x403c80150076) (w 0x3fc414240698016 0x5c029812f113e 0x9c02e8069194a 0x1144846807f016a)) (q (w 0x403c80210036 0x2cc00a40178016 0x6e000800b00f2 0x3a1c1c586ab0cad) (w 0x47466c85368043 0x2eec42c88ab100e 0x1a1435580d113aa 0x1f6437881131292))) (q (q (w 0x406a88890446 0x52013c0150492 0x1e41a1803b0cc6 0x2572034c0010016) (w 0x15b40348a6d0cc6 0x1a140104069802a 0x9c00a856d0d4a 0x2322010c01700d2)) (q (w 0x1a40108ca514da 0x5c00a856d004e 0x223c754889c8043 0x7a013c0150002) (w 0x1a7c38986811836 0x44c01684270c22 0x400a824901aa 0x1b5c2cd88b6805b)))))))) (q (q (q (w 0x70c00c837b1872 0x279c3548a970f4e 0x116458481430f22 0x3a341e88ed915ce) (w 0x2c00080790622 0x5437380210466 0x42c2cd81328033 0xb437380190ba6)) (q (w 0x5c0108027002a 0x2c03c83430076 0x44c62740198002 0x924013805d005b) (w 0x9e00a80170032 0x9c4cd8f5112b9 0x6600b80150032 0x9e00083f31111))) (q (w 0xbb4038806d182d 0xa6412a8385029e 0x18c00f82070e26 0x109c1198f851efa) (w 0x403c85bb0052 0x5412480270016 0x2787e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434201),(1,139104865755329),(2,9798992004),(3,19949194611137382822494212),(5,1761333),(6,609136623999638260204197675048),(7,14631420108),(8,1121514516997365801),(9,1031448024693031127),(10,2031669),(11,6510157877),(12,8322293813),(13,328797960861556777),(14,819702965836521497),(15,454896551404675113),(16,6509994024),(17,9187491964734709080088),(18,14094924923711571435528),(19,562989539531333673),(20,136896378830872),(22,1121501868653543478),(23,9445849982156366422161),(25,6715006696133656649753),(26,136347830984764),(27,12483674284),(28,170158797780176935779895153684557907460137),(32,12618581805516261498905),(33,14362550358),(34,1139547060536090664),(35,2535576055185441056392647599890473),(36,8412152194057900466201),(37,129659876868988179732037639),(38,7674638256168252833927),(41,4612122915424696803357),(43,136904097628375),(44,23019905149),(45,117661570228375),(47,1116961430756016166),(50,136897519943752),(53,1121531553857142856),(59,436889300727177233),(60,14362001432),(63,436896997510029329),(64,79723788034088),(65,7674750854405274304647),(66,1139511322648936488),(68,110510113611816),(69,136903559970902),(71,126035128795224717851353117),(72,968374534258720808),(73,3578997148809330679825),(74,106115557081140),(75,9298059801250647842841),(76,871547268268462409306937507868),(78,110511187370024),(79,1876169),(80,495228912380657396922425835560),(81,12953264180),(83,4612122909927340032008),(84,1032479775422553786822154231825),(85,16643711031),(86,123708816654469),(87,119860794867857),(91,32522225002338045732412879869077845176071775133721),(94,139104932773974),(100,47833118335001),(101,515045625116864774940935815313),(102,116011228913830),(103,123708011634845),(104,136893492871192),(105,94001730670565404002672693),(106,1121506263210393624),(107,968387732828266536),(108,1031430429486719028),(110,1013416031312806033),(112,17614238565682606430878140947547545617),(114,84627611602420354080899078),(116,3144549367671789509581268793495295169998872604),(117,12483698728),(118,15101255881),(119,14161658060),(120,16711688232),(124,819710112595099672),(128,819723856020734006),(134,436899745752383536),(135,74356870952121120821756036),(136,90170222338100),(138,1153027619761160244),(139,10000425012),(141,1121520015225831448),(143,846760851511083048),(145,10268876852),(146,1860034478551015446),(147,794787731576766770099970711577),(148,10537312308),(149,10000310324),(150,14832746653),(158,49183464248426962298819205536252354581),(168,100615582834820),(175,1116940541041516552),(178,819690320177823768),(201,139100905914420),(203,139103590686935),(204,9149976913864391204889),(205,121508518396059),(210,1139534414272954502),(211,963854438668697652),(214,3726634156192776372255),(216,139103322169501),(218,97868213100596),(220,125908510998661),(221,12953534641),(223,77380587476217597977329704),(235,1121520017038614673),(246,139103322169492),(247,9335115471767049961629),(248,53171269989667405922270528088012300317),(249,549499632041254953),(252,8560194570494497988648),(256,4611978777144930140165),(264,15638011944),(265,732948758531360015135107252228),(266,95118829191208),(268,9445746381770133455005),(269,90718635196456),(270,125905154768936),(271,125905692565556),(272,127558717841460),(274,1026915284114505769),(286,100617059360808),(287,96218475716648),(288,100616522227752),(290,100067236438057),(292,16711688264),(294,9187505437598829510710),(295,9335183005420361007156),(296,1121519462786007127),(308,1044931881714614312),(309,106115691372716),(310,139104933036072),(311,1044931881714384936),(312,1044931881580167208),(313,53331616145470),(315,391853301836226568),(317,391853302507364377),(318,60479649841214),(320,136354408931537),(325,5838921759),(326,1013416031312674868),(327,562997786338320406),(330,9187491964739139117108),(333,139101174472756),(335,1044926384022028328),(337,138548733771828),(338,12819341489),(343,8560109002102114910248),(345,130302598029444),(348,139102986444974),(350,139104932782120),(352,1049454175321366676),(355,274854727617041208801543684126),(356,100067437764649),(357,7379517332449590255641),(359,15369576601),(370,1134989028707237940),(373,17614238518640884938042703747144163348),(376,11879702568),(380,1153060607593136180),(381,28991823951),(382,70124560519167615516966952),(385,12483698833),(387,12953460776),(388,11879456808),(390,7748189980808468422731089551130654),(395,995399429886844983),(397,14646976032994075500562),(398,12282388532),(399,12550823988),(400,900801299199983656),(403,136904567349288),(404,76473118375285377283366964),(405,869295345074602036),(408,1031424929914322984),(410,139103590424753),(411,633901773380099974109601497140),(412,103366039732276),(413,103366039601204),(414,97867541938228),(415,846774597487591476),(416,103365100077108),(419,13134644785966536564809),(420,139103322169532),(427,104465886920854),(436,436899747228860438),(440,562997786539647001),(444,436896997912944648),(449,1153058409106145334),(455,15089999660526313381934),(457,139101174235188),(461,60477502111792),(465,103916399468596),(466,139100906020916),(467,15100780697),(468,106115557072948),(469,106115556941876),(470,1139531664957300788),(471,120958561230900),(474,8449410521610939695156),(475,123159664394264),(476,139100905775156),(479,9482765999846794141748),(480,7785350241959946649652),(486,1013416028762390664),(499,824226905019629593),(500,563003285842878534),(501,8412661163494734856244),(502,117659958190103),(505,562985691240636457),(512,139101174374452),(515,135802303840308),(516,9076766458802244567172),(525,824250550828695592),(527,2150158273491089234892741214019623),(530,9076667382909312073768),(532,633900262296643961713275240634),(537,874015289628121300379329830921),(538,10330361342607443001361),(539,37783027445507277564944445),(541,136347629658172),(542,8707908152267560583343),(548,1031442522436575284),(553,14021110831815758454861),(560,990882637664010292),(561,999917328669024391),(566,68723839197225),(568,125906027847732),(571,12819284141),(573,84121834528820),(577,7181238336),(580,15053020595190753755202),(583,14967029965),(588,1139536614571606080),(592,9187302805305969246343),(593,307041169708493862060008423452),(597,122113314174702019548659741),(600,126035128835749417312296977),(604,391848905736118294),(608,1135037413527888044),(615,2251609936497299083896645445173292),(629,135800693096500),(634,1603411766250586148),(638,1540367426365489174),(641,14094753692918695297071),(644,9445602263833681199277),(645,562985691240538129),(668,136905708019752),(674,1540278906819624967),(676,138555177050236),(677,139103322161207),(678,7933005263191407755399),(692,7785350241410056503348),(694,16712015912),(695,9445872501804441862332),(709,1139540462795194525),(713,136904835899432),(719,1013416031648342176),(724,1153058407227531316),(727,15638241320),(733,548888),(739,106115154247704),(741,936859236700463144),(744,67076719501385),(746,8264573738419761782809),(747,1067478469435760772),(748,4612235513113841410093),(751,982999348172468244482850267161),(754,16980582625),(755,90169886793780),(762,1062975419294580776),(771,1031427681042202664),(772,16711868456),(773,81922609938484),(775,139104932896993),(777,17181909032),(779,16711950376),(780,1445703313504264223),(782,563000535318716445),(786,68726859423817),(788,136905708314664),(789,1987916327822573449789199440216089),(797,140752589611168),(799,983009018693486864887382687748),(804,1135037413527748780),(813,74355948493304298996424777),(817,16980582440),(829,1117010915356762244),(831,1927607717301207090),(855,9150485859656759033881),(858,10537312390),(874,9445872513899807907892),(879,103366643712052),(880,110510717607976),(884,227057540644926),(888,136905708085288),(891,103366375186484),(894,1751936540138848260),(895,1396146123605008409),(897,1787965337157812228),(899,9187379369248413483060),(900,1823994134176776196),(901,3318039),(902,1842008532686258180),(903,1026875694917255192),(906,391853303446970390),(909,163281839251494),(918,589330793883514454853947883652),(920,136354073288905),(921,1153060608666992819),(924,3449113),(926,3514649),(927,3547417),(930,3318043),(931,3350811),(933,824242853374230568),(935,3383583),(937,3547423),(939,118211258556468),(942,4612167959117216260137),(944,3350823),(948,3481897),(951,584376917884796147473044504628),(952,123160269398222),(953,1783483730447679532),(954,210015110045743),(955,1819512527466643500),(956,1842030525603495980),(960,14942340130748496445506),(964,1121522211564716072),(967,22065294563952729677660177),(972,3547447),(973,15237560094622271291418),(974,1878068121400131634),(975,193520556793885),(978,1116992773616017505),(982,1139534415212519476),(984,3547457),(988,175926223011871),(989,118209781997620),(992,562980192541466649),(993,139104932896983),(997,3481929),(998,1108003719256129670),(1000,135254359744647),(1001,14429528197),(1002,14610298737421724516418),(1004,136902688038952),(1010,227054990114838),(1012,3449175),(1016,905329640255578152),(1017,139103053660364),(1022,193520556695625),(1025,633899657759884120562375188656),(1026,8449401510561984184360),(1027,3514721),(1028,112713431982120),(1031,3416421),(1038,3449191),(1039,3481959),(1043,633899657759821052573258219695),(1048,74961518351883321746399257),(1050,4422080338314117699579800034803847),(1053,16711983319),(1072,5903647235698736742416),(1117,25636585551),(1123,6003756666483628574841076931772422),(1135,1139528916379344948),(1143,9187491968584946090036),(1144,136354073264332),(1151,125357748543540),(1152,1396163716931960863),(1173,188022595969097),(1178,7379260619023351881753),(1180,68726725001276),(1186,968377283910877236),(1187,1459208065542299657),(1189,1491011),(1200,3579082721600297181204),(1206,436899747228794902),(1210,11007057972),(1216,59152694578462176571797440854736879652),(1220,136349240836228),(1227,2535563670948496279326200072478766),(1233,15089828501747556081668),(1242,12101519029247312207942),(1248,1819512527936544812),(1253,77380550659309888631046255),(1257,25636610110),(1259,846774596413063205),(1260,391853304118231100),(1262,391851652166107144),(1264,3383639),(1267,3383607),(1270,3416445),(1274,563017030409396301),(1276,4612235513111626752041),(1277,1153060607929049303),(1281,194067963502614),(1283,188022327238678),(1284,16846127252),(1285,1153060608667254932),(1288,3383679),(1289,104465886683271),(1292,115462210887732),(1297,1135030266232430748),(1298,1153060609405583580),(1299,196819964174406),(1300,120960373170228),(1301,176478126530639),(1303,67077592064092),(1305,64987179143083960426365063),(1306,495451490187100233),(1320,123709152665801),(1321,210014908719159),(1324,17181909193),(1327,135802303709236),(1329,112713432014996),(1330,106115154288692),(1334,16712007863),(1336,136349710721076),(1340,262470492037476332793191841836),(1341,17181909207),(1342,17181909175),(1343,12617670708),(1346,9445872513898734166068),(1350,140754468184116),(1353,13134536697924534214661),(1357,47832447000583),(1363,138546787024920),(1368,3383655),(1370,25636331582),(1371,116010759012502),(1373,37783027477041820805316652),(1376,1117002668414541833),(1377,1153060609405452476),(1378,175926222905385),(1381,633901471001066607665733009607),(1386,1135012671898640540),(1387,1117016417613095127),(1394,135254830145686),(1395,1396151622304153638),(1401,9335083923479846879284),(1403,17614238568164833406926900441416704025),(1415,563017030140919868),(1416,1855551774141546556),(1419,100616321007668),(1424,67076719607870),(1425,549492486222389279),(1427,3514711),(1434,436899745752399932),(1435,4612235510912603635741),(1438,77380550686333686760734924),(1439,56826646970648284337075241601200218116),(1440,4612235516959917588540),(1450,77380550686333686760472748),(1451,1261030437330010129),(1452,15238334711008191758376),(1453,138555176222816),(1456,103366375276596),(1457,549499631839928358),(1465,97868145918004),(1467,227053513662486),(1468,495451488509157417),(1470,11437260579116140453913),(1473,2287643984011888607240),(1478,100061396803607),(1480,1002816059322052934992117514246),(1483,15385575404921151725609),(1485,1010196854899879905402200621122),(1486,3210012722241009295368),(1488,1261048030589820950),(1489,563000535318757431),(1494,1860034479759220777),(1498,9335174028461703037104),(1506,76169411045731338307141684),(1508,549492487027695647),(1509,15385147562956551528489),(1510,1008859098927800343),(1512,1153027619090071604),(1516,2398324448454548594696),(1524,1950140553945595912),(1528,117657945956485),(1529,136904298913985),(1530,55011880739633654969933878),(1532,1117010917370028164),(1533,136904298733751),(1538,105016045519022),(1541,4095582550115855319084),(1542,4058720595963330093081),(1543,123709487816756),(1548,391853303446970393),(1550,153933305790469),(1558,1135037413527748797),(1563,1121523861571182644),(1565,103365100068916),(1566,115461875507252),(1568,118210654576692),(1571,140754200477897),(1575,1153058406689931318),(1577,68723839303711),(1579,1108016912255041711),(1580,139102315061300),(1588,4501397412237050896409),(1590,9076662876008936013876),(1592,1121500773101920308),(1596,7379517332448382099481),(1598,210015110414398),(1600,9297978754048064987190),(1607,140754200363191),(1608,16712007895),(1609,16711950537),(1611,139101711081605),(1614,136343133036567),(1615,12101519016052702519301),(1618,563003284097769503),(1619,1445681871416770596),(1621,106113879220276),(1622,103366039478324),(1624,227057540194335),(1629,1261030437598470149),(1630,1612349146516611113),(1632,68725987049534),(1633,108313439338637),(1637,10920801284648174125081),(1638,120960373202996),(1640,549492487027613727),(1645,139103322087625),(1646,16643530815),(1647,1116961433574932545),(1648,14765039668),(1649,83568722632728),(1650,28455157870),(1654,14698127508),(1658,1116922946909315080),(1659,120960708747316),(1660,84672462872628),(1662,74357129229057802105979026),(1667,1116992765897678856),(1670,8597128604234179313716),(1674,193528475688981),(1676,563003285909807135),(1677,23623114829),(1680,1612349146516873289),(1682,195720318328900),(1684,1153060607593127988),(1685,119696643127111071534956573),(1687,168797668150216573936684183442075429158916),(1689,68725987049532),(1693,120960709066900),(1694,12101424440460527869977),(1695,1441187617906696221),(1696,188022327025683),(1697,175930249584699),(1698,3579082729298489434137),(1699,108312969494662),(1702,10920927381589449711621),(1710,7748321630426986422324),(1711,436899743067717640),(1714,9445602263833748308143),(1715,7896071240446439505981),(1716,67074571862047),(1717,1026936177184374916),(1721,67074571878460),(1722,549474892828336157),(1723,8296213653172345526844703732006918),(1726,1153060608197230779),(1730,16980582615),(1731,154485746229270),(1732,193522435891229),(1735,16711868609),(1739,63475837256996001871011892),(1740,436899197472710678),(1741,1153027620096680081),(1743,118210989957172),(1746,2398355982998930006038),(1748,16712122569),(1749,16711868617),(1751,193528073035868),(1752,25636610158),(1759,16712007873),(1761,193520556646417),(1762,83568722632727),(1765,8154397739816322244744),(1770,139103322013844),(1774,563003284097785885),(1776,436896997980053512),(1779,136902620020800),(1780,1139536614907412668),(1785,720660062750679092),(1786,16980582646),(1793,995348849801969686),(1794,1724926489730007071),(1795,87971199090823),(1796,4501446954581060010003),(1798,4612122918174616682518),(1803,3579060207452061687830),(1810,139104932782273),(1812,495449840919560214),(1815,16711950519),(1817,14765711556),(1820,869299743725330484),(1825,563003285842878486),(1828,968358592548855860),(1831,9335174025162362724404),(1832,1153045214564942025),(1835,1711436584052072477),(1841,84633957858852359148658713),(1842,262470492037476332793527459884),(1844,1139548160517439645),(1845,999917328803684502),(1846,13208323668172058583081),(1848,1108003719927685270),(1854,563000535318519837),(1858,1441187619047546897),(1859,210015110045751),(1864,1153045214430175377),(1868,1441187618577842207),(1872,1139538264443338916),(1876,16980582601),(1882,139102315061401),(1883,139102650605721),(1888,68916188110876350577016884),(1902,1108007568822427783),(1903,9298059812248247607377),(1908,120960708714548),(1911,1117020815994978345),(1912,1121518367436030152),(1914,100616321081396),(1931,16711688375),(1932,16711983287),(1938,8818588620008420090052),(1939,15238406781245405315094),(1942,108209707982415902366040070),(1943,1107986123714625588),(1955,16711950551),(1959,454911396019486742),(1960,16711753911),(1964,563017030140698653),(1965,58035486799474759088373812),(1966,120959769190533),(1976,17181909221),(1979,136904567349449),(1983,9335079445721226248392),(1987,1540278906014588953),(1988,139103322169540),(1989,16979828788),(1995,100616321048628),(1998,139103322169477),(1999,1153060607593242676),(2002,227054990204990),(2004,1783486482448072748),(2010,1585335794821341257),(2012,1044949476249747465),(2013,14765154356),(2015,139104933036233),(2017,9076667379610442629270),(2020,983009019209995691254937231378),(2022,391851654179528729),(2031,479138343962291101425352960164701283926060),(2034,114859759342613973703311405),(2039,195719848296484),(2040,725163654659670032),(2042,842263300809064500),(2050,136905708314817),(2056,47830702170131),(2059,262469585527588075255755751428),(2060,1860122995680010305),(2061,4612077876679308206105),(2067,1139548160047980764),(2077,53881908879382),(2078,2150158273491163044391430960373764),(2079,47833654960135),(2100,1139547607807819828),(2109,86321931657268),(2111,14429757573),(2116,35738154885158),(2117,115456917184116823649951788),(2118,391853304118173737),(2120,1261055727171215367),(2123,131406069620886),(2127,5132036476173130536090726915252366),(2129,1585320400316342301),(2140,16711983329),(2143,1108009218089869462),(2149,1441235448004837400),(2156,14905446628856040898589),(2157,1026935627428962436),(2160,139104932782281),(2166,125908712800453),(2167,1860034479222153238),(2168,68723839303735),(2172,136904567431383),(2180,123151745474615),(2186,68723839262749),(2191,168797668231353639991157475904853425307652),(2199,15238019463983017828417),(2201,2150098845719558013830939430526982),(2209,17249050688),(2219,16912449632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676426 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92406a8f511291 0x181430889928077 0x281a02ec0f914da 0x116438583150292) (w 0x22ec02389c10072 0x17642818db113a6 0x1e41c58ca50d56 0x1d742e7800b0002)) (q (w 0x2f2c3d487e710a6 0x9c01d838b00ba 0x400b80150032 0x185c1db40178042) (w 0x6600a800b0002 0x22545cb87a92195 0x183c2b7837b0002 0x5423586f30b1e))) (q (q (w 0xf54103878e8043 0x29f4464886b12aa 0xdec01680211d22 0x163c307856f0a96) (w 0x543798b5b0046 0x2c00083b708d6 0x6e1f9801a8043 0x313c1c58a7d0201)) (q (w 0x1bcc010801b0236 0x5c1db8019002a 0x5200dc00b0002 0xa2c068402180ca) (w 0x2c000801500f2 0x2b9c34280d28047 0xc4400a806b0d56 0x7c00c82330716)))) (q (q (q (w 0x6401080230716 0x253a00cc01b002e 0x6c00c8a7d1926 0x400b83b70de6) (w 0x1e02000c0150016 0x2e851879f0ffa 0x3c61685a31005 0x5e2cb87f2802b)) (q (w 0x2e6a00ccd1502d5 0x35040c6401b8af2 0x278428f86ad0f36 0x2c86c81f0803f) (w 0xc84275810e8043 0x149c1678123043a 0x3cba011c0010892 0x329c74c402782aa))) (q (q (w 0x21dc282866b05b6 0xcfc07081fd0582 0x42241bd838d06fe 0x236c00082331376) (w 0x1a1c4b785270b76 0x19ec4ad8e71212e 0x58c31c8d85117a 0x3adc16780a30246)) (q (w 0x3ba400b80230ae2 0xb600085270892 0x453d8697077d 0x1eb401689ae8073) (w 0x39c434d80010072 0x112400b80390cf6 0x415185271dd2 0x41dc8e68805b))))) (q (q (q (q (w 0x11e00087888077 0x266402ec6e70b51 0x402e40638002 0xdec66e89d880bb) (w 0x174055895b0dee 0x10c00082cf00c6 0x18c834896e80c7 0x405182a3005a)) (q (w 0xb942f38004805b 0x884134827100a2 0x410e85af060e 0x19637781be80c7) (w 0x436c8533067d 0xcc4238860a80d3 0x1ae000831d0122 0xee462c8693067d))) (q (q (w 0xea036c0010252 0x192038c59b1412 0x2f6446e40658002 0x18a4119899b00f6) (w 0x270c016889d0d2e 0x401203ec971013e 0x1022046c9c30d2e 0x257418e87bb0022)) (q (w 0x1a5c314808d00fa 0x226a03ec0011386 0x2662046c02d064e 0x18fc3ea409b857a) (w 0x1ce44038ab52146 0x1ebc07e81031422 0xfe417587a70f56 0xec03488bd06f6)))) (q (q (q (w 0x3a84344869104e6 0xf4431c85af0bea 0x252c10e89bb12de 0x404f809b00d6) (w 0x1a6035832712b6 0x232035c12b0371 0x192034c07d00d2 0x1f40348001043a)) (q (w 0x1a60cb89ae80cb 0x19603e832700ca 0x1f401687c31135 0x23403d8cf4811b) (w 0x26e032809f1332 0x20c427683030cd5 0x7bc32988db1646 0x17a435486b911e2))) (q (q (w 0x162c1da833f088a 0x4a41dc88df0076 0x18e4046896f0b36 0x256c18e809f00fa) (w 0x32a01dc0010136 0x2c8c478830309da 0x1aa435b86b9088a 0x29631c86d91a76)) (q (w 0x258432781372265 0x15c413e8b351abe 0xf540498877014a 0x26ec01688db03ce) (w 0x16b4032807b130e 0x27c4cc808d12de 0xc74579803b117a 0x403e809b12b6)))))) (q (q (q (q (q (w 0x1e7c85180208127 0x1ebc40582fb004a 0x1cfc5588a110ed2 0x8639a873b0e7a) (w 0x4dc59a8273223d 0x24c1bd88db07aa 0x32ec0b88ba101f6 0x26ec01d88bd0042)) (q (w 0x25bc032807b130e 0x9604f8999011a 0x1a201dc0011f15 0x1f43e1807d004a) (w 0xdc6b28d06804b 0x1ccc344876f043e 0xcd424c8d7d0daa 0xa6c1f886392286))) (q (q (w 0x404f899900f6 0x194016889b00d3 0x94712807d004a 0xbf44c4402580fa) (w 0x64c1d2811705e2 0x181c19885af08e2 0x874064895b063a 0x2694016889b0002)) (q (w 0x1964b789c3004a 0x1c6000812900e1 0x44cc4e086b31ae5 0x2b140b88b910ee6) (w 0x202c3d8873f1a7e 0x40fc2ef90111a56 0x22f403d89871376 0x27c4cc863900e2)))) (q (q (q (w 0x944d2802d1136 0x1f6032896f1386 0x19b416d812707fd 0xcdc87685010ca6) (w 0xbe41bd868b0d6e 0x18e43768de9204e 0x27c4cc89870ba6 0x944d2802d1136)) (q (w 0x26bc2c7806512de 0x19600089c300fa 0x270c03280690089 0xb92022c02d1136) (w 0x181c198800d0482 0x164c10e8699063a 0x18c4b8400d8002 0x22c006895d0192))) (q (q (w 0x114016889d004a 0x3404f8096801b 0xb444e80250116 0x1b9c7b8400d808a) (w 0x2e82006c00d008a 0x158c76e40259b0e 0x13ac088800f000a 0x48c0118ee90892)) (q (w 0x43ab8001043a 0x9c40f080a08047 0x18ec1108269055e 0x8742d783070df2) (w 0xb60008023013e 0x8e03c80231135 0xd041bd90f112dd 0x410e800d0246))))) (q (q (q (q (w 0x28c67140459136 0x8e01180450002 0x1a1c19f837b1745 0x3ba4091812d1ce2) (w 0x11600085271aba 0x17ac33382811cd5 0x22f409680450582 0x8cc5b1864b0c3a)) (q (w 0xb3c09186ab0cf6 0x11246208ee907a2 0x400685271aba 0x16b437d80230086) (w 0x8e4b7800d0d7a 0x26bc607861d1179 0x40068ee90ae2 0x8e4b780230086))) (q (q (w 0x8a022c30f13ad 0x226a011c89b0156 0x8e00080230146 0x23a031c38f0035) (w 0x32aa032c51f0aee 0x403540698002 0x1f664e802280d7 0x201418c822b00bd)) (q (w 0x30740308067000e 0x3403e816f02d6 0x27c4cc83431296 0x4a47fa80eb0046) (w 0x1e000821d117a 0x2ad46a18fe51fbd 0x28443d7880b0eea 0x1cd439e873f13da)))) (q (q (q (w 0xd0c4a580070e6e 0x1aac2e883d11376 0x1e04f800d1332 0x2ad41fc8fb5132d) (w 0x28443d7880b0eea 0x174439a873d0e7e 0x2cdc003405f8d56 0x26bc00686ab07a2)) (q (w 0x25bc03487a4800f 0x26bc1a1800d000e 0x25ba003c001043a 0x341a1802d222a) (w 0x26940038c0f117a 0x44ba40078002 0x1e0558006805b 0x4e57290bf0025))) (q (q (w 0x4f2033c001118d 0x17c5c181710e36 0x1ec1a1894b0466 0x236a02fc00107a2) (w 0x266403d823317b2 0x1a6011809f000e 0x1da41a780451995 0x8cc39a873b13ce)) (q (w 0x236c09c816f0002 0x22f41d5812900f6 0x1c034896f0002 0x11604f80231332) (w 0x67c034c3430f49 0x422203ec045001a 0x12a046c2330722 0x1d5437e80bf08aa))))))) (q (q (q (q (q (q (w 0x59c07e81030426 0x1e543cb87690e7a 0x236c43b81390dfe 0xd0c4a586f9005e) (w 0x25bc000823300f6 0x342e98999011a 0x11404f80070046 0x2ac4d2807d135e)) (q (w 0x8e1ef8b9c800f 0x434d8123004d 0x8840288004804f 0x284a022c27104d2) (w 0x904134829f054a 0x55c0ac80048097 0x4e34d801300d6 0xb42d783070089))) (q (q (w 0x32022c001043a 0x25bc37b837b006a 0x226c003895b0146 0x16bc02540518002) (w 0x181c01684711312 0x1c4ad831d043a 0x3a41c7402d8002 0x15cc00d83810e8e)) (q (w 0xf545e48d690af2 0x26ec46d804b8d56 0x266435585d1130e 0x256c00989af001a) (w 0x10ea009c09f000e 0x269435580130722 0x11c45fc4013801a 0x4c4b780d91f86)))) (q (q (q (w 0x256c18e89a50d36 0xb2003c001000e 0x1c22880510332 0x236a003c09f1332) (w 0xe64186401384ee 0x1ffc09d8b0f1422 0xfa40538d8906d2 0x15f422886ab0ba2)) (q (w 0x1e441d8006805b 0x17c30f81f280a3 0x2f6446a405f8d56 0x1ec02f823300d7) (w 0x12c464407d926a 0x23e4ab894b033e 0x23c6408d691191 0x1f44a789530ba2))) (q (q (w 0xc9c7bb86bd0ba6 0x43e400686ab000e 0x197c157407d800e 0x13ac2f7812915aa) (w 0x18a420386a70d06 0x3435e821d0b26 0x3332047c001000e 0x1bcc2c8869f0d0a)) (q (w 0x234459805f133a 0x174c04f8605131e 0x23c0008007001a 0x14403e895107e2) (w 0xc9c022896480bf 0x1f04465407d800e 0x1a5c80289490466 0x1f40038051001a))))) (q (q (q (q (w 0x36fc4b2405180be 0x17c003860500a2 0x17e1f8808e80a3 0x24044478ff110c1) (w 0x67c0948233211a 0x3a1c42d87990a16 0x3774458407d8002 0x333203ec07d211a)) (q (w 0x21f2049c0010b22 0x24c43d839118a6 0x1bcc2d4869f0d0a 0x429f807d076e) (w 0x306404f82ca812f 0x17c04f8605012e 0x25e028800d000e 0x232204dc9e71e4d))) (q (q (w 0x9443428d5d1a32 0x3430290b90d4a 0x1440008007110e 0x8044e040a1812e) (w 0x12244d1838f1ae6 0x29c4ee864f0f02 0x1ec31285d107d2 0x31e2052c6ab08a2)) (q (w 0x25c02f8051013e 0x114444405f8142 0x11ca023c007008e 0x1d8c03982550056) (w 0x6c2d9402b8f8a 0x19343ff802b0e1a 0x8cc2288625175a 0x11c38a8143028e)))) (q (q (q (w 0x252c006809f01aa 0x1c02f802900a2 0xae022808e801b 0x27c0158c191bcd) (w 0x144006805f000e 0x1c85c83b6801b 0x27c6f3802b1832 0x34028853f000e)) (q (w 0xcc6f3400d80be 0x1c4a4809f008a 0x17c006816500a2 0x3c64003400d8002) (w 0x69c4484007801a 0x37cc002400d8002 0x483d81cf1c0e 0x41d186de8057))) (q (q (w 0x11600083388067 0xcea023c0010679 0x41d440518002 0x1ce000833e80bf) (w 0x4a2047c0010681 0x408b40978002 0x286000812a813f 0xc7a053c0010639)) (q (w 0x41d240b18002 0x2d6000829a8167 0x29c205cc0011451 0x45b040bf8002) (w 0x32e0008b16818b 0x2f4204ac0010129 0x461e40d38002 0x3660008c4081ab)))))) (q (q (q (q (q (w 0x2dca06fc0010229 0x45e240e18002 0x39e000819281c7 0xc6a074c00118b1) (w 0x447f40f38002 0x3de0008a1881eb 0x6d2024c0010091 0x463840f98002)) (q (w 0x3fe0008cac81fb 0x2a12080c00119ed 0x471c41038002 0x41e0008e48820b) (w 0x33e2084c0011d81 0x46cf410b8002 0x4460008ee8821f 0x34a2089c0011de9))) (q (q (w 0x461b41158002 0x4660008a8c822f 0x93a08dc00120d1 0x4797411d8002) (w 0x49e0008f5a8243 0x297a094c0010519 0x4727412b8002 0x4ce0008f9e8263)) (q (w 0x303a09ac00105f1 0x41f541378002 0x4fe0008fba827b 0x35720a1c0011a19) (w 0x46cb41478002 0x52e000832a8293 0x31b20a6c00114fd 0x414a414f8002)))) (q (q (q (w 0x55e00088ee82ab 0x11ea0acc0010545 0x47cb415b8002 0x5be000894482c3) (w 0xe4a0b8c001154d 0x41e041738002 0x5de0008c3a82eb 0x10020bcc00108c1)) (q (w 0x41d6417b8002 0x616000856882fb 0x33320c3c00114c9 0x43d6418b8002) (w 0x48e0008122831b 0xeaa0c7c00119c1 0x419441918002 0x28e00080a28327))) (q (q (w 0x86a0cac00107cd 0x41d741978002 0x67600082148333 0x16a20d0c0010e0d) (w 0x437b41a38002 0x47e000811e834f 0x242042c0010109 0x421240918002)) (q (w 0x6ae00087ba8353 0x1c3a0d7c0010e95 0x40b241b38002 0x6000875682cb) (w 0x1420dace0513a5 0xac43b41b98322 0x223c0ab8998837b 0x226c5f9888882af))))) (q (q (q (q (w 0x34642be804a837f 0x36c28280ae8097 0x36e1bd8050815f 0x914164827f1069) (w 0x15340438a3303d2 0xdbc1128176810f 0x444083819b0506 0x139c0434107800e)) (q (w 0x41c002815308c6 0x4091810f09fe 0x1cc28281928003 0x1f340c0868703d2) (w 0x36401e80091dde 0x5c0008d6b0fa6 0x48c29381110b0e 0x14142144087800e))) (q (q (w 0x1b3c36881e90ca6 0x47c0c180e70166 0x149c06b8d6b02b6 0x1c08880170246) (w 0x60c28281e88167 0x3bbc0b7815b0326 0x21c00081531ad6 0x4442c380170166)) (q (w 0x600385270246 0x4442b88cdf12dd 0x3ad4000408782e2 0x1e444d8527010e) (w 0x1cd400c4001935e 0xf4409c8a0316ee 0x25bc4d2895b11b6 0x12000c9af0002)))) (q (q (q (w 0x89200cc14d01fe 0x284002408781fe 0x65c02340b3813e 0x27c0a740d78142) (w 0x24406b8bf9000a 0x1a6c013889b0092 0x26940038001014e 0x21c0194001935e)) (q (w 0x1042019c0070162 0x21e05a83070dde 0x62047c197011d 0x29c34d80910352) (w 0x2460ce82ae8033 0x23e00280a1011d 0x23a04fc0970371 0x149c074408f829a))) (q (q (w 0x41e01e822481b3 0xf7c66085710201 0x1a44e189af11b6 0x256a034c9c3135e) (w 0x26bc02480690032 0x4051889b134a 0x3644d24069800e 0x141441a40d980d2)) (q (w 0x5e00b85970b0e 0xb4c35b82b3015d 0x5c15c81030db6 0x23c23b80090102) (w 0x1bbc18380b50032 0x28c0b981e5010e 0x3640008069134a 0x28c4d7889b0092)))))))) (q (q (q (q (q (q (q (w 0x1824000c0070002 0x4ac18b818a8013 0x22c04b86a50d0a 0x14200bc0010ada) (w 0xf141bd80fd0d6a 0x29c3558b21161e 0x5c53689508033 0x42b6800912ca)) (q (w 0xd7412080b2802f 0x359c2be8d3280d3 0x5c004808b1166 0x18244ce40178002) (w 0x3bc200bc0170002 0x35aa02bc0571446 0x21e0038527012e 0x234a06cca230ee1))) (q (q (w 0x27c459857d19a2 0x14e4647868712a2 0x1aac00b856d0dea 0x24000808b133a) (w 0x5e6d580008013 0x45c0c181b70285 0x12483f87d3111e 0x25c0c58017010e)) (q (w 0x1c00085270012 0x21ec6ee88868117 0x27e024888902e2 0x9c0ac8ddd129d) (w 0x22c4024888f0072 0x924045801712c6 0x5e00380090002 0x22244438ba302e1)))) (q (q (q (w 0xdec0db81830092 0x6ac3e98c910286 0x3a40c580870ae2 0x42938009012e) (w 0xe6003801708d6 0x1022043c0d90221 0x1a5c053808b8356 0x15c043809f01b3)) (q (w 0x1c00080f50012 0x434b80391bea 0x46c7801708d6 0x1e6442d8a52802f) (w 0xe61e8823306a2 0x254c05380110115 0x39c4355812f0072 0x62c074812d16b6))) (q (q (w 0x400b86970a4e 0xe600b89670012 0x3614308808700ad 0x15e01c80011922) (w 0x43844c8807b00d5 0x4119808d1362 0x15c4498039116a 0xe6004801712ce)) (q (w 0xe44a9801101b1 0x363c00080170012 0x12444840018002 0x44ce80090086) (w 0x1c4db4001800e 0x3bc22f80048013 0x3d742e580b9027e 0x1d4c6bb40119012))))) (q (q (q (q (w 0x38a416182390912 0x6b413984f90fde 0x444cc84fd08a2 0x15d42bd8e1709da) (w 0xd0c4a5853f0ae2 0xf4445e89bb0b9e 0x446d814512de 0x2446d814512da)) (q (w 0x44b783d10076 0x3a00bc1711136 0x202439884851596 0xe60038211013a) (w 0x266407a8dc30379 0x1c0918ced0072 0xe46ee88bc8073 0x1af47438859100e))) (q (q (w 0x1af437d896f1136 0x3244b74017802e 0x7e200bc001002e 0x8f41788d6b0422) (w 0x1c0918175035e 0xd5c085841a8073 0xdc07c812706de 0x69c07081510072)) (q (w 0x226c0538123035e 0x9ba01cc01712b6 0x23c36c80890cbe 0x10e10880e7026a) (w 0x19bc04486cd011d 0xbc416a826f0cd6 0x132024c2110086 0x1466186af0612)))) (q (q (q (w 0x266407a853508a2 0xec1ab8ab70092 0x21408e80a701ae 0x39c0474049800e) (w 0x122026c23d0482 0x385c4b684ed0ae2 0x236c0f383c50276 0xec4b7816306ae)) (q (w 0x10a024c001009a 0x1b8201bc0370d72 0xdc178826f027e 0xfc79640378422) (w 0x1fac0ae875f103e 0x13f407a84510016 0x16cc2b880371332 0x12409790190ffe))) (q (q (w 0x26ec4c381630b9e 0x22f4042896f136e 0x429f804d0076 0x5c4e1800712b6) (w 0x2240bc400b8072 0x29c023821104de 0xe62b882f1047a 0x1a142eb90db104d)) (q (w 0x15c401c85370a7a 0x144178837b1a66 0x29c06b809701f2 0x256c7ac88bd000e) (w 0x1af435586fb12de 0x5c2005c0170016 0xe600580178cc6 0x46a021c0c912e1)))))) (q (q (q (q (q (w 0xe402180010192 0x65201cc00b0002 0x128c28f86b118d2 0x2041374049833e) (w 0x12407180b30482 0x3e9418487ff0b66 0x18ac1e28edf09de 0x1f642e7899b0cb6)) (q (w 0x26fc4c580a70d32 0x15b44b889b912ba 0x19d46724049800e 0x192c6908a35103e) (w 0x13b44358309176a 0xb2c228862b00ee 0x29644a589550b9e 0x9b4373811b0d32))) (q (q (w 0x1c000856d0092 0x5e0058039002e 0x4b426084ff0879 0x62c0708d6b05e2) (w 0x1c06b809701f2 0x15f40a3887a8073 0x172c511805a8093 0x1c09180b90212)) (q (w 0x15e72b887a809b 0x15c09e8daf0099 0x214c42c89ed100e 0x35c000853f1d0e) (w 0x1af434380390092 0x1c2b686a50d0a 0xdec0a38d328093 0x48c352812b0d0a)))) (q (q (q (w 0x2c2b680491112 0x19347324049802e 0x34cc606896d0732 0x22ac72189f50afa) (w 0x5041a1894b0d56 0x1c1b8896912d6 0x1a143438038809b 0x15e2b686f10073)) (q (w 0x274c1a290170cfd 0x1f2c42c8347193e 0x1f9c3f58b27101e 0x3d3c81d8f870472) (w 0x13402b896308a2 0xdc44b4896b0b9e 0x2c00080490282 0x252c00b86ab0d7a))) (q (q (w 0x2fd2024c0070686 0x15e35e87d900ae 0x45c34281970279 0x221a02dc0070d4a) (w 0x15c4a4406b94da 0x1aac0358a6d00b6 0x1af401c405b8ada 0x1641ac40398ada)) (q (w 0x3e4097823d0a8e 0x264c053812108a2 0x166003809712aa 0x19ac5ac862d1621) (w 0x6c276864b0ec2 0x173c2e8862b0c4a 0x1aac4a58957129e 0x18b4396406b9a66))))) (q (q (q (q (w 0x13c49c81850292 0x315c1ac826f078a 0x34cc0358121047a 0x3e402882f106f6) (w 0x16404b816301ae 0xfa421b404f800e 0x3ac228806b0c4a 0x29c058894b129e)) (q (w 0xe402c89f5009e 0x13e35580570ada 0x22dc4c9845100a5 0x20747964053800e) (w 0x2cc3af8855007e 0xf14071878113a6 0x196c2e885cf07d2 0x22b445888b908a2))) (q (q (w 0x1a6402989f51eb2 0x15c0278bf5014e 0x13e02d86ab0d7a 0x327c2a3892b2079) (w 0x1f143ff87e908a6 0x274c7d288551082 0x196c31283c50c9a 0x1a643ec896308a2)) (q (w 0x257c4b58949014e 0x402d804f12d2 0x5c00580070d56 0x1904112400b8092) (w 0x1c64b807100da 0x14f43208106802f 0x1c2cd807100da 0x13e05580008093)))) (q (q (q (w 0x5fc28e812f1c05 0xc4029c53d01aa 0x5840708225007a 0x2fc027895b014e) (w 0x1c000800b1136 0x2647e487d48063 0x2bdc086403d9a36 0x3ea202bc2e3071a)) (q (w 0x16659a827d06fe 0x16e1e983cb0ee5 0x302c3b982dd0735 0x15ec57b857506fe) (w 0x35d202cc05700b2 0x2ad401e406b8d66 0x28ac5088739100e 0x2b143d387ab0f5e))) (q (q (w 0x15c808806b0ee6 0x261c2ef805700b6 0x25c024403d9376 0x44e1803d117a) (w 0xf6005803112de 0x1bc33c80e50bb9 0x13240fe87030a82 0x1dcc8488d410b6e)) (q (w 0x1fa44038a7900e6 0xe0435f873f101e 0x215442c857306f6 0x33046b9885b10a6) (w 0x1aac4fc89f513a6 0x16cc00f87fe8093 0x12200fcc0b1576 0x29c4dd898719ba))))))) (q (q (q (q (q (q (w 0x22f404b837112b6 0x11ac35589b71eb2 0x2944cc4049800e 0x261c4dd846d0092) (w 0x2c018896f0002 0x3841124031807a 0x12602e888e807b 0xb4c0f3909f0cd9)) (q (w 0x4cc09a830318ae 0x16dc2b884ed022a 0xf147d287ff0b66 0x217405386990cb6) (w 0x423403f8119110e 0x12402e88950dce 0x2c00081711d52 0x2b0a024c0070062))) (q (q (w 0x15c43738fbf06f6 0x5046a280430972 0x10c754895c8087 0xb2a021c61114da) (w 0x41a18141004a 0x266c13d8194804b 0x270402c405b92ba 0x15c0108b911f92)) (q (w 0x22a403d903f2022 0x864a5894f12ae 0x4840708bf10449 0x46453e802080af) (w 0x10c012805b0dce 0xc400580010092 0x8408d89708043 0x4ac35240218062)))) (q (q (q (w 0xaa407b8224804b 0x1a9408b80250d0a 0x221c012c0070246 0x3712021c61114da) (w 0xf441478611004a 0xc400580010086 0x1f400040438042 0x16603f886a8093)) (q (w 0xae5fa894f0056 0x6846a3815b00a5 0xac05381610942 0xae003812301ea) (w 0x3842b8818f0449 0x21ec04b81130032 0xac44380a71eb2 0x2c00080430092))) (q (q (w 0x1c01086ab0062 0x33040318d728033 0x7c517402b8d56 0x27043bc87450036) (w 0x131c025802b0796 0x33b44fa89f9001e 0x255c0cf809714c6 0x1aac4a58bf512aa)) (q (w 0x3d44003846d06e2 0x255c052401b8002 0x7e1b8894b129e 0x4bc28e8e03031d) (w 0x38409082c1044a 0x29b434c80a70196 0x22e4052402b800e 0x1aac7ac88b1115a))))) (q (q (q (q (w 0x25c02b81128087 0x29c34c80430093 0x640b1801b003e 0xc400580010a7e) (w 0x9200cc0070042 0x2a4c59f401b8c22 0x20347a78b27136a 0x2eb411988210f8a)) (q (w 0x7e22885cf1cda 0x193400f802b1291 0x48c00d89630c4a 0x1c4b4896b12be) (w 0x5b427f8fb8804b 0x1cd43b18067001e 0x67c04b8a6319da 0x49454d8e09089a))) (q (q (w 0x5047e68233009a 0x1aac3088a6d1292 0x22244b485cf12be 0x122007c007004a) (w 0x252445580a70d32 0x258c03d8c19005a 0x257c0128889001e 0x429f80210032)) (q (w 0x2e00380310016 0x236c1e2813b12d9 0x5f40bd85710822 0x256c4e180b50dde) (w 0x2c051889b0156 0xe64267400f8002 0x3304517836906c6 0x15f46cc8e0d13ea)))) (q (q (q (w 0x28c44d40198d56 0xd8c1cc82c68043 0x34cc5178cc10276 0x61c45e857d0032) (w 0x261c4dd89b712b6 0x3c355804f0042 0x1c000800b07e2 0x15b411981ac801f)) (q (w 0x16cc2b8813110fa 0x10441e28fa50ffe 0x6cc05180b502f6 0x6600383f10dea) (w 0x15b45aa827f0121 0x192c326801f060e 0xd0c00c81710c4a 0xfc40d980290b76))) (q (q (w 0x59200cc0070dea 0x28c1f880190b8e 0x306407840198492 0x3c00080190492) (w 0xfc4126401f8016 0x8d46974021800e 0x5a464f879f1e9e 0x1f143ff8b8d0b66)) (q (w 0xf142798fa50e6a 0x22a420883791bc2 0x2d401d817b08a2 0x1ec4a5895d12ae) (w 0x3c401086f51e2e 0x2c00780190492 0xb2010c01f0002 0x173c4548d890866)))))) (q (q (q (q (q (w 0x1a6401c894b12aa 0x6412480070a72 0x61c01688b6804b 0x1c03d897f12aa) (w 0x6446cd80588053 0x1ec4a5802d1152 0xab4336402b8dea 0x100c13584ed018a)) (q (w 0x196c6f0864b020a 0x37c34c80a70c4a 0xa403d802b0dea 0x841248019004a) (w 0x4005800f003e 0x1e7428f89808017 0x1c2407982091a9a 0x4424000400f901e))) (q (q (w 0x44bc00040198016 0x1a4090401f8016 0x36c3dc4021814e 0x4bc0b588d501f6) (w 0x7c3d387350042 0x14fc1db87d91322 0x1a64053800b0002 0x36a42ea8990803f)) (q (w 0x644a98699003e 0x14fc1db8967135e 0x26ba00fc00b0002 0x278402040218016) (w 0x429f800b076e 0x14fc5e683b6804b 0x7f427a866c8053 0x52c06582f518ae)))) (q (q (q (w 0x13b4014816901f6 0x1cd43e2880d1a7a 0x1a6429c807b004a 0x114400c8953014e) (w 0x8412486f50b9e 0x429f83b7003e 0x6003800b1352 0x3d1c4db400b831a)) (q (w 0x660038001133e 0x44dc85e50011 0x3b40004009800e 0x225452c81a2803f) (w 0x8600380010de6 0x184c11981b511ad 0x1c1e880010de6 0x1c0048019136e))) (q (q (w 0x26dc00086f30706 0x30644aa4009800e 0x9240038bfb01e2 0x64010800912d2) (w 0x2600389b70002 0x442005c00b02e1 0x22f41c88ba30ae2 0x47a38001026e)) (q (w 0x9c4ad400b8016 0x2e000800b1e8e 0x226c00ccf470001 0x1422005c0790016) (w 0x3d467e402180be 0x25ba012c0070a4e 0x340df80a31e8e 0x862005c0010016))))) (q (q (q (q (w 0x1be40ec81910b3e 0x2cc0d2400d860e 0xa61128044804f 0x1f4406382f7015d) (w 0x12fc05981e3144a 0x18ec7bf80e70bae 0x3e747c481ed0b1e 0x1bb44fd85270692)) (q (w 0x46c4b7402b800e 0x455c0d8802a805b 0x58c1f880ed0b5a 0x2fcc001402b8002) (w 0x455c005802b005a 0x2692015c0010b5a 0x16b48ab802b017a 0x4dc000402b8002))) (q (q (w 0xe61c88d728063 0xac3558031117a 0x192c374403b87a2 0x436c0b3866d0e6a) (w 0x14dc0c780fb0bae 0x10600385271c66 0x31f46b58be910b5 0x19b4343864b01ae)) (q (w 0x2b5c26085c1004a 0xd0c35e81630082 0x149c46d83df0272 0x2b0400380010c76) (w 0xd0c1838021005e 0x1cd2012c0010df2 0x14dc07d81671962 0x2de2017c5270272)))) (q (q (q (w 0x16342e08eef1396 0x266403d86bd005e 0x1c000863b07be 0x2401280010df2) (w 0x7c01d896f11b6 0x6600c800b0056 0x18c43d38a112115 0x2d041fc857f0aee)) (q (w 0x1aac1ea83911cfa 0x160c00a4025930e 0x2840c780ad0816 0x149c07a840901fe) (w 0x944b786f90252 0x1a6c01888bd003e 0x44ad88db014e 0x6401586bd0012))) (q (q (w 0x32046b94015800e 0x23244a483d50062 0x545f986f314fa 0xac35586bd0002) (w 0x1aac01c40158032 0x185c4d2401987be 0x75a00fc001002a 0x369417488710b22)) (q (w 0x544d28001003e 0xcc1f7401f87be 0x340aa859f01a6 0x7c4b281d90322) (w 0x1bcc005895107da 0x544698001134a 0x400a89a51c5e 0x7f407d8046801b))))))))) (q (q (q (q (q (q (w 0x1da439e825502ce 0x1ec34387950f2e 0x184c351823316fa 0xf7c00c89650492) (w 0x1bcc01588d307da 0x2c4d28e2f12a2 0x5400688b30002 0x361c88c528017)) (q (w 0x63c2eb85130021 0x1bb42c78dd51416 0x5c2008c0070246 0x22f446d8011001a) (w 0x28c4b78001074e 0x2ac00540119136 0xda00cc95b002b 0x45409a8027047e))) (q (q (w 0x2e44255401f8dda 0x404481f87a70e6a 0x236c09d83d50fca 0xadc45e801f1332) (w 0x163c4b781350232 0x16b48ab86ed0006 0x7e4c389bb0002 0xe4402880971179)) (q (w 0x29c012c03506f6 0x4400f801512b6 0x123c72840158016 0x84433884c10c92) (w 0xae00380010a26 0x105c20c82d31809 0x18456081e1079a 0xd0c010802b0046)))) (q (q (q (w 0x1be400f86bd0a7e 0x8600088db060e 0x1fc4015805f011d 0x8e18380010df2) (w 0x8c4cc8ac10025 0xc1c010895b01ba 0x7c35e801512de 0x2c29f80010022)) (q (w 0x9544a38fee8023 0x1ddc3de87090412 0x18644ad40138ef2 0x21dc0cc83d51d0a) (w 0x1bb42c78e9111b6 0x56051896f0002 0x29c051802512dd 0x226c00a81710032))) (q (q (w 0x20a00ac0110016 0x7e0c781e30176 0x102c058818f0051 0x8600381bb0602) (w 0x173409a8115003d 0x1bb42c78cdb004e 0x344e1401f8a26 0x406a006c8bd003e)) (q (w 0x5c04989c30a3a 0x1cd4731800d0002 0x4ec0b1800121de 0x11a006c96f11b6) (w 0x289a00bc007007a 0x192c31785fd083e 0x15421682d91a4a 0x203c0328ab10a6a))))) (q (q (q (q (w 0x1cd406683570152 0x10d412185cf0e6e 0x5c20880fb012a 0x4fc0c78021000a) (w 0x37c09d80a71376 0x1dcc0078776800b 0x62406180c10152 0x261c4dd81c9039a)) (q (w 0xc4e186ab0686 0x1d3c39b90110012 0xfc33c873b0ed2 0x147407b80170166) (w 0x2d5c39a89e10a86 0x1be406f81e110ee 0x3406788bd0276 0x400c8011014e))) (q (q (w 0x3e00588db002a 0xf645098dcb0009 0x5c059800f078a 0x270c004851301ee) (w 0x113406788bd0006 0x150c28e807502be 0x21dc5ab873513c2 0x437c80df03c2)) (q (w 0x4400c80a7001a 0x2c00a88db0276 0x113c25880b6800b 0x150c33c80051332) (w 0x1cd4407806513c2 0x1d45ab815f0e6e 0x270c45e81e110ee 0xc37c80cf01be)))) (q (q (q (w 0x446d813b001a 0x26ec008800b0012 0xe00c8015130e 0xa002c0010c2e) (w 0x3a1a006c0011926 0x152c40f854910ae 0x55c0d188871cda 0x2c29f8009001a)) (q (w 0x1400080030de6 0x6c1248888801f 0x6b4068401188d6 0x2c004801102ae) (w 0x1400182330002 0x2342007c00f02ca 0x17942a48233036a 0x31e460c83d10002))) (q (q (w 0x14001800b001a 0x1514009400d801e 0x18bc1ee83d70cfa 0x34941a8834f0406) (w 0x20343cc8b271fde 0x10b441188210ec6 0x192c7928cbd0136 0x50459e86ab1c12)) (q (w 0x29442a485cf0466 0x120c342802d1292 0x144c3088c470492 0x2c29f800908d6) (w 0x3c4a580050de6 0x1c0008003001a 0x1c00e8de6800f 0x3c00280030016)))))) (w 0x40018e2f001a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h47 h51 h52 h58 h59 h63 h64 h79 h92 h106 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676426 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,Z895,Z1634,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z173,Z3921,Z173,Z173⟩,(R u85 Z1061 85),Z1867,(R u121 Z2935 121)⟩,⟨⟨Z465,Z4000,Z465,Z465⟩,(R u120 Z1223 120),(R u120 Z2045 120),Z3319⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4088,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1504,(R Z2354 u42 42),Z3557⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3791,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z189,Z3941,Z189,Z189⟩,Z1102,(R u37 Z1906 37),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u106 Z500 106),Z4022,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u121 Z1271 121),(R u57 Z2080 57),Z3375⟩,⟨⟨Z677,Z4127,Z677,Z677⟩,Z1530,Z2409,Z3608⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u106 Z1753 106),(R u120 Z2794 120)⟩,⟨⟨Z308,(R Z3961 u79 79),Z308,Z308⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3445⟩,⟨⟨Z723,Z4159,Z723,Z723⟩,Z1550,Z2476,Z3645⟩⟩,⟨⟨⟨Z141,(R Z3897 u79 79),Z141,Z141⟩,Z1027,Z1800,(R u120 Z2902 120)⟩,⟨⟨Z405,Z3982,Z405,Z405⟩,Z1190,(R u101 Z1996 101),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z564 u79 79),Z4066,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1393,(R Z2299 u47 47),Z3506⟩,⟨Z823,(R u63 Z1573 63),Z2570,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1642,(R u120 Z2686 120)⟩,⟨⟨Z177,Z3925,Z177,Z177⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121)⟩,⟨⟨Z476,Z4006,Z476,Z476⟩,(R u120 Z1227 120),(R u120 Z2049 120),Z3325⟩,⟨⟨Z621,(R Z4098 u60 60),Z621,Z621⟩,Z1512,(R u106 Z2362 106),Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,Z934,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z261,Z3945,Z261,Z261⟩,(R u85 Z1107 85),(R u37 Z1910 37),Z3105⟩,⟨⟨(R u106 Z504 106),Z4028,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1288,(R u121 (R u106 Z2096 106) 121),Z3412⟩,⟨⟨(R Z694 u16 16),Z4133,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1537,(R (R Z2433 u79 79) u127 127),Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z988 u115 115),(R u106 Z1758 106),Z2804⟩,⟨⟨Z333,(R Z3965 u79 79),Z333,Z333⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z533,Z4050,Z533,Z533⟩,Z1358,(R (R Z2196 u47 47) u59 59),Z3452⟩,⟨(R (R Z747 u16 16) u47 47),Z1556,(R Z2484 u108 108),Z3654⟩⟩,⟨⟨⟨Z151,Z3901,Z151,Z151⟩,(R Z1037 u92 92),(R Z1817 u115 115),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z417 1),Z3986,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R u101 Z2000 101),Z3302⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4071,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u21 Z1458 21),(R u101 Z2316 101),Z3512⟩,⟨(R Z827 u79 79),(R (R Z1602 u79 79) u127 127),Z2583,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R Z1654 u92 92),(R u120 Z2690 120)⟩,⟨⟨Z181,Z3930,Z181,Z181⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1892 101),(R u121 Z2943 121)⟩,⟨⟨Z488,(R Z4012 u60 60),Z488,Z488⟩,(R u57 Z1239 57),(R u120 Z2053 120),Z3331⟩,⟨⟨(R Z643 u5 5),Z4105,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,(R u106 Z2368 106),Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1728,Z2771⟩,⟨⟨Z285,Z3949,Z285,Z285⟩,(R u85 Z1111 85),Z1931,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z513,Z4034,Z513,Z513⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2109 121),Z3427⟩,⟨⟨Z709,Z4139,Z709,Z709⟩,Z1541,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,(R u51 Z1773 51),(R u63 Z2826 63)⟩,⟨⟨Z353,(R Z3969 u79 79),Z353,Z353⟩,(R u85 Z1168 85),(R u37 Z1971 37),Z3204⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R (R Z1366 u28 28) u59 59),(R Z2218 u108 108),Z3465⟩,⟨Z815,(R u63 Z1560 63),(R Z2537 u115 115),Z3661⟩⟩,⟨⟨⟨Z156,Z3908,Z156,Z156⟩,(R Z1041 u92 92),(R (R Z1839 u44 44) u52 52),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1215 120),Z2020,Z3306⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4077,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1482 85),Z2329,Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),Z1606,(R Z2591 u122 122),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,(R Z1658 u92 92),(R Z2697 u115 115)⟩,⟨⟨Z185,Z3935,Z185,Z185⟩,(R u21 Z1080 21),(R u101 Z1898 101),(R u121 Z3029 121)⟩,⟨⟨Z496,Z4018,Z496,Z496⟩,(R u57 Z1251 57),(R u120 Z2057 120),Z3339⟩,⟨⟨(R (R Z666 u69 69) u79 79),(R Z4111 u60 60),(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1520,(R u106 Z2373 106),Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u51 Z956 51),(R Z1737 u42 42),(R u120 Z2790 120)⟩,⟨⟨(R Z295 u69 69),Z3955,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1935 101),(R u121 Z3138 121)⟩,⟨⟨Z518,Z4038,Z518,Z518⟩,(R (R Z1336 u92 92) u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3434⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,Z1545,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1015 u28 28) u52 52),(R u51 Z1785 51),(R u120 Z2896 120)⟩,⟨⟨Z401,(R Z3976 u79 79),Z401,Z401⟩,Z1180,(R u101 Z1986 101),(R Z3209 u122 122)⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,(R Z1389 u92 92),Z2222,Z3495⟩,⟨Z819,(R u63 Z1569 63),(R (R Z2563 u52 52) u58 58),Z3668⟩⟩,⟨⟨⟨Z160,Z3916,Z160,Z160⟩,(R u21 Z1052 21),Z1851,(R u57 Z2926 57)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,Z1219,Z2029,(R u120 Z3310 120)⟩,⟨⟨(R Z612 u92 92),Z4084,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1496,Z2343,Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u51 Z2613 51),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3760,(R u1 Z10 1),(R u1 Z10 1)⟩,Z896,Z1635,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z174,Z3922,Z174,Z174⟩,(R u85 Z1062 85),(R Z1868 u108 108),(R u121 Z2936 121)⟩,⟨⟨Z470,Z4001,Z470,Z470⟩,(R u120 Z1224 120),Z2046,Z3321⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4092,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1506,(R u106 Z2356 106),Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,Z930,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z190,Z3942,Z190,Z190⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨(R u106 Z501 106),Z4024,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1274 121),(R u57 Z2083 57),Z3384⟩,⟨⟨Z678,Z4128,Z678,Z678⟩,Z1532,Z2413,Z3611⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,Z979,Z1754,(R u120 Z2795 120)⟩,⟨⟨Z309,(R Z3962 u79 79),Z309,Z309⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,Z1341,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3446⟩,⟨⟨Z736,(R Z4165 u60 60),Z736,Z736⟩,Z1551,Z2477,Z3649⟩⟩,⟨⟨⟨Z146,Z3898,Z146,Z146⟩,Z1028,Z1809,(R u120 Z2903 120)⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,Z1193,(R u101 Z1997 101),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z565,Z4067,Z565,Z565⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3508⟩,⟨(R Z824 u79 79),Z1574,Z2573,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,Z1646,Z2687⟩,⟨⟨Z178,Z3926,Z178,Z178⟩,(R u85 Z1068 85),(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨⟨(R Z481 u42 42),Z4007,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u120 Z1228 120),Z2050,Z3326⟩,⟨⟨Z622,Z4099,Z622,Z622⟩,Z1513,Z2365,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z262,Z3946,Z262,Z262⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u106 Z505 106),Z4029,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1294,(R u121 (R u106 Z2100 106) 121),Z3417⟩,⟨⟨(R Z697 u16 16),Z4135,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1538,(R (R Z2434 u79 79) u127 127),Z3616⟩⟩,⟨⟨⟨Z113,Z3878,Z113,Z113⟩,Z989,Z1761,Z2806⟩,⟨⟨Z336,(R Z3966 u79 79),Z336,Z336⟩,(R u85 Z1157 85),(R u37 Z1961 37),Z3187⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,(R (R Z1363 u28 28) u59 59),Z2213,Z3456⟩,⟨(R (R Z748 u16 16) u47 47),(R u63 Z1557 63),(R Z2486 u108 108),Z3656⟩⟩,⟨⟨⟨Z152,Z3902,Z152,Z152⟩,Z1038,Z1818,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z434 65),Z3987,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1205 u56 56),Z2009,Z3303⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4073,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1470,(R u101 Z2317 101),Z3514⟩,⟨Z830,(R (R Z1603 u79 79) u127 127),Z2586,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R Z1655 u92 92),(R u120 Z2691 120)⟩,⟨⟨Z182,Z3931,Z182,Z182⟩,Z1076,(R u101 Z1894 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z489 106),Z4013,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 Z1242 57),(R u120 Z2054 120),Z3333⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,Z1517,Z2369,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u51 Z945 51),Z1731,Z2773⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z515,Z4035,Z515,Z515⟩,(R Z1313 u58 58),(R u106 Z2161 106),Z3428⟩,⟨⟨Z710,Z4142,Z710,Z710⟩,Z1542,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1011 u28 28) u52 52),Z1774,(R u120 Z2842 120)⟩,⟨⟨Z363,(R Z3971 u79 79),Z363,Z363⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R Z3205 u122 122)⟩,⟨⟨Z547,Z4056,Z547,Z547⟩,(R Z1367 u59 59),(R Z2219 u108 108),Z3467⟩,⟨Z816,(R u63 Z1562 63),Z2541,Z3663⟩⟩,⟨⟨⟨Z157,Z3910,Z157,Z157⟩,(R u21 Z1044 21),(R (R Z1842 u44 44) u52 52),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z3991,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2022,(R u120 Z3307 120)⟩,⟨⟨Z592,Z4079,Z592,Z592⟩,(R u85 Z1488 85),Z2332,Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1608,(R Z2592 u122 122),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z923,Z1659,Z2700⟩,⟨⟨Z186,(R Z3937 u60 60),Z186,Z186⟩,(R u21 Z1081 21),(R u101 Z1901 101),(R u121 Z3041 121)⟩,⟨⟨Z497,Z4019,Z497,Z497⟩,Z1256,Z2059,Z3341⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4112,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1525,(R u106 Z2374 106),Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,Z957,(R u106 Z1749 106),(R u120 Z2791 120)⟩,⟨⟨(R Z298 u69 69),Z3956,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R Z3155 u127 127)⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,(R (R Z1337 u92 92) u122 122),(R (R u106 Z2168 106) u122 122),Z3436⟩,⟨⟨Z719,(R Z4156 u60 60),Z719,Z719⟩,Z1546,Z2464,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1018,Z1787,(R u120 Z2898 120)⟩,⟨⟨Z402,(R (R Z3978 u60 60) u79 79),Z402,Z402⟩,Z1182,(R u101 Z1987 101),(R Z3210 u122 122)⟩,⟨⟨(R Z559 u79 79),(R Z4062 u60 60),(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1390 u92 92),Z2276,Z3500⟩,⟨Z820,Z1570,(R (R Z2565 u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨Z161,Z3918,Z161,Z161⟩,(R u21 Z1053 21),Z1860,(R u57 Z2927 57)⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,Z1220,(R Z2034 u56 56),(R Z3313 u127 127)⟩,⟨⟨(R Z613 u108 108),Z4085,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1500,Z2344,Z3528⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1630 u16 16) u64 64),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,Z1640,(R u120 Z2684 120)⟩,⟨⟨Z175,Z3923,Z175,Z175⟩,(R u85 Z1064 85),(R Z1869 u108 108),(R u121 Z2937 121)⟩,⟨⟨Z471,Z4002,Z471,Z471⟩,Z1225,(R u120 Z2047 120),Z3322⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,Z1507,Z2358,Z3564⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,Z932,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z191,Z3943,Z191,Z191⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z502,Z4025,Z502,Z502⟩,(R u121 Z1277 121),(R Z2086 u42 42),Z3390⟩,⟨⟨Z681,(R Z4130 u60 60),Z681,Z681⟩,Z1533,(R (R Z2431 u79 79) u127 127),Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z984 u115 115),(R u106 Z1755 106),Z2796⟩,⟨⟨(R Z323 u5 5),(R Z3963 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1143 21),Z1957,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z531,(R Z4047 u60 60),Z531,Z531⟩,Z1352,(R (R Z2194 u44 44) u59 59),Z3447⟩,⟨Z741,Z1553,(R Z2482 u108 108),Z3652⟩⟩,⟨⟨⟨Z149,Z3899,Z149,Z149⟩,Z1031,(R Z1814 u115 115),(R u120 Z2905 120)⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1194,(R u101 Z1998 101),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z567,Z4069,Z567,Z567⟩,(R u21 Z1452 21),(R u101 Z2310 101),Z3509⟩,⟨(R Z825 u79 79),Z1580,Z2579,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,Z1648,Z2688⟩,⟨⟨Z179,Z3927,Z179,Z179⟩,(R u85 Z1069 85),(R u101 Z1890 101),(R u121 Z2941 121)⟩,⟨⟨(R Z484 u42 42),Z4008,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1229,(R u120 Z2051 120),Z3327⟩,⟨⟨(R Z639 u5 5),Z4100,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1514,(R u106 Z2366 106),Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z941,Z1712,Z2753⟩,⟨⟨(R Z272 u5 5),Z3947,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨⟨Z506,(R Z4031 u60 60),Z506,Z506⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2102 121),Z3420⟩,⟨⟨Z698,Z4136,Z698,Z698⟩,Z1539,Z2435,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,Z990,Z1765,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z345,(R Z3967 u79 79),Z345,Z345⟩,(R u85 Z1166 85),(R u37 Z1962 37),Z3199⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,(R (R Z1364 u28 28) u59 59),Z2215,Z3458⟩,⟨(R (R Z749 u16 16) u47 47),Z1558,(R Z2487 u108 108),Z3658⟩⟩,⟨⟨⟨Z153,Z3903,Z153,Z153⟩,(R Z1039 u92 92),Z1819,(R u120 Z2909 120)⟩,⟨⟨(R u65 Z437 65),Z3988,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1206 u56 56),Z2011,(R u120 Z3304 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4074,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3515⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1604 u79 79) u127 127),(R Z2588 u122 122),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,Z1656,(R u120 Z2692 120)⟩,⟨⟨Z183,Z3932,Z183,Z183⟩,(R u21 Z1077 21),(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u106 Z492 106),Z4014,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1245 57),Z2055,Z3335⟩,⟨⟨Z651,Z4108,Z651,Z651⟩,Z1518,Z2371,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u51 Z946 51),(R Z1734 u42 42),(R Z2776 u56 56)⟩,⟨⟨Z290,Z3952,Z290,Z290⟩,Z1128,(R u101 Z1933 101),(R u57 Z3124 57)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,(R (R Z1314 u28 28) u58 58),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3432⟩,⟨⟨Z712,Z4143,Z712,Z712⟩,Z1543,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1013 u28 28) u52 52),(R u51 Z1775 51),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z375 u16 16),(R Z3972 u79 79),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1170 85),(R Z1983 u47 47),(R Z3206 u122 122)⟩,⟨⟨Z548,Z4057,Z548,Z548⟩,Z1384,(R Z2220 u108 108),Z3488⟩,⟨Z817,(R u63 Z1563 63),Z2551,Z3665⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,(R u21 Z1046 21),(R (R Z1843 u44 44) u52 52),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1217 120),Z2024,(R u120 Z3308 120)⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,(R u85 Z1490 85),Z2333,Z3522⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1627 u16 16) u28 28),(R Z2593 u122 122),Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,Z924,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z187,Z3938,Z187,Z187⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),Z3083⟩,⟨⟨(R u106 Z498 106),Z4020,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1265 121),Z2064,Z3347⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4124,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1527,Z2375,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,Z1750,(R u120 Z2792 120)⟩,⟨⟨Z300,(R Z3958 u60 60),Z300,Z300⟩,(R u21 Z1132 21),(R u101 Z1937 101),Z3158⟩,⟨⟨Z520,Z4041,Z520,Z520⟩,(R (R Z1338 u92 92) u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3437⟩,⟨⟨Z720,(R Z4157 u60 60),Z720,Z720⟩,Z1547,Z2470,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3895,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1019,Z1796,(R u120 Z2899 120)⟩,⟨⟨Z403,(R Z3979 u79 79),Z403,Z403⟩,Z1187,(R u101 Z1988 101),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4063,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1391 u92 92),(R u37 Z2285 37),Z3501⟩,⟨Z821,(R u63 Z1571 63),(R Z2566 u58 58),Z3672⟩⟩,⟨⟨⟨Z164,(R Z3919 u79 79),Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),(R Z1865 u108 108),(R u57 Z2928 57)⟩,⟨⟨Z460,Z3998,Z460,Z460⟩,(R u120 Z1221 120),Z2042,Z3317⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4086,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1501,Z2345,Z3545⟩,⟨Z883,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,Z1641,(R u120 Z2685 120)⟩,⟨⟨Z176,Z3924,Z176,Z176⟩,(R u85 Z1065 85),(R Z1870 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z473,Z4005,Z473,Z473⟩,(R u120 Z1226 120),Z2048,Z3323⟩,⟨⟨Z619,(R Z4097 u60 60),Z619,Z619⟩,Z1511,(R u106 Z2361 106),Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,Z933,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z247,Z3944,Z247,Z247⟩,(R u85 Z1106 85),(R u37 Z1909 37),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u106 Z503 106),Z4026,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1280 121),(R u121 (R u106 Z2093 106) 121),Z3399⟩,⟨⟨Z688,Z4131,Z688,Z688⟩,Z1536,(R (R Z2432 u79 79) u127 127),Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z985 u115 115),(R u106 Z1756 106),Z2797⟩,⟨⟨Z332,(R Z3964 u79 79),Z332,Z332⟩,(R u21 Z1144 21),Z1958,(R Z3183 u58 58)⟩,⟨⟨Z532,Z4048,Z532,Z532⟩,Z1355,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3449⟩,⟨(R (R Z746 u16 16) u47 47),Z1554,(R Z2483 u108 108),Z3653⟩⟩,⟨⟨⟨Z150,Z3900,Z150,Z150⟩,(R Z1036 u92 92),(R Z1815 u115 115),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z414 1),Z3985,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,(R u101 Z1999 101),(R u120 Z3301 120)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4070,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u21 Z1455 21),(R u101 Z2311 101),Z3510⟩,⟨(R Z826 u79 79),Z1584,Z2580,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R Z1653 u92 92),Z2689⟩,⟨⟨Z180,Z3928,Z180,Z180⟩,(R u85 Z1073 85),(R u101 Z1891 101),(R u121 Z2942 121)⟩,⟨⟨Z486,(R Z4011 u60 60),Z486,Z486⟩,Z1235,Z2052,Z3328⟩,⟨⟨(R Z640 u5 5),Z4104,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1515,(R u106 Z2367 106),Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u51 Z943 51),Z1724,Z2770⟩,⟨⟨Z284,Z3948,Z284,Z284⟩,(R u85 Z1110 85),(R u37 Z1915 37),(R u57 Z3112 57)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2106 121),Z3424⟩,⟨⟨Z701,(R Z4138 u60 60),Z701,Z701⟩,Z1540,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,Z1770,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3968 u79 79),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1167 85),(R u37 Z1970 37),Z3200⟩,⟨⟨Z542,Z4053,Z542,Z542⟩,(R (R Z1365 u28 28) u59 59),(R Z2217 u108 108),Z3460⟩,⟨Z814,Z1559,(R u57 (R u51 Z2490 51) 57),Z3660⟩⟩,⟨⟨⟨Z155,Z3905,Z155,Z155⟩,(R Z1040 u92 92),Z1822,(R u120 Z2910 120)⟩,⟨⟨(R u65 Z440 65),Z3989,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,Z2016,(R u120 Z3305 120)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4076 u60 60),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2325,Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1605 u79 79) u127 127),(R Z2589 u122 122),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R Z1657 u92 92),Z2693⟩,⟨⟨Z184,Z3934,Z184,Z184⟩,(R u21 Z1078 21),(R u101 Z1896 101),(R u121 Z3028 121)⟩,⟨⟨(R u106 Z495 106),Z4017,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u57 Z1248 57),(R u120 Z2056 120),Z3337⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4109,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1519,(R u106 Z2372 106),Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u51 Z954 51),(R Z1736 u42 42),(R Z2777 u56 56)⟩,⟨⟨(R Z294 u69 69),Z3953,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1129,(R u101 Z1934 101),(R u121 Z3137 121)⟩,⟨⟨Z517,Z4037,Z517,Z517⟩,Z1331,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3433⟩,⟨⟨Z713,(R Z4145 u60 60),Z713,Z713⟩,Z1544,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1014 u28 28) u52 52),(R u51 Z1782 51),(R u120 Z2890 120)⟩,⟨⟨Z400,(R Z3973 u79 79),Z400,Z400⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R Z3207 u122 122)⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,(R Z1388 u92 92),(R Z2221 u108 108),Z3491⟩,⟨Z818,(R u63 Z1566 63),(R (R Z2562 u52 52) u58 58),Z3666⟩⟩,⟨⟨⟨Z159,(R Z3915 u60 60),Z159,Z159⟩,(R u21 Z1049 21),(R (R Z1844 u44 44) u52 52),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z447 65),Z3993,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1218 120),Z2026,Z3309⟩,⟨⟨Z602,Z4083,Z602,Z602⟩,(R u85 Z1493 85),Z2339,Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1628 u28 28) u64 64),(R u51 Z2607 51),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z188,(R Z3940 u79 79),Z188,Z188⟩,(R u21 Z1085 21),Z1905,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z499,Z4021,Z499,Z499⟩,(R u121 Z1268 121),(R u57 Z2076 57),Z3351⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1529,Z2379,Z3602⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z968,(R u106 Z1752 106),(R u120 Z2793 120)⟩,⟨⟨Z305,Z3959,Z305,Z305⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z3178⟩,⟨⟨Z521,Z4042,Z521,Z521⟩,(R Z1339 u122 122),Z2170,Z3439⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,Z1548,Z2471,Z3644⟩⟩,⟨⟨⟨Z139,Z3896,Z139,Z139⟩,Z1022,Z1798,(R u120 Z2900 120)⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,Z1188,(R u101 Z1995 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z561 u79 79),Z4065,(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1392 u92 92),(R u37 Z2294 37),Z3505⟩,⟨Z822,(R u63 Z1572 63),(R (R Z2567 u52 52) u58 58),Z3684⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,(R u85 Z1060 85),(R Z1866 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z462,Z3999,Z462,Z462⟩,Z1222,(R u120 Z2043 120),Z3318⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4087,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1503,Z2349,Z3546⟩,⟨Z894,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
