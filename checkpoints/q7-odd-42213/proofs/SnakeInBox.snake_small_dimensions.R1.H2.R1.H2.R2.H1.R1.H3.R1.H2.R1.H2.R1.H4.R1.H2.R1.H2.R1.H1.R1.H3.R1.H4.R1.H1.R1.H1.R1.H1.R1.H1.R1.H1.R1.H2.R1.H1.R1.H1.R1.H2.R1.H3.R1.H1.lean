import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 139653278580836) (lf 55528357437477) (lf 55528357437477)) (lf 125907571875973) (lf 12986944728738600452128)) (node (node (lf 11342585993) (lf 3178857) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 1794243) (lf 68726792233005)) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 15101206673) (lf 16577781943)) (node (node (lf 121508719730843) (lf 13087801408) (lf 121508719730843) (lf 121508719730843)) (lf 139100905906333) (lf 53332555767885) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (lf 8412526037914533249156) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 918828891648401540) (lf 3539315) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 15906480325) (lf 69826438291503)) (node (node (lf 47832446984199) (lf 17046683683) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 51132995510293) (lf 16846119099)) (node (node (lf 14966546583) (lf 14362001475) (lf 14966546583) (lf 14966546583)) (lf 140200686117051) (lf 139103053766813) (lf 3440925))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 1646665) (lf 61029942616135)) (node (node (lf 6493974569610265067656) (lf 3441023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14027448463) (lf 15973843152)) (node (node (lf 14429642887) (lf 138549740404776) (lf 14429642887) (lf 14429642887)) (lf 1482921) (lf 52232641372183) (lf 139104060407996)) (node (node (lf 53330676293649) (lf 123158724870216) (lf 53330676293649) (lf 53330676293649)) (lf 175926223028256) (lf 53332690034775) (lf 3506473))) (node (node (node (lf 40134925950983) (lf 3195235) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929608) (lf 110514207752328) (lf 57731139051561)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 12396644407632502292496) (lf 2023603)) (node (node (lf 120407060603027) (lf 139650057355316) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 14832853203) (lf 3195139)) (node (node (lf 106113677893777) (lf 126458199326806) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 140202699612375) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 138553901154406) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182341) (lf 123709958095056)) (node (node (lf 7379454313395251101828) (lf 3195245) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 6241787981) (lf 15906676941)) (node (node (lf 12147990677) (lf 1335363) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 5704933395) (lf 8523849851)) (node (node (lf 121506572181645) (lf 123158187999296) (lf 121506572181645) (lf 121506572181645)) (lf 9298023808194401632412) (lf 53332555702301) (lf 3178773))) (node (node (node (lf 78582687194285503361908741) (lf 3293515) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003282983) (lf 113812943986823) (lf 59930162274341)) (node (node (lf 96216999387271) (lf 3219847) (lf 96216999387271) (lf 96216999387271)) (lf 4228243495) (lf 15906480269) (lf 17114718439)) (node (node (lf 12282159251) (lf 105564391079976) (lf 12282159251) (lf 12282159251)) (lf 1396149973036711958) (lf 1531270608053633044) (lf 1711436586065690716)) (node (node (lf 14966513807) (lf 15302418532) (lf 14966513807) (lf 14966513807)) (lf 17114341567) (lf 139103322218701) (lf 3244321))) (node (node (node (lf 4765048839) (lf 3490135) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 57729796874311) (lf 13208364209916567371814)) (node (node (lf 7674638256168252850312) (lf 92368640737296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189333009) (lf 16040845519) (lf 15973613744)) (node (node (lf 1319063) (lf 12080144436) (lf 1319063) (lf 1319063)) (lf 2040001) (lf 1540282755446259734) (lf 1720444884832075838)) (node (node (lf 10805813393) (lf 16644636744) (lf 10805813393) (lf 10805813393)) (lf 12953575601) (lf 69825498701903) (lf 3244331))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11342766217) (lf 745549) (lf 1621353596925313064)) (node (node (lf 29139004465171) (lf 13087506460) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 15101206735) (lf 1859795)) (node (node (lf 981886983818403986) (lf 109963377180726) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 16846151899) (lf 3293443)) (node (node (lf 15101075617) (lf 139652339056726) (lf 15101075617) (lf 15101075617)) (lf 46734143692805) (lf 14967038159) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 16912449643) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 123709957996704)) (node (node (lf 95117487743109) (lf 3211631) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 7315497029) (lf 15906480301)) (node (node (lf 14295670933) (lf 14362632278) (lf 14295670933) (lf 14295670933)) (lf 169328347856916) (lf 14430150867) (lf 8523833403)) (node (node (lf 8117414157133615939732) (lf 15772155968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956091) (lf 68725718556701) (lf 3227927))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 127008023109831) (lf 13134568226422339960868)) (node (node (lf 13892706439) (lf 3391869) (lf 13892706439) (lf 13892706439)) (lf 12819243183) (lf 6376005711) (lf 17114718383)) (node (node (lf 1761431) (lf 116559507521576) (lf 1761431) (lf 1761431)) (lf 12282290327) (lf 121510330671253) (lf 208915598770268)) (node (node (lf 999903581619568790) (lf 1925187) (lf 999903581619568790) (lf 999903581619568790)) (lf 12819292335) (lf 121510330736797) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3342685) (lf 11208351879) (lf 11208351879)) (lf 57727649128487) (lf 12101424440460528091144) (lf 1108016365720846502)) (node (node (lf 3422724115) (lf 9664225296) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 1712209) (lf 1007667)) (node (node (lf 87970997764232) (lf 117659824472116) (lf 87970997764232) (lf 87970997764232)) (lf 4228341787) (lf 1108007568553951382) (lf 1148555360443678942)) (node (node (lf 1581217) (lf 125358553464916) (lf 1581217) (lf 1581217)) (lf 565315) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 3506533) (lf 110510650499207) (lf 110510650499207)) (lf 483373) (lf 12175328519692063703106) (lf 1007723)) (node (node (lf 46731190509573) (lf 126454307012636) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 14027432137) (lf 17114800375)) (node (node (lf 10478164982626875818004) (lf 125356540198966) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139100906021021) (lf 9224371956933029675162) (lf 3416479)) (node (node (lf 417827) (lf 16644833376) (lf 417827) (lf 417827)) (lf 97926090784102505085681668) (lf 1843297) (lf 3277119)))) (node (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 139654889193596) (lf 125905692565637) (lf 125905692565637)) (lf 47833655336967) (lf 106993846205060452603936802)) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (lf 12684992653) (lf 14027432133) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 1925283) (lf 117110136283269) (lf 117110136283269)) (lf 12685058213) (lf 14430134419) (lf 16980599003)) (node (node (lf 12819112087) (lf 13422362691) (lf 12819112087) (lf 12819112087)) (lf 69823216705591) (lf 139103322218715) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (lf 127004935774343) (lf 7896134315035445444742) (lf 125909249589412)) (node (node (lf 26940249612297) (lf 3539325) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 7449862223) (lf 131407143362735)) (node (node (lf 12282159251) (lf 126455112319016) (lf 12282159251) (lf 12282159251)) (lf 1581239) (lf 990909030104334484) (lf 139105000063196)) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (lf 9371810785588751548590) (lf 8265136760400524181660) (lf 3375401))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (lf 57727649128457) (lf 114912455614661) (lf 9076870067985174806694)) (node (node (lf 10403094675) (lf 16644177936) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 44535388905489) (lf 1666398938913718322)) (node (node (lf 1270064576834265106) (lf 12080472116) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12685107379) (lf 1794139) (lf 1148553160883421374)) (node (node (lf 15101075617) (lf 138552693194836) (lf 15101075617) (lf 15101075617)) (lf 1614019) (lf 15101321431) (lf 3424565))) (node (node (node (lf 92918464454789) (lf 3424615) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 1925325) (lf 2056427)) (node (node (lf 10182981046450943836164) (lf 11275624488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959873587) (lf 14027432081) (lf 17114783975)) (node (node (lf 86322065875085) (lf 16644489270) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472861) (lf 53332555816989) (lf 3522821)) (node (node (lf 1466531) (lf 15301697636) (lf 1466531) (lf 1466531)) (lf 125907840344261) (lf 53332555735073) (lf 3440961))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902597) (lf 15435915366) (lf 29139809902597) (lf 29139809902597)) (lf 125908377247941) (lf 1585320401457250336)) (node (node (lf 13490069641) (lf 3211625) (lf 13490069641) (lf 13490069641)) (lf 3288703013) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 117108525670547) (lf 12885426211) (lf 117108525670547) (lf 117108525670547)) (lf 12282388627) (lf 1728595) (lf 16577650871)) (node (node (lf 88521223348365) (lf 109964048269376) (lf 88521223348365) (lf 88521223348365)) (lf 7084401006900703232156) (lf 68725987057749) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 98531217821735768159698950) (lf 59930162520101)) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 13758931085) (lf 69826438094895)) (node (node (lf 1252030384766599174) (lf 17046986878) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 34638307680279) (lf 1531274456545771588) (lf 9372081034554964132026)) (node (node (lf 12819062927) (lf 14362894422) (lf 12819062927) (lf 12819062927)) (lf 140200686117047) (lf 123709890928845) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (lf 6715398561535624495238) (lf 44535120453701) (lf 57731273252903)) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 14966972615) (lf 15973843120)) (node (node (lf 14429905047) (lf 139649252048936) (lf 14429905047) (lf 14429905047)) (lf 16711590057) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 1297071879269613584) (lf 125357748158536) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 1441187619047604256) (lf 69825498701915) (lf 3522857))) (node (node (node (lf 22541129293829) (lf 3228003) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331913224) (lf 114362699792520) (lf 1621353597059760200)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 123709085573321) (lf 2056419)) (node (node (lf 12550627475) (lf 105565330604086) (lf 12550627475) (lf 12550627475)) (lf 12550824091) (lf 16846135515) (lf 3227907)) (node (node (lf 123705863938193) (lf 15772336214) (lf 123705863938193) (lf 123705863938193)) (lf 46734412161093) (lf 14967070935) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 7822338331541218279556) (lf 1013431976714698912)) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (lf 11879686309) (lf 7315529805) (lf 15906676909)) (node (node (lf 14295474325) (lf 1597603) (lf 14295474325) (lf 14295474325)) (lf 29140480991253) (lf 6107619411) (lf 8389615707)) (node (node (lf 121508719730829) (lf 125357211287616) (lf 121508719730829) (lf 121508719730829)) (lf 9298023808193998979228) (lf 68725987057693) (lf 3227925))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (lf 30239321546759) (lf 127008023060679) (lf 13134568226422340206660)) (node (node (lf 11745239183) (lf 3277179) (lf 11745239183) (lf 11745239183)) (lf 7449468967) (lf 8707854109071898083468) (lf 16040911055)) (node (node (lf 14429642899) (lf 11274838056) (lf 14429642899) (lf 14429642899)) (lf 1396146124410372118) (lf 12544200348022960848916) (lf 208915598884972)) (node (node (lf 14966841495) (lf 15435874371) (lf 14966841495) (lf 14966841495)) (lf 12819325111) (lf 123709890863261) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (lf 26940786663461) (lf 44535120453641) (lf 13208337187768711561254)) (node (node (lf 7674638256168252833928) (lf 98965710602256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 14966972559) (lf 15839396016)) (node (node (lf 1319061) (lf 13087703092) (lf 1319061) (lf 1319061)) (lf 2039977) (lf 12617996332616565440534) (lf 1720444884831944766)) (node (node (lf 12953329821) (lf 138551887888456) (lf 12953329821) (lf 12953329821)) (lf 12953559217) (lf 69825364451415) (lf 3260715))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11879653513) (lf 876621) (lf 893035)) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (lf 11879653521) (lf 123709085573265) (lf 1859763)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 14967070875) (lf 3318163)) (node (node (lf 123708011454609) (lf 125359358771296) (lf 123708011454609) (lf 123708011454609)) (lf 55530236715013) (lf 17114587351) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 17046683755) (lf 125906229469349) (lf 125906229469349)) (lf 47834058006599) (lf 123709823778976)) (node (node (lf 112709673787525) (lf 3244399) (lf 112709673787525) (lf 112709673787525)) (lf 12684992677) (lf 7315628109) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (lf 1387137825643986964) (lf 14698586323) (lf 8255135803)) (node (node (lf 8117414157133615890572) (lf 16644571200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356211759) (lf 68725718491165) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 118211393151111) (lf 130307497435301)) (node (node (lf 13892968591) (lf 3416479) (lf 13892968591) (lf 13892968591)) (lf 11879702671) (lf 7449747535) (lf 16040714415)) (node (node (lf 12282159239) (lf 117659019165736) (lf 12282159239) (lf 12282159239)) (lf 9076653868811560468630) (lf 120960574963908) (lf 139105067180253)) (node (node (lf 999903581619568782) (lf 2031683) (lf 999903581619568782) (lf 999903581619568782)) (lf 140200551833775) (lf 139103053717661) (lf 3227943))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 12101532526851584983048) (lf 1071983720075411622)) (node (node (lf 1812127763) (lf 116557896908816) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 53331750412361) (lf 811091)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 8254906427) (lf 1108003719927611542) (lf 1148555360443678910)) (node (node (lf 1843361) (lf 126458065109076) (lf 1843361) (lf 1843361)) (lf 581699) (lf 15101321435) (lf 3244337))) (node (node (node (lf 11342520455) (lf 3539301) (lf 11342520455) (lf 11342520455)) (lf 876591) (lf 1695949) (lf 1941739)) (node (node (lf 46732801187861) (lf 16644276252) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 114912724066449) (lf 16712130791)) (node (node (lf 10478164982626875817996) (lf 126456051843126) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139101174472885) (lf 1810525) (lf 3449251)) (node (node (lf 811043) (lf 138553498501216) (lf 811043) (lf 811043)) (lf 97926681079912863791333380) (lf 53332690051153) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (lf 125906229436549) (lf 56629748359175) (lf 15504023779)) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 15906349229) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 7822230220957683957892) (lf 2031651) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685058197) (lf 14698569875) (lf 16980598971)) (node (node (lf 14966595735) (lf 13423370312) (lf 14966595735) (lf 14966595735)) (lf 69823216672815) (lf 123709890977949) (lf 3293467))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360903) (lf 8486430125394151096454) (lf 1062975421309026468)) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452263) (lf 14027448519) (lf 140203773255855)) (node (node (lf 14429642899) (lf 11275165736) (lf 14429642899) (lf 14429642899)) (lf 1499305) (lf 120960574849172) (lf 139105000063164)) (node (node (lf 35736342732817) (lf 17046683715) (lf 35736342732817) (lf 35736342732817)) (lf 1581121) (lf 9298167940976811278492) (lf 3408169))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920688686960707141640) (lf 114362699792580) (lf 57731273498697)) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 53331750395921) (lf 2056439)) (node (node (lf 10537361555) (lf 15772057652) (lf 10537361555) (lf 10537361555)) (lf 12685107355) (lf 6376104027) (lf 9408965512754617893054)) (node (node (lf 10805813393) (lf 139652204838996) (lf 10805813393) (lf 10805813393)) (lf 1630403) (lf 140202833862863) (lf 3473717))) (node (node (node (lf 110510650499205) (lf 3457383) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 1695939) (lf 1941613)) (node (node (lf 10537312403) (lf 12080021539) (lf 10537312403) (lf 10537312403)) (lf 3691405331) (lf 15101206729) (lf 17114783959)) (node (node (lf 121506572230805) (lf 138550679928886) (lf 121506572230805) (lf 121506572230805)) (lf 103915996946589) (lf 68725718605909) (lf 3547567)) (node (node (lf 1859747) (lf 15772450916) (lf 1859747) (lf 1859747)) (lf 112713432342661) (lf 1585320401457348688) (lf 3473729))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 15772467302) (lf 55528894308389) (lf 55528894308389)) (lf 117111747289221) (lf 1585320401323032608)) (node (node (lf 110512261177481) (lf 3342697) (lf 110512261177481) (lf 110512261177481)) (lf 3288702989) (lf 1679437) (lf 13429788191944845393964)) (node (node (lf 117110136283283) (lf 12886237248) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 5839167571) (lf 2040054)) (node (node (lf 121508719763613) (lf 116561118134336) (lf 121508719763613) (lf 121508719763613)) (lf 9298023808194401697964) (lf 53332555767837) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 118211393167559) (lf 59930430971973)) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (lf 4228259887) (lf 15906611405) (lf 13503516619794991923246)) (node (node (lf 1252047976952643590) (lf 98967321215016) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 34638307581975) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 14966546575) (lf 15033172035) (lf 14966546575) (lf 14966546575)) (lf 12953575599) (lf 139103322218709) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 57729259987013) (lf 61029808136231)) (node (node (lf 7674638247921714299016) (lf 3539327) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 16040714439) (lf 130857723101360)) (node (node (lf 118209782145159) (lf 100067638165556) (lf 118209782145159) (lf 118209782145159)) (lf 2039989) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 1297089471455658000) (lf 126457259802696) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 175926222913568) (lf 53332690001999) (lf 3162411))) (node (node (node (lf 40134925950981) (lf 3309923) (lf 40134925950981) (lf 40134925950981)) (lf 11879653543) (lf 114362699776136) (lf 1621353597059760168)) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 14027448521) (lf 2056403)) (node (node (lf 14698111123) (lf 12214362166) (lf 14698111123) (lf 14698111123)) (lf 16845856923) (lf 14832853147) (lf 3252619)) (node (node (lf 12953329809) (lf 16644751446) (lf 12953329809) (lf 12953329809)) (lf 55530505183301) (lf 17114587355) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 2031723) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8412634141899923931268) (lf 123709958095008)) (node (node (lf 42333143965709) (lf 3309933) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 5436448781) (lf 16980484301)) (node (node (lf 12147925125) (lf 13423108168) (lf 12147925125) (lf 12147925125)) (lf 1387137825643986964) (lf 5839151123) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 126456722931776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1564735) (lf 68725718556749) (lf 3293461))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 118210990497927) (lf 13134568226422340206628)) (node (node (lf 13892722831) (lf 3309947) (lf 13892722831) (lf 13892722831)) (lf 7449600047) (lf 1695823) (lf 16040911023)) (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (lf 1396149973036613654) (lf 1531274456545656852) (lf 208915598884956)) (node (node (lf 855771900466610318) (lf 15436636262) (lf 855771900466610318) (lf 855771900466610318)) (lf 140200551866551) (lf 139103322218653) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (lf 22542605918217) (lf 57729796874309) (lf 13208364209916567142438)) (node (node (lf 1204243) (lf 100065222246416) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 16040714383) (lf 1007715)) (node (node (lf 1220745) (lf 109963242962996) (lf 1220745) (lf 1220745)) (lf 1116998272919437480) (lf 1108007568553951430) (lf 1720444884026638398)) (node (node (lf 15100813469) (lf 139651399532616) (lf 15100813469) (lf 15100813469)) (lf 869299194305052832) (lf 69825364418639) (lf 3309867))) (node (node (node (lf 9731907719) (lf 3424613) (lf 9731907719) (lf 9731907719)) (lf 792726454291169416) (lf 745551) (lf 909419)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 12953460881) (lf 14027448465) (lf 1728691)) (node (node (lf 51129505521685) (lf 117659958689846) (lf 51129505521685) (lf 51129505521685)) (lf 103916399665309) (lf 14698569883) (lf 3326211)) (node (node (lf 303139) (lf 126458870415456) (lf 303139) (lf 303139)) (lf 55531042086981) (lf 17114587343) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 16913465468) (lf 125905424130181) (lf 125905424130181)) (lf 56630151028807) (lf 1859683)) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (lf 11611185293) (lf 7315496973) (lf 139104127590573)) (node (node (lf 117108525670533) (lf 15302156388) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 14295916691) (lf 114248139091603012690067514)) (node (node (lf 14966595739) (lf 138551351017536) (lf 14966595739) (lf 14966595739)) (lf 69823350956087) (lf 105181121531399715726917660) (lf 3293463))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 129757741859012)) (node (node (lf 927837190414786694) (lf 3441021) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 6375989319) (lf 140203773452495)) (node (node (lf 14429642887) (lf 123156577386536) (lf 14429642887) (lf 14429642887)) (lf 1499317) (lf 120960574963860) (lf 139105067049149)) (node (node (lf 999903581619536014) (lf 2031811) (lf 999903581619536014) (lf 999903581619536014)) (lf 17114325175) (lf 139103053652125) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (lf 57727649128485) (lf 12101532530700077023240) (lf 1108012517094375590)) (node (node (lf 82814444134824463330082835) (lf 125353990062096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11215841098488869093392) (lf 53331750412305) (lf 811059)) (node (node (lf 1270064574820999186) (lf 125356405981236) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 11585104751532957909018) (lf 1108007568553853078) (lf 1148555360443547838)) (node (node (lf 12953329809) (lf 15772319828) (lf 12953329809) (lf 12953329809)) (lf 680003) (lf 123710025162959) (lf 3375413))) (node (node (node (lf 13490004103) (lf 3359079) (lf 13490004103) (lf 13490004103)) (lf 10994736881380318609442) (lf 1679555) (lf 1958123)) (node (node (lf 46732801122309) (lf 138548935098396) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 15101206733) (lf 16712130775)) (node (node (lf 10478164982626875768844) (lf 12214689846) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557073053) (lf 53332555817045) (lf 3482023)) (node (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (lf 97926681115943859833552900) (lf 53332690051105) (lf 3375425)))) (node (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (lf 6641602578041397330052) (lf 56630687948871) (lf 8634112179769926238370)) (node (node (lf 112710479093893) (lf 3359091) (lf 112710479093893) (lf 112710479093893)) (lf 15906218125) (lf 15906513101) (lf 1957999)) (node (node (lf 1237015) (lf 2031779) (lf 1237015) (lf 1237015)) (lf 12148056213) (lf 8043744303020015894674) (lf 17114816731)) (node (node (lf 10403111055) (lf 14227767363) (lf 10403111055) (lf 10403111055)) (lf 11732696719070832541742) (lf 139103053766869) (lf 3326235))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 8486466154191170060422) (lf 129757741613220)) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (lf 12819226767) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 118209782145171) (lf 15771959336) (lf 118209782145171) (lf 118209782145171)) (lf 2039991) (lf 1761367) (lf 139104999932092)) (node (node (lf 53328528777233) (lf 17047249022) (lf 53328528777233) (lf 53328528777233)) (lf 1441187619047604256) (lf 9298154428528259072156) (lf 3424553))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 936859236700815496) (lf 57731273498665)) (node (node (lf 10403111059) (lf 10940022812) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 53331750363153) (lf 2023651)) (node (node (lf 12550643867) (lf 16644472884) (lf 12550643867) (lf 12550643867)) (lf 12819325107) (lf 104576584825608357357961242) (lf 3162371)) (node (node (lf 12953329821) (lf 123159664394326) (lf 12953329821) (lf 12953329821)) (lf 1728707) (lf 15101321423) (lf 3506485))) (node (node (node (lf 11342520453) (lf 3506535) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 1794255) (lf 68726792429645)) (node (node (lf 12147925139) (lf 12080930868) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 123709085524113) (lf 17114783927)) (node (node (lf 103914386186381) (lf 139650191573046) (lf 103914386186381) (lf 103914386186381)) (lf 139100905971885) (lf 51133398294557) (lf 3383707)) (node (node (lf 1351717) (lf 16644866148) (lf 1351717) (lf 1351717)) (lf 125908377215173) (lf 12986944728738600452128) (lf 3506497))))) (node (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 16644882534) (lf 55528088969221) (lf 55528088969221)) (lf 125907840311429) (lf 123710025212113)) (node (node (lf 13490266249) (lf 3178861) (lf 13490266249) (lf 13490266249)) (lf 7315267629) (lf 5436448837) (lf 16980484325)) (node (node (lf 10537312389) (lf 548899) (lf 10537312389) (lf 10537312389)) (lf 6863008549520194945170) (lf 6107603027) (lf 2056315)) (node (node (lf 103914386137229) (lf 117660629778496) (lf 103914386137229) (lf 103914386137229)) (lf 9298023808194401697948) (lf 68725987057741) (lf 3522835))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 127007486189767) (lf 57731139018789)) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (lf 7449485359) (lf 14832738445) (lf 13503584176538449985582)) (node (node (lf 1237139) (lf 100066832859176) (lf 1237139) (lf 1237139)) (lf 1396149973036711974) (lf 1531274456545771540) (lf 68727732019293)) (node (node (lf 12819030159) (lf 15301640259) (lf 12819030159) (lf 12819030159)) (lf 140200686117039) (lf 123709890928797) (lf 3211553))) (node (node (node (lf 4764917767) (lf 3473751) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 40136939708425) (lf 13208364209916567371846)) (node (node (lf 7674638256168252850316) (lf 85771570872336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 13893165199) (lf 130857723101360)) (node (node (lf 1237141) (lf 105565196386356) (lf 1237141) (lf 1237141)) (lf 1581225) (lf 1540278906820018198) (lf 1720444884832075870)) (node (node (lf 1319069) (lf 13422649416) (lf 1319069) (lf 1319069)) (lf 12953575613) (lf 69825498701911) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 647245) (lf 1621353597059530792)) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 114912858284177) (lf 2056371)) (node (node (lf 14698373275) (lf 13087719478) (lf 14698373275) (lf 14698373275)) (lf 9224227824150620029082) (lf 14967070931) (lf 3260675)) (node (node (lf 15100813457) (lf 138552827412566) (lf 15100813457) (lf 15100813457)) (lf 55531042054213) (lf 140202699579599) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 2031851) (lf 95119098552453) (lf 95119098552453)) (lf 8412670172895966150788) (lf 1013431976714698912)) (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 6241755205) (lf 16980484269)) (node (node (lf 14295408773) (lf 14228414548) (lf 14295408773) (lf 14295408773)) (lf 169328347856932) (lf 6107586579) (lf 8523833435)) (node (node (lf 8117288054694580748428) (lf 12885778496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356244535) (lf 51132995575837) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (lf 56627600613383) (lf 127007083520135) (lf 13134550210374361710628)) (node (node (lf 11745222791) (lf 3375485) (lf 11745222791) (lf 11745222791)) (lf 11879702695) (lf 5436465223) (lf 17114718415)) (node (node (lf 1499287) (lf 109962437656616) (lf 1499287) (lf 1499287)) (lf 11437260579116744491030) (lf 117112149942421) (lf 1711436586065690716)) (node (node (lf 999887088542466190) (lf 876611) (lf 999887088542466190) (lf 999887088542466190)) (lf 17114325179) (lf 139103053717709) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3277149) (lf 13355786375) (lf 13355786375)) (lf 26940786663433) (lf 12101532530700077023300) (lf 1108016365720846534)) (node (node (lf 1543675923) (lf 105562780467216) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 1319049) (lf 116560312827956) (lf 1319049) (lf 1319049)) (lf 1531963) (lf 999917328870719638) (lf 14093884496544365527102)) (node (node (lf 1319057) (lf 123159530176596) (lf 1319057) (lf 1319057)) (lf 1597507) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3457381) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 876635) (lf 876643)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (lf 7084346957107568115856) (lf 123709085556937) (lf 1126035161941164210)) (node (node (lf 10477894764999764770828) (lf 123157516910646) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100906021045) (lf 16846119067) (lf 3350935)) (node (node (lf 319523) (lf 15033262176) (lf 319523) (lf 319523)) (lf 55531042021381) (lf 9371954918371161194702) (lf 3522875)))) (node (node (node (node (lf 873787397950718084) (lf 3408201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 17047683198) (lf 125906229502117) (lf 125906229502117)) (lf 56630687899719) (lf 6913040483)) (node (node (lf 112710479126669) (lf 3309935) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 100344827939109294114897932) (lf 130307497500845)) (node (node (lf 117110136348821) (lf 15436374118) (lf 117110136348821) (lf 117110136348821)) (lf 169328347742228) (lf 14698602707) (lf 17114833147)) (node (node (lf 10805764239) (lf 139650862661696) (lf 10805764239) (lf 10805764239)) (lf 69823350956079) (lf 123709890978005) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 127008023044231) (lf 129757741858980)) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 7449731143) (lf 140203773452463)) (node (node (lf 14429905047) (lf 125355600674856) (lf 14429905047) (lf 14429905047)) (lf 16711606453) (lf 117112082825364) (lf 139104127525053)) (node (node (lf 999903581216882830) (lf 16912449603) (lf 999903581216882830) (lf 999903581216882830)) (lf 17114325167) (lf 9298167940976811344076) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (lf 57727112224777) (lf 12101532530700077006856) (lf 1108016365720617126)) (node (node (lf 10134659219) (lf 126453501706256) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 53331750395977) (lf 679987)) (node (node (lf 1270064576834273307) (lf 126455917625396) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 12819341499) (lf 9076798001593970114710) (lf 1148555359906676926)) (node (node (lf 15100813457) (lf 16644735060) (lf 15100813457) (lf 15100813457)) (lf 811075) (lf 140202833862871) (lf 3391797))) (node (node (node (lf 9731907717) (lf 3408231) (lf 9731907717) (lf 9731907717)) (lf 1433773) (lf 1794253) (lf 1925347)) (node (node (lf 10182836931262867980292) (lf 139648446742556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3557187603) (lf 123709085556881) (lf 16712130743)) (node (node (lf 103914654638235) (lf 15772074038) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472877) (lf 68725987057755) (lf 3514795)) (node (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 117111747322053) (lf 53332689952801) (lf 3408193)))) (node (node (node (node (lf 4630585349) (lf 3539273) (lf 4630585349) (lf 4630585349)) (lf 8412490009117514285188) (lf 56630687883271) (lf 1876069)) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 14832738501) (lf 69826438291535)) (node (node (lf 47832446984211) (lf 16912769148) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 1744981) (lf 17114816699)) (node (node (lf 12819062935) (lf 14228676692) (lf 12819062935) (lf 12819062935)) (lf 12953575611) (lf 121510733455517) (lf 3391773))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 114910844559501) (lf 3408255) (lf 114910844559501) (lf 114910844559501)) (lf 16040583343) (lf 16040730831) (lf 16040960209)) (node (node (lf 12282159239) (lf 16644374568) (lf 12282159239) (lf 12282159239)) (lf 1581237) (lf 47834326425623) (lf 1139548160517701820)) (node (node (lf 53330676293661) (lf 116561655005256) (lf 53330676293661) (lf 53330676293661)) (lf 175926223028272) (lf 1826911) (lf 3457321))) (node (node (node (lf 22541129293831) (lf 3539297) (lf 22541129293831) (lf 22541129293831)) (lf 10920940888539839889416) (lf 936859236700815496) (lf 57731273269289)) (node (node (lf 12013723795) (lf 92369446043676) (lf 12013723795) (lf 12013723795)) (lf 11879702673) (lf 12396576851988690042896) (lf 2023635)) (node (node (lf 14698127515) (lf 138550545711156) (lf 14698127515) (lf 14698127515)) (lf 12819325083) (lf 14967087323) (lf 3187075)) (node (node (lf 15100813469) (lf 125358687682646) (lf 15100813469) (lf 15100813469)) (lf 1859779) (lf 17114603743) (lf 3522869))) (node (node (node (lf 13490004101) (lf 3539303) (lf 13490004101) (lf 13490004101)) (lf 1053944579064430754) (lf 1925327) (lf 68726792429613)) (node (node (lf 14295408787) (lf 12214255651) (lf 14295408787) (lf 14295408787)) (lf 12148170899) (lf 14027399313) (lf 16577781975)) (node (node (lf 121506572230797) (lf 12885450816) (lf 121506572230797) (lf 121506572230797)) (lf 139100905971869) (lf 68725718605853) (lf 3178761)) (node (node (lf 29140078370853) (lf 138553766936676) (lf 29140078370853) (lf 29140078370853)) (lf 117111478853765) (lf 1585320401457348640) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x150a38ac6710e29 0x17142a14a1b882e 0x229442c4a1d883a 0x2886384874a943f) (w 0x632511c5050a89 0x148a512c293052a 0x9fa513c7290d9e 0x1d2a1d0c3a1074e)) (q (w 0x15c26743a78d9e 0xac415a85dd036a 0x28ae459886a9453 0x28b637d85e70a99) (w 0x2054517c8bd1081 0x197c22985491463 0x1b541954a33882e 0x1ddc43d87e90c96))) (q (q (w 0x152442388490eea 0x1dd620b865f045a 0x22c251ac8bd0fc1 0x28e642b8a379166) (w 0x28f62ff8a3b8e52 0x9d41cd8227064d 0x1d943d587c9041a 0xc3ae87630ebe)) (q (w 0x1b843758650947f 0x1b7c37287509483 0x1a1c01b840c9487 0x1c6439c85330a6a) (w 0x1b441944a458a26 0x23043f48a478e96 0x211442487730eee 0x2364169893e9493)))) (q (q (q (w 0x120a525c06d00e6 0x1512526c5dd0ba6 0x1b9429a4a4f8dae 0x1ce2529c73914a3) (w 0xc0c1dc4a558e2e 0x14142934a57860a 0x296e37d855094b3 0x22f445d4a5d8262)) (q (w 0x632530c8af14bf 0x1552531c15b0202 0x10942a7c54f0dbe 0xffc29b4a658baa) (w 0x5a2534c11914cf 0x24a2535c3030602 0x2742536c9930696 0x1ce2537c9d90d0e))) (q (q (w 0xe9413f4a718db6 0x185c3234a73873e 0x29de459879e94eb 0x1c5c39e4a7990ae) (w 0x29f6088853494f7 0x210453fc8bd1069 0x14142a185251503 0x1f6445287a09507)) (q (w 0x2a1e45987f6950b 0xd24536479f8f3e 0x2a2e45488229513 0x29b45448347127d) (w 0x2a3645e885494db 0x2a463018a8f9176 0x1b62549ca810a51 0x24fa44ec77d113a))))) (q (q (q (q (w 0x2a5e1a08a95868a 0x9fa54cc1d302a1 0x1bcc3824a9b876e 0x2a7e45287d8953b) (w 0x2a8643d889b108d 0x18ba551ca350fa9 0x22cc41b4aa58da6 0x1494554c857154f)) (q (w 0x2102292c5050bfa 0x2aae2a18a8d951a 0x1ff442dc85d10b5 0x1f5a557c603155b) (w 0x2ace1de8ab1950e 0x20e255ac42b0aa5 0x14ac3d08ab7914a 0x17642a847a182ea))) (q (q (w 0x2aee36787469573 0x257255ec3f70a65 0x2afe54b89250696 0x1552560c7170e75) (w 0x155637d85eb085a 0x1d2a561c42d0a9d 0x22f43fa4ac5872a 0x2b2627d8462958f)) (q (w 0x1fd2565c78f0245 0x71c0d64acd946a 0x1fe454f8316959f 0x4444754ad1877a) (w 0x1e3c09248eb91c2 0x2b561fb853a95a7 0xc9a56bc1c7035d 0x13ec30947e18fc2)))) (q (q (q (w 0xc36179830c95b3 0x2b6e49881111249 0x2b764ae811113ad 0x1e5256fc6870e81) (w 0x1b9c39d476b8ed6 0x1e8e3bb87a28f2b 0x11c43e688531051 0x10b400b4ae184ea)) (q (w 0x9d43b787ce95c7 0x2b9628885348f9f 0x18ba573c3a70a85 0xdfc39e4ae98daa) (w 0x2bb638d827e95d7 0x54252ec5eb14b9 0x228c3c84aef838e 0x424085894e8f23))) (q (q (w 0x16cc29a48eb91d6 0x118424c846295e3 0x2bd645987d695e7 0x26d648e89b5002d) (w 0x2bde19d834b12f1 0x2be62da868d0e81 0x2bee41e885d0fb9 0x2bfe2948afd8626)) (q (w 0x226c41d4b0185e6 0x18bc2948b0390de 0xeb61d6827e960b 0xf12583cac71175) (w 0x1b5c2954b099562 0x217441e4315862a 0x2b8e1ed8ae29617 0x2622586c6ed0aa5)))))) (q (q (q (q (q (w 0x1d02587c1df03ba 0x173c5614b118cf6 0x2c560ef81509627 0x21d258bc5d90a9d) (w 0x2c6e4348b19917a 0x1b0258ec70f0e95 0x2c6c3254b1f8d0e 0x2c8638c85709637)) (q (w 0x14a2591c5a90c11 0x1f3413a4b258dae 0x74c2ef86108f9b 0x2ca62b2860c964f) (w 0x1af2595c5ad15d5 0x127c2414b2d898a 0x184430984c30abe 0x146c0b08570965f))) (q (q (w 0x2cce17186ca9663 0x5d259ac3a70a89 0x2b341e04b378b16 0x2a7e54f88b49673) (w 0x1cb259dc8a51169 0x2cfe18b8b3d953e 0x1bba5a0c58b0e59 0x16c456a4b438ac6)) (q (w 0x2d1e0418150968b 0x2d2616281b90789 0x1cb41938a35115d 0x253a5a5c709072a) (w 0xd144a24b4d868a 0xe541934b4f867a 0x2d4e3fa83c096a3 0x2d561ca8b39064d)))) (q (q (q (w 0xf045abca871161 0x1f5c45987ba96b3 0x1fe25aec25d16b7 0x17ba5afc7bd114a) (w 0x6b42618b618ad6 0xff431c4b63836a 0x1cb43bd88b896cb 0x2da6278846496cf)) (q (w 0x2cf41874b6b87ee 0xc425b7c58b16db 0x2a2c4484b718dae 0x2dce3528a8b88e2) (w 0x21245734b75872e 0x1fa43b987771182 0xe542e383270fca 0x2116452884495cf))) (q (q (w 0x2de62a18b779182 0x2b9c36886d7158a 0x229440c4ae78b8e 0x11545bdc8591033) (w 0x1d425bfc60316fb 0x22943f24b818e2e 0x1d2c19387e59182 0x2e1615786c89707)) (q (w 0x1f245c3c8a30ec5 0xdf413f4b898006 0x2e3645287bc9717 0x20925c5c36f1715) (w 0x2e1e2388003170e 0x1d6a51dca3b0bf5 0x22c43964b8f8dce 0x28e43964b918ee2))))) (q (q (q (q (w 0xc3a5cac6051727 0x228c4124b9785e6 0x2e6e366862c9733 0x205a5cec5c70a85) (w 0x15c25cfc8371166 0x18d25d0c15f0b42 0xbcc1934ba38d26 0xdc41c0827e974b)) (q (w 0x18ba5d4c193174f 0x2a3c3a54bab840a 0x6bc1af83b8975b 0x1dbc3b64baf836a) (w 0x1dbe17f80e48edb 0x21ac29186d30c55 0x17ea435c771106e 0x28bc4574bb190b6))) (q (q (w 0x2ed642e88489767 0x81412e4bb78fd2 0x2eee457872c9773 0x14142a188410efa) (w 0x2e925dec5830e12 0x3cc2934bbf872a 0x1cb25e1c5851783 0x28e43024bc58e12)) (q (w 0x814330862e978f 0x2f2e55683c09793 0x2aac2ff4bcd8bfe 0x2f3e36b85229557) (w 0x1cb25e8c5050a85 0x2ac41e04b5996b2 0x17fa5eac31117a7 0xa443604bd79726)))) (q (q (q (w 0x2a342ff4bd98d92 0x1b045ec869a97b7 0xabc132824297bb 0x2f7e38f827e84cb) (w 0x2f861e28b570e55 0x1b225f1cbb70655 0x217440e4be58976 0x98422a87c1103b)) (q (w 0x2f9e2f185508f83 0x22d25f4c3e70a45 0x1ca42968beb956e 0x18dc31c867b07c2) (w 0x1cb4367852697db 0x1dcc3bb88b5107a 0xa3bbc7d90fba 0x1f823b1c7650ec6))) (q (q (w 0x20e429347658efa 0x22d436b87738ee6 0x1df63bb872d0622 0x14142938a811739) (w 0x1f8626886c08fb3 0x1b0c364849d0d35 0x2fbe0ae81b09073 0x2fc64a683e712a9)) (q (w 0x1ca25f9c7cf1131 0x287c3de4bf58922 0x1f0e3bd87c28f7b 0x1dec3f54a1f84c2) (w 0x18145bd84508fd7 0x1dee3bd87de97ef 0x18123efcb8904e9 0x13745fb4b8996f6))))))) (q (q (q (q (q (q (w 0x1dde3bb831097ef 0x1f2413a4bf98da2 0x2fee36a83268f93 0x2ff63948beb0a4d) (w 0x11c25ffc6cd0c55 0xdb413f4825904a 0x1b3c3964c0186f6 0x20dc45885231807)) (q (w 0x57c2b84c058ee2 0x302638e85e5180f 0xc4a605c6870c6d 0x30363eb8837164a) (w 0x3032607ca2b0f75 0x2a8c5a84c0d9166 0x206e44d881a9823 0x14a2070c0e1060d))) (q (q (w 0x1b445624307973e 0x305604781929827 0x1d2a60bc3e10a51 0x16042914c198da2) (w 0x1d7c3ae80029837 0x1d7e0ad81b08ebb 0x1efa60eca2f0fa9 0x16142ff47bf9136)) (q (w 0x30865f18546983f 0x2f7a5dec5c71779 0x17943ad4bdf8cf2 0x2f6c5ce4c238e3a) (w 0x1c5c3a94bdb8b8e 0x9960fb8264984b 0x20da613c5051739 0xe445f94a87950e)))) (q (q (q (w 0x1d1c3a582ad0d4a 0x2b1e563884097e7 0x18e2614c2f30655 0x1b5c2a34c2b8812) (w 0x2d9e5b387fe985b 0x30be384839516b1 0x30c6102866104bd 0x64259ccb391749)) (q (w 0x2540634c3382b6 0x30de368872c986b 0x1f5c4588c398622 0xba406347718ee2) (w 0x22c6204853a8faf 0x30ee49985c71285 0x30f628a83030ddd 0x40c61fc15b01c9))) (q (q (w 0x310e1d7875a9883 0x311645b87dd1871 0xf0c623caad0c09 0x217443886309893) (w 0x313603b80c29897 0x642627c8bd0f71 0x4741954c5182be 0x1dde079877698a7)) (q (w 0x15425e9cbd3061d 0xd8c3774c558a22 0x135c2fd4c5786ca 0x316e0478c4c98b3) (w 0xa3462ec35b0709 0x1c7c6214c5f831e 0x310e15c80b48e3f 0xf12630c15b035d))))) (q (q (q (q (w 0x2edc2a34c6385a6 0x9e41c5432f865e 0x2b341964387870e 0xf8429d438b8786) (w 0x319e25d860a98cb 0xf9c3988beb0a45 0x31ae288853698d3 0x21a23bbc5910eed)) (q (w 0x16443be48bd917a 0x31be36a862c98db 0x2fac3964c718626 0x3cc2c88a5918e7) (w 0x1b2424e86c298eb 0x191c366874e98ef 0x151c369864698f3 0x31f62c88a5898f7))) (q (q (w 0x149a63fc0ab0191 0x22944604c818b22 0x321604a81929907 0x21b25cfcb9f08ad) (w 0x2cee395886d9676 0x149a643cc4f1081 0x9fa644ca231502 0x1d521b4c36906ea)) (q (w 0x2a842a34c8b8bbe 0x323e4598876991b 0x2b82648c2950325 0x192a649c69f0d42) (w 0x13ec2324c958da6 0x32665188452992f 0x105c52c8a810a8d 0x1b5c2a54c9b8a0a)))) (q (q (q (w 0x217443e864a993b 0xc52424c8490daa 0xcba18ac0f30b22 0x184a197c5471092) (w 0x18aa424c5a909de 0x320c43c485d9606 0x13442df86109607 0x22ee53f88ba9907)) (q (w 0x29364a5895b1499 0x20da43dc89b10f5 0x185c3258837991e 0x2fc42944a7f8a4e) (w 0x1842647c4410a0a 0x17643084c9f89d2 0x13a42ea86109943 0x32962d586129947))) (q (q (w 0x329e2e7859b0c19 0x196243acc4f10e9 0x312c41e4c4f8822 0x20ec3ed8314907b) (w 0x312e57d852a862b 0x14d2437c89b10dd 0x2ac1614ca9821e 0x32b664a85469957)) (q (w 0x642657c15d06cd 0x1a1c39d4cb182ba 0x18bc45e88409967 0x185c20b83e70a8e) (w 0x42464088f29083 0x13c32a48bd81ce 0x32de0888536996b 0x32da65cc6a90ea1)))))) (q (q (q (q (q (w 0x1db40014cbb8a22 0x32f637c86508edb 0x153a65fc5cf0a9d 0x19c22b4cc18bae) (w 0x331620b832e9987 0x322663c0ab0369 0xecc1d64cc9814e 0xece2c8872c875b)) (q (w 0x296a665c6170c91 0xc1c2294ccd8bae 0x1ffe40087fe860f 0x64a667c5010195) (w 0x185c3254cd18066 0xb4c46c4cd3882e 0x335e5ef875299ab 0x14d243cc8a510f1))) (q (q (w 0xfe431a48a58b4a 0x16fc3064cd98d12 0xddc1b5827e99b7 0x337e0798c8099bb) (w 0x3222670c61b0c9d 0xc429b4c898a0a 0x20f641e852299c7 0x2b22672c7090e91)) (q (w 0x1ac45ef4ac9885e 0x1d52673c7590eaa 0x1b443838329071a 0x11c45cc880499d3) (w 0x2a6c6734b9987e6 0x33ae371863a9537 0xebc3aa4ced8e72 0x1d62677cbdf04fe)))) (q (q (q (w 0x87a3abc7570db6 0x310a3acc033052a 0x7d43ac4c4380a2 0x91e0fb82468eb3) (w 0x1af233cc6790e45 0xf6c21f46bd8cea 0x10ee1ed843a887f 0x10e230ec3df0c39)) (q (w 0xf7428e443987b6 0x103e1ec840e8a3b 0x1032205c3d90815 0x7dc121440d87b2) (w 0x9160fb82448487 0x1a6a21ec3db0879 0x7d410f469b8ce6 0x8760fa821c843f))) (q (q (w 0x88a110c1f50441 0x19d4596422383ea 0x2cb637a87048e47 0x1a12070c36301c1) (w 0x19ac34143638cd6 0x8de0f782368d07 0xfd211ac1ef0469 0xf441f943f587a2)) (q (w 0x108e1e9842287e7 0x1a9a210c3d30841 0xf441f846858cda 0x1a9633686a487e3) (w 0x83230cc66f0c31 0x5042aa420d83da 0x1a9e0ed8c5a8aab 0x2cba62dc65b19a5))))) (q (q (q (q (w 0x3cc6364b2f87b2 0x29162408a4498db 0x28a2649c66d1925 0x7b451f4a298566) (w 0x1da63b48002947f 0xa3b0c7610005 0x1de401440038ece 0x3563c380d48053)) (q (w 0x9d23b3c7c504e9 0x1f2c13a47798f8e 0x1e1e3f6835484eb 0x11c21aac7ef06a9) (w 0x208c23847c59042 0x1f2e41384708f8f 0x11c23f6c82908e1 0x20b424b44719056))) (q (q (w 0x1576426855c892f 0x18623f7c8630c31 0x218430c482190ce 0x186643286189047) (w 0x1b62413c89f0db1 0x22ac38a46d99142 0x1c5645687149053 0x125a3c3c8b30f0d)) (q (w 0x22cc2ae44979166 0x209e45988268abb 0x1e923c2c89b0f09 0x200401447a59002) (w 0x35640080d48053 0x202a1aac80106a9 0x229c3b34801914e 0x1f1645387c48ecf)))) (q (q (q (w 0x1d82405c8a91111 0x22a43bc47619152 0x1f1e45487c68ef3 0x1e2a411c8a91045) (w 0x228c3d6478b9146 0x1ece45187b28f5b 0x203a402c8a31009 0x228c3f7480f9146)) (q (w 0xe44a80028fdf 0x1f2a13ac89504e9 0x214c3c647cb912a 0x1e6e429879a8f1b) (w 0x2042403c853100d 0x214c3b4481190a6 0x1fb642987ec8ed3 0x1eda3cec7f30f39))) (q (q (w 0x1fcc3c147b78fe6 0x11ee23d80168f07 0x5a1eec3dd002d 0xf3c00b43d987b2) (w 0xf6e1ed8016879f 0x5a1efc3df002d 0x120400b447588ea 0x1fce49680168903)) (q (w 0x5a415c9a9002d 0x267c00b482d9336 0x214e4c08016909b 0x5a430c9b9002d) (w 0x268c00b4863937a 0x219e4b3801690cb 0x5a444c9ad002d 0x23a400b48959296)))))))) (q (q (q (q (q (q (q (w 0x5600a8482802f 0x120a44dc90b0905 0x44241400b8016 0x120e48c889a8023) (w 0x38230ec1fb0c39 0x24241e740e183f2 0xf3e0fd83de83f3 0x18621efc1f31041)) (q (w 0x7cc411461983e6 0x7ce0f987ee9043 0x20aa3f7c8f90fe5 0x243441647f3922a) (w 0x20ae487884c9047 0x2182416c90510a5 0x248c431484d923e 0x2186488886490a7))) (q (q (w 0x2222431c90110cd 0x23f444a4865922e 0x5e46e801690cf 0x2102444c4771489) (w 0x81463848418cb6 0x226e1028630912b 0x227e1028ae9061d 0xf72450c0751591)) (q (w 0x14d429d851507fe 0xbd43ef48a38b4a 0xc4410188a785ee 0xff423248a9862e) (w 0x2bd4515889e9157 0x4400a89b4913f 0x1192456ca0f0016 0x26d2459c4fb0802)))) (q (q (q (w 0x195246ec1330252 0x1fac19448e98e02 0x1b02485c8c5120b 0x1cf2486c68909ea) (w 0x43c3f7490f8536 0x1244570491981fe 0x18b4317866b050e 0x143420c8762925b)) (q (w 0x125a4a5c5450a92 0x164c1f2808d09b2 0xf9c4e644978cfa 0x13a430449679402) (w 0xf624cdc5db1303 0x267e29d8a7d0a2a 0x4a609981290fdd 0x1d02099ca491445))) (q (q (w 0x2c2418749a38b66 0x26b61f085389353 0x26e615882bd0181 0x2e1a4dec80307e1) (w 0x115a522c5090a0e 0x2c941884ac99712 0x2bb2574caf5154e 0xa463a0873d0522)) (q (w 0x1f7a3becbf90ef9 0x1d52576c229045e 0xb6c13f4b098e2e 0x170c58e42db85ca) (w 0x34e069815485cb 0x32ba58ec22d1995 0x145c5d04b2585fa 0x3925c3c7190bc6))))) (q (q (q (q (w 0xbfc5c4c5190276 0x11c25d0c10102b6 0x2a3c2ff4bf98aea 0x15d42e182e518e3) (w 0x33c617d832899a7 0x17fa679c5750a45 0x1bec5844cf58b86 0x33e62b98b1099ef)) (q (w 0x2a9c52f83a70a4d 0x33ee2ff885710aa 0x1cf267ec5e11159 0x15e467a4cff8e36) (w 0x3406116864a99eb 0x16cc681c1170a69 0x341e252873c9a0b 0x22b2684c4251459))) (q (q (w 0x2b0439e84a50b3a 0x16bc55e4d0b8e2e 0x17a42f188ac9a1b 0x1c0c0a185511a1f) (w 0x20b2688c5111a1a 0x344e0058011002a 0x32a68ac22b0655 0x332268bc08f00f6)) (q (w 0xea41e64cc980e2 0x29c04a80c09a33 0x34760a08ac29a37 0x21543f58a5f148d) (w 0x1cac5084a4790be 0x103268fc66b0ce2 0x64c29c84a3006a 0x19c43944d21822e)))) (q (q (q (w 0x34962f4854e9a47 0x1d6a693c70d0e59 0x33244da4d298df6 0x16c44564cc99a2e) (w 0x4ec0a089b49a57 0xa9415387489a5b 0xf541e885229a5f 0x34ce1da8cf69a63)) (q (w 0x34d63e2888706c5 0x34de33582870916 0xa1c69ac66b1a69 0x1f463b387d09a73) (w 0x137c417c7c5105d 0x34f61cc83269a77 0x34f269fc28706c5 0xec46554d3d85f2))) (q (q (w 0x35061da8b089957 0x192a6a1c66f0c59 0x19ac6914d458daa 0x351e35486c49a47) (w 0x192a6a4c1d51a31 0xa8c6654d4b808e 0x1146a54d4d854e 0x353e012862e9a97)) (q (w 0xc9a3e9c7630fa5 0x1aa43644d51871a 0x355630b862a9aa7 0x137a6abc4d31049) (w 0x18c2234c46d08d2 0xcca6acc48f0926 0x1cf26adc7030286 0x34e26aec31f0dce)))))) (q (q (q (q (q (w 0x1f3c4474d5f8926 0x1d1a6b0c66b1a7e 0x1d2a6b1c6710cda 0x18aa6b2c3910e22) (w 0x1aa43ab4d678926 0x35ae30b8d4a9ad3 0x1d1a6b6c67b0e71 0x35be2e486030966)) (q (w 0x340a6a1c66b1a85 0x2ffc3954d038a22 0x35c6269845497ff 0x97a6b9c03907b1) (w 0x443f94d758046 0x1cc26bbc00b002a 0x1aa43ad4d79850e 0x35ce0fa8d729af7))) (q (q (w 0x21aa4c8c9911a25 0x1a92689c4870916 0x1b8418f4d7d9126 0x360638887489aff) (w 0x360e29b849f0b75 0x2b026c2c6af1701 0x36261be8d878d1e 0x362e05684ed018d)) (q (w 0x13b43558431099d 0xf6a6c6c5e9015a 0xb9c1e64d8f802a 0x36461d481cb19ce) (w 0x364e3f6888d0d05 0x1f326cac8990d49 0x19426cbc2c7059a 0x21826ccc6ad047a)))) (q (q (q (w 0x278c00a800b0022 0x278e5bd845690c3 0x297c3a54d9b8c06 0x7246644d9d8fea) (w 0xe763f8839c9993 0x1fc61e18b5f04c1 0x1d6a5afcc711589 0x5142a94c718dc6)) (q (w 0x11720a2c703085a 0x12c45684f107ee 0x34242a685530bc2 0x367e21685110df6) (w 0xf025becb7d0c09 0x89412f4d9d9b3a 0x35945704da18666 0x368e28385229acb))) (q (q (w 0x36961e18b070e99 0x369e2da85a11159 0x1d326d4c71b0e7d 0x343c2a74dab9606) (w 0x304c1944dad9a5a 0x982609ca3514be 0xe8466b4daf90ea 0x97a66bc2e705ba)) (q (w 0x185c116862f181e 0x36c644b86a4981f 0xf326d9c7191159 0x192a0eac2ed03aa) (w 0x185c32e8b1d096e 0x1aa463b4db5845a 0x3126dbc6a919ae 0x9fa0cbc0cb032e))))) (q (q (q (q (w 0x1c6c32a864f0576 0x1d0439e868f0dc6 0x36ee35588ac9b73 0x118a6dec38d074d) (w 0x13c44564dbf8856 0x127c2064dc189ca 0x4146e1c5350a6e 0x7240614dc5800e)) (q (w 0x11f405684ed0b76 0x372638d873a9b8f 0x33dc5c082bf19dd 0x1a3c39d4cf79b12) (w 0x2f5a6e5c27f1716 0x446b94dcd8e12 0x3746005840c9b9f 0x374e29a8537093e))) (q (q (w 0x339a6eac7eb10fd 0x162c5ac4dd7876e 0x17242e187ec96b3 0x33ce2838cf29bb3) (w 0x20d26edc7650f71 0x23143a64ddd913a 0x378655685fe9bbf 0x192a6f1c5eb1375)) (q (w 0x197430b822d1b5e 0x3796262875a9b5f 0x17fa6f3c5830bfd 0xb7413f4de98b16) (w 0x160c4bd4deb85ce 0x278e4f185fa9bdb 0x363e212842d1b1d 0x37be3fa8a350651)))) (q (q (q (w 0x1192534c51114d1 0x57c0c64df187f6 0x10942f4854c9be7 0x193c15d82429beb) (w 0x13fc2314df78caa 0x19dc30e4df980e2 0x118c018845a9bf7 0x37fe207845a9bfb)) (q (w 0x149a700c7bd04c1 0x38162ff8e039552 0x1172683cd071581 0x1ee03d83fb09e6) (w 0xf72703caa71835 0x1c243a34e098a32 0x9fc1d787529c17 0x383617482df17be))) (q (q (w 0x64a707c6af17b9 0x16bc52a4e11812e 0x2ac0634e138d1a 0xedc3a94e1585be) (w 0x29c0604e178d62 0x383670686c89c33 0x180a70dc6f10e09 0x3876269844f096a)) (q (w 0x18aa70fcd4d0785 0x2672710c3e50cfa 0x12842064e239a62 0x389e20884509c4b) (w 0x1a0c1f988071119 0x21c458585229c53 0x19f41f68a269c57 0xb52716ca37154e))))))) (q (q (q (q (q (q (w 0x8c419347d18fa2 0x8cc1954e2f8726 0x38ce208844e9c63 0x31a71ac8910d09) (w 0x153271bc0c90056 0x4ec3f94e398bc2 0x38f6354864e9c77 0x180a71fc4c50875)) (q (w 0xac0514e4189ba 0x307a015c0c70192 0x138c3084c1f837e 0xaf405a4e438bba) (w 0x174c05ac1b1035e 0x1bf46124e4588fa 0x49c09687ee9c8f 0x392e2d2853a9c93))) (q (q (w 0x1832726c6870e71 0x2c2c2954e4f8ae6 0x335a729c8711ca3 0x10ea66bc6f90d52) (w 0x4c455c4e55809e 0x32d60268cb49caf 0x1b2a72cc6890c79 0x28e43004e5b8d12)) (q (w 0x17fc54685449473 0x397609b8550951b 0x397e3848b91117d 0x1d02730c58b1442) (w 0x1b3c5eb4e638d1e 0x399e05581ac9ccb 0x1fba734c07507b9 0x39ae093812d00ee)))) (q (q (q (w 0x39b65eb86cf1519 0xfce3ae880307e5 0x32a401cbc70e61 0x1a5439f4bc7812a) (w 0x39c628985389cdf 0x286a739cb190c99 0x85c31b4c95992a 0xf9c41e4e758d16)) (q (w 0x286c5408be8907b 0x39e630d86369cef 0x17ec366844d0c95 0x301443d88550e5a) (w 0x210c4238a2f146e 0x105c2c185051436 0x39ee30d8634889b 0x1cfa73ec5110aa5))) (q (q (w 0x105c2a44e7f8d0e 0xde42d98a7a9d03 0x2eb65d685fe9d07 0x2c12742c6f11611) (w 0x2c6463d4e8787ce 0x205422a4c7b945e 0x3a2e2d287409d13 0x14a2746c4fb0d95)) (q (w 0xa340604e8f90ba 0x3a4e1f3852c9d23 0x66e0cd81a1031d 0x18426bccd790789) (w 0xbcc1884e9589f6 0x3a660f4860c9d2f 0x183a74dc5831a61 0x29242a54e9d89a2))))) (q (q (q (q (w 0x3a8606c81f89d3f 0x3a8e2e383951491 0xd241a2815f0705 0x1cf439c829b06b6) (w 0x26722b7c56f0aca 0x239c0fc87771952 0x2524179815f02ca 0x26dc2b2856d068a)) (q (w 0x18322b7c9650ade 0x171c60f4ea583a6 0x34c62c88d30983f 0x1d5a753cafb0621) (w 0xb040da4ea98d62 0x43c7504eab8eae 0x3ab65178b9c9d43 0x14ea757c4fb0c11))) (q (q (w 0x183a758c11507fe 0x1fc4594eb38a02 0x15be2b789b29167 0x2ea26bdc6f91af5) (w 0x26c4484808f0156 0x3ad6213864e9753 0x6d275bc6f90d6a 0x1be465c4eb98166)) (q (w 0x2b427c800a9973 0x1dc04780c10196 0xb144d882d311a2 0x10246e84ebb838e) (w 0x3afe2888a5c9d7b 0xf54179889d1775 0x17546334ec187ae 0x3b16274860a9d87)))) (q (q (q (w 0x3b1e35785db0ead 0x3b2600a800b03f1 0x26c424d8ecb89d2 0x312e62583109d9b) (w 0x3b3e30884c10369 0x2b22768c0f30621 0x1bfc2a94ac989ba 0x3b5614b821c9da7)) (q (w 0x2ad276bc15b11cd 0xf4c6804ab58dfe 0x13d47654ed987ae 0x3b6e20485389d97) (w 0x3ae276ec3fd0a6d 0x13ec6fe4eb98bba 0x17b43ab4edf8856 0x16cc39f4ee18d5e))) (q (q (w 0x37fe6fe8dfe9dc7 0x1c5c772c3770e75 0x4540fc4ee78d2a 0x24144254ee981b2) (w 0x3bae2b98a7a920b 0x33bc68385ed0015 0x5a413c827d06b6 0x1c5c37889b11212)) (q (w 0x177424e8ebc9a0f 0x183430988a31c96 0xd6c0b481cd1dd2 0x32a4372873d0e72) (w 0x7e44d889090b4a 0x3af644f88429147 0x252449585470cc2 0x5441a2834b023a)))))) (q (q (q (q (q (w 0x3bb61e883d507a6 0xc44d38999038e 0x14ec4d0840907fe 0x3bbe08785b315ca) (w 0x2f24778c34b1255 0x25241e087f71456 0x35cc4d38999063e 0xf5c1e8840907fe)) (q (w 0x3a7a779c1f9021e 0x3a7e1ea83d3023a 0x14442b98bdb1341 0xe5477985370a76) (w 0x341c0df835b1376 0x43c77788e702d2 0xf541e988a3134a 0x2a1c1e048a383f2))) (q (q (w 0xf54079852b150f 0xd144a44eef87a2 0xe54777ceef1de7 0x341c2c281bf1376) (w 0x148a683c97f11ce 0xe541e883d5150e 0x26842e38e9e950f 0x41c03b81510262)) (q (w 0x2a1c0dc81c111a2 0x2a1e683897f072a 0x2a1c74fce1b1375 0xf54383889c950f) (w 0x23c4684ef587ae 0x3bde0dc81c10326 0xe541e18ebb1de1 0x1c5c77a89bb0fea)))) (q (q (q (w 0xbcc2b78ef70e7a 0x7e44b289b3020e 0x3bd638b8e169d77 0xe546138ac70781) (w 0x1874349800a958f 0x1bbc61286b70d76 0x1bc438b83b70e72 0x268428e8ac71376)) (q (w 0x26744d883d3165a 0x4740a8461d8ae6 0xe541df87f51826 0x26ec3788c24958f) (w 0x30416282b5158e 0x234403b8ba91372 0x5dc30e81c10bea 0x41c75d8ba702fa))) (q (q (w 0x2a1c2b983451292 0x7e44d889091a0e 0x26cc4bf88a3133a 0x2a0bbc9650ade) (w 0x3a9430985dd093a 0x177427a800a8c3b 0x7342d68ea50c26 0x228e4d8835b02d2)) (q (w 0x16b43a081cd0c39 0x184230ec8a31362 0x2c0e985dd1d9a 0x5a41b2873d0b52) (w 0x5dc4d288a30c3a 0x5de0fc856f1362 0x26cc0bb834501c1 0x18420bbc9b30692))))) (q (q (q (q (w 0x1dec439436589d6 0x228e21285528c3b 0x2a1e2a884c30aa5 0x2a1a563c6f50aa1) (w 0x5437a80dd01c6 0x129439d4ba99362 0x26ea5d4cba90e7a 0x239c56081bf17b6)) (q (w 0x16a42da84a5134a 0x1cf41ea83d30ae6 0x341e0e78b469827 0xf541e98bdb1d3d) (w 0x3b360df8ed69d77 0xd9275dc5731d76 0x6e40dd88d10bba 0xc4454281709def))) (q (q (w 0xd144a482f301e6 0x1694473899d1dee 0x15cc75d89a50b5a 0x304c00a873d02a6) (w 0xd244bf8ba91342 0x1f541884a859362 0x3cc609c89d1753 0x3aee1eb83d505e6)) (q (w 0x22944ce4ef79de6 0x3640718ed71dee 0x3bde27c86ca9daf 0x26842a885bf1b39) (w 0x2de43a54ef9872a 0x26947668ef90b8e 0xf541e983951dae 0x3b5e4dd80dd01c6)))) (q (q (q (w 0x3be64ce85af15c9 0x3b5c77dc34912fd 0x2a1436d87070e2e 0x3b5e3ff83c4950b) (w 0x3b341ea83d317b5 0x229429a89a50ae6 0x14aa77ec0e301b2 0x1f7439c8b0b0ae6)) (q (w 0x3cc75d83110e0e 0xf441ea8efd133a 0x3aee1a2894905e6 0xf441ea80f31895) (w 0xa6c75d8e9e9897 0x56c47383450706 0x3bba75dc97f06b6 0x26941ca8ecd0b0a))) (q (q (w 0x15444738ab91bc6 0x3be406e80e30dea 0x154c261801502b6 0x3aec4d086f50aa2) (w 0x3644d8834912fe 0x5dc54280dd01c6 0x3664d9856f12ca 0x5de29a849f0a6d)) (q (w 0x2342542cd830a69 0x1fc03b899917ee 0x2ae61e883d300ba 0x1d540d0819502a1) (w 0x3b0438489bb1572 0x25241a4897f037e 0xf740b4835f068a 0x2a1436f86e501c6))))))))) (q (q (q (q (q (q (q (q (w 0x2424473858b1d42 0x23420cac9a5136e 0x234603b8ab90382 0x26ec0d0819f0ea9) (w 0xd144a48ec10e12 0x26dc46881c702a2 0x26cc0fc8ee901b2 0x67e4b286e50dbe)) (q (w 0xc44d38eed1331 0x15cc29d840907fe 0xd244bf81c7033e 0x7e477485111342) (w 0x1874187419f9366 0x252417982051792 0x26641a583451256 0x14dc20483ff134e))) (q (q (w 0x25941eb83d1033e 0x26940fc8ee91366 0x15bc4d980d9032a 0x25940ca815b12ca) (w 0x65606c89b30ade 0x296a0cfc65f1db1 0xd0c49541a18bce 0x155c21889ab033e)) (q (w 0x227417989490bd2 0xf5474d88351632 0x26ec38486f507ae 0x228c4cc41a18342) (w 0x1d5a0d0c6f50342 0x4c40d048a38d5e 0x6544ce89a512ca 0x6864d980d9136e)))) (q (q (q (w 0x290a468cdef0781 0x3bca55cc5e70d5e 0x20d45fbc89d05e6 0x2ae44dd87091d36) (w 0x25941eb83d50342 0x6544ce89a51366 0x6864d080d9136e 0xf5c1ea870917ed)) (q (w 0x296a55cc835136e 0x9f46774bf781c6 0x26c4484816904f2 0x86470b827e9b07) (w 0x1a2431a863d0dc6 0x8664d88909080e 0x2a6e4d889091535 0x266449584f11665))) (q (q (w 0x31da599c65b0cba 0x191c495869d05c6 0x2ccc1eb83d31db2 0x269c54d8b338d22) (w 0x57454e89ab0432 0x20d458c86f51b06 0x26744db89a51d36 0x26c45fb81f90016)) (q (w 0x26ac59989a697ef 0x2a6c37a8a9d0432 0x5746c142198dea 0x3740fc800b0432) (w 0x26c455c89bb17ee 0x20d458c89a10dea 0x26744db89a51d36 0x37455c8de281bb))))) (q (q (q (q (w 0x26dc4ce89a51d36 0xb4c1e140dd9342 0x25940d080dc83f3 0x3640ca89b30ade) (w 0x6860cf8ef081bb 0x20d45178c271d3d 0x26cc1e989b71d36 0x6544ce80d9134a)) (q (w 0x26c476540dd81ba 0x2b1210ccb27032b 0x230c77d89a78e12 0x17644d08543176a) (w 0x2a6e1ea83d30b7e 0x3b042b981950c11 0x26dc38483451292 0x2ae410c89ba9573))) (q (q (w 0x2a6c2ef89ba8433 0x15bc4b289b70432 0x36606e80d91366 0x268206ec2f3104d) (w 0x14ea10cc7050dea 0x1dec189456f8b46 0x2ae60a08ccc9537 0x2cce2a680570aa1)) (q (w 0x2fde0a084330a9d 0x360e37a85111665 0x102a6f1c2eb04d9 0x5042ab4def95f2) (w 0x3a7e02a85529d37 0x1832750c4f50c25 0xc6431b4ebb83be 0x42766c73b1d97)))) (q (q (q (w 0x184c2b584bd09ea 0x2c640d04ed98c1a 0x68628f8e23106a 0xd7c0e9812d0369) (w 0x440b485dd0162 0x6844ce85a30b4e 0x344d885730aca 0x74c76c41a1934a)) (q (w 0x26ac4d281a11362 0x118c59784648343 0x26c427d807503a6 0x26940d0899901b2) (w 0x3664b280d9153a 0x2b9a0d0c56b1651 0xd2c4958ae7845a 0x1bc44dd834912fe))) (q (q (w 0x26844bfc3d30e0a 0x2a744d58965165a 0x171c4d340d981b2 0x2bc60858af09343) (w 0x159429a4b298a22 0x10bc2304e238ada 0x1b6c3728b329db3 0x34762ec8d1c9dd3)) (q (w 0x46a776c4f50c15 0x182a08dc151067e 0xfe422e4eef89de 0x175c74a4ef189de) (w 0x36606c89b29df3 0x184a0cac0110329 0x14640724efb83a6 0x3bf609580fd05fe)))))) (q (q (q (q (q (w 0x2c4e5328b130021 0x14d277fc5d70c11 0x447644f018a2a 0x37263438dc89d93) (w 0x65627489b10329 0x1b1a4d8c9b11d91 0x3bc45894ec98562 0x2c4e03a8135085a)) (q (w 0x18e2778c5151db9 0x17743054f038c36 0x47402e81509e0b 0x3c2675385289e0f) (w 0x17744d8c5d31361 0x3b063848ec09e17 0x127429986e50e71 0x74c3084f0d8932))) (q (q (w 0x3c460f486109e1f 0x239c77982f31895 0x15cc2d185ab133a 0x3bce4d989651df6) (w 0x26ea77dc3950651 0x169470d89b71d82 0x312c4ce4ec18ae6 0x26cc0ef88e71d82)) (q (w 0x25944a482f30ae6 0x3c2c3048611068a 0x2cca625c9b31de6 0x1c144d94ec18a2e) (w 0x21dc5538d309de7 0x239c27d8999033e 0x26ac2cb859b133a 0x1b6c36f86f30ae2)))) (q (q (q (w 0x312c4d980d912ca 0x67e62581951de6 0x6524ccc5990329 0x1b7c4cc80d90ae2) (w 0x67c4db8ef30db6 0x12f44d8419f9896 0x67e625819f1333 0x25244d8c70918d9)) (q (w 0xd0c4db899d11ce 0x15c42cc85970b36 0x24ac62580d9032a 0x26ec36f86db033e) (w 0x26644d98ef30de2 0x20643fc40d99896 0x312c27a80d8832b 0x67e3f58dde81b3))) (q (q (w 0x1d321a1c5191569 0x1bcc4d548e79522 0x26944b2870512fe 0x1c5c65940d981b2) (w 0x36606c821892cb 0x86627c80970195 0x32ca4bfc37f15bd 0x1b224ccc71706fe)) (q (w 0x12fc361499d89ca 0x241c3e849ab8d96 0x3644d947d1935e 0x241e0fe863c81b3) (w 0xf024d7c6b30d85 0x1d40a849bb837e 0x312e21d854c9523 0x2f9a636c11115c9))))) (q (q (q (q (w 0x145c2a84be78a2e 0x18e476a86349a63 0x3bc276ac6e91bbf 0x16fc74e4ef181fe) (w 0x3bce38183329d3b 0x26ca785c7171c99 0x35b2789c0d9067a 0x209a78ac62b0ae6)) (q (w 0x16942994f178616 0xe3416283be9e33 0x3c763818c549e37 0x1b126a0c6fd1a81) (w 0x176c6c24f1f8932 0x3c8614a821c9b0b 0xcca0b0c16101c9 0xd9a791c6fd076a))) (q (q (w 0x2e3c7914f2582c6 0x192c32382250d3a 0x37f4250840e971f 0x13a47074f2788b6) (w 0x544154e0f88e6 0x27564ea80110016 0x3004592c3af1649 0xba416f827f17be)) (q (w 0x154421b8e089e53 0x63a704c6ff0a9e 0x1f7a795c5ab012e 0x38bc195838f019e) (w 0x17d45c147df864e 0xe543848b551696 0x3cbe20e8c269e5b 0x2e9c35682d90d85)))) (q (q (q (w 0x13c21f4f318e82 0x3cce22d8465098a 0x3cd601b8531081d 0x114a79bc6f90c9d) (w 0x3ce662d8417049a 0x3cee35486f90cad 0x3cf61cc839b15c1 0x28f62c187091479)) (q (w 0xa4c79fc0390439 0x3d0e31b8f418c6a 0x1a1c56f87390dc6 0x9fc5d38da89e8b) (w 0x3b407a876c9e8f 0x3d2e2c18c049e93 0x41628a81050edd 0x427a6c35f02d1))) (q (q (w 0x391a7a7c4e309de 0xd5c13f4e47875a 0x1cf439c829b1ea3 0x229e45383109ea7) (w 0x38e637d85171c71 0x6ba7aac12d15dd 0x1c245a04f579e9a 0x3d6609b854e9683)) (q (w 0x83255ec5a31579 0x1da43d681211a2a 0x1cc27adc7cd0f92 0x28dc57a830f0512) (w 0x3d7e25784209ebb 0x7b60f681f1061d 0x10320f8c5051081 0x162c5eb48419e3e))))))) (q (q (q (q (q (q (w 0x3236646864a9e3f 0x60e06481830189 0x3227b0c1370aa5 0x15127b1c50103ce) (w 0x1a345604abb9576 0x3d9e1a2891a9ecb 0x39e27b4c5a518d9 0x2f8c2a24f6b8d0e)) (q (w 0x3db637c8c2497c7 0x36ac3244f6f8d52 0x3dc63f287489b57 0x19227b9c4a10815) (w 0x171c3a34f759632 0x160c52c4f778e12 0x3dee26e86049ef3 0x246a545ca8b0d09))) (q (q (w 0x2bd40f64f7d8692 0x26720f6cf6711f6 0x386c48d499d8d5e 0x23ec4818bbf1242) (w 0x7b43f188ff1ece 0x246a0f6cf7d03de 0xc3a0f6c1ed067a 0x39fc20741ef8ef6)) (q (w 0x15cc0c980350946 0x23ee28f83e10a46 0x23fe3f18af5061d 0x16b439e4903977e) (w 0x248637285389237 0x542632c0e718c9 0x12f43094e7f810e 0x3df638788269ecf)))) (q (q (q (w 0x35bc25786cf1739 0x3e0657d85269eff 0x2d267468b490c25 0x3e0e38488b90e59) (w 0xd0a7c2c41108c1 0x12fc35e43438256 0x102a7c3c6c30d96 0xde46594f898072)) (q (w 0x79c28086109f17 0x3e3e1bc8af89f1b 0x3840af86790ddd 0xf5c30c40e198ae) (w 0x7ce1eb81f28c33 0x20821efc3d707bd 0x127c79a467987ae 0x2b1e2888ac69043))) (q (q (w 0x3c3262bc2ed1a91 0x78c7954d498936 0x22262ce88889e1b 0x383a716c58d1c59) (w 0x4444cf447f88fe 0x2d660df8b58933f 0x303a6dbc6f91b6d 0x11cc6e34c0f8cba)) (q (w 0x194c36e86569b8f 0x195e32e8b1c8ca7 0x36da58ec5151b89 0x1224689447988f2) (w 0x33de37d8cf69a27 0x36de49f808511b1 0x29147a48bf90a45 0x114c26b84d300c2))))) (q (q (q (q (w 0x2fe60f680f5089e 0x37162ba858108e1 0x25fa5d5c6171755 0x546e7497f8b5a) (w 0x45c5288aea9b9f 0x3c5c2944e0f8b66 0x3cd617981ee9e57 0x35341568ddb04b9)) (q (w 0x353632b822d0cba 0x946a580cf0ed1 0x28d4189862f0656 0x1eec3dc8af51456) (w 0x185c19080d905e6 0x7b4116865d040a 0x1c2c28486d89bb7 0x124469f876907e2))) (q (q (w 0x18b4496801f088e 0x10c79a88730c5e 0x221c6ed825f04ba 0x3643e68767100e) (w 0x19743258db50642 0xbcc6a68617045a 0x7b432b866d040a 0x1c4c28786d8900f)) (q (w 0xfc452286d88a1f 0x209469a88050e1a 0x26f21f8c1ed0922 0x143c36c875d0a0e) (w 0xa1c40383f10e26 0x18bc31684470922 0xc8406c8f3510e6 0x97432b866d1b6a)))) (q (q (q (w 0x1974325825f0086 0xfc60f68617045a 0x2272223c8930d09 0x47c191876d07be) (w 0x15145108419082e 0x3645178a5f0a86 0xfa45dd81ed0642 0x148a191c50507ce)) (q (w 0xc8e282832318e6 0x148a287c20b0625 0x14141f389bd973e 0xfce0f683f2973f) (w 0x15cc2938afb062d 0x16b44724bbb8e72 0x20de41b8c5a98e7 0x206c4378f390c5d))) (q (q (w 0x2fa441a883b1632 0x1d026a6c6170a0a 0x127c7c44db58942 0x14a47a48dc49bb7) (w 0x18ba79ac1ed17d2 0x32027c8c3130c3a 0x1b4436b872d17d6 0xb543e887d29903)) (q (w 0x2fec32442d583da 0x1f4e20b86468fa3 0x27ec6bb4bfb8c2e 0x1a3c1be87409aef) (w 0x16642d48d769f27 0xa6c7a98ce69f2b 0x35dc2e88b810d62 0x3e5453d87390d1a)))))) (q (q (q (q (q (w 0x1c5c48a89fb1b0a 0x3e5e2eb8f8c9f2b 0x5a27ccc4170a8d 0x3e6e0da81b7038e) (w 0x3e7608f82fb0655 0x2a9c2c68bf50a45 0x1e2407b4f9f946e 0x1d6a07bc1ed0eba)) (q (w 0xbcc7964fa18d6e 0x3d9e7b3860c9e5b 0x3e8e08f812101ed 0x3e9627a85ab0c1d) (w 0x64415e82991ea1 0xaf60d88ad7031e 0xca419380450249 0x12c027854e824b))) (q (q (w 0x3e9e40984209ea3 0x7b42e585cd15c1 0x13dc275800a9f53 0x3eae374853889ef) (w 0x122630184890bfd 0x324a5f9c1ed17e5 0x7b44544c9383da 0x2bb60f68aec9153)) (q (w 0x1d72496c1ed1259 0x7b4001475d83da 0x1d860f687608007 0x1db2522c1ed1489) (w 0x7b43b1476d83da 0x1da60f687688ec7 0x1f3a3e6c1ed0f99 0x7b43e447cf83da)))) (q (q (q (w 0x1d9e0f687668f93 0x9d23bcc1ed0ef1 0x7b44a5427583da 0x35960f68d649297) (w 0x365a570c1ed15c1 0x7b46b04d9783da 0x1f7e0f687de9ac3 0x229a79ec1ed1e79)) (q (w 0x7b47a448a783da 0x7b60f68f5a9e93 0x3d6e07d81071369 0x3eb63b487b50469) (w 0x2b827d7c7690f99 0x24ca7d8cd3b05a2 0x1b127d9c9df040a 0x1dfa7dac2970516))) (q (q (w 0x1da43d74fb78eba 0x1bc45c04fb9841a 0x33ee2e38cfa9f77 0x3ef62e085751c09) (w 0x3a1a7dfc5c70e99 0x1bcc5054e878c2e 0x13c43604fc18de2 0x1db42384fc38d1a)) (q (w 0x33c02384af1f8b 0x288c2fd802507da 0x216c29385230a86 0x23044618aa7108a) (w 0x3f1e2e38505117e 0xf147e4c38f1b2d 0x104c2274fcb8782 0x6fc6f44fcd89a6))))) (q (q (q (q (w 0xcac36a86489bd3 0x3f463f58fcf9632 0x1a841cd8f711749 0x4f42a84f718462) (w 0x1b2a09ec5190e06 0x127c6da4fd38d0e 0x1d0438c85b89b6b 0x8141894fd58e76)) (q (w 0x3f660f486129faf 0x3f6e63a86d10eed 0x3f7614e829b0325 0x3f7e071856d02d1) (w 0x3f8609a8f5102a1 0x153a78ec1371e39 0x3ee27f1ce090876 0x3ee618783110046))) (q (q (w 0xe0a565c7611595 0xe727f2c27704fa 0x33c07b427584ea 0x17142e08824873b) (w 0x16440798c389fcf 0x3f1261cca3715ea 0x43c29d4fe987c6 0x1bac1b34feb87fe)) (q (w 0x3fbe1128c4e9fdb 0x18da7f8c2430cb1 0x98a7f9c6351f12 0x1643274ff5840a) (w 0x203c2104ff78ca2 0x10dc74d480f904a 0x1c242e383229d37 0x3fe61168ba48647)))) (q (q (q (w 0x3fee08f81211f89 0x8143dd8af5172d 0x3ffe5508a1a9ffb 0x972800c3e71a99) (w 0x7ac30950039ffa 0x98c5ad830e83d7 0x1d4a5adc20505e6 0x1db47d350058df2)) (q (w 0x36563e78d949f4f 0x18d2803c1fd0c6d 0x9ec804c6371e7e 0x151213dc6770ce6) (w 0x16f43064677823e 0x15c0298baea017 0x403e54e8a0ea01b 0x3dc2be858f1049))) (q (q (w 0x306419350118ec6 0xe4c570501394be 0x297c1d38a1aa02b 0x40663fa9017945e) (w 0x283a80dcab1077d 0x814801501d8696 0x256a801c65d045a 0xb144fd9003068a)) (q (w 0x24f649e900f140a 0x9ee49e834504f5 0x407413d833d12ed 0x24f627f86c084f7) (w 0x2b4a4adc3e71755 0x9ec50749778ec2 0x27ee20b8c9484f7 0x32b2502cfb700d1)))))))) (q (q (q (q (q (q (q (w 0xc9a507c41f0242 0x1fac58c8ad39a8a 0x32b6098854e992b 0x35162a98e5502a1) (w 0x9127dbc0ed1595 0x3a7a133c04d04ce 0x2c644fd4e9f80b2 0x197c6a649fb945e)) (q (w 0x2ee443a8ccaa01f 0x19cc33a86c290eb 0x15dc649427b84f6 0x19d60fe83168ce7) (w 0x21e450d86d30fa5 0x171c7bb88c1108a 0x40762e385fa9997 0xf1280fc5050a45))) (q (q (w 0xbc41934de19bc2 0x2924527890aa043 0x29265f58be89217 0x81418750238e52) (w 0x409e58383bea04b 0x14a2814c0530875 0xbd4187502b87ce 0x40be17c8326a05b)) (q (w 0x40c62e4869f0e8d 0x368e1f3857b1b45 0x105c28585cb0a85 0x40d63b38886a067) (w 0x365a81bcaed0c95 0xb3413150398ed2 0x20bc270503b8402 0xc0c09c8c4089c3)))) (q (q (q (w 0xfbc317482f8a2a 0xe446c04c41840e 0x40f62c687289b03 0x40fe3e4822b0ec5) (w 0x1caa820c50d0ec5 0x160430250438e1a 0x411e1c683c0a08b 0x41261cb83910f99)) (q (w 0x14ea825c5051f3d 0x1b47aa504d8062 0x41463668648a09f 0x642829c22d13f5) (w 0x4843b150558ae6 0x41661c787c8a0af 0x92e1df824b1749 0x1922507c233141d))) (q (q (w 0x1e4a82dc2a9055a 0xd8a092c1250006 0x1e4e31587631116 0x2a9282ec303187d) (w 0x417e5f48aa587ce 0x6ba0fcc1c103f1 0x3d43b1506180a6 0x419610087cca0c7)) (q (w 0x148a833c5df1a81 0x382a6b3c3ed1ace 0x41a62e68543096e 0x213e3e5884f0b29) (w 0x32426380a7087d 0x11b42ca506b88be 0x41be7af8542a0db 0x1d5a759c5df1d65))))) (q (q (q (q (w 0x41c635485df076a 0x8da839c67f0e55 0x41d612f82630546 0x41de2cd85ab1321) (w 0x1d2283cc04904bd 0x5740d6507b872a 0x41fe15483bea0fb 0x1652840c205062d)) (q (w 0xdd4673446f88de 0x412c2384d919b22 0x420e2e585cd0e12 0x36c2842c209062d) (w 0x74c56c48119022 0x1adc1db8c249b63 0xbe43e64c258df2 0x20943c88122a10f))) (q (q (w 0xfa42098fc4a113 0x42361208654a117 0x98a6bac01b1ae9 0x1f22847c01b0046) (w 0x7fc18b50918592 0x3c4c07a8fb6a127 0x12dc38784709f6f 0x98a84ac74d0e96)) (q (w 0x3c4c5655097850e 0xbcc0ff8a3ea133 0x29c02d4a3f840a 0x1aa430d8f36a137) (w 0x105c3f68618a13b 0x77c56c509f8826 0x11ae235846ea143 0x2092237c6fd0665)))) (q (q (q (w 0x4242851c58d0af6 0x16b44775091859e 0x1a1c31e50a593d6 0x31ce6398988a14f) (w 0x4262836c46720d9 0x1c4c44e50a9819e 0x123c1f947138f92 0x18ea855c5270a52)) (q (w 0x124439850ad8e6e 0x42c616f82c2a15f 0xd4e19383531139 0x1ca2859c2010f91) (w 0xea47b750b58da2 0x11bc0288244a16f 0x1d5c37386b10d52 0x33b285cc6fd0eaa))) (q (q (w 0x422a33ac6870cea 0x6d2845c3e30832 0x42e609783b52172 0x41e285dc5ad2141) (w 0xfc12f50798086 0x41e683c8547008a 0x2c22790c0331e41 0x19321d1c6fd0746)) (q (w 0x42f61168ff90e8a 0x27b2802c6a92009 0x42fe39e88f10b5a 0x16566ac855b0b29) (w 0x1cc46acc4910d05 0x186c3548650a183 0x18422950c38df2 0x8b432650c58832)))))) (q (q (q (q (q (w 0x43263718634a18f 0xe82678c11f19e1 0x9ec13f43a184f6 0x2cbe13d8b2e84ff) (w 0x20e2539c27b14e5 0x9ec5d3483984f6 0x300613d8c00974f 0x2f721b4c27b06d1)) (q (w 0x9ec1d64bdd84f6 0x337613d8cdc875b 0x33ba5c5c27b1715 0x9ec0054cef84f6) (w 0xa4613d82908017 0x4216dc27b05b5 0x9ec00a401184f6 0x33de13d8cf6802b))) (q (q (w 0x372a6dcc27b1b71 0x9ec6e94dcb84f6 0x374613d8dd09ba7 0x38326f5c27b1bd5) (w 0x9ec66b4e0d84f6 0x363e13d8d8e99af 0x3d4a589c27b1625 0x9ec7234f5384f6)) (q (w 0x3cc613d8f309c8f 0x3d3a794c27b1e51 0x9ec7a34f4f84f6 0x13de13d84f69e8f) (w 0x373a15ec27b0579 0xbe444e427b84f6 0x93c69e90909b9f 0x93e7898763140a)))) (q (q (q (w 0x373a1a9c2f906a5 0xb1412e4a058e1a 0x2c4334d3d83fa 0x42461c987cc9b9f) (w 0x432e005801510c5 0x8f416f86ad1955 0x433e00a884ca19b 0x13bc2718f4f0016)) (q (w 0x41963b490649e9f 0x2c00a801110c9 0x434e5538be8a1a3 0x435625a84b1089d) (w 0x325a86bca811f31 0x446e750d9810e 0xfc22a4dcf802a 0x2c00a87eea1b7))) (q (q (w 0x437e70b8ceea1bb 0x2e2c754c3b71d51 0x438e30b862ca1c3 0x6d2872c3b704fd) (w 0x439e09680b11eae 0xc3a874c08f0075 0x4486750eb8da2 0xa0c1df50cf8016)) (q (w 0x1cb2876c30f1f72 0x1ac45c550eba1d6 0x43c620c8546a1df 0x3aaa879c6170c5d) (w 0xedc3ab4eab876e 0x43de8708cb2a1eb 0x3e1608e8f850a8d 0x3e8637c83b71f41))))) (q (q (q (q (w 0x7ec3ad83b7174d 0x43c287cc7170dba 0x74c47650f18242 0x73c46350fb838e) (w 0x2e9c3a048c7838e 0x43fe0e388dea1fb 0x302870d0e114f5 0x6745d3910185ae)) (q (w 0x440e047818f0326 0x29ea882c0ab0181 0xb8c13f5107974e 0xb8e13682d985b2) (w 0x254884c15d04fd 0x442e5d381930322 0x23923d5c7ab0419 0x9fa886c1e903be))) (q (q (w 0x2e2a887c3b10756 0x3f0c39d86cb056a 0x2b3a888c68d09e2 0x4400b51138156) (w 0x2e9a00bc00b002a 0x25c065819305ae 0x103c835511589e6 0x56c15e4d179a2e)) (q (w 0x445e104830ea0d7 0x177c2d68eab220d 0x437600890dca20f 0x8d2865c0112195) (w 0xaa67ce8cf10552 0x41aa88cc38d0369 0xaac11a506b824e 0x3fa61f48fe8a237)))) (q (q (q (w 0x1a92835c01320d5 0x185c6b3511d855a 0xc3a88fca2b154e 0x2fbc13f42898512) (w 0x34bc1df5121a21e 0x3d43b190a29a5f 0x448e294852301da 0x449620b8c990a85)) (q (w 0x39fa893c4e50d79 0x446c3a6512983be 0x37ac1e6511b974a 0x44b608e8f22a257) (w 0x44be7cc8aa118b5 0x117a898caa11f31 0x123c427513387c2 0x307c2c28e02909f))) (q (q (w 0x20dc6474e038a0a 0x4b44da4c8f92aa 0x1ab43285135824e 0x44e62cd88aca26f) (w 0x18443068fa509d2 0x9fc5ef8b24a277 0x44ee2ef913a964b 0x44ca7bdc1c11ef5)) (q (w 0x1404309513d8822 0x45062ee88aca27f 0x26d2722c1651c89 0x450e07e810d21ce) (w 0x42528a2c5e51159 0x1db45538a2b1ace 0x1d2c07888570d9a 0x334c2e38fc717b6))))))) (q (q (q (q (q (q (w 0x14141ca8e03183e 0x288a6b3c1bf0b0a 0x23ca8a3c5c71d46 0x2bae2b9858515d6) (w 0x435e28290d717d1 0x346a8a4c8431f31 0xac40da4d1b80de 0x152e517854aa297)) (q (w 0x1cb28a6c12710c5 0x160c1914a499492 0x11c4507876c8647 0x8c7d1514f943a) (w 0x454e09387f2a2a3 0x40428aac7631fcd 0x114c5f490d50036 0x28bc40e8b0b17a2))) (q (q (w 0x47c090886910e2 0x105c74381f10c5e 0x3a1e1f385050c2e 0x1942715ce2b0c5d) (w 0x2a845fd50118d3a 0x113c34e87e0a1ab 0x3e9a3f0c41717f6 0x1f8c19451578092)) (q (w 0x18dc01b8f72a2b3 0x8cc19740378c72 0x4845464f73883e 0x161407581bf1ace) (w 0x346a8adc5c70a0a 0x2c648a74d1b85c2 0x2174291514f945e 0x3c5678a852290bb)))) (q (q (q (w 0x1d22830c05720c1 0x57c456515d8556 0x2fa454090f0a2bf 0x22dc3944a818a0a) (w 0x148c42e8b0b0d9a 0x22b28b0c67d07da 0x36dc6f151639812 0x281a6f1c24911b2)) (q (w 0x7c29451658ca6 0x43c420c8c98a2cf 0x45a670d89609933 0x45ae5c082bf1ea5) (w 0x3a1637887171d0a 0x33ba8b6c5ad1d75 0x2e9c6c34cef9bae 0x45be77a8ba69baf))) (q (q (w 0x31e28b8c249157d 0x211c5da887b1186 0x10742e6869f0a86 0x1f8433d885c98f3) (w 0x20d458c83e70c2e 0x14145f4883b1036 0x38ce2688e328fc3 0x281a8b9cb0b17d1)) (q (w 0x45de2df91759972 0x18f289cc5ab2271 0x22b28bcc68907f2 0x288a8bdc5d10bb6) (w 0x20d451790d722ee 0x45128bbc50517d2 0xebc16c51458bda 0x45fe2af85b8a2fb))))) (q (q (q (q (w 0x373a8c0c2b7226d 0x3caa8c1c5990b52 0x3e640f88843154e 0x7c630b83e70a0a) (w 0x209c294830b0c5d 0x448a185caa71456 0x17345538bb521e2 0xca409987e30fd2)) (q (w 0x2c02795c2f3072a 0x1d8c7a491858416 0x15ec2c690a308e2 0x269c5bb8bd0a30f) (w 0x461c8c4c5cd0826 0x3caa8c3c11f0242 0x14148c34f2b8a0a 0xe5c697518787ce))) (q (q (w 0xf840738f089a5f 0x43640ef8e7f05e6 0x10442a1518b95ee 0x463e34e8652a31b) (w 0x2ed44128f9903e5 0xf8c2e685cb104e 0x3cac09987e30fd2 0x1c2417985050652)) (q (w 0x10647e24f2b872a 0x349c1c981eca323 0x28dc7ae8329061e 0x212c42187eb0ef6) (w 0x1dec876519385e6 0x15ec7f451958ffe 0x20fc45c9123178a 0x48408f9189232a)))) (q (q (q (w 0xbcc28283951e56 0x18645078f489e57 0x21ec5da87ed0622 0x2bd484188272096) (w 0x1f9c3f485cd0b96 0xe5419481330fc6 0x186617985050e12 0x39c079912911e5)) (q (w 0x448e36e8638a107 0x11c2894c12d2299 0x1c2c7a488171f9a 0xf9c5248a811e96) (w 0x2a06282858322c2 0x3d2c18786290e61 0xbcc2c18af5146e 0x288c0249154a29b))) (q (q (w 0x1f8c421832b0a8e 0x1df407680f5229a 0x474097897905e6 0x45362c189b30a0a) (w 0x455a26fc1c109bd 0x151c511832b096a 0x105c5be44b58a0a 0x236450381c109ba)) (q (w 0x17413480812186 0x9a64f881c702a2 0x171c5e28bb31445 0x12d28cbc58322af) (w 0x3edc3b944b585e6 0x2ef45e28047116a 0x1caa3b9c5830a0a 0x28dc413830f0c46)))))) (q (q (q (q (q (w 0x461c524519995ea 0x181455683c4a30f 0x1dce3b99196a337 0x380a86ad0d51435) (w 0x141473b519781e6 0x32640208c209cef 0x28c451140418832 0x1d8c6e28fe71f9a)) (q (w 0x160407680f51e92 0x3f341c790149933 0x8243f5881b0652 0x14a4580883f1076) (w 0x1042c085751932 0x10628282f307ce 0x2f0c57dcafb1da1 0x46544624c9985e6))) (q (q (w 0x4676263845ca02b 0x1f8a81ad0350d05 0x141430c83292332 0x18661ca82f30e12) (w 0x1c2428291871e55 0x3cac8c589c89e57 0x1ddc4798619023a 0x141419d897905e6)) (q (w 0x45c450a89b30492 0x2bec66f461993e2 0x285a66fc2f315f7 0x23cc0ef86192276) (w 0x28544c9897919be 0xcec4f8850522e2 0x2fbe1d78bee8c33 0x57c795c4e91159)))) (q (q (q (w 0x44ee48e82bd0c1e 0x42728c3c1df1f4a 0x3e642a38a070822 0x3b454089fd2326) (w 0x64191877d142e 0x474097913512f2 0x160c8b889b30a0a 0x285c1918772a317)) (q (w 0x2a0413489fc8ee7 0x32643be88f301ce 0x26cc282833b12f2 0x462c2c185f122e2) (w 0x4532134d1710ee6 0x160c8b8850522c2 0x464c2008f848ee7 0x64043877313fa))) (q (q (w 0x1df407689b3226a 0x141408e812f12f2 0x272450a91710b06 0x2f1453089a08ee7) (w 0x23cc0738aee94c3 0xcec4bc8c990efa 0x28542c191710a0a 0x1dce3b989c9010e)) (q (w 0x1dca540d06f0bf5 0x28544c9861904d2 0x186627a88ac84d3 0x184c3068f670ba6) (w 0x2bbe1248a6c8ee7 0x2aa42fd4f858776 0x3e141344aa98a4e 0x3e1627886ca84d3))))) (q (q (q (q (w 0x117a134c34b04d1 0x2bd4768506f8822 0x45862ef8ebaa29b 0x3f128c5c15f031d) (w 0x114a8c9c41f083a 0x45343f1401d803a 0x148c6e09132a29b 0x14a2899c5730b42)) (q (w 0x2a9c18990ab004e 0x3d2418850ab95ea 0x1f2c414838f1ee6 0x2bd488f882708e2) (w 0xbcc13487250a0a 0xbcc8ac861722e2 0x2bd41885159a2e2 0x45c48cfc2f32333))) (q (q (w 0x468e05680c8a343 0x8d28c7d18f140d 0x15d484551a58726 0x46161f79184a34f) (w 0x3ab28d4cf490eda 0x1d3488d88350c8a 0x46ae2828fc70a46 0x231415187ff077d)) (q (w 0x371463c911b1f5a 0x9242828bbf2356 0x1d843d88f49072a 0x3b407a91470242) (w 0x160484a51aba2e2 0x2ed44628523184e 0x1f8c3f487eb154e 0x22ec67951ad8a0a)))) (q (q (q (w 0xe548d691ab05ca 0x45c48a381211e92 0x446c5db8b9c99e7 0x11c47e38c79212a) (w 0x2ede8b882490a0a 0x1c4a482c9051445 0x445c54086170462 0x1dec5178857064e)) (q (w 0x20fc41a8aa70fd6 0x191488d423185e6 0x28bc52f8c270e9a 0x21543f58bbf0e27) (w 0x1ec43894a8190be 0x82c3f58761177e 0x14a4580883f106a 0x47c09083950a0a))) (q (q (w 0x7046f1511ba28e 0xa8c1898da503fa 0x1c4c7d687d50d46 0xbcc1248bbf044a) (w 0x26cc3b087b1072a 0xa8c8cf87e28547 0xe54282847118f2 0x446c1f7876d07da)) (q (w 0x26cc090824922e2 0x149a151d147023e 0xa8c2ba82318462 0xfbc3b687631026) (w 0x45c412485052236 0x4841ca84411366 0x149a151d147023e 0x23ca351c529109e)))))))))) (q (q (q (q (q (q (w 0x9a48b880f322da 0x213e4f885bf0e27 0x74c5858e4f0a4d 0x45b44798ed10fba) (w 0x213c19d897905e6 0x16fc13491710a0a 0x16a4456484f93e2 0x12fc4564de38b32)) (q (w 0x390c2cc88ac9c9f 0x45b64e488490c1a 0x1c5c4d9804122ed 0x171c50b8d4112f2) (w 0x1068b885bf04d2 0x45de119841f1841 0x37147a491aba2ea 0xbcc38b89b30a0a))) (q (q (w 0x3eba8d7cd4112f2 0x12d4507838f0726 0x28bc58c8329222e 0x20fc41a87eb0ef6) (w 0xbcc4d991af0a46 0x14141348d4112f2 0x12d68b880f501da 0xfb47f391ab0ec5)) (q (w 0x3b407a8041096a 0xbcc38b85c51366 0x171c50b8d4112f2 0x14148b885bf04d2) (w 0xbcc2828f088083 0x9a42df8d4112f2 0x12d68b885c7142e 0x1c540ab80d50db1)))) (q (q (q (w 0x45648bb838f0ec6 0x9a439285050c2e 0x1e648ba917105e6 0xfbc7f387ed0f96) (w 0x326402084b507da 0x17042e289b30a0a 0x285c6a089790e2e 0x45c42df82690b8e)) (q (w 0x29d471786848083 0x285c65c8a0701ab 0x20fc41a87eb1632 0x371423883ed0a46) (w 0x46a417989b31132 0x1042a08121023e 0x1c5c6a0897915de 0x171c2e285c1142e))) (q (q (w 0x45c428285bf109e 0x3bea020c9b304d2 0xcec4bc415785e6 0x288c42587eb02ae) (w 0x1c4c4f844b5942e 0x12d625a91708db3 0x27c402086d90bbe 0xf9c86c89c88db3)) (q (w 0x2a9c294871387c2 0x1b642828a231086 0x272236cc04113e2 0x29b238ac9f11092) (w 0x210a36cc2490db2 0x31e45e884711efa 0x3cc45038617082e 0x174c45684850d1a))))) (q (q (q (q (w 0x4847a48f67230e 0xcec4bc82f3072a 0x24744d98505142e 0x9a42d680e70082) (w 0x272407988f303be 0x27c436c811d2106 0x24748834799a2e2 0x29b23e5c1df023a)) (q (w 0x3cc47987cb0f32 0x27c413491710492 0x174c45646d98db2 0x1c4c78447999c86) (w 0x141419d897905e6 0x1b6636c89f122e2 0x16642d48d851159 0x1f2e83389f08e27))) (q (q (w 0x1d04427c68f04fd 0x45dc7b78a06941f 0x141407680f50ed2 0x1f3418882f31366) (w 0xe3c1c9877b222e 0x288c482884b071a 0x12d419d897905e6 0x924536826922e2)) (q (w 0x11a45d844b58082 0x334c17281c11186 0xf9c1f68521176e 0x3d24419839519e6) (w 0x3b407a87690f6a 0x16d488a4469a2e2 0x2bdc09084689067 0x2722234ca171366)))) (q (q (q (w 0x2bdc88d83e70546 0x285c4d991710492 0xd8c31542a388d2 0x453c3ea8869222e) (w 0x4512234c2f30c2e 0x32e4354862b9f86 0x148423449058e2e 0x1c9428285810aea)) (q (w 0x45c407a80ed04d2 0x29d61c7909088d3 0x32e43548c772289 0x1741359125140e) (w 0x14144e483e702a2 0x8941a782e284d7 0x1fac71787df0f9a 0x38ac41f81fd0412))) (q (q (w 0x3b43b482f30a46 0xb8a5d8c61701ea 0x18b4112834f03fa 0x209c1b187df1052) (w 0x212c42191170fd6 0x453c50e87d510d2 0x223c00182f308e2 0x21ec06a40038c2e)) (q (w 0x2f4442588470fd6 0x15646e0845f0822 0xf841f6800308da 0x241450384691762) (w 0x223c44c826b010e 0x2bdc17981211e92 0x24744d987250a0a 0xa8c38b8743023a)))))) (q (q (q (q (q (w 0x3d407680e704d2 0x3cc47981c722e2 0xf9c7844003a2e2 0xc42135c50501ab) (w 0x3a9c29342e38ef6 0x46844218a1d1b8a 0x9ac4e48905140e 0x48408f91850eda)) (q (w 0x45c42828af705e6 0xc15189b304d2 0x10436c84b514da 0x13d46d940038492) (w 0x45b2020cf671c9a 0xb62151c9f103a6 0x10472686cb0e36 0x1e62020c91d0d0e))) (q (q (w 0x74c4e482a30e2a 0x3e0476842a393e2 0x15cc2d688f301e6 0xbcc0e98041069f) (w 0x27f48b8850515ee 0x11a64f882690006 0x1d5c36f86bb22c5 0x1a4c5d383b70eaa)) (q (w 0x1c5c48e87390e7a 0x32cc87c8c0a896b 0x44d410a87170d5e 0x9fc34a8ac08db3) (w 0x1b647558bef174e 0x12d42da85a1115a 0x25e464c88f3038e 0x16fc2e38a171a82)))) (q (q (q (w 0x247413491710a0a 0x1a56234800313fa 0x393438390151589 0x9a4124839505e6) (w 0x1a5400189fd1366 0x45c48a3811f0242 0x26ba34acaf708d2 0xdc61b88ba705b2)) (q (w 0xdc46e482d91355 0x16d42d088ad0d0e 0x2474134869505b3 0x3264479800313fa) (w 0x14148b8846915ee 0x1ce4349914486e3 0xb6616c8717096a 0x32644798371142e))) (q (q (w 0x9a48b8850515ee 0x11a400189fd123a 0x9fa001c24914da 0xccc3758301226e) (w 0x285a134c701221e 0xdc62df85c71a82 0x240489481072205 0x1db41ef44698102)) (q (w 0x3c2460983e907ce 0x37141188470896b 0x1db43b183ed101a 0x14148c2911b0ec2) (w 0x47c09083950b8e 0x3f1c84a4231a28e 0x2a9c5158f148d27 0x3e640f888430e0e))))) (q (q (q (q (w 0x7c630b83e70a0a 0x28ac18587071e29 0x2e9c39e430b954e 0x16fc34e8b808d2b) (w 0x210c43b8bd117f6 0x141430b83e70616 0xc2a36cc4170de2 0x302a185c61707ce)) (q (w 0x2c641f8471583ea 0x3e443ea83ef0f33 0x81430b8ffd0626 0x80c51f480d85e6) (w 0xfc46ea824e9053 0x8148018ffd04be 0x45da4d5c22d05e6 0x42f42a149af8242))) (q (q (w 0x28fe51a8a2f1632 0x2ec610283e715fd 0x2e7248dc3791235 0x1f543878a2f2116) (w 0x14141888f09096a 0x149c8d38528896b 0x1f745178b0b173a 0x12d25dbc5050faa)) (q (w 0x12d6179811f0242 0x12d451182e31095 0x149a171c5c705e6 0x2c2c5e144b595fa) (w 0x3a9a6d9c7dd19e7 0x1ef41314ea785e6 0x1d0433d889a8f7b 0x308278ac5730a42)))) (q (q (q (w 0x319a798c22b0832 0x20a41874c678986 0x1fac3bd8ff90732 0x2c2c8b34f7d85e6) (w 0x97412f87dd049e 0x3fe41cc88290626 0x3c4c85587e30f76 0x93e406822d05e6)) (q (w 0x3af61f38ebd1445 0x10e27d7ca9d1319 0x13345d74fc780a6 0x30fa35cc6b90992) (w 0x1c144168ed50dc2 0xf840a8807500fe 0x260c4d585231316 0x212c7978a1b1b8a))) (q (w 0x4747be81c7107e 0x8b418485c717c6 0x3cc4728f4901ce 0x24a44d78f1301ea) (w 0x3b56076850505e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9150346227178059522133),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(14,99135754459968184181366789),(20,130868728892618215167950853),(21,515044718053547161499015979150),(27,8449626715836416032917),(32,76473708707133879729070240),(61,923348437818286213),(90,67102983767830900373586054),(105,1270064574820999191),(106,30528513261097222461079572),(108,1491011),(110,15385134050509878386741),(112,5152356035464600899818151333830811),(123,19949194611137382822494212),(130,959366236768223379),(141,524944913231458390017005650052),(146,6287759922768338584462920419164164),(148,824251100920053800),(153,38386863152510234679238678),(158,122060220588179),(162,968389382095954055),(171,11437553318590417379350),(176,66196437058138960729112723),(187,117112082899092),(193,62870636581021727692275848),(202,2695489),(203,7674638251220450508936),(205,8228238735114278961292),(207,1400689310483333182),(208,123709756276891),(234,106115624304785),(245,1013430876397641873),(246,28317776298909169624835092882556359134184931999748),(247,238047824592932),(248,5131707152385610465595325896106006),(249,218259904036963),(252,11806353092076256960529),(262,10773348923201055662084),(268,7563957791726800871560),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(280,95042366040471625126349946863617632911843812228530196),(282,10847144907794660253702),(283,10847144912193109417990),(289,819750800968704134),(290,1035923583082487942),(291,1035927981128999046),(293,792375319292019492695744782373),(295,11601851327384144210032241584910342064550059327494),(306,100067437764742),(307,1035925232752582793),(308,8523220015354763034774),(309,30528587061584316181397524),(314,38085074311363111413989420),(317,981897982156251301),(319,102266259734690),(324,1387168612171005997),(328,9335043396581027332258),(337,139104864698440),(340,767611684168205080125381959686),(350,549711874340253388804092772500),(362,1176501089039917271056484411686916),(364,77078356169952519932625053),(365,869296994543485073),(369,172881056735826855812074874944612574076948),(370,1720444883154198590),(387,257517220870620737397615394824),(389,8458391233818496763374942565244981),(390,1387138925356941332),(394,128150748948012475185659933),(401,38388006895679902000422967),(407,2109625640725028670359478737354774),(417,127008023060627),(423,626472621581248701529483288626),(425,124833028297934009629335590),(426,15975429841075831193626),(433,1639378441399271468),(434,1013431975841890449),(436,869298643609600157),(440,9335169494616445280343),(451,1135012671898681500),(453,19647332212727234408218646),(462,19949194611138482535448580),(464,1148524020670759074),(465,1148557008100139191),(467,1720444882952806462),(470,1148522920622260386),(473,1711436586065502237),(487,124804368744580),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,224307217989731),(504,59488956659663841706005026728650768388),(505,247610980104290664207699984388),(506,11953940565911115702276),(517,954875284611965060),(518,1026932878649892996),(519,1026937276964839556),(528,12027736546106405347334),(529,12027736550504854511622),(540,963883583378350214),(541,1035941177416278150),(542,1035945575462789254),(543,1035945575865442438),(547,1783494729120989230),(550,309516143240291881925116239910),(564,5131994378353518697204413644283958),(565,12839492380485957165084),(567,9408695262138332397718),(568,15053020595190753755202),(570,923326993851793540),(572,1148544912331382946),(573,932334193106534532),(575,1148556458747240655),(576,986377388634980484),(577,119860593524899),(580,1585320401457225760),(587,126035128835749417312296977),(602,27808430166953311500271636),(623,831925025839625061987854589985),(624,262472305868950137102397882384),(635,1013429776952729733),(647,11363649242107861958661),(654,981902380739747986),(658,1967626492090101650069814245589012),(677,15237433991083321770006),(679,122060220711062),(682,140202162593927),(686,126035018123768025208995866),(695,1013427027905642644),(714,59157704398011392666285937046048768028),(780,1117016417277452494),(782,2924853),(789,9408979024653011640521),(809,130857387475110),(811,13208364209366676987945),(825,21104030009139818081447655068085469228),(826,93096623194273017586163732),(827,12617996332616565317651),(828,216060880781411),(833,1639370194458083372),(834,1648386740299874350),(841,305313447883199595760145497407112100508407763021873214),(842,9335178522161833066653),(845,1135037413527748780),(849,462804624196584106184806590227570263031828),(850,1648378493358686254),(851,936835043887792261),(860,628945781798023266483953729686),(862,1144045712428351662),(876,42374274431799492757339656540310282293),(905,9408979024653548527837),(906,139103590695075),(911,1148553160883421371),(913,1144045712428294318),(939,140203706269886),(940,125355601207437),(942,1751936540138848260),(943,8191210140627708854419),(944,1769950938648330244),(945,1787965337157812228),(946,1860020734655873062),(947,1751958533056086060),(948,1823994134176776196),(949,3318039),(950,1842008532686258180),(951,7748447747163028619411),(952,1878069770264682516),(953,136354543141024),(954,31133308234815862091358230),(955,562996686222671901),(956,1769972931565568044),(957,3547445),(958,563000536660877332),(961,3350793),(962,3481873),(963,15385134030717125541914),(965,3252501),(966,3318037),(968,3252503),(969,3969701442674456415904330652360672586038820868),(970,139104060145843),(972,68627399130685138332218700268078137348),(973,3318043),(974,3350811),(975,2629917),(976,227806659927749071908561387532),(977,3514653),(978,3547421),(981,14315123785353289572356),(982,3252517),(985,3252519),(987,3350823),(990,13023869716791220797448),(991,3481897),(992,257515709381291302889053274120),(993,3547433),(994,14352044320389790793794),(995,14499618272979467206722),(996,1783483730447679532),(997,1148557009844887648),(998,1819512527466643500),(999,1842030525603495980),(1000,886458763938104537795170590758),(1001,108202919607636519910301769),(1003,7674624745369370738828),(1004,38386973855493776128655380),(1007,3456759802610970310560007358970267057571020804),(1008,31435871794173688448458825),(1010,3137847),(1013,3547447),(1014,14942340130748496445506),(1015,756685010740740136),(1016,257511175503540295367743766536),(1017,1026900988382969956),(1023,3547457),(1024,3187015),(1025,4612172460519632535584),(1026,3252549),(1027,886396201694690895436865437737),(1029,3219821),(1030,257522661737839312978049310740),(1031,2150187984958800258232302042628102),(1032,1472738107891236910),(1036,3449161),(1037,3481929),(1038,3514697),(1040,125359158239381),(1041,900800198816596040),(1042,14610298737421724516418),(1043,1878068121400131634),(1044,421971238626495623837783361260723659489286),(1045,954843394345042004),(1046,864771401797632064),(1047,117110270566547),(1049,42040993758369691959087138203828887688),(1051,12581143384562709635110),(1052,1135037963283333292),(1054,267426484283608800526548410404),(1056,71939794157203906228519044),(1058,3449175),(1060,1139534414541824160),(1062,1134987379439861884),(1063,1139541010336301218),(1065,1143994578694602878),(1069,3514721),(1070,267426484283635825972804730948),(1072,981902380337037398),(1073,819735405523927094),(1074,1035908187637710950),(1075,810728206269186100),(1077,126034501659974905484714052),(1078,3121509),(1079,3481957),(1082,272378244514577812723161440294),(1084,3449191),(1085,3481959),(1092,139102919499976),(1098,881506399244266231986032812052),(1101,107598382910851808959569961),(1102,1860053722890649650),(1103,15385052987364913618985),(1104,127008694149255),(1105,140202632405182),(1106,1139534415078768788),(1107,6247244621162274576897000062631940),(1108,6247244621162274576897001472032774),(1109,1031441426616492168),(1110,136354073264332),(1112,1031445275242299525),(1113,125909182521477),(1117,3137877),(1118,102767845067537494347259986),(1123,10804756496),(1128,2398355982999064150038),(1134,136351724003460),(1139,38387453493361538668937248),(1140,1040455772025577638),(1141,81919253839900),(1149,56497321889518214647031650629672673362),(1151,170977615298596),(1153,38385793097221178457899044),(1154,1148557009845280969),(1155,129757741613093),(1157,115759333124481663594061846),(1158,130857253478605),(1159,1139548160584810669),(1164,959359089606967336),(1165,1139548159779283101),(1168,1130524467044843668),(1174,484579372508127609298420768501293839138852),(1182,130857723043985),(1189,983027757818548728225922727940),(1197,881444743842984925567394422825),(1202,140204712960188),(1203,9371972920119111884869),(1211,3173137230899041058820),(1215,1139536614907093149),(1216,123709958095055),(1224,981897982156210240),(1228,1148557008569802909),(1229,140202833838287),(1230,140201625723056),(1231,8117526758669507674244),(1232,115457101809195093984813111),(1233,1139540462392541341),(1235,14093884498192558989367),(1236,2398315447853504561184),(1237,1416241617112322330874759680730320660143849476),(1238,990909030103941189),(1239,3800421137435417001991),(1240,572025877857476637),(1242,136349240836228),(1244,7047444454062500708488),(1245,1441205211435089949),(1246,257519336601526065335468851208),(1258,981901280825409620),(1265,257520848090887012944982867976),(1277,124825428261900238379884582),(1282,15237573608719084118071),(1287,9335043396581631312034),(1293,12618036868861838114889),(1294,12618036870511105556559),(1295,15975348768584749072392),(1296,1720444885033271358),(1297,1540282755446382614),(1298,6383316631413488566420),(1299,114860497212369227316109380),(1300,68009752131199995640807559),(1301,3416421),(1302,1148536116574019782),(1303,3383639),(1304,2810185),(1305,255044061059611549399232200712),(1306,3383607),(1307,3416445),(1308,14056855885013754445856),(1309,37783433354953239219109968),(1310,38388006945224996063715360),(1311,68623971405938606922119857149657391145),(1312,130857387319462),(1313,140203706269907),(1314,262468981064678267941168398340),(1315,13023973324872827199510),(1316,37783433323425292444385353),(1317,1116968033194614833),(1318,1013432525396541492),(1319,1540282755446104086),(1320,138003474981012),(1321,1139540462862508180),(1322,140204713017564),(1323,9371810785588281720979),(1324,1531274456680013844),(1325,1148539965200285846),(1326,17114521810),(1327,3383679),(1328,38388006895682650913644599),(1329,6936791011218812985484),(1330,1013428127551529110),(1331,959382182840926341),(1332,968391031363379333),(1333,981885336094474395),(1334,524328),(1335,1067469668241670228),(1336,139104798736604),(1337,106115691282594),(1338,14905446628856175190060),(1339,3416349),(1340,2892061),(1341,140204712886460),(1342,120960574963893),(1343,2109625644956638041457145573326868),(1344,32247658256036790826518163918907031478987837997062),(1345,28413151353713249686683668),(1346,76170591758968490734878868),(1347,1108003719927685270),(1348,16710631464),(1349,311994441502525245713119985710),(1350,29319919527919614859411478),(1351,3137889),(1352,905311496099233927),(1353,1544781406935744532),(1354,12148080680),(1355,1482792),(1356,123705125666952),(1357,1950087779065298964),(1358,2040039),(1359,3121461),(1360,2941271),(1361,2548021),(1362,107598235323379625314820132),(1363,3416405),(1364,29319919527918515348176916),(1365,29319919527919614859722784),(1366,2892097),(1367,1445708813008764960),(1368,2629941),(1369,1391648023146528800),(1370,1040449725517078678),(1371,3449173),(1372,1148541614467727495),(1373,115465033918161135642271766),(1374,1013427028241260745),(1375,426024),(1376,140204713017532),(1377,999917328266346631),(1378,14093884496543291547703),(1379,1121518367436087446),(1380,257520848017014461657402974216),(1381,2435213424755130548228),(1382,2629943),(1383,855770251199168654),(1384,19647332203720035019259924),(1385,886458763716739087169086742566),(1386,990909029768831124),(1387,999885439275024526),(1388,123709823721632),(1389,756686656652083240),(1390,136349441753140),(1391,139103590645948),(1392,262470492037476332793191841836),(1393,7933005284632488460420),(1394,120960709206164),(1395,314467903397401868480129982505),(1396,1878047778421514260),(1397,76473782579654369976492117),(1398,2150190453584585897409895756611588),(1399,1384512),(1400,139102516822173),(1401,112713432350856),(1402,3416373),(1403,1384502),(1404,139101979771037),(1405,4612068869479248314397),(1406,1535756613347213332),(1407,25692699239112873404039188),(1408,25692699239113973116993556),(1409,3137895),(1410,257522057164249056065618214932),(1411,3137857),(1412,1148557009710989502),(1413,3514709),(1414,1108003719122149526),(1415,88521222914112),(1416,139102986403949),(1417,1031448024156020871),(1418,1013396237888684168),(1419,123709488152726),(1420,3383655),(1421,13171443699621292458022),(1422,1026937826452086931),(1423,139104194699472),(1424,9335052421375286984858),(1425,1139534415682732237),(1426,77075957791451526288654493),(1427,17114603728),(1428,139102651064477),(1429,1139548159779184797),(1430,2040023),(1431,1013424278723928224),(1432,9224371956933029240979),(1433,1108007568553951367),(1434,115465033918152339079282710),(1435,85838345315523856779345932),(1436,2398355982999265525792),(1437,196271215165548),(1438,169882936098908),(1439,4612235508163019046932),(1440,1711437685778554909),(1441,9076816019291618558130),(1442,959379434061930644),(1443,905311496099233937),(1444,96722773445804001282564161),(1445,38388006873149807222210598),(1446,136903425425460),(1447,16710549556),(1448,11437553318590417354790),(1449,226503757905952),(1450,4685765758937930711072),(1451,3121473),(1452,4612235510912603635741),(1453,31435797800010367656861704),(1454,11400556238304780271652),(1455,314473645795076575260729335840),(1456,9371954918370892693659),(1457,628941247698974383220416757902),(1458,1031448573777617060),(1459,176480005865564),(1460,112713432334472),(1461,117111747321992),(1462,4612235508163019161636),(1463,37783433305389451108974621),(1464,169330361147412),(1465,274854729019115366590001463342),(1466,21103746043025664075431042373938323519),(1467,3137879),(1468,1724930340168548422),(1469,2892105),(1470,257520848017045989606123896840),(1471,257520848090832965900962103304),(1472,1148557009711120606),(1473,38387896201690914952200230),(1474,130855843782823),(1475,139102919516317),(1476,968371786755506323),(1477,1139514621721690274),(1478,3449129),(1479,487326723563171989179483495448406659973190),(1480,229256563998812),(1481,194072191909980),(1482,4612235510914415722528),(1483,169328482099236),(1484,2150183033198643116711202311913476),(1485,13134635782615975370788),(1486,12618144956902162448454),(1487,257522056942897136030431387656),(1488,118209647976595),(1489,1139536614974398660),(1490,1396149973036736550),(1491,1139514621251829917),(1492,226502952501268),(1493,107598235332395619655786537),(1494,38387896215219308503482400),(1495,628940642424331266672850813070),(1496,250089580634908446401164025876),(1497,3121495),(1498,3514711),(1499,51344007465684647342795976970734829586),(1500,89464348029142593159110694),(1501,626473226449374387265144651796),(1502,4686035998007800537158),(1503,11437553318590417379366),(1504,12544200348022960726045),(1505,12544222866021097578525),(1506,208915733127260),(1507,62870636653085369849487496),(1508,107598124629397786098835497),(1509,194068164886560),(1510,3579091739246523301920),(1511,1531274456545656883),(1512,1540282755446382662),(1513,2398355981899552555040),(1514,2398355981899552522260),(1515,4612235510914550038560),(1516,15973613741),(1517,38386973855493775927328800),(1518,1135037963283595468),(1519,1148555905367113890),(1520,4612235516959917473824),(1521,28412966863738020437475350),(1522,130855776870576),(1523,135254628819094),(1524,12544240884268099321929),(1525,3121493),(1526,567044848352607465658708041748),(1527,9408839379524223475862),(1528,8412616116498780954676),(1529,7748194942241065255946334895611948),(1530,14020088513049064480837),(1531,122060220784775),(1532,31060567259791251540050830394205915729809016954901),(1533,108202919607636520111628361),(1534,37783433354950489835978772),(1535,114861087508179586827198532),(1536,851279847053607069),(1537,208915598639187),(1538,1878069770264944708),(1539,9224371956933029675165),(1540,1148538865957093533),(1541,139103590695076),(1542,15384967400829044949012),(1543,31133566403654604560826376),(1544,11400659830442998251558),(1545,4501446951832146821140),(1546,66497856775238581375606917),(1547,1531332180906229780),(1548,1720444882952634419),(1549,12544222866021097775172),(1550,2810165),(1551,106390158035979087915786269),(1552,26297162157928486757777430),(1553,1148553160883396798),(1554,140204712976559),(1555,12618144956902162473030),(1556,1396146124611698710),(1557,1031448573777313925),(1558,1540278906014556182),(1559,4686035995257544826912),(1560,89464237222577360865640456),(1561,8117414157133615890579),(1562,62870636653085369849487502),(1563,208915598639155),(1564,1878069769794920477),(1565,9371909852130196578344),(1566,9224480046622218576019),(1567,7748434238013413949587),(1568,107598235323386772274356229),(1569,113260906021007),(1570,1927609366165757972),(1571,1445708812874547232),(1572,29319845686888028522807328),(1573,609136020754357694537387278470),(1574,7674566190327676371077),(1575,9076870067985174544455),(1576,8117553784115428565140),(1577,1396198901304148006),(1578,1108007568553975958),(1579,140200686092433),(1580,12986944728738600427593),(1581,13208332683068834390054),(1582,9298023808193998979227),(1583,41875144472763756836151099224833032332),(1584,8191075030989150511246),(1585,1441187617638187025),(1586,120960573808661),(1587,1013430876330582176),(1588,37782916814591228576940105),(1589,118211795779732),(1590,120960709206197),(1591,13134568226422339821604),(1592,9408947493957323702462),(1593,9335047902374241239068),(1594,4612235505416387600413),(1595,15973589168),(1596,38387232159450403762200638),(1597,124825649627337670324174870),(1598,12544348967910376710164),(1599,7674638264415596716168),(1600,4612100396325772959764),(1601,123705796321361),(1602,66497856833787026402869393),(1603,2810153),(1604,3468402264857574031380),(1605,1148555360443572414),(1606,257522661627167870579594543126),(1607,4624835079179773564950567679475732),(1608,66497856833789775383339156),(1609,314470321470415540720478142508),(1610,1072180899449401205105204060198),(1611,123708548612232),(1612,3579051201351647666205),(1613,31133234447846165530722324),(1614,12617996332615759978518),(1615,123709957988512),(1616,123709488234656),(1617,123709488226464),(1618,1013424279126278301),(1619,1013430327111319709),(1620,120960574963845),(1621,8781474434586324025489),(1622,14899929286),(1623,9224227824150620029085),(1624,8117414171977224265876),(1625,139105000005820),(1626,1108012517093875847),(1627,117112082825397),(1628,140204511650014),(1629,118211795779765),(1630,1148548762367180966),(1631,1013430327111630998),(1632,1148541614467629206),(1633,99135754491495030840434705),(1634,2109625640725028683870277619466262),(1635,8191210148874247389329),(1636,74961075566961964667256977),(1637,314474552969101674194794111049),(1638,1148541614467727510),(1639,8301827554674377588872),(1640,66497856797758229383905413),(1641,4685909893919564873760),(1642,1116971876787560489),(1643,1148544911525945506),(1644,125909249663177),(1645,123709823385695),(1646,1139516821281816738),(1647,4612068869479382556701),(1648,1108016365720871110),(1649,959382179284066437),(1650,1720444885033402430),(1651,9408947485158747242658),(1652,93701159967618915289718806),(1653,1130533264211607716),(1654,9335115476717939490980),(1655,1148553159809269922),(1656,1396163717401862163),(1657,15827743311141397766173),(1658,12987079838376621506589),(1659,9408979010357816631458),(1660,139100838273117),(1661,314466089824205014045408100372),(1662,9408956492909435797708),(1663,139102986404027),(1664,108202698242201285109932073),(1665,990910129817165981),(1666,1139527817807437981),(1667,110510986133649),(1668,1148536116574019785),(1669,9408979024651333779644),(1670,1139527817807634633),(1671,136354408882380),(1672,9335169512216416821431),(1673,15385052987366054699085),(1674,11437229051169969717255),(1675,2564896070910802830282478929205634608638599304),(1676,1148524020469465248),(1677,6383334645811997974663),(1678,123709488177287),(1679,25503432811),(1680,4624934147632914851794182187778205),(1681,208915598762076),(1682,118211393142934),(1683,208915598639163),(1684,9408965508355497582782),(1685,9150580475938649784477),(1686,136353871487108),(1687,14094753694022032171055),(1688,1108007568822427798),(1689,1148557008100319415),(1690,37480722203628425615786028),(1691,37480722203630075017445425),(1692,37480722203628425615786033),(1693,262470492148165809933201719312),(1694,10921269719486788083750),(1695,1639378441399271473),(1696,140204712902839),(1697,1603340298196131876),(1698,4990042279903893563866238705385620),(1699,1148547662855405744),(1700,139102516814029),(1701,13208337187768711176199),(1702,2109625644956638050465994297081897),(1703,107598235323386768985858053),(1704,1396220891536703526),(1705,140203236393136),(1706,13134568226422474448964),(1707,980480551227314684194674253890),(1708,1639370194458026028),(1709,968378385771675814),(1710,9335043396581295685780),(1711,37480722217145821701881905),(1712,37480722140567033904218156),(1713,210015244607582),(1714,519972560299795235629690440237428496515116),(1715,11601851327383812146434593929569811170960137666566),(1716,140203236507838),(1717,13208337187768912502791),(1718,139104999932013),(1719,115465402853049207104331808),(1720,99135754568059523376398344),(1721,108312969494662),(1722,10920940888539839766533),(1723,1026940575633997924),(1724,114859759342597481028755488),(1725,1148555359436914878),(1726,1783486482179801134),(1727,1112492474201571476),(1728,1720444884026400827),(1729,1121518367436087431),(1730,1148557009711014095),(1731,140204712624301),(1732,140204712566957),(1733,932341890627543180),(1734,127008023109777),(1735,65894390187793823386845316),(1736,77078097798422107887255709),(1737,269902968788186869195566759980),(1738,33551602663459632861003820),(1739,14905446628855839596585),(1740,1108012517094252719),(1741,257520848090832965900827885576),(1742,4686022485558174400544),(1743,9408956488511255027847),(1744,49186425787276915460773513362661474312),(1745,12544348975607361216585),(1746,38387453479834795660148768),(1747,1139547059999326365),(1748,1139540462862303419),(1749,314470019275912684102266372134),(1750,1117010918779699332),(1751,31133566412661804285370376),(1752,15101296841),(1753,11400524733451105378333),(1754,139101979844796),(1755,1117003217700716560),(1756,76473634929162033890295970),(1757,1117024114731335884),(1758,1720480069539577939),(1759,1040449725382860936),(1760,136354073288905),(1761,8412674679794329354372),(1762,123314344747336099095494722),(1763,76170591772475986719899784),(1764,139103590383803),(1765,9335178503470605254818),(1766,4686035998008270356512),(1767,981897982156111924),(1768,8412697195593711812805),(1769,68916815457832183499653268),(1770,2941239),(1771,9408978983966718836893),(1772,122408425186410819356295234),(1773,995412079304810661),(1774,1535794549719973938),(1775,8449626707038980866180),(1776,3579091739246523187232),(1777,1139547060267884750),(1778,77078245480477032680317118),(1779,12987070831177568526368),(1780,12987070831177568362525),(1781,106115355779234),(1782,9297978721614351212598),(1783,76472380410940788137238660),(1784,936861435924906117),(1785,8080520668986196787340),(1786,1108003719927685321),(1787,74357461319984127709347974),(1788,110514207334535),(1789,15436906723),(1790,114362699792517),(1791,8412670175095459225798),(1792,13023869716791220813832),(1793,38386973832974677137661972),(1794,29319919527918515347783700),(1795,15385021453372368724036),(1796,8523395679379461947524),(1797,1720444885033402462),(1798,9408947493956048142481),(1799,139102516584605),(1800,66498484090639526938181777),(1801,140204712829133),(1802,936844940499099788),(1803,140204511772847),(1804,6493974569610130817159),(1805,2089209),(1806,871608923411475773052359835680),(1807,7261894951168312449307894763348000),(1808,107599010100150317097787465),(1809,120410818699412),(1810,1067478469435760772),(1811,12101960372664677203976),(1812,32946918275626545650696196),(1813,257522057164280582913217036324),(1814,1878069770868924493),(1815,11437445232199360462895),(1816,11437445226701466550279),(1817,12102005474083973177412),(1818,1765480330611507246),(1819,7674638256168252850309),(1820,140202431144134),(1821,8412683654553561759844),(1822,1148553160413692102),(1823,1076486768202145926),(1824,12986944728737324990481),(1825,123708951306400),(1826,68010157747885589478375558),(1827,9408979019151762096290),(1828,92369111253032),(1829,1139534415078654100),(1830,139105000005852),(1831,1117024113858846924),(1832,15827720793143261036564),(1833,13171389646529085603860),(1834,1035941177416278153),(1835,135255031472338),(1836,125907840303268),(1837,125908041703600),(1838,1108007568553951415),(1839,210565000568924),(1840,4686035998008270110749),(1841,139102986404013),(1842,4612122919274464043040),(1843,7010550965915685666961),(1844,7785431311700773118084),(1845,756687760258048040),(1846,37782510954696409709019158),(1847,9335178527112722612397),(1848,990912328840544404),(1849,15237506058024617820198),(1850,125909249466541),(1851,31133566520768538924982345),(1852,129757876101284),(1853,129757876101316),(1854,1108003720128938134),(1855,905316444572663956),(1856,12618036868861838041110),(1857,1148557007496159389),(1858,9408979025201693687970),(1859,144297005627761391776149135434725418500132),(1860,15200585535083281694728),(1861,1139540463198052540),(1862,129757473218736),(1863,267426484283635822124312592404),(1864,57128128270896396512624776),(1865,12544240884268099248148),(1866,123709957939360),(1867,169328482099220),(1868,123709958095041),(1869,9076838537839242788999),(1870,1013430873175613521),(1871,1108003719927357575),(1872,123709823754400),(1873,103670074941846170930438166),(1874,15101313244),(1875,187470423957524),(1876,17114579119),(1877,1148539962515521686),(1878,15237582615368918777926),(1879,123709958095049),(1880,990909029500035205),(1881,1148541614802862225),(1882,9076870067985174880457),(1883,1148544913740783817),(1884,8301967182757513920662),(1885,123709958095005),(1886,2109620691080676248164758882426902),(1887,17114521813),(1888,1108007568822427783),(1889,8302025743298712887456),(1890,1013431976714690720),(1891,140202833731774),(1892,1071986467646464175),(1893,1062975421308969141),(1894,9335178530961617600693),(1895,8302034746098779947158),(1896,1387155418031472669),(1897,1040449725517054102),(1898,186341460633125599804318566593648657939004535389724693),(1899,238048629882912),(1900,1040442027995627655),(1901,8449599694789078581381),(1902,1031441426750709908),(1903,1040455223410761861),(1904,17114456254),(1905,9335178530960543547549),(1906,1139548160517480621),(1907,1148557008569901229),(1908,138003609215111),(1909,140204712624221),(1910,1013431976714674336),(1911,8302034753246612496544),(1912,125908377215123),(1913,7932955736241568268438),(1914,140204713099439),(1915,129756130836625),(1916,1148541614467653792),(1917,11437553318590417354774),(1918,118209647952019),(1919,1148541614803312848),(1920,120960574455955),(1921,127008962543780),(1922,1013430876397756576),(1923,87970862522377),(1924,3136315825087020679188),(1925,140204712960220),(1926,8301958157414907936913),(1927,15101313232),(1928,123709957996737),(1929,67),(1930,59155777727555370786110820945139933205),(1931,126035018141776923609833493),(1932,1139534415078768836),(1933,175934679687233),(1934,122060220833975),(1935,4612235510914549547037),(1936,98967322140813),(1937,1148518522240155798),(1938,9224227824150620029075),(1939,8744783628215560773830),(1940,9408654726442077364369),(1941,1117016417277452492),(1942,38388006895667805359087654),(1944,215426352508430627962171342855),(1945,8818579612809165349060),(1946,3791270980257251462960290220463081835398078470),(1947,1148548762367180998),(1948,59489605699247644798192750719882567717),(1949,140203236311206),(1950,2576128490155799620174094440783916),(1951,887308094182588581),(1952,71335072983966311997833381),(1953,8707894651363075195048),(1954,1139536614571540648),(1955,76473265944715673285705885),(1956,15089819494550180372486),(1957,1878069770600489028),(1958,981889732597473426),(1959,9298172442926567202940),(1960,122060220211335),(1961,9335178522162974015650),(1962,86321596006535),(1963,549711270947254737214635131022),(1964,122060220711095),(1965,136349979156614),(1966,15385147558008279416877),(1967,12027736547755672788998),(1968,1108003719927611575),(1969,1013406682913554568),(1970,140204712763580),(1971,123709823770784),(1972,1139534415213011125),(1973,139103724937380),(1974,1148557009174192318),(1975,140204712976574),(1976,4686022490505305563183),(1977,257522661221316971963724513287),(1978,15237506058024618049574),(1979,14093884498193632993367),(1980,12544348973408069525524),(1981,12986944727637813633041),(1982,71947041400352655986636038267425931270),(1983,7748752081750438496603893685411872),(1984,1391662868097286164),(1985,237503035449436),(1986,129756131041456),(1987,1144044063160664238),(1988,954875284611965093),(1989,1139548160047718557),(1990,15101313169),(1991,139101979811997),(1992,257522057164172478927826354196),(1993,139102986346669),(1994,9408979023552828940388),(1995,140202833797265),(1996,12618036865013211799574),(1997,67103426624814250410000526),(1998,1396163716931960851),(1999,15385147574503101579341),(2000,1148555359436914863),(2001,215421516141055859897210675204),(2002,1013431975707672733),(2003,252563344724350999821138575364),(2004,2576128491667288936085707345477676),(2005,1022438075987951764),(2006,252559716987521837668862312452),(2007,136902083395648),(2008,144294679032498808326202026140991415001134),(2009,8412679160296561352741),(2010,130855843766437),(2011,3136189716049103593478),(2012,6247229765881803170348101124898822),(2013,1148557009912447198),(2014,29319808824936074953621524),(2015,14093884489946423287870),(2016,136905774579814),(2017,139104194502857),(2018,262470492037476332790507159556),(2019,963883583378350223),(2020,122105418783589787157012521),(2021,122113314174702019078856736),(2022,99135754568063921825587268),(2023,1022632168259496368033604354070),(2024,1072180899670766655730818007062),(2025,139103590547632),(2026,76473265962750964663812252),(2027,11363649242107862130708),(2028,123709823779009),(2029,562997787881807901),(2030,8744747577974843482260),(2031,116010960257179),(2032,999917325514866823),(2033,549710364806472495737670254724),(2034,864795044384989340),(2035,119687567288493311217205314),(2036,2150158272886700121074969509773318),(2037,120960574890117),(2038,9224394458436411547802),(2039,9076870067985173766183),(2040,4990062091780815668180820811907206),(2041,8707894651364618895560),(2042,89464348029142593159110664),(2043,1108016365720846471),(2044,11437445230550093045801),(2045,2150158273491163044391432973639684),(2046,1337624618357661737),(2047,13245226167367962869833),(2048,257522661737870855769774694441),(2050,140204511649982),(2051,129757741858853),(2052,8707894651362471149736),(2053,623989790068521251447967580316),(2054,628940642682630724100044357767),(2055,255046176864326375480163336233),(2056,1108012517094113391),(2057,124833028428544996094173222),(2059,124826276812127629019258942),(2060,97020982960991158001016894),(2061,169878909075504),(2062,12987079838376689066064),(2063,1531274456680013892),(2064,1396214294936739878),(2065,309521886043794948981476966473),(2066,1387164214124494889),(2067,210560839303216),(2068,1035941177416278159),(2069,12544240880419607224340),(2070,169328750534692),(2071,1396149973305188390),(2072,14093884496543895789647),(2073,12618144960200965808201),(2074,32947139744644019507281964),(2075,3991977687542609296293890848450006720660520964),(2076,2150098845719447346883892655210500),(2077,89464348029149190027550728),(2078,14020088513050138288205),(2079,17613609726801645310645872814238875652),(2080,14647106653327127003140),(2081,208915598770235),(2082,12986944723789992796192),(2083,175934678769696),(2084,14905541226988472623148),(2085,15385147574503235821645),(2086,990909025943101573),(2087,86321596080263),(2088,13208422760010325221414),(2089,1022569908321486752808014635049),(2090,6936696433977169444957),(2091,119989097627488584571437060),(2092,119687567144360528807575596),(2093,13208337187768711503919),(2094,7748456756011550802067),(2095,881516070503235680685217357860),(2096,999908529421893767),(2097,119989023840511190087385094),(2098,17614319630945720442027993338986151940),(2100,115465033918169381509677135),(2101,8191345248616529952915),(2102,12839492374438441771036),(2103,936859236566106183),(2104,140203236532407),(2105,1711436586065633325),(2106,6004321182859828938078344638955526),(2107,8302030241949530955840),(2108,846840451219166216171825692679),(2109,14093884496544365289527),(2110,7010605009111415439502),(2111,1441187618108071975),(2112,1387164214124421140),(2114,1387164214124453908),(2115,14905446623357811671084),(2116,2150158270771006118239627001348102),(2117,2150158273491421285300415744196626),(2118,9076838540037124972679),(2119,10920940892388331790341),(2121,1387137825308483604),(2122,8276168942867201469388755357417534),(2123,89464532510089730620424200),(2124,243207025469734916),(2125,7305658333200229924999),(2126,140203236565190),(2127,2150183035919168982243682177048642),(2128,123709823721629),(2129,119688268305299409180672066),(2130,9335079443514820132892),(2131,139103590449316),(2132,243207025671061508),(2133,567607605098280528745254893184366885879814),(2134,76473007717346079250292900),(2135,1711436584052170821),(2136,8781505959233355653262),(2137,119687567306487366009823269),(2138,1711436585126035507),(2139,140204712976577),(2140,1148539963052458144),(2141,139103322054813),(2143,76473782498593425310089244),(2144,114861382656080367327944748),(2145,140203236565158),(2146,99135754523020228232028167),(2147,108202919607636518030991401),(2148,138004548853956),(2149,981897982156128310),(2150,127005875363985),(2151,1135026966690889852),(2152,1035947774888738918),(2153,15385039471619370270793),(2154,272378244514577835265767391305),(2155,31133566511758590756855830),(2156,123708548612265),(2157,99135754491495030974504967),(2158,981897982156013608),(2159,9408965512753543741602),(2160,9408979010358152175778),(2161,13134568226422474448932),(2162,1148522920823586978),(2163,67103426701361150826791047),(2164,59243416400319521383055493),(2165,14020912673430140526628),(2166,435612606965043340591911210396630716137478),(2167,9408979019701920637090),(2168,12617964804669790674951),(2169,13134550211474074664996),(2170,140203706269871),(2171,77078356178959722744291490),(2173,10805313564),(2174,9335115471767049879709),(2175,92369781587996),(2176,52896740328292604724740232),(2178,6494042131851214160008),(2180,783720904035377307),(2181,626464157218677832465591206033),(2182,123705863176220),(2183,105015642783906),(2184,9335178513917307953314),(2185,7010550964266418225297),(2187,1387164214124494893),(2188,999887088273965119),(2189,11601795565991746268765098377302270588044626427924),(2190,1648378493358686271),(2191,126034354081518715711144013),(2192,549700692219197857197966205078),(2193,135805055565988),(2195,9372022476213258363054),(2196,100065692647478),(2197,7121298999747663904928),(2198,1148518522240155671),(2199,31133566489237843035340822),(2200,13245226163519336554518),(2201,56497321884573708524594300006607528018),(2202,16644235396),(2203,1108012517094187174),(2204,1117016417478754461),(2205,5030594721826793161089269774860436),(2206,936859232539041861),(2207,123709823385745),(2208,1117016417613070540),(2209,614085362912249989045933015189),(2210,140204377366732),(2211,38386973832974677137874966),(2212,15348154987922225438742),(2213,8191151602079091572878),(2214,1400666216913584157),(2215,37726193094674034116331834788630563544042649567236),(2216,215421516141055864845348560917),(2217,1026903737162039396),(2218,2150175607069896720337864199553028),(2219,38388006895682650913808406),(2221,1416241617112281756156566641793189840205094933),(2222,14093884496541143916583),(2223,1117005970977038491),(2224,140202833838237),(2226,1117023562760503398),(2228,136901278285876),(2229,631425893818114609917518667938),(2231,9408979023550211178653),(2232,1384500),(2233,15827761329388399509577),(2234,1148555360577765478),(2236,125907840344228),(2237,1148554259522642124),(2238,1148522920219582626),(2239,8265145769249046364316),(2240,1108012517094318255),(2241,9335065932723052249140),(2242,30528513261087326856183813),(2244,314474552120465865215484370999),(2245,8117553768722064375948),(2246,1540340480276619346),(2247,1117001570380013670),(2248,17614096576439607659686152916426702852),(2249,2150190460839210870385628521054212),(2250,71946493676246669305834869284285857798),(2251,38386973832974677137858589),(2252,229251731570708),(2253,3579082725450198679584),(2254,7674777890300112265352),(2255,229251865813012),(2257,7674777876553801015432),(2258,727939573106564261282660540422),(2262,555392499129436203248796644688209918836798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264420b84ef1305 0x3df442585d317a2 0x18347b386130b7e 0x3b544c48c73161e) (w 0x26bc07980ed11ca 0x3c4c7d7850505e6 0x13be57783491252 0x1f8a4c8cbb70621)) (q (w 0x2c3e1798f9d2332 0x93c20b8a3f1751 0x26bc11684ef161e 0xbcc1a489291f5e) (w 0x330a127caef0a0a 0xcf44b144ef89ba 0x93c587c34915df 0x21a43e18798849f))) (q (q (w 0x185c102862d10e6 0x28d41a9479985e6 0x1d4c2648b0886a7 0x386c4cb4ba98e2e) (w 0x3532127c24f0692 0x2ede220895517e2 0x1a742df8fff218d 0x105c38b87531612)) (q (w 0x35361a2894698e7 0x93e1278ed58692 0x2bf60798afd1785 0x2c12797caf52101) (w 0xf9c5d88f7d8daa 0x166486e4bb1840a 0x3fa61e88fe89f5f 0x20ec3bd886f1129)))) (q (q (q (w 0x424c4544895907e 0x212c3bd83169153 0x400e1028fff9446 0x93c4c7c349131d) (w 0x3a3e1f38e8e849f 0x117a80ac6ab0ca5 0x36cc18b5067881e 0x420e34783a09b67)) (q (w 0x14a2848c23d04d1 0x197453650bd8c4e 0x1004149821ca1f3 0x1a1c65986350c6e) (w 0xd2c1a2865f1306 0x262c36e86db14da 0x93c379898d21f2 0x212a127c7050692))) (q (q (w 0x171c51190f983de 0x2b02881c20505e6 0x1b22841cf6f2106 0x37046f591078d56) (w 0x247438c871b115a 0x193c0ae8feca22b 0xf3421386ab1bd6 0x1a3c2d08a73115a)) (q (w 0x3e3c88a873b0e7a 0x2bf4479837903ba 0x25e4179891d0a0a 0xcfc4ae82050672) (w 0x27241518003127e 0x114c5188bd09fdb 0x1854355864e9463 0x37142d08e2b115a))))) (q (q (q (q (w 0x28c420884131b72 0x4840a88f4900ba 0x25e42e39103023a 0x39c1f382050672) (w 0x420c50b8f8f03ba 0x2ec407988f306f2 0x25742828003127e 0x22b2841c91d067e)) (q (w 0x1cf46dc871918ce 0x3e3c84189f10b5a 0x3cc479837903ba 0x3c4c2828fed1762) (w 0x2574001893f123a 0x1aac3604c67867e 0x37aa7f6c8ad1b82 0x3d9c8af5083995e))) (q (q (w 0x34fc44d51038322 0x135c3e1886f04c6 0x3cd45cf883f1076 0x223c51884131b8a) (w 0x4840a88f4900ba 0x8142e38ebd023a 0x27245d880e707ce 0x28c62828003127e)) (q (w 0x419a5cfc24f18cd 0x37dc25f800500ea 0x16d445684270c9e 0x3e042874c678b42) (w 0x2e7c5034d3f81ea 0x2bc13f4b9f849e 0x3cfc88a8ee49d7b 0x1a1c31a863707f2)))) (q (q (q (w 0x27f44e48ee58c36 0xc503833f173e 0x157c4564f81849e 0x2b0453d84a520cf) (w 0x3db45d486b719ba 0x247477383a11612 0x1a1c7c78ff29dcf 0xb8c07988f30c36)) (q (w 0x3b9c50b8f810882 0x25745038f130a3e 0x27f419c8979067e 0x3262171c24f173e) (w 0xddc6da4ee78a0a 0x18dc01c8f3f0816 0x3cfe30d86870c6a 0xb8c7c0c2a30882))) (q (q (w 0x281c28f8b9f13fa 0xb8e127833f0006 0x1aac53990830d91 0x24744e4868f1b82) (w 0x16844568379140e 0xbcc57e88f30b6a 0x2e7e1278505040a 0x1cf45cf84411461)) (q (w 0x2bf447983790e76 0x1b6c78987250a0a 0x1be450b81d10dc2 0x25e41798a0705c6) (w 0xcfc4ae82050672 0x28c61278003127e 0x2ec4079891b11e5 0x141451889f10546)))))) (q (q (q (q (q (w 0xb8c36d8003127e 0x246e127833f12ba 0x1b6c7738f8b11e5 0x25e419f895d05c6) (w 0x93c48d89fd0672 0x147c48d89fd1f02 0x93c19f8a070006 0x4841158be285c7)) (q (w 0xfbc7be8d3e8457 0x11b4349491b81ea 0x3d47a48fa708ce 0x1b843758c6688db) (w 0x147c39d873d173e 0x23cc7c7911506f2 0x3b944fe820515fa 0xbcc5368309068e))) (q (q (w 0x2724282833912f2 0x93c151824f140e 0x198479f89fc8d27 0x28c6220834714da) (w 0x28c25cfc66113f9 0x1a4c127851f0612 0xb8e1278a0705c6 0x18e2349c0751369)) (q (w 0x2572518c4010436 0x93c1718c67867e 0x9ec27286ca85c7 0x18d438c8deb07f2) (w 0x32cc6e486e30c6e 0x1adc7b6427b8d0e 0x34fe1798ed08d6f 0xb8e1278a0d05c5)))) (q (q (q (w 0x26bc6ba80ed1355 0x3ff4179822d101a 0xcfc19c895d12f2 0x2834001893f0a0a) (w 0x272448e827b13fa 0x45145f78dea9357 0x3b9648e811d1a32 0x1efc43d8c4107e1)) (q (w 0x185c3f187e71456 0x3b92773c2f3040a 0xa8c57e88f31f1e 0x8b4773832b03a2) (w 0x25744bc820505e6 0x24fc282833f0672 0x9ec4fe8a0d0006 0x26ac50b89c9123a))) (q (q (w 0x197413d89fc9357 0xb8c4d58a6d123a 0x1b2a4d5c24f1392 0x1a1c56f8fd50936) (w 0x2c2c5e182a295fb 0x25e417983110fba 0x23cc07985050672 0x26ac1b9895d06f2)) (q (w 0x54c2ae49ab849e 0x11c43f18a250b96 0x31e45d288f30c76 0x3cc7a483e107c6) (w 0x148c1c68a7301ce 0x1b8c38383cd14b2 0x2b7c6598deb0ae6 0x256c4fe86871b92))))) (q (q (q (q (w 0x7444d7883510d2 0x25e411682f3147e 0x283420b85050672 0x36ba2aec65f123a) (w 0x315c4fe88d900ce 0xf3416287171966 0xce44bc81d10752 0x29b42ae8a17082e)) (q (w 0x93c4d582e31e26 0x3aaa2aec24f18ce 0x28fc2a18a170b7e 0xc4408e87d5145e) (w 0x25e411682f31842 0x105c282865f0672 0x29b44ae81d101e6 0xde41b98cdd11e6))) (q (q (w 0x24744d582e30aba 0x109c32942e3849e 0x6b42e98a6a86e7 0xe8435b455d836a) (w 0x33221d0ccdd06ee 0x56c04b88ad09ce 0x1ade0c8819302be 0x149c41f8fd11069)) (q (w 0x296627d8fd29357 0x208a62bca732255 0x208e00a800b0022 0x3b3a633c6611761) (w 0x1ab466e4ecf8bba 0x37246f54ee58d86 0x3db621390149e7f 0x1dec5748627062d)))) (q (q (q (w 0x6da7c0c84b1086 0x93c4c941b7823a 0xfe45d1424f85c6 0x2e8e272910685c7) (w 0x36e27c5d0951739 0x1c6439988ad084e 0x16847f64733923a 0x168439e4db98e82)) (q (w 0x1aac13f88ad0e36 0x3f4657c891d0d5a 0x1a9a399c6db0e65 0x20c22f840f015a) (w 0x3db421382af05de 0x16846e088ad0d92 0x1a3c7e887330e7a 0x36e457c83bb0a3e))) (q (q (w 0x93c8cb88f315f2 0x103e54e895d0546 0x2a74399c905142d 0x3664507440f881e) (w 0x283e39e86e30e36 0x1a3c6dcc3af04fd 0x3f465608f6f184a 0x12d423690f91739)) (q (w 0x171c1158395040a 0x451c08f850505e6 0x3f4e54e89c888db 0x2a744fe440f881e) (w 0xe0409790909fab 0x93c8cb88f3174e 0xb7c63f4fed923a 0x236404184ff18ff))))))) (q (q (q (q (q (q (w 0xbcc1ca8bd30382 0x23cc4bc8ba7038e 0x285c15191971fda 0x24744ae8205120a) (w 0x103c7ea824f153a 0x9a409f8438881f 0x73411e8f670ca6 0x103c7e94269974e)) (q (w 0x3ab62088eac881f 0x64c0af809f1159 0x297c7c54fd38322 0xc4c3b687d5145e) (w 0x47c1798505230a 0x3e2e2e383950266 0x3ad2349c07f0d25 0xabc3614eb58d56))) (q (q (w 0x15cc48d87989fab 0x1b6c39d873d0cf6 0x25f4102865d0e0a 0x386c2828a011416) (w 0x246e8b4840f067a 0x41e451190a90a4d 0x21c43e18a2f1616 0x14142e3887310d2)) (q (w 0x3fce7738ff89fdb 0x25ca80ac3950cba 0x12d444a82f30cba 0x25ca44ac2050a4e) (w 0x11b606c8a0308da 0x185c3cc8fed0c59 0x225407a846d0cba 0x3c9a841c505040a)))) (q (q (q (w 0x2b9c6bb841109ca 0x27dc47789710b42 0x19ec34685732106 0x465c28f873b0e7a) (w 0x1b6c3825083849e 0xe547f95083a106 0x271480a89689fe7 0x42ec4b750159386)) (q (w 0x19743cc909191c6 0x225407980f5217e 0x1cec39e867b0ae6 0x2a8e5518ff8912b) (w 0x429417983951da2 0x1cf444a89f712e2 0x405484187050db6 0x103c1278505067a))) (q (q (w 0xc845a748959236 0x16842728dcea107 0x1b6c39d873d1e4e 0x359c3828fc311c2) (w 0x48408f84110d3a 0x171c8a38ae71b56 0x19744a489590a3e 0x8b412783950c2e)) (q (w 0x25344aa9083128a 0x3a540a78c969b57 0x460c42e84c307c2 0x1cf433d8f270ae6) (w 0x1c1427d86db0e76 0x197430b8dab12a6 0x22544a6895512ae 0x103c282851f1236))))) (q (q (q (q (w 0xe043588e46829f 0x19748714895974e 0x1f6c33d886f1237 0x36ae10283171776) (w 0x16042ba91931739 0x14144348fed145e 0x1b02793c0ed01ea 0x3fb62728fc38d66)) (q (w 0x28bc3df90791595 0x1f543ed83ef05ee 0xc5c8018b051826 0x3c4c10285c70a0a) (w 0x3f5615d8fd4a007 0x972871ce1b1415 0x1f7c3ed82cd0f7e 0x3b9c07a89af061e))) (q (q (w 0x25f46d582f3045a 0x1c1470d86db1426 0x81406c824f0a0a 0x386c50050f98cba) (w 0x235a871d0e321f2 0x3e2c0e080e71a0e 0x16041158bd3023a 0x11b41798395228e)) (q (w 0x3642828a0312e6 0x432a236c2050b8e 0x1ce42da85a11fda 0x3c9c5d3891b0cf6) (w 0x364480897511c6 0x36ac32e8205232e 0x19747f98505049e 0x93c38286db08da)))) (q (q (q (w 0x23540738d0688db 0x47c3f181c12156 0x26bc7fc8b55023a 0xbcc1ca822d228e) (w 0x141423689f712e2 0x11b6127901501b2 0x2b6447885731781 0x1f740e990bb1616)) (q (w 0x25cc4f682f3061e 0x424246ac2050a0a 0x19746d580f31fe6 0x2356127850511aa) (w 0x1f8c4778af51a7d 0x27ac1ca8ff92176 0x1b6c46a89f712e2 0x438c80a846d0e0a))) (q (q (w 0x53c207824f067a 0x23565838c1888db 0x2f061ca8b550782 0x341c16f80ab0305) (w 0x704465808309fe 0x359c4708ba71782 0x171c08e8121023e 0x253447e824f228e)) (q (w 0x60e4a2894912b2 0x74c56c8e432305 0x386c4b0818312a6 0x19748418945045a) (w 0x11b44a6895512ae 0x1d520a7c40f029e 0x391c1d686af20ce 0x2b0439e868f0d1a)))))) (q (q (q (q (q (w 0x60e37e8717123a 0x2be4236d1451a81 0x33e429348fd91e6 0x1f744378b0b1236) (w 0x81428283170fb6 0x33e407988fc99f3 0x27f42078a0712ba 0x3cc6d948fd829e)) (q (w 0x141447e889511e6 0x25744fe8205123a 0x53c50b87cb029e 0x15cc588891a8f97) (w 0x1b443ed84b510de 0x8142829003062e 0x2e7247ec6170cba 0x42a40238d4b1542))) (q (q (w 0x5fc8878ace9543 0x20c05680c3012a 0x2a8454681c111b2 0x1d042d08dc1115a) (w 0x246c33d812f038e 0x23f407a8f271e2a 0x171c8cb88f315f2 0x26cc506824f0a0a)) (q (w 0x197410289c9123a 0x23f615183210c2e 0x1a2588cf2f1085 0x1e0c81d83c50382) (w 0x1c3c6e28d351abe 0x1fdc60984b51236 0x2bd417b87bf10de 0x11c18b8acb0fb6)))) (q (q (q (w 0x1c945888b9d143a 0x81458283ed07de 0x93c32e86170a0a 0x1e0e2e382051ffe) (w 0x2364268808318fd 0x2a3442a81c10bf6 0x71c5118521145e 0x3c9c5508ba71756)) (q (w 0x465c3c188f301ea 0x283412785050b8e 0x8144e4891d1366 0x23f415186170cba) (w 0x103c50383210f96 0x1e0e0a7895d13fa 0xfb43ea8575229d 0x46145808313096a))) (q (q (w 0x445a3e5c2f30a0a 0x3d43ef82cd16ba 0x26bc7ce82a30f96 0x25e4179822d1dce) (w 0x281c102865d0f06 0x28344d9895d13fa 0x93c282840f029e 0x103e14586ca829f)) (q (w 0x1b6c36e8f431965 0xe3c0f647838d0e 0x1fac7fc8e2f1f3a 0x12d441f81ff0406) (w 0x8b417985050a4e 0x23f63c187048f97 0x12348c94aa1829e 0x2a0c292855905ee))))) (q (q (q (q (w 0xf842dc8f090f42 0x281c0df863d22f2 0x241447981fd0406 0x2b0444a8bbb0ae6) (w 0x141428f87171e16 0x24744d98a0d0d0e 0x14961b885f1049e 0x3704804840f0c6d)) (q (w 0x1d0439d85a10dc6 0x4bc199440f8d0e 0x3f5436e86eb221e 0x103c1c08ba72012) (w 0x285c8cb87a191e6 0x2474343824f0a4a 0x1bf4389452592ba 0xa2c31b47139e16))) (q (q (w 0x3e341774a83a012 0x32cc35e828d0992 0x1c4c54186e30c36 0x296427d86c1056a) (w 0xbbe4e4868713e2 0xbbc29280f30f41 0x2474343824f0776 0x53c55089c912ba)) (q (w 0x37047e188ac85df 0x1b8c72685b50b42 0x103c1c08ba72012 0xa8a207c91d0d0e) (w 0x25e420788f31932 0x27240a7850505de 0x1cfa0a7caa112ba 0x2872177c7190b42)))) (q (q (q (w 0x1c12207c311183a 0x103c11845258dee 0x1fba207c2f30a0a 0x54403f8075187e) (w 0x451c08e840f01ce 0x386c36f86e11286 0x24e446f90ff0e0a 0x14944938a9d1932)) (q (w 0x24ec492824f0a0a 0x103e49b892f1256 0x2b6472188491f5d 0x23f4207452583a6) (w 0x24fc4978525126a 0x2c2c5fc414f829e 0xc2c20b8871102e 0x282c509896712b6))) (q (q (w 0x3c4c22085051402 0x23c480088ee881f 0x1d1c1c88c928a4b 0x81441e45a18e96) (w 0x15cc3e589f68e27 0x385c5d3873d1fa2 0x1c5c3788c9911de 0x27e448a8a0112e2)) (q (w 0x93c06c850518ce 0x1c4e33087128f43 0x19843898eeb081d 0xebc87247cb8a0a) (w 0x1bc432f8c73107b 0x2454500897113ee 0x141433d868f0f96 0x198420747cb8f42)))))))) (q (q (q (q (q (q (q (w 0x2a743e58ac11402 0xbcc4ba440f8f42 0x3f34862830f1e6a 0x21c440b877b1616) (w 0xf9c318889f10e6 0x3642828661040a 0x28048b788ee8f97 0x1b541874849922a)) (q (w 0x37143bd8e2b12cf 0x431479a876d107e 0x227c33588171f9a 0x198410283e70f96) (w 0x3b407a80d90a0a 0x280437888488f97 0x103c3d080f30f96 0x1e8652f8ac4881f))) (q (q (w 0x141433087cb1761 0x212620b8ae68f97 0x25c44248a9d13ed 0x103e127840f0f96) (w 0x194a3e5ca9d12ad 0x10445a8869d044a 0x297c5ce8c190e9a 0x20fc41a87eb145e)) (q (w 0x44ba4fcc3950b8e 0x3a1c2c28c8f22a2 0x14144ab8bb7045a 0x19844a2895901b2) (w 0xcf42078a9d12aa 0x1ab4134440f829e 0x1f82134cba70702 0x1b6c39e90bf0ae6)))) (q (q (q (w 0x2ec40798a9d0e0a 0x14923f0c5050cc2 0x282a292c5730b5a 0xcf470d8a9d21f2) (w 0x2f2430a91369543 0x1f6c4f6886f0de6 0x2e9c18783f1044a 0x25bc47682f3177e)) (q (w 0x1eec3f182051226 0x23b6330889f10ee 0x98c0f881df1e0d 0xbcc6cb897311c6) (w 0x21cc3bd830f05ea 0x19ec389889b08d6 0x1c1429286db0e72 0x39c1028725153a))) (q (q (w 0x3b43b487bb01e6 0x43147a4885101ea 0x3641f3889f102e 0x141412786611762) (w 0x3d43f08aa111da 0x19845d883e701e6 0x103c19e824f0a0a 0x1bc47ca41f1829e)) (q (w 0x150c8528cda88d7 0x1fa43ea8bb51da2 0x197c20b8ff9147e 0xe540e98a9d13ee) (w 0x27ac179846b1402 0x141419e81f112e2 0x7c6207814f049e 0x47c2c78a2b0f25))))) (q (q (q (q (w 0x44bc7d188770242 0x8041038c8f18b6 0x2edc7438617045a 0xcf44a28a9d12ae) (w 0x25244aa8bf10cc2 0x1c9428281f112b2 0x6d20f8c14f0882 0x23f40f8440fa21e)) (q (w 0x1cf438c90dc83e3 0x2fa479a8573095a 0x250c8a389f90242 0x23e449d8af91fa2) (w 0x326446f83e71256 0xcf4493824f0a0a 0x3eb48d68b5088d7 0xe548a381211e92))) (q (q (w 0x3d407689431876 0x2e9c78482a11dea 0x14f431f86f308d6 0xf9c49588f91276) (w 0x141464c88df05e6 0x11ae19e8927049e 0x1b644218b9d1285 0x141432d84170616)) (q (w 0x149423589388a4b 0x150c0e98c8288d7 0xc2c40b8843089e 0x2a7449c865b082e) (w 0x14141f3846b126a 0x23f449b430b924a 0x7c60a781f10616 0x2c2c7e690c51e69)))) (q (q (q (w 0xf9c3308505103a 0x11ae4b38bc88617 0xc2c3ee83e710e2 0xc2e1028a0d1366) (w 0x16b448e853d04d1 0x1c042d6891d141e 0x149620986a484d3 0xc2c4f8844104d1)) (q (w 0x141463380f311e6 0x1a941ca874e84d3 0x1b3450b859520da 0x2fa461288511132) (w 0x21bc5858f491792 0x22fc3ed87dd218a 0x227c18782a1102e 0x24744d98725174e))) (q (q (w 0x23cc1f382050cc2 0x14141278c6701e6 0x440a2c7c2f30c7e 0x9a44bc858f15f2) (w 0x27c40ef85ad01ce 0x319c07988f30616 0x3a7422742698a0a 0x21c4517881d0a86)) (q (w 0x281c20b895b10d2 0x27c42d681df04d2 0x319c07988f30616 0x9a6282866107ce) (w 0xa4c01c8def15f9 0x402431a86371506 0x99a185c6870c36 0xe34363833305be)))))) (q (q (q (q (q (w 0x1d2c0a884ed0d3a 0x4bc46c88ad0e8e 0x6e40e08af91186 0x2aac4798979176a) (w 0x465c4248b9d01ce 0x15cc50b87d90b8e 0x1b6c37387070e32 0x14146598adf1582)) (q (w 0x9a44fe8687049e 0x99e503841713e2 0x7042688e1511b1 0x6140c58aab0bf6) (w 0x4bc0a8458f8ae6 0x19d410e80e7005e 0x1656343895d19da 0x210c5538bf915d1))) (q (q (w 0x165233ac8471036 0x163c33a83e1038e 0x2f0c4798381174e 0x28bc3bd8aa710aa) (w 0xdc450d884b1086 0x24744d98a0d0a0a 0x105c32f89f1049e 0x27f41858267140e)) (q (w 0x24fc28f844104d2 0xd340a781f112ba 0x99e0f8824f0776 0x20fc3bd9007062d) (w 0x16b447980f30a4e 0x32cc56f86e30ae6 0x9a44fe86870a0a 0x393437190088617)))) (q (q (q (w 0x27f434385ad0702 0x24fc133830b04d2 0x163e0a781f112ba 0x281c32f8417206d) (w 0x7fc1018b191cf2 0xbd45dd883503fa 0x1cd429386d505ee 0x28342828573069e)) (q (w 0x9a44fe86871366 0xa4c31b45958616 0x3934371871b0706 0x1a1c12783bb0b2a) (w 0x3cc185826913fa 0x99c2c7895d11e6 0x53e0a781f1127e 0x18220f8c65d1019))) (q (q (w 0x210c83c42678bba 0x1fdc1df42698f76 0xe0e2f290dc8617 0x96a2c7d0ab0fc5) (w 0xe346454595990e 0x1b660ef86128ceb 0x2e9c13f86990e81 0x1c4e38387388d33)) (q (w 0x293239ac7c3211d 0x74c30986110b52 0x1f860ff830e8f27 0x3062406c1071829) (w 0x23545ea485194be 0x38c2b6851c90e3 0x147603689b481c7 0x44a22b6c1211e61))))) (q (q (q (q (w 0x19745d548d5825e 0x23f60eb8eb291db 0x366238ac1fb0e29 0xf5452249138e02) (w 0x25562f58cf69293 0x3da4acc2871ac1 0xf441f940f79e26 0x256e330895a87e7)) (q (w 0x3e9a1cecf130739 0x3004592496787a6 0x28fe0068e44941f 0x2e62522c5911901) (w 0xf4c40743d187a2 0x2a0e1e9908a901f 0x439a1ebc3d7213d 0x1ad435c4aa1801a))) (q (q (w 0x2b2e1e991928d73 0xaf257ec1211ee5 0x142c7de42bd838e 0x21d632e88749603) (w 0xaa2588c3a91b21 0x19743cc40018002 0x1e6604288328553 0xfc2419c65b1e71)) (q (w 0xf4c84a43f1840a 0x2c9623e914287a7 0x1ada234c1c908d1 0x358c5f946b78392) (w 0x2e6632d8bfa96bb 0x403a5d5c1c91a35 0x19bc1eb4bb187ce 0x2a8623e8aa087af)))) (q (q (q (w 0x3b9a5dbc0fb20d5 0x358c1e94bbb8cba 0x2c960848b2487a7 0x53a234c12f08d1) (w 0xebc6e54bf1868a 0x141441b902a97e7 0x2fe63438ecc906f 0x27aa5fdc1b919b5)) (q (w 0x89c8324c159092 0x1c445a88c41160a 0x2d4260ec6d10d9a 0x3a3c31886d5049a) (w 0x1943b684710916 0x19841f38307089e 0x21bc40d883f0fd6 0x20da183d02b1076))) (q (q (w 0xf4c5e84c67845a 0x47c5178a5f0eda 0xefc09987f50242 0xd2c5f84c73872a) (w 0x1d0438d884e9903 0x321e5d3884f8e7a 0x446c31384671f15 0x171c19080d90462)) (q (w 0xc4a118d1470242 0x1dec55390ab217a 0xfc2645c84b1086 0xef2647cb190f7e) (w 0x174c8a04cdb8fea 0x33de19d814e99db 0x92422082310e65 0xc67b897912ba))))))) (q (q (q (q (q (q (w 0x32044f88a0d029e 0x9ac4e44733849e 0x33dc4bc82f30e66 0x3c22135cc8112ba) (w 0x28746e284b50c4e 0x196c8c2876d1916 0x12d628282f3135e 0x189e2828f810a89)) (q (w 0x2fbc7558dd704fd 0x26748be87568e67 0x3aa4643499d8d5e 0x16fc4ce8da719f3) (w 0x2834001891d0c4e 0x285c25a811f1902 0x281c32d89c90462 0xc12489b304d6))) (q (q (w 0x32644798a0d029e 0x93c67b897913e2 0x8c6640850512ba 0x10441128643231d) (w 0x22fc5ce8bbf0e9a 0x14148cf8c8b0fc6 0x171c1ca82f31366 0x26448a3811f0242)) (q (w 0xc4d99147023e 0x320412782f3141a 0xb6648e82d884d7 0x8c44fe826b142e) (w 0x14144f88c9911e6 0x33dc4bc814f12ba 0xd3c6d842319902 0x14144ae82f30462)))) (q (q (q (w 0x9ae6408cf712f2 0xbcc13580d51391 0x32044ae8cf712f2 0x1044fe40d58a0a) (w 0x8c40e9834f01aa 0x141467b897905e6 0x106640814f12ba 0x15cc1f090c90e7d)) (q (w 0x23ca06ace050a52 0xcd402042319c06 0x1842135cc8112f2 0x1d4231434f99da) (w 0x189e64082a2896b 0x212c294913d0a85 0x4482321c505107e 0x35724c8d10f198e))) (q (q (w 0x1d662b981930eb2 0x20447af4c8b86fe 0xc9c25b82ab0c8a 0x215c60c874d0bf6) (w 0x20d455387eb14be 0x322c3ec8527107e 0x4844798109038e 0x14142e391471c06)) (q (w 0x110450b83950082 0x93c1358c810c3e 0xd0464084410546 0x307456247d98082) (w 0x20463f58a5f10de 0x186c4fc8c170c69 0x1c1c5624c178a0a 0x15cc41a873f14be))))) (q (q (q (q (w 0xe542828cfb01aa 0x306206ac24f0b8e 0xf8419385291176 0x20c321845f0fd6) (w 0x104406a81c111b2 0x305c503822d15ce 0xd0449f83950a0a 0x93c50b85c704d6)) (q (w 0x27f434382ef1b82 0x3204020837f0fb2 0x320450b824f0462 0x35664084410546) (w 0x20fc41a88111075 0x8c61f3902b0cc2 0x8c44fe8687182d 0xd0449f8849140e))) (q (q (w 0x1044d98a0d0a0a 0x47c2e380d51392 0x93c50b91470242 0x8c61358c8113e2) (w 0x36d436086ad1715 0x18d410d840b09ea 0x190e343861b1cf2 0x1f6641f8c951069)) (q (w 0x13442808cc311b1 0x33b459288ac9023 0xa44242831f0b32 0x223415083631716) (w 0x1da43b187c90d8e 0x31040fe82010cf6 0x1b5417c862f1d1e 0x26cc506872505e2)))) (q (q (q (w 0x1984408886f123a 0xf9c815883b1036 0x12541b1429183a6 0x81c014903b0c62) (w 0x1f0c405876100ca 0xa4419340298cc2 0x104c34e86a50556 0x8c40208bd10e9e)) (q (w 0x28343308c1d14be 0x28bc87880291122 0xe543f58cf1106a 0x20ec437826b142e) (w 0xf9c282902b107e 0x26cc12780d51392 0xa42014c7251902 0xca42d485991b76))) (q (q (w 0xc1c0e985410c1e 0xa42df85cd0b96 0x1044d98a0d140e 0xe5441f87eb19e2) (w 0x28bc8788a17049e 0x1984408826b106a 0x1414815883b1036 0x3544e4823107ce)) (q (w 0x27241358c671902 0x10454b8c8101aa 0x149c2be8fe88053 0xcbc3ec811f0a52) (w 0x197c1168afd18f2 0x24fc4798a07082e 0x27f41a0897f0c86 0x2834282851f0052)))))) (q (q (q (q (q (w 0x9ac1ca8041123a 0x3544e48a17049e 0x192a014cc810462 0x43bc72340d59baa) (w 0x60e6c4891d0306 0x1b7432e8bf913f9 0x451448290df140e 0x1c5c48e91111b12)) (q (w 0x32044e480410052 0x2be48a287328463 0x6e40df88f306fe 0x1414702426b923a) (w 0x9ac38b8aeb0523 0x93c0208029023a 0x4514754426b9902 0x247465991111716))) (q (q (w 0x9ac64443078e2e 0x104014871715d6 0x27f2135c6271902 0x1504575830714fe) (w 0x272402085050546 0x1c5c2df8cb9140e 0x1d5a183cc810052 0x2bac4d5869d107a)) (q (w 0x25e46c4891d0a0a 0x32e450380410306 0x320401487170b7e 0x281c11683070546) (w 0x8c413585bf1972 0xa40c189790e2e 0x3dba118cc810082 0x9ae38b8c2517e6)))) (q (q (q (w 0x27f429385731e15 0x211c43d8c5b154e 0x281c1168a1b1086 0x25e448e850504d6) (w 0x320402080290306 0x20dc87b89fc8547 0x16fc65c8a07045a 0x1c5c48e82310546)) (q (w 0x104014818312f2 0xa60208a971902 0x26d2020cfe90a51 0x57c0d84231807a) (w 0xc1e43883c08547 0x297c4b3846707a5 0x1db432e885517b6 0x456c60f81bf0b0a))) (q (q (w 0x227c3dd432f81e2 0x303c4fc8a068683 0xfbc103801b0a46 0x5ac0e3839d1916) (w 0xc2449f80e70a0a 0x4cc0908029029e 0x27f412785c7072a 0x125419788f2892b)) (q (w 0x26cc50685050882 0x4cc0908029019e 0x25e412785c7072a 0x27f449f814f066a) (w 0x20d436687a0865f 0x1d641f38be91c56 0xe741bf81c7040e 0x2724330915b11e6))))) (q (q (q (q (w 0xa40738505065e 0x48418489b3141a 0x25e42e383950266 0x24fc50b814f066a) (w 0x2fc44fe89f1049e 0x2e741628594865f 0x3db421086c5044a 0x22b440084ad0d72)) (q (w 0x186c33182e31102 0x1104343861f0c7e 0x44cc35b44219b82 0x96c46c82c50106) (w 0x1ffc3e18aa703f2 0x10443a688c5117e 0x281c1168ae70c82 0xa407385050842))) (q (q (w 0xe540998121023a 0xeec4bc81c70b8e 0x108634382ef049e 0x22b475a86db11f5) (w 0x186c4fc82e30c6a 0x93c01480e70a0a 0x404a171c68705de 0x8b412f87b9146a)) (q (w 0x6c21082e3140e 0xdfc0e3839d0046 0x484184802902d6 0x25e42e383950266) (w 0x2f32171c24f066a 0x10862e381bf0b0a 0x102c2da84a30325 0x2124503861b0c6a)))) (q (q (q (w 0x147c34382e31392 0x23cc0e3837f01ce 0xc24210839d0032 0xe5409980290242) (w 0x93c19a85c712f2 0x27c450b814f065e 0x53a171cbf1127e 0x451487a432f866a)) (q (w 0x369c357891d141e 0xdfc6c48af914f6 0xe765f882e3029e 0x18b486f81fd1afd) (w 0x21741f6914f10d2 0x32e4503865d0c2e 0x12942dc85590abe 0x147c53d8ac10cf6))) (q (q (w 0x283438b80e70a0a 0x3ac078891d1366 0x362447985850052 0x287422386568843) (w 0x9743dc8a2f1632 0x336a223c65d045a 0x111a24ac353071e 0x17c6d74447a166)) (q (w 0x12542238763083e 0x1b1c16282df11b2 0x45144e484f10d1a 0x1d5c11686171762) (w 0x141413583b7140e 0x26cc506824f0e86 0x2e2c35882a1123a 0x3ac078891d0842))))))))) (q (q (q (q (q (q (q (q (w 0x161412781bf0052 0xcbc4bc839d11e6 0x24fc171814f13fa 0xadc861426b97e2) (w 0x157c3ab432f9ede 0x27241588dc1073b 0x1ac432f86c30d82 0x16e4158839c8843)) (q (w 0x393434391110d86 0x32cc5c586b11332 0x34f4363439d8e2e 0x127c24d87b9215a) (w 0x1d5c2df914513f6 0x272477a83b70dba 0x281c1168421073a 0x25e45c586b1065e))) (q (q (w 0x60c3438cb31c9a 0x60e48e87170a3e 0x9aa197c07702a1 0x53c5f8893f0306) (w 0x2fc44f8414f85c6 0x197c662414f829e 0x3cc4784183845a 0xb8e8a58bae84d7)) (q (w 0x16a46f18ced193d 0x53c1cec1d30ee6 0x21ec569414f97e2 0x108642588470fd6) (w 0x31cc3fb83ed1c0d 0xe542e38505077e 0x1a840cf8e2e888f 0x1c443c3419f872a)))) (q (q (q (w 0xf043e481550fee 0x1e5c0e082d119a6 0x2143cc8d1682ab 0x4262042c4ff0392) (w 0x2a043014495883e 0x451a252c1c109ba 0x220c50b87610242 0x9245038667120a)) (q (w 0x272450680031366 0x2bdc12780f501da 0x15f66408029029e 0x2be46d391451339) (w 0x165648e8ba7190e 0x1ac41db862b0ead 0x21446c45958b2a 0x27f422382c502aa))) (q (q (w 0x3b448e89b30a3e 0x285c1ca853d01ea 0x3cc47982f30b2a 0x2bdc12780e7141a) (w 0x2166408029029e 0x67c042861f0cd1 0x22142ca8a170b8e 0x18fc4d78f490ec6)) (q (w 0x26cc12485050afa 0x3b44e48a0d0006 0x2bdc12782f301ea 0xa407988f3029e) (w 0x32044ae89f11902 0x53c1248a96810b 0x2362042c08502ab 0x1da404087b5094a))))) (q (q (q (q (w 0xe5408e812102a2 0x26cc12485c7228e 0x45145d38af8888f 0x196c5038cb9184a) (w 0x285c38b82d913fa 0x39c57b81c7088e 0x53c001824f123a 0x3b404289f1141a)) (q (w 0xa407988f301ea 0x5544ae40039902 0x32041ce8c810006 0x116424c840a8007) (w 0x2162718f048053 0x53e30d8f411cf1 0x5565c58cff04fd 0x7ec49186a91979))) (q (q (w 0x81454d424f83ee 0x1d1c6b78b7485b3 0x23142448d63074e 0xf561ea86cf10be) (w 0x321a223c2df1955 0x30fa22cc5b3219a 0x82c45344a58a2a 0x4372271d085062e)) (q (w 0x30f22bec59d0b5e 0x243c52a45958e32 0xb741e645b98e2e 0x64a313c379190e) (w 0x6d2315c08f022a 0x190e2ee8641815a 0x199e2cc85a913a9 0x322334ca6b0359)))) (q (q (q (w 0x2b40da86b7897a 0x16742d788ac8e67 0x1d66158827e8e9f 0x1b9438c8d0d1159) (w 0x16742d780168f2f 0x85461540178b66 0x126420642158c36 0x1e861d48ba88f33)) (q (w 0x6ca400c1031865 0x12fc25e82c32212 0x1a562d986949017 0xf62408c2d304c5) (w 0x100c2418011002a 0xf7429c48378812 0x440058dd1002a 0x8f4643485d8906))) (q (q (w 0xf948c8423d83ee 0x35f2438c45708aa 0x152455d894b096e 0x151415683a69103) (w 0x7b2440c8811576 0x96a0f6c20503fe 0x1f9459a488383fe 0x171c1ca81571d46)) (q (w 0x28bc52f88809177 0xf2461a8a729103 0x144c41b41e183c2 0x36417981ec8793) (w 0x225457c41ed8642 0xd401880c291f7 0x241628585448063 0x1e2407c490f8b96)))))) (q (q (q (q (q (w 0x6c3c4cf130eba 0x19de28686769297 0x355a4b3c1c92215 0x25fe244860319ea) (w 0x15124ccc6d7061d 0x26763c490a90a1a 0x26ae1cd82271749 0x182a2aec0a70ab9)) (q (w 0x13dc42e8c4d0996 0x14ec20280350812 0x30a4fcc5350a26 0x48468a4a55814e) (w 0xf741ec8f1894d7 0x4400580150906 0x184c7b3888909ea 0x74c53fc5a515b2))) (q (q (w 0x81463790249503 0x227c07389ac952f 0x319418b49ad9e5e 0x1a3c62b4a9b913e) (w 0x1d0639e87410e36 0x27c2569c0ef0ed1 0xc4eb8a9d1502 0x2bde80d902495d7)) (q (w 0x4092575ca9d15d5 0x8fc3294b2585e6 0x143e077850e966b 0x1be41d087a11a15) (w 0x3bc1f843a1923a 0x2bd43df887b1fae 0x1e8617987e30fce 0x384c38b91451971)))) (q (q (q (w 0x1b1c25e81b496eb 0x1d3c39b86b30166 0x6b42b581688d67 0x3fc1ec80af036a) (w 0x2be2998ca90a6a 0x49c25e81690365 0x1cdc35980b30d8e 0x2ba359c59d0e9e)) (q (w 0x1b2489a8dc10a26 0x2ea6356891d1fd6 0x21c20a7c687029d 0x17f41f584130af2) (w 0x19c26e84ef08aa 0x3f7c0d648718cc2 0x894195811d015e 0x6f443840af8586))) (q (q (w 0x19dc05780ab11b2 0x28d4517881b10b6 0x40943ea87db0fba 0x2ea44e4814f13fa) (w 0xce44bc82f30d66 0x29cc1a3893f03a2 0x33744798deb0d5a 0xc241bc837706d6)) (q (w 0x171c48e8a0d1366 0x72c3a040af942e 0x2a847f8414f8b66 0x1b6c37184bd0976) (w 0xe94347873b0d8e 0xce40e883cd14e6 0x2d840da43cd8d56 0x1ace0558733035a))))) (q (q (q (q (w 0x1d3c13f83af1dc1 0x36248a290e11d52 0x1b1a1d7c91d1c26 0x38942994871851a) (w 0x3f5a5b0c7391952 0x21cc3e1877b1aea 0x197410282a91236 0x2e72154c22d05e6)) (q (w 0x28bc8128ba98dae 0x2fc643988690ef6 0x2d8636d86df16c1 0x308419586d301a9) (w 0x187630e831681ab 0x316a5f9c5d11971 0x17b47544bf9845a 0x81c1f5862e981f))) (q (q (w 0x213a60ec661182f 0xde40a7484f99ba 0x307e1d48ee0829f 0x2224529868d10b9) (w 0x308636f853890bb 0x2b7c7a286e31d95 0x3c62612c6871c9a 0x3a2c39e8e250dca)) (q (w 0x253208cc31b0232 0x99a18dc92f0552 0x99e2d2885d09d2 0xf7208cc5a50231) (w 0x1dec592485d8906 0x30d65fc887f1867 0x55261ec4f513a9 0x2a8c59241559f26)))) (q (q (q (w 0x3b846078db89547 0x135c2698470989b 0x319626b87c698af 0x319e13b82df0055) (w 0x134c2bc87ed1f95 0x6fc30185ff0912 0x135c2c4860498df 0x320616383c298e7)) (q (w 0x98a408c0671021 0x19431884571a6e 0xf948628769040e 0x145473442638fda) (w 0x18c67f5853502a2 0x3cbc39c80e71241 0x322e056802a9913 0x14ec096812707b1))) (q (q (w 0x16cc318cfeb0c62 0xe5c6404c958216 0x31c14c802a9903 0x326616f827e8057) (w 0x1192655c6770f11 0xff42994cbd8106 0x2a5c3728d6c9987 0x180a4d6ca2b135a)) (q (w 0x2a5e52f8a2f1efe 0xf12633c0ab18cd 0x44743a34cc5859a 0xe9e36783a7198f) (w 0x150c2a28047101d 0x336e085853a901f 0x1e2216fc2df0d65 0x353c8544cf78046))))))) (q (q (q (q (q (q (w 0x445c84282090daa 0x15142a18b5d008e 0x415a67dc50b0e1e 0x2e645014cff823e) (w 0xaac71a4d0b8cda 0x342c5cc8c5b0f8e 0x113c00f83f49a17 0x20147f34d0d88aa)) (q (w 0x1a5447848059a1a 0x1a564c68917037e 0x468a64ac1c71929 0x126431a4d0d89ce) (w 0x143484c4d15893a 0x2bb61c88aec9a2f 0x302268dc10b0a69 0x4fc1994c098a26))) (q (q (w 0x1da467f8e309a6f 0x34f61c78a750f92 0x2c6463d83250c99 0x31ee898864a8c9b) (w 0x10e23e9cb030fa5 0x2c0e327865100b2 0x1e2269bc2411a6d 0x18cc18f40cf819e)) (q (w 0x281c154895c9a83 0xd244944d4f93fa 0xd244c14d57927e 0x24fa6afc9c91abb) (w 0x30d44ae4d4f9a9e 0x35864fe893f140e 0x26344c58c35128d 0x357c6b083491512)))) (q (q (q (w 0x357e19c89789513 0x2a265448b0f1326 0x237c0df83951799 0x359e49a8c3b1286) (w 0x35b650582a91401 0x2f4a60ac2a91829 0x23c41028d6f837e 0xe5460a89ed13ee)) (q (w 0x14f41798d671ada 0x24944248960982b 0x30546b6c95712a6 0x271418d89c2982b) (w 0x2d845788573182a 0x353c70d87050dbe 0x35844e4431b9512 0x27ac4248a00982b))) (q (q (w 0x8145e94d4f986a 0x27b44fb83950d2a 0xbcc6b38d4f1f82 0x35b436d83bb0a7a) (w 0x353e1ca8aa28d2b 0x270c497894d139a 0x15cc7f28695138a 0x1b7c5b0873b15e2)) (q (w 0x305470d87050db6 0x2a241dd831b0cf6 0x11b6709846c8637 0x345a34ac41717e1) (w 0x21dc50d85491ad6 0x105c32e8c891086 0xe441cb89589387 0x23cc0df8bcd1bc2))))) (q (q (q (q (w 0x19ec4e185730b66 0x305c48d83e107ca 0x11b450b86950c5e 0x185c4bc872506e2) (w 0x24fc503865d040a 0x1a7c69c8ed686e3 0x2e7486a85791096 0x6fc2e3841717b6)) (q (w 0x27f41b8895c96c3 0x24b21b8c9f11392 0x142c6f08391072e 0x2d840df84ad060e) (w 0x14dc47190cb01ce 0x1b7c2b985b30b5e 0xf9433d87051386 0x305c48d888907c2))) (q (q (w 0x8142e386950c5e 0x25c44be865f0c2e 0x25cc4a2892712d2 0xdc419e8e1b12de) (w 0x2a2478987250636 0x21bc5cd8ac48637 0xdc63ea87db14be 0xc6a34ac5b314a5)) (q (w 0xcd44bc431b9502 0xebc50b8ae71387 0x105c4f8833f1326 0xc6c1a2831b152a) (w 0xc6c1a28a069513 0xe445704a899512 0xc6c1a289c8952b 0x4641334a899512)))) (q (q (q (w 0x180a08cca890636 0x13740de80670f7a 0xf3416282ed11b2 0x53c3a088f30e9e) (w 0x285c05785c703a2 0x814330891d0742 0x1c4a057c93f12ba 0x19ec4798ac50b66)) (q (w 0x1f541b881bf14be 0xbcc1ca830f17a6 0x26b2133c5c713fa 0x217c42b831b8ef6) (w 0x110c1a0907486e3 0xe8610286610832 0xc6e425831b1085 0x7be36b81ef07a9))) (q (q (w 0x7bc5ce844b0741 0x180c4bf87b30636 0x814330837119ea 0x33ec6b241ef8b8e) (w 0x227c5178a5f07ca 0x215c42a877b1456 0x12b416382cd10be 0x15cc3a78de10bfe)) (q (w 0x198450689b303de 0x111c46c41ef8b8e 0x1ab41b8860309ba 0x23cc2d9823d190e) (w 0x171c48e863f03de 0x2574102826712f2 0x7be4e489fd0cc2 0x704479845911b1)))))) (q (q (q (q (q (w 0x99c4bc81ef037e 0x2bc4c98b75142e 0x4644e48661123a 0x24fc4fe895d040a) (w 0x7be1ca8bca815f 0x2e746b2844b2075 0x134c5178a5f171a 0x1fd43fc87ff07aa)) (q (w 0x31bc67a86030912 0x19840aa82a103de 0x98a0aac5c7037e 0x206408f8fcb05ca) (w 0x1ffc3e18a2b14be 0x215c42a8859148e 0x1d3c2ff84ad10be 0x1c941ca81550ae6))) (q (q (w 0x198448e8a0d1366 0x171c70788f3037e 0x264c1d78a171386 0x24fc4fe863f067e) (w 0x27c44e48119015e 0x5568668966815f 0x2be08c8a9d015d 0x6fc1e28ab12049)) (q (w 0x250c1ca892683df 0xe7454e8118847b 0xe643a540af815e 0x1b5c58241198e22) (w 0x81433083e71f22 0x81459d8d4284c7 0x1532133c6710cd6 0x1aac670431b8a22)))) (q (q (q (w 0xe766fe83d886e3 0x3ed21d0cb710a4d 0x9dc23984f10d7a 0xf36113903e875f) (w 0x2094851857f0f11 0x182a1eacf130ec6 0x9fa1f2c5d30b2e 0x6bc7b1835f05d2)) (q (w 0x13a463f8643015a 0x704301435f83ce 0x154c2f4843a888f 0x193c02c824288b3) (w 0x1b8465746718ca2 0x2a7c39746bd8db6 0x1c4e07985910622 0x1d0610183e915fd))) (q (q (w 0x55a3c4c5991d49 0x1ef64bc82f3229a 0xcca42cc2bf0771 0xddc73149ad80b2) (w 0x253c001895086ef 0x291e1f38d549387 0x3d82544c4c50d8d 0xc4ea4a9f8e06)) (q (w 0x1ba432c486190c2 0x12ec008843a93ab 0x224098811a960b 0x7a400880150016) (w 0x328c2cc85ad0b52 0x30f47ec411b83d2 0x7a430685cf1ece 0x3f641a4861896c3))))) (q (q (q (q (w 0x7a430685cf1ece 0x3f8a08dc11b0c33 0x13dc00884830262 0x16642d484eb0c0e) (w 0x13de0f48ca08907 0x186428f84830235 0xd9408d448389ee 0x7a42d286670baa)) (q (w 0x29fc5b0411b8906 0x46e0f484830236 0x1e221b2c4f51fb1 0xd1c08d44838b9e) (w 0x46c2ec8e948237 0x76474a411b83d2 0x302227bc5d9068f 0x10c479b46198b3e))) (q (q (w 0x20c4a646678d6a 0xdac7924b619196 0x164861436b8e36 0x169c7a6471ba13a) (w 0x5da0d0c60d0342 0x32ac4ce4b758dda 0x6041ad8388933b 0x2f6e1658d3a8713)) (q (w 0x2fc61ed83dd0a99 0x30264b6800312d5 0x10ac0fb81fb0ca9 0xe7260ac9110dfe) (w 0x1bfc1a1845b1d3e 0x37545fc439d8856 0xcf44314bf99ff2 0x305e00780090026)))) (q (q (q (w 0x4c1a58d4f0fdd 0x248c60b800f0012 0x3c1a28867105a 0x30f670d80130012) (w 0x30f448b8a9d1239 0x8cc8764917923a 0x1dec5df8cf11ff2 0x1cac45c87ff0fd6)) (q (w 0x305c1ca870905e6 0x219438286f11246 0x19ec343891f153a 0x7d448b89150c6e) (w 0x2444416890903f6 0x24741a28867165a 0x3e0098009001e 0x1c0c09b84591e39))) (q (q (w 0x16ac77744598a22 0x3b407a812490cf 0x39fc1a6490985e6 0x245e07690629223) (w 0x153c05a84c7035d 0x7ec0fa8b649247 0x7ee0de8e4083eb 0x2d9600783491239)) (q (w 0x184260bc4bb0875 0x323c3ed4c3d8bae 0x97a637c2f30faa 0x169c29d4c879ffa) (w 0x323e2eb8c549913 0x1832655c49b0c19 0x50c7914ce18b2e 0x340e2d38d0299f7)))))))) (q (q (q (q (q (q (w 0x2c5a68bc1431321 0x17ac2ab4b178262 0x34ee2bd872c9a73 0x32426a1c0950319) (w 0x32467ee863b0526 0x2a862ee81d31541 0x14da0f5c50103d5 0x416c70f4d4f821e)) (q (w 0x1c452a4d618c2e 0x1fdc51b873080e3 0x35b651b90ea9acf 0x2bd451b8c372049) (w 0x318e0e08c62986f 0x148a6b6caf51ad9 0x2a965538a2b154a 0x35f650b834512c1))) (q (q (w 0x35fe26b85870c09 0x3e1a6c8c43106e1 0xa2e13b828b052e 0xa2a614c22d1851) (w 0x13b40614d99953a 0x35b48a44dab815a 0xc246cc821c9b63 0x36ce3838b6e9b33)) (q (w 0x311e26e8c4718c5 0x356116841701a9 0x43c29b86df0e09 0x366650b8d990072) (w 0x285a6dac2d114e9 0x276c6be8d990696 0x157c26188369afb 0x1bfc2888e090aa6)))) (q (q (q (w 0x16c42cf800a9b33 0x36ee2d18ea09b73 0x1a12474c61b11d1 0x71c5db4dcb8972) (w 0x63c62e8192976f 0xfd624383f498bb 0x34c26e8c1bb0789 0x178c41b4dd78b9e)) (q (w 0x353e1ff8d4e9bdf 0x2c6a703c59f0a69 0x197430b88ed045a 0x2c6c1f58c6e9637) (w 0x43a258dc2f3204a 0x42c6444e0f8812 0x1acc157909a9913 0x1d2270bc0a716c6))) (q (q (w 0x297c1ea89a70972 0x1fd401180e9008a 0x2f4c5ea88d10b26 0xbcc5aa8c2f0782) (w 0x87270fc3950e12 0x39c8404e2b944a 0x39060418c969c6b 0x154a722c6911f09)) (q (w 0x11f42dd4e478256 0x171c6e64e6388e6 0x3a1e0e08b609cff 0x363e6c784250015) (w 0x157c25e849b1b9d 0x162c47585349d17 0x15ba747c51f0ae6 0x13d4526456f8806))))) (q (q (q (q (w 0x1fd2526c60d0c26 0x105c32f822d1ce6 0x25444ab83bd0d3a 0x297465c86750ea2) (w 0xb4c61789610de2 0x238476a8b4f0376 0x257c2b185610b36 0x460c6e788cb129a)) (q (w 0x3a2c274850109f6 0x15cc1a5892509ea 0x269a1dec1d3149a 0x258476a8b4f1cbe) (w 0x1844593895f0b7e 0x29342b983bd0f26 0x12ec2a743bd83a6 0x1e4e08381508ceb))) (q (q (w 0x44fa492cd671ba1 0x46743534a4d83ce 0x2f02273c07f09ce 0x171c57888e1037e) (w 0x386c38289610dbe 0x270c1de89531daa 0x2afc116853d12be 0x104458683329387)) (q (w 0x191e3248647044a 0x255c59689c312a1 0x3852324ca9d169e 0x4ec5f8495789f2) (w 0x1f424e1ce090282 0x3f9a3e8c7eb10f2 0x160c1484b0d99fe 0x2fc65c985fa8523)))) (q (q (q (w 0x2c421e6c2f90799 0xd244ae4b118bd6 0x23143e888c09b9f 0x1ab441c47d18e92) (w 0x288241cc36906ea 0x164132490b9216 0x38272fc64f0ca2 0x13c472d40e181c6)) (q (w 0xb7466e8f3e81c7 0x3a2e0ae818c9ce7 0x1bba74ec30501c9 0x35c06d85510ad2) (w 0x366406f86ee81b7 0x36c29a85370ac6 0x36e30d86ff0a22 0x39ea06fc6ff1b21))) (q (q (w 0x158e41b85378d12 0x10ea06dc00701b5 0x155a2b4ce391d82 0x3972377c1430e06) (w 0x1c6c21c4d918e06 0x4c46984d99a13a 0x12ec5218a2c9cbb 0x1bd472e44bf897e)) (q (w 0x290e37a831a945b 0x1bdc4b089a11289 0x32b272ec6490de2 0x352c7184ea18b7e) (w 0x3a8e01283d09c63 0x39a2755c1311a0d 0x2742554e6980fe 0x2e02760c3fb1d67)))))) (q (q (q (q (q (w 0x1abc2f38b818df6 0x306e1f18c1a9d97 0x2952663ccc70e95 0x10c2114ecd80da) (w 0x345a76ac44f08ae 0x134c2fd4d178392 0x3fa42914ee78b92 0x3b4e21b8ed29dd7)) (q (w 0x1a7c50d90411049 0x43c6714eef8b8e 0x3c16087904c99c7 0x7960f282ed0195) (w 0x154258ac10b1629 0x35c1ed4f078dfe 0x35e5218d83158e 0x182a521c2ab0f99))) (q (q (w 0x167c6034ac783ae 0x360e2cf918a980f 0x2c4252ac4f914a9 0x45ac3aa4b118df6) (w 0x35c5724f098e2e 0x7e206bc5111952 0x1c2478f41f9872a 0x3cc5b88bc29e2b)) (q (w 0x215c553885f0ef6 0x28ac51b8bfe96e3 0xd4251840a97ff 0x3c961a589409e33) (w 0x1d6254bc5c7152d 0x1c23acc357051a 0xe7c83e407189e6 0x4042279c1c905b6)))) (q (q (q (w 0x310c0d64f27844a 0xc06180815d0666 0x3c7a685c63f1a15 0x35ac7774f1f837e) (w 0x286c2a483eb0a16 0x211443c8e210c5e 0x171c45f88c11456 0x196c66584170c2e)) (q (w 0x3bbc1f5801c8c5f 0x152471080450a16 0x196c62d8a1b1732 0x28ac2e384170c5e) (w 0x21e440c8845117e 0x379200ec6171182 0xfca317c4390986 0xfce2948527091e))) (q (q (w 0x423243cc51b1685 0xc7a5a1c701086e 0x34da1bec21706fa 0xc4994b998e02) (w 0x3cc5224c5b9262 0x141457d4a458eee 0x28543bb88f295f7 0x27923bbc9d712ba)) (q (w 0x2b1269bc9d70006 0x11ea5bbcbd116ee 0x43726b5c0ff021e 0x37426f2c5970b46) (w 0xf642304e2185a6 0x122c5704eef87b6 0xf141e08731054a 0x17ba797cd791a4e))))) (q (q (w 0x3daa2f7c47308ee 0x376e3438e7b1bb6 0x323a798c6d721e1 0xa1c3954c8f8df6) (w 0xfac2274287877e 0x19b43f684b30d06 0x12cc86d876287d7 0x142c2868ae107d6)) (w 0x223c70585490a86 0x1f343e787c91f52 0x1f5ca5f145e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,16979255381),(5,119860593524869),(7,1573027),(8,119860593524871),(10,119860593524883),(11,1139532216055480348),(14,63639366473739561333462656788430659650),(20,954878033323925636),(21,515044718533180521813973803150),(24,7674732831760427630725),(27,8449626715836416032917),(32,56494339979131811446129347815173931014),(56,7564070381716679786631),(61,923348437818286213),(66,1013430876330598560),(87,9335079439123485098071),(90,67102983767830900373586054),(103,3099179117818564100100),(105,1270064574820999191),(106,257522661221276435718452092950),(107,9187478468785342161058),(108,1491011),(109,69823915677937124003561619),(110,15385134050509878386741),(111,127008962699471),(112,42208100642526010719019357406294679707),(113,125907840344240),(123,1918587496001439842308),(130,959366236768223379),(140,1720444882952609847),(141,139103322169537),(146,6287759922768338584462920419164164),(148,824251100920053800),(153,38386863152510234679238678),(158,122060220588179),(162,968389382095954055),(167,1139527816666431645),(170,626467483461876804168786804881),(171,11437553318590417379350),(176,66196437058138960729112723),(187,117112082899092),(193,255041945254959779763485745174),(202,2695489),(203,7674638251220450508936),(205,8228238735114278961292),(207,38387195225417763256680495),(208,68010268667063352847196306),(219,999903581216817175),(234,106115624304785),(240,62871263923449768778539150),(242,936854835097075848),(245,123709823656081),(246,421967749017621098016838501415330152333316),(247,250093206785087918140614320157),(248,31133566480215799031472148),(249,218259904036963),(250,125908377215139),(252,96718751479049957876768785),(253,12986944728737324965905),(262,10773348923201055662084),(266,1040457422299537541),(268,7563957791726800871560),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(277,28412966863738020437499911),(280,136349240819719),(282,10847144907794660253702),(283,10847144912193109417990),(286,9371765736939972976680),(289,819750800968704134),(290,1035923583082487942),(291,1035927981128999046),(293,792375319292019492695744782373),(295,15503483006),(305,30528992889953937791459348),(306,100067437764742),(307,4612167960768899620905),(308,125732122554547016065908743),(309,8486204891529061244949),(314,38085074311363111413989420),(317,9335083936125573103778),(319,102266259734690),(323,114859759342613973703311405),(324,1387168612171005997),(325,139653413183653),(328,37782510954693660795731988),(337,8191340761509778399382),(340,3984960646211910934569),(350,67103500285673813031698580),(362,1176501089039917271056484411686916),(364,15975335260535250034708),(365,869296994543485073),(367,5152286701149666038394332898271368),(369,628940642424331268322118254734),(370,1720444883154198590),(375,1139540462795194525),(384,4989982851225372839189438702731408),(387,38386863053418397889200148),(389,228702781161520),(390,1387138925356941332),(394,128150748948012475185659933),(397,1108007568553976006),(401,38388006895679902000422967),(407,720658413684662405),(416,10957834409674621231145),(417,127008023060627),(419,123709957939393),(423,1117016416606322848),(425,15237452002731508555814),(426,15975429841075831193626),(431,68010268640025811493200008),(433,1639378441399271468),(434,123709823754433),(436,869298643609600157),(437,9334921800491271078035),(440,1108012517295775942),(441,1071983718800367782),(443,139102986444973),(446,9335083925129450070164),(449,9408843893572164190248),(451,1135012671898681500),(452,9298154414233064145051),(453,19647332212727234408218646),(462,69823399128566814393819298),(464,12545173129390964776980),(465,1148557008100139191),(467,115465919361872275654205518),(470,1148522920622260386),(471,9371981930072179581093),(473,1711436586065502237),(478,136904298627124),(484,1031441426817859781),(486,2150098842696874520912291057254404),(487,124804368744580),(488,262473514794756239832910438404),(489,123324527485173324740878398),(490,2535563671855190644012429787316228),(491,30226798351064124178899015),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,224307217989731),(498,1013430326977495200),(501,2531928083851478387790137178115815679361680102771778764844),(504,7261835529744121302002566739337220),(505,6896266878942124277306173086023684),(506,11953940565911451246596),(517,954875284611965060),(518,1026932878649892996),(519,67102135271651103980306574),(528,103669226418631032005124134),(529,12027736550504854511622),(540,963883583378350214),(541,1035941177416278150),(542,1035945575462789254),(543,1035945575865442438),(547,12986944728737795022865),(550,309516143240291881925116239910),(556,8486470664937690030214),(564,76472675419212386325897270),(565,881506398985872185223708745764),(566,1148557009845133495),(567,9408695262138332397718),(568,15053020595190753755202),(570,923326993851793540),(572,1148544912331382946),(573,932334193106534532),(575,1148556458747240655),(576,986377388634980484),(577,139103322202327),(580,1585320401457225760),(586,31133049908330788611571716),(587,126035128835749417312296977),(594,7859114702455671259283),(602,114362699792519),(607,1148539965200277711),(623,831925025839625061987854589985),(624,262472305868950137102397882384),(625,762603104460553606615871422470),(627,7637857377803532640389),(631,99135754568056224505733137),(633,58337201673477412225163406),(635,123709488177345),(647,11363649242107862032389),(654,1116972981668618372),(658,110620808131337928653201454),(667,127008962617540),(677,15237433991083321770006),(679,122060220711062),(682,140202162593927),(686,4564012633351515192301978322608263),(689,8523427206229543993549),(692,631423777459952433327421112520),(694,26297162171439285639913479),(695,1031448024021835924),(702,9335047913926496157736),(711,423327881523802620236784059633297164222470),(714,76473634906643487004221587),(720,63473212966837899587181743815665393708),(732,140204712886445),(759,1144037465621446861),(780,140202431127709),(782,196266382622740),(787,76472675527316920062967965),(789,66498779238544706290983045),(791,631424986976031819071848169606),(792,8117526769664624165012),(800,8191286718314249896081),(801,8301967182756507205777),(803,59487942816509131244698801465704898658),(804,136901278269492),(806,1022571721747150195295640870967),(809,130857387475110),(811,13208364209366676987945),(819,1148544913740849359),(820,539799287857172058024212349070),(824,74357719596934550942761128),(825,21104030009139818081447655068085469228),(826,999917328803684502),(827,1540282755446136851),(828,216060880781411),(833,1639370194458083372),(834,1648386740299874350),(841,136352931922057),(842,1139540462392287380),(844,76472675581357917373481117),(845,1135037413527748780),(849,462804624196584106184806590227570263031828),(850,1648378493358686254),(851,936835043887792261),(857,42207532655818064223487422742362464392),(859,67405252188283597323616392),(860,72241841050086835198623894),(862,1112493574183149725),(876,123709823778973),(887,999917328870719671),(905,37783433354946639397535773),(906,16980418723),(909,140203236565127),(911,1148553160883421371),(913,1144045712428294318),(921,62568921720526574835605640),(922,15975348768584748933125),(928,210474592351280099663320088581),(935,1139547059999383758),(939,140203706269886),(940,105016045478050),(942,1751936540138848260),(943,8191210140627708854419),(944,1769950938648330244),(945,1787965337157812228),(946,1860020734655873062),(947,1751958533056086060),(948,1823994134176776196),(949,3318039),(950,1842008532686258180),(951,7748447747163028619411),(952,1878069770264682516),(953,136354543141024),(954,31133308234815862091358230),(955,9298276022417515315250),(956,1769972931565568044),(957,3547445),(958,563000536660877332),(961,1139546510780170408),(962,3481873),(963,15385134030717125541914),(964,139103322226907),(965,3252501),(966,3318037),(968,3252503),(969,720662262109503621),(970,139104060145843),(971,9335183041157240832201),(972,1026935627428962436),(973,3318043),(974,3350811),(975,2629917),(976,93997782959210404992327709),(977,3514653),(978,3547421),(981,14315123785353289572356),(982,3252517),(985,3252519),(987,3350823),(990,614073270296196918405652258838),(991,3481897),(992,257515709381291302889053274120),(993,3547433),(994,14352044320389790793794),(995,14499618272979467206722),(996,1783483730447679532),(997,136901278089268),(998,1819512527466643500),(999,1842030525603495980),(1000,314473646274736963220564008998),(1001,115758705980227952252215369),(1003,7674624745369370738828),(1004,103064763508823717417771046),(1007,3456759802610970310560007358970267057571020804),(1008,1387137825644060713),(1010,3137847),(1013,3547447),(1014,14942340130748496445506),(1015,756685010740740136),(1016,257511175503540295367743766536),(1017,1026900988382969956),(1023,3547457),(1024,8117526762517664342163),(1025,4612172460519632535584),(1026,29961965646353113902888719171839629873414008258626),(1027,886396201694690895436865437737),(1029,34730280319139297086324912641604296846),(1030,8117414157133615865989),(1031,56826647007791321735487001621160362056),(1032,89464347903048400192700433),(1036,3449161),(1037,3481929),(1038,3514697),(1040,125359158239381),(1041,981897982156275784),(1042,14610298737421724516418),(1043,1878068121400131634),(1044,421971238626495623837783361260723659489286),(1045,954843394345042004),(1046,864771401797632064),(1047,117110270566547),(1049,7261914757906635710466344683380773),(1051,1031444175731146949),(1052,623991603678498999639297245341),(1054,140200551743650),(1056,71939794157203906228519044),(1058,3449175),(1060,314467903397401870129397424169),(1062,1134987379439861884),(1063,1139531664957227170),(1064,1860056471401119795),(1065,1143994578694602878),(1068,9372022455321329352886),(1069,3514721),(1070,65894242622850078675615876),(1072,9335034403677772824780),(1073,819735405523927094),(1074,1035908187637710950),(1075,8302034745000006516893),(1077,126034501659974905484714052),(1078,3121509),(1079,3481957),(1080,1071986467646447789),(1082,33249260523574189116170278),(1084,9076816019291618295955),(1085,3481959),(1088,8376949633909195151592244694401028),(1089,89462466222551896017911816),(1092,139102919499976),(1098,9408978992213727133853),(1101,107598382910851808959569961),(1102,1860053722890649650),(1103,15385052987364913618985),(1104,127008694149255),(1105,140202632405182),(1106,1139534415078768788),(1107,6247244621162274576897000062631940),(1108,762603103169222970812420751366),(1109,1031441426616492168),(1110,136354073264332),(1112,1031445275242299525),(1113,125909182521477),(1117,38386973832963681350492182),(1118,102767845067537494347259986),(1123,10804756496),(1128,2398355982999064150038),(1130,10134519862),(1134,136351724003460),(1139,38387453493361538668937248),(1140,1040457421293019302),(1141,81919253839900),(1142,13134545706772720951337),(1149,9408979001009820156061),(1150,140202833838225),(1151,170977615298596),(1153,38385793097221178457899044),(1154,1540282755714834454),(1155,129757741613093),(1156,6287759928510883833112947195027462),(1157,38388006882169101574660118),(1158,130857253478605),(1159,1540300897656692758),(1160,614079015092353729869428998292),(1161,127008761110703),(1163,14647097636781151133702),(1164,959359089606967336),(1165,13134568225872583925796),(1168,1130524467044843668),(1169,67103315809224227145515142),(1170,37782916774043986040168465),(1174,484579372508127609298420768501293839138852),(1182,130857723043985),(1188,32039670540121858879045636),(1189,3099179116718851170310),(1194,1148557007630278818),(1195,923334141616988300),(1196,4575283464424686755886),(1197,107598198429891477224464425),(1202,140204712960188),(1203,76472675441733133644497041),(1211,3173137230899041058820),(1215,65803925514002631188525785215066701853),(1216,123709958095055),(1223,16710983744),(1224,549700692145365843807141281937),(1228,169330361147428),(1229,140202833838287),(1230,846779399838072838405339791364),(1231,8117526758669507674244),(1232,115457101809195093984813111),(1233,1139540462392541341),(1235,14093884498192558989367),(1236,2398315447853504561184),(1237,11437553313092724973609),(1238,74356280566225577106915463),(1239,3800421137435417001991),(1240,572025877857476637),(1242,136349240836228),(1244,7047444454062500708488),(1245,1441205211435089949),(1246,257519336601526065335468851208),(1249,9076838537839242395780),(1258,9076870067984168173734),(1265,257520848090887012944982867976),(1276,557139516457713711605821350021),(1277,124825428261900238379884582),(1282,15237573608719084118071),(1287,9408654724793481052317),(1293,12618036868861838114889),(1294,12618036870511105556559),(1295,15975348768584749072392),(1296,1720444885033271358),(1297,1540282755446382614),(1298,6383316631413488566420),(1299,114860497212369227316109380),(1300,68009752131199995640807559),(1301,3416421),(1302,136904097620183),(1303,3383639),(1304,1031448572972146821),(1305,255044061059611549399232200712),(1306,3383607),(1307,3416445),(1308,14056855885013754445856),(1309,37783433354953239219109968),(1310,38388006945224996063715360),(1311,8302021209458690121872),(1312,130857387319462),(1313,14905469169393964777511),(1314,68725181423645),(1315,107598382910852910686052425),(1316,37783433323425292444385353),(1317,1116968033194614833),(1318,15101296785),(1319,1540282755446104086),(1320,138003474981012),(1321,1139540462862508180),(1322,7563885725885284810887),(1323,9371810785588281720979),(1324,1139536614907257008),(1325,1148539965200285846),(1326,17114521810),(1327,3383679),(1328,38388006895682650913644599),(1329,6936791011218812985484),(1330,1013428127551529110),(1331,959382182840926341),(1332,968391031363379333),(1333,11437373169107428777991),(1334,524328),(1335,1067469668241670228),(1336,139104798736604),(1337,106115691282594),(1338,14905446628856175190060),(1339,3416349),(1340,2892061),(1341,140204712886460),(1342,120960574963893),(1343,139103322153120),(1344,16980386005),(1345,262470492369558262365773406226),(1346,76170591758968490734878868),(1347,1108003719927685270),(1348,1062963875161890992),(1349,311994441502525245713119985710),(1350,29319919527919614859411478),(1351,3137889),(1352,905311496099233927),(1353,1544781406935744532),(1354,21103644591356310488466182758950354988),(1355,124834577955048838641868832),(1356,123705125666952),(1357,8458527442285725221245236665458724),(1358,2040039),(1359,118211594469559),(1360,123708950937735),(1361,3800484176835083935785),(1362,1032473428561973810413603160100),(1363,3416405),(1364,29319919527918515348176916),(1365,29319919527919614859722784),(1366,2892097),(1367,1445708813008764960),(1368,2629941),(1369,1391648023146528800),(1370,1040449725517078678),(1371,3449173),(1372,1148541614467727495),(1373,115465033918161135642271766),(1374,1013427028241260745),(1375,426024),(1376,140204713017532),(1377,999917328266346631),(1378,14093884496543291547703),(1379,1013431976714698897),(1380,257520848017014461657402974216),(1381,262474421489161483201370275844),(1382,2629943),(1383,855770251199168654),(1384,19647332203720035019259924),(1385,122406174444905658178486278),(1386,990909029768831124),(1387,999885439275024526),(1388,123709823721632),(1389,756686656652083240),(1390,136349441753140),(1391,139103590645948),(1392,262470492037476332793191841836),(1393,7933005284632488460420),(1394,120960709206164),(1395,314467903397401868480129982505),(1396,1878047778421514260),(1397,139103723847767),(1398,172881056756032506483387056553678235385860),(1399,136902083084342),(1400,139102516822173),(1401,112713432350856),(1402,3416373),(1403,30527775301251286213984297),(1404,139101979771037),(1405,4612077878327770497053),(1406,31435871731117794429165575),(1407,25692699239112873404039188),(1408,3579078225700204052500),(1409,74357719596934553090506952),(1410,8486484173537817460935),(1411,3137857),(1412,1148557009710989502),(1413,3514709),(1414,2150175607069896720337866682720260),(1415,16710631478),(1416,1148536115432800413),(1417,1031448024156020871),(1418,1013427024684040328),(1419,15101255878),(1420,3383655),(1421,31133566426180849974550569),(1422,1026937826452086931),(1423,139104194699472),(1424,9335052421375286984858),(1425,1139534415682732237),(1426,1387164214258737193),(1427,17114603728),(1428,139102651064477),(1429,1139548159779184797),(1430,2040023),(1431,1013424278723928224),(1432,9224371956933029240979),(1433,1108007568553951367),(1434,1071983718196174983),(1435,85838345315523856779345932),(1436,2398355982999265525792),(1437,196271215165548),(1438,169882936098908),(1439,4612235508163019046932),(1440,1711437685778554909),(1441,1040455773166428295),(1442,959379434061930644),(1443,905311496099233937),(1444,96722773445804001282564161),(1445,38388006873149807222210598),(1446,136903425425460),(1447,16710549556),(1448,11437553318590417354790),(1449,226503757905952),(1450,4685765758937930711072),(1451,3121473),(1452,4612235510912603635741),(1453,31435797800010367656861704),(1454,945824577910268267328631742508),(1455,314473645795076575260729335840),(1456,810723254305456144),(1457,628941247698974383220416757902),(1458,163),(1459,176480005865564),(1460,112713432334472),(1461,117111747321992),(1462,4612235508163019161636),(1463,37783433305389451108974621),(1464,1589824000480419869),(1465,274854729019115366590001463342),(1466,117111747141780),(1467,314473645684364581773125361719),(1468,1724930340168548422),(1469,2892105),(1470,257520848017045989606123896840),(1471,257520848090832965900962103304),(1472,1148557009174118615),(1473,38387896201690914952200230),(1474,130855843782823),(1475,139102919516317),(1476,968371786755506323),(1477,1139514621721690274),(1478,3449129),(1479,487326723563171989179483495448406659973190),(1480,229256563998812),(1481,194072191909980),(1482,4612235510914415722528),(1483,169328482099236),(1484,1040435979809603719),(1485,13134635782615975370788),(1486,12618144956902162448454),(1487,1117018058960478249),(1488,118209647976595),(1489,127007486189744),(1490,1396149973036736550),(1491,1139514621251829917),(1492,12618144956902162350131),(1493,779215654804922503),(1494,38387896215219308503482400),(1495,628940642424331266672850813070),(1496,31133566511758590756855849),(1497,3121495),(1498,3514711),(1499,122060555919507),(1500,89464348029142593159110694),(1501,93997782959226897801060393),(1502,4686035998007800537158),(1503,11437553318590417379366),(1504,4685896368825018138656),(1505,12544222866021097578525),(1506,208915733127260),(1507,62870636653085369849487496),(1508,107598124629397786098835497),(1509,194068164886560),(1510,3579091739246523301920),(1511,1531274456545656883),(1512,1540282755446382662),(1513,2398355981899552555040),(1514,2398355981899552522260),(1515,4612235510914550038560),(1516,15973613741),(1517,17614096561584327188257083269163917359),(1518,1135037963283595468),(1519,1148555905367113890),(1520,4612235516959917473824),(1521,28412966863738020437475350),(1522,130855776870576),(1523,135254628819094),(1524,12544240884268099321929),(1525,3121493),(1526,567044848352607465658708041748),(1527,9408839379524223475862),(1528,4612235510914550038608),(1529,1148555359436939483),(1530,14020088513049064480837),(1531,122060220784775),(1532,255046176679795871702692831273),(1533,123709822853153),(1534,37783433354950489835978772),(1535,15385147566807795408964),(1536,851279847053607069),(1537,208915598639187),(1538,1878069770264944708),(1539,9224371956382871208093),(1540,1139528367697477686),(1541,139103590695076),(1542,15384967400829044949012),(1543,17114456239),(1544,11400659830442998251558),(1545,4501446951832146821140),(1546,127007083225174),(1547,1035942826683719814),(1548,1720444882952634419),(1549,12544222866021097775177),(1550,13134536697924534214661),(1551,17114456257),(1552,1112510068535361684),(1553,1148553160883396798),(1554,139103590645928),(1555,12618144956902162473030),(1556,11437445226701668032534),(1557,1031448573777313925),(1558,1540278906014556182),(1559,4686035995257544826912),(1560,89464237222577360865640456),(1561,1950114167680049193),(1562,31133566489232894025179177),(1563,15385147562958699012137),(1564,1878069769794920477),(1565,9371909852130196578344),(1566,1148541614467711136),(1567,7748434238013413949587),(1568,107598235323386772274356229),(1569,113260906021007),(1570,1927609366165757972),(1571,29319845655362829721796625),(1572,29319845686888028522807328),(1573,609136020754357694537387278470),(1574,140201625485474),(1575,9076870067985174544455),(1576,8117553784115428565140),(1577,1396198901304148006),(1578,1108007568553975958),(1579,123314344747334449559576642),(1580,12986944728738600427593),(1581,1139528367697362984),(1582,5111711971772587458231506138464396),(1583,41875144472763756836151099224833032332),(1584,8191075030989150511246),(1585,1441205211434917905),(1586,973052910991602402545413726274),(1587,7674764365205163180177),(1588,37782916814591228576940105),(1589,118211795779732),(1590,120960709206197),(1591,93393320049403090404974596),(1592,9408947493957323702462),(1593,12986944719391476154397),(1594,4612235505416387600413),(1595,15973589168),(1596,38387232159450403762200638),(1597,2109625644049759195789689912344598),(1598,12544348967910376710164),(1599,936844940499099784),(1600,11806488200064071442464),(1601,123705796321361),(1602,66497856833787026402869393),(1603,257522055577684927996519284744),(1604,123709353918621),(1605,515045625780947561594479673489),(1606,257522661627167870579594543126),(1607,1148541614467752086),(1608,567044850418962585529831628948),(1609,314470321470415540720478142508),(1610,1139527817203302557),(1611,123708548612232),(1612,837766849014022289),(1613,31133234447846165530722324),(1614,12617996332615759978518),(1615,123709957988512),(1616,123709488234656),(1617,123709488226464),(1618,1013424279126278301),(1619,1013430327111319709),(1620,120960574963845),(1621,1013431975976476832),(1622,14899929286),(1623,9224227824150620029085),(1624,8117414171977224265876),(1625,139105000005820),(1626,1108012517093875847),(1627,117112082825397),(1628,140204511650014),(1629,118211795779765),(1630,114362699776145),(1631,1013430327111630998),(1632,1148541614467629206),(1633,1031445275242807497),(1634,1441187617906696224),(1635,115465919361883271307444302),(1636,74961075566961964667256977),(1637,314474552969101674194794111049),(1638,1148541614467727510),(1639,8301827554674377588872),(1640,66497856797758229383905413),(1641,4685909893919564873760),(1642,1116971876787560489),(1643,1148544911525945506),(1644,125909249663177),(1645,120960574849181),(1646,1139516821281816738),(1647,4612068869479382556701),(1648,1013431976647631008),(1649,117112082342021),(1650,1720444885033402430),(1651,9408947485158747242658),(1652,93701159967618915289718806),(1653,1130533264211607716),(1654,136354543165644),(1655,1148553159809269922),(1656,1396163717401862163),(1657,15827743311141397766173),(1658,12987079838376621506589),(1659,3099219652963989602310),(1660,9408979010358152020125),(1661,1148536114761842854),(1662,9408956492909435797708),(1663,14647106643980540108804),(1664,108202698242201285109932073),(1665,1013428127954018461),(1666,1139527817807437981),(1667,110510986133649),(1668,1148536116574019785),(1669,59485508650031222213458178638443257922),(1670,7637857366808617689224),(1671,136354408882380),(1672,9335169512216416821431),(1673,15385052987366054699085),(1674,125909249695949),(1675,67103315912816914985099409),(1676,1148524020469465248),(1677,120960574963869),(1678,123709488177287),(1679,25503432811),(1680,4624934147632914851794182187778205),(1681,208915598762076),(1682,118211393142934),(1683,208915598639163),(1684,9408965508355497582782),(1685,9150580475938649784477),(1686,136353871487108),(1687,14094753694022032171055),(1688,1108007568822427798),(1689,1148557008100319415),(1690,37480722203628425615786028),(1691,139104865665236),(1692,9408947481311798935702),(1693,1711436586065551445),(1694,28317776302992558027903688022702974432708674076676),(1695,1387155418165714973),(1696,71637304308265030409142420),(1697,56825896815999337094086801),(1698,4990042279903893563866238705385620),(1699,1148547662855405744),(1700,139102516814029),(1701,13208337187768711176199),(1702,136902083084340),(1703,117112082866309),(1704,1396220891536703526),(1705,140203236393136),(1706,13134568226422474448964),(1707,11274813480),(1708,1639370194458026028),(1709,968378385771675814),(1710,136902620020800),(1711,16644579382),(1712,886461786031288140784654999584),(1713,210015244607582),(1714,519972560299795235629690440237428496515116),(1715,176480005750876),(1716,140203236507838),(1717,959380530956247174),(1718,1878069770264682532),(1719,29318849481636657039179805),(1720,99135754568059523376398344),(1721,108312969494662),(1722,10920940888539839766533),(1723,1026940575633997924),(1724,114859759342597481028755488),(1725,1148555359436914878),(1726,139649050722388),(1727,12987070831176427577376),(1728,1720444884026400827),(1729,8080633258976881049740),(1730,1148557009711014095),(1731,140204712624301),(1732,140204712566957),(1733,932341890627543180),(1734,127008023109777),(1735,8043748802220925706402),(1736,122060220809399),(1737,269902968788186869195566759980),(1738,33551602663459632861003820),(1739,14905446628855839596585),(1740,9408879935014238273736),(1741,257520848090832965900827885576),(1742,4686022485558174400544),(1743,9408956488511255027847),(1744,49186425787276915460773513362661474312),(1745,12544348975607361216585),(1746,38387453479834795660148768),(1747,1139547059999326365),(1748,1139540462862303419),(1749,932333093527847048),(1750,1117010918779699332),(1751,31133566412661804285370376),(1752,2535556243913055545270637286424598),(1753,75864707303714712369528861),(1754,122105418783589787157012497),(1755,1117003217700716560),(1756,995412629462950021),(1757,123709353992352),(1758,1720480069539577939),(1759,1040449725382860936),(1760,136354073288905),(1761,8412674679794329354372),(1762,123314344747336099095494722),(1763,76170591772475986719899784),(1764,139103590383803),(1765,1648386740300013614),(1766,4686035998008270356512),(1767,12953485364),(1768,1441187618107924497),(1769,68916815457832183499653268),(1770,2941239),(1771,1108009218089869462),(1772,122408425186410819356295234),(1773,9335092958719869878472),(1774,1535794549719973938),(1775,8449626707038980866180),(1776,3579091739246523187232),(1777,1139547060267884750),(1778,8302030245798761267240),(1779,12987070831177568526368),(1780,12987070831177568362525),(1781,106115355779234),(1782,9297978721614351212598),(1783,8449613206687674122437),(1784,936861435924906117),(1785,8080520668986196787340),(1786,1108003719927685321),(1787,74357461319984127709347974),(1788,110514207334535),(1789,15436906723),(1790,114362699792517),(1791,8412670175095459225798),(1792,13023869716791220813832),(1793,38386973832974677137661972),(1794,29319919527918515347783700),(1795,986405430476644500),(1796,8523395679379461947524),(1797,1720444885033402462),(1798,9408947493956048142481),(1799,567040919343837847599174451333),(1800,66498484090639526938181777),(1801,140204712829133),(1802,936844940499099788),(1803,42207532655818064186526375102639046791),(1804,6493974569610130817159),(1805,2089209),(1806,871608923411475773052359835680),(1807,314474552821352054828417941533),(1808,1441187617638162449),(1809,120410818699412),(1810,1067478469435760772),(1811,12101960372664677203976),(1812,32946918275626545650696196),(1813,445709195115306919975552450692),(1814,1878069770868924493),(1815,11437445232199360462895),(1816,886458763716739102561779728391),(1817,12102005474083973177412),(1818,1387190605624811561),(1819,7674638256168252850309),(1820,140202431144134),(1821,8412683654553561759844),(1822,1148553160413692102),(1823,1076486768202145926),(1824,123708548612241),(1825,123708951306400),(1826,112713432170669),(1827,1108003719927611539),(1828,92369111253032),(1829,1139534415078654100),(1830,139105000005852),(1831,1117024113858846924),(1832,15827720793143261036564),(1833,13171389646529085603860),(1834,1035941177416278153),(1835,135255031472338),(1836,125907840303268),(1837,125908041703600),(1838,945861454759803814366654505012),(1839,9076870067985174675633),(1840,4686035998008270110749),(1841,1135030266232430748),(1842,4612122919274464043040),(1843,7010550965915685666961),(1844,950370033166598281),(1845,756687760258048040),(1846,37782510954696409709019158),(1847,9335178527112722612397),(1848,990912328840544404),(1849,1139536612759576738),(1850,125909249466541),(1851,31133566520768538924982345),(1852,129757876101284),(1853,129757876101316),(1854,1108003720128938134),(1855,4686035998008136097824),(1856,12618036868861838041110),(1857,1148557007496159389),(1858,9408979025201693687970),(1859,54406716727423259914960929),(1860,15200585535083281694728),(1861,6936818032816577216652),(1862,129757473218736),(1863,7859258800048003850292),(1864,57128128270896396512624776),(1865,12544240884268099248148),(1866,123709957939360),(1867,169328482099220),(1868,123709958095041),(1869,9076838537839242788999),(1870,7748474768760792842387),(1871,1108003719927357575),(1872,14430027871),(1873,262473514794756239832910438421),(1874,15101313244),(1875,187470423957524),(1876,17114579119),(1877,118210990080145),(1878,15237906891035434999890),(1879,123709958095049),(1880,990909029500035205),(1881,71334740861516989099909253),(1882,1108012517094449353),(1883,1148544913740783817),(1884,8301967182757513920662),(1885,123709958095005),(1886,837764099563708551),(1887,17114521813),(1888,71334740861516989435453573),(1889,8302025743298712887456),(1890,1013431976714690720),(1891,140202833731774),(1892,1071986467646464175),(1893,140204712845519),(1894,936836693155217543),(1895,1013423728363831446),(1896,1387155418031472669),(1897,1040449725516660871),(1898,6653437518339196800118881595760708),(1899,238048629882912),(1900,1040442027995627655),(1901,8449599694789078581381),(1902,1031441426750709908),(1903,1040455223410761861),(1904,17114456254),(1905,9335178530960543547549),(1906,76473265994265715688210594),(1907,12987079838376689000521),(1908,138003609215111),(1909,56494339984085082871243868794341441542),(1910,1013431976714674336),(1911,7416320781044350500996),(1912,125908377215123),(1913,7932955736241568268438),(1914,140204713099439),(1915,129756130836625),(1916,1148541614467653792),(1917,11437553318590417354774),(1918,118209647952019),(1919,1148541614803312848),(1920,120960574455955),(1921,127008962543780),(1922,120960574365829),(1923,1040453574143393942),(1924,9408979023552426246306),(1925,140204712960220),(1926,8301958157414907936913),(1927,15101313232),(1928,123709957996737),(1929,67),(1930,4686035998008269864989),(1931,126035018141776923609833493),(1932,116561655931021),(1933,175934679687233),(1934,122060220833975),(1935,4612235510914549817373),(1936,98967322140813),(1937,1148518522240155798),(1938,138555176222760),(1939,1108012517093662759),(1940,9408654726442077364369),(1941,1117016417277452492),(1942,38388006895667805359087654),(1943,517282369375221532652647489094577858027552),(1944,12617964799720780357639),(1945,8818579612809165349060),(1949,140203236311206),(1950,2576128490155799620174094440783916),(1955,76473265944715673285705885),(1956,15089819494550180372486),(1957,1878069770600489028),(1959,9298172442926567202940),(1960,122060220211335),(1961,9335178522162974015650),(1962,86321596006535),(1963,549711270947254737214635131022),(1964,122060220711095),(1965,136349979156614),(1966,15385147558008279416877),(1969,1013406682913554568),(1970,140204712763580),(1971,123709823770784),(1972,1139534415213011125),(1973,139103724937380),(1974,127007486189734),(1975,140204712976574),(1976,4686022490505305563183),(1978,15237506058024618049574),(1979,14093884498193632993367),(1980,12544348973408069525524),(1981,12986944727637813633041),(1982,257522056684620191652565516308),(1985,237503035449436),(1988,954875284611965093),(1990,15101313169),(1991,139101979811997),(1992,257522057164172478927826354196),(1995,140202833797265),(1996,12618036865013211799574),(1997,67103426624814250410000526),(1998,1396163716931960851),(1999,15385147574503101579341),(2000,1148555359436914863),(2001,215421516141055859897210675204),(2002,1013431975707672733),(2004,2576128491667288936085707345477676),(2005,1022438075987951764),(2008,144294679032498808326202026140991415001134),(2009,8412679160296561352741),(2011,3136189716049103593478),(2012,6247229765881803170348101124898822),(2013,1148557009912447198),(2015,14093884489946423287870),(2017,129756332417199),(2018,262470492037476332790507159556),(2019,963883583378350223),(2020,122105418783589787157012521),(2021,122113314174702019078856736),(2022,99135754568063921825587268),(2023,1022632168259496368033604354070),(2025,614084758006532751171349880980),(2027,11363649242107862130708),(2029,562997787881807901),(2030,8744747577974843482260),(2032,999917325514866823),(2035,119687567288493311217205314),(2036,262470492295739760873408970758),(2037,120960574890117),(2039,9076870067985173766183),(2042,89464348029142593159110664),(2043,1108016365720846471),(2044,11437445230550093045801),(2045,2150158273491163044391432973639684),(2046,1337624618357661737),(2050,140204511649982),(2053,623989790068521251447967580316),(2054,628940642682630724100044357767),(2059,124826276812127629019258942),(2060,97020982960991158001016894),(2062,12987079838376689066064),(2063,1531274456680013892),(2064,1396214294936739878),(2065,309521886043794948981476966473),(2066,1387164214124494889),(2067,210560839303216),(2068,1035941177416278159),(2069,12544240880419607224340),(2070,169328750534692),(2071,1396149973305188390),(2072,14093884496543895789647),(2073,12618144960200965808201),(2074,32947139744644019507281964),(2076,2150098845719447346883892655210500),(2078,14020088513050138288205),(2081,208915598770235),(2082,12986944723789992796192),(2083,175934678769696),(2084,14905541226988472623148),(2085,15385147574503235821645),(2087,86321596080263),(2088,13208422760010325221414),(2089,1022569908321486752808014635049),(2090,6936696433977169444957),(2092,119687567144360528807575596),(2094,7748456756011550802067),(2095,881516070503235680685217357860),(2096,999908529421893767),(2100,115465033918169381509677135),(2103,936859236566106183),(2104,140203236532407),(2105,1711436586065633325),(2107,8302030241949530955840),(2109,14093884496544365289527),(2111,1441187618108071975),(2112,1387164214124421140),(2114,1387164214124453908),(2115,14905446623357811671084),(2116,2150158270771006118239627001348102),(2119,10920940892388331790341),(2121,1387137825308483604),(2123,89464532510089730620424200),(2124,243207025469734916),(2125,7305658333200229924999),(2126,140203236565190),(2128,123709823721629),(2129,119688268305299409180672066),(2131,139103590449316),(2132,243207025671061508),(2133,567607605098280528745254893184366885879814),(2135,1711436584052170821),(2136,8781505959233355653262),(2138,1711436585126035507),(2139,140204712976577),(2140,1148539963052458144),(2141,139103322054813),(2144,114861382656080367327944748),(2145,140203236565158),(2147,108202919607636518030991401),(2149,981897982156128310),(2151,1135026966690889852),(2152,1035947774888738918),(2153,15385039471619370270793),(2155,31133566511758590756855830),(2156,123708548612265),(2158,981897982156013608),(2160,9408979010358152175778),(2165,14020912673430140526628),(2168,12617964804669790674951),(2169,13134550211474074664996),(2173,10805313564),(2174,9335115471767049879709),(2175,92369781587996),(2176,52896740328292604724740232),(2178,6494042131851214160008),(2182,123705863176220),(2183,105015642783906),(2185,7010550964266418225297),(2187,1387164214124494893),(2188,999887088273965119),(2191,126034354081518715711144013),(2192,549700692219197857197966205078),(2193,135805055565988),(2195,9372022476213258363054),(2198,1148518522240155671),(2202,16644235396),(2204,1117016417478754461),(2205,5030594721826793161089269774860436),(2210,140204377366732),(2211,38386973832974677137874966),(2217,1026903737162039396),(2218,2150175607069896720337864199553028),(2219,38388006895682650913808406),(2222,14093884496541143916583),(2224,140202833838237),(2226,1117023562760503398),(2228,136901278285876),(2232,1384500),(2233,15827761329388399509577),(2234,1148555360577765478),(2236,125907840344228),(2237,1148554259522642124),(2239,8265145769249046364316),(2240,1108012517094318255),(2244,314474552120465865215484370999),(2246,1540340480276619346),(2250,71946493676246669305834869284285857798),(2253,3579082725450198679584),(2257,7674777876553801015432),(2258,727939573106564261282660540422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab651082ad1c15 0x3cd62cb85a31159 0xe541df8b571789 0x3cde0ae81b296af) (w 0x28b279cc5d91e39 0x76c4064a2d8bc6 0x190e0eb8642901b 0xdaa61ec1e91879)) (q (w 0x1464723436b873e 0x12fe2f384be873f 0x1a62603c513180d 0x45470746998b6a) (w 0x270e37f89c2822b 0xfc26cac66d1b29 0x7244c843f185e6 0x7de0fb839c9323))) (q (q (w 0x27e21cec3e71549 0x4fc2ae49f99fd6 0xd7e2ee835e8abb 0x352139c27317b5) (w 0x2a1c6a240d58cbe 0x202e260880a954b 0x311a3a0c0f50e81 0x9cc7d84bdb8382)) (q (w 0x191e381864684e7 0x3cba484cf131211 0x19ec4834c479a46 0xf8429087311ada) (w 0xa4c0c94907946e 0x3a8a6a2cf2118ba 0x348e29185271a46 0x383e2f890fb0c15)))) (q (q (q (w 0x1b1432882af0ce1 0x2fce38e8bf28ce3 0xeb637e83ad19cd 0x1942691d04b1a45) (w 0x1be43718bdf055e 0x391e27484ce97bf 0xf6c1ee8a9f10c5 0x1c2c2ad872c953f)) (q (w 0x13d42748d769d47 0x3cbe26b90449e43 0x3cfe04f86910955 0xbcc7ae8a751799) (w 0x148c0128fa30ed2 0x215c090811f154e 0x14146f38e05151a 0xa4c01d4e058b06))) (q (q (w 0x126c24c8c5d0326 0x1c604b80708933 0x3e4275dc59b1d75 0x97c637801f0036) (w 0xbcc1168ffd172e 0x3d0e1028f418c2e 0x208e2cb85a31045 0x19c2780c1031e01)) (q (w 0x193c10d82130052 0x39ec73c861b0dfe 0x17646558ca08053 0x19c62ea89808427) (w 0xfd622a83f508a5 0x1794151c1c70545 0x32ae2e98ce09303 0x33867b384f5219d))))) (q (q (q (q (w 0x5440d080070111 0x3b3c5508d6b035e 0x126c86784c109d6 0x32ac7a78ce10c0e) (w 0x6861a5891f03a6 0x1842260c4e9219d 0x3e62303c60d0936 0x40aa48fc5051526)) (q (w 0x2a745044a938a0a 0x35ae3308ff499c3 0x197c20b84211435 0x3384767c505045a) (w 0x28641ca85bf1e4a 0x2fe46704f458bbe 0x184a5fcc3951e4a 0x15bc64481470342))) (q (q (w 0x257c5fc89ff0806 0x3d144ec85a3068a 0x74c2e985dd219e 0x13020a3c5df1432) (w 0x32ac308860d0b46 0x6864ec814703a6 0x37dc0738cb51ea9 0x1044379861b0d46)) (q (w 0x151c50485cb0b9a 0x26dc50881831446 0x23d428283210492 0x37dc26384388307) (w 0x186c0708cb515ae 0x3fa422940e18de6 0x31e43f385cb1036 0x197c20b8ff91d9e)))) (q (q (q (w 0x23d402e80e11412 0x284407380f302a2 0x1104190853d0492 0xbcc2b6851f0e86) (w 0x47c08e850512be 0x1f642e5804081c3 0x197c20b8ecf18f2 0x3846708505045a)) (q (w 0xbcc2b68a11023e 0x74c792850512be 0x3b440c1404193fe 0x1fa457a8aa7176a) (w 0x27fc02081570fc6 0xe540a38f250be2 0x2fe41a2895f05e6 0x1060d0834512be))) (q (q (w 0x3382070ce1b1431 0x3b443ea8a351ff2 0x433c30985ab11ea 0x257c1798f251e9e) (w 0xcf44bd8395068a 0x386c50c8349132a 0x51c2e98e94828f 0x184a0a3c1d31c86)) (q (w 0x32ac7a790cf0b46 0x74c721814713b2 0x328425d90ce828f 0x74c58b8a2d0426) (w 0x25ec02089948307 0x51c4e5833d0692 0x60c4f38e1b1432 0x51e3698e508083)))))) (q (q (q (q (q (w 0x3fa20c1c07f0f25 0x325a0d0c5cb0b9a 0x3df457f44c1965e 0x57c2cd85708d47) (w 0x1fac3ff824a8de7 0x1e4e0208a148497 0x28521e8c48707a1 0x386c50a49d9953a)) (q (w 0x25ec19e8a149447 0x2cbe1a48a14945b 0x297c3b683d3184d 0x1f541f783ed145e) (w 0x171c2828fd715fe 0x7045e943d3840a 0xf4c0738d0711b6 0xd144af82f3040a))) (q (q (w 0x4cc08e8121023e 0x272c5978995072a 0x250450a89b70cc2 0x27cc5118a190b8e) (w 0x198a099ca2d0f26 0x26ac6138fbf0a4a 0x28d45178a5f1ff2 0xf4e1ca8899110a)) (q (w 0x3d241e987d5061d 0x171c28282f30456 0x149412a83be8a4b 0x3d241ca83d30fea) (w 0x171c28282f30456 0xf4e1a4899484ab 0x1e4c4f989b704aa 0x3fe212ac95f142a)))) (q (q (q (w 0x1496179865f0b1e 0x377c78181071a89 0x149c294857307c2 0x14945048ea70c36) (w 0x380c08f88f5038e 0x2cbc4ca83951176 0x257c179822b04aa 0x171c4a08505136e)) (q (w 0x1e4c4f98a231432 0x4ce09989ff145a 0x4cc115c3451429 0x95621c8df68267) (w 0x3e7412f801f07e5 0x1f7451a87bf1616 0x2bfc18987d50fb6 0x141417989af045a))) (q (q (w 0x2f8c2e380e087e7 0x28543c989f30a0a 0x38bc69e40e1845a 0x1f8c4ca8ff90a4b) (w 0x14144d790ab0692 0x38408f81ff0406 0x28541028a11136e 0x29d41e9458f85e6)) (q (w 0x1da40ff8a111ff2 0x286a331c9b70406 0x2ed460d88999fce 0x198c3f187e9154e) (w 0x38408f8cff0b1e 0xbcc4d789b71422 0x80c282879313e6 0x448c38240e1942a))))) (q (q (q (q (w 0x28746e2852307c2 0x1f8c3f48aa7176a 0x3840768f490cc6 0x28440fe820513fe) (w 0x26bc4a08a15136e 0x1e4c4f9895f05e6 0xbcc47f40e18a0a 0x26522c7c0e112be)) (q (w 0x1efc12e83491f92 0x3d43b48b970fb6 0x27ea331c9b71422 0x236e1f483e322aa) (w 0x97c1f9801f07e1 0x1f6c58c87bf11b6 0x198c57f83130faa 0x26dc508858f1ff2))) (q (q (w 0x25041168133142a 0x27cc4af82f3135e 0x163e07085050f26 0x3b406a8bbb07e5) (w 0x3842c7811f1f3a 0xbcc0998941045a 0x276450440e192be 0x48464640e181c2)) (q (w 0xb4c3f84133883e 0x38611580e087e7 0x163e38e85e50ea9 0x384331c33d12f5) (w 0x287468540e1942a 0x3c923c9ca2f1632 0x38650a80e10492 0x236e289859714f9)))) (q (q (q (w 0x3fa247ac5ed1c2d 0x14b429385070a12 0x4ac28c8ccc8a13 0x15ec2c684e091ff) (w 0x257e70d895c89c3 0xb3433f8d670789 0x26de27d8b26932b 0xa7614e84a90d35)) (q (w 0x35a2254c5c70559 0x336c4a749cb8752 0x408a4ecc5730b06 0x3072508c67d0b1a) (w 0x104c6b84a238da6 0x2bfe17c88d0945b 0x28d45178c2d0651 0x2f8e202853a965f))) (q (q (w 0x32625fccc9d0651 0x7346524c2785d2 0x31e62c88b56985b 0x7e2646c591185d) (w 0x16da64cc8c50ffe 0x2a5a2dbc47308fa 0x32763fa87fd10b6 0x544208811d17f1)) (q (w 0x232c27f81db08c6 0x211447088eb03f2 0x23045ac87ff0fd6 0x171c4d08395118a) (w 0x257c4a289610e12 0x251c1de8953067a 0x147c59689511b9e 0x26848b448cb8c92))))))) (q (q (q (q (q (q (w 0x23ae291883514be 0x25162088bbd22d1 0x2fe60df858b2335 0x253a652c583203d) (w 0x19244658461128a 0x2cb44a883bd12a6 0x1c242e38b5e928b 0x25147438e1b12c2)) (q (w 0x19241de895313b2 0x25445a78dcf128e 0x251655f894d165a 0x25824eccc991341) (w 0x254c5b089d912be 0x2d3c6e78947077a 0x192455f8b2d12a2 0x160c28288ea92bf))) (q (q (w 0xf844af88cb129e 0xef44a9894d128a 0x25446e789470c92 0x23845a78abf165a) (w 0x258442487ca9197 0x251c1de89531c36 0x2afc59689511b9e 0x37a23e5c8cb169e)) (q (w 0x230c4b0885b0b8e 0x251c3248e5d0de2 0x25441de89531b9e 0x26ea1dec7cb165a) (w 0xef43824649872a 0x1f2e5538eea877b 0x3e7c465c8571e5d 0x232e71688ca91c3)))) (q (q (q (w 0x2aaa475cb191a15 0x35524a2c5c10a16 0x19fc839886d90da 0x1c242e3801d0b42) (w 0x2543eb401d8cb6 0x10c42ea8f588faf 0xebc86c821c928f 0x25368bc83f91166)) (q (w 0xcba4a7c4d30c05 0x311c3024951820e 0x1bf45c749538b16 0x17ec245872892bf) (w 0xef44ae49618b0e 0x25761c98766877b 0x1f1a5a7cc1f1b31 0x17044a94b5f8b0e))) (q (q (w 0x254a5b0c1bf1bd2 0x131c8144b8f837e 0x32d63848b6e9933 0xef266dc5db193d) (w 0x176c762433f867e 0xbcc559831099c3 0x123c5fa4ab381e6 0x2fd630d8e74891f)) (q (w 0x1c4417c83990f0d 0x29ae7988a6a8f0f 0x34f60a880810699 0x3e4678839320b1) (w 0x8343d787ad0f1a 0x4b48a9420d8046 0x35dc47a87f28f1b 0x5740af815b04fe))))) (q (q (q (q (w 0x72448a8acf036a 0x1eb604b80950f1a 0x262c4b889a11401 0x2454539910f107a) (w 0x144c1ac80e48f5f 0x29c6bb827f0fe6 0x24540d680ad0156 0x25404781870f1a)) (q (w 0xd6604b817d0392 0x23d62e985dd1aed 0x35da6a2c1411c75 0x3226aac5e90bc6) (w 0xf746bb84bd00da 0x245429a85130a2a 0x1e340d74d678156 0xee40558d671ae3))) (q (q (w 0x443c41e875906ae 0x5f40c5835914e6 0x2540e48915030e 0x133a0c3c08f012e) (w 0xafc02d80bd817a 0x440da8433056e 0x6443f9815f0282 0x61c04781c91002)) (q (w 0xd6604b8d550156 0xd640bf8d45035d 0x23c04b81c91aaa 0x5fc6b843598156) (w 0x13ac51480c882ff 0xb0c05f84ce8773 0x1e3205fca010d76 0x13c05e44eb811e)))) (q (q (q (w 0x16c25d80c8817b 0xadc15f82b1017a 0x57c00884eb036a 0x5fc40081910fe6) (w 0x61c04780970392 0xac43d6417f8156 0x3142275c0ab011e 0x13ac0644a298b3e)) (q (w 0x23d41ac80ab00da 0x61c5148d77097a 0x5fe0bf80970392 0x14543c68d071b85) (w 0x5fe047817f0fe6 0x1fca1acc15d1ae1 0x341c0368dc30a2a 0x6b20d5c1ab02a2))) (q (q (w 0x5741ac81ab0f1a 0x25448a817f04fe 0x28a46bb80ad011e 0x5fe04b81c9030e) (w 0x12c02a880b0191 0x42c0bf41878fe6 0x5f4733836882ff 0x1b43f941ab8392)) (q (w 0x7240d687ad02b6 0x1e3404b8d5511ea 0x3ec74e4359811e 0x35dc13f87f30ace) (w 0x2b405580a7034a 0x1e3404b8095122a 0x2f1450044eb811e 0x22fc51b8915107a)))))) (q (q (q (q (q (w 0x25427583590f5e 0x27ac00189ff0b06 0x277c0bf89d111ea 0x35da1acc0971aaa) (w 0x57c0ad82db030e 0x7240d98f37036a 0x29cc1ac808f012e 0x32ba0c3c915012a)) (q (w 0xda43f98721060a 0x2ac0538d7704fe 0x24545398187015a 0x61e0478097012a) (w 0x2cc4182818b195d 0x35dc13f87f30e42 0x245405680ab014e 0xd640478097012a))) (q (q (w 0x27ac8a380be8317 0x1544b889df0772 0x4fc0a0804b00ae 0x9fc08e8d770fe6) (w 0x3cdc0da815f02b6 0x72448a818b0366 0x27440478097012a 0x61c4c5835902fe)) (q (w 0x12ec3c6805a8097 0xadc15880bd0192 0x20f4887827f10b2 0x1e345d74055922a) (w 0x20f4887805504fa 0x57c6b84055922a 0x25c0e480551aee 0x12c0c38359011e)))) (q (q (q (w 0xaac6ca4055812a 0x1fcc0ad8d7080b7 0xd6404781c900aa 0x3940c4857080ab) (w 0x1fcc28d836106ba 0x29c0d18d7704fe 0x1540d380ad0156 0x25c04783590096)) (q (w 0x364a025c915012a 0x15651087490972 0x2f63bd824b172d 0x33f205fc3a506d1) (w 0x168c5f1413f8bce 0x5fe09a8ed28283 0x149a0c3c2fb0799 0xf2c41c41898b06))) (q (q (w 0x68e59e87e08317 0x2aa45fe848b0d05 0x92e70d89f4834f 0x1b0a155ce432195) (w 0x1bca158c6cb224e 0x8c4ce42db8ba6 0xd762488e2886b3 0xd8637d85e11a61)) (q (w 0x2b521d2c5911679 0xf3608883b98b46 0x122e0d884cb0359 0x3912275c42b1bf9) (w 0x1fc64b42e785ce 0x157c309451b87f6 0x9dc34d45678c22 0x8ec05482c28ae3))))) (q (q (q (q (w 0x58618181608153 0xb746f583691961 0xb423d423b8396 0xb762c38672805b) (w 0x6d2339ce5f0d91 0x2ea418746c980ae 0x2314460877b108a 0x35b442b46f39eee)) (q (w 0x101c005478d8bfe 0x10602089f2880f 0x7042778ed7103d 0x81457a8a9a8f5b) (w 0x1ebc2b98c368f5f 0x20e68b987dc9017 0x1f6c437858320bd 0x2bda47ac7dd1616))) (q (q (w 0x1a8a48ac2f50722 0x3c52131c2630da6 0xcf44b741bd837a 0x1f740a38bc8933b) (w 0x3cc18a831710de 0x13020a3c591040a 0x19ec5a4431589f6 0x22e45e2872b0ae6)) (q (w 0x13ec57a877b0fee 0xd141de44c18e12 0x15c62b886c4868b 0xf9c330820504c5) (w 0x1aac218865284c7 0x11e0238fb693e7 0x27fe0018f7901c1 0x3e4254dcea312a5)))) (q (q (q (w 0x2b82554c2f3040a 0x1b41ee4ad586a2 0x3a42598c15112a2 0x1fb25a4cc5d015a) (w 0x17044824ba9890a 0x2ff6366872c920b 0x2f8a628c5110a65 0x2bfa5f1c00b1b72)) (q (w 0x10642a44aff871e 0x8c67f4caf8242 0x3645e988d117aa 0x2fc2658c2f30642) (w 0x1da25f8c5770e16 0x445c53a81210046 0xcac7ce830f0622 0x3643f5877b174a))) (q (q (w 0x3f9a67ec2f30642 0x1144844d45922e 0x55c5df83131213 0xbcc1ca87eb0ef6) (w 0x35562c18a608627 0x22e43f5890902ad 0x359e1ca8f2d178a 0xbcc1948909064d)) (q (w 0xca40c3832c9213 0x1a0a0c3c32101b2 0x223413782c715ee 0x124c25c87ed16e6) (w 0x1cac4d387490ab6 0x22e44628bc51a3e 0xc8406c8709017a 0xe7440b449385e6)))))))) (q (q (q (q (q (q (q (w 0x1344ea455b89de 0x1d260988d24809b 0x20f2446c5131c0d 0x73c76649d597b2) (w 0x124e1ca849295ef 0x124a5cdcb9b0e55 0xedc0d944938e4a 0x30046a143b78156)) (q (w 0x4040ad83b7141e 0x63404a8a0e9a3f 0x2c42e4d25876e 0x1bb42978d4090bb) (w 0x30c14780a28a5f 0xf8c7d440a38192 0xa3e36b8b508187 0x2d6242ec01110b9))) (q (q (w 0x350e1ca8d418e12 0x9526b8c7ff208d 0x85630d8005042a 0x2e6a0ecc1d90425) (w 0x1f6c3bd886f1172 0x72c6f94255861e 0xa26144872a9737 0x387c5e2816d0621)) (q (w 0x1c245f0416d85e6 0x9dc34d8e8c97c3 0x37fc5ee8723056a 0x77c2de469b89f6) (w 0x11f423986090c22 0x2f762d38f008e47 0x35de28c813b0aa1 0x373e179839517a9)))) (q (q (q (w 0x25726f9ce1b1285 0x31f4070495d871e 0x174c75d4c7d8006 0x37fe27490dc9bef) (w 0x77c2ef8b270c0e 0x37fc3084e039bee 0x29b45bb85bf0c0e 0x37dc70189430e12)) (q (w 0x105c2f880030082 0x2dde0ef8a9d1272 0x2ddc6fbc33d124d 0x37fe2d98eb096ef) (w 0xef2701cc271c6d 0xeec536495592aa 0x385e830843e9c0f 0xe0a714c10b1689))) (q (q (w 0x17b432043838bda 0x184c2ed8de49c77 0x17443064e458c22 0x39142748de521ba) (w 0x10943a44e459b76 0x360c1ba80a09ca3 0xdd623b81cb1452 0x18ae31588010fdd)) (q (w 0x311a72ec4f90195 0x2a7449f4c479d46 0x323446f4e679272 0x340c1de4c8d9252) (w 0x45e08b83bc9a07 0x2c8a722c1d31c89 0x3b243a94b2389ea 0x38bc3e44e878d62))))) (q (q (q (q (w 0x33be2f58cee9d1b 0x253a4a2c5771289 0xa1456a4e918b8a 0x5c415285c10b8a) (w 0xf041e28de9166e 0x31143fb88570f46 0x1fba142c58b0ee2 0x2f8c7808ad59eaa)) (q (w 0xa1446f810b0b62 0x1214239893b1256 0x2cde1a4892908ee 0x11dc2398be315a9) (w 0x2b5607381770a2a 0x1dfc555841700d5 0x1ae3b1875d1fce 0x1ffc51b8855171d))) (q (q (w 0x17144258843145e 0xfc4a28aab0a8e 0x162c074806b083e 0x5dc2818ad511be) (w 0x17459b80e70036 0xd24494893b1256 0xfe54e8939090a 0xcf449382f3135d)) (q (w 0x24ac5558fe70ec6 0x1ae54e89391276 0x2b2c38585c11e3d 0x162c07480ef00d6) (w 0x24a454e89391276 0x1e4c40a406b8692 0x251432d801d08a6 0xf842018417126e)))) (q (q (q (w 0x16c45a2853b125e 0x5dc281806b11be 0x24a449d892b01ce 0x2a7449c84850692) (w 0x1714475406b807e 0x13742298d9b102a 0x23244a2865b003a 0x100c0368417126e)) (q (w 0x14ec3f7892f07c2 0x16c45f18b451e02 0xa1459b88df0216 0x24ec495803f00d6) (w 0x121423983491252 0x24cc54e893908ee 0xfe7248b30803b 0x16c45f181771e02))) (q (q (w 0x70446f88c90216 0xd1400e81b9037e 0xd24494894111f2 0x76596847708e6) (w 0x1dc24c819712a1 0x31740ad828d0fde 0x413c04b818f0326 0x7f408e8db080d7)) (q (w 0x1ec01d8951125e 0x3d2a03dc09700ee 0x210c49b8499920e 0x245c7f38a1b1cee) (w 0x24bc49382f3135e 0x1ec7248d07067a 0x413c21f806b093e 0x2a7449c893b1256)))))) (q (q (q (q (q (w 0x6e4282848508e6 0x70446481bf11be 0xd24494877d0612 0x250459689330b06) (w 0x1ae55f801d1262 0x245a03dce7f1be5 0x26bc6a2443f935e 0x37dc28282f31c0a)) (q (w 0xd142a3ca450efa 0xd24494893b1256 0x160c54e8939090a 0x24cc00e89311282) (w 0x151a035c06b165a 0x2a7449c893b1256 0x151e2c183491252 0x151c3bfc1090779))) (q (q (w 0x24ac580895311be 0x2c2c45b883f0ffe 0x141441a8a2f143a 0x2a9c42b8a9d1272) (w 0x24cc1a4892913fe 0x1df41de479381ce 0x1e4c0df88df0212 0x24c42c1806b01ce)) (q (w 0x25042428b2d003a 0x37a200ec3491252 0x42446f81bf1536 0x22dc50e877d077a) (w 0x2c2c3ff8a2f10ae 0x27fc41f8835154e 0x250449585050b06 0xd244948a9d1272)))) (q (q (q (w 0x12340ba406b81ce 0x311442b87a30c0a 0x162c0df82850ee2 0x24c456d810b11be) (w 0x250449d892b00d6 0x1ae07383491252 0x4d454385e321b9 0x24c428889191666)) (q (w 0xcdc646892682eb 0xd2449488df037e 0x43742f38bf6850b 0x4d4142894306c2) (w 0x43408480fd0fde 0x5d42c1877d077a 0x250403589330dea 0xcba035c0e7003a))) (q (q (w 0x163c86e4109839e 0x17842b441759dc2 0x39fc4a1428588fa 0x12f426184b4865f) (w 0xbfe17f83bc866f 0x250c4178a61124d 0xcdc3f78e1b091b 0xd2449489411bfa)) (q (w 0x16ec2b98b2d1266 0x437425e84c30be2 0x2aaa19bc01d0abe 0x17b424645699cca) (w 0x56c724876e891b 0x70482788c88bc7 0x105c1a489290ad2 0x1e4e54e8939125e))))) (q (q (q (q (w 0x1fbc0e086a71191 0x132c2df848d0ad2 0x24bc20b8793097a 0x157c86e85bb066e) (w 0xd2449489410ae6 0x24cc035801d0be2 0x16fc54e8939165a 0x1c2c2bb8bd6866f)) (q (w 0x1ee2c3807a891b 0x249c65885ed0479 0x123403d8825067a 0x24a42df893b1256) (w 0x1ee49984ad0692 0x237c4648031007d 0x1ec0dc81bf0382 0x145486e84cb097a))) (q (q (w 0x2afc29d85350a26 0x24a44a088f9066e 0x2cb4035801d0692 0x250c6aa8df68063) (w 0x24c41a489290706 0x24cc00e89410062 0x32c44934031965a 0x1abc3ab838d076a)) (q (w 0x186486e84ad104a 0xd24494893b1256 0x160c49885870aee 0x2d4a01fc58b11be) (w 0x1b5c144407ba02e 0x28bc57a8a371436 0x4a2144c7f50fee 0x2b427689911c6e)))) (q (q (q (w 0xb1416888c90392 0x41241408289078a 0x24ec49584ad0fda 0x237c2c3857711f2) (w 0x24a403d87090b16 0x4a654e89390692 0x8f4094888d21b9 0xfc4a18c3b00f6)) (q (w 0x162c46f83491252 0x24e449785831262 0x7455f8933153a 0x25040358b2d0062) (w 0x10a427284b4807f 0x223478087ef21ba 0x1ac00e803f1d62 0x24c42c588df0ae6))) (q (q (w 0x30201fc9410b06 0xd45a4407b98be 0x1fbc31590dd1e0a 0x2edc827853b111a) (w 0x70455f88c90612 0x24c446f803f0372 0x24a42b985830b16 0x1ac018801d0692)) (q (w 0xd403d403f9282 0x18ac18487ef1e0a 0x6e455f8bb70a76 0x6fc46f8031209e) (w 0xd2449481c11192 0x39ac060407b80d6 0x2540c0828d15ae 0x1fbc03b8dc68253))))))) (q (q (q (q (q (q (w 0x254094818d02b6 0x6fc46f904f0be2 0x1ac01880ad00f6 0x24a40e088c90372) (w 0x1aec858407b8692 0x1ec41e8f3704fe 0xfc47c8a611286 0x413c1238927015a)) (q (w 0x250459689330062 0x1ac19e81bf11be 0x24a40e088c90372 0x1fba03dca9d0692) (w 0x23240df88df209e 0x4a61a489290382 0x2edc09484ed0d4d 0x17c4056807b0b6e))) (q (q (w 0x6fc46f806b0062 0xd2449481c11192 0x6cc3ac80c080f7 0x250c378858e8253) (w 0x9fc49383571aaa 0xd2449488f9067a 0x26bc71782d4848f 0xe341da83bf124e)) (q (w 0x30ec36886f10b1e 0x22dc2fd8d270e5a 0x2c2c3fb87e310ae 0xf842688ca5180a) (w 0xa4c146803b0196 0x1df407682470502 0x4a40558c01077a 0x6403b808f031a)))) (q (q (q (w 0x24a454e893911f2 0x237c0af88c90692 0x3f9a094c9330a0a 0x24dc73b8c690cfa) (w 0x20c497840b0c76 0x2540c6829b02a2 0x26bc3be883d122e 0x38ac17886eb14ae)) (q (w 0x178c0728927077a 0x2ac2b087ef02c2 0xa8c0d782bd014e 0x24c428281291c92) (w 0x24e447c893b1256 0x70446481b9153a 0x6fc46f90dd02be 0x223449983491252))) (q (q (w 0x6fc46f807b21ba 0x741a489291282 0xfc0188b2d00d6 0x24a46aa8df280f7) (w 0xcf449389310692 0x2c32094c933111a 0x3de460d8f99004a 0x21545538a2f194a)) (q (w 0x200a0b0c50510ae 0x4372123c67d09b6 0x275477041298252 0x1b1a144c6af09ca) (w 0x134446483bd1e52 0x5843028f7b0a8e 0x1c1c7ee8e0511c2 0x1d44497883d124e))))) (q (q (q (q (w 0x1abc1448ee12172 0x24a447c893b1256 0x141454e89390692 0x586378816b21fe) (w 0x5844a18c3b1b99 0x24cc2f8851f0b6e 0xc401f807b0252 0x250400e806b165a)) (q (w 0x24bc20b85688063 0x250c1448a9d1272 0x17fc42a8a5f134e 0x249c1a4892911f2) (w 0x23e41444161867a 0x35e433e820c8513 0x28dc3b88d6d0e62 0x217c42b87ff0fd6))) (q (q (w 0xa2449784d70c0a 0x24a419e89271276 0x3b82144cabf0692 0x3f9c658828d871a) (w 0x24ac0b08c3b0512 0x24cc1a489291276 0x5ac55f833d124e 0x2cb400e81290062)) (q (w 0x1ec01f894100d6 0x32c451a8e8c8063 0xa043fa86d10e1a 0x20f44dd8b59124e) (w 0x1bc40ba838d076a 0x2a7449c88f91276 0x2afc19783491252 0x1ec01888df1266)))) (q (q (q (w 0x250400e8b2d007e 0x6fc3688bd4803b 0x43c0a0403196b2 0x1ae1da858e807f) (w 0xef203dc4bf1879 0x4441de412986f6 0x50618f83bc8223 0xef20b0ca630779)) (q (w 0x4041de41138226 0x3f607e83bc8203 0xef2086c10d0779 0xcd41de4175863a) (w 0xa4e17e83bc8513 0xef214dc36d0779 0x85c1de42bd86de 0x86e10d83bc842f))) (q (q (w 0x87216ac3090699 0xc24110421d8612 0x88e18482228443 0xe1217ec309070d) (w 0xc641de431d8612 0xc7e1bf83bc8633 0xef2197ca7d0779 0x32dc1de43359802)) (q (w 0xd3665d83bc866f 0xef21abcb8b0779 0x34141de436d917a 0xdee5d083bc86df) (w 0xef21bfc99f0779 0x34841de43839b12 0xe1e58e83bc870b 0xef2214cb2b0779)))))) (q (q (q (q (q (w 0x3da41de44bf9dfa 0x15863b783bc8a8f 0xef2082c1050779 0x31b41de456994d2) (w 0x16ee79483bc8b6f 0xef22f1d0e10779 0xc243c1462b941e 0x1aee51883bc8c77)) (q (w 0x24423acc3091bbd 0xc2462e476f8612 0x1dde18487768f07 0xef23c9ce750779) (w 0x236c1de437d86fa 0x22f6184894c8fdf 0xef2014c0290779 0xc2469e422b8456))) (q (q (w 0xf361e683bc8613 0xef2464cbf50779 0x34941de48db9a3e 0xef629783bc91c3) (w 0x14be4eb8a9d13a5 0x23ae1308fef08a9 0x241e297800313c1 0x502488c7f71ba1)) (q (w 0x3402149c2930536 0x17ac656429b9632 0x23841db83349233 0x157c24d88ac91c3) (w 0x162c51c8b40929b 0x267e2888d0892a7 0x3c7a458c10f1161 0x144455e49d58d9e)))) (q (q (q (w 0x299465f8010941f 0x14cc1ec8135085a 0x14447f580ff16ca 0x283e2888535141e) (w 0x165c00a813b14c9 0xb209dca0f0b46 0xb6298845d1ea2 0x14440168a6708f5)) (q (w 0x283c68e891d084a 0x175459684fb0276 0xb65078b2d1e6a 0x1c1209dc1cd1f49) (w 0x19747a144258c76 0x24c421289d10a63 0x275c1a289d70696 0xc9c36a8d008b47))) (q (q (w 0x17843a843279632 0x3823a8c6fb0e3a 0x19841ce40e18006 0x2bd455383a093a3) (w 0x283e0ff90968743 0x175c61e849b1d31 0x328c6f186129463 0x1d409a81509473)) (q (w 0x41c07d847494af 0x298e17988d094c3 0x3cb2533ce1b13d1 0xcf44b64a69845a) (w 0x27944998a6914fb 0x278454e89e49537 0xf9c0a34a9b9536 0x97c00f88ec828f))))) (q (q (q (q (w 0x29f432e8f40803f 0x2a744f089331f66 0xd144f2834b13be 0xd244f24a7d93ca) (w 0x1f4443d9050957b 0x15cc5fd4acb8fce 0x1c245a58b551706 0x10944f38a67072a)) (q (w 0x25b4116834505e6 0x24cc54e89e1067a 0x279453e8abd130e 0x1df2533c9e50696) (w 0x279253ec5831ace 0x14546e14ad58696 0x1eae4ae87aa95b7 0x27924aece1b13c9))) (q (q (w 0x25744f44b01867a 0x23b401283f092bb 0x277a4f4c2f31fae 0x1efc43d89e9084a) (w 0x1f8c3f38af51456 0x25b4116895d177e 0x279454e89e11602 0x201a212cad51266)) (q (w 0x28d458c8ba5071e 0xaa4592867f0faa 0x12643be49df845a 0x2a6c4ae44998b06) (w 0x299c4ee842513ce 0x331454a442595aa 0x25760df89bb1902 0x10964f284250689)))) (q (q (q (w 0x10962128abd130d 0x261e1168acb1ff1 0x32a252c2ff0949 0x3a5c4bc49e1853a) (w 0x39a445549e78672 0x2172455cef103ea 0x18d4230849d0976 0x39a428986e907fa)) (q (w 0x12764558ef103ea 0x119422d807507b5 0x1184043875888b7 0x3bc40fa83db079e) (w 0x12746a783fd066e 0x10b40a58e169157 0x3b64230855f0aca 0x3b7445580750022))) (q (q (w 0x116c2728cc30936 0xff4778849d1a9e 0x144c42e41f583ea 0x15c4d643fd8a2a) (w 0x10b636e8c7080af 0x430c503445b8bda 0x459224ec225045a 0xd5a2afc225045a)) (q (w 0x9cc1e2485d9f86 0x5bc01083169157 0x2aea010ca7715ea 0x5be52f8a2f0b8e) (w 0x24d418bc01d127d 0x299e41b8798935b 0x502021c0430ed9 0x13742234217842e))))))))) (q (q (q (q (q (q (q (q (w 0x16ec0478d8a888f 0x1da408c87cc94ef 0x2a6e2d88e10952b 0x3c3a55dcb2d127d) (w 0x2af67528de509d2 0x3eec78486af0af9 0x24d400e88f90de2 0x24fa47cc93f157a)) (q (w 0x82454a4acb867a 0x373c6b78a5f01de 0x47c090819f0fea 0x298c17989371376) (w 0x8f438283450c76 0x250c61d8acb124e 0x24ac49d81bf11f2 0x2aec49983491252))) (q (q (w 0x24d400e8a9d1272 0x2bc231dc93f157a 0x237c47cc7050dbe 0x2af449a801d0c76) (w 0x1324360463b927e 0x1a1c612857d097a 0x4643e444c98c76 0x8c1048a5f19fe)) (q (w 0x35bc5318bd50fea 0x15f617981bf1376 0x24d453f814b1149 0xd14179819f0afa) (w 0x8f449388f911be 0x386c36f86f71286 0x24ec26489370e0a 0x24cc1a489291256)))) (q (q (q (w 0x24fc54e89391576 0xd620a5c63b0b7e 0x211474b830f02da 0x2304119877b146e) (w 0x28845c188c5117e 0x24ec4a1823d0e12 0x16fc55d89330a3e 0x24a454e89390c76)) (q (w 0x52c4a0893f0692 0xd14722892705e6 0x52c00e8935067a 0x33c48ca414b927e) (w 0x2e0c46282330fd6 0x249c11e82f3134e 0x2cb419e8933068a 0x24ac61289410e12))) (q (q (w 0x355c49f87430c3e 0x250c70d893e82db 0x44c0c9416d82da 0x5b4733419f811e) (w 0xd66144802882db 0xf8c264c4d7089d 0x40d425c8d808afb 0x3a9449a463b9b26)) (q (w 0x2aec62d893f003a 0x5b60a5816d0b7e 0xd1447ccfdb01c1 0x52c4988b2d1266) (w 0x24fa49bc93f11be 0x24ee0a5893116ee 0x24ec4a0cabb1265 0x24de49b892f925e))))) (q (q (q (q (w 0x24dc49a8725062d 0x24c40708940862f 0x316a18bc3170296 0x24fc00e814b165a) (w 0x24de6aa80e0803b 0x348a258c4b1188d 0x3842828aa7146e 0x3b411991949277)) (q (w 0x2f1474b8b4b1172 0x8f455f82f30982 0x37cc38286f7124e 0xd2449c89291c36) (w 0x24ac070893f153a 0x15cc30f814b1262 0x7449a831702da 0x18a46b6401d9282))) (q (q (w 0x28dc2c187311e96 0x2be47438ba682db 0x1a6a11ec4f10d1a 0xc5e86e8a9d08fe) (w 0x166c34d85d10c11 0xc5a23bc4fb08ee 0x11dc616801d0296 0x2a7462d801d09f6)) (q (w 0x24bc55d814b127e 0x52c55d8c5b135a 0x24fc5228344803b 0x237c0a5893101c2) (w 0xe94768401d803a 0x2c2c29586d70d9e 0x2cb4499414b988a 0x279200ec93f003a)))) (q (q (q (w 0x434218bc9c91d02 0x34da23bc8ad153a 0x173c45644c194fe 0x20404180ae8b37) (w 0x1a3c48e8c4c8b9f 0x18a637d8cee8ba3 0x24742e8874f1a6e 0x2b0c4e445d18d1e)) (q (w 0x45745d2469b826a 0x1bde1cd8a3514be 0x168246fc32301c1 0xbd41aa49278c76) (w 0x24a63858d3a86ab 0x291a1f9c06707e5 0x6c021492b8cb6 0x25aa00dc457089e))) (q (q (w 0x160c29740439bda 0x24be31f8a9d142a 0x24c65538a37144d 0x24ce00584071cb1) (w 0x202a49ac33f1325 0x26bc0f949398cc2 0x24a4412862307aa 0x3745cb872b178a)) (q (w 0x1c2457a8a372096 0x3b407a82f30a0a 0x136405c845081bb 0x1ea44128fe9038a) (w 0x2b1467f85cb0a82 0xf041df815721e2 0x1f8c40b8843117e 0x3d407680dd0fee)))))) (q (q (q (q (q (w 0xc8c3848c750a0a 0xa1c6ac40b9a312 0x221c81585290e56 0x1f1458587f71172) (w 0x16343ee8af50ef6 0x2e43be8e970af6 0x2e628287092312 0x4402024c04908a5)) (q (w 0x3cc0a540dd8156 0x55e0e786408297 0x9fa0e2cc151ddd 0x375468041f39372) (w 0x19841f3855a8647 0x156e05389b489b3 0x23622bdc04f1231 0x2b8c4e481cf17b6))) (q (q (w 0x14006800f1232 0x264c2bd8151157e 0x1744560400d826a 0x322bdc22b14f6) (w 0x296a006c425067e 0x17462888177027e 0x188e2eb81d31fc1 0x27c400685830af5)) (q (w 0x4d42e889d70c46 0x13b4456400d884a 0x15ee65280e0826b 0x31fc2dd8bc70c55) (w 0x188e09f8b808ba3 0x20fa320c33d13ad 0x1ea663e8067143e 0x72039c0730039)))) (q (q (q (w 0xcf44be47c58696 0x1f0611687c0927f 0xfc24a0c20509b1 0x3ff443480f51632) (w 0xd921f8c95b03e2 0x7d44b443658b56 0x2c6c477486992e2 0x162c398494391c6)) (q (w 0x16bc2ce801092e3 0x14f41a181c4934f 0x26b654e89f0838b 0xf141c882cd0f9d) (w 0x1cf250fcc810782 0x33a39ec74f0f2e 0x4040c840cf8046 0x13ec58f410182b6))) (q (q (w 0x30404a8a728f2f 0x1b405384f3036a 0x24041bc880d10c6 0xb54279cbb703b6) (w 0x5e44dc480d8262 0x2cc40368ad7036a 0x25441ed900d00a6 0x3a1437a854f0aa2)) (q (w 0x26e65db813103b6 0x432c15b84332135 0x2ac04b806d1f36 0x259c0c9886304fa) (w 0x203418f877f033e 0x24045db84f31372 0x67e0988b8703b6 0x2952219cceb0e7d))))) (q (q (q (q (w 0x432c036809703b6 0x2542279cb870bd2 0x2546098880d83b6 0x63c4a8815b10c5) (w 0x76c48084f314c2 0x2e1c2f490cb012e 0x5740bc81f289e7 0x67c56b81b51756)) (q (w 0x24040858c0909e6 0x29c036812d03b6 0x2ba0bcc06d1eaa 0x2cc4431840908d2) (w 0x42c5788f010a76 0x24044b68c09192a 0x259a057c17903b6 0x204083808f01ba))) (q (q (w 0x13cc5db819f10c6 0x76c4808179015e 0x3765b283d8815f 0x3c0bcc3491369) (w 0x1e845df8852801f 0x1fcc3788017045a 0x1d64382853310c6 0x11dc1a5833d003a)) (q (w 0xf7406e83cf115a 0x3c23a848108f6 0xcdc0bc882d109a 0x5e00783dd01ba) (w 0x5e637d81311a71 0x1fcc1798bbb18a5 0x1d6454f8553045a 0x3741e7834b003a)))) (q (q (q (w 0x11dc41583dd07b6 0x5c43088ad0dea 0x11ec23a884d0902 0xdaa007c345001e) (w 0x17a45fb4017860a 0x7ce25e894c833f 0x382035c6fd00d5 0x1c5413d4305977a)) (q (w 0x1c60e4807084f7 0x158a09cc13920b9 0x1bec142433788e6 0xd2e6f380e0850b) (w 0x3821b5d04b01c1 0x2470142918522 0xf76335903487b3 0x1572234c1e713f1))) (q (q (w 0x197c82941d783ae 0x4ce119813288eb 0x364a23dc66d16e5 0x2fc0d544818cd6) (w 0x12f68c480e08357 0x82009c01311b5 0xdb456e402181de 0x113622680e086db)) (q (w 0x1382180c3ab0601 0x1c2469743ab8b06 0x13ce0ed8b3089c3 0x29da2aec1c911c1) (w 0xd244f340098012 0x1bd639b885c8ac7 0x1eb20f6c20303d9 0x1414679471585a6))))))) (q (q (q (q (q (q (w 0x38438483b3116e 0x24ac3938f168767 0x748b8861721ae 0x211c43d881b1066) (w 0x210c51590f3123e 0x38432d85051f32 0xb8400e472787ce 0x83e107801c85c3)) (q (w 0x72175c2eb0039 0x20400e42d785ae 0x21e043801c8103 0x7203ec07d0039) (w 0x1bc00e407980f2 0xcee19d801c80df 0x7211cc2390039 0x9b400e42118422))) (q (q (w 0x90e1248242803b 0x87a122c2490489 0x92410e421f8492 0x8861248220843b) (w 0xb52044c2490111 0x19ac02a42498492 0x3e00789b480ab 0x18d431c82970439)) (q (w 0x260c0fa898484db 0x1be471e42979316 0x19ae15b824285ab 0x342a39bc0612071) (w 0x1f144da47598afa 0x9b44ef87f28f5b 0x3c19e834510c6 0x2a7443283cf01ba)))) (q (q (q (w 0x1eb44da8349105a 0x1a8c1348fb6801f 0xf9c2828727113e 0x193a06ec531040a) (w 0xf3c354824f07b6 0xa74363424f90a6 0x78e0f18cce879f 0x24417080790195)) (q (w 0xf6e1758e5c80f3 0x193e54e83491319 0x198461887371771 0x184024825e8d47) (w 0xc3a024c8170f76 0xbd44a48dc51072 0x114c6cb84d7095e 0x8141f38d6b08ae))) (q (q (w 0x3d43b48f490cc2 0xd8a22bc26301da 0x256c44d842308ce 0xc3c3ed88f510de) (w 0x8141f3827105ea 0x1ab487e43638cc2 0x369c30a867b0cb2 0x21bc50a8bc91136)) (q (w 0xf9c48e87db11ea 0x8da211c661040a 0x1bfc2118b2520fe 0x10942568415140e) (w 0x1ec43fb80f311e6 0x1da46cb84110ec2 0x204c1b186a3044a 0x12448b888b1e92))))) (q (q (q (q (w 0x1eec1f382050cc2 0x283413180ed01ea 0x26645f442379e26 0x23b4437883b0fb6) (w 0x112c11b8dc51daa 0x115c1318f491026 0xf9c10286610092 0x3c4c50687bb102e)) (q (w 0x1dec437846a846f 0x3714291883f1076 0x113c2be84d31292 0x205c0248f49046e) (w 0x8141f38a0d1e26 0x12613180f50cc2 0x43aa11bc5830e61 0x20fc585877b116e))) (q (q (w 0x108e043846286c7 0x3a225c5d50b35 0x2e00a80110016 0x872008c0a70489) (w 0x3a044b440158066 0x3ac222bc96d12e6 0x49c00744679b72 0x146409c412d825a)) (q (w 0x11ae3748cd88273 0x3402257c5eb1a65 0x1dec58c88b917fa 0x3544694459b8faa) (w 0x431c680869d0daa 0x19661168a351632 0x8e621782390ca5 0x388c127812701c9)))) (q (q (q (w 0x29043748a851a9e 0x8e437c87430ca2 0x102463542398d52 0x153c64c81b4849f) (w 0xc8e1918ff88e4f 0x2da21d7c3af0439 0x10241a6473787f2 0x544124810c8f5b)) (q (w 0x8940fe801c8f63 0x31414a82228fe7 0xbac0298059003a 0x16600284ff1bf2) (w 0xe5405cc0b901c1 0x57475e800e818b 0x88e0d881b502b6 0x3e7c07a80ed07a9))) (q (q (w 0x3a5c5e29069135e 0x273c07085050e12 0x23144f489eb03ea 0x28dc3df887b176a) (w 0x1fa43f58af51456 0x27bc5a887e30fce 0xd1417983491312 0x1f1419e896f045a)) (q (w 0x92e1258a9d13da 0x12e433d90a30e5d 0x18545e890c70c6e 0x108451b887b0d9a) (w 0x7f43f187e70646 0x1f845cb87df14ea 0x384179822d1d2e 0x2f446e590c68973)))))) (q (q (q (q (q (w 0x28d45178b191c5e 0x12e625c82f30faa 0xefc5cb825307e9 0x3a5c6ba876d1012) (w 0x2bd43df881b0fea 0x1f9c51a8121023e 0x2efc05c80d50fc6 0x8b461a839505e6)) (q (w 0x105c32f89ef134a 0xd144ce8a9d13da 0x92c4e08e1b13ea 0x2e61a489890f8a) (w 0x92e30d84ed0ce5 0x313a05cc0b913e1 0x40ba129c38d085a 0xfd61668d9714ea))) (q (q (w 0x3392037c06f1c31 0x3a30ac3970d42 0x824316446788ce 0x18b633f8b3b0cfe) (w 0x1afc3568cdd0e75 0x1afe25d8a888ce7 0x1ce41ab849b1d0d 0x126e38b868d1eca)) (q (w 0x376a2fec4d50bf9 0x1a1c7728adf04f6 0x1664005427b9ce6 0x10c458b45998b52) (w 0x142611985088b53 0xd62397c0390439 0x13a439143598d0e 0x175c55c8c4a8e47)))) (q (q (q (w 0x2c4c00747398df6 0x524698473b9166 0x2b8c64b83fb0b7a 0x1bec2eb8423010e) (w 0x5260ef88ff09f6 0x1aa46a98bd917bd 0x1d5c262873887f7 0xc6e2eb85110636)) (q (w 0x28c403d82850015 0x1316274800a80f7 0x183427485970015 0x165e0f48f111b76) (w 0x84c6558ca30015 0x4605580109013 0x20ae65585dd0015 0x328c65383650015))) (q (q (w 0x1f4007436583d2 0x2e44ee407d80e6 0x3b4290801a905b 0x3ba471f854c9067) (w 0x1bec3aa87570dca 0x1d5610c800a8a9b 0x20e657c83810c51 0x2a426c3e11e95)) (q (w 0x181c00548539646 0xa14391860783be 0x163c005485d8bae 0x2b4005458f9d8e) (w 0x1c7428b82da90c3 0x2e1c11e800a90c7 0x8f637d87171d96 0x394409883610015))))) (q (q (q (q (w 0x1666765859890cb 0x166427d81490c21 0x2a0a4c5d71d5e 0x16660e789811c76) (w 0x622214c7170851 0x160c5538a371806 0x18466ed8f0a8313 0x199c44dc4f50015)) (q (w 0x175c65c86e307f6 0x1d44005466797e6 0x32a24dcecb0936 0xb860e4809505c2) (w 0x1d4633d83e11261 0x196244fc5bf0e3d 0x15442a786e50822 0xaec12246598df6))) (q (q (w 0x15e02b875b08de 0x15a15cc2b90489 0x76c70842bb8dda 0xa4a46dca6108df) (w 0xadc13f825d03fa 0x33440a048e1844a 0x4a410b41138226 0x33043728056842f)) (q (w 0x15e2eb86fb199a 0x153a480c1310211 0x4dc37d8d910576 0x66e0cd8fa08577) (w 0x15762f2815f0ab9 0x91215cc0510571 0x1d6c67d86b100a2 0x364437d86e50dda)))) (q (q (q (w 0x3d741ae82368eb7 0x1d6e2f5875a923b 0x11ae432846b14b9 0x3d2a248c49107b9) (w 0x247e2c18a372182 0x3d2c398802506b9 0x962c18a370312 0x1cb4395858d07b9)) (q (w 0xd760308fe88313 0x19ae861871b0cd5 0x214a495c2f30fc1 0x175c37d8d850f12) (w 0x214e24c830a8f13 0x124247fc8ff0e75 0x160c11b8f4b1a4e 0x1d6c0da4491946e))) (q (q (w 0x1d6e2f5813703b6 0xd5a394c3dd0e51 0x1bec4b2849b0d62 0x1c742f08d7a8937) (w 0x19ac01486890016 0x3a2f0c6a901be 0x29c0ad80cb00ee 0x6c404f84f9184e)) (q (w 0x16645f781b51322 0x1662498c1c9025e 0x1dc3aa494d825e 0x6940c640098012) (w 0x2fcc486800a831b 0x3b0410e490d8d52 0x16762ce800a92a3 0x10ee64c86c90875)))))))) (q (q (q (q (q (q (q (w 0x410a364c09707b5 0xc6a138c2710902 0x1bec647802d0332 0x2d9433341999012) (w 0x3a0ccc1990637 0x76c10c4667821e 0x1444088817692b7 0x25be0438b6a92db)) (q (w 0x72410c88610191 0x2044c1c2eb10c3 0x2636276800a9313 0x2666175821910c2) (w 0x2bc466499d970e 0x2044ce40af92f6 0x26964199092933b 0x17a40be89570015))) (q (q (w 0xec40558d17035a 0x7240a18ba70702 0x103a0becb65170e 0x13b405687d70bd2) (w 0x103e5b281c90286 0x17d44abca1f1b89 0x26946e249b98b92 0x16042ba869f1926)) (q (w 0x17dc50f8470934b 0x10ca2e1c5c309ae 0x1b8c78c8c91002a 0x115200ac73f0326) (w 0x29821aec44f06ba 0x25c27c846f15ee 0x2e9c53081928867 0x39ec4898b431e32)))) (q (q (q (w 0x27065b2868d0c36 0x39ea1cec2050739 0x3dac34389c11f12 0x16d446d49c19bb6) (w 0x2e1c025800b15ee 0x2d944e0840f02fa 0x1db417b83108097 0x13bc22a83e90836)) (q (w 0x20ce26e883300ce 0x103c0be84330015 0x2a0becb65170e 0x2e1c207817d0b6a) (w 0x1f8481283dc82fb 0x25441e82228867 0x266246dcb65011e 0x2b3448449998392))) (q (q (w 0x273e6e783950782 0x6e40e0899d11b1 0x2cb429e89cf133b 0x2e1c41c88ac93bb) (w 0x25e44ee8a171d96 0x239a41ccb65165a 0x239e2e484d30d3e 0x236241cc33b1071)) (q (w 0x262626884dd1312 0x37046db898311b1 0x3c24709813e9307 0x36524eecb650df6) (w 0x2ca44eb42a7854e 0x25e241ccb2d1072 0x6fc6e789df8676 0x144429a89e781ce))))) (q (q (q (q (w 0x275c47989dd142e 0x3fc0bf800e93d3 0x16144f449eb8a22 0x1f1441c857311e6) (w 0x27a62888d1a9073 0x27a24f7c82f001d 0x275c2c588f30ae6 0x1f1441c8a150b06)) (q (w 0x37c19b88ac9073 0x275c4f488f293eb 0x81430e88ec93f3 0x254679f89508c3b) (w 0x23ba513c10b11e1 0x17a46f748ef8216 0x289c30e88ef1463 0x314457283e101ce))) (q (q (w 0x35e5b28a9d01ae 0x29a4477ce1b13b5 0x35c29786410086 0x1c942c1858b13f2) (w 0x8f2021c8390ae6 0x25448bc40d796ca 0x8b45aa423d87f2 0x28c46c8897905e6)) (q (w 0x6fc28889dd142e 0x23cc1f0861d13fa 0x27ac5038a151652 0x14d4654853301ce) (w 0x20e42b989d70a22 0x5f4124452f8086 0x1984320c71511b2 0xe0410e47158776)))) (q (q (q (w 0x1a1c73d80150072 0x71c38a89fd1ed6 0x39c28f8a151392 0x295c0c1800e802b) (w 0xd0c0e381310e2b 0x15cc0738521002a 0x161447980431072 0x12c4bc49518a5e)) (q (w 0x1c1c46c8ac503b6 0xe0473789b9088e 0x1fdc42b88bf1a2a 0xe4606840b043a) (w 0x39ec0fe8a1707c2 0x186c7b58f0b0d0e 0x15cc4e4826313fa 0x28544d98a0d1072))) (q (q (w 0x1614479851f0086 0x36fa01cc9510a5e 0x4c46e08ab51cd2 0x285401c8343170e) (w 0x14bc2c288f30086 0x2d1a01ccb65140e 0x197c320404b83b6 0x10c50a88390776)) (q (w 0x148401c858511e6 0x4e4007440b8a5e 0x4c452b81830ede 0x39c20589c9038e) (w 0x14bc2c288f30776 0x10543ff89568817 0x197c2238b7f10be 0x20ca290c4dd00ce)))))) (q (q (q (q (q (w 0x1fe46e28af51032 0x14844dc85c90fee 0x26cc506817d11b2 0xe432f858511e6) (w 0x98c4fe8f0b142e 0x15cc41c840b0a5e 0x25e2290c043142a 0x3c2c50b85211b9e)) (q (w 0x102c297826313fa 0x10c50a85731072 0x2bd440d89a48a43 0x2e0c3f187e70e22) (w 0x8b41ca8ba5130e 0x23640be897905e6 0x14840e085f90bea 0x98c4fe8f0b142e))) (q (q (w 0x283441c85730cbe 0x23cc0218a151366 0x102c01c852f0b0a 0x21fc17882d88a43) (w 0xe3411286471ab6 0x185c32e8da510ea 0x42145588a1e85b3 0x15d434f8c931b8a)) (q (w 0x1a6c00745758b02 0x15d416c85bf176e 0x23640e082d3122a 0x27f40f8897902fa) (w 0x2c0c1868d047a 0x71c0988e511b82 0x272406b8a17170e 0x20e42b9840b0a42)))) (q (q (q (w 0x10c50a89b3141a 0xe4297858511e6 0x302c39786348073 0x10e3438e4d0dc6) (w 0x285a01ccb2d0071 0x338430340d78332 0x1b6c16d4199839a 0x226c11ec5171bae)) (q (w 0x2c5c098860b1d86 0x112a16cc1df0bb2 0x102e51c860d09ea 0x27c2290c0810d91) (w 0x2cb42b9803905b2 0x120c338800a8a5f 0xb1455945759646 0x47409b87bc8b03))) (q (q (w 0x15d62ec85748beb 0xe459689f10ae6 0xe42ec89f08bf3 0x140446c4607965a) (w 0x387c0dc81bb0c16 0x15cc3038f1d12f2 0x275c01c89f1141a 0x23cc2fc8a150b22)) (q (w 0xa12297cb2d0a5e 0x13ec27a800b17e6 0x285c2fcceff1336 0xe459689f10a5e) (w 0x29cc31340398ae6 0x14be5b283770396 0x155a16bc2d72209 0x6ac0c746078d7e))))) (q (q (q (q (w 0x72c081815b1002 0x1bfc74d410396ca 0x72e26586b68357 0x23aa265cb651621) (w 0x2a1a313c7bf1036 0x32a429988371a5a 0x1c64479858513ae 0x39341bc8a710dca)) (q (w 0x264c2b98adf0d0e 0x197455489788c83 0xf8450383390c2e 0x32a429980e713d6) (w 0x15cc4eb85110a6a 0x22b2323c0391326 0x19c654385510ad6 0x191c2c2852f11e5))) (q (q (w 0x2854703864113fa 0x27c401c89930ae6 0x160c2c589f88a5f 0x14be2b989f10a5e) (w 0x7a42c8880913ad 0xe44c9811b142a 0xd9447946418a5e 0xe44c9852f0c82)) (q (w 0x396c4fe4039965a 0x16c42cf800a8a5f 0x191e6c588ac8c83 0x1a36765874f13b9) (w 0x315450a85bf1e29 0x50e38181431a22 0x20bc0a28df508cd 0x170a233c5110e06)))) (q (q (q (w 0x2f5c45c84d30ffe 0x134e3848bc5172a 0x228a34dcbe70015 0x1b4c7ba45e78bce) (w 0x1bb415c8ef28d6f 0x22b215ccc990dde 0x2a35fca65047a 0x9fa364ca651bae)) (q (w 0x2d94539427f96ca 0xcd65b283348dc7 0x33721b4cb6506d1 0x2d941ab46ef96ca) (w 0x1cbe5b28ce686af 0x11e23decb6512a9 0x2d946f5447996ca 0x20065b28e0c8fcf))) (q (q (w 0x363a419cb6519ad 0x2d94704483996ca 0x228e5b28f5290eb 0x3d1a2ddcb650b75) (w 0x2d942f148eb96ca 0x24565b2910e8bc7 0x4482315cb650c55 0x2d9434c495196ca)) (q (w 0x25565b289908d33 0x213a44acb651129 0x2d944b3484f96ca 0x7865b281e092af) (w 0x18c24b3cb651929 0x2d940a7463196ca 0x5565b28154829f 0x345a1afcb6506bd))))))) (q (q (q (q (w 0x2d944e1498796ca 0x36e5b280da9323 0x39a241ecb651079 0x2d9478449a596ca) (w 0x270e5b28e729373 0x2f7a1d6cb650759 0x2d9461349dd96ca 0x8ee5b2823a93f3)) (q (w 0x62a279cb6509e5 0x2d9405f418b96ca 0x18a65b28628817f 0x1bd21bfcb6506fd) (w 0x2d9457146f596ca 0x29065b28cf89473 0x31322e8cb650ba1 0x2d941114a4796ca))) (q (q (w 0x5265b281488447 0x19ca47dcb6511f5 0x2d941fd467396ca 0x9ee5b2827a87f7) (w 0x1572470cb6511c1 0x2d9424d455d96ca 0x24c65b289308937 0x3a52ac4cb142d)) (q (w 0x32a44f54a6181b6 0xae40da49eb9ba6 0x93e087824e8573 0x29c638c85650e7d) (w 0xaea539cb710c09 0x17ac1da8a5d0dca 0x74c7ab82b88577 0x4f438181371bae)))) (q (q (q (w 0x264a09ecf591932 0xf1c65942b99c0e 0x1b6c58d81b513fa 0x153c2a884111932) (w 0x4c42888a071392 0x100c4fe455183a2 0x29de2d785310a66 0xae453b8d0f0aa1)) (q (w 0x144450389791326 0x398c72a455193ae 0x5dc29a81511b5a 0x3a5c4fe80e7049e) (w 0x4c40e88a6d0a62 0x28545a088b90ef6 0x23cc4eb85110aa2 0x281c4bc89f11326))) (q (q (w 0x192c20a894882ef 0xfa41f186d31c62 0x1f74585852d1786 0xe8469f87e310ee) (w 0x8b432f80f305e6 0x5dc20aca6d07d3 0x27244798a0d0072 0x5de503897913e2)) (q (w 0x5dc2a8cebf142d 0x5dc20a89d682ef 0x23cc5068039140e 0x5de4bc89f11392) (w 0x1056288874f13d5 0x1054369c4310e91 0x25264eb888913ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,16979255381),(4,631415312986687513696110944308),(5,14631420108),(6,77078171432251272691630132),(7,9798992004),(8,1035919733248090153),(9,77077212075463598836686900),(10,185596734784992341760517743635382071198111260322635797),(11,139101174456467),(13,8296317647994327530687072294838290),(14,792724804889280552),(15,59156649663194098976360092661241380869),(16,15384823265848149098501),(18,126035128831256813606862892),(20,589330793846625478553500041268),(21,515044718533180521813973803150),(22,123709488275657),(24,37782510824075525559132180),(27,8449626715836416032917),(28,14429167669),(31,123709353992325),(32,138555176222816),(33,9335083946569523175465),(35,3136266277794537988117),(36,69124886068490538565258403122912862249),(37,905309846831792273),(38,74357719596926305678991495),(42,519972560685230348484481522552444830597164),(43,5172583969359257542092135320436777),(44,68916187962248216017543208),(45,4095636594410358407207),(53,17114554551),(55,6493974569610130808872),(56,923348435066822791),(57,9195020328),(60,7674624745369370665000),(61,9408875429215654707393),(62,9799016488),(64,9731907624),(66,1013430876330598560),(67,13490004008),(68,7379346223155702169641),(81,515044717463179285298995593348),(84,71938096854073946101915783),(87,8117387133884368863248),(90,67102983767830900373586054),(92,15033172055),(94,15975173135896802664489),(95,106115691421853),(97,172881056593825229180821824692001907785772),(98,2576128489249363496369355745583157),(103,3099219652964123844614),(105,1270064574820999191),(106,31133049917338539434254358),(107,1117016417076158590),(108,1491011),(109,8523427206779434082451),(110,257522661737848336671320743977),(111,127008962699471),(112,8322211925),(113,125907840344240),(123,1918587496001439842308),(126,10000425012),(128,8117414157133615882292),(129,66498779261061054690648209),(130,959351393092788276),(132,82473305383045),(134,10000310324),(136,14295408692),(137,66497856856305024539598900),(138,69218862224589580804358277),(139,117108525670452),(140,1720444882952609847),(141,139103322169537),(146,6287759922768338584462920419164164),(148,103915459944500),(150,1237124),(153,31435871780660140451487751),(154,1117012568382734481),(156,968374535735902355),(157,123709957972125),(158,569520428339951001955044917289),(159,1148554259388358860),(160,846774597487591476),(161,5030569960305223288482317042188317),(162,968389382095954055),(163,37782658488106155097006109),(164,9408852905719758397480),(165,4612100396326914007069),(167,139102516682909),(170,76473081477279882985767057),(171,999912929481638033),(176,6936696433976699617332),(182,15385147562959034818613),(183,15237582622516415488022),(186,11074183220),(187,5030607101831464439256292308549685),(188,140202162667718),(190,1139528915506929809),(191,127008023134343),(193,905311496569012357),(195,767554863178799545422083964932),(196,940872213290207926766048493612),(197,9298199470020815724701),(198,67404551139949553256620172),(202,2695489),(203,7674638251220450508936),(204,9408852909568586104989),(205,5172633488774402086597522269307020),(207,14430101639),(208,2576128491667288976621953020477446),(209,37783433282871452972195881),(211,495471897899022131086467946101031225884692),(213,1040453574143393927),(219,999903581216817175),(222,4686035998008269840401),(226,8523364146483743998084),(229,8228180198765087563912),(234,106115624304785),(235,68009087940328049276493959),(236,123709488210113),(240,7674714834405153710222),(241,8301827553025110147208),(242,936854835097075848),(245,123709823656081),(246,51509734987502575441508606129801043986),(247,250093206785087918140614320157),(248,31133566480215799031472148),(249,136354408931537),(250,15369674953),(251,8523364151436378710183),(252,96718751479049957876768785),(253,12986944728737324965905),(262,3456759802112935789787084583571171159027449877),(263,95118829854760),(264,125905692565544),(265,123709488210080),(266,4990044760015360108759078902612101),(267,8449410521610939695156),(268,7563957791726800871560),(269,125905155432500),(270,774709854475821097),(271,1026915284114505769),(272,1026911433608568873),(273,67102393526067036201074820),(277,16912449588),(280,136349240819719),(282,10847144907794660253702),(283,1711436585126076501),(284,42374254104860319524718081186244755496),(285,990898032773144724),(286,1013430327111295126),(289,819750800901324841),(290,1035923583015108649),(291,37782658542159797596454929),(292,1116998272918396969),(293,74357719596936201887989905),(295,125908511531141),(297,631423777755140872549398274111),(298,37782916828106973113630756),(305,3726625148993387438100),(306,100067437764742),(307,4612167960768899620905),(308,125732122554547016065908743),(309,8486204891529061244949),(310,8449626707035758698537),(312,940872212478506147679471943739),(313,17614096561584327188257083269163991089),(314,38085074311363111413989420),(317,1139537714687410369),(319,12483674284),(322,1148544363515273416),(323,114859759342613973703311405),(324,1499188),(325,139653413183653),(326,17114456127),(327,11437553328486693134374),(328,3579091736499086163988),(329,842263300809064500),(331,864746109674258496),(333,124825428261902436262141993),(334,138554371768461),(337,999919526551462038),(339,4095636594410358448172),(340,3984960646211910934569),(341,68010121052583865559023670),(342,1720444885033271343),(344,9372008965413839175854),(348,16643522600),(349,1148544363246575657),(350,139100906020916),(362,140203236540614),(363,6457081081462711713832),(364,123709823836317),(365,1126023616599310493),(366,2576175538225075449395465035399212),(367,5152286701149666038394332898271368),(368,7674624743720103247912),(369,628940642424331268322118254734),(370,1720444883154198590),(371,112713432309933),(373,11879456808),(375,1139540462795194525),(382,1135012671898484789),(383,12013690932),(384,609128765908023778923515134096),(386,572010484829167686),(387,38386863053418397889200148),(388,614076294640225619794312962101),(389,228702781161520),(390,1387138925356941332),(393,1072094460589134904923127193636),(394,1013420430432927880),(395,103372308125991632708026390),(396,12684927028),(397,140203236532439),(398,9298023808194401632309),(399,139100905775156),(401,257522661627091298389806456873),(403,8377402720568368475406257415856166),(407,120960574963764),(410,103915527053364),(411,1040457422635442381),(413,1499176),(415,1581108),(416,10957834409674621231145),(417,127008023060627),(418,2039860),(419,123709957939393),(421,12986944728738264948768),(422,118211795779636),(423,1117016416606322848),(425,15237452002731508555814),(426,15975429841075831218202),(427,139100905914420),(428,76473339781261803480842292),(430,446468079780808867878734050117595882135570),(431,1013423725679353992),(432,140202431144086),(433,1535796198584524836),(434,123709488111773),(436,106115557081245),(437,1878068120661958733),(438,12544902944752088530996),(439,1139527817807241268),(440,1108012517295775942),(441,1071983718800367782),(442,66196547806157397262729348),(443,139102986444973),(445,118208037281844),(446,9335083923479846879284),(447,990909025003536436),(449,140204712501300),(450,4624934147632914851794180778467380),(451,1026937826451808308),(452,9298154414233064145051),(453,19647332212727234408218646),(462,1032473428561973810413603037225),(463,135254360244371),(464,1878051627853062164),(465,1148557008100139191),(466,1391681012522197021),(467,115465919361872275654205518),(469,309517049787042104611669819408),(470,140202632208556),(471,628943060755671405290886438953),(473,4685909891720541544477),(475,9408839372927153684625),(476,1013427027905683604),(478,71637304380335269904613428),(484,1031441426817859781),(486,1013427027905683508),(487,9298230995219213844621),(488,262473514794769751731304177668),(489,138555176222784),(490,2535563671855190644012429787316228),(491,30226798351064124178899015),(492,7674683292164526555269),(493,7563885725885284810792),(494,4021840609816753848364),(495,224307217989731),(498,1013430326977495200),(500,17614360272527487489519305460594057245),(501,2531928083851478387790137178115815679361680102771778764844),(504,31133566480225694770438185),(505,257513593465923039463133675537),(506,1000349247404609903721594560550),(509,140204578758864),(510,117112150016204),(515,1031444175261311109),(517,9335169517714444837024),(518,1026932878649892996),(519,968387731620339857),(522,5132063717807236945820381498425544),(528,103669226418631032005124134),(529,114362699792424),(530,1753174),(532,1148557008301170740),(534,1148548762098712766),(537,762604010232545085105524555817),(540,963883583378350214),(541,69521425910061392343842976),(542,1035945575462789254),(543,65965028594442885849791366539604541461),(547,12986944728737325260817),(549,1117016417613045964),(550,31133418946813200335183910),(555,846820508001935232743575568406),(556,8486470664937690030214),(557,1148548762098589886),(563,968391031363395741),(564,8302025742195241394309),(565,140203102232777),(566,1148557009845133495),(567,8117490733720443977873),(568,15053020595190753755202),(570,124825391327875845084078121),(571,119860593524838),(572,140203236368577),(573,33551455035463848864268334),(575,1148556458747240655),(576,32946918338680239438708780),(577,139103322202327),(580,1585320401457225760),(581,932349587209011350),(582,563003286044237856),(583,1711436586065436741),(584,126035128831256813606649900),(585,38388006918185803495940137),(586,31133049908330788611571716),(587,126035128835749417312296977),(588,15385615950514420883509),(589,1148557008570081332),(590,9408956496197231910951),(594,7859020123015071555636),(596,14093884498192760496175),(599,140204712845495),(600,7708107968795214563182757821292576),(602,114362699792519),(604,1361640230023039850450569270166499610579263689588428312428110367735812),(606,38386604889082705694171191),(607,118207835955252),(608,1139547060267827360),(610,123709689569484),(612,99135754568058423864770628),(613,140202162528413),(617,21104029996758604115306912148063854624),(620,250093207781356225952919879697),(623,831925025839625061987854589985),(624,14094753694022233497647),(625,762603104460553606615871422470),(627,7637857377803532640389),(629,1040449725382860933),(631,99135754568056224505733137),(633,7785233146720233341073),(635,123709488177345),(644,56494340011320368198414025008213188628),(647,11363649242107862032389),(653,123708817088645),(654,1116972981668618372),(656,923325895078453288),(658,3456759802611396243640586916833859183545827332),(663,1117007070555930724),(664,463926290647785513),(667,127008962617540),(675,1139534415213010996),(677,15237433991083321770006),(678,9408875427566387265726),(679,122060220711062),(680,136353871995006),(682,140202162593927),(685,1116972981668667524),(686,9408825852231861542964),(687,9150657026126594252839),(688,7748326147773932134452),(689,169337743122452),(691,123709756670112),(692,968391031362986036),(694,26297162171439285639913479),(695,1031448024021835924),(696,76171108312835801694470319),(698,139103322210519),(701,1531277205459083332),(702,99135754568062822179741766),(704,438256465979047411183517958173),(711,1148553160010858686),(714,76473634906643487004221587),(715,123709958037697),(716,9408758316379996864657),(717,765084727047614655724807184425),(718,1139532216055480524),(720,63473212966837899587181743815665393708),(721,1139527260870180919),(724,127008694264015),(731,120960709206068),(732,140204712886445),(733,1148515222295814196),(737,435582533303409925842277213869775713214505),(743,9335079439119793856599),(744,77076695566629534834950196),(752,631419243951203861272698716201),(753,1148557008100360244),(755,140202162643134),(759,1144037465621446861),(762,614083244819841616814673403933),(764,140202833838295),(766,106389051217826614836723729),(771,609137834143087116481216250006),(776,9408979015306558734536),(778,14093884498193162969135),(780,140202431127709),(782,3800484180133484503060),(785,9408979024653011574988),(787,578520902354251256326222122609544324784136),(788,17114521772),(789,1148513574035103796),(790,37783433336941040000999469),(791,631424986976031819071848169606),(792,990909029500059796),(797,4259615214474626482376950595803867541219426348),(800,121510330744989),(801,1013423728363749521),(803,74961444515354237941719180),(804,11806488217657465561117),(806,1022571721747150195295640870967),(807,16710942784),(809,130857387475110),(811,13208364209366676987945),(812,8377266582831491193191153260748841),(817,138555176222774),(819,117107988775046),(820,539799287857172058024212349070),(821,9408879935012694573097),(824,74962477582580656228229270),(825,9335178532611019120833),(826,999917328803684502),(827,1540282755446136851),(828,216060880781411),(833,1639370194458083372),(834,1648386740299874350),(838,1148557009845149909),(841,136352931922057),(842,1139540462392287380),(844,1139523418150256797),(845,1108003719659225238),(849,3300654585889090928969156612836980741860638724),(850,1648378493358686254),(851,936835043887792261),(857,42207532655818064223487422742362464392),(859,15237506058024617926694),(860,72241841050086835198623894),(861,1031448572971753524),(862,1112493574183149725),(863,74961702819326261690867862),(868,9076811512392449597590),(873,15503909071),(876,123709823778973),(881,12953575596),(887,139101174472878),(889,314474552969070140199497277476),(890,9335047911177784369204),(891,15237582629110666403887),(905,37783433354946639397535773),(906,64987179116066211489808530),(909,140203236565127),(911,1148553160883421371),(913,1135030816055394511),(915,69521425950593788385951894),(916,7707625171273383367602563061235756),(919,1148553159809417388),(921,62568921720526574835605640),(922,15975348768584748933125),(923,125907840344200),(924,77077507516134644034158792),(925,1031448024156020882),(926,9335169511116435431612),(928,25692699261630871540932613),(932,14430101702),(935,1139547059999383758),(936,15385652018895737552981),(938,65894058020277164241461384),(939,140203706269886),(940,267917366304858986892813368242517855957049888458981442),(941,631418941203127517616257769513),(942,1751936540138848260),(943,8191210140627708854419),(944,1769950938648330244),(945,1787965337157812228),(946,1860020734655873062),(947,1751958533056086060),(948,1823994134176776196),(949,3318039),(950,1842008532686258180),(951,614079015092353718873641615413),(952,1878069770264682516),(953,136354543141024),(954,31133308234815862091358230),(955,9298276022415903858738),(956,1769972931565568044),(957,3547445),(958,563000536660877332),(959,10537312308),(961,5111711971772292256281481385705525),(962,3481873),(963,1878070867561734170),(964,140204712927447),(965,3252501),(966,37782510954696407427350560),(968,3252503),(969,125909249400884),(970,139104060145843),(971,1139541562978214089),(972,1026935627428962436),(973,3318043),(974,3350811),(975,2629917),(976,93997782959210404992327709),(977,3514653),(978,3547421),(980,17281728725311295388871088463302262801),(981,2150183025642303247206571399487492),(982,1031442526463107124),(983,126038634221541425678819369),(984,614076294640225619793507557417),(985,3252519),(987,3350823),(990,140204712845364),(991,3481897),(992,2109625638609076444636702149255176),(993,3547433),(994,2039848),(995,14499618272979467206722),(996,1783483730447679532),(997,69288159443514898147943011749539758086),(998,1819512527466643500),(999,1842030525603495980),(1000,314473646274736963220564008998),(1001,115758705980227952252215369),(1003,7674624745370176069774),(1004,103064763508823717417771046),(1007,3456759802610970310560007358970267057571020804),(1008,1387137825644060713),(1010,3137847),(1011,12953534641),(1013,3547447),(1014,14942340130748496445506),(1015,123709756710964),(1016,257511175503540295367743766536),(1017,792708303892570149),(1023,3547457),(1024,1148553160883306641),(1025,4612172460519632535584),(1026,29961965646353113902888719171839629873414008258626),(1027,886396201694690895436865437737),(1028,123709488275616),(1029,126038375570807626536493097),(1030,86321730297989),(1031,56826647007791321735487001621160362056),(1032,89464347903048400192700433),(1036,3449161),(1037,3481929),(1038,3514697),(1040,125359158239381),(1041,8302030245798761529416),(1042,14610298737421724516418),(1043,1878068121400131634),(1044,421971238626495623837783361260723659489286),(1045,1013432526000717984),(1046,15034138720),(1047,117110270566547),(1049,140203236270257),(1051,1031444175731146949),(1052,981902929958609095),(1054,17114325164),(1056,71939794157203906228519044),(1058,3449175),(1060,314467903397401870129397424169),(1062,1878109354898235477),(1063,139102986444974),(1064,1860056471401119795),(1065,567014320503618315071777054768),(1068,9372022455321329352886),(1069,3514721),(1070,631425590848695363870840651933),(1072,8043717261627418091656),(1073,1148541614736203933),(1074,140202162618569),(1075,8302034745000006516893),(1076,959366782899519542),(1077,126034501659974905484714052),(1078,14056905430107952029764),(1079,3481957),(1080,1071986467646447789),(1082,1040453574142902404),(1084,9076816019291618295955),(1085,3481959),(1088,8376949633909195151592244694401028),(1089,89462466222551896017911816),(1092,139102919499976),(1094,120410818715796),(1098,1148557005885464733),(1100,65803722637912206327439342975991750722),(1101,123709689569486),(1102,1860053722890649650),(1103,1148553160883134559),(1104,127008694149255),(1105,1139548159443722414),(1106,1139534415078768788),(1107,6247244621162274576897000062631940),(1108,762603103169222970812420751366),(1109,435579043755362817560307754595932474654752),(1110,136354073264332),(1112,125908847075461),(1113,125909182521477),(1117,38386973832963681350492182),(1118,76775276079250882472517685),(1123,10804756496),(1124,127008962355252),(1125,37782658542155949306093600),(1128,2398355982999064150038),(1130,10134519862),(1133,77077212075463599038013581),(1134,136351724003460),(1135,4685909891720541708343),(1136,49185310210178036726575789556455833641),(1139,38387195238936259928244256),(1140,1040457421293019302),(1141,9335115471767049961629),(1142,13134545706772720951337),(1143,136903425769556),(1146,765084727047605651275338293284),(1148,47834460495901),(1149,1148557006959206557),(1150,140202833838225),(1151,1148543814162112713),(1152,118207433285765),(1153,38385793097221178457899044),(1154,1540284404982276118),(1155,1139537163924963430),(1156,93694924242954495960981525),(1157,38388006882169101574660118),(1158,1148544913942257870),(1159,1540300897656692758),(1160,1873533182335492113),(1161,127008761110703),(1162,12819292332),(1163,14647097636781151133702),(1164,17114521798),(1165,13134568225872583925796),(1166,4650222623862570666762513321900559145638445060),(1167,126043946487515687529652268),(1168,1130524467044843668),(1169,67103315809224227145515142),(1170,37782916774043986040168465),(1171,34894767854671321805733466409742792947035095285804),(1172,208915598630997),(1173,1387138925357015081),(1174,484579372508127609298420768501293839138852),(1175,1135034113918247005),(1176,9408839381175034421393),(1177,1031444175261040773),(1178,16643522612),(1179,4685909891720541642807),(1180,126038375570805975390003241),(1181,8458066892318872296220172021776456),(1182,130857723043985),(1183,139654687866934),(1184,250093207781356225953725227025),(1185,4624840046958788058131017817727004),(1186,4612122917624860950560),(1187,1040455223410811063),(1188,9335169521012644053076),(1189,3099179116718851170310),(1190,9408758316381741752465),(1191,12986944728737727979552),(1192,67102135280663800793243798),(1193,38388006895683749955239965),(1194,8191178622027387027601),(1195,9335043388883103547537),(1196,4575283464424686755886),(1197,923334691171475592),(1198,435582533303409924331009249875999374778397),(1199,59488125375526724659727937540952178758),(1200,114860939934234693262360653),(1202,140204712960188),(1203,139102516748445),(1206,118211795853364),(1207,117111747321896),(1208,1711436585126076445),(1211,3173137230899041058820),(1215,65803925514002631188525785215066701853),(1216,1148538314254688406),(1217,9150566955790159380496),(1219,8191322743263783526545),(1220,74961444303641619443818536),(1222,119860794851473),(1223,16710983744),(1224,127008492937348),(1226,37782658519626953905217568),(1228,981871040161447976),(1229,140202833838287),(1230,626472621212025596275069354017),(1231,1148536116775346377),(1232,115457101809195093984813111),(1233,1139540462392541341),(1234,116011966808201),(1235,1139532216055480455),(1236,2398315447853504561184),(1237,11437553313092724973609),(1238,15503982688),(1239,3800421137435417001991),(1240,572025877857476637),(1242,136349240836228),(1243,17114603721),(1244,1148557009710989532),(1245,1441205211435089949),(1246,257519336601526065335468851208),(1248,5132021627240958690707957777432733),(1249,139103590424753),(1253,140203236507841),(1255,38386567995586860485615648),(1256,126034243351505880654094372),(1258,4612122919273859915805),(1260,314474552489409746191140593681),(1262,9408970011955728621740),(1263,16643440680),(1264,623993417067295968429570400392),(1265,257520848090887012944982867976),(1267,614063296658239140910489468957),(1268,120960709206173),(1271,959367336481046660),(1273,127008023109798),(1274,9150625517982573060309),(1276,12483698833),(1277,124825428261900238379884582),(1279,1531277205459083284),(1282,15237573608719084118071),(1287,89464532510094128935411720),(1288,37783433323421443952320585),(1293,12618036868861838114889),(1294,12618036870511105556559),(1295,123624471543818438381477920),(1296,1720444885033271358),(1297,13134536689678197006341),(1298,6383316631413488566420),(1299,1035945022283628572),(1300,8080633274370245238932),(1301,3416421),(1302,99135754568063921825587208),(1303,3383639),(1304,1031446924644491461),(1305,255044061059611549399232200712),(1306,3383607),(1307,3416445),(1308,968384434159108228),(1309,37783433354953239219109968),(1310,38388006945224996063715360),(1311,8302021209458690121872),(1312,1148557008100360349),(1313,14905469169393964777511),(1314,68725181423645),(1315,17114456236),(1316,37783433323425292444385353),(1317,1116968033194614833),(1318,15101296785),(1319,1540282755446104086),(1320,138003474981012),(1321,1139540462862508180),(1322,1117010918041165950),(1323,968384431541878919),(1324,1139536614907257008),(1325,1148539965200285846),(1326,17114521810),(1327,3383679),(1328,69823915677937124003332228),(1329,2398355982999265476630),(1330,1013428127551529110),(1331,65894316423338275531956356),(1332,314474552710815711071929016361),(1333,103374594950229797806350343),(1334,524328),(1335,1067469668241670228),(1336,1139540462795194523),(1337,29319845709414272392757277),(1338,14905446628856175190060),(1340,2892061),(1341,140204712886460),(1342,314474552489405253587300704309),(1343,139103322153120),(1344,16980386005),(1345,262470492369558262365773406226),(1346,76170591758968490734878868),(1347,1108003719927685270),(1349,311994441502525245713119985710),(1350,29319919527919614859411478),(1351,3137889),(1352,905311496099233927),(1353,12544240881519320178708),(1355,124834577955048838641868832),(1356,123705125666952),(1357,64382863906313925882445969),(1358,2040039),(1360,123708950937735),(1361,3800484176835083935785),(1362,609136020496080754006671147156),(1363,3416405),(1365,29319919527919614859722784),(1366,2892097),(1367,1445708813008764960),(1369,210469454010727376716709494813),(1370,1040449725517078678),(1371,3449173),(1375,426024),(1378,14093884496543291547703),(1379,1013431976714698897),(1380,257520848017014461657402974216),(1383,855770251199168654),(1384,19647332203720035019259924),(1385,122406174444905658178486278),(1387,999885439275024526),(1388,123709823721632),(1389,8412674674293281546372),(1390,136349441753140),(1392,262470492037476332793191841836),(1395,314467903397401868480129982505),(1396,1878047778421514260),(1397,139103723847767),(1398,172881056756032506483387056553678235385860),(1399,136902083084342),(1401,112713432350856),(1402,3416373),(1403,114358941220999),(1405,4612077878327770497053),(1406,31435871731117794429165575),(1407,292766415063351318),(1409,74357719596934553090506952),(1410,8486484173537817460935),(1411,3137857),(1412,1148557009710989502),(1413,3514709),(1415,16710631478),(1418,1013427024684040328),(1419,15101255878),(1420,3383655),(1421,31133566426180849974550569),(1424,9335052421375286984858),(1426,1387164214258737193),(1427,17114603728),(1428,139102651064477),(1430,2040023),(1431,15237402456538739040278),(1434,1071983718196174983),(1436,2398355982999265525792),(1438,169882936098908),(1439,4612235508163019046932),(1440,1711437685778554909),(1443,905311496099233937),(1445,38388006873149807222210598),(1446,136903425425460),(1447,9408879935014238224577),(1448,11437553318590417354790),(1450,4685765758937930711072),(1451,4686035995257544826928),(1452,4612235510912603635741),(1453,31435797800010367656861704),(1454,945824577910268267328631742508),(1455,973058653721318497156032217154),(1456,63145470000283397004486604245535563805),(1457,628941247698974383220416757902),(1459,176480005865564),(1462,4612235508163019161636),(1463,37783433305389451108974621),(1464,1589824000480419869),(1466,117111747141780),(1468,1724930340168548422),(1469,2892105),(1470,257520848017045989606123896840),(1471,257520848090832965900962103304),(1473,38387896201690914952200230),(1474,130855843782823),(1475,139102919516317),(1476,968371786755506323),(1478,3449129),(1479,63145470000283397004500115044417675293),(1480,229256563998812),(1481,194072191909980),(1482,4612235510914415722528),(1483,169328482099236),(1484,1040435979809603719),(1485,8080543202377496428684),(1486,12618144956902162448454),(1487,1117018058960478249),(1489,127007486189744),(1490,1396149973036736550),(1492,14942785995908504469570),(1494,38387896215219308503482400),(1495,628940642424331266672850813070),(1496,31133566511758590756855849),(1497,3121495),(1498,3514711),(1499,122060555919507),(1503,11437553318590417379366),(1504,4685896368825018138656),(1506,208915733127260),(1509,194068164886560),(1510,3579091739246523301920),(1511,1531274456545656883),(1512,1540282755446382662),(1513,2398355981899552555040),(1516,15973613741),(1517,3579082721601907925009),(1518,123709353599123),(1520,4686036004053637791776),(1522,130855776870576),(1523,135254628819094),(1524,12544240884268099321929),(1525,3121493),(1526,567044848352607465658708041748),(1527,9408839379524223475862),(1528,563003286044237904),(1529,140203236532443),(1532,4612122911576070422557),(1533,123709822853153),(1535,15385147566807795408964),(1538,1878069770264944708),(1539,1126021967331893405),(1541,139103590695076),(1543,17114456239),(1544,11400659830442998251558),(1545,4501446951832146821140),(1547,1035942826683719814),(1548,1720444882952634419),(1549,12544222866021097775177),(1550,13134536697924534214661),(1551,17114456257),(1552,1112510068535361684),(1553,1148553160883396798),(1556,11437445226701668032534),(1557,1031448573777313925),(1558,123709018448029),(1559,4686035995257544826912),(1560,89464237222577360865640456),(1561,1950114167680049193),(1562,31133566489232894025179177),(1563,15385147562958699012137),(1564,1878069769794920477),(1566,1148541614467711169),(1567,7748434238013413949587),(1568,107598235323386772274356229),(1569,113260906021007),(1572,29319845686888028522807328),(1579,123314344747334449559576642),(1580,12986944728738600427593),(1584,8191075030989150511246),(1585,1441205211434917905),(1586,973052910991602402545413726274),(1587,7674764365205163180177),(1588,37782916814591228576940105),(1591,93393320049403090404974596),(1593,12986944719391476154397),(1595,15973589168),(1596,38388006841624609830600733),(1597,2109625644049759195789689912344598),(1599,936844940499099784),(1600,11806488200064071442464),(1601,123705796321361),(1602,66497856833787026402869393),(1603,257522055577684927996519284744),(1604,123709353918621),(1605,515045625780947561594479673489),(1609,314470321470415540720478142508),(1611,123708548612232),(1612,126457260597391),(1613,31133234447846165530722324),(1614,11843381705806361255968),(1615,123709957988512),(1616,123709488234656),(1617,123709488226464),(1621,123709756711072),(1623,12617996332615961337863),(1625,139105000005820),(1626,38388006895661207953637405),(1628,140204511650014),(1630,114362699776145),(1634,1441187617906696224),(1635,115465919361883271307444302),(1636,74961075566961964667256977),(1637,314474552969101674194794111049),(1641,4685909893919564873760),(1642,1116971876787560489),(1644,125909249663177),(1645,140202833731744),(1647,4612068869479382556701),(1649,117112082342021),(1650,1720444885033402430),(1652,93701159967618915289718806),(1654,136354543165644),(1656,1396163717401862163),(1658,12987079838376621506589),(1659,3099219652963989602310),(1662,1072088114281993257530501275686),(1663,14647106643980540108804),(1664,108202698242201285109932073),(1665,1013428127953821748),(1667,110510986133649),(1670,7637857366808617689224),(1671,136354408882380),(1673,15385052987366054699085),(1676,1148524020469465248),(1683,208915598639163),(1685,9150580475938649784477),(1686,136353871487108),(1690,37480722203628425615786028),(1691,139104865665236),(1695,1387155418165714973),(1696,4686035998006323953693),(1697,4686035998006323896349),(1699,1148547662855405744),(1700,139102516814029),(1701,13208337187768711176199),(1702,136902083084340),(1703,117112082866309),(1708,1639370194458026028),(1709,968378385771675814),(1710,136902620020800),(1711,16644579382),(1712,886461786031288140784654999584),(1713,210015244607582),(1714,519972560299795235629690440237428496515116),(1716,140203236507838),(1717,89464237222577361335427080),(1718,1878069770264682532),(1719,29318849481636657039179805),(1720,238057085739040),(1721,108312969494662),(1722,10920940888539839766533),(1723,135254830145683),(1725,1148555359436914878),(1726,139649050722388),(1727,12987070831176427577376),(1729,8080633258976881049740),(1731,140204712624301),(1733,932341890627543180),(1734,127008023109777),(1736,122060220809399),(1738,4095636594410358423596),(1739,14905446628855839596585),(1740,9408879935014238273736),(1742,4686022485558174400544),(1743,9408956488511255027847),(1744,49186425787276915460773513362661474312),(1745,12544348975607361216585),(1747,1139547059999326365),(1748,1139540462862303419),(1749,932333093527847048),(1750,1117010918779699332),(1751,31133566412661804285370376),(1753,75864707303714712369528861),(1754,122105418783589787157012497),(1757,123709353992352),(1758,1720480069539577939),(1759,1040449725382860936),(1760,136354073288905),(1761,8412674679794329354372),(1763,76170591772475986719899784),(1764,139103590383803),(1767,4685765758938131988500),(1771,1108009218089869462),(1772,122408425186410819356295234),(1773,9335092958719869878472),(1774,1535794549719973938),(1776,3579091739246523187232),(1777,1139547060267884750),(1780,12987070831177568362525),(1784,936861435924906117),(1789,15436906723),(1790,114362699792517),(1791,1139527817203261573),(1792,13023869716791220813832),(1797,1720444885033402462),(1799,1013431976714698780),(1801,140204712829133),(1802,936844940499099788),(1805,2089209),(1806,871608923411475773052359835680),(1807,314474552821352054828417941533),(1808,1441187617638162449),(1810,1067478469435760772),(1811,12101960372664677203976),(1812,117111747322013),(1814,1878069770868924493),(1815,11437445232199360462895),(1817,12102005474083973177412),(1818,1387190605624811561),(1819,7674638256168252850309),(1820,140202431144134),(1821,9408771827179080302737),(1824,123708548612241),(1825,123708951306400),(1827,8781663611061588770958),(1829,1139534415078654100),(1830,139105000005852),(1831,1117024113858846924),(1832,14430101705),(1833,13171389646529085603860),(1835,135255031472338),(1836,125907840303268),(1839,9076870067985174675633),(1840,4686035998008270110749),(1846,37782510954696409709019158),(1848,990912328840544404),(1851,31133566520768538924982345),(1852,129757876101284),(1853,129757876101316),(1854,1108003720128938134),(1857,1148557007496159389),(1860,15200585535083281694728),(1861,6936818032816577216652),(1863,7859258800048003850292),(1864,12986944724889437282336),(1865,12544240884268099248148),(1867,169328482099220),(1871,1108003719927357575),(1872,14430027871),(1876,17114579119),(1877,118210990080145),(1878,15237906891035434999890),(1881,71334740861516989099909253),(1882,1108012517094449353),(1883,1148544913740783817),(1884,8301967182757513920662),(1885,123709958086813),(1887,17114521813),(1890,1013431976714690720),(1893,140204712845519),(1898,6653437518339196800118881595760708),(1901,8449599694789078581381),(1903,1040455223410761861),(1904,17114456254),(1905,9335178530960543547549),(1907,12987079838376689000521),(1909,56494339984085082871243868794341441542),(1910,1013431976714674336),(1914,140204713099439),(1915,129756130836625),(1916,1148541614467653792),(1917,11437553318590417354774),(1922,120960574365829),(1923,1040453574143393942),(1925,140204712960220),(1926,8301958157414907936913),(1929,67),(1930,4686035998008269864989),(1933,175934679687233),(1934,122060220833975),(1935,4612235510914549817373),(1936,1026944424730042468),(1937,1148518522240155798),(1939,1108012517093662759),(1941,1117016417277452492),(1945,8818579612809165349060),(1946,1117016417478811854),(1948,123709488275639),(1949,140203236311206),(1950,2576128490155799620174094440783916),(1956,15089819494550180372486),(1965,136349979156614),(1966,15385147558008279416877),(1969,1013406682913554568),(1971,123709823770784),(1973,139103724937380),(1974,127007486189734),(1975,140204712976574),(1976,4686022490505305563183),(1981,12986944727637813633041),(1985,237503035449436),(1990,15101313169),(1991,139101979811997),(1995,140202833797265),(1996,12618036865013211799574),(1997,67103426624814250410000526),(1998,1396163716931960851),(2001,215421516141055859897210675204),(2005,1022438075987951764),(2011,3136189716049103593478),(2012,6247229765881803170348101124898822),(2018,262470492037476332790507159556),(2019,963883583378350223),(2021,122113314174702019078856736),(2022,99135754568063921825587268),(2023,1022632168259496368033604354070),(2025,614084758006532751171349880980),(2032,999917325514866823),(2035,119687567288493311217205314),(2036,262470492295739760873408970758),(2037,120960574890117),(2043,1108016365720846471),(2044,11437445230550093045801),(2045,2150158273491163044391432973639684),(2050,140204511649982),(2053,623989790068521251447967580316),(2059,124826276812127629019258942),(2060,97020982960991158001016894),(2062,12987079838376689066064),(2064,1396214294936739878),(2066,1387164214124494889),(2067,210560839303216),(2070,169328750534692),(2072,14093884496543895789647),(2073,12618144960200965808201),(2078,14020088513050138288205),(2084,14905541226988472623148),(2087,86321596080263),(2088,13208422760010325221414),(2090,6936696433977169444957),(2103,936859236566106183),(2104,140203236532407),(2105,1711436586065633325),(2107,8302030241949530955840),(2109,14093884496544365289527),(2112,1387164214124421140),(2115,14905446623357811671084),(2116,2150158270771006118239627001348102),(2119,10920940892388331790341),(2121,1387137825308483604),(2124,243207025469734916),(2125,7305658333200229924999),(2126,140203236565190),(2128,123709823721629),(2129,119688268305299409180672066),(2131,139103590449316),(2132,243207025671061508),(2135,1711436584052170821),(2138,1711436585126035507),(2139,140204712976577),(2141,139103322054813),(2145,140203236565158),(2147,108202919607636518030991401),(2153,15385039471619370270793),(2168,12617964804669790674951),(2173,10805313564),(2182,123705863176220),(2185,7010550964266418225297),(2188,999887088273965119),(2191,126034354081518715711144013),(2198,1148518522240155671),(2202,16644235396),(2204,1117016417478754461),(2205,5030594721826793161089269774860436),(2210,140204377366732),(2219,38388006895682650913808406),(2224,140202833838237),(2234,1148555360577765478),(2236,125907840344228),(2237,1148554259522642124),(2239,8265145769249046364316),(2240,1108012517094318255),(2246,1540340480276619346),(2250,71946493676246669305834869284285857798),(2257,7674777876553801015432),(2258,727939573106564261282660540422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec4f5c26313f9 0x23cc4a4851f01e6 0x298213dc9931392 0x14440bf89f5049e) (w 0x81465a8550849f 0x27c4479824f13fa 0x275a4a4ca1505e6 0x28544a489f5948a)) (q (w 0x25e40bb8a6d04f6 0x1d3c1bb417791e6 0x264c19c817684f7 0x25e41d28d3e82ef) (w 0x7a440489d711e6 0x285403d8a170e12 0x1ee4c981770236 0x4c40ec8be72015))) (q (q (w 0x1bfc0f4811b0bb2 0x7a4404833900f6 0x373a03dc99302ee 0x3bc092411b837e) (w 0x46c092c2f301d2 0x2d543fa8233146a 0x1a3450b83950c92 0x6fc17989b30a7a)) (q (w 0x387c2a8411b91e6 0x7660df8a0d02ef 0x23cc0ec811b1429 0x18f410886288237) (w 0x1fdc3248a170d0e 0x27f429683e10742 0x34fc3ee8b0b1d26 0x275c07980391392)))) (q (q (q (w 0x766479807b0236 0x762108c2f30eed 0x46c4eb821107d2 0x23cc4e48a0d0072) (w 0x16942ba41d980f6 0x1dec0928e9686ef 0x2d2c45c82330fd6 0x4961798395178a)) (q (w 0x14f41bb8a1501ae 0x35e47989b30072 0x15d46f181d31945 0xb141f3852e8467) (w 0x13d42818ab30a56 0x16f439c838d0376 0x17e4391854d11b2 0x285c2eb8f97050a))) (q (q (w 0x2c2c1198a15024a 0x275c0798d3f0fba 0x26cc01c853d01ae 0x27c403d89c911e6) (w 0x27f206bca0703b2 0xf844f38a310c3a 0x285c29a853301ce 0x23cc03d868d134e)) (q (w 0x73c33441d98a22 0x2f9c1c688d91ab6 0x27244a98e6109ba 0x3a7c03d88f3037e) (w 0x28542df8e7d00a6 0x4dc2888a8703b2 0x25e422c8f1d0e06 0x27c42a88a0701ae))))) (q (q (q (q (w 0x3b9c3fb85c283b3 0x2dc41d08a730bfe 0xcec142c0f3037e 0x275c4d98a0d142e) (w 0x35c4bc84af1392 0x76403d89f10072 0x291450a437791e6 0x23cc0ec89d706ee)) (q (w 0x277a1bbc23303b3 0x2f9c20a43a581ae 0x894098824f13e6 0x285c4e78b5513ae) (w 0xfa617986ff0a7a 0x188c1c6858118ed 0x1a343548f6f13ae 0x27c40df81d907d2))) (q (q (w 0x285222cc07b11e6 0x27c40df8a0d02ee 0x1ec22c821111e6 0x105222cc9df02ef) (w 0x93c73e8be70986 0x285c14289d71e3a 0x272450689b30072 0x1bfc4f888f300f6)) (q (w 0x25e409b845903b2 0x3cc4f5417782ee 0x5dc34689d70c22 0x11640ec89c911e6) (w 0x26cc01c84d282ef 0x23cc0df89c9141a 0x28544f8807b08b2 0x28544fa855102ee)))) (q (q (q (w 0x395a0bbc8f302ee 0x5dc1d286ff0a22 0xa166f1857483b3 0x2f141128a1513e6) (w 0x1dec51a88b916a2 0x7644eb8d3f0faa 0xc6c4bc8a1705e6 0x1ec01c83a50676)) (q (w 0x5da0ecc17711e6 0x175c09e43a59e72 0xddc50a89b1142e 0x35c4bc83a513ae) (w 0x35e0ec817711e6 0x5dc2ba85a91bc5 0x7f472c413d81ae 0x52c59f89fd07c2))) (q (q (w 0x275c45680f3028e 0x4dc1d289471bae 0xe4249870912f2 0x7640bb88f31392) (w 0x35c37f863f00f6 0x285a03dc13d142a 0x5dc06b807b0636 0x7d429889fc80f7)) (q (w 0x30a206bc97900f6 0x28d42b2917f036e 0x34fc38c87d51c9a 0x38c6e082c1057e) (w 0x1a1c36586c30562 0x3cc0f889fd1386 0x1ec47980d713ae 0x29b44bc8a071326)))))) (q (q (q (q (q (w 0x7d469f89d681af 0x14c445c89fd0ef6 0x25e406b8a151682 0x29b4503807b11e6) (w 0x264c19c8a1713e2 0x1cdc017821c81af 0xd8445682e722f2 0x30a41c6811d0bce)) (q (w 0x34fc3ea8a351ff2 0x275c07981f113fa 0x35c19c89791d7e 0x1ec479899314da) (w 0x273c4eb40d7940e 0x23cc0df853d0236 0x50c03d413d942e 0xeba0a1c8f3037e))) (q (q (w 0x51e39b917900fe 0xf141a88bc512b1 0x358448d81711376 0x21bc3d187f71172) (w 0x1f7457a877b1632 0x197484087d50fb6 0x3cc0a389fd040a 0x121419d814313ae)) (q (w 0x25e43818be7115a 0x285c0988e51027a 0x6fc503807b0072 0x37c44da413d91e6) (w 0x15544328d7709e2 0x1ec04386fb0bd6 0x50e4f880d7027a 0x21946bb89a50e6d)))) (q (q (q (w 0x7c44fe85eb14ba 0x23cc08d89d701e6 0x25e208dc6fb00f6 0x4f40a1811b0576) (w 0x35e4f88a0701ae 0x2ad46e089a51b7d 0xd0c37f813117ce 0x35e03d80d70237)) (q (w 0x38e43748dc103ed 0x35a09ec2d51e76 0xa120a1c07b09ee 0x275c47985f514ca) (w 0x5c603d80d7005a 0x21c64b83e10295 0xb44eb88f30072 0x5c450a807b01ae))) (q (q (w 0x1b2445e89fc82ef 0x1dec38181772102 0x2f1409288b912f2 0x264c2fa8171142a) (w 0xe429e8a170286 0x275c47980f31366 0x281c03d80d7005a 0xe343768056824b)) (q (w 0x25e456881371b22 0x6e416981f1040a 0x3be446c899313fa 0x3e5c0a48c3d11fe) (w 0x13ec50381250bae 0x35c01689d701e6 0x26d202bc8f300f6 0x15c1a188a109d6))))) (q (q (q (q (w 0x15e03d80d709f6 0x1ee8188a8f1dcd 0x22b436d86e50c0d 0x270c3438cb31a1e) (w 0x35e1bc8f8f170e 0x2052092cb910fc5 0xf8c27789bd0d6e 0x19c32f87451bb2)) (q (w 0x356451d414389ba 0x19c26e814313c6 0x22b20a1c7090cbe 0x55a0a4cd0f0546) (w 0x22464c8b0503c2 0x343c6718749033e 0x5442cf85b1115a 0x42c288813113d2))) (q (q (w 0x1214341417183ba 0x1c9c2df8d0f147a 0x1e9c44381430386 0xe643bc87cd0ece) (w 0x3dc40928ff9071a 0x35c50a87090346 0x28344d980390262 0x27f411681dd02d6)) (q (w 0xbcc0b889d707e2 0xce44bc8a6d140e 0x4964e4899300ae 0x50e552851909e5) (w 0x15c4c9812514a9 0x239c4848508824b 0x9220b8c395177e 0x6de1dd81778642)))) (q (q (q (w 0x15c0db817d12f1 0x5f601c8bdb11b2 0x1cc687815b1245 0x5442d8830900fa) (w 0x71c09889e90676 0x1ce1dd80570216 0x215c3f58aa702e1 0x2e1c4c4860510be)) (q (w 0x25e453e8a15133a 0x14f403989d70676 0x272402b8a0d0072 0x4c43818aa482e3) (w 0x28545348979038e 0x15c594810b0a22 0x1c0c0a141c3940e 0x29f43be897901ce))) (q (q (w 0x23644638a150262 0x70c4eb8bdb02fa 0xe429e8a1702e2 0x2724503805702d6) (w 0x1a644564171824a 0x1bec7658b871dea 0x9241da875a82fb 0x15c01c8bdb11b2)) (q (w 0x70e0b883bb1392 0x7666b681ff123d 0x28540a880e70ef9 0x35dc4eb817d00fa) (w 0x4c42f58ebf17de 0x1bec02b8039038e 0x4940e1817102fb 0x4e44da412593e2))))))) (q (q (q (q (q (q (w 0x27f209cc075029a 0x28e40f88dad028e 0x39c08580fb13ae 0xce44bc81310306) (w 0x264c0ee8a0714da 0x321a0b8c12500ae 0x33644fe82050cba 0x2e2405a86eb1a1e)) (q (w 0x5444da805d02b6 0x60c0b88d0714ae 0x8b40ee81311ca2 0x15c4c9833912f2) (w 0x132c503812514da 0x36b205ac0571326 0x60c07d8a3915e6 0x15c0e381310ede))) (q (q (w 0x27f434382ee82e3 0x21c19d81708387 0x394c47641718776 0x51422e850307c2) (w 0x39c07d8f5b1472 0x51c09c89fd02a2 0x60c4eb8dc1115a 0x71c728846717ce)) (q (w 0x1c0c09b80570072 0x2d40b881b712f2 0x1dba07dca07024a 0x4c42aa82bb1eb6) (w 0x5c41dd8057038e 0x2d607d8125016a 0x44e40a8819f1eb5 0x15c0ef82d90262)))) (q (q (q (w 0x3264630807c81f7 0x4c42ec8b1701f6 0x3ee05a805703be 0x2d2092c5ad0815) (w 0x335209bc05706ca 0xe3412483bf081e 0x44e42ea81310e4e 0xe45e288b90ffe)) (q (w 0xb642d3885d142e 0x285409b899301f6 0x15c05a81df024a 0x176443386be81f7) (w 0x2d407d81df0262 0x12644fe40b580ae 0x26741f440fb82da 0x1cc4eb8a7d142a))) (q (q (w 0x29b402b853d142e 0x5f405a833b12f2 0x136446c407393e2 0x22b44fe8d8d040a) (w 0xe47c78b8701ae 0x35e09880b500ae 0x3392092c7091721 0x1f8c45f8ba51e4e)) (q (w 0x522092c61b024a 0x376451d41378262 0x1f3409b848507ba 0x4941c6839b0732) (w 0x13744a089fd01be 0x2d437f8a0d1366 0x275c02b89f11392 0x1c2403982f30346))))) (q (q (q (q (w 0x2e6a092c039142a 0x1b8c0d580951eb6 0x22b409b8517017e 0x35c4eb40bf9a1e) (w 0x34aa06bc0571652 0x2f9c28889e9150e 0xda40c641398dfe 0x1b470a80c71eb6)) (q (w 0x21d44ad84f9012e 0x3634176880d017e 0x236205fc131038e 0x35c09c80bf024a) (w 0x132c50b833912f2 0x27c44e480b500ae 0x14b205fc13100e6 0xc4c1f0883f002a))) (q (q (w 0x25e40fe8a171cf6 0x27047b586110d0e 0xe429e89fd1bb6 0x264c0e38073016a) (w 0x2ca44eb8725017e 0x12200ac9f100ae 0xe429e8661073a 0x1264f889c900e6)) (q (w 0x15c59489d7002a 0x4e200ac0bf1326 0x96422840c78262 0x10441f084d106ba) (w 0x28942ab863d0d96 0x156428b815f0d16 0x283468788ad12aa 0x1a2477b40d7858a)))) (q (q (q (w 0x1d1a06bc2c501ae 0xba434e89870b7e 0x1a2427c86cb0d82 0x35c429838d026e) (w 0x71c37f87091dce 0x205c06f80ed0262 0x25e424c88bf10ae 0x39c5ed88d902ee)) (q (w 0xe44f889930efa 0x285402b80c713ae 0xed449840d7816a 0x35c50b85eb024b) (w 0x27f446c817712f2 0x31c4eb804917b6 0xe405f8993002a 0x27c44e480b500ae))) (q (q (w 0x10c489c401580e6 0x2d402b82d9162e 0x46c05a4015802a 0x10ac09e4015802a) (w 0x12619e896a8073 0x2c5c65082131609 0xe5405e8f8280af 0x15e0e9805680e7)) (q (w 0x2d619186cd1705 0x25cc05ec4931411 0x565968014817f 0x4619880110369) (w 0x2b1a063c15d04fd 0x1c603880d799da 0x27e04f86970955 0x26d424580a9018d)))))) (q (q (q (q (q (w 0x2b43eb8e3711ba 0x9fa054c6ab09da 0x1b1435586ad1fa6 0x64c6e0815d053a) (w 0x31e0fa8a290322 0x1b0c3658d491c9d 0x451452041399112 0x225453d413d9c26)) (q (w 0x1c8414c831c828b 0x51e6038d831452 0x163a0a4c3b11d71 0x5c637e83b50276) (w 0x122454b8cf51155 0x2bd442d87f70c06 0xe4427187d50fba 0x33220bbc307072e))) (q (q (w 0x4f20bec4ff05d6 0x1be4503413d8b66 0xea41798b0901aa 0x27242df83a312f2) (w 0x3f1a0c1c01513ca 0x28a0c6cb63098e 0x1a1c09c419f815a 0x15120d5c9c30273)) (q (w 0x212c43988811446 0x27f45928c330faa 0x34dc4d987750356 0x357c4e4801513ca) (w 0x6de00a89e50b8e 0xb0c2af8053001d 0x18c41e586ad01fe 0x1d3c39e884f1fd6)))) (q (q (q (w 0xe341128f6d03a2 0x281c51a83290656 0xbcc59285310faa 0x5469b81f513fa) (w 0xc5a029c1b71abe 0x2ed44fe81f50306 0x25e461487e90f42 0x42dc4798a070672)) (q (w 0xae40298a171d06 0x264c00a8a151a6e 0x12dc62c847a80a7 0xc5c2a4890f055a) (w 0x28bc52f816f10b6 0x162c5a088af116e 0x285c2e389c91366 0x32120c1c01513ca))) (q (q (w 0x455c50b41b7878e 0x272c50b41dd8b06 0x36ca0f0c5bf0b8e 0x1be44fe8753040a) (w 0x60c5a786a90752 0x25e417980d5140e 0x544f289c90672 0x1cac4b084328307)) (q (w 0x7c645787d510aa 0x11ec6ca85870345 0x5bc4828549096e 0xe6c1cc81f1145e) (w 0x5be17987091216 0x248420284a11081 0x42c30c8641115a 0x7dc47a89d683ef))))) (q (q (q (q (w 0x27f41028661204a 0xea441986f90ea6 0x285c60f8b4f0d52 0x26cc0c188f302de) (w 0xbcc06a8a0703c2 0x27944e4833912f2 0x7d44eb4183802a 0x2c9449589fd004a)) (q (w 0x25e461487e315ea 0x281c0c184410672 0x544f281e10307 0x11e48a28d6883ef) (w 0x5bc50b82138752 0xce40c189790c7e 0x7dc00a89e51366 0x14e4c9805314da))) (q (q (w 0x27f20b7c6b312ad 0x217c3bd8b250356 0x60e00a8a151a6e 0xbb40ea86b30ddd) (w 0x197c11680b48357 0x468a05ac2f3082e 0x6ac371827b09da 0x173a0d5c2ed1a6e)) (q (w 0x236417681ab0272 0x285c2e3818303f6 0x27240e8833912f2 0x53c47985f113ca) (w 0x4e600a8a151a6e 0x45143a78ea9109d 0x47409c8e13183e 0x34dc029899314da)))) (q (q (q (w 0x2cd209cc015142a 0x208438c884f0ce6 0x10bc25a84611b82 0x54407f810f001e) (w 0x1f9c5d1414f83ea 0x26d431880170e9e 0x53c03f8075029a 0x7c637401783a2)) (q (w 0x5c503822d0cba 0x2c943ed87bf10de 0x4e40fa89fd040a 0x29b408e8a151a6e) (w 0x14c4c9833912f2 0x1e1c45f4017802a 0x2b843ce8a2101a6 0x3a2203ac4711e7a))) (q (q (w 0x19c20b865f08ea 0x22fc663413989ba 0xf5c3f68827112e 0xf720a6c4130a7e) (w 0x1bdc495872b0232 0x20543bd8a3714be 0x53422a881f102e 0x1d20a7c70905e6)) (q (w 0xb3c164881b145a 0x53c5928b5b0fb6 0x13745f881bd00ce 0x1bca03ac5c70272) (w 0x2e0c101839b08f6 0x1aac412855f19fe 0xbcc50689b3095a 0x1c2400a89e50b8e)))))))) (q (q (q (q (q (q (q (w 0x308410a414f940e 0xdd441b41838812 0x6ae30d818304da 0x6ac3558be5029d) (w 0x1d433089fd029a 0x26cc2b985870476 0x2dc38482f3141a 0x23cc08584dd17e2)) (q (w 0x281c46f89d7037a 0x272450b85c70272 0x544f2833912f2 0x1d45c9901c80eb) (w 0x544f289c909ba 0x331a03aca170e12 0x2c9444b87d514be 0xbcc209814d0fda))) (q (q (w 0x29c0af8ace816f 0x60c136800f106e 0x17c408e818d029e 0x171c38480b70216) (w 0x237c4eb89b3141a 0x544f289c9142e 0x536503861b12f2 0xfaa0a7c1b70dc5)) (q (w 0x22e408c872b0cfe 0x1dec52f86f71036 0x27f459287d50fb6 0x28344d980b7029a) (w 0x27942e389c912f2 0x2de50b8709002a 0x2d47b8839903e1 0x1c242e382f308ea)))) (q (q (q (w 0x5345cf80b68307 0x23cc0858103029e 0x15cc2bb85870b16 0x237c4eb81d1023a) (w 0x285c0c1807511b2 0x279419c89791392 0x4644144075802a 0x1fac3bd8a5f172e)) (q (w 0x1d439688b9115e 0x26cc50b85c70e12 0x25e4090811f141a 0x1d600a89e50672) (w 0x34641b486b118ed 0x42c30c823b115a 0x160c2c589d711e6 0x2de60f81d10ae6))) (q (q (w 0x221c2388d590991 0x20743ae876d0e62 0x21dc43e8203146e 0x166c863892b172e) (w 0x281c58d869d0cbe 0x17140f085410eae 0x28344d985bf0b82 0x27941d48121023e)) (q (w 0x2cf45924103802a 0x2d3c80289fd0e0e 0x1db462b414d802a 0x1cb46ba85fb0e16) (w 0x22bc3dc88550ac6 0x197c11684750b36 0x40c0a68a07082e 0x26cc03a83a9016e))))) (q (q (q (q (w 0x25e4090811f141a 0x544f289c90672 0x5c4c9805314da 0x281c0c580c680eb) (w 0x42c11d89fd0a62 0x162c4eb88f303ea 0xce44bc85730b06 0x7b205bc72503a2)) (q (w 0x297c37b8b970232 0x22e445787eb0ef6 0x171c38480b70e5a 0x25e400a89e5141a) (w 0x186445640b78672 0x162c4eb88f31c52 0x19742cd40c78b06 0xd4c4034103964a))) (q (q (w 0x1f5443b867f0a7e 0x30dc15486170206 0x3a2a081c22d164a 0x1f9c1e5821d0066) (w 0x22b4071917905ce 0x1ddc3be898101ce 0x74419c897905e6 0x275c1d48c1f0e4a)) (q (w 0x281c08189fd03ea 0x285c60f80c70426 0x25e408e811f016e 0x1d400a89e50672) (w 0x29b40298993002e 0x14e5bc8746802f 0x1d620b865f16fd 0x88a05bc65f13f5)))) (q (q (q (w 0x1f944d540c7a26a 0x43c2ad40e38952 0x40e68381b501fe 0x4660df8aaf0c91) (w 0x135c077870f1f89 0x4646e78d9d193a 0xe542e381bf0c92 0x46645d8121023e)) (q (w 0x5360e08bcb088d 0x2054186894b08a1 0xe5420b90170faa 0x60e1798902829f) (w 0x19942279195103d 0x60c11a87b7110a 0x53c50386530822 0x103430f801d03fa))) (q (q (w 0x1344289853907c2 0x266442c82b7011e 0x9f415082d718fe 0x255c290808102de) (w 0x171c0a688d905d6 0x3841ca82f30642 0x22ec090811f023a 0x285469b810b0b66)) (q (w 0x272408c88f3038e 0x27942f889b3141a 0x285c00b83bb002a 0x5c19083bb0492) (w 0x1da4521874c803b 0x3a4022871114be 0x36743fa820b0412 0x35bc6e78bc114c6)))))) (q (q (q (q (q (w 0xe5417981bf0c92 0x5344b388f2829b 0x34dc00e81f513fa 0x5c50689b3142a) (w 0x544f28a170b8e 0xc3c09080ce803b 0x24dc3bd88bb1d2e 0x744d08e61118a)) (q (w 0x171c00b82f3072a 0x7600a89e5142e 0x33e2e390191375 0x29c0a7c0ff0ccd) (w 0x60e00e89de82df 0x1d603384dd00e9 0x17bc2b581350145 0x26d405381b5035a))) (q (q (w 0x28e0e780ff021e 0x1dac1018d971351 0x1b5c28681232132 0xc5c50d818b845e) (w 0x171c5068a2f13f6 0xe4432f81bf003a 0x27944e48183019e 0x6ae50b8017002a)) (q (w 0x31cc67a8e9108e1 0x6fc3fa8855143e 0x111c5568c62836f 0xc440748122837b) (w 0x2e742a286d10832 0x1fdc1d38cc715ea 0x1f1c3c8895d1122 0x31cc4bf8cf51d22)))) (q (q (q (w 0x297c51781bf0b8e 0x42a445441d1836e 0x140c76d89fc83ab 0x18402285431862) (w 0x6444081d50832 0x28bc640877b0f86 0x1ccc3a7816b0146 0x25e409789bb071a)) (q (w 0x217c3ff83c5058a 0x740db81ab03a2 0x23640e789b3141a 0x275c4e48183037a) (w 0x6fc78a8a150766 0x285c2e385f1002e 0x426a022c01513ca 0x1a8c4fe41d58482))) (q (q (w 0x5941128021106e 0x39429c833302a6 0x3c06685150606 0x1ccc3a7804503aa) (w 0x28544eb816b0146 0x281c38083b31e2a 0xb141c887c310ae 0xe340c681bf078a)) (q (w 0x74442f87ff1376 0x26cc50681b70356 0x73c00e8979025e 0x27240c181bd11b2) (w 0x285c00b89e50b8e 0x3a010c0150be2 0x186c1b888370b2a 0x1dc03686871cf6))))) (q (q (q (q (w 0xe340c680210b9e 0x74442f87ff1376 0x1c040de88d9039e 0x4bc0db81ab140e) (w 0xecc78a89d7142a 0x171c50689b3037e 0x272400e8979142e 0x60c2f8801513ca)) (q (w 0x36f42a14021802e 0x297c5178411031a 0x28e03b851c808b 0x22b2066c5b302a9) (w 0x1902054c2190152 0xba43c181559b8e 0x2854510838d0152 0x3c0478d83019a))) (q (q (w 0x42c41780a303aa 0x11452f88d911e6 0x231c00e8979025e 0x844e48183037a) (w 0x285c00b83bb0b8e 0x11600a89e50be2 0x24bc20c8fb70ef9 0x34dc07081dd060a)) (q (w 0x27944e4801d13ae 0x191a054ca17002a 0x360c3c182e90432 0x6340ea41ab8216) (w 0x23c04a89b5122a 0x28545e285730356 0x11406680a3115e 0x23cc054810b105e)))) (q (q (q (w 0x60c0de88c711b2 0x27942e389c90be2 0x4bc01083bb002a 0x744bc8017142e) (w 0x2a61d882de808b 0x6aa066c5b312ad 0x5c1dd85f102aa 0x29c0ae8ace82ab)) (q (w 0x2544da891504fe 0x2a40668155011e 0x275c085882f0146 0x1145038417060a) (w 0x6f446c88c7025e 0x744bc8a170b8e 0x17c400a89e51392 0x8447980170306))) (q (q (w 0x1160e080748043 0x28bc3d7865d101d 0x1b5c2b985890af2 0x37843fa87f7193a) (w 0x171c1698c6303de 0x8c40bb4075837e 0x341c07380ff021e 0x7d44fe807511b2)) (q (w 0x26cc0df83b313ae 0x279450b85c7141a 0x60c0108441002a 0x744bc812f002e) (w 0x33634981508153 0x4bc4eb882f0216 0x11c3be40ff838e 0x384182858303ba))))))) (q (q (q (q (q (q (w 0x279405488f301fe 0x744bc8a17002a 0xd6c590401d8042 0x1b7c770827f115a) (w 0x29ec4dc88a30b72 0x867548e130e2e 0x3dec7708d7110bd 0x11e01085730e9e)) (q (w 0x16fc00b81bf003a 0x3bc3d540a99392 0x1dc46b684970782 0x215c3868ae10ffe) (w 0x2e5416882cb10be 0x28542c58bf91ef6 0x6fc50689b30152 0x17142e0801712f2))) (q (q (w 0x272426e801513ca 0x3be04c80ca8153 0x2b4015c02b1b0d 0x843a78a4709da) (w 0x5ac00e82eb1c26 0x2a446c81cf0b7e 0x544f288f913ae 0x60e04983da821f)) (q (w 0x134414f867b1005 0x1e603c8091041e 0x22b4055816704fd 0x73c0ab81b50362) (w 0x59e2768c8a8123 0x22c3028a7902e5 0x67471b80c109a2 0x1b8439740c182a6)))) (q (q (q (w 0x3041db827f06ce 0x2440b388ad0e3a 0x5ac0c18079107a 0x28542c58081039e) (w 0x1e7c1e0407985d6 0x22c1c6815302e6 0x29c03781b5035e 0x22b404c83da80df)) (q (w 0x2ac0b1816504fe 0x73c0ab81b50362 0x1fcc59c408b8102 0x3c045838d17a6) (w 0xbac03c913500de 0x43c50a82fd0b16 0x2a446c81cf0102 0x5ac00e83bb0b7e))) (q (q (w 0x23e44eb82f3037e 0x544f2801712f2 0x1d3c1468bcc80df 0x384c8a280210ae6) (w 0x1dec67e8fb88123 0x47c09083250506 0x2f346f0878d10be 0x28542c58de91cda)) (q (w 0x28344d9806f0122 0x275c17981bf003a 0x279400b897911f2 0xba4015406f802a) (w 0x73c52384ed015a 0x11c01088d90e9e 0x1ba015c9d71c26 0x11e00b83bb0492))))) (q (q (q (q (w 0xeb413c806b02d1 0x4bc0e781b1000e 0x88414f4007876a 0x4404c86911b32) (w 0x3c8c13f89f9115a 0x3c181816302ca 0x6c405580a7000e 0x23640e78e3b036a)) (q (w 0x285417e858b17b6 0x6fc0b583bb0056 0xcec47c812f076a 0x272400b801d008e) (w 0x9d2003c01513ca 0x378438682a5059a 0x28542c58f1f179a 0x275c00385bf0122))) (q (q (w 0x11c190833b11f2 0x279400e8743141a 0x1e00b81bf002a 0x6fc2c589d51555) (w 0xae09e8d368023 0x11e1e08db50789 0x3e42868f990001 0x3a5c5cb802319fe)) (q (w 0x1fdc51a8a2f15ea 0x1e2c3d980470fea 0x17142e08fe70fda 0x1dc41068d6c8003) (w 0x215c33e86810fd6 0x161c6bf880310be 0x1ae04089988047 0x2e5c33b8caf19ed)))) (q (q (q (w 0x21543bd8a2f1d2e 0x2364000860310be 0x18644c4802300d6 0x7450689b30a3e) (w 0x279400388f31392 0xd2a000c017002a 0x43c46bf89171fce 0x1df407d884310ae)) (q (w 0x44eb85050b06 0x27944e48a0d1366 0xac50a8249002a 0x1c479801d0776) (w 0x600b8979002a 0xcac7cc87b52349 0x43c408e87690652 0x3b43f188430612))) (q (q (w 0x1df407a80fb01ce 0x275c28280e10b06 0xeec4d9806b0c32 0x23cc4f289c9003a) (w 0x25e41798015000e 0x40e088d90372 0x23c0aa4001802e 0x70446c81b900ee)) (q (w 0x1c4798017027a 0x9240004023803a 0x512000c0170776 0xcec000402b8b66) (w 0x1e1405280ba80df 0x318c2df87fb036a 0x19c26e82d3037a 0x28c04b8154811f)))))) (q (q (q (q (q (w 0x20bc04788d9129a 0x27240e383b5025e 0x1c47980010056 0xae00b806f003a) (w 0xa9416682050921 0x2f346f0878d10ae 0x24607085830696 0x236404885bf0249)) (q (w 0x3842c1806f17b6 0x5c00e802b13ae 0x23cc00a89e51392 0x27ba015c001000e) (w 0x13e404b8af70046 0x400e83b5129a 0x70446c800711e6 0xd8a011c0170056))) (q (q (w 0x27f4037cbe9040a 0x3c8c24f82450a6e 0x28c0ad8303031e 0x275c282858302a2) (w 0x2bdc70a8f5b0046 0x23ec04b84f9142a 0x4bc4c0894d00d6 0x6e40e088d9076a)) (q (w 0x1c47980010056 0x279400b801d1392 0x2f645234001802a 0x843a786af09ca) (w 0x29d43868b58800f 0x298a010c7ed15c2 0x3d742878a7519fe 0x1fb402387f715ea)))) (q (q (q (w 0x162c17982471fce 0xc22011c5c50b82 0x73c02c9135029e 0x26cc01188d900f2) (w 0x25e44f283bb141a 0x5c0fa89fd002a 0x45140038a15010e 0x8e00e800112de)) (q (w 0xc440b980e902b1 0x25c445c877b0f4a 0x29d433e808d0f36 0xe4c2c582f30042) (w 0x3d7416889108057 0x162c179802b008f 0x32f401a91348057 0xbac27f8103032e))) (q (q (w 0x281a02cc8d9039e 0x28d411c87cd1c5e 0x82c073870d0ed2 0x4843fa82250412) (w 0x2f4c0188b59023e 0x26cc53189bb1672 0x544f285f1141a 0x7d44fe897905e6)) (q (w 0x1c50a801711e6 0x74000896f228a 0x104467f854a8063 0x1cb4211820b115e) (w 0x1c2c2858dc116de 0x544f289b30ab2 0x7d44fe897905e6 0x1492035c58b0002))))) (q (q (q (q (w 0x1dc4503850f01d2 0x215c6bd87eb0ef6 0x22b4300871d10be 0x1ac01584ad09aa) (w 0x7450689b30f92 0x27f4179801513ca 0x162c000896f03ea 0xe3c1c9838d142a)) (q (w 0xbcc023801712f2 0x28542c5801712f2 0x8c018838d00b2 0x25bc8a2800705fa) (w 0x7400b83bb010e 0xeec12488f30002 0xffc2324007802e 0x1dbc6e0913500fe))) (q (q (w 0x1c08581c70c32 0x400e80170776 0x44d41ff84e6800f 0x38a430c876f115a) (w 0x6fc46c88f30216 0xeec00381b90382 0x1e000801d002e 0x22d42438ab70af5)) (q (w 0x18141c784b104e6 0x1fdc42b83c1078a 0x17142e080e10b06 0x30140b6891c8047) (w 0x160c3be80f5146e 0x215c011834a8057 0x110450689b30056 0x5c4bc82f30002)))) (q (q (q (w 0x279400389d701c2 0x20f40454023802a 0x20c0be82e1024e 0x9244c185e509fe) (w 0x84401181c111b2 0xeec4bc80071a6e 0x400a8017003a 0x322011c33b000f)) (q (w 0x4bc0e7815102de 0x13fc1ff8cbc8063 0x20c27f8030808f 0x38841e288d9058a) (w 0x6fc2c58d6d0fee 0x8c102801711e6 0x285400081f513fa 0x3fc00e800708da))) (q (q (w 0xc600380010a3e 0x30dc49d86d10055 0x24c446c8c630fee 0x11042df85c10b8a) (w 0x291447985830002 0xc44eb80e10046 0xed400a89e5002e 0x463202cc007003a)) (q (w 0x127c07d845f1086 0x218404b82e90f06 0x70446c8083129a 0x26046e080590122) (w 0xeec1da812f038e 0x34dc00e80070002 0x160c3be80e70a0a 0x3840118a4511e6))))))))) (q (q (q (q (q (q (q (w 0x279400b803113ae 0x27c1114001802a 0x1ad41b940079d66 0x3d8c0b78308802f) (w 0x760e982eb0102 0x2c9c6dd8cab1e55 0x3cd4305402383a6 0x3d8c00e81a9015a)) (q (w 0x236428082eb0102 0x8c50b8e1f0376 0x28340e98a81142a 0x27c453683bb12f2) (w 0x3cac305401d8002 0xfc01a8ced1b06 0x42c64485a703be 0x2c545ee807c8063))) (q (q (w 0x44f88031226a 0x44e200ec01d11e6 0x23cc2ef91610e46 0x3840628afb142e) (w 0x272400e89d71a6e 0x27c44f28a0d1366 0x29b417980150002 0x16440a5401d92f2)) (q (w 0x108c0e98314806b 0x27c400e808709f6 0x6ba00ec33b0002 0x428a01fc17b0162) (w 0x105c3e0405999fe 0x36ec676859680d7 0x44f881e900f3 0x40e989f080fb)))) (q (q (q (w 0x7403e82488103 0x22e1fe8534810f 0x108429190331fd1 0x23620b85050fb2) (w 0x16ac89c8ced0e45 0x23cc69b81df0ee6 0xbcc00089f115f6 0x21c4eb80e112f2)) (q (w 0x1aa043c01513ca 0xb4c503806b8cbe 0x23645f984d100ce 0x177c47e81990c1e) (w 0xfe01f8f5a8123 0x279447c807913ad 0x27c44798081002a 0x164c49340798002))) (q (q (w 0x18545e28a0f0afe 0x297c51b880b171a 0x2f843fa87f70ff2 0x264c16981bb1c42) (w 0x29fc50a870900f2 0x28344d988f913ae 0x544f2800113e2 0x285c50380810cbe)) (q (w 0x272400e806711e6 0x29344f8407991b2 0x339204cc0790002 0xe3452f84cf0d3a) (w 0x190c05688af087a 0x3cd45e28aa10bba 0x285409780990ae6 0x279447c89d714fe))))) (q (q (q (q (w 0x23cc50b8081002a 0x27c404380790a02 0xce404340798002 0xf741cb80548103) (w 0x7f410e902d0502 0x15fc2c988b11cf2 0x24e45e289fd0ae6 0x275c52f8af5146e)) (q (w 0x23e43fa87f70cf6 0xb4c0dd8e2117c2 0x26cc46c80811326 0x2bac50a8709003a) (w 0x544f280011392 0x75c5cc4055942e 0x2dd402e8da08133 0xe3404c814f02a2))) (q (q (w 0x24e43dd88bf0e96 0x16fc4fe82050cc2 0x1c0406b860b066e 0x14041f2812f0e12) (w 0x285c04388f913ae 0x272400e8aeb142a 0x1540f3801513ca 0x44f888f300f2)) (q (w 0x13841aa8d948133 0x297c672828102a6 0xe3448a81af0ffe 0x190c05688b9115e) (w 0x3cd45e284ad0bba 0x275c09780990ae6 0x79c19c899311f2 0x2bac50a870900aa)))) (q (q (q (w 0x279450b80790c7e 0x21c00089f1002a 0x15bc045405591e6 0x8bc11488a701ce) (w 0x204413081ff0406 0x1ebc5c6899b13fa 0x275c3fb87f915ea 0x28344d988f9078a)) (q (w 0x44f8801513ca 0xb4c4e480670cbe 0x2044c981bb003a 0x44b203cc8f300aa) (w 0x1ea464d82f1044a 0x1ebc3dd408b95f6 0x169469b40999ad6 0x27c40118054813f))) (q (q (w 0x3cc04540a58002 0x27c50a80a513ae 0x279416980790ae6 0x21c00089f1002a) (w 0x154040899311e6 0x272400e8a070cbe 0x2062368d3680f3 0x79c6dd917b1f19)) (q (w 0x177c1da895e8117 0x326c36a8877023a 0x3cc2c88afb0742 0x1e446c808b13ae) (w 0x279450384170cbe 0x272400089f1003a 0x1540408a1511e6 0x21c8388015010e)))))) (q (q (q (q (q (w 0x15602a800113e2 0x4bc2018ced2275 0x3224085809913fa 0x272403381df0b4e) (w 0xce44c9801d05a6 0x21c00089f100aa 0x26c438819280f3 0x2c42668f5b001e)) (q (w 0x2edc274847d1f36 0x17744a8868b04f2 0x27f40ef812f0292 0x44f8805501ba) (w 0x197c03c89d7010e 0x27944e4801d140e 0x12043954081802a 0x28bc51b836b2066))) (q (q (w 0xe341df87f50fee 0x5244a882810102 0xb4c0ef84ad0bba 0x38438489b301ba) (w 0xce44c9801513ca 0x4bc00089f100aa 0x281c32f807913ae 0x21c50b89c9003a)) (q (w 0x28bc7db8f988103 0x205c40a803d15d2 0xf842038453136a 0x22b427a8689000e) (w 0x105c0ef83210546 0x2724282801d0cbe 0x44f8801513ca 0x1545db8087025e)))) (q (q (q (w 0x185431d872a800f 0x405c51b836b2066 0x1fd43fb8a2f14be 0xe3448a83bf0502) (w 0x1682045c0e10e12 0x230c408892903fe 0x210c5da87c3146e 0x33b450d84851096)) (q (w 0x1c2428289b30b7e 0x197c03c89d701c2 0x544f289c9003a 0x44f883391326) (w 0x2040034099810e 0x37404589fd00ce 0x21c19c899305a6 0x26cc506801513ca))) (q (q (w 0x197c03c89d70132 0x285c50389c9003a 0xefc5768260800f 0x25443ff87c30502) (w 0x52445c80ed01ea 0x15cc89c8bc50efa 0x3840978099000e 0x19c169807913ae)) (q (w 0x544f28a0d1366 0x15419c899303be 0x285c043800113e2 0x272400e8a070cbe) (w 0x20bc0518b14800f 0x27c402a8087025e 0xba40f140818002 0x2edc4aa80a3012a))))) (q (q (q (q (w 0x12cc1d5408b825e 0xf84291844f0e8e 0x12ac553881b1186 0x1a244218847176a) (w 0x16fc6768a1b012e 0x141406e89fd0116 0x28344d9808113ae 0x77c2608a150e12)) (q (w 0x105c0438055142e 0x281c32f801513ca 0x236428089c9003a 0x20600089f1000e) (w 0x33b405687d712a9 0x2562d59139025e 0x1c46c85010102 0x44f8805503be))) (q (q (w 0x13a45334007810e 0x42c018860b028e 0x130404383391912 0x44f8805503be) (w 0xf9c1a04081802a 0x3b1204cc6611ad6 0x44f8805503be 0xefc5838ce4813f)) (q (w 0x3f1c62188e8814b 0x1a74052838d036a 0x27f430d809f1606 0x1c0404089d70132) (w 0xb4c4e48067000e 0x130450a88d9025e 0xce44c9801503be 0x44f8801d00aa)))) (q (q (q (w 0x2e7a040c087142e 0x1c4e48079066e 0x27c400e8ced0ba6 0x28dc0c440798002) (w 0x382c1cb8391117e 0x9fc34e8281014a 0x27f430d89131606 0xc0403c89d70132)) (q (w 0x1c0438485bf0bba 0xb4c4e48067000e 0x130450a88d9025e 0xce44c9801503be) (w 0x44f8801d00aa 0x30a03cc087142e 0xefc5ae85230722 0x297c55b828109c2))) (q (q (w 0x22d428289510ffe 0x12b40a488b9115e 0x169c89c8bc513ae 0x4bc03c80810ae6) (w 0x28344d988d905a6 0x1c244f289c9003a 0x540ef84c1142a 0x15419c8993142e)) (q (w 0x18fc043800113e2 0x6943eb4007800e 0x2bdc7ad8f0d0f06 0xce40458ced012e) (w 0x1540ef84c1010e 0x27c40038501002a 0x1c28080950002 0x44f8805503be))))))) (q (q (q (q (q (q (w 0x177c0b84007810e 0x154003808700f3 0x27f2003c00113e2 0x44d401f40559c6a) (w 0x6ec70f403f820e 0x45e4173821c8103 0x2c2c295862113fa 0x34fc3898c130fba)) (q (w 0x146c2b9850501e6 0x1f46768ad913ae 0xbcc0408993068e 0x2794003801d141a) (w 0x285438488f311b2 0x44f881d30982 0x388203eca17002a 0x182c4c9857316ce))) (q (q (w 0xee2040c4fb068e 0x30e44eb81f500aa 0x6ec1e287f715ea 0x33b419c899305a6) (w 0x1c2403e89790102 0x540e984c1142a 0x44f88007003a 0x15647988d9142e)) (q (w 0xefc349838d0ebd 0x22e409787ff02a2 0x1cc5e2803f12f2 0x264c2b9913905a6) (w 0x13ec00e83471c1e 0x42ec50a81df02d6 0xfe003800113e2 0x285c01f8c2d19d9)))) (q (q (q (w 0x27c402a84fb11b2 0x33b201fc0070002 0xd1c0f581e5094e 0x92402ac08309fa) (w 0x27c401f8007003a 0xf84720407d8002 0xd7c79a89d7006a 0x23cc2608a15025e)) (q (w 0x1c041807d002a 0x44f8803f03ce 0x79c00384fd0c26 0xd600089f1007e) (w 0x54489c80711eb5 0x154124812f06be 0x1c04184fd003a 0x44f8803f03ce))) (q (q (w 0x27c400389b7006a 0x5344fb40018002 0x241c505864f03ea 0x2a7406c80151406) (w 0xd244cb40078002 0x2a740038a08803b 0xd244c540078002 0xfe1a48984806b)) (q (w 0xbcc67f843f1935 0x12542a140558a0a 0x7643f140718a8a 0x1543f087df1116) (w 0xbcc4d7822d0b36 0x2ec43be80f50a0a 0xfd4034888280ab 0x1eec3c08c630fbe))))) (q (q (q (q (w 0x1da43b087f70fc6 0xbcc4d7822d0056 0xae07a80ed0a0a 0xbcc1168c111d2d) (w 0x20ac64f800a80d3 0x280203ecdbb1956 0x10a043c9cd03ea 0x1a1c2d989a30702)) (q (w 0x19bc3e98d628087 0xe441ee408b8cda 0x123c2708a21141e 0x1f0c51b88c30e56) (w 0x212c4218bb50ffe 0x105c32f8a330a92 0x107402940958e12 0x1232029c5cd0d3e))) (q (q (w 0x1f1400040998b82 0xc4467b8b96813f 0x30d432740a585e6 0x2bbc00a84250002) (w 0x872054c0010692 0x18dc31a828b0812 0xf4c38286870dba 0x1ca2055c001153a)) (q (w 0x38c4b0839905ba 0x1c24665892b016a 0x22bc3ea88550156 0xd419e896308ea) (w 0x197c78983490152 0x400e85c70c9e 0x401f8015084a 0x297c6b240a9813e)))) (q (q (q (w 0x2db433e87d50aee 0x171c7898255204a 0x8143848015084a 0xb7461b88428157) (w 0x2ac36b82f5173a 0x109478986170c5a 0x1a7c3508709002a 0x7c406890928177)) (q (w 0x209413884810ec6 0x1cb439589610aee 0x28bc3bd8a3710aa 0x184032884b1086) (w 0x171c78980950a92 0x2ec34f86a10e12 0x5421284171996 0x2d7c5b640618cbe))) (q (q (w 0x426409182030f1e 0x258413840959e26 0x2dc457885503e2 0x2e742868095045e) (w 0x21242e38f132066 0x2ec34f86a10e12 0x5421284171996 0x288204ac0610cbe)) (q (w 0x2ed40f888c30722 0x1c242e38095145e 0x542128ccb0d42 0x3c1471240958cbe) (w 0x71c0a88a530a76 0x23c451380430b66 0x25cc45d8119023a 0x27c2208f13067a)))))) (q (q (q (q (q (w 0x280c00a84250152 0x2fa021c001153a 0x2a7402180bf867a 0x10e00080a9013e) (w 0x2be4bd85b3015d 0x2dc22b818b1739 0x33c0db8391145e 0x2a7405788e3037e)) (q (w 0x105c2208f130002 0x197c04580451092 0xcf400a84250b8e 0x15dc84440458002) (w 0x21545e289611a96 0x211c5178a3710f6 0xbdc34f8b9d1086 0x25466586d50dae))) (q (q (w 0x22c022870900c2 0x10c32f84171092 0x171c054809f1e26 0x122021c015084a) (w 0x10c54e89d31092 0x1094054809f0002 0x1b743824043802a 0x30d450086870c6e)) (q (w 0x109450c833d12fa 0x35f454e8a0b002a 0x2b4c53a40458002 0x166c1c9892b1152) (w 0x8b40df858b1672 0x11d42f9880480c3 0x1f6c2cd881b0b0e 0x48403080a50faa)))) (q (q (q (w 0xbcc61a80d5023e 0x105c32f8a131e26 0x10940008a9d1416 0x27c0218045002a) (w 0x4021893f0152 0x3a021c0011c36 0x386c000404595b6 0x21cc1c7892c80c3)) (q (w 0xbcc55189a91c5e 0x24fc0df87a11866 0x81432e861711ee 0x21c4e68a1912ce) (w 0x17142e3801d1416 0x10947898a9d0b82 0xa5a045c001002a 0x41a4864f0a62))) (q (q (w 0x1c4b388f0812b 0x454e89c51412 0x192405240078642 0x1f8c51a8af50fea) (w 0x22ec5a8841f023e 0xbcc021808715ce 0x27c1168015084a 0x22c04a80070a62)) (q (w 0x5da003c043013e 0x341c073814f007a 0x6fc03a88d5119a 0x259c36f88e31a9e) (w 0x25a44ba88690e0a 0x22c789833d12fa 0x1c1a4809f15de 0x5421280010086))))) (q (q (q (w 0x1e00080070cc6 0x454e80bd1415 0x21cc3dd801e807b 0x2c9467e880b18de) (w 0x284c04382050cba 0x25401e822d14d2 0x7e3928015084a 0x1d654e833d12e5)) (q (w 0x293a043c33d10d1 0x107c3b582f70246 0x40c405d90490156 0x18b42708e0b1442) (w 0x5421285c70e12 0x24fc32e82670c2e 0x202c3fb8843117e 0x2c3c03a80870cba))) (q (q (w 0x10c0008007003e 0x1e0008e1b013e 0x29bc469869d1279 0x231455181f90e9a) (w 0x2d4451a87eb0fea 0x276c2e3839514d2 0x8b41798015084a 0x454e89d30092)) (w 0x1c4c289bf1c36 0x40218349013e 0xf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,16979255381),(3,6510247989),(4,631415312986687513696110944308),(5,14631420108),(6,77078171432251272691630132),(7,9798992004),(8,37782510954693659789369373),(9,77077212075463598836686900),(10,1761333),(11,1148544912465666214),(13,8296317647994327530687072294838290),(14,139654687866944),(16,1393940870750453483152542626525872306040176669),(17,140204377383125),(18,126035128831256813606862892),(20,589330793846625478553500041268),(21,11419163621355654997148435288007565952130616729621),(22,123709488275657),(24,1117016416941482117),(26,136904499298368),(27,8449626715836416032917),(28,1148554259925229769),(30,76776087163945002018971689),(31,136903425425472),(32,138555176222816),(34,8412674674293281439876),(35,117111478427781),(36,136903425425462),(37,905309846831792273),(38,74357719596926305678991495),(41,4686022490507453284431),(42,766327098550714915015789811429894018248925751721897402409),(43,1035951623984832712),(44,20771337599840442171142082630437232644),(45,4095636594410358407207),(48,2089013),(52,38387195094807876370505748),(53,255041945181172799619887079432),(55,309515538592874098727202496553),(56,846782120179434928840827355140),(57,38388006873149807222235177),(58,16710942774),(60,140202833535133),(61,38387896242242555535286345),(62,15101239456),(64,41210631961199345554529004784909000721),(66,1013430876330598560),(68,7379346223155702169641),(70,95042366073930910531760063616798252182774048496959494),(71,3854054010844685934935348846264337),(72,347129224891313467926438984385975326007337),(76,563003285842878496),(79,434216),(81,136349240926345),(90,2576121063724821755387402550419497),(92,15033172055),(95,623997043918176956353809391657),(99,74961592026254233811787908),(102,9150490372056036835474),(105,1270064574820999191),(106,31133049917338539434254358),(108,1491011),(109,8523427206779434082451),(111,127008962699471),(112,8322211925),(119,62871706577759590912499848),(123,1918587496001439842308),(126,10000425012),(128,8117414157133615882292),(130,959351393092788276),(132,82473305383045),(134,10000310324),(136,14295408692),(137,66497856856305024539598900),(138,69218862224589580804358277),(139,117108525670452),(141,136354945753289),(148,103915459944500),(150,1237124),(153,31435871780660140451487751),(154,1117012568382734481),(155,9150553447743211683997),(156,255044968012293730547548889105),(157,123709957972125),(159,1148554259388358860),(160,846774597487591476),(161,4990042279903524421795541484208273),(176,6936696433976699617332),(179,62569438229367236443996305),(182,15385147562959034818613),(186,11074183220),(188,140202162667718),(191,127008023134343),(195,767554863178799545422083964932),(202,2695489),(205,5172633488774402086597522269307020),(207,515045625780875495203341926532),(208,2576128491667288976621953020477446),(209,37783433282871452972195881),(211,495471897899022131086467946101031225884692),(225,9335169514413761994852),(226,8523364146483743998084),(229,8228180198765087563912),(236,8458666062853967972297781063098409),(249,136354408931537),(250,15369674953),(252,96718751479049957876768785),(267,8449410521610939695156),(268,7563957791726800871560),(269,125905155432500),(271,1026915284114505769),(277,16912449588),(281,139104865755351),(283,1711436585126076501),(286,1013430327111295126),(289,819750800901324841),(293,74357719596936201887989905),(295,1117019716550582485),(297,631423777755140872549398274111),(305,3726625148993387438100),(306,100067437764742),(307,4612167960768899620905),(308,125732122554547016065908743),(309,8486204891529061244949),(319,12483674284),(323,114859759342613973703311405),(324,1499188),(327,11437553328486693134374),(328,3579091736499086163988),(329,842263300809064500),(333,124825428261902436262141993),(339,4095636594410358448172),(341,68010121052583865559023670),(350,139100906020916),(365,1126023616599310493),(369,628940642424331268322118254734),(370,1720444883154198590),(383,12013690932),(386,572010484829167686),(389,228702781161520),(396,12684927028),(399,139100905775156),(403,8377402720568368475406257415856166),(407,120960574963764),(410,103915527053364),(415,1581108),(417,127008023060627),(418,2039860),(421,12986944728738264948768),(422,118211795779636),(423,1117016416606322848),(427,139100905914420),(428,76473339781261803480842292),(430,446468079780808867878734050117595882135570),(433,1535796198584524836),(438,12544902944752088530996),(439,1139527817807241268),(440,1108012517295775942),(445,118208037281844),(446,9335083923479846879284),(447,990909025003536436),(449,140204712501300),(450,4624934147632914851794180778467380),(451,1026937826451808308),(452,9298154414233064145051),(453,19647332212727234408218646),(463,135254360244371),(476,1013427027905683604),(478,71637304380335269904613428),(484,1031441426817859781),(486,1013427027905683508),(487,9298230995219213844621),(488,262473514794769751731304177668),(490,2535563671855190644012429787316228),(492,7674683292164526555269),(495,224307217989731),(505,257513593465923039463133675537),(506,1000349247404609903721594560550),(509,140204578758864),(510,117112150016204),(518,1026932878649892996),(528,103669226418631032005124134),(530,1753174),(532,1148557008301170740),(534,1148548762098712766),(540,963883583378350214),(541,69521425910061392343842976),(549,1117016417613045964),(550,31133418946813200335183910),(557,1148548762098589886),(564,8302025742195241394309),(565,140203102232777),(567,8117490733720443977873),(568,15053020595190753755202),(571,119860593524838),(573,33551455035463848864268334),(575,1148556458747240655),(577,139103322202327),(589,1148557008570081332),(590,9408956496197231910951),(594,7859020123015071555636),(602,114362699792519),(604,1361640230023039850450569270166499610579263689588428312428110367735812),(606,38386604889082705694171191),(607,118207835955252),(610,123709689569484),(623,831925025839625061987854589985),(631,99135754568056224505733137),(653,123708817088645),(664,463926290647785513),(667,127008962617540),(675,1139534415213010996),(678,9408875427566387265726),(679,122060220711062),(686,9408825852231861542964),(687,9150657026126594252839),(688,7748326147773932134452),(691,123709756670112),(692,968391031362986036),(694,26297162171439285639913479),(695,1031448024021835924),(696,76171108312835801694470319),(701,1531277205459083332),(702,99135754568062822179741766),(716,9408758316379996864657),(718,1139532216055480524),(721,1139527260870180919),(731,120960709206068),(733,1148515222295814196),(744,77076695566629534834950196),(752,631419243951203861272698716201),(753,1148557008100360244),(766,106389051217826614836723729),(780,140202431127709),(787,578520902354251256326222122609544324784136),(789,1148513574035103796),(791,631424986976031819071848169606),(792,990909029500059796),(800,121510330744989),(804,11806488217657465561117),(806,1022571721747150195295640870967),(807,16710942784),(809,130857387475110),(811,13208364209366676987945),(812,8377266582831491193191153260748841),(821,9408879935012694573097),(824,74962477582580656228229270),(826,999917328803684502),(828,216060880781411),(834,1648386740299874350),(841,136352931922057),(842,1139540462392287380),(845,1108003719659225238),(850,1648378493358686254),(851,936835043887792261),(860,72241841050086835198623894),(861,1031448572971753524),(862,1112493574183149725),(873,15503909071),(876,123709823778973),(890,9335047911177784369204),(906,64987179116066211489808530),(909,140203236565127),(911,1148553160883421371),(913,1135030816055394511),(915,69521425950593788385951894),(922,15975348768584748933125),(923,125907840344200),(925,1031448024156020882),(928,25692699261630871540932613),(936,15385652018895737552981),(938,65894058020277164241461384),(940,267917366304858986892813368242517855957049888458981442),(946,1860020734655873062),(948,1823994134176776196),(953,136354543141024),(956,1769972931565568044),(958,563000536660877332),(959,10537312308),(963,1878070867561734170),(964,140204712927447),(969,125909249400884),(970,139104060145843),(971,1139541562978214089),(972,1026935627428962436),(974,3350811),(982,1031442526463107124),(984,614076294640225619793507557417),(990,140204712845364),(993,3547433),(994,2039848),(996,1783483730447679532),(997,69288159443514898147943011749539758086),(999,1842030525603495980),(1000,314473646274736963220564008998),(1004,103064763508823717417771046),(1013,3547447),(1014,14942340130748496445506),(1015,123709756710964),(1016,257511175503540295367743766536),(1023,3547457),(1024,1148553160883306641),(1025,4612172460519632535584),(1030,86321730297989),(1032,89464347903048400192700433),(1036,3449161),(1037,3481929),(1041,8302030245798761529416),(1042,14610298737421724516418),(1046,15034138720),(1051,1031444175731146949),(1052,981902929958609095),(1054,17114325164),(1058,3449175),(1060,314467903397401870129397424169),(1062,1878109354898235477),(1064,1860056471401119795),(1069,3514721),(1070,631425590848695363870840651933),(1073,1148541614736203933),(1077,126034501659974905484714052),(1078,14056905430107952029764),(1084,9076816019291618295955),(1094,120410818715796),(1100,65803722637912206327439342975991750722),(1101,123709689569486),(1102,1860053722890649650),(1103,1148553160883134559),(1104,127008694149255),(1106,1139534415078768788),(1112,125908847075461),(1113,125909182521477),(1124,127008962355252),(1125,37782658542155949306093600),(1128,2398355982999064150038),(1133,77077212075463599038013581),(1135,4685909891720541708343),(1136,49185310210178036726575789556455833641),(1139,38387195238936259928244256),(1141,9335115471767049961629),(1143,136903425769556),(1151,1148543814162112713),(1152,118207433285765),(1157,38388006882169101574660118),(1158,1148544913942257870),(1163,14647097636781151133702),(1164,17114521798),(1168,1130524467044843668),(1170,37782916774043986040168465),(1172,208915598630997),(1175,1135034113918247005),(1177,1031444175261040773),(1178,16643522612),(1179,4685909891720541642807),(1183,139654687866934),(1185,4624840046958788058131017817727004),(1186,4612122917624860950560),(1191,12986944728737727979552),(1195,9335043388883103547537),(1197,923334691171475592),(1202,140204712960188),(1206,118211795853364),(1211,3173137230899041058820),(1222,119860794851473),(1223,16710983744),(1224,127008492937348),(1226,37782658519626953905217568),(1231,1148536116775346377),(1232,115457101809195093984813111),(1238,15503982688),(1239,3800421137435417001991),(1240,572025877857476637),(1242,136349240836228),(1243,17114603721),(1245,1441205211435089949),(1246,257519336601526065335468851208),(1256,126034243351505880654094372),(1260,314474552489409746191140593681),(1262,9408970011955728621740),(1264,623993417067295968429570400392),(1268,120960709206173),(1276,12483698833),(1279,1531277205459083284),(1282,15237573608719084118071),(1288,37783433323421443952320585),(1293,12618036868861838114889),(1294,12618036870511105556559),(1296,1720444885033271358),(1300,8080633274370245238932),(1301,3416421),(1303,3383639),(1306,3383607),(1307,3416445),(1308,968384434159108228),(1311,8302021209458690121872),(1314,68725181423645),(1315,17114456236),(1316,37783433323425292444385353),(1317,1116968033194614833),(1320,138003474981012),(1324,1139536614907257008),(1325,1148539965200285846),(1327,3383679),(1333,103374594950229797806350343),(1336,1139540462795194523),(1338,14905446628856175190060),(1344,16980386005),(1345,262470492369558262365773406226),(1346,76170591758968490734878868),(1347,1108003719927685270),(1349,311994441502525245713119985710),(1350,29319919527919614859411478),(1352,905311496099233927),(1353,12544240881519320178708),(1356,123705125666952),(1357,64382863906313925882445969),(1358,2040039),(1360,123708950937735),(1363,3416405),(1365,29319919527919614859722784),(1371,3449173),(1375,426024),(1378,14093884496543291547703),(1380,257520848017014461657402974216),(1387,999885439275024526),(1390,136349441753140),(1392,262470492037476332793191841836),(1402,3416373),(1403,114358941220999),(1405,4612077878327770497053),(1406,31435871731117794429165575),(1407,292766415063351318),(1410,8486484173537817460935),(1413,3514709),(1415,16710631478),(1418,1013427024684040328),(1419,15101255878),(1420,3383655),(1427,17114603728),(1428,139102651064477),(1430,2040023),(1431,15237402456538739040278),(1436,2398355982999265525792),(1443,905311496099233937),(1445,38388006873149807222210598),(1446,136903425425460),(1448,11437553318590417354790),(1450,4685765758937930711072),(1451,4686035995257544826928),(1452,4612235510912603635741),(1456,63145470000283397004486604245535563805),(1469,2892105),(1470,257520848017045989606123896840),(1473,38387896201690914952200230),(1474,130855843782823),(1475,139102919516317),(1478,3449129),(1479,63145470000283397004500115044417675293),(1482,4612235510914415722528),(1483,169328482099236),(1492,14942785995908504469570),(1494,38387896215219308503482400),(1495,628940642424331266672850813070),(1496,31133566511758590756855849),(1497,3121495),(1499,122060555919507),(1504,4685896368825018138656),(1506,208915733127260),(1510,3579091739246523301920),(1511,1531274456545656883),(1512,1540282755446382662),(1517,3579082721601907925009),(1523,135254628819094),(1524,12544240884268099321929),(1525,3121493),(1526,567044848352607465658708041748),(1529,140203236532443),(1533,123709822853153),(1535,15385147566807795408964),(1538,1878069770264944708),(1541,139103590695076),(1543,17114456239),(1547,1035942826683719814),(1548,1720444882952634419),(1549,12544222866021097775177),(1550,13134536697924534214661),(1553,1148553160883396798),(1557,1031448573777313925),(1559,4686035995257544826912),(1562,31133566489232894025179177),(1567,7748434238013413949587),(1568,107598235323386772274356229),(1572,29319845686888028522807328),(1585,1441205211434917905),(1586,973052910991602402545413726274),(1587,7674764365205163180177),(1588,37782916814591228576940105),(1593,12986944719391476154397),(1596,38388006841624609830600733),(1597,2109625644049759195789689912344598),(1599,936844940499099784),(1601,123705796321361),(1604,123709353918621),(1609,314470321470415540720478142508),(1612,126457260597391),(1614,11843381705806361255968),(1621,123709756711072),(1628,140204511650014),(1634,1441187617906696224),(1641,4685909893919564873760),(1644,125909249663177),(1645,140202833731744),(1647,4612068869479382556701),(1649,117112082342021),(1650,1720444885033402430),(1652,93701159967618915289718806),(1654,136354543165644),(1656,1396163717401862163),(1658,12987079838376621506589),(1663,14647106643980540108804),(1664,108202698242201285109932073),(1665,1013428127953821748),(1667,110510986133649),(1670,7637857366808617689224),(1671,136354408882380),(1673,15385052987366054699085),(1683,208915598639163),(1686,136353871487108),(1690,37480722203628425615786028),(1691,139104865665236),(1696,4686035998006323953693),(1697,4686035998006323896349),(1699,1148547662855405744),(1701,13208337187768711176199),(1702,136902083084340),(1703,117112082866309),(1710,136902620020800),(1721,108312969494662),(1722,10920940888539839766533),(1723,135254830145683),(1733,932341890627543180),(1740,9408879935014238273736),(1742,4686022485558174400544),(1743,9408956488511255027847),(1745,12544348975607361216585),(1747,1139547059999326365),(1748,1139540462862303419),(1749,932333093527847048),(1750,1117010918779699332),(1751,31133566412661804285370376),(1757,123709353992352),(1760,136354073288905),(1761,8412674679794329354372),(1764,139103590383803),(1772,122408425186410819356295234),(1773,9335092958719869878472),(1774,1535794549719973938),(1776,3579091739246523187232),(1780,12987070831177568362525),(1789,15436906723),(1790,114362699792517),(1791,1139527817203261573),(1792,13023869716791220813832),(1799,1013431976714698780),(1801,140204712829133),(1802,936844940499099788),(1805,2089209),(1806,871608923411475773052359835680),(1808,1441187617638162449),(1811,12101960372664677203976),(1812,117111747322013),(1814,1878069770868924493),(1815,11437445232199360462895),(1817,12102005474083973177412),(1819,7674638256168252850309),(1821,9408771827179080302737),(1825,123708951306400),(1827,8781663611061588770958),(1829,1139534415078654100),(1832,14430101705),(1839,9076870067985174675633),(1848,990912328840544404),(1851,31133566520768538924982345),(1852,129757876101284),(1853,129757876101316),(1863,7859258800048003850292),(1872,14430027871),(1876,17114579119),(1877,118210990080145),(1878,15237906891035434999890),(1882,1108012517094449353),(1883,1148544913740783817),(1885,123709958086813),(1887,17114521813),(1898,6653437518339196800118881595760708),(1903,1040455223410761861),(1905,9335178530960543547549),(1909,56494339984085082871243868794341441542),(1910,1013431976714674336),(1917,11437553318590417354774),(1923,1040453574143393942),(1925,140204712960220),(1929,67),(1933,175934679687233),(1935,4612235510914549817373),(1936,1026944424730042468),(1945,8818579612809165349060),(1946,1117016417478811854),(1956,15089819494550180372486),(1971,123709823770784),(1973,139103724937380),(1974,127007486189734),(1976,4686022490505305563183),(1981,12986944727637813633041),(1990,15101313169),(1995,140202833797265),(1998,1396163716931960851),(2001,215421516141055859897210675204),(2005,1022438075987951764),(2021,122113314174702019078856736),(2022,99135754568063921825587268),(2023,1022632168259496368033604354070),(2025,614084758006532751171349880980),(2032,999917325514866823),(2035,119687567288493311217205314),(2036,262470492295739760873408970758),(2043,1108016365720846471),(2045,2150158273491163044391432973639684),(2064,1396214294936739878),(2067,210560839303216),(2073,12618144960200965808201),(2078,14020088513050138288205),(2087,86321596080263),(2088,13208422760010325221414),(2090,6936696433977169444957),(2103,936859236566106183),(2105,1711436586065633325),(2107,8302030241949530955840),(2109,14093884496544365289527),(2115,14905446623357811671084),(2119,10920940892388331790341),(2126,140203236565190),(2128,123709823721629),(2131,139103590449316),(2135,1711436584052170821),(2138,1711436585126035507),(2145,140203236565158),(2147,108202919607636518030991401),(2153,15385039471619370270793),(2173,10805313564),(2182,123705863176220),(2185,7010550964266418225297),(2188,999887088273965119),(2191,126034354081518715711144013),(2202,16644235396),(2204,1117016417478754461),(2210,140204377366732),(2234,1148555360577765478),(2236,125907840344228),(2240,1108012517094318255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce200fc1d300f9 0x2d2c05a857317f6 0x10e11682f3072a 0x54003801f1059) (w 0xfc02188ee803f 0x109454e89d30092 0x1f600087c5002a 0x15cc5c185bf0c11)) (q (w 0xbcc1ca80730e12 0x21c4db89da810f 0x10403e89bf09f6 0x1243e285a3045a) (w 0x20b400f89d3007e 0x540008a9d000e 0x2c6440d8758800f 0x20d441d85c10b8a))) (q (q (w 0x105c32d8be91cee 0x1414789864f006a 0x15200fc0e10b06 0x282c50984170cbe) (w 0x3c4c0008a9d003a 0x109446f80e10b06 0x20f42cc4035802a 0x4e43458689119e)) (q (w 0x7f41f08fe70c7a 0x2a9c5cb857b1836 0x23944c7803515ea 0x7c1a480e115f6) (w 0x35467f811d11be 0x14143a080010c9e 0x1094003809f05e6 0x226200fcf13002a)))) (q (q (q (w 0x141440b88430afa 0x35467f801f082e 0x44c7864f0cbe 0x109428287411e26) (w 0x1c04f82f3002a 0xcac1268362803f 0x15045418c1b137a 0x245c2e08fe70bee)) (q (w 0x1da43fb8fcb0fc6 0x1d042c1877d01da 0xbcc04f856d1e26 0x1c070801f0a0a) (w 0x377201fc015084a 0x110c412857b0e16 0x104c01f85fb09ae 0x3842c1877d122e))) (q (q (w 0xbcc04f856d1e26 0x5421280070a0a 0x15f47f3403f90ae 0x1df448b803f17a2) (w 0x15b478980e10b06 0x1c28282f3013e 0x210c40b8015084a 0x20d4674889c807f)) (q (w 0x17ec2bd85bf0a82 0x160c2828449088a 0x95c1b1404181c2 0x17dc7f48c1b08a2) (w 0x2f442e085c51fce 0x215c7e5803f0082 0x1fdc3f188171086 0xd437881d907be))))) (q (q (q (q (w 0x1d0407687691e92 0x160c3be89171116 0x15b4789801f01c2 0x1c28282f3013e) (w 0x2a745018015084a 0x1a1486340358002 0x105c32f8e2f143a 0xd43f1884310ee)) (q (w 0x222c449806f03b2 0x15b400f877d122e 0x3c4c17988df013e 0x109407085830a0a) (w 0x200fc007002a 0x201ac01f00ea 0x105c182801f127e 0x542128007006a))) (q (q (w 0x3d9c44d401f80c2 0x177439140358db2 0x1b7c16d803520ee 0x443447287050db6) (w 0x147c1798afb0692 0x109400380e10006 0x400a801f105a 0xf201ac001161e)) (q (w 0x12e201fc0011c36 0x197c20b8e1b1426 0x407080350086 0x224c2b6811f0ed2) (w 0xbcc3a080d519fe 0x7c416809f0a0a 0x3c4c00a8425000e 0x2c9c75d8f208083)))) (q (q (q (w 0x10450089430bbe 0xc01f84170086 0x14140708cdf0642 0x1c04f8035084a) (w 0xfe00a801f105a 0x336c09d8ebb0015 0x9ac01e81d30bbe 0x2a7401f8263186a)) (q (w 0x20b404f80010006 0x10940038035003e 0x403a8035802a 0x13d42e9800a807b) (w 0x43ec30686131ece 0x109400380e10b22 0x5400f882d0ae6 0x10619e8974807f))) (q (q (w 0x40cc50d8c8306b9 0x22d40768a2f1032 0x26c43be90fb115e 0x14143848053178a) (w 0x7c416800701c2 0x197c00a8425082e 0xfc49f809f007a 0x386c00080350082)) (q (w 0x137c2fd401f8002 0xd64188fe70bfe 0x19f42bd8beb046d 0x69a01ec0e107da) (w 0x1f243e78917111e 0x8b40d18b830732 0x171c4d78f710f8a 0x258c00e82f30e12)))))) (q (q (q (q (q (w 0x263c327833d1c36 0x41a485051e26 0x109407080b90b06 0x282a00ec007002a) (w 0x401fca9d017e 0x5421280070006 0x2f145d980708083 0x1414000893f0b8e)) (q (w 0x160c3be80f501da 0x1c00a842501c2 0xaa021c09f0082 0x10402180731426) (w 0x27c3be801f1e26 0x5421280e10b06 0x400e8e1b000e 0x7600a84250172))) (q (q (w 0x404f864f0a62 0x41a4833d12c6 0x245c13380348057 0xd632e8a1d04d2) (w 0x1df442188570082 0x3c4c04f820502da 0x3842c1801f0a0a 0x7405c802b007a)) (q (w 0x10600a8425000e 0x235c27f8f331001 0xd43788a9d138a 0x215c2bd8c6307c2) (w 0x1df41b187f71086 0x10404f820502da 0x160c00e802b007a 0x38478980010172)))) (q (q (q (w 0x5421280070a0a 0x390c83b401d803e 0x2bec472910d2142 0x357419e896305e6) (w 0x54212800701c2 0x74000801f0692 0x1c001803e8057 0x43e28015084a)) (q (w 0x16341ea40358056 0x1cc4d780ed01ea 0x43e282f300d2 0x1c24015850500a6) (w 0x54212800701c2 0xf419e8968807b 0x400f89c7139a 0x16ac155401f806a))) (q (q (w 0x238c0ef90a10ace 0x1c070803d148a 0x13ec01a8015084a 0x400e801f067a) (w 0x16ac721800a807b 0x23dc0ef90a10ace 0x1414070897d19be 0x13ec00a8425000e)) (q (w 0x400e801f067a 0x25d41168086807f 0x13ec19e803f007a 0x1c0708035003e) (w 0x743e28015084a 0x470d802b0002 0x3b5400d88128003 0x5627a84c4800f))))) (q (q (q (q (w 0x33d46ec894f0fd9 0x113a00dc1bf18e6 0x7626b8587215e 0x116a00fc5af0b39) (w 0x3a015ceb70d6a 0xb6c0054035814e 0xee40428a5107fa 0x32e201ec1cd0b4e)) (q (w 0x120c02b403f87f6 0x13a42ed803e8083 0x1444783403f921a 0x4c4728869a8087) (w 0x336c411860c8093 0x2a02ac1d30bbe 0x74c6558dbb19b6 0x1fc1a1800e80af))) (q (q (w 0x18476f81c480c3 0x1bfc66c804880c3 0x228403040498c36 0x392c1e488a480c3) (w 0x28a454d800a80d3 0x1c6036800e80df 0x2eba039c001157d 0xe7c007407598ce)) (q (w 0x1f637f817f0862 0x192436a829b0fe9 0x6fc6d6841116aa 0x281c4e4865f045a) (w 0x23cc50b89791326 0x7d419f849b165a 0x1f40398b2912da 0x14443d685b7003e)))) (q (q (q (w 0x2cb42a389f10002 0x34b454387030002 0x16dc3d6801f165a 0x1fe000822b0a22) (w 0x216000831f1dc5 0x4042831f0779 0x41a289c8810f 0x1ab47fb8d728117)) (q (w 0x23ac0e381010db6 0x404285b3063e 0x6fc2b98bcc812b 0x157c3678eac813f) (w 0x2f046ce86ad0fea 0xe542e383570c92 0x3672052c001037e 0x27c052873f0e0e))) (q (q (w 0x39ec04a88f3037e 0x281c30d88c91ed6 0x21241ca86870b8e 0x403981f50116) (w 0x27e0008344812b 0x25e2052c0010511 0x27c04a80a98512 0x303c00f40958002)) (q (w 0x285c4b28f0b06ae 0x10940008095013e 0xdfc0438aa0812b 0x392c4528a511162) (w 0x25441685a500d2 0x264a034c0010222 0x8ac03f80691a9a 0x502034c001067e))))))) (q (q (q (q (q (q (w 0x45c18f836f0dda 0x45c34a407f8002 0xaf46e440878002 0x28c46c40958002) (w 0x30bc0a880e50382 0x1b840a081850302 0x16dc0888641150e 0x2ae00085111d1e)) (q (w 0x19d2057c1bf185d 0x2ac31986c103e6 0x1a7405788f30c82 0x281c116865f0fa2) (w 0x1c244e48d2d049e 0xd342db839503ea 0x1a42888e8f0f5a 0x264c03984250002))) (q (q (w 0x36c03e88368157 0xd34288817f001e 0x236203ec0010f5a 0x30bc0dc81bb00ea) (w 0x153c4798b051932 0x112c6968d030fde 0x1eb42b9807d13e2 0x1d0c19085b712da)) (q (w 0x1094000806903ea 0x129203ac9930156 0x256c09a407d8002 0x2ebc171815f18fe) (w 0x1af2055c1cf15ae 0xb144fc865311c2 0x1ae412581cb086a 0x2be00088c900de)))) (q (q (q (w 0x31fc1f08e330ca5 0xcd431c86ad047e 0x29c05580af0632 0x186c0e781f51392) (w 0x4088807d0146 0x410d8114815f 0x2d4482a90b4816b 0x27e42af867b02ba)) (q (w 0x1ae40e584350d82 0x1be190806f09da 0xf8432984d11c4d 0x1ab411f8c7f04b2) (w 0xc6419a83bf0c72 0xc8405780ab00de 0x27241ca80690e86 0x29c30d81cf03ea))) (q (q (w 0x1f405180b5001e 0x281c47980010222 0x206442d88491bd2 0x1ffc3f587c3146e) (w 0x230c4e488d9023a 0x242c46288bf1182 0x171c1ca89a113b2 0x1be4c9806903ea)) (q (w 0x2c27481d3069d 0x2e4088856f0fde 0x1cc03a800100de 0x2632037c001067e) (w 0x3c03685d112b6 0x16ec004812d00fa 0x430c81c70222 0x1b1433d872a80db))))) (q (q (q (q (w 0x12ec317870713ba 0x1c6c33586f90d52 0x44648d99213a 0x4fc6968a5a80eb) (w 0x1094288896d0f5a 0xb4c03540af8002 0x2d626e806b80ce 0x1fd405bca35064d)) (q (w 0x2e5205dc22d1376 0x1a14366889118ca 0x36458c864d1a02 0x105c4a2865f0642) (w 0x331400e8ae0817b 0x2f43fa88af102a 0x171405d8393071e 0x6fc2c58011128a))) (q (q (w 0x2d446c806d11e6 0xc8406c865f082e 0xcfc4c98a17141a 0x86c615401d8002) (w 0x1f454240bf8002 0x1b9405f9135136a 0x1be46cc862f08fa 0x186c84e871b0cd6)) (q (w 0x1a4392801d140e 0x285c4e481110642 0x40fa853d105a 0x1cc50b80af0046) (w 0x89c843402380de 0x2a2034c32d0652 0x3402011c0010046 0x27c011406f8822)))) (q (q (q (w 0x1b5436b8c7a8047 0x2a620b822d01aa 0x114a057ca351f9d 0x1ee4032825f004e) (w 0x3aac46c4027902a 0x23cc3bf8c2f0382 0x25e450b8d430b06 0x2fe000802313ae)) (q (w 0x3baa060c5831789 0x1b5436b82fb1a96 0x2adc5a8832d05ca 0x22d43f58b1914be) (w 0x3041ca88b9115e 0x160c116865f00f6 0x1ee000822b0e12 0x1a2413f9181026d))) (q (q (w 0x186c3bf8e790526 0x446480df0dfe 0x343c42685368183 0x1446728baf117e) (w 0x3fdc32a869d0d5a 0x30410d800f086e 0x1ec503861b0dfe 0x23cc098837b038e)) (q (w 0x2724384839516b2 0x275c5068979142e 0x1cc011822b017e 0x1c5203dc0010776) (w 0x4c43bf81c706f6 0x6c7e540bf8002 0x263463f40c1837e 0x1dfc0e7895708de)))))) (q (q (q (q (q (w 0x9fa061c001063e 0x232435683191b52 0x8c6ed83591ed6 0x28e2062c0010d0e) (w 0x34b43388553097e 0x429c36e86e90802 0x33e0008c0b22f2 0x17475087371071)) (q (w 0x2e345a8825b1832 0x1fd43fc8a3514be 0x12c46c81f905a6 0x7f41ca861f0386) (w 0x4067821b1a5a 0x146453885608097 0x1cdc2318a391072 0x4343808309fe))) (q (q (w 0x17c031897681a3 0x2e345a8825b05f6 0x1fd43fc838b146a 0x34446c81f905a6) (w 0x34b402588f3037e 0x7f410d81750632 0x124503822d019e 0x1260008a17072a)) (q (w 0x1dfc18f87950281 0x302025c0010d0e 0x1f2a031c7ff10b6 0x1fdc36b82fb0836) (w 0x239c3248b550176 0x23cc2c281bf19a6 0x275c1ca8a0d0096 0x272432f822d0046)))) (q (q (q (w 0x1cfc36d81428097 0x7041f940bb83b6 0x16d468780aa819f 0x3c05d80a3014e) (w 0xc640ba868706f6 0x2364025821b1a5a 0x281c116865f019e 0x285c1ca89c9018a)) (q (w 0x2ae00083bb12f2 0x216c12e801b07e9 0x1fe43fe8a35171a 0x2ac47986490fea) (w 0x8b432f804b03fa 0x12406289c9140e 0x1ec5068979142e 0x3dea024c07301b2))) (q (q (w 0x12e03382d31c02 0x236c0518d8b0ea9 0x17ac098837b0aba 0x1dfc14981db13f2) (w 0x1b443b2407b8002 0x6fc5ac83c10fea 0x2ac1c687268157 0x23cc2f58131039e)) (q (w 0x76c0a1407b80f6 0x5e471d843a8177 0x2ac1c685eb039e 0x3c28c80bb11e6) (w 0x5d418c8d2d001a 0x12c46c807b0436 0x8b423589c90cbe 0x8ac2f08583140e))))) (q (q (q (q (w 0x1bec24d89d712f2 0x403980230092 0x3ac003400d93ca 0x3449a40078a5a) (w 0x1bac10b400d8002 0x31a024c0010f26 0x20f40e3842d0d76 0xb34012407b8002)) (q (w 0x160c6f48de110ae 0x3c41e840bb837e 0x160c28289ff0a46 0x22dc5c740c581c2) (w 0x31441f8b0b0ffe 0x38404c85830c0a 0x331401240c5837e 0x31442f88570ffe))) (q (q (w 0x3840df80bb0b8a 0x2aac349906e804b 0x23640d681c102b6 0x86c4fc82b3226a) (w 0x1a248bc83f90d8a 0x16fc2f291451b82 0x20f413e86b100f6 0x1dfc0e380490c56)) (q (w 0x187c220802511e6 0x3842c18505141a 0x96000802313ae 0x85c315883d2225) (w 0x3c89a82ff02b6 0x16ec2ae904f0012 0x2600081c70efe 0x281c42b8a3700e9)))) (q (q (q (w 0x3842c180b51ef6 0x275c4bc8937142e 0x1d64e4853d0046 0x3fa405e88350af5) (w 0x1134090811f0b8a 0x38404c85830152 0xabc239816680f7 0x430c6cc871b0486)) (q (w 0x1ea05dc0011192 0xe4c05d8a070cbe 0x2447981bf0156 0x272403a88d9039e) (w 0x364039849d004a 0x25e449b8a1701c2 0x14f401189d7141a 0x260008935001a))) (q (q (w 0x3600081c90ba1 0x9631c87510c6d 0x1d600080231699 0x1fdc5aa8aa7179d) (w 0x2604f800880f7 0x940a087e32041 0xde01180370002 0x90a05dc0e10849)) (q (w 0x13a44508f6d170a 0x1d44eb40bd8d56 0x409440758046 0x31e0008140818b) (w 0x45a067c00102c1 0x407e40d18002 0x35e000810c81ab 0x86a06dc00105fd)))))))) (q (q (q (q (q (q (q (w 0x418c40dd8002 0x39e000831e81c7 0x2b72074c001065d 0x45a640eb8002) (w 0x3c6000833481db 0xdea079c00106d9 0x41c140f58002 0x3ee00087bc81f3)) (q (w 0xe1a07ec0010709 0x408240ff8002 0x41600085688207 0x3da083c0010b75) (w 0x47d140f78002 0x43600085e28217 0xdf2087c0010c55 0x408841158002))) (q (q (w 0xa600080288223 0xf3208bc0010455 0x446441198002 0x49600087ee8247) (w 0x4a093c0010efd 0x437a40138002 0x4be000833e8253 0x44a080c0010201)) (q (w 0x42ae41138002 0x4de000896c826b 0x9fa000c0010851 0xad406d80d5022a) (w 0x29643cb873b012a 0x27c208acb2d13e2 0x2cb431f81150082 0x2403a80e1084a)))) (q (q (q (w 0x2cb44f84041822e 0x236208ac009105a 0x30bc16981b9168e 0x3d4479859118f2) (w 0x3540958993142e 0x2cb409788ff0e76 0x54440680708257 0x1bc58b4071824e)) (q (w 0x28d41788b5080df 0x9841c487b9018e 0x9dc06e82d30c16 0x17404488d9182e) (w 0x1c47f08baf035e 0x176407a8c9902a2 0x77c0938b170262 0x4bc59689930e4a))) (q (q (w 0x2c6403740898e86 0x2d2c5e286d5115e 0x18fc04488f30b22 0x197c0978993045a) (w 0x1be596812b1392 0xb4c0dd80670fe1 0x153446c88f3071a 0x285c7cb85d710ba)) (q (w 0x264c4e4865f00de 0x18fc0118b2d0256 0x1be097822d0e4a 0x33c56b80b301e1) (w 0x33640508ced0016 0x28fc0ad80e50dd2 0x2a44683800f01b6 0x27c0ef81270092))))) (q (q (q (q (w 0x341a024c8b3025a 0x22d446c8ab701e6 0x164463c8bc505a6 0x27c096804911e6) (w 0x35d2044c5051166 0x16341ea881f0f86 0x23402e84530a52 0x47408f81510342)) (q (w 0x10843ec854315fa 0x197c20b84bd0152 0x8b404f8a0d1392 0x49c0ef83950a0a) (w 0x2bf408f808c8143 0x197c25e85910152 0x28450689c911e6 0x8b41ca8089013e))) (q (q (w 0x285a044c4250a0a 0x2362050c09f136e 0x2c9c7c684d100d6 0x27c4e48a170bbe) (w 0x2de11680b680d7 0x109404480a100d5 0x104039811500de 0x27c4c9404180ea)) (q (w 0x162020c12f0082 0xe5405b808d004e 0x1414116870900a6 0x2a408f8121082e) (w 0x26b44f640278cbe 0x9fa004c0410012 0x8c09180290d5a 0x109404a8b2d140e)))) (q (q (q (w 0x8e08b80e10d0e 0x2f9c4c880dd1265 0x1bfc06f81310bb2 0x14e0fe80c68053) (w 0xa65968029140d 0x128c0c980e31cf1 0x11dc89c86890a6e 0x49c0ef809f140e)) (q (w 0x44d461f800e80b3 0x1ae37086df024e 0xf8440b806708a5 0x1a9c31c802511b2) (w 0x131c21a806b01ba 0x90a037c61b0822 0x194c26780510166 0x1774305857300de))) (q (q (w 0xb6c02c84e90d56 0x27c50386db0dbe 0x44e43b9405183be 0xda037c1df013e) (w 0x6cc096838901ba 0x90c2b982b7036a 0x3fdc30584c7044a 0x1aac2ee83710ca2)) (q (w 0x4bc392806f09d2 0x27c50381230c36 0x94185403783be 0x94421a806b01ba) (w 0x391a037c61b0abe 0x177435580b1086a 0x1f8c085832c8113 0x6406e802517da)))))) (q (q (q (q (q (w 0x15cc037808900d6 0x13a435585dd0c16 0x1b7c02882db00b2 0x186c06c80370db6) (w 0x5ac50b83950e12 0x1244e4803f03be 0x6604f8a0700e6 0xa9c44886791409)) (q (w 0x288467285cd0d4a 0xb1c16688af14be 0x23cc2c88c79178a 0x187c1ca80730032) (w 0x8c01484250a0a 0x281c01f8a1700ea 0x264c004809f0082 0x2a2a004c12f013e))) (q (q (w 0x1b34828864b096e 0x8e754810e8033 0x26004809f12f1 0x1e1c3ce80d31df5) (w 0x96570847105f2 0xa64c880d71201 0x264a004c0a50011 0x3ad40054037825e)) (q (w 0x3aac0848dc2807f 0x2dc3fa81f911b2 0x153c50384110cba 0x4c468780730086) (w 0xe542888111026e 0x244bc89d713fa 0x3f2020c993084a 0x10e00480e70b66)))) (q (q (q (w 0x106052804113e1 0x4c407a81270e29 0x2b463f8bae8093 0xd2028c4ed0bd2) (w 0x13fc06487b101aa 0x23640e780831d56 0xe541e181f9058a 0x214202cc13112f2)) (q (w 0x2dc5a884111d42 0x8b402c87f5146a 0x25e41ca811b140e 0x23ca02cc07313e2) (w 0x1260dc81bf0092 0x16432e811b140d 0x27c402489fd00e6 0x1b3c86940498012))) (q (q (w 0x369c061405990ae 0x1ae07a80a3170e 0x1ac08b8583185d 0xfcc46c80a300a2) (w 0x4c44bc8395045a 0x1be3a181c701ea 0x1d60fc819509dd 0x1ac08b892f185d)) (q (w 0x1bc0518a0700a2 0x73c098851f01ea 0x27f41f3807511b2 0x146004874312f2) (w 0x215c88f87eb051d 0x6e00d8dd910be 0x2f0400d807b1f95 0x6e2c283e7045a))))) (q (q (q (q (w 0x1665d680590bfd 0x344c6398b7b000d 0x274443582011a6a 0x1e2c283e7154e) (w 0x1ae3fb88570181 0x17240358d41000d 0x23cc2c2801b00b2 0x283406c8cd300a2)) (q (w 0x1cc4fe8979072a 0x4c403840078012 0x6e40df88f301ea 0x1cc03a88d9000e) (w 0x244fe83e712f2 0x1c3308072800f 0x1244e4800913fa 0x2944c989f10082))) (q (q (w 0x1094596812f13ca 0x6e00489fc800f 0x90c0638277043d 0x1394020c4b50252) (w 0x353c00f8f6d084e 0x2436f86e10a6a 0x146347821e8093 0x246ff808700fe)) (q (w 0x144c1fb803e80b3 0xfe074853b0dd2 0x13943758dfd0081 0x7c7b684271d6a) (w 0x281c0048049007e 0x6fc1168bc0807f 0xc8402c88f3007e 0x31c0898050807f)))) (q (q (q (w 0x10c37286ed010a 0x71c00480e70b66 0x162464e8ffa8083 0x30745e683c111a2) (w 0x171c36886cd0e1e 0x1ac51581bf072a 0x231403188c28087 0x1044798043158a)) (q (w 0x28342e3803f1392 0x1c07080eb13fa 0x2944bc403f8012 0x45c4c9803f0083) (w 0x3844eb80731e26 0x1f4038403f800e 0x236448581db023a 0x147c07589d9072a))) (q (q (w 0x1c242e38f1f11e6 0x1cc4c980070082 0x24dc020403f807e 0xfc4c9800713ae) (w 0x1a01fc12f013e 0xf2003c03f0172 0x27c4fe403d81a2 0x184503403f8012)) (q (w 0x10e330865d0116 0x1c08b8b2d0465 0x10e59680428093 0x1b4c89c8eed0015) (w 0x23641698daf140e 0x3d40a8807100ba 0x17645968127047a 0x2c5c208813103a6))))))) (q (q (q (q (q (q (w 0x5446718dc280a3 0x275c0758511005a 0xa4503402d8012 0x2f1446c88af016e) (w 0xb463c859105a6 0x2c5c208805111e6 0x10c2ec81d30262 0xfc0248007165a)) (q (w 0x102014c39500e6 0xa62128029165a 0x10940978b2d1325 0x19f481e40298052) (w 0x339417c805a805b 0x28d452f8efb065a 0x19146724041872a 0x28d452f8b2f065a))) (q (q (w 0x1260888a988087 0x44c0638295043d 0x14600480d10326 0x14f40038a811a6d) (w 0x23640418d0c80b3 0x15cc5ab8081058a 0x18c4676800b11e6 0x4bc4c98119007a)) (q (w 0x74c09281110e12 0x409c510403d800e 0x182c58a85bf1496 0x322489a8799001e) (w 0x4bc4c980310b4e 0x2400380ff03a6 0x12423491348063 0x23645e280a30ae6)))) (q (q (q (w 0x367445f81bb146e 0x44438480071442 0x38da024c12f1326 0xb4c02288d9015a) (w 0x3cd45ab8aa1058a 0x1242df860b0ae6 0x3fc01888f3002a 0x44409281d3007a)) (q (w 0x1cc02c8117000e 0x4bc4c983950052 0xb4c1df40318012 0x146c89a8d0711b2) (w 0x4bc4c98e0f19da 0xf627d88f3024e 0xb48398d271925 0x1504021402d8e12))) (q (q (w 0x197401688af016e 0x15cc89c80bd140e 0x41ec2df85cb1c1e 0x1c244d9803f0e96) (w 0x264c1ca8059022e 0x25e401889d7025e 0x13ec479802900e6 0x61a016c0071392)) (q (w 0x148c29383ef0216 0x28dc143803d0ae6 0x22fc3ff87eb154e 0x1c4e4802d118a) (w 0xfc38489b3141a 0x264c1ca8059022e 0xc44eb8505025e 0xb6014807312f2))))) (q (q (q (q (w 0x26c7e98089001d 0x6440c9815d04fe 0x3c409381d3176e 0x9840328cfe807b) (w 0x20fc41a87c30082 0x89c01e857317d2 0x11ec150826f058e 0x41ec2df85cb104a)) (q (w 0x23cc1ca80070e96 0x1c2450884bd0cc2 0x9c503803f0a0a 0x275c0978993005a) (w 0x45c50689790062 0x26cc014807300b2 0x3dc1138d74804f 0x2a4c6d18a6b004a))) (q (q (w 0x28dc422828719e2 0x1ffc3f587c3154e 0x9c46288bf1182 0xb433084bd1422) (w 0xfc38489b3141a 0x264c1ca8059022e 0xc44eb8505025e 0x96014807312f2)) (q (w 0x272404183cf0195 0x2924004850103a6 0x236452f907b0d3a 0x2f1416282d3115e) (w 0x1414012859118f2 0x1c4bc803113ae 0x16408b803f0e12 0x4bc4c9802900e6)))) (q (q (q (w 0x1bb40284007814a 0x27c003402581fa 0x2c2f2810c800f 0x384c07c8a47003e) (w 0x9e32089e8803f 0x14d454280db10f1 0x42014c111001e 0x21b2008c5c5083a)) (q (w 0x19f44018731090e 0x9e4cf8026805b 0x285a018c007142d 0x45a01ec007013e) (w 0x275a01fc03d003e 0x9c4e4404181da 0x17c3b4402793ca 0x9741308f9d040e))) (q (q (w 0x2bc43f87b90fd6 0x1de444886850cae 0x18c42b9899514ea 0xe2c57f8393038e) (w 0x2834116865d01a2 0x10e003807305a6 0x4740e3807d0199 0x704021404981a2)) (q (w 0x10c03688d88087 0x38a400584ad0092 0x3c4c01b89c9111a 0x10400d802701a2) (w 0x90c1328570804f 0x2c00b8427096a 0x223471486a91b82 0x1c9401389c9140e)))))) (q (q (q (q (q (w 0x1cc004804101a2 0x4146fd8028802f 0xe428886fb1b3e 0x10439289c913ca) (w 0x4b2013c009007a 0x62014cd07008e 0x1c368822d1c5e 0x89c055401980e6)) (q (w 0x17f2021c0730726 0x1cb43858ae10b8a 0x28dc42d867d1a4e 0xb4c3fb87fd124a) (w 0x162c0df89951c42 0xa446c404780e6 0x27244798043008e 0x3c4c0888a0d006e))) (q (q (w 0x9c02089f10036 0xf4020803f002e 0xf470d897913e2 0xf44db8017814a) (w 0x10401e801700aa 0x3410c898c802f 0x13200dc1c9020e 0x240228dc3009e)) (q (w 0x3247d58e5e804f 0x44457b80a70946 0xa627c86a90df2 0x14e44fc84a30195) (w 0x3c28a810302c6 0x13e4088812d0052 0x27e40b181028053 0x129c57b80cb001e)))) (q (q (q (w 0x308c00584f90052 0xa609686a90df2 0xfe17484f901dd 0x15940818035035d) (w 0x103400585e51ce2 0x444014883d007e 0x67a014c009025a 0x9c014847309da)) (q (w 0x9e35486f90222 0xa620280930075 0x2c2f2871d1971 0x2b438f83d8806b) (w 0xa401a84ed0bda 0x1be4088802700ee 0x90c32940298d52 0x10e401a84f918fe))) (q (q (w 0x36ac03980050d52 0xa4013802f0066 0x31441e808e800b 0x92013c0730382) (w 0x4462012c0730012 0x190462491450162 0x9c01285730b62 0x110489a807d001e)) (q (w 0xb4c26e81c701a2 0x66a007c0730382 0x27407880271242 0x19040058025080a) (w 0x9e30c80d10882 0x2df4624822504a5 0xb4c26e80670096 0xa603986f90382))))) (q (q (q (q (w 0x20f43fd842d0c4d 0x15cc01280c518c6 0x3c01385ed0052 0x2d450386f90d52) (w 0x19c26e82d30cc2 0x27c44fe8979084a 0x71c70d8ebf11b2 0x24039844100da)) (q (w 0x23640e78004801f 0x162c00e8bdb140e 0x27c44bc88f3084a 0x45c2208e1b1d7e) (w 0x3c0038073003e 0x16052803d002e 0x1401e8e1b006d 0x1e70d89d6800b))) (q (q (w 0x1a002c0050081 0x16002803d00ae 0x35c4808e2111b1 0x196451c88f30fea) (w 0x4c448c80bf1aee 0x264c01c8a070bd6 0xc437d89c912f2 0x281a003c9e500e6)) (q (w 0x2794003865d0072 0x1cc01889c913fa 0x318c03940078012 0x20c27f800c801f) (w 0x27fc62080f6801b 0x28d45538a2b1f3a 0x4cc00787f50fee 0x1cc2828617045a)))) (q (q (q (w 0x129c080400f800a 0x1cd40854017819e 0xd2c1488a8d10be 0x1cc07085830a0a) (w 0x2ea4005401d800a 0xe3453a8c230056 0x423c67f401f8df2 0x2a9c5c6806913fe)) (q (w 0x1fe43f68fe7146a 0xf0c26d87f50fee 0x17042e2801f1892 0x3c50386a9003a) (w 0x236416981c1132a 0x27f4506816b001a 0x1cc07085831366 0x82007c009000a))) (q (q (w 0x26540218011005a 0x6fc07080990b06 0x351a008c073000a 0x7600484ff13c2) (w 0xb144fc889f1bc1 0x1be4354801d803a 0x20c0e78011140e 0x6fc021804711b2)) (q (w 0x26cc506800f11e6 0x3842c1800313fa 0x264c4e48009000a 0xc44bc89f1000e) (w 0x3463188d8801f 0x7c194401180e6 0x17147f390b519fe 0xd2c31283ef0b82))))))))) (q (q (q (q (q (w 0x28dc716885b0af6 0x1fdc3fe8a35154e 0x7044ca80110fea 0x26cc506800d11b2) (w 0x281c35480e10b06 0x1cc00289fd0cba 0x73c00e400d8012 0x10c02388d90106)) (q (w 0x1aa400688f3037e 0x3c32e8a070df2 0x27244fe89b3141a 0x3842c189930006) (w 0xc44bc89f1000e 0xe004800500e6 0x1e03980671591 0x49c09a80a30035))) (q (q (w 0x23640e08006801b 0x3d450a8583001a 0x19841f3899301f6 0x24002803113fa) (w 0x141c524400780e6 0x3f2c70e87ed0e16 0x30143fb881710ae 0x6fc07d8a151196)) (q (w 0x264c00388f30b0a 0xf9c4bc89b3141a 0x1401889fd0cc2 0x27c44f2800900e6) (w 0x385407840078006 0x451427c8097002e 0x360e7800d0026 0x3e0028b6101c1)))) (q (q (q (w 0x2364007800d11e5 0x215c45b8fcd09de 0x2a9c58587ff1036 0x1c2bd883f1076) (w 0x264c00183e70cc2 0xc44f889fd1366 0x294004800500e6 0xc44e489b70007)) (q (w 0x4ec23f800a800f 0xc2eb800110c6 0x2852000c0090062 0x648ba400b8f12) (w 0x24a4396867d0e0e 0x28d458c8a3717fe 0x26cc50687f50fee 0x3e004800513fa))) (q (q (w 0x3c7108f9711b1 0x25e400088f30b22 0x1c33083e71326 0xc00585d713fa) (w 0x2400280730062 0x14c4084001814a 0x20fc65c87c30dce 0x15cc5d88be9140e)) (q (w 0x3404880c511b2 0x77c09385df0046 0x14144fe86611326 0x25e4003800113ca) (w 0x1403980030062 0xc400180790012 0x1b1c78d87528017 0x1be45f986a9002a))))) (q (w 0x1c1c33d8a070fee 0x29246348bb1180a 0x141400588f30b22 0xf9c00089e50176) (w 0xc44fe8993000e 0x2403980050006 0x12f013e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h30 h44 h58 h59 h64 h76 h79 h92 h108 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z4147,Z896,Z896⟩,Z1754,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z184 76),Z3793,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1076,(R u101 Z1898 101),Z2773⟩,⟨⟨Z491,Z3986,Z491,Z491⟩,(R u121 Z1274 121),(R u120 Z2057 120),(R u121 Z3040 121)⟩,⟨⟨Z707,Z4066,Z707,Z707⟩,Z1546,Z2340,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,Z933,Z1788,Z2547⟩,⟨⟨(R Z296 u69 69),Z3841,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R u101 Z1937 101),Z2824⟩,⟨⟨Z532,Z4015,Z532,Z532⟩,Z1341,Z2135,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z763 79),Z4083,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1583,Z2365,Z3454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,Z1818,Z2600⟩,⟨⟨Z400,Z3883,Z400,Z400⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4032,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u92 (R u76 Z1434 76) 92),Z2188,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z797,Z4105,Z797,Z797⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2383,Z3514⟩⟩,⟨⟨⟨Z151,Z3767,Z151,Z151⟩,(R Z1014 u28 28),(R (R Z1868 u108 108) u116 116),Z2663⟩,⟨⟨(R u65 Z449 65),Z3944,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,(R Z2035 u56 56),(R u121 Z2938 121)⟩,⟨⟨Z651,Z4049,Z651,Z651⟩,(R u85 Z1488 85),(R u101 Z2307 101),Z3319⟩,⟨⟨Z817,Z4126,Z817,Z817⟩,Z1712,Z2420,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z4152,Z901,Z901⟩,Z1758,(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z190,Z3811,Z190,Z190⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨⟨(R u76 Z497 76),Z3991,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1288,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨⟨Z715,Z4070,Z715,Z715⟩,Z1550,Z2344,Z3412⟩⟩,⟨⟨⟨Z61,Z3668,Z61,Z61⟩,Z943,Z1798,Z2560⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z541 76),Z4019,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z768 79),Z4088,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u79 Z1589 79),Z2369,Z3471⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,Z1824,(R Z2616 u59 59)⟩,⟨⟨Z404,Z3900,Z404,Z404⟩,Z1188,(R u101 Z1998 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4036,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 (R u76 Z1439 76) 92),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z805 79),(R Z4111 u60 60),(R u79 Z805 79),(R u79 Z805 79)⟩,(R u92 Z1637 92),Z2390,Z3521⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u92 Z1023 92),(R u37 Z1875 37),(R (R Z2673 u56 56) u60 60)⟩,⟨⟨Z465,Z3948,Z465,Z465⟩,(R u120 Z1224 120),(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨⟨(R Z669 u69 69),Z4053,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1529,(R u101 Z2316 101),Z3325⟩,⟨⟨(R u76 Z822 76),Z4132,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1727,(R u79 Z2426 79),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4158,Z922,Z922⟩,Z1765,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z285,Z3820,Z285,Z285⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z501 76),Z3998,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨Z720,Z4074,Z720,Z720⟩,Z1557,Z2348,Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,Z1808,(R Z2567 u58 58)⟩,⟨⟨(R u79 Z344 79),Z3874,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u120 Z2841 120)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4023,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u92 Z1375 92),Z2161,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z773 79),Z4092,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u79 Z1596 79),Z2373,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R u65 Z126 65),(R u65 Z126 65)⟩,Z996,(R Z1840 u44 44),(R Z2642 u116 116)⟩,⟨⟨(R u1 Z414 1),Z3904,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,Z2011,(R u57 Z2925 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4040,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u21 Z1461 21),(R Z2219 u108 108),(R Z3258 u128 128)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4116,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2411,Z3545⟩⟩,⟨⟨⟨Z174,Z3782,Z174,Z174⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z477,Z3954,Z477,Z477⟩,Z1235,(R u120 Z2049 120),(R u121 Z3026 121)⟩,⟨⟨(R Z694 u30 30),Z4057,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1536,Z2325,Z3331⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4138 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1734,Z2435,Z3610⟩⟩⟩,⟨⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨Z928,Z4167,Z928,Z928⟩,Z1774,Z2511⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,(R u85 Z1110 85),(R u101 Z1932 101),Z2799⟩,⟨⟨Z505,Z4008,Z505,Z505⟩,(R u92 Z1325 92),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z756 79),Z4079,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1566,Z2358,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,Z972,Z1813,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z370,Z3879,Z370,Z370⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2851⟩,⟨⟨(R u79 Z550 79),Z4027,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u92 (R u76 Z1426 76) 92),(R Z2168 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,Z1601,Z2377,Z3508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1008,Z1845,Z2646⟩,⟨⟨(R u65 Z437 65),(R Z3915 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1215 120),Z2024,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4044,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u85 Z1478 85),Z2276,(R Z3262 u128 128)⟩,⟨⟨(R u79 Z813 79),Z4122,(R u79 Z813 79),(R u79 Z813 79)⟩,(R u101 (R u65 Z1692 65) 101),(R u79 Z2415 79),Z3566⟩⟩,⟨⟨⟨Z179,Z3787,Z179,Z179⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z481 u12 12),Z3982,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1248 57),(R u120 Z2053 120),(R u121 Z3036 121)⟩,⟨⟨Z702,(R Z4062 u60 60),Z702,Z702⟩,Z1542,Z2333,Z3338⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4142,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1750,Z2450,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z4148,Z897,Z897⟩,Z1755,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u76 Z185 76),Z3794,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨Z492,Z3987,Z492,Z492⟩,(R u121 Z1277 121),Z2064,(R u121 Z3041 121)⟩,⟨⟨Z708,Z4067,Z708,Z708⟩,Z1547,Z2341,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,Z1791,Z2548⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z2826⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4016,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1353,(R (R Z2138 u44 44) u58 58),Z3155⟩,⟨⟨(R u79 Z764 79),Z4084,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1586,Z2366,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,Z983,Z1819,Z2604⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,Z1180,(R u101 Z1995 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z557 79),Z4033,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u92 Z1435 92),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨(R (R Z798 u12 12) u15 15),Z4106,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,(R (R Z1631 u28 28) u64 64),Z2385,Z3515⟩⟩,⟨⟨⟨Z153,Z3769,Z153,Z153⟩,(R Z1015 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u65 Z450 65),Z3945,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),Z2042,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z656 79),Z4050,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1490 85),(R u101 Z2310 101),Z3321⟩,⟨⟨Z818,Z4128,Z818,Z818⟩,Z1723,(R u79 Z2421 79),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4153,Z903,Z903⟩,Z1760,(R Z2483 u108 108)⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨⟨(R u76 Z498 76),Z3992,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1296,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨Z717,Z4071,Z717,Z717⟩,Z1552,Z2345,Z3415⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,Z1799,(R Z2562 u58 58)⟩,⟨⟨(R u79 Z334 79),Z3870,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1142 21),Z1957,(R u120 Z2838 120)⟩,⟨⟨(R u76 Z542 76),Z4020,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1365 u28 28) u59 59),(R Z2142 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z769 79),Z4089,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u79 Z1591 79),Z2370,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,Z990,Z1825,(R Z2618 u59 59)⟩,⟨⟨Z405,Z3901,Z405,Z405⟩,Z1190,(R u101 Z1999 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4037,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2196 u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z806 79),Z4112,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u92 Z1643 92),Z2394,Z3522⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3776,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u92 Z1032 92),(R u37 Z1876 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z466,Z3950,Z466,Z466⟩,(R u120 Z1227 120),Z2046,(R u121 Z2943 121)⟩,⟨⟨Z671,Z4054,Z671,Z671⟩,Z1530,(R u101 Z2317 101),Z3326⟩,⟨⟨Z823,Z4133,Z823,Z823⟩,Z1728,(R u79 Z2427 79),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z4160,Z924,Z924⟩,Z1770,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z286,Z3821,Z286,Z286⟩,(R u85 Z1107 85),(R u37 Z1913 37),Z2796⟩,⟨⟨Z502,Z4000,Z502,Z502⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨⟨Z723,(R Z4076 u60 60),Z723,Z723⟩,Z1558,Z2349,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,Z1809,Z2586⟩,⟨⟨(R u79 Z346 79),Z3875,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z546 76),Z4024,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1393,(R (R Z2164 u108 108) u122 122),Z3192⟩,⟨⟨(R u79 Z774 79),(R Z4097 u60 60),(R u79 Z774 79),(R u79 Z774 79)⟩,Z1597,Z2374,Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,(R Z1842 u44 44),(R Z2643 u116 116)⟩,⟨⟨(R u1 Z417 1),Z3907,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,Z2016,(R u57 Z2926 57)⟩,⟨⟨Z618,Z4041,Z618,Z618⟩,(R u21 Z1462 21),(R Z2220 u108 108),(R Z3259 u128 128)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4117,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,(R u37 (R u1 Z1672 1) 37),(R u79 Z2412 79),Z3547⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3783,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1052 21),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z478,(R Z3958 u60 60),Z478,Z478⟩,(R u57 Z1239 57),Z2050,(R u121 Z3027 121)⟩,⟨⟨(R Z695 u30 30),Z4058,(R Z695 u30 30),(R Z695 u30 30)⟩,Z1539,Z2329,Z3333⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4139,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1735,Z2437,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,Z929,Z1775,(R u121 Z2516 121)⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2804⟩,⟨⟨Z510,(R Z4011 u60 60),Z510,Z510⟩,(R u92 Z1326 92),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z757 79),Z4080,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1571,Z2359,Z3447⟩⟩,⟨⟨⟨Z87,Z3712,Z87,Z87⟩,Z979,Z1814,(R Z2592 u122 122)⟩,⟨⟨Z378,Z3880,Z378,Z378⟩,(R u85 Z1168 85),(R u101 Z1985 101),Z2852⟩,⟨⟨(R u79 Z551 79),Z4028,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u92 (R u76 Z1428 76) 92),(R (R Z2169 u108 108) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z791,Z4101,Z791,Z791⟩,Z1606,Z2379,Z3509⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,(R Z1010 u28 28),(R (R Z1865 u108 108) u116 116),Z2650⟩,⟨⟨(R u65 Z440 65),Z3916,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,Z2026,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z645 79),Z4045,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1481 85),(R u37 Z2278 37),Z3263⟩,⟨⟨(R u76 Z814 76),Z4123,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2416,Z3568⟩⟩,⟨⟨⟨Z180,Z3789,Z180,Z180⟩,(R u85 Z1064 85),(R u101 Z1894 101),Z2753⟩,⟨⟨(R u76 Z486 76),Z3983,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1251 57),(R u120 Z2054 120),(R u121 Z3037 121)⟩,⟨⟨Z704,Z4063,Z704,Z704⟩,Z1543,Z2335,Z3339⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4143,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1751,(R (R Z2456 u44 44) u64 64),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z4149,Z898,Z898⟩,Z1756,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z186,Z3800,Z186,Z186⟩,(R u21 Z1079 21),Z1905,(R Z2777 u56 56)⟩,⟨⟨Z495,Z3988,Z495,Z495⟩,(R u121 Z1280 121),(R u57 Z2067 57),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z713,Z4068,Z713,Z713⟩,Z1548,Z2342,Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,Z1796,Z2553⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,(R u21 Z1131 21),(R u101 Z1939 101),(R Z2829 u56 56)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4017,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1358,(R Z2139 u44 44),Z3158⟩,⟨⟨(R u79 Z765 79),Z4085,(R u79 Z765 79),(R u79 Z765 79)⟩,(R u79 Z1587 79),Z2367,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,Z1821,Z2613⟩,⟨⟨Z402,Z3886,Z402,Z402⟩,Z1182,(R u101 Z1996 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,(R u92 (R u76 Z1436 76) 92),(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4107,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2387,Z3517⟩⟩,⟨⟨⟨Z157,Z3773,Z157,Z157⟩,(R u92 Z1020 92),(R (R Z1870 u108 108) u116 116),(R (R Z2669 u56 56) u60 60)⟩,⟨⟨Z455,Z3946,Z455,Z455⟩,Z1222,(R u120 Z2043 120),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z657 79),Z4051,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1493 85),(R u101 Z2311 101),Z3322⟩,⟨⟨(R u76 Z820 76),(R Z4130 u60 60),(R u76 Z820 76),(R u76 Z820 76)⟩,Z1724,(R u79 Z2424 79),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R Z4156 u60 60),Z906,Z906⟩,Z1761,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z262,Z3816,Z262,Z262⟩,(R u85 Z1104 85),(R u37 Z1909 37),(R u120 Z2793 120)⟩,⟨⟨(R u76 Z499 76),Z3994,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1309 u28 28) u30 30),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨Z718,Z4072,Z718,Z718⟩,Z1553,Z2346,Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,Z1800,(R Z2563 u58 58)⟩,⟨⟨(R u79 Z335 79),Z3871,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1144 21),Z1958,(R u120 Z2839 120)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4021,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z771 79),Z4090,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1592,Z2371,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,Z992,Z1830,(R Z2619 u59 59)⟩,⟨⟨Z406,Z3902,Z406,Z406⟩,Z1193,(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4038,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 Z1442 92),(R Z2217 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z807 79),Z4113,(R u79 Z807 79),(R u79 Z807 79)⟩,(R Z1656 u128 128),Z2399,Z3524⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3778,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1038 u116 116),(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨Z684,Z4055,Z684,Z684⟩,Z1532,(R u101 Z2320 101),Z3327⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4134,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1729,(R u79 Z2428 79),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,(R Z4165 u60 60),Z925,Z925⟩,Z1771,Z2488⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,(R u85 Z1108 85),(R u37 Z1915 37),Z2797⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,(R (R Z1313 u30 30) u58 58),(R u121 Z2100 121),Z3129⟩,⟨⟨(R u79 Z754 79),Z4077,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1560,Z2353,Z3428⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,Z959,Z1810,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z349 u69 69),Z3876,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z2849⟩,⟨⟨(R u76 Z547 76),Z4025,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 (R u76 Z1423 76) 92),(R (R Z2166 u108 108) u122 122),Z3194⟩,⟨⟨(R u79 Z775 79),(R Z4098 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,(R u79 Z1598 79),Z2375,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1002,(R Z1843 u44 44),(R Z2644 u116 116)⟩,⟨⟨Z429,Z3910,Z429,Z429⟩,(R Z1205 u56 56),Z2020,(R u57 Z2927 57)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4042,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R Z1470 u30 30),(R Z2221 u108 108),(R Z3260 u128 128)⟩,⟨⟨(R u79 Z811 79),Z4119,(R u79 Z811 79),(R u79 Z811 79)⟩,(R u37 (R u1 Z1677 1) 37),Z2413,Z3563⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3784,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R u121 Z3028 121)⟩,⟨⟨(R Z697 u30 30),Z4059,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1540,Z2330,Z3335⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4140,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1737,Z2439,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,Z930,Z1782,Z2537⟩,⟨⟨Z291,Z3833,Z291,Z291⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2806⟩,⟨⟨Z512,(R Z4012 u60 60),Z512,Z512⟩,(R u92 Z1328 92),Z2112,(R u121 Z3143 121)⟩,⟨⟨(R u79 Z761 79),Z4081,(R u79 Z761 79),(R u79 Z761 79)⟩,(R Z1579 u15 15),Z2361,Z3449⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,Z980,Z1815,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,(R u85 Z1169 85),(R u101 Z1986 101),Z2858⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,(R u92 (R u76 Z1430 76) 92),Z2170,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z792,Z4102,Z792,Z792⟩,(R (R Z1627 u28 28) u30 30),Z2380,Z3510⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,(R Z1011 u28 28),(R Z1866 u108 108),Z2651⟩,⟨⟨(R u65 Z443 65),Z3942,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),Z2029,(R u121 Z2936 121)⟩,⟨⟨(R u79 Z647 79),(R Z4047 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1484 85),Z2299,Z3317⟩,⟨⟨(R u76 Z815 76),Z4124,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u101 (R u65 Z1703 65) 101),(R u79 Z2417 79),Z3569⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3791,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z2770⟩,⟨⟨(R u76 Z488 76),Z3984,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u121 Z1268 121),Z2055,(R u121 Z3038 121)⟩,⟨⟨Z705,Z4064,Z705,Z705⟩,Z1544,Z2336,Z3341⟩,⟨⟨Z883,(R Z4145 u60 60),Z883,Z883⟩,Z1752,(R Z2457 u44 44),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z4151 u60 60),Z899,Z899⟩,Z1757,Z2463⟩,⟨⟨(R u76 Z187 76),Z3810,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u120 Z2790 120)⟩,⟨⟨(R u76 Z496 76),Z3989,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1282,(R u57 Z2070 57),Z3105⟩,⟨⟨Z714,Z4069,Z714,Z714⟩,Z1549,Z2343,Z3410⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,Z941,Z1797,Z2557⟩,⟨⟨(R u79 Z331 79),Z3866,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1133 21),(R u101 Z1940 101),(R Z2830 u56 56)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4018,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2140 u44 44) u58 58),Z3166⟩,⟨⟨(R u79 Z767 79),Z4087,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1588,Z2368,Z3470⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,(R u1 Z103 1),(R u1 Z103 1)⟩,Z986,Z1822,(R Z2615 u59 59)⟩,⟨⟨Z403,Z3896,Z403,Z403⟩,Z1187,(R u101 Z1997 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4035,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u92 (R u76 Z1437 76) 92),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 (R u76 Z804 76) 79),Z4108,(R u79 (R u76 Z804 76) 79),(R u79 (R u76 Z804 76) 79)⟩,(R u92 Z1633 92),Z2388,Z3519⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,Z1021,(R u37 Z1873 37),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R u120 Z1223 120),Z2044,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z660 79),Z4052,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1496,(R u101 Z2313 101),Z3323⟩,⟨⟨(R u76 Z821 76),Z4131,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1726,Z2425,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z4157 u60 60),Z921,Z921⟩,Z1763,(R Z2485 u128 128)⟩,⟨⟨Z284,Z3817,Z284,Z284⟩,(R u85 Z1105 85),(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨(R u76 Z500 76),Z3996,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨⟨Z719,Z4073,Z719,Z719⟩,Z1554,Z2347,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,Z946,Z1801,(R Z2565 u58 58)⟩,⟨⟨(R u79 Z343 79),Z3873,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4022,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R Z1367 u59 59),Z2152,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u79 Z772 79),Z4091,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u79 Z1595 79),Z2372,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R u65 Z118 65),(R u65 Z118 65)⟩,Z995,(R Z1839 u44 44),(R Z2641 u116 116)⟩,⟨⟨(R u1 Z408 1),Z3903,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1194,Z2009,(R u57 Z2924 57)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4039,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1447,(R Z2218 u108 108),(R Z3237 u59 59)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4115,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,Z1659,Z2409,Z3525⟩⟩,⟨⟨⟨Z173,Z3780,Z173,Z173⟩,(R u21 Z1044 21),(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z476,Z3953,Z476,Z476⟩,Z1229,Z2048,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z692 u30 30),Z4056,(R Z692 u30 30),(R Z692 u30 30)⟩,Z1533,(R u101 Z2322 101),Z3328⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4135,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1732,Z2429,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3653,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z927,(R Z4166 u60 60),Z927,Z927⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z288,Z3824,Z288,Z288⟩,(R u85 Z1109 85),Z1931,Z2798⟩,⟨⟨Z504,Z4004,Z504,Z504⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z755 79),Z4078,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1562,Z2356,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,Z962,Z1811,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z2850⟩,⟨⟨(R u76 Z548 76),Z4026,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 Z1424 92),(R (R Z2167 u108 108) u122 122),Z3204⟩,⟨⟨(R u79 Z776 79),Z4099,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u79 Z1599 79),Z2376,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1005,(R Z1844 u44 44),(R Z2645 u116 116)⟩,⟨⟨(R u65 Z434 65),Z3911,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2022,(R u57 Z2928 57)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4043,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u85 Z1475 85),Z2222,(R Z3261 u128 128)⟩,⟨⟨(R u79 Z812 79),(R Z4121 u60 60),(R u79 Z812 79),(R u79 Z812 79)⟩,(R u37 (R u1 Z1678 1) 37),Z2414,Z3564⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3786,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z480 u12 12),Z3960,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u57 Z1245 57),Z2052,(R u121 Z3029 121)⟩,⟨⟨Z700,Z4060,Z700,Z700⟩,Z1541,Z2332,Z3337⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4141,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1749,Z2444,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3660,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1785,Z2541⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,Z1128,(R u101 Z1936 101),Z2823⟩,⟨⟨Z528,Z4014,Z528,Z528⟩,(R Z1339 u122 122),Z2117,(R u121 Z3144 121)⟩,⟨⟨(R u79 Z762 79),Z4082,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u79 Z1582 79),Z2362,Z3452⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,Z1817,Z2594⟩,⟨⟨Z395,Z3882,Z395,Z395⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u120 Z2888 120)⟩,⟨⟨(R u79 Z555 79),(R Z4031 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u92 (R u76 Z1432 76) 92),Z2185,(R Z3209 u122 122)⟩,⟨⟨Z793,Z4103,Z793,Z793⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2382,Z3512⟩⟩,⟨⟨⟨Z147,Z3764,Z147,Z147⟩,(R Z1013 u28 28),(R Z1867 u116 116),Z2657⟩,⟨⟨(R u65 Z446 65),Z3943,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1218 120),(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z648 79),Z4048,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1487 85),(R u101 Z2304 101),Z3318⟩,⟨⟨(R u76 Z816 76),Z4125,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u101 (R u65 Z1704 65) 101),(R u79 Z2418 79),Z3570⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3792,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),Z2771⟩,⟨⟨(R u76 Z489 76),Z3985,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u121 Z1271 121),(R u120 Z2056 120),(R u121 Z3039 121)⟩,⟨⟨Z706,Z4065,Z706,Z706⟩,Z1545,Z2339,Z3351⟩,⟨⟨Z894,Z4146,Z894,Z894⟩,Z1753,(R (R Z2458 u44 44) u64 64),Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
