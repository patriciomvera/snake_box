import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952670539816) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 495439944778039310) (lf 141303419347153)) (node (lf 92918464454789) (lf 132504104607919) (lf 46734747664404) (lf 141304224751809)) (node (lf 117110136283283) (lf 4362592315) (lf 1843297) (lf 3260721)) (node (lf 106113677910169) (lf 12027736550504854511622) (lf 136905372803301) (lf 3342703))) (node (node (node (lf 9463472261) (lf 123158187999296) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 53331750412305) (lf 2056439)) (node (lf 112161729912964) (lf 3557187603) (lf 1108007568553951430) (lf 3252619)) (node (lf 47830836371463) (lf 4362592305) (lf 1859683) (lf 3350935)) (node (lf 29139809902597) (lf 40136939708425) (lf 68727060930661) (lf 131951059927056))) (node (node (node (lf 4764917767) (lf 126458065109076) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 132506252353743) (lf 2023639)) (node (lf 97317584773257) (lf 12148048020) (lf 14698569883) (lf 3277077)) (node (lf 10268868744) (lf 55531042054213) (lf 1062977070778040516) (lf 3293515)) (node (lf 810742502202318980) (lf 1044949476249731208) (lf 139104127590605) (lf 1294366))) (node (node (node (lf 40133852209157) (lf 136354743648356) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622097) (lf 6107603027) (lf 8389501021)) (node (lf 14161191059) (lf 16845889723) (lf 123709890928845) (lf 3326245)) (node (lf 999903581619609742) (lf 125907840311429) (lf 9076870068535266394310) (lf 3195235)) (node (lf 127005338427527) (lf 14027432133) (lf 132507192058063) (lf 109961766567966)))) (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 14027448463) (lf 9445818464107210014896)) (node (lf 110512261111941) (lf 132503030833321) (lf 120960574963908) (lf 141303956250849)) (node (lf 117110136283269) (lf 4228341791) (lf 53332488618016) (lf 3309875)) (node (lf 123708011454623) (lf 127008023060679) (lf 136904835899561) (lf 83572547584016))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 62128917192781) (lf 2056419)) (node (lf 96217938927759) (lf 12148170899) (lf 135254830145734) (lf 3326211)) (node (lf 1253401) (lf 35738289045536) (lf 15436906723) (lf 3260741)) (node (lf 55528894275589) (lf 40136872591368) (lf 68727060930605) (lf 92369177608216))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 132505178579145) (lf 17181909238)) (node (lf 7674638247921714299016) (lf 16510238886) (lf 68725987057755) (lf 3293463)) (node (lf 1270064576834289691) (lf 55531042021381) (lf 1062977070777794724) (lf 3260753)) (node (lf 1368103) (lf 181425459019852) (lf 1135039063399170220) (lf 1638472))) (node (node (node (lf 40134926016521) (lf 136355548954736) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 12470404365078758055954) (lf 1153060609606910172)) (node (lf 29138736029715) (lf 4362559541) (lf 1008927827197329612) (lf 3260711)) (node (lf 35736342749209) (lf 1026937276964839556) (lf 9076870068535266164902) (lf 3178861)) (node (lf 26940786663461) (lf 15906480325) (lf 131957436235982) (lf 125354929586206)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 163831125229612) (lf 16040845519) (lf 9445818463007429755056)) (node (lf 110512261243017) (lf 106114751733905) (lf 120960574849172) (lf 1157563659344281824)) (node (lf 954862087049461892) (lf 106115691405471) (lf 141302345490593) (lf 3309885)) (node (lf 123708011454609) (lf 118211393151111) (lf 132506789159081) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 125357748158536) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 62127843385361) (lf 1859763)) (node (lf 927837190414786694) (lf 29140480991253) (lf 8255152219) (lf 3293449)) (node (lf 18143619751945) (lf 106115624206496) (lf 59930162274341) (lf 3211591)) (node (lf 99517413531813) (lf 114912455614601) (lf 13429788193594314162220) (lf 116558433779736))) (node (node (node (lf 891803995215036551) (lf 138552827412566) (lf 891803995215036551) (lf 891803995215036551)) (lf 11745419407) (lf 132506252353737) (lf 1024123)) (node (lf 1204243) (lf 516155) (lf 68725987057741) (lf 3326235)) (node (lf 1302559) (lf 117111747322053) (lf 61029808136231) (lf 3178845)) (node (lf 1324114368224616454) (lf 14631420108) (lf 62129856897103) (lf 1867876))) (node (node (lf 79791760605864921497911300) (lf 62126769446929) (lf 14698602707) (lf 140754468831452)) (node (lf 46730922074117) (lf 8389140533) (lf 123710025195679) (lf 3195179)) (node (lf 53330676293663) (lf 43435608825863) (lf 128108608659657) (lf 3309933)) (node (lf 26391030841380) (lf 15906480269) (lf 62129856946257) (lf 98967321215016)))) (node (node (node (node (lf 4630618117) (lf 138550545711156) (lf 4630618117) (lf 4630618117)) (lf 12483674284) (lf 1712209) (lf 811091)) (node (lf 1207006484530044932) (lf 8855234388183685070992) (lf 5839142934) (lf 3162371)) (node (lf 17044108140551) (lf 12819325087) (lf 1013431976714698912) (lf 3244351)) (node (lf 1351717) (lf 1035941177416278150) (lf 9150634525732254580904) (lf 117657408552976))) (node (node (node (lf 2617319431) (lf 138551887888456) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 101553901350691461298487312) (lf 16712130775)) (node (lf 44533509529617) (lf 12148162724) (lf 14832853147) (lf 3244303)) (node (lf 17593863929864) (lf 140750441808032) (lf 59380406452260) (lf 3162443)) (node (lf 125906229469349) (lf 936859236700815496) (lf 132507057823917) (lf 126454038577176))) (node (node (node (lf 40133852209159) (lf 136354475212896) (lf 40133852209159) (lf 40133852209159)) (lf 1450033) (lf 8855378520966094717072) (lf 16980599003)) (node (lf 5570224147) (lf 4228341787) (lf 12839492372788973043788) (lf 3326241)) (node (lf 122608365609119) (lf 117111478853765) (lf 60480052314150) (lf 3293533)) (node (lf 11342766215) (lf 7315529805) (lf 7449927759) (lf 2064508))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 51132995624981) (lf 999486)) (node (lf 10182981044251920580612) (lf 1423205656265441324) (lf 122610245099679) (lf 3326251)) (node (lf 53330676293649) (lf 56630687948871) (lf 132506789404841) (lf 3244399)) (node (lf 92919941079177) (lf 7449747535) (lf 62129789829168) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 136350717116456) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 14027448519) (lf 141303419347121)) (node (lf 110510650499205) (lf 132503030849681) (lf 50583239688212) (lf 141304224686305)) (node (lf 99516071190661) (lf 35738356146207) (lf 53332555735073) (lf 3309873)) (node (lf 123705863954585) (lf 118211393167559) (lf 132506789388489) (lf 3252619))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 368677) (lf 62127843434513) (lf 2023651)) (node (lf 9961593097067841052678) (lf 1378133375302656018) (lf 122060220809414) (lf 3260675)) (node (lf 10256524826167014998022) (lf 4362592289) (lf 6913040483) (lf 3178821)) (node (lf 55528894308389) (lf 44535120453641) (lf 62129722662989) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 131955623329876) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 123709085573265) (lf 2039929)) (node (lf 114910844690577) (lf 12752142502) (lf 16846119067) (lf 3211543)) (node (lf 10738671752) (lf 46734143692805) (lf 1062977070778040484) (lf 3342667)) (node (lf 1026915284316102788) (lf 647245) (lf 139104127590573) (lf 1376296))) (node (node (node (lf 40134925950981) (lf 138553766936676) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446959) (lf 5704933395) (lf 68727664902236)) (node (lf 14161240211) (lf 12550824091) (lf 139103322218709) (lf 3162407)) (node (lf 999903581552459918) (lf 125908377182341) (lf 9076870068535266394278) (lf 3228003)) (node (lf 15503515783) (lf 14832771277) (lf 132507192058031) (lf 116558836432926)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 385069) (lf 14966972615) (lf 8892402629997261095088)) (node (lf 92919001391241) (lf 106114751766673) (lf 120960574963860) (lf 141303956250817)) (node (lf 810731505810817156) (lf 4228243487) (lf 6510215200) (lf 3178813)) (node (lf 106113677861009) (lf 118210990497927) (lf 128108474212521) (lf 1179664))) (node (node (node (lf 11074117765) (lf 116561655005256) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 53331750395921) (lf 2056403)) (node (lf 113810124972175) (lf 1532083) (lf 1108007568553951430) (lf 3350935)) (node (lf 18143619768341) (lf 106115691323553) (lf 1876069) (lf 3293509)) (node (lf 10773132750418941878276) (lf 43985364631560) (lf 62129722466349) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 125358687682646) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 114912724066449) (lf 16712122600)) (node (lf 7674638256168252850316) (lf 16510337190) (lf 68725718605909) (lf 3326231)) (node (lf 119857371898002) (lf 11953868503918762827780) (lf 1892455) (lf 3293521)) (node (lf 56628003282983) (lf 1695949) (lf 1135037413527748780) (lf 1736788))) (node (node (node (lf 40134926082057) (lf 138554572243056) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 14430150867) (lf 140754468946156)) (node (lf 46730922074131) (lf 8389140539) (lf 1135030266232520908) (lf 3309863)) (node (lf 53328528793625) (lf 1630279) (lf 9076870067985174806694) (lf 3195245)) (node (lf 22542605918217) (lf 13758931085) (lf 131957436039342) (lf 126454441230366)))) (node (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 14966972559) (lf 1007715)) (node (lf 6198790635083801870468) (lf 132504104607913) (lf 1761367) (lf 1157563658807279808)) (node (lf 954862087250813060) (lf 12953575599) (lf 123709890896033) (lf 3326269)) (node (lf 1008894837821472912) (lf 127007486173319) (lf 136904835670185) (lf 105562780467216))) (node (node (node (lf 13221798021) (lf 126457259802696) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 62128917192721) (lf 1728691)) (node (lf 927837191354310790) (lf 3557072917) (lf 549489738181656602) (lf 3326217)) (node (lf 17593863946260) (lf 140750441922736) (lf 59380406698052) (lf 3227975)) (node (lf 95119098552453) (lf 128106595147913) (lf 13429788191944442740780) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 123709085524113) (lf 8389615707)) (node (lf 1543675923) (lf 483379) (lf 68725718556749) (lf 3178785)) (node (lf 34636831121435) (lf 125907840344261) (lf 60480052543558) (lf 3195229)) (node (lf 1324114368627269638) (lf 1679437) (lf 62129856897071) (lf 1884262))) (node (node (lf 84122371432583) (lf 91880723694654925561987088) (lf 14430134419) (lf 8255299647)) (node (lf 46732801155093) (lf 8389140525) (lf 123710025162959) (lf 3244331)) (node (lf 35736342700049) (lf 56630687899719) (lf 128108608659625) (lf 3342701)) (node (lf 22542538801160) (lf 8707854109071898083468) (lf 62129856716849) (lf 105564391079976)))) (node (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 53331750412361) (lf 811059)) (node (lf 112709673787525) (lf 8855301943827497320592) (lf 47834259308566) (lf 3187075)) (node (lf 47830836387863) (lf 12819226783) (lf 1153045214564941984) (lf 3277119)) (node (lf 29140078370853) (lf 1035945575865442438) (lf 9150666052579047833768) (lf 123154966773776))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 123709085573321) (lf 2040055)) (node (lf 1771031555610981269512) (lf 12148162708) (lf 14967070931) (lf 3293455)) (node (lf 87971199090824) (lf 1613893) (lf 130307766132901) (lf 3195211)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 139104396091597) (lf 131951596797976))) (node (node (node (lf 40134925950983) (lf 138553498501216) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622121) (lf 8855446076609906966672) (lf 16980598971)) (node (lf 3025491222364862709779) (lf 8254906427) (lf 123709890978005) (lf 3178789)) (node (lf 855771900802187406) (lf 125907571875973) (lf 128108608413863) (lf 3342685)) (node (lf 15503532199) (lf 6241755205) (lf 7449927727) (lf 92369580261406))) (node (node (lf 110511187370119) (lf 97318524493969) (lf 51132995510293) (lf 901182)) (node (lf 10182981059645083369476) (lf 1423205655862738988) (lf 122609976598687) (lf 3178801)) (node (lf 10625612834976808763408) (lf 56630687883271) (lf 136904835915977) (lf 3260783)) (node (lf 97318121808009) (lf 7449731143) (lf 62129789599792) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (lf 1044928033423917192) (lf 14966989007) (lf 132507057660081)) (node (lf 92919001325701) (lf 106114751766697) (lf 121510330785989) (lf 141304224686273)) (node (lf 117108257235077) (lf 4362592303) (lf 6510313552) (lf 3195187)) (node (lf 106113677910161) (lf 127007486189767) (lf 132506789388457) (lf 3187075))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 53331750395977) (lf 2023635)) (node (lf 9961593105864873598982) (lf 1482931) (lf 135254830145746) (lf 3293443)) (node (lf 10256777031044749778950) (lf 35738356162593) (lf 194620404039779) (lf 3195205)) (node (lf 55528088969221) (lf 44535120437257) (lf 62129722662957) (lf 1245208))) (node (node (node (lf 9597689991) (lf 136353669906516) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 132505178595473) (lf 140754200477928)) (node (lf 6493974569610265067656) (lf 135252682358950) (lf 1810525) (lf 3227927)) (node (lf 87971199090824) (lf 55530236715013) (lf 1044961022799544484) (lf 3178833)) (node (lf 1026919682362613892) (lf 745549) (lf 139104127393965) (lf 1474612))) (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 6107619411) (lf 141304224768221)) (node (lf 945853788618653843) (lf 16845856923) (lf 139103322218701) (lf 3211559)) (node (lf 1318945) (lf 954875284611965060) (lf 8781695141208057757862) (lf 3309923)) (node (lf 1035923583082487942) (lf 15906513101) (lf 132507191861423) (lf 117658348077086)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 483373) (lf 16040714439) (lf 9445818464107209818288)) (node (lf 110511187435657) (lf 132504104607917) (lf 117112082825364) (lf 141303956119745)) (node (lf 954846693886673028) (lf 11732417495893935505438) (lf 53332488618016) (lf 3244349)) (node (lf 123705863905425) (lf 127007083520135) (lf 136905372803273) (lf 86871082516496))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 62128917192777) (lf 2056371)) (node (lf 96217938911367) (lf 1466515) (lf 1794139) (lf 3178761)) (node (lf 13745439023113) (lf 141300197744817) (lf 59930162520101) (lf 3342661)) (node (lf 10773348923201055662084) (lf 43985364615176) (lf 68726792429645) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 132506252353741) (lf 17181909224)) (node (lf 7674638256168252850312) (lf 135252682358950) (lf 53332555767885) (lf 3244315)) (node (lf 119859250970779) (lf 11953940561512800755716) (lf 61029808365639) (lf 3342673)) (node (lf 56627600613383) (lf 1794253) (lf 1957999) (lf 1753174))) (node (node (lf 79790579942186610048679940) (lf 62126769446953) (lf 14698586323) (lf 140754468946140)) (node (lf 46732801122323) (lf 8389091381) (lf 1135028616763703500) (lf 3326247)) (node (lf 35736342749201) (lf 47834058006599) (lf 132506789404901) (lf 3244397)) (node (lf 26940786663433) (lf 15906611405) (lf 131407076245678) (lf 131951999451166)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 16040714383) (lf 1007699)) (node (lf 7379454313395251101828) (lf 132503030800529) (lf 47834326425623) (lf 1157561459784024256)) (node (lf 17044108140563) (lf 12953575583) (lf 141302345474209) (lf 3162431)) (node (lf 1008911880453079184) (lf 127008023044231) (lf 9150666052579048063176) (lf 109960827043856))) (node (node (node (lf 7231862348606289805445) (lf 131954818023496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062946280693858444) (lf 101553310987325458780586000) (lf 1126035161941164210)) (node (lf 1187857) (lf 29140413874196) (lf 14967087323) (lf 3178765)) (node (lf 13745371906056) (lf 140750441922720) (lf 59380406698020) (lf 3293511)) (node (lf 125905692598437) (lf 128106595131529) (lf 139104396091621) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 126458870415456) (lf 13745036271623) (lf 13745036271623)) (lf 12819226767) (lf 132505178546321) (lf 1007707)) (node (lf 5570207763) (lf 483355) (lf 12839366271999406669900) (lf 3211553)) (node (lf 34636831121431) (lf 112713432342661) (lf 60480052543526) (lf 3244381)) (node (lf 11745435815) (lf 5436448837) (lf 7584211023) (lf 1966192))) (node (node (lf 92918464454791) (lf 91882494582086001678942224) (lf 1744981) (lf 999534)) (node (lf 46732801122309) (lf 8389042221) (lf 123710025162911) (lf 3260715)) (node (lf 53328528744465) (lf 47833655336967) (lf 136905372803303) (lf 3162479)) (node (lf 26391030841352) (lf 1695823) (lf 62129722499121) (lf 109962437656616)))) (node (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 62127843434569) (lf 679987)) (node (lf 112711552868493) (lf 1466419) (lf 5839044630) (lf 3195139)) (node (lf 47830433718279) (lf 864796144299262110) (lf 1153045214564843680) (lf 3309887)) (node (lf 24741763391493) (lf 1646665) (lf 9150666052578913616040) (lf 125353990062096))) (node (node (node (lf 1543626759) (lf 123159530176596) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 132505178595529) (lf 16577781975)) (node (lf 2951623176328392572936) (lf 99517749035156) (lf 16846151899) (lf 3178773)) (node (lf 87971199090824) (lf 46734412161093) (lf 128108474179749) (lf 3244363)) (node (lf 125906229502117) (lf 1044945627757707400) (lf 139104396091565) (lf 136349643374616))) (node (node (node (lf 13745036271621) (lf 126459138850916) (lf 13745036271621) (lf 13745036271621)) (lf 26941189333009) (lf 1728595) (lf 138555311210682)) (node (lf 10403094675) (lf 3959840795) (lf 139103322218715) (lf 3227941)) (node (lf 999887088878043278) (lf 125908377247941) (lf 127008828350631) (lf 3318163)) (node (lf 127004935774343) (lf 7315497029) (lf 7449731119) (lf 98966650126366))) (node (node (lf 110512261111943) (lf 132503030849705) (lf 50583239802948) (lf 141304224751857)) (node (lf 99516071190675) (lf 1564735) (lf 1008928926708908190) (lf 3211569)) (node (lf 10625756967207516225552) (lf 12027664488512367419398) (lf 136904835915945) (lf 3285391)) (node (lf 128104447385737) (lf 5302181903) (lf 62129655382064) (lf 125355600674856))))) (node (node (node (node (node (lf 141838207991812) (lf 105565196386356) (lf 141838207991812) (lf 141838207991812)) (lf 1044931881915957384) (lf 16040730831) (lf 9445818464107210014928)) (node (lf 110511187370117) (lf 97318390276241) (lf 121510330671253) (lf 141304224555201)) (node (lf 117110136316053) (lf 4362592287) (lf 6510313504) (lf 3227955)) (node (lf 123705863954577) (lf 113812943986823) (lf 136904835899593) (lf 3219847))) (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 892973) (lf 62127843418185) (lf 2023603)) (node (lf 87420906365063) (lf 12550840499) (lf 135254360342726) (lf 3318163)) (node (lf 10256777031044682629126) (lf 4362477601) (lf 15504023779) (lf 3227973)) (node (lf 55528894341157) (lf 43985364631620) (lf 68727060930637) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 4058562945784431820814) (lf 123709085556937) (lf 140754200477928)) (node (lf 7674566190327676371080) (lf 16510337202) (lf 53332555817045) (lf 3277079)) (node (lf 1270046982769172498) (lf 55531042086981) (lf 1062975421309026468) (lf 3211601)) (node (lf 1026919682631049348) (lf 745551) (lf 1080994217999302828) (lf 1572928))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672361) (lf 5839151123) (lf 141304224653533)) (node (lf 1220629) (lf 1126004372998078618) (lf 139103053717709) (lf 3227943)) (node (lf 18144022437905) (lf 1026932878649892996) (lf 9076843046387410583718) (lf 3342691)) (node (lf 1384489) (lf 14832738501) (lf 131407143362735) (lf 123155906297886)))) (node (node (node (node (lf 9798992004) (lf 123157382692916) (lf 9798992004) (lf 9798992004)) (lf 483375) (lf 13893165199) (lf 9445818464106941382832)) (node (lf 110512261177481) (lf 132503030833297) (lf 990909030104334484) (lf 141303419248833)) (node (lf 954862087250813074) (lf 12953575611) (lf 123710025212065) (lf 3277117)) (node (lf 123708011454617) (lf 127008023109831) (lf 136905372803241) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 123158724870216) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 53331750363153) (lf 1859795)) (node (lf 783713206245908614) (lf 1482805) (lf 6241869907) (lf 3211529)) (node (lf 18143619768329) (lf 141300197744801) (lf 55531981545509) (lf 3162439)) (node (lf 10773348927599370608644) (lf 128107132035271) (lf 13429734148748914294828) (lf 109961363914776))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 123709085556881) (lf 2056315)) (node (lf 7674638256168252833928) (lf 1531963) (lf 68725987057749) (lf 3293467)) (node (lf 119859250946194) (lf 11953940565911115702276) (lf 56631493189671) (lf 3162451)) (node (lf 1324083581899038726) (lf 1794255) (lf 7584211047) (lf 1835104))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 14295916691) (lf 139105000063196)) (node (lf 29138736029701) (lf 4362510381) (lf 123710025195735) (lf 3162411)) (node (lf 53328528793617) (lf 56630151028807) (lf 136904835916005) (lf 3260781)) (node (lf 26940786647049) (lf 14832738445) (lf 1974385) (lf 138549069316126)))) (node (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 8781650092566125265038) (lf 1007667)) (node (lf 7379454317793297612932) (lf 132504104607889) (lf 5839142982) (lf 9482761497348356702400)) (node (lf 47830433718291) (lf 106115691307167) (lf 1153045214564942032) (lf 3211583)) (node (lf 1008911880453030032) (lf 963883583378350214) (lf 8855486620552901755048) (lf 116557896908816))) (node (node (node (lf 1543577607) (lf 136352864600136) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 101553901283135817486237712) (lf 16712130791)) (node (lf 44533509398537) (lf 99517816152213) (lf 16846135515) (lf 3260685)) (node (lf 17593863946248) (lf 1153027620231053472) (lf 55531914428452) (lf 3342663)) (node (lf 99517145063557) (lf 1044949476249747652) (lf 132507057823949) (lf 125354526933016))) (node (node (node (lf 22541666164743) (lf 131956428636256) (lf 22541666164743) (lf 22541666164743)) (lf 16040583343) (lf 132506252353681) (lf 1007675)) (node (lf 3422740499) (lf 4228341811) (lf 12839492374438441861196) (lf 3244321)) (node (lf 34636696870935) (lf 125908377215173) (lf 56631426072614) (lf 3277149)) (node (lf 96218610196615) (lf 6241787981) (lf 7584210991) (lf 2031736))) (node (node (lf 110510650499207) (lf 91882494649641645491191824) (lf 51132995625029) (lf 8188182590)) (node (lf 10182836929063844724740) (lf 1423172670513905708) (lf 123710025097375) (lf 3309867)) (node (lf 53330676293657) (lf 56629748359175) (lf 132506789404873) (lf 3211631)) (node (lf 26391030824968) (lf 5436465223) (lf 62129789829200) (lf 116559507521576)))) (node (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 401453) (lf 62128917192783) (lf 67076786634802)) (node (lf 112159850864772) (lf 3959857203) (lf 135804653068487) (lf 3227907)) (node (lf 47830836371475) (lf 1581121) (lf 1153045214430625952) (lf 3326271)) (node (lf 55528357437477) (lf 44535120453701) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 125358553464916) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 114912858284177) (lf 2023655)) (node (lf 2951695233922430500872) (lf 99517749035156) (lf 14967070875) (lf 3227925)) (node (lf 10738671764) (lf 55530505183301) (lf 130307497435301) (lf 3260747)) (node (lf 125906229436549) (lf 1044949476249747592) (lf 132507057627309) (lf 138548666662936))) (node (node (node (lf 22541666164741) (lf 131956697071716) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 5839167571) (lf 2072701)) (node (lf 12013707411) (lf 12819325083) (lf 139103053766869) (lf 3309861)) (node (lf 999903581619609754) (lf 117111747289221) (lf 131407143297191) (lf 3162467)) (node (lf 15503581351) (lf 7315628109) (lf 13503521126143398363182) (lf 105563719991326))) (node (node (lf 84122371432581) (lf 106114751783057) (lf 50583239802900) (lf 141304224751841)) (node (lf 117108257235091) (lf 35738356244511) (lf 1004422578034032798) (lf 3244337)) (node (lf 88521357598865) (lf 12027736546106405347334) (lf 128108608430249) (lf 3309935)) (node (lf 792726454291169416) (lf 7449731087) (lf 141303419347177) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125a436c373092d 0x1fc007486f86f2 0x189c165487180e6 0xa9416342c38586) (w 0x21ce32886788597 0x11f243ac45f0931 0x14e243bc6630c2a 0x19e243cc5a10682)) (q (w 0x21c007487b8c2a 0x18c42b1487d80f6 0x173c33b487f8c4e 0x16d401883669103) (w 0x196433484890916 0x19c09b488388da 0x13dc27883d0910b 0x222630e8498910f))) (q (q (w 0x222e334862b0915 0x3a446c45f08fd 0x12a2447c0fd0206 0xe0c251c4a30c4a) (w 0xd6424644a989e6 0xaac0a748918212 0x46c24e4893855a 0x1ba63be86e8912b)) (q (w 0x225e340867f1041 0x225c42d868d1051 0x20a40c487ee912f 0xc5c10c489990b6) (w 0x6040a143118622 0x226e2918552862f 0x1cea44ec1070915 0x1df43b7489f8f0e)))) (q (q (q (w 0x63c0c087e68edf 0x228e3c386f09143 0x14da452c5930c99 0x162c41148a78c32) (w 0x1502454c7f31036 0x190416348ab8b16 0x22be1c484a6915b 0x19d2458c6510ce9)) (q (w 0x22d624b88b38c2a 0x19da45bc3510911 0x196c17348b98ca2 0x22f62c6864c9177) (w 0x1f2a45fc1b10431 0xaea460c7c5020e 0xa1410c48c38c4e 0x231e1a88490918b))) (q (q (w 0x147a464c2930671 0x41c42248cb88a2 0x184c29b48cd902e 0x23462da8670919f) (w 0x19aa353c6a70d91 0x1d743a046c98c5a 0x234e10883c90dee 0x192246ac6390c91)) (q (w 0xaa415d48d78c76 0x3a46dc10111b3 0xffc45a48dd8202 0x164c32543fd87fa) (w 0x237e149833287ff 0xb1a470c38b001d 0x1aac37c48e385fa 0x11ac24546f98422))))) (q (q (q (q (w 0x239e027820491cb 0x23a61b5887b092d 0xc54475c1d90585 0x23be30d853691db) (w 0x1b12478c65b0431 0x173c33d46c58f06 0x23d615282ba91e7 0x862365c6ab0d95)) (q (w 0x16ec33848f78452 0x23ee156800e91f3 0x17da47ec1d50585 0x133c3df48ff8b9e) (w 0x203c0c788069203 0x241629185369207 0x19c2288c5110cd9 0x13d425149078b3e))) (q (q (w 0x242e32a86789213 0x243631286330591 0x56a487c6170cf1 0x139428b491181ba) (w 0x245630e84809227 0x81a37bc6f70421 0x17b248bc57f03ba 0x23ec1644919881a)) (q (w 0x246e0ed863f071a 0xad248ec3e707a1 0xa24308491f8c2e 0x21ec24c49218b7a) (w 0x249632082c89247 0x249e2c88293040d 0x3a494c10911b9 0x24b6082892b81fe)))) (q (q (q (w 0xca2497c08d0279 0x2340a1493184da 0x24d61ab85449267 0x177c1e4889f0eed) (w 0x24de1838328913f 0x1a43c4493982e2 0x24f63c1869e9277 0x15042a282310b91)) (q (w 0x1c49e873c8b93 0xc142ef493d8792 0x25063c1873c927f 0x15024a1c2a50579) (w 0x17042a149458b82 0x25260d18536928f 0x14ca354c6ab0d51 0x252e23e86ab8c32))) (q (q (w 0x19724a6c5df0ced 0x19e2261c6350986 0x253e17e865d8c9e 0x8624a8c1a303e1) (w 0x117c24b49538556 0x255e328866292ab 0x14e24acc6590c69 0xd0440d495b8346)) (q (w 0x1ac1d5495d9046 0x4da4b0c42d12bf 0x10cc28549638236 0x259e1a0847c92cb) (w 0x8424b4c61508fd 0x1a7c35086f38de6 0x1a7c003496b800e 0x11fa350c6a10d3f)))))) (q (q (q (q (q (w 0x924199496d8c3a 0x25b415a496f849e 0x25ce03587c892e3 0x183a4bac3410751) (w 0x19409b49778832 0x25ee03583a892f3 0x25f640483411021 0x1a724bfc6f90f01)) (q (w 0x177c00387770f0e 0x260e1ee86629303 0x77c4c2c953058d 0x262615282b8930f) (w 0x18d24c5c06b03e9 0x8644c382ab05c2 0x3cc241498d83be 0x264621683aa931f))) (q (q (w 0x26224c7c98f0f89 0xfa41b24993837a 0x11fc30a8662932b 0x26663098532932f) (w 0x25424cdc73d0791 0x245415a499d84da 0x268607982b4933f 0x192a4d1c02f0575)) (q (w 0x191a4d2c55b0c6e 0x1a0432349a78cfa 0x26ae0bb87c69353 0x1e524d6c0f30f89) (w 0xafa4d7c42d0866 0x19c3c749b1853a 0x170c2a149b380d6 0x1a6c34c8006936b)))) (q (q (q (w 0x1a6e03581f28d33 0xb9a4b1c16b12c5 0xc044bf49b78556 0x19d433c82450bbe) (w 0x26ee31b86469373 0x26f627384df07a1 0xd8c2a249bf8912 0x270e019800e9383)) (q (w 0x198a4e2c06b026d 0x3bc09c49c78b42 0x272e0d181f29393 0x272a4e6c06b0f85) (w 0xab431a49cf80d6 0x47434f49d188de 0x1cf409b8783022e 0x1324283469f8792))) (q (q (w 0x274e13687d48e7b 0x4fa4eac07f018d 0x141c07389d782ca 0x5c428349d9911a) (w 0x1e1c378821093b7 0x25fe4bf85de8de3 0x1f2a4eec3f90be2 0x11ac25249df899e)) (q (w 0xb94171863493c3 0xb9612880b085c7 0x19d24f1c0910289 0x13d428c49e58bae) (w 0x27a630a848093cf 0x17e24f5c33b0921 0x11ac24649ed8b3e 0x27c6183867893df))))) (q (q (q (q (w 0x27ce15a861b0a69 0x12724fac2510165 0x18642a949f786e6 0x8a415c49f98936) (w 0x27ee116866b0c5a 0x19d24fec4310755 0x228c37249ff8b9e 0xc72451c1d30422)) (q (w 0x159a500c213042a 0x280e31b856f0a4e 0x2622502c4f30941 0x13bc25049a39346) (w 0x11cc2534a0788e2 0x198a505c6411413 0x283e2998a0d8c26 0x284603580650f29))) (q (q (w 0x15524aec95d0901 0x1e1c3924a138a46 0xa9c0e182b88e4b 0x13c1644a15842a) (w 0x28660cc82c0942f 0x234a50dc40d0bd5 0x155a50ec5d90bb6 0x149c2b14a1f8c32)) (q (w 0x288e2bd864a9443 0x50a512c24f03c9 0x285c5124a27808e 0x289625382c9058e) (w 0x17e2514c5cf0aa5 0x184c2a94a2b8b9e 0x1394223851e945b 0xce41468310945f)))) (q (q (q (w 0x13d428e4a31866a 0x1104279851c9467 0x28de1b5856a946b 0x14e251cc2fd10e5) (w 0x156c1644a3b8b42 0x7241644a3d894e 0x50c011813e947f 0x18dc2b7864a9483)) (q (w 0x29162ba864c9487 0x291e03484310759 0xcd419c828b0621 0xc4c14682189493) (w 0x292e19a8339061e 0x155a526c1df0589 0xc3c10c4a4f86d6 0x294e19d853694a3))) (q (q (w 0x19aa50cc0e71431 0x92c47b4a558b6a 0x295e024856691ef 0xaec16082a711ed) (w 0x18c415c4a598672 0x297619d83ac94b7 0x183a52fc3e50a3d 0x282530c58308a2)) (q (w 0x1aa40034a6387e2 0x15b431e85668d53 0x1a41d64a658a4e 0x29a60f182c894cf) (w 0xaf2535c3730ab1 0x93c1644a6d837e 0x864537c2a50596 0x2932538c6210cb6))))))) (q (q (q (q (q (q (w 0x18fc1654a738c7e 0x29de1c683be94eb 0x72453cc2fd0585 0xb1253ec67b14f7) (w 0x10c42fe4a7f85fa 0x2a0e29185569503 0x19444f84a8586e6 0x1e2413787ba950f)) (q (w 0x2a2e1ab81c29513 0x210a546c68d11ad 0x312547c79704de 0x432062c0470096) (w 0x1e22548c00d0012 0x138c2454a938862 0x2a5e2938546952b 0x1c9a54cc3150585))) (q (q (w 0x25061a683c91282 0xcd254dc6290a8d 0x23c43364a5994b2 0x20e41a08862953b) (w 0xac11781c2953f 0x27d602589f48057 0xb2a172c04b05c9 0x18e43224aa18c76)) (q (w 0x2a9631d86469547 0x245a553c6390c95 0x18ec163491780fa 0x2aae31b8a229553) (w 0x261a556c11b13ed 0x61452449878c7e 0x263631f898c9493 0x1a352c6a5000d)))) (q (q (q (w 0x1a8c003469d8d3a 0x1a8e3778210800f 0xa8a108c6f50421 0x1c1415146ef8e0e) (w 0xa8e38482a28deb 0xf22382c7390791 0x1cfc1e447078e76 0x1ce63a083c88e13)) (q (w 0x11a21e4c7430791 0x1d8c29244698e9e 0x1cfe3b385248e77 0x14923a0c7610a49) (w 0x1d7c29247438eca 0x1c563c287148a4b 0x1cba371c7850dc5 0x1e143ba472f8f0a))) (q (q (w 0x1a8e3c286a28e9f 0x11a2382c7850e09 0x1e1429244698f0a 0x1d4e3c387528a4b) (w 0x1a723afc7870ed5 0x1e1c37a469d8f0e 0x1c1e3c387068deb 0x1afa3a0c7870e81)) (q (w 0x1e0c36e46bf8f06 0x1b9e3c186e68dbb 0x1cca393c7830e4d 0x1e0c37747338f06) (w 0x1cee3c1873a8ddf 0x1ca23b0c77d0ef5 0x1df435b47298efa 0x1c063be87008d6f))))) (q (q (q (q (w 0x1a3a4c77d0e91 0x1df410840078efa 0x1c263be87088423 0x1aea358c75d0d61) (w 0x1d7436746bb8eba 0x1cae3ae872a8d9f 0x1d2a39ac75d0e69 0x1d743ac474b8eba)) (q (w 0x1a963ae86a48eb3 0x1c7a39cc75d0e71 0x1c84370471f8e42 0x1b4639086d08dc3) (w 0x1aca376c7210dd9 0x1c8438946b38e42 0x1b6639086d88e27 0x220a390c9870585))) (q (q (w 0x1904512475d879a 0x1d9630d82b48ec7 0x3a3b3c1a313e5 0x122c248846f06b2) (w 0xbc43ec476b89c6 0x160c1ab83c08eeb 0x18fc2b3477b88a2 0x284a3c1c1db0efb)) (q (w 0x19b23c2c5cf14fa 0x1e1e271848b0c56 0x71a14dc24b0535 0x15fc48b82050452) (w 0x16441df488383ba 0xf74469491788a2 0x261e29a85370442 0x27ce40483731025)))) (q (q (q (w 0x119c512c3750d41 0x204a557c499093a 0xca2558c8150b9e 0x6dc15e4ab384e2) (w 0x2ade0ec800e956b 0x110428b4ab9921a 0x9fc1458a509577 0x123a528c339066a)) (q (w 0x3141644abd8676 0x173433b40c58c82 0x18a4327856b157f 0xa9c01782b89583) (w 0x92c10c8a15942a 0x296419c833513f6 0x283650685348497 0x296623184611279))) (q (q (w 0x1432561c42d0759 0x66429b4ac58852 0x11f407386190582 0x8c42e34ac78906) (w 0x19b415c83ed1593 0xfb631086270cd6 0x19c4336822d11e1 0x72c0e6896a91e3)) (q (w 0x2b362e685f89597 0xaec01782310385 0x19c4336862d0572 0xa9c50a82ba959f) (w 0xa2c13f8218942b 0x2b4e17e833095a3 0x2b5620f84290791 0x2b5256bc6730c3d)))))) (q (q (q (q (q (w 0x195433a4ad98d52 0x17cc56ecad515b7 0x2b86316866e95bf 0x129a571c5a30bed) (w 0x195c37c4ae58c56 0x242c2f98ad50cee 0x1a8c38582fa95cf 0x49c00386c695d3)) (q (w 0x1ce43b885b295d7 0x2bbe230847e95db 0xb1a578c6570cf1 0x2bd61528af3862a) (w 0x4643544af78c82 0x2bee07880eb15f3 0xcd257ec4c708f9 0x131c2834aff82ca))) (q (q (w 0x2c0e0e981f09603 0x28fc0f84b058a5e 0x2c262628906960f 0x4ca297c52f0c3d) (w 0x1202585c0eb022a 0x14c0fb4b0d94b2 0x2c462668ac4961f 0x1b02589cad10661)) (q (w 0x13142834b15800e 0xfae1f580a0962f 0x2c1e4c48199160d 0x2c66382875109b1) (w 0x2c1e32082a5160d 0x139c45b4b1b8f9a 0x28a62918a28963b 0xeb258fc5310bf9)))) (q (q (q (w 0xc32590c06b0682 0x2c9638f8b238cae 0x5ac3e08af71355 0x2ca618a8330964f) (w 0x4da595c3090cf1 0x1f02596c0570232 0x5940b589ab1652 0x1be2597cb1b04b2)) (q (w 0x2b7c573867505b6 0x99c12f850b0be6 0x143256fcb2f1636 0x1c2c17b4ae7899e) (w 0x13ec25142f78d46 0x2cbe2d089569637 0x2cc611d823d0ced 0x2cce11d823d0cf5))) (q (q (w 0x7ca55fc64f157d 0x2cd602b8137007e 0x10dc59bc7070e8d 0x16c43af86fc9673) (w 0x2cee11083d904ee 0x2cf638287690b61 0x19aa59fc3410f91 0xbf418885bd0cba)) (q (w 0x1f543e08685066e 0x26ac0b5816504b2 0x2d0e1108b3c9683 0x148c5a2c5df0ce9) (w 0x83410e89870c26 0x1c1c37e877704ee 0x2d2635186fa968f 0x7429c4b4b84ee))))) (q (q (q (q (w 0x20a457b87ee969b 0x2b7c0bb816b1682 0x19ac55f860c95ef 0x18f41c484a0957f) (w 0x2d3e11085b09683 0x1cb25a8c38307a1 0x2d4e00e834b0d52 0x26c25aac01d0271)) (q (w 0x1bbc37949b18332 0x19044f04b5785ae 0x2bde57b850696b3 0x177c5adc5230c3d) (w 0x16b41a3894a96bb 0x16b41ea8a0e96bf 0x2d863958702941f 0x2d2a58acb1501f5))) (q (q (w 0x5d44398b3305a2 0x87c283817716c7 0x155a57bcadf15ee 0x8e45094b658082) (w 0x3c409c4b67847a 0x148c29a4b6980be 0x2d5602f8b5496d7 0xd2a5b2c03f16c9)) (q (w 0x148c2994b6d87aa 0x1a6e0e9869a96df 0x250a5a6c1a51699 0x10da5b8c13901ce) (w 0x2cf25b9c3c7078a 0x261c29a820d07be 0xf6c1ef853896eb 0x1d5c07584d896ef)))) (q (q (q (w 0x2de64cd87090d42 0x11a25bdc30d0ced 0x35623c84af01aa 0x19d45ab83f916b9) (w 0x34c3a780d50cf2 0x4dc09c86fb0cae 0x8740f782771696 0x2db206acb33055e)) (q (w 0x131c39286ed0d36 0x177c5a387770f02 0x184c5aa867507f2 0x2cd45b585350a72) (w 0xf5c5998b3b01aa 0x1945b840d58a16 0x19e43098b7488d3 0x72416682fd1216))) (q (q (w 0x1084234819903e6 0x2c9c28580d500ca 0x2bdc32082a51666 0x16f418840d595be) (w 0xafc316866c88d3 0x1c961ef8b428d37 0x1c1c18087771299 0x14d45b5861311a6)) (q (w 0x1be43b9478196ee 0x7bc5b8494d969e 0x242a59dc1770332 0x1c964a687250602) (w 0x2dac5a3c6131371 0x14d2392c7250a6a 0x19d41808613129a 0xf5c39283f90cf6)))))))) (q (q (q (q (q (q (q (w 0x2bdc56f850b1676 0x354132825b02ee 0x1c961808af081ab 0x15824a6c3df0a65) (w 0x148c5b24af18712 0x2d3e235848e9677 0x2d8a5aec59f0cd1 0x10845a24b63843a)) (q (w 0x1c0404c8277017a 0x1af4360874f0d6e 0x2c5407d803d1676 0x2d8c09b813901a6) (w 0x133c10e81ef034a 0xf63288b3109a2 0x1a9c093830910e5 0x74c37286eb0de2))) (q (q (w 0x2d3429b82210a46 0x4e40698b1516aa 0x194459881f3026e 0xfe433a40bd966a) (w 0x19405e46b78a16 0x1adc38286fb04ee 0x133c157803d164e 0x87c59884c909a2)) (q (w 0x1c1435e403d8ca2 0x4dc09c80d301f6 0x1e0205ec1ef034a 0x5dc35b80bd0cc2) (w 0x134426782af007a 0x194410f8b310992 0x2f6296861e807b 0x3520f7c41b0755)))) (q (q (q (w 0x1f4456f8af7007a 0x3562de81c2807b 0x11fa296c01b03e5 0x7da360c0eb01b2) (w 0x22ba37dc1a500be 0xc14194470188d6 0x1e0632082ca8e9f 0xb3201ec03d160d)) (q (w 0xbf433c4adf83c6 0x2c1e0cc853895ef 0x177a052c0a50175 0xa3c30640bb8ef2) (w 0x2cd61688678964f 0x19da5a2c3030651 0x17345934b4d8cae 0xf541ec8876964f))) (q (q (w 0x2cb4585893c90ef 0x16ba5aacb691602 0x25aa5b1c7390ee2 0x2db65b48b2d1616) (w 0x1bda5b8c2f312d5 0x158a5bac25b04ca 0x1f325bec5e303be 0xc4c199403d807a)) (q (w 0x2e0618a833296ff 0x129a5c1c6410949 0x234a5c2c6410716 0x118423e4b878e4a) (w 0x2e2e18c82189713 0x177a5c6c3450751 0x19641e84b8f8efe 0xa5c0c283369723))))) (q (q (q (q (w 0x2d062358b409727 0xefa5cac36b0945 0x2e662bb8b978712 0x2e6e21e844907a1) (w 0x122c24683e706cd 0x2e7e0058101173b 0x19aa5d0c3cf09d5 0x2da43504ba38cb6)) (q (w 0x1232596cb2d1616 0x142a48ec48b123a 0x118457e4ba58836 0x1334212850c95fb) (w 0x24c649887d4974f 0x14325d4c42d0a15 0xa0410c442b8856 0x18bc2b34bab851a))) (q (q (w 0x10b45734bad8956 0x142c21687d495cf 0x252a5d8c7c9175f 0x1f024a5c4cf0b42) (w 0x11ac4484bb382d6 0x2ede1aa83c0976b 0x128a5dcc6530cc5 0x9c1db4bbb8712)) (q (w 0xda41db4bbd877e 0x2f06183867a977f 0x4042464bc38b9e 0xd5422583b8978b) (w 0x194444043558106 0x284c0f485f88897 0x173c45841e98a6a 0x2f26239800e978f)))) (q (q (q (w 0xafa526c31b1499 0x35415c4bcb890e 0x1884313866b1346 0x148c2e781e881ab) (w 0x9861308b4483d3 0xdf25a2c3e906cd 0x1cac3b84bcd8086 0x154a5e7c5af069a)) (q (w 0x142c5e8c3f907ee 0x1d4040800e97a7 0x6ae11281aa8103 0x2f561a480f10905) (w 0x13845ebc4db07a1 0x1c363812297b3 0x1634345864c97b7 0x2f7e217850a97bb))) (q (q (w 0x840504be182ea 0xb0a010c0cb019a 0x10ec28e4be38392 0x2c25f3c4f717cb) (w 0x57e0af815d04aa 0x28212ac67f0c91 0x334115802907de 0x102c1cd43ef818e)) (q (w 0x2fae2d085f897d3 0x3f45f6c07b001d 0x5125f7c13f0286 0x14425f8c0870206) (w 0x138c24845118a1e 0x2fd62da866897e7 0x50c088800d0129 0x2b1a5fbca41027e)))))) (q (q (q (q (q (w 0x18fc5344ac78682 0x2fe6024839894d3 0x2fee25284a709e6 0x50252bc04714ad) (w 0x292a5fec2c9008e 0x1fc0a24bff8d0a 0x300e34086489803 0x129a602c67d0c91)) (q (w 0x161c3254c07921a 0x302e219850c9813 0x50a606c40b0731 0x154a607c07302fe) (w 0x3a608c5d106de 0x1cc0a14c1381fa 0x35606a83ec982b 0xd32545c3591515))) (q (q (w 0x234a60bc6990e46 0x19e41fd85d70cae 0x58260cc4970cf6 0xa2c19840b18162) (w 0x287e50f886c9837 0x21cc17e82c30392 0x6f42a14c1d86e6 0x5c428545b98b72)) (q (w 0x30862938542983f 0x1242611c46b094d 0x1a0446a4a8b9516 0x309e2ea8674984b) (w 0x30a608b811d0d51 0x30ae4cd83c9155e 0xdb41fec3fd0801 0x1b744cd44018baa)))) (q (q (q (w 0x30be2358488985b 0x148c618c3410a6d 0x2c4e0c28b129867 0x23da61ac3570911) (w 0x46c43a4c37861e 0xb0c12481e49873 0x30de61b89889877 0x184261ec4e30ce1)) (q (w 0x19c4fe4c3f88a2 0x31060c88a5093fb 0x18d2621c4510a39 0xc42454c458a4e) (w 0x149c1cc4c478912 0xaec15489c29893 0x5bc4b24c4b8582 0x313e2288516989b))) (q (q (w 0xb022b0c3850ac1 0x5b449b4c518372 0x52e0c0814a98a7 0x70262ac63d094d) (w 0x2440a04c578462 0x22be31e88ae98b3 0x123262dc53f091d 0x2ef45df4c5d86ae)) (q (w 0x30fc22885bb177f 0x129420584a698bf 0x318e0c7813e98c3 0x24ba632c1770a0d) (w 0x22c09d4c6782fe 0x15ec4dd4c6982fe 0x122c1f3848c98d7 0x31be135832898db))))) (q (q (q (q (w 0x2782638c3910945 0x10442f54c738c72 0x31de1f4866898eb 0x31e62da85bb06cd) (w 0x12aa63dc46b1639 0xc4419843918722 0x31fe0b2850698fb 0x5ac2834c81898a)) (q (w 0x32161c683bc9907 0x184252fca5f0ce1 0xd5c2484c878526 0x2e8a645c1071913) (w 0x13cc6384ba38b6a 0x323e2378c5c991b 0x19b2648c4f70a31 0x18ac3344c938d0e))) (q (q (w 0xf841f28489192b 0x326604383b8992f 0x326e31e83890ad1 0x192a64ec18f0a39) (w 0x9b42fd4c9f8afa 0x328e23988ae9943 0x10f42c18357076d 0x6642a44ca58706)) (q (w 0x32a62f28608994f 0x128c03d84050771 0x30be1ab8c2e9957 0x1502656c4710949) (w 0x315c2a04caf8c5e 0xf0262bc62f0a8a 0x3fc6474cb188a2 0x32d603d81429967)))) (q (q (q (w 0x19bc65bc59f0bf9 0x32ee34188d09973 0xb0a65ec6410599 0x7242ab4cbf95ee) (w 0x330e158861e9983 0x1222662c4b509f9 0x76c1644cc789c6 0x9c01881409993)) (q (w 0x11c0248c06804f 0xf3427e4ccb8c82 0x333e31d864a999b 0x269a668c10711e9) (w 0x18ec6044cd38aea 0x335e262866e99ab 0x33660dc80fd0579 0xee266dc0910285))) (q (q (w 0xfa41b44cdd8106 0x2f2266fc3b7177a 0x18f425184a5072a 0x6e415382b89793) (w 0x231613c88c499c3 0xe6a671c63f0589 0xedc1e0840d0092 0xc4243836899cb)) (q (w 0x1c0631e8700890f 0x154c2ab8243039d 0x33a6293878299cf 0x142a675c70f05f1) (w 0x33be1d58ced825e 0x33c607680f50d51 0x33ce0d182f10b65 0xf4267ac2df029d))))))) (q (q (q (q (q (q (w 0xb0a67bc43b088e 0x33d40ae4cf985ca 0x10bc0b7850a99f7 0x33fe08d849899fb) (w 0x22da674c57319d1 0xfdc1bf4d0189c2 0x341618389229a07 0x2ad24b1c06b12c5)) (q (w 0x46c6824ab58212 0x294e529848e9a0f 0x14d2510c1df1441 0x22cc24c4d098b3e) (w 0x10dc3a5877e9a17 0xf5c33a86b70bbe 0x34360bb850b0a0e 0x50a687c0650271))) (q (q (w 0x171c3354d119996 0x11ac62e4d1389ca 0x345e359806e9a2b 0xe9a578c52715e1) (w 0x133c4464d1987ba 0x31f60c08c7c9a37 0x123a68ec0790275 0x6cc1044d1f86ae)) (q (w 0x18dc2ba864a9a43 0x349615582c49a47 0xbe41a687290e1d 0x27ae07389ea8e1f) (w 0x187a693c4050a3d 0xf5c26c4d298caa 0xfdc30a84969a57 0x18fc5104d2d8d6e)))) (q (q (q (w 0x34be20c850a9443 0x182430884070bd9 0x16ec22686109a63 0x297e2728a5e9a67) (w 0xb0a69ac46b1529 0x121a69bc143065e 0x18fc526448787ce 0x325e1f18c96949b)) (q (w 0x1d7269cc6411845 0x134c5af475d89be 0x301e3208c0696bf 0x220a130c16d04c1) (w 0x1a1c62048838012 0x33ce1118cf29a77 0x28f2560c6211581 0xf2c5d04a3d8c7e))) (q (q (w 0x317e3418c5e9743 0x43e087800b0225 0x44e2b286230ad1 0x2e7a2b2c2a919b1) (w 0x1f4441456988de 0x283e1eb8a0e9107 0x100243bc4d310ed 0x6c44c44401883a)) (q (w 0x131c26683c8973f 0x2526291894899b3 0x19c434d862b18b5 0x24ec3d74c5b8cda) (w 0x2c244ad493b9422 0x1bca584c9671423 0x1cfc30f4d3d85a2 0x35060d482b49a7f))))) (q (q (q (q (w 0x350e0e6805703e5 0x19c26a2c5290c69 0x17344bb43e987d2 0x351e229851e92ef) (w 0xdcc23381170935 0x352e2c78aa49a93 0x19d435285d70ded 0xad430b82a1053e)) (q (w 0xd9a6a6c5a50a62 0x3a6a7c0330a7a 0xdcc2a94d5180f2 0x19c26aac5231aa7) (w 0xe40e74d578b7a 0x4dc0698b529ab3 0x45c24c4d5b8272 0x3400481109abb))) (q (q (w 0x35861bc893c9abf 0x358e43a8497022e 0x186419f85a30a65 0x134c4c1847c9acb) (w 0x11f400e8b709acf 0x1af407b4b7188fe 0x8740d740f78d32 0x30060818c00843b)) (q (w 0xaea6b4c0fd027d 0x63c0a24d6b820e 0x2ad61528ab49adb 0x12626b7c8730fb1) (w 0x41c46c4d718c32 0x41c03c814091b3 0x236655a88d9001e 0x1e2a6b9c1070581)))) (q (q (q (w 0x20d20b7c7c102de 0x146a6bac433085e 0x90c2fd4d279a4e 0x18546134d778472) (w 0x35ee07987669af3 0x17dc2fd822115d9 0x35fe02484a29afb 0x360600584f51791)) (q (w 0x14d41ee85a511a5 0xe245034d838a6e 0xd6466e4a078c7a 0x361608d8d0a99bb) (w 0x361e354873706fd 0x110e227844307a1 0x113e28583d70a0d 0x234a6c4c639134d))) (q (q (w 0x18e46024d8b8836 0x363e0d38a1c9b1b 0x364669587090ead 0x2602578c57115e1) (w 0x21b424b83fb06ea 0x364e09084989303 0x149c0ed85730ac5 0x212c0d187f89b2b)) (q (w 0x366604581fe9b2f 0x8bc30584150191 0x75410c4d9b8b7a 0x18b432d82c91b3b) (w 0x8a43054d9f8c42 0x1a643564da18462 0x1b9c0e746ad80e2 0x10b42fd4da38de6)))))) (q (q (q (q (q (w 0x106c1b683a69b4b 0x36a62398b829b4f 0xfa26d5c5b50c21 0x196427443e987ce) (w 0xad26d6c66b0ce2 0x941004daf8346 0x18b43344db1840e 0x1eec54987ae9b67)) (q (w 0x36d60b387c09527 0x158a6dbc0f30f95 0x36e631886270afe 0x38e07184c1029d) (w 0xb1a260cd7f0279 0x13526bfc6330c4a 0x125a6ddc7050ea2 0x33c439f4dbd86da))) (q (q (w 0x4ca6dfc37306ea 0x370e0b48dc18236 0x29b207bc0d301ed 0xcf449e4dc58206) (w 0x332631f8cc89b8f 0x1242602c63b1809 0xee26e4c359020a 0x372e1ac84910046)) (q (w 0x36526e6c1a312e1 0x1241cb4d958c7e 0x266c399837e9b9f 0x374e0ba850c9ba3) (w 0x4d26eac167026d 0x18e46044dd781e6 0x376e2d488d29bb3 0x35b26eec0e916a5)))) (q (q (q (w 0x64428f4ddf820a 0x29760358a5c9bc3 0x14326f1c4670c3d 0x3fc0a04de5898a) (w 0x37a60b489369bcf 0x311a6f5c46b198d 0x37be2718ded88d6 0x14d26f8c90d0949)) (q (w 0x1be26f9c223044e 0x21b26fac2e905de 0xa845654df790f6 0xd044a44df9853e) (w 0x287e1b98a1e9bf7 0x1bca6fec1770651 0x132c3314dff8dba 0x29e443d4e018ca6))) (q (q (w 0x380e31382b894f3 0x4f2702c06b03ed 0x129a703c4a717f2 0x13c1cc4e09809e) (w 0xd0422f84809c17 0x383e1a48d629c1b 0x339c708c6a50dd5 0x38562648a1c9c27)) (q (w 0x141270bc3731451 0x168c4694e19885a 0x29045e44e1b8b4a 0x117423f4bc98306) (w 0x37760798ddc9c3b 0x120270fc04d0731 0x133c5634e218682 0x38960778d409c47))))) (q (q (q (q (w 0x6ae29b81ab0a65 0x19d2713c0e91279 0x3bc1a54e298bb2 0xd042658b889c57) (w 0x38b623284969713 0x15440f94e2f86e6 0x67c13281f69c63 0x2cde59b84389c67)) (q (w 0x38d60d283490a6d 0x38de0e6837b1505 0x10941d683db0a19 0x38ee00d85369c73) (w 0x125a71ec3011699 0xeb271fc3f71af2 0x8fc0fa4e4180d6 0x39162eb86f29c87))) (q (q (w 0x391e2fd82210bed 0x3926384875709ad 0x169c33183d70bed 0xc1418086f69c97) (w 0x393e22f8d669c9b 0x4f2728c4311aed 0xfec1e44e5380e6 0x96c2278d8a9cab)) (q (w 0x5c460f890b04ca 0x155272bc3071272 0x173c4ff8e598c26 0x39761fc88d29cb7) (w 0x397e351870b05f1 0x1552215c4d10855 0x502730c23f048a 0x89c2fe4e63820a)))) (q (q (q (w 0x229e1a088a69ccb 0x1a82733c04d02b9 0xfec2fd4e6981ea 0x1cc4681837f1cd7) (w 0x125c08b811d0d3a 0x4d2736c45f10ea 0x7d2737c057023a 0x39c61bf803b0086)) (q (w 0xf243988c290936 0x5cc5594e738e0e 0x152c37d8e6c9ceb 0x10407b4e7784da) (w 0x117c43a84971cf3 0x4c0d281f69cf7 0xabc1368e771cf6 0x187c2eb8b049cef))) (q (q (w 0x1bb406b865515b6 0x1cc439b869d0e0e 0x39aa582c0411ce2 0x39ae24b8b051c7e) (w 0xd2423f83db10ea 0x39ee136845f0902 0x39ea73ec01f03ed 0x1f0c3e8854b1cee)) (q (w 0x1bda73bc7d5073a 0x1a9411f82d10446 0x47419481f503ee 0x126a73dc12b025a) (w 0x39fe61486a906f6 0xd343958e4d0cf5 0x3a0e16982a29d03 0x11f216ec2dd0965))))))))) (q (q (q (q (q (q (q (q (w 0x1bda4a6c347129a 0x96c13286a50e4a 0x12c430f4e859c6e 0x1d6c74184d71d0f) (w 0x21d2744ce7f0d4a 0xabc7448e8b822e 0x12041a4847f07b6 0x3a2671b852308be)) (q (w 0x2872746c45f1ac5 0x3a3e50981f1033e 0x3a2471b84cb1d19 0x12041a4847f07b6) (w 0xfec4584e3788be 0x3a12748c4971d13 0x117c24083491d16 0x38de71b87d29d0b))) (q (q (w 0x39c4745c3c709ad 0x3a4e11f81f09ce3 0x39c639b875b1ce1 0x25547388c2910e9) (w 0x117c23f848107b6 0x132c7488e729ce3 0xd0423f83db1ce2 0x152c22f84810692)) (q (w 0x135c1e3837e9ce3 0x47461487370eb6 0xdac1de8053026a 0x11fc1ed833b12aa) (w 0x117c24083490682 0x4e24aac5770a96 0xb5c30f4e73864e 0x1a9417586f69d2b)))) (q (q (q (w 0xef41b5849b022e 0x2554739805300ae 0x12041a4833b0aee 0x39dc12d826508be) (w 0x25562958e371ce2 0x255422f8b3f0901 0x184c2918d0c92ab 0xb4417d820b1be6)) (q (w 0x340c24b42fb9bfa 0xbec742850b167f 0x19423f84cf0682 0x1c4461487370272) (w 0x4cc08e81170d4a 0x117c240834902ee 0x39b44378cd885f7 0x4cc61482fb04da))) (q (q (w 0xd241a0847f02ee 0xabc4aa845f0902 0x1c945ba42fb8f86 0x255608e86a51cf6) (w 0xbec07580f110ea 0xfdc263899a85f7 0x142c24b844f0a0e 0x4743508d0d88be)) (q (w 0xbec3e14e3782ee 0x12c4741861e85f7 0x21d408b82af08fe 0x187a736c45f0a46) (w 0x11ec25885371362 0xb7415149b181ce 0xabc4d88d290c2e 0x1a947468e6d08be))))) (q (q (q (q (w 0x117c2918e35129a 0xb7643a811d022e 0xc340978b331c85 0x19d433d850b0cae) (w 0xa8a4d8c65f09ae 0x18fc57a42d785ae 0x46c17d89b095eb 0x30a43ad847f07b6)) (q (w 0xfdc1e3869d0e2e 0xd041a48d8707f6 0x21d408b811d0902 0x39b622f849705ba) (w 0x219c4148af50fdd 0xfec73688b115eb 0x12041a083491b0e 0x45c22f849705f6))) (q (q (w 0xb7443a811b023a 0x7dc11c81d285f7 0xfec4d84e6d83e6 0x1b9450c8e6c9363) (w 0x4b408b80f10d3a 0x21d408e82dd05f6 0x2624017810c85bb 0x15c09a42fb91ea)) (q (w 0x7ca738cc290d52 0xb743e14e738086 0x39de3438ace85bb 0x39ee32f8adb1c91) (w 0x336433a8b250cf5 0x72c2a88e7b1d07 0x305c00b801f03e6 0x47408b837306f2)))) (q (q (q (w 0x11fc24083db092e 0x39ee43a811b08be 0x187c0d7820d0545 0x1b9436f84b11cda) (w 0x1cfc035836d1856 0x30a460b869d0d4a 0xf6c24b811d022e 0x15c40e48566841b)) (q (w 0x5c00f881b03e6 0x18fc293820d0686 0x117c24b836b104a 0x120473d8e859046) (w 0xabc43a845f08fe 0x3a3632786749cf7 0x1a0c6d54e978cde 0x22c44144dab8b06))) (q (q (w 0x7c0f985511cf6 0x3a141b98c17002e 0x21d408e8117055e 0x11fc24083db092e) (w 0xc9433d4e7b88be 0x7cc0fb85511d0b 0x305c00b801f16d2 0x7da74cc3db06e6)) (q (w 0x5c00f8b69064e 0x120473d8e99041a 0x117c24b82af08fe 0x39ee43a811d022e) (w 0x6bc0fa820b03a5 0x255274cce6d043a 0x3c43e38955822e 0x39ee43a82dd1cf6)))))) (q (q (q (q (q (w 0x2ca419c86870fcd 0x96418f8e831d37 0x7dc0b281cb0aa2 0x5c00f8b6903e6) (w 0x45c1b98379182e 0x125c43a811b023a 0x117c23f848107b6 0x340c1e389b09d07)) (q (w 0x1d4c39a871906fe 0x39b437286eb0dce 0x8341a18017003e 0x46c08e82af1d06) (w 0xf6c18f849710ea 0x1c6622f847f0902 0x45c1068373182d 0x8361ed8497023a))) (q (q (w 0x1fba4d8c8b10fb1 0x1bb47364e839532 0x26c42a883fb0792 0x7cc0e48e830996) (w 0x1c641068017003e 0xabc23f848107b6 0x125c43a811b023a 0x39c47a471988be)) (q (w 0xb7473d87191363 0x1c660df800e85bb 0x1a9437286df1d31 0x8740fa4e7b8d3a) (w 0x88c0fb421d83e6 0xb7616e87c29d07 0x3a7600b83a1182d 0xbe274fc9ff1b0d)))) (q (q (q (w 0x3a86403829f1be6 0x2b6c751c55112a1 0x3a843928b750546 0x12c46c385230c3e) (w 0x1a9438884d7078e 0x3a9674483c89d43 0xd047508ea78996 0x11fc24083db023a)) (q (w 0x117c24b8e710eb6 0x19e2750c875022e 0x1f1c26b84b11c9a 0x3aa426583c89d53) (w 0xdcc1b68e6d0336 0x3a841068e9d182e 0x1a74352875b0dca 0x21d408e81171ce2))) (q (q (w 0x11fc24083db092e 0x87c72f4e7188be 0x3aa64d08ea1853e 0x154433d4eab900e) (w 0x8e41938eaa9d5b 0xb0c30b8af69d57 0x21ca757c8071342 0x7247558eaf064a)) (q (w 0x7c5b481f303ee 0x117c2408e71002e 0x3c44aa88069ce3 0xb7443a8e7101e6) (w 0x89c14f82f892ab 0x1f146bd81a31342 0x45c3528711063e 0x2fa6bdc875023a))))) (q (q (q (q (w 0x1bdc12e81f50482 0x5f4258861f053e 0x39b40cd84d70132 0x4e41b9839f0e86) (w 0x35ec1068e9d182e 0x1d6c352831f0236 0x1a7437286d51852 0x125c08b86990d6a)) (q (w 0x12041ed8875023a 0x3a9204cc45f08fe 0x120404c84cb07b6 0x125c43a8c2908fe) (w 0x914186409988be 0x2664d68098817f 0x83618f8ea90f89 0x22c4120c5511cd9))) (q (q (w 0x125c75386ed04bb 0x234a35ac1f308be 0x234a6bdc8b107f6 0x1ad41064e7186f2) (w 0x7c0f981f70472 0x17c23f848107b6 0x4744aa809901e2 0x26616e845f10ea)) (q (w 0x902106c6a50545 0x7cc1e48d7d0dda 0xfdc6768e6c8483 0x1a7466c86e51ac6) (w 0x45c1a481a31852 0x120424b8875023a 0x3cc23f84cd098e 0xdb41e442a388be)))) (q (q (q (w 0x47408b8c29182e 0x87c11c8e5e8d6b 0x26840f981f7053e 0x4e40bb86b5003e) (w 0x133426782a31d3a 0x3cc23f8481098e 0x125c08b811d0f8a 0xb7404c845f10ea)) (q (w 0x19ec2588e548133 0x1a94151ce4d0cf2 0xd241778c2905bb 0x1ad608e811707b6) (w 0x35ea04cc0990f85 0x25564588873048a 0x177a676c4cb05ea 0x1cd43bf8b751cd6))) (q (q (w 0x35c30f852306fe 0x2b6c4f8830517b6 0x125c02087250cf2 0x117c25887c7078e) (w 0xd241ed88750132 0x32d40074d7b8682 0x1f7c0c18bf11afb 0x19ea72ac0d1023e)) (q (w 0x18fc1658ea585fa 0x125c1bc882507f6 0x395435483c908be 0x125c02088211036) (w 0x39561a0834908be 0x20cc0c18a411af9 0xa94163863f0fd6 0x74c0cf81f09afb))))))) (q (q (q (q (q (q (w 0x1c9437582a316ea 0x3a9e34188ca8547 0x35f2735c26d1cd5 0x29d442a4d7d8682) (w 0xc1c5ed80d11afa 0xfec1bc867b05fa 0xf6c04c8e551c92 0x21d422f84970082)) (q (w 0x2d6c1bf4d7d8692 0x266c354873301ae 0x22c432883fb0792 0x60c7534b5b8082) (w 0xc1c73587dd102a 0x39241fd83790cf6 0x203c4be88071032 0x35ec3d28b5b1afa))) (q (q (w 0x11fc1ed84c50132 0xd242958875092e 0x35ee22f84810682 0x35f62bb8451076d) (w 0x1efa72ac1e31825 0x14ac3d587b51cee 0x2fbe5f88bee9cd7 0x2fc60c78e77153e)) (q (w 0x18fc16489a31ca9 0x3aa615288f51cab 0x215c3c28eab90aa 0x2fc442d8acf0d0a) (w 0x173c5824bf18a56 0x125c43a85fb07f6 0x9bc1a0834908be 0x147c20c84530f22)))) (q (q (q (w 0x240c7538687102a 0x2fc4407897d1032 0xc7c29580991cd6 0x240c2658b5a9207) (w 0x131424b88751af6 0xd041a4847f07b6 0x187a481c45f0902 0x12c456d837f0a9a)) (q (w 0x2d6e26b8b05878e 0x1c8c393872f0eaa 0xf6c60b834d01ae 0x1cfa393c4970082) (w 0x72430f821d0dc2 0x17345ed856b01ae 0x2fc62588adb13e2 0x266c36d86e71d31))) (q (q (w 0x18fc5f88d7b8e0a 0xe841b987b90a4e 0xdac1ed872706da 0x117c3db84970082) (w 0x160c3084bf190ea 0x114c6d54e6b8b6a 0x9ac13687890f76 0x7c3d781f704b2)) (q (w 0x1efc5f88343002e 0x2552135c7b70f6a 0x1c9413584cb05e6 0x9ae22f849707b6) (w 0x35ea5f8c6ed1d31 0x36ae1b683a106e6 0x117c23f826b0901 0x19e417e82ca84d7))))) (q (q (q (q (w 0x3a9e64986210c9e 0x25041d083731d31 0x3abe1e486ed0dc2 0x5c00f8e311ba1) (w 0x22c41fd8eaf0686 0x3a9c3df8eb18996 0x125c02083db098a 0x1eb43d5887508be)) (q (w 0x11fc24087b504d6 0x1b6c5f8426b88be 0x187c5f8c5250e7e 0x1c9c06b83a106e6) (w 0x125c02089f117b6 0x12c46d587269d4f 0x125c02083db1d4e 0x1c9e22f88750f8e))) (q (q (w 0xbf431f8ead1049 0x72415282c30592 0x36ae22f8497100e 0x1bbc0e98b051ce1) (w 0x1cd437886e50de6 0x36ac392826516ea 0x7c0fb81f30472 0x1c9c0018343002e)) (q (w 0x117c24b804107b6 0x1041ed8eb110ea 0x1c9e43a845f092e 0x2fc430f84b11af5) (w 0x24f25f8ce7b01ae 0x12026bdc34306da 0x240c22f847f0e4e 0x153c10e47278132)))) (q (q (q (w 0x12c4396861f0dc2 0x305c4a0834d01ae 0x21aa10ec04107b6 0x63c19c86870d1e) (w 0x215c34288d08a9f 0x153e2a7885310b6 0x7dc120826f0869 0x2b6c38287450a9e)) (q (w 0x7dc0f982590aa2 0xf6c262821d003e 0xde41b988750082 0x2b6a10ec45f092e) (w 0x35c258861f0a9a 0x87400b8e9d1282 0x1041ed837306f2 0x87643a845f092e))) (q (q (w 0x1cb437186e11d31 0x17da120c34d0e46 0xfec2a782670b66 0x1d7c39a837f1a06) (w 0x39b412c86e50dd6 0x153e120801f03ee 0x153c1a1836d17e1 0x1041ed84c508be)) (q (w 0x2bd46498eaa8a9f 0xc5c3ee46e3863e 0x149430f864f0dc6 0xd3406b811f0e46) (w 0x14c00b83a11d3a 0xf6c262821d0a9e 0x21d422f84970082 0x153e3438338843b)))))) (q (q (q (q (q (w 0xd0c00f8e3106fd 0xfec4cd8eaf0e66 0x117c24b80411162 0x87426583db10ea) (w 0xe8474489408dc7 0x87426586e3002e 0xf6c04c826b0e4e 0x117c24b847f0902)) (q (w 0x1aa416e421d9206 0xb7604c87a484d7 0xfdc1fd8e850a15 0x1b8e392825b11a6) (w 0x1c9e1bc81cb11a5 0xfec33d83051145 0x1b8c0fa87271ba2 0x1043e387251c66))) (q (q (w 0x131c43a845f092e 0x1b8e13286e28e8b 0x148c7478df30e4d 0x1ac4151475f898e) (w 0x5e4182806f0d66 0xfdc1fd850b0cf6 0x1c94371875f1ba2 0x117c24b80410f8e)) (q (w 0xf6c3a284c710ea 0x1be04c83410692 0x250436580030245 0xe845f842a399b2) (w 0x117c436834306da 0xa8a359c04107b6 0x1cb2151c4c707b6 0x9061a682411a2e)))) (q (q (q (w 0x9043a2c0171cf9 0x21bc1fb850b02f2 0x10437189390546 0x125c1ed84c70d66) (w 0x1bc3e3887508be 0x67c4c3406f8132 0x15442ed8a1d1d1e 0x72c18646e38a46)) (q (w 0x195c3718a130cf6 0x148c06b811f0c3e 0x33646e8871f0d52 0x1b8e263804108be) (w 0xbf43afca750fa5 0x1b8c43783fb0cf6 0x1f1418f845f092e 0xf6c1a4834110ea))) (q (q (w 0x8dc14c46e380de 0xcc41868685045a 0xbf416d8e97066a 0x19ec33a80b502ca) (w 0x1c541208af50a16 0x1c8c43783f707f6 0x305c1a68941023e 0x2d624b831f0082)) (q (w 0x19ec1fd85511ba1 0x7cc0e482c305fa 0x10405a8017003e 0x1b8c35987c5092e) (w 0x125c43a809900de 0x131c1ed84c508be 0x11fc240821d099e 0x29ec479406f88be))))) (q (q (q (q (w 0x78c2b340b59cb6 0x19b44a78334843b 0x193c57b82c6845b 0xc4c10c42418c42) (w 0x1ace16382db861e 0x19c434d859f160d 0x14b6009852c8d37 0x1b8e009801b03ed)) (q (w 0x48c73683071d59 0x2dd437986a70dce 0x1b8c0f9825b04ca 0x10406980130036) (w 0x2643e3872501ee 0x117c24b804100de 0x1b94736490390ea 0xabc4d8806e929f))) (q (q (w 0xfdc1fd85f680df 0x125c00e8e7894f7 0x2c1e22f887508fa 0xad40fb8321121d) (w 0x1bca5f8c017003e 0xacc17781f10486 0x2f6c5ba83070cf6 0x3d407686a10d4a)) (q (w 0xf6c5f8826a9a2f 0x2caa135c48105de 0x2ccc3794b2b8cae 0x19541e44bf1843e) (w 0x36ae33d867907f6 0x7dc30d8df31d39 0xc2c379819b056a 0xf6c5958bf11b56)))) (q (q (q (w 0x1aa4350847f0902 0x21d422f84970082 0x117c24b804117b6 0x2b6c4a04bf190ea) (w 0x38c61b983790b9e 0x1c8418dc31b1715 0x149c2a385c31717 0x32ec4138e31104a)) (q (w 0x39c619d87df1046 0x96c19086f91b55 0x19541fd8e489cf3 0x7d273dc6790cf6) (w 0xd341d0837303a6 0x3934379872b0dce 0x39e673c8e7b060a 0x66c7388e7d8e4a))) (q (q (w 0x47c15a81990346 0x125c0208bf10542 0xf6c262865f10ea 0x39c622f847f0902) (w 0xa8415a81a31cf1 0x208439282ef04d6 0x21d424b80411ce2 0x11fc24083db0cbe)) (q (w 0x27fc7364e7188be 0x32ec37988270dce 0x185c14f821f0472 0x7dc0f988211046) (w 0xd2400b826b056a 0x131473880030342 0x125c020847f0902 0xbe2738c87508be)))))))) (q (q (q (q (q (q (q (w 0x1c9468b4e798e1a 0x117c24b80410f8e 0x34a2738ce7110ea 0xd0419e8d7b1b7e) (w 0x240a6dfc0ed08be 0xeda481c0991ce2 0x1f12738c4510b06 0x89c2d8406f80de)) (q (w 0x292c42f4e858ece 0x188431686b29d1f 0x63c74785c30cda 0xcd2747c6870ce2) (w 0x1cec69e4e99862a 0x193c30f89e50cf2 0x66c7478e310cda 0x2fc415082b50346))) (q (q (w 0xf6c2628687092e 0x34f622f847f0902 0x3a3c37289ff03a5 0xa7c10f82390de2) (w 0xad40fb81f30c2e 0x34f40d08349002e 0x120443a84970082 0x34f622f847f098a)) (q (w 0xde42a88adb0791 0x35b40298e6d03e6 0x284423e4d6d868e 0x1a1c22f81a31ada) (w 0x3a9e5ff885e9adb 0x3a9c3e48e710fa9 0x361c47f8e71831e 0xd341e183d507ba)))) (q (q (q (w 0x3d41b5833b1b7e 0x3a9e678872d01da 0xc2c755c5d70cf5 0x13147478b2b0de6) (w 0x66c1588ea708fa 0x1a743728d6d0d42 0x39c67880ed01ea 0x21d422f84970082)) (q (w 0xe841b98e6c8563 0x39c41e18e9e9d5b 0x3a9c30b8ead069a 0x35b4396836b0676) (w 0x3b407a869d0dca 0x125c02080e719e2 0x135a74fc87508be 0x15445158adb07be))) (q (q (w 0x82c13381f103a6 0x13147478b2b1cf2 0x35b41588e9f08fa 0x39c18f865f17b6) (w 0x1b94678875b0d42 0x125c02080f50d3a 0x34f4076887508be 0x2c261a08b088563)) (q (w 0x240c04c82b105b9 0xa845f842b180de 0x12040d18349056a 0xac43e742dd88be) (w 0x10473e88288563 0x12041ed8875092e 0x2552481c45f08fe 0x240c4aac4cb05da))))) (q (q (q (q (w 0x125c0d081a30336 0x117c23f848107b6 0x9ac67688289207 0x240c15a82a1053e) (w 0xf6c43a84970082 0x240e22f847f0902 0x7240fa80530285 0xc5419882c304b2)) (q (w 0xc7c3df87ef1132 0x125c43a811f12aa 0x117c23f848107b6 0x22c417c49559206) (w 0x1b9c3858e6d0aa2 0x8e410f86f30d46 0xad40f981f7053e 0x125c02081a1002e))) (q (q (w 0x33b622f848110ea 0xa8415a819b12a9 0x240c18f8ced17e2 0x266c26584b29207) (w 0x22c46b3815707f6 0x20a44aac65110e6 0x2f6c3508b2b1a2e 0x345e02080f501da)) (q (w 0x255442d8c630f7d 0x3b43508bdb1a2e 0x10448180e701ea 0x240e43a845f092e) (w 0x1ba4aac0a700a1 0xac604c82b11206 0x1ce2481c8f50f55 0x243c33a82d707f6)))) (q (q (q (w 0x55428542d78c2e 0x250268bcdab07ee 0x2cd269ec86f10da 0x90c33d4b358cae) (w 0x2ccc17c81f51c9a 0x1ce446987130742 0x13342638cd91ba2 0x1c3a6b3cb35099e)) (q (w 0x359c1fd836d1d02 0x6840cd8d3d166a 0x120443a84970082 0x133c16e84cd098e) (w 0x2fc216ec45f08fe 0xad4150826b19da 0x125c020847f05ba 0x3362135c87508be))) (q (q (w 0x36aa16ec4cd1a2e 0x141c282815507aa 0x33c45ed82dd08fa 0x10413580f501da) (w 0x1bc43a845f092e 0xf42037c2b10132 0x9ae2208099889a 0x1c14394836d0699)) (q (w 0xf6c26b87510eae 0x1c3e39c87428563 0x1ca6133825f0de5 0x266a5f8c3df0b65) (w 0x1522676c4d30996 0x1bca68bc5b50b06 0x3a2a17fc2ff0606 0xf6c60b43038786)))))) (q (q (q (q (q (w 0x35ea60bc47f0902 0x1f0269ec33d06ea 0xec7394d678306 0xfc01b81f29adb) (w 0x20826b6cd6d0936 0x17f26bdc6830d0a 0x39e656a83c907ba 0xea2570c5c315c1)) (q (w 0x203a1bac37500b6 0x1a0c40a4e7d9312 0x18a42a04e81901e 0x3a3e0c1813e9d17) (w 0xeb274fc56d0a81 0x170c0e04ea78026 0x3a7e2938e9e9d5b 0x2c0a753c3d71d4d))) (q (q (w 0x8940d74b038446 0x8960698bda835f 0x22843da81890f4d 0x3abe0c787ce9143) (w 0x17f2758c68f1495 0x79c0374eb384da 0x90c11f88b880df 0xd1c73f83c89d6b)) (q (w 0x2f5423f847d01d6 0x6143c54bd588be 0x3cc23f4e7f8f8e 0x1f3c0c487c09d6f) (w 0x3aee0c087c09d73 0x23c4670865b1a25 0x232413c89fb118a 0xc3c462454f8a9e)))) (q (q (q (w 0x339a464c339066a 0x22c3ca4d1396ca 0xba417786f69d7b 0x1ed4079880e9d7f) (w 0x72454188669d83 0x245e04889169d87 0x278a762c1730f15 0x278e3e087c90306)) (q (w 0x3b1e3dd80f31029 0x1eda764c9ad0f49 0x1f3a765c81101e6 0x5fc3c54d679ace) (w 0x164461f417f8f82 0x634559878a9d9b 0x278c3e74ab382ca 0x9f4144821893c7))) (q (q (w 0x3b460c787c69d9f 0x206a769cce91049 0x6e44c44ed599b6 0x3b662918ce69daf) (w 0x89276dc0f50449 0x223428380f502e2 0x21d422f84970082 0x117c583847e9dbb)) (q (w 0x3b7e2c883ba960f 0x142583cedd160d 0x214a056c1d7015a 0x1f020ebc80f18a2) (w 0x194c2594edd8236 0x1e742b2800e8ca7 0x3b8603c808b010a 0x3b8e22885910c1d))))) (q (q (q (q (w 0x3b9642a8ce910a5 0x3afa773c18d0f15 0x336c41c426184c2 0x276626789d89dd3) (w 0x33222e9c5d30bf5 0x18c43c14eeb854a 0x3bb62bf87839992 0xf22777c06f0f85)) (q (w 0x2c042278c2907ee 0x240c09580f10a16 0x117c24b887501ce 0x3bc60cc8d089207) (w 0x117c57a8e0f10c5 0x337c0fe83b890c7 0x19bc34285c707ca 0x218c4c48b9f0cda))) (q (q (w 0x3b5c12087a50236 0xcec43a8475054a 0x1041b587c90f8e 0xf6c68d8875092e) (w 0x11fc26384c50902 0x7f6777845f1206 0x36f41a18c2b0f49 0x131c24083db03fa)) (q (w 0x1f1422f890308fe 0x153e343854e83fb 0x230c0d882a50d65 0xb9c6ce48638582) (w 0x3b8a173c3111532 0x240e149859119ca 0xfb428984870fc2 0x1fac3438c931866)))) (q (q (q (w 0x367c17387e70fd2 0x66406e8eeb0d66 0x26245cf82fb1dae 0x22642498475054a) (w 0x231406e88ba85cf 0xa9474d81b7001e 0x216c73e88ed062a 0x39c43145138fce)) (q (w 0x15346e848999dde 0x47c16b8d3d0c3e 0x1c741228041061a 0x125c33a83fb0e72) (w 0x132c2408b3508be 0x21cc446887509a6 0x396a45dc45f0ca2 0x1fbc57a8a990392))) (q (q (w 0x144c758854f10d6 0x3bbc0fe886305ce 0x3422173c8991176 0x367c3dc866b0a46) (w 0x3b5c0cc87b71dd6 0x1efc3438989173e 0x3bbc1738c390f6a 0xb9e44c88bb03fa)) (q (w 0x1f1a289c05303fd 0x62446442e785ce 0x30e43ee454f8d0e 0x3b2445d88190a9e) (w 0xb9c40788070f56 0x23aa0feceef03fa 0x40c0078b9f05b6 0x7f477788f501fa))))))) (q (q (q (q (q (q (w 0x3c03c814283fb 0x1f140fe87c685cf 0x20661a18dc683fb 0x3b6244cceeb0fa5) (w 0x23fc3dc48bb9676 0x151468b85270f76 0xf743db81b90b16 0x1ebc1e4834707aa)) (q (w 0xcec00e88190d52 0x3444d1810c868f 0x4361e482a50d52 0x2bd61a48ed70f6d) (w 0x30ce3dc8ce90f6d 0x3a61cc5d70ced 0x14c09d4d1b810a 0x39241eb89e3075a))) (q (q (w 0xc6c1614d9d9ace 0x26240d8831a9b3f 0x40c07e800f11d6 0x371c76b87e89b8f) (w 0x383e62c88309b8f 0x359c73eccdb0f91 0x1b146768b709d37 0x2a1c4398123060a)) (q (w 0x117c24b80410e4a 0x17c429c4ef390ea 0x36ac12287430bbe 0xf142588adb0c3e) (w 0x36741d686f50ec2 0x1b1c36586a708fa 0xd0c009801b0d86 0x1c947778bdb0246)))) (q (q (q (w 0x3bcc24b83730082 0x117c6de887501a6 0x39ea1e2c1fd0252 0x206423e80f71d4e) (w 0xf144f883070caa 0x34c77984970082 0x4a422f8dbd10ea 0x233c77043c583fa)) (q (w 0x142c091842f13e2 0x1b2c0a081650036 0x336409f80f708f6 0x10406983c5160e) (w 0x3bbc0948875092e 0xf160fe845f1b7a 0x60c09d8d1d1a35 0x1b0c62887e88d87))) (q (q (w 0x1b0e0948bdb01a2 0x1bd654383071cf5 0x75e02081d70d86 0xe7c0eb89d70a15) (w 0x12041ed83430682 0x117c24b83c5111a 0x75e77781fd10ea 0x39c24083411b8d)) (q (w 0xf6c24b86f508be 0x39c446845f0902 0xf1460f8dc6878b 0x39c2408341073e) (w 0x7f422f849703ae 0x314470741d79dde 0x1aa400e8e3a878b 0xfec1e2894d0792))))) (q (q (q (q (w 0xc1c30986550cf6 0x1047778e9b13e2 0x34c0eb845f092e 0x1f42361c1fd10ea) (w 0x184c29b874398a2 0x3434362812313e2 0x3dc23d81650036 0x34c3618b07027e)) (q (w 0x21d422f84970082 0x3de777812903fa 0xc1c08f86a91b55 0x1041e2834913c6) (w 0xf161ed845f092e 0x148c33d8df31439 0x19cc0e78a128d87 0x148c30f86c3060a))) (q (q (w 0xf6c09182a301ae 0x1b0c3a142a3898e 0x1b9c6e882a3060e 0x142c68683f70d8a) (w 0xf14263813f02ca 0x3dc446848107b6 0x125c020872500de 0x4a40fe887508be)) (q (w 0x3a6a07bc1d71dde 0xf6c22f84970dea 0x19bc3008ede8547 0xbf4479866d0faa) (w 0xa9447587d30482 0x1f6400780911dda 0xcec15189d90f92 0x40c4468481098a)))) (q (q (q (w 0x75c07b80e701fa 0x117c24b836b1dde 0x3bac3dc40f783fa 0x125c1b9889883af) (w 0x1202151ceef08be 0x25321e2c45f1362 0x11ec5b846738a46 0x35c16b46c381a6)) (q (w 0x132c6e8854d0c3e 0xc141fd86c3111a 0x194443988b11c9e 0x117c24b80410e4a) (w 0x2f5216bc1fd10ea 0x1f441bc85231a52 0x89422f8c511132 0xd1a361c0e70082))) (q (q (w 0x1efc0eb865506f2 0x1b0a1a3cd0713e2 0x1041a3801d08f6 0x21d4069845f092e) (w 0x3bbc069801d041a 0x117c24b80410e4a 0xb5c07b81fd10ea 0x39ea1a3c2a3078a)) (q (w 0x5c57a81390646 0x1d6c5ad46c387b6 0x1c94354820d0e6e 0x1b1622f84970082) (w 0x117c24b86c31ddd 0x22341ed86c501ee 0x21d415182d7068e 0x3922361c3c503fa)))))) (q (q (q (q (q (w 0x1b161bc89ff0caa 0x148c30f86550219 0x1eec0dc8d16821b 0xde40868e310f6e) (w 0x1efc0eb87af11ea 0x1b0c001811701ae 0x125c0208eef08ea 0xcec07b887508be)) (q (w 0x22341ed82a305ae 0x2f6a086c3c5068e 0x5dc09c41d79c6e 0x75c00b87a50547) (w 0x4343d28d07022e 0x10407b83c5068e 0x7f443a845f092e 0x14842b540f78f8a))) (q (q (w 0x75e27b83d0821b 0xabc22f8ec90901 0xabc76441fd81ee 0x1a3c341882885af) (w 0xf162eb85f8868f 0x1bda361ceaf1cf9 0x1bd639c8b3505ea 0x9143288e4f0996)) (q (w 0x117c24b88b107f6 0x3b407a896a8e87 0x1d0c23f82f5166a 0x125c4588041048a) (w 0x3dc22f887310ea 0x4ec1d68ebc8e87 0x36ac0368ee707ae 0x3164094830704c2)))) (q (q (q (w 0x9860ed87d280db 0x9841b986c31035 0x1b0e28082fd0586 0x3ba440d85cf1ce1) (w 0x25341b283ad06fe 0x36ac30983d307ae 0x214361867b0cf2 0x1b4768813b00a6)) (q (w 0x1abc39887510606 0x1a7434c86a50d52 0xdac0208c59044a 0x125c07380ed01ea) (w 0x117c23a88750902 0x4a43a180f700de 0x15e43c1406d8a02 0x1b0e4648ed48d5f))) (q (q (w 0x2f6c35482dd0f9d 0x125c07680f50082 0x3dc22f88750902 0x1b60fe806d0252) (w 0xbbc15086f91a7d 0xc1c182865517b6 0xf6c22f8e7b0562 0xd041a187250082)) (q (w 0xa8458240f586e6 0x1a9c39a87390246 0xbbc4198e4d06f2 0xb0c6b381db19b6) (w 0x39ec07a82fd060e 0x104094850107b6 0x32fa0fec45f092e 0x140415882610caa))))) (q (q (q (q (w 0xac61a1834106e6 0x3ba436186871da9 0x20943c288a885bb 0x245c77683bd104e) (w 0xb740c7881b0122 0x125c1b581fd0562 0x3dc037845f10ea 0x7f6036833b0e86)) (q (w 0x3a2a16ecbff0fa9 0x1b0e5fa85850b6a 0x3d43adc3230271 0xf6c23d83a11cf6) (w 0x3dc43a845f092e 0x45c74e875a81eb 0x1041ed847b0d6a 0xf6c73d87a50743))) (q (q (w 0x117c24b80f70a02 0x3b4c4ae46b590ea 0x117c15884968eb7 0x3ae408d87a48563) (w 0x14043e387d905ba 0x353453d8d868ec3 0x209467488230692 0xdac07b87ad022e)) (q (w 0x21d422f84970082 0x195c10d86f88693 0x19e46d582190bae 0xbf418783130cf6) (w 0x1b1413083490586 0x14041ed847b0ec2 0x98622f849710ea 0x27fc1e4823f1649)))) (q (q (q (w 0x46c47983791cb6 0xf6c23d87ad0692 0x117c24b887500da 0x1ad415882608693) (w 0x7f60fe806d0e86 0x9866d881c70401 0xad2158c91b1dd9 0x1b8417782a1035a)) (q (w 0x3d460f8cd917b6 0x10423d80f700de 0x36f41a0834310ea 0x1be22f8497073e) (w 0x59407ac50b10a9 0xb9a35acbff0d5e 0x2f6c75d80d11482 0x131c69e811f0252))) (q (q (w 0xdcc037875b1dca 0x1d0c1ce83430682 0x4a40fe806d08f6 0x117c24b804106d6) (w 0x287433d406f90ea 0xf6c39c82ef1c9a 0x1b1626387ce85cf 0x3d2173c37905cd)) (q (w 0xbf4161832303b6 0x37441fb83fb0cf6 0xf6c39286c505ce 0x1abc41940f58082) (w 0x3bb43e946c5906a 0x1f62362c6c50eb7 0x1064285816517fe 0x1f5404885910776)))))))))) (q (q (q (w 0x2ffc42b47619c92 0x1d84263885b1d5e 0x1b141bc87c90f8e 0x1b161b583db0676) (w 0x2d41b5875b0f91 0x125c03780f50d8a 0x1d0c07b845f10ea 0x30ca037c1fd00da)) (q (w 0xdcc77284c71856 0x117c24b8dbd06d6 0x3d61ed83430682 0xf6c3da83a11cf5) (w 0x1b16191867a8743 0x37441fb83fb0a16 0x1c941d084c705ce 0x117c24b804107b6))) (w 0x2e790ea 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,62871669684270893737582734),(19,13221699717),(21,125355601207437),(30,8412530502476195242009),(54,761159470155472964),(55,761192455906975829),(64,92918531629193),(76,1085491219885859022),(82,44863027004546143139845368848773611526),(86,7305698876043176247431),(88,549707644132965457774102315142),(90,925799),(93,14610325770565971460142),(94,4501496501875354517541),(95,11732629165626513375262),(98,64986330637898063820193927),(106,9445872512250003497128),(113,14161494171),(122,554648220323958162244948795461),(123,5839167540),(134,9076870067983295496291),(135,116560313385109),(137,1071984270166769830),(165,8043649699386536173714),(175,67102983767833649421090950),(183,86871083065377),(191,88520953937936),(213,88255311515560969450618884),(215,10773389486384832880644),(235,1013432526336262303),(244,508966138433806377),(247,436892599463755784),(254,1013402831132745813),(262,2140056527769685770244),(264,220455974060076),(270,9076843046387410583687),(274,1106912743459423043588),(278,1153060607593291936),(288,2056370),(293,77380587534764394274947232),(298,139104933036257),(302,727946524651288886296765857798),(304,70126110063690805182537894),(309,132506252427473),(333,8855301951524280041616),(337,436884899660726280),(344,127007083274372),(353,1556646),(357,16510337205),(363,83568588398613),(365,12953575596),(366,139101174235248),(369,1108009767241474203),(370,113260906021007),(371,37221467115274639973407700354177966133),(379,288262265478955052),(381,116560380493970),(383,1783461190794838047),(385,1567320846489067599),(392,106115691282591),(395,106113543643272),(397,12819202207),(419,1157557610485874752),(420,31904900002428925610652502886615416896),(426,923348437818286213),(442,391853304319385607),(456,9076798001593970188423),(482,62129655119919),(484,224306412503116),(500,140754468577477),(501,108313439215748),(502,9445872512250809188533),(503,66800826099900788803485832),(510,495443793135919174),(511,136905708085417),(512,62128246087753),(533,563003284902903825),(545,123709689569425),(549,68727060881470),(551,6510190624),(564,9335137999112310874271),(579,125359158239381),(593,14899929286),(596,123709488226505),(608,8191322730618124664967),(609,76171403451734880096239771),(648,1139548159779528865),(649,792726454291169289),(658,213861857525859),(662,22542538678277),(663,4501460462632102674469),(679,1139534413736255647),(688,74357719601440902302261449),(690,1031423831812808851),(692,1026937826452086931),(732,8892375604550803300525),(740,76171182117838041390874820),(745,508963388110798895),(809,563000537063768090),(814,2056254),(825,463926292661289037),(844,213856219611140),(845,77380587498728997971075140),(846,216055242866692),(847,222855504085979434330626260996),(848,218254266122244),(849,213858904293420),(850,222652312633348),(851,3318039),(852,224851335888900),(853,59380406575172),(854,21762140573662811898560516),(855,132506654916777),(856,3318025),(857,135252883685548),(858,626470505924067364369045700688),(859,67076719501344),(861,3318031),(863,3252501),(864,414377896640176147),(865,77380587593330983257538729),(866,7382507553),(868,140754468831411),(869,3350807),(871,3318043),(872,3350811),(876,3350817),(878,3252517),(880,3350821),(881,26391030702085),(883,3252519),(884,3285287),(886,3350823),(887,1787960941393371154),(888,216057927548972),(889,217707194990636),(890,4612091385279905439790),(891,222105241501740),(892,224854020571180),(893,454889953395154949),(896,127008023158985),(898,213861052039244),(899,216060075294796),(900,220458121805900),(903,3763586205431351590988),(905,3350845),(906,3187007),(908,1031423831544316038),(911,3350847),(912,15503704236),(914,532539),(915,2089311044680134223620899460161575),(916,1783487578738401321),(917,3318085),(919,3187015),(921,3252551),(922,3318087),(924,222657145061452),(925,218259904036963),(926,68725987041312),(927,224307217989731),(928,216060880781411),(929,8389320789),(930,37936372719621),(932,3285329),(933,3318097),(935,35737349513248),(937,3219805),(940,3318109),(942,9445872508950864896200),(943,12752167014),(945,1035946125889519784),(946,54429382639636),(947,486444288650321940),(949,9335065928324669931654),(951,3285357),(954,16911966261),(957,8892362091552025682056),(958,1044962122311188646),(960,14429962421),(963,1153060607929000084),(1036,27203967239142594794635270),(1073,106115020169364),(1078,56630687973449),(1079,56630687973455),(1080,84122438606985),(1081,1024062),(1082,5839167510),(1083,68725181653069),(1084,4612194980716322824228),(1085,679998),(1086,110511187443849),(1087,1071984270166614182),(1088,67077793439806),(1089,8523422693281852891271),(1090,328780366661992465),(1091,123710025072799),(1092,5838888982),(1093,9445872506202152935572),(1094,50583374045204),(1095,99516071190662),(1096,959382182841196677),(1097,14631198875),(1098,47833453682713),(1099,1157562001754161216),(1100,12148088934),(1101,60480052568134),(1102,990909030104211609),(1103,33854018585810625662386222),(1104,869283245211238424),(1105,3763397025106856566790),(1106,140754200109225),(1107,454910297179234340),(1109,8707894651363880632489),(1110,14429962418),(1111,127008023134409),(1112,1024110),(1113,901203),(1114,7382687814),(1115,990909030104408265),(1116,8389509182),(1117,10847149441632870662167),(1118,140754200436937),(1119,837769048171552933),(1120,84122639433780),(1121,16577372308),(1122,106115355779241),(1123,990909029768831124),(1124,140750441750688),(1125,9445818456959310438560),(1126,9150274193224595308596),(1128,1153060609002873052),(1129,3320765255823988736044),(1130,17181909207),(1131,2097401),(1132,117110136447129),(1133,14295670931),(1134,959366236432547972),(1135,1153054008711561385),(1136,968384434159108228),(1137,16510238783),(1138,120960709206164),(1139,8560185559446818193543),(1140,13355376702),(1141,12752068743),(1142,106114214781063),(1143,55529901023268),(1144,1153060607593160878),(1145,7584145470),(1146,1482900),(1147,105015844151461),(1148,1153060609002799309),(1149,12013584516),(1150,12752117929),(1151,62129655570512),(1152,9297843613625530097688),(1153,42540184495352216030265569345459986601),(1154,56631627382820),(1155,140754468700269),(1156,123709488152735),(1157,745534),(1158,1728678),(1159,507955),(1160,7010483411371183726734),(1161,9445872500154973159629),(1162,46733808001044),(1163,8892344063958369771673),(1164,131407076188334),(1166,981901830849675412),(1167,67623522172948),(1168,77380587593332631719485609),(1169,5838979094),(1170,14429864102),(1171,8892235973167320187016),(1172,117110136283270),(1173,959350843269759108),(1174,117108257235078),(1175,905311496300560529),(1176,1080899648857907232),(1177,110511657263249),(1178,8560320698775009566884),(1179,35737349390367),(1180,53330676416543),(1181,900803498021822473),(1182,3320765255821304053764),(1183,110620845065366719391342655),(1184,30226466255621554296102916),(1185,12148048020),(1186,9335097462319832735940),(1187,9335097462319832735908),(1188,463926291520200745),(1189,4612194980717128228932),(1190,454917444139106381),(1191,14462706743492684611590),(1192,454892702644117542),(1193,12013912236),(1194,7305658338148032249991),(1195,8389492828),(1196,9335160511064878760114),(1197,486444289657053225),(1199,360328107062009881),(1200,4169401049959085973529),(1201,3579060203602160377881),(1202,62128916791313),(1203,454914145604223049),(1204,67626139820052),(1205,2140029502323630850052),(1206,50583239548948),(1207,140750441799847),(1208,414377898519330836),(1209,109953914445833),(1210,454910296508121096),(1211,9445818460804647608401),(1212,184665178586136593),(1213,328801260268757017),(1214,8412616116498780954676),(1215,33854018585804027250196524),(1216,277332119701522291667169853444),(1217,563017029805252677),(1218,135252682326188),(1219,250093509938992619872183500836),(1220,1482916),(1221,328789163828887577),(1222,1040455772830793895),(1223,810698516166377497),(1224,508960089106333704),(1225,15369412781),(1226,1067469673342738564),(1227,563009333223923732),(1228,67627213692996),(1229,217709342736460),(1230,4169419059958408093734),(1231,382843355278901268),(1232,382835108740366361),(1233,12148162693),(1234,136904701436071),(1235,1139547611433148648),(1236,1139547611433074881),(1237,105559626096665),(1238,98961750958101),(1239,900799097895395409),(1240,1482773),(1241,756683907134595081),(1242,9335097462319832473764),(1243,137451705688218),(1244,4501510013223724130348),(1245,140754200363239),(1246,139103053717710),(1247,1139527817807642820),(1248,8560320698775009263749),(1249,108312969494662),(1250,328785314934104086),(1251,563017031214735452),(1252,238708374114467845),(1253,454892702174330888),(1254,92363875885065),(1255,3726571094801937383449),(1256,1126035161941188755),(1257,131945757810729),(1258,62870046267194771252543621),(1259,10268868641),(1261,53332488495135),(1262,33551713343925724385755180),(1263,116556621946973),(1264,135254830145749),(1266,8188207151),(1267,8302025743298779676831),(1268,67625669918740),(1269,120960573808661),(1270,130299712094256),(1271,118211795779732),(1272,8187813919),(1273,8486403092793753395252),(1274,113260906135695),(1275,56630687899670),(1276,495452589698629654),(1277,1153060604975915181),(1278,508946894765105169),(1279,8188207207),(1280,105565935476894),(1281,1121523316177813670),(1282,9076811512392852299974),(1283,1040455223679312073),(1284,135254360244371),(1285,14430027923),(1286,563009333827960868),(1287,68726255394893),(1288,77380586962752258433261609),(1289,60480052568102),(1290,125356876406952),(1291,135253286338695),(1292,12147007509),(1293,131957435981998),(1294,4095641104608263618604),(1295,56630687899686),(1296,1071984270167023791),(1297,136905708331209),(1298,14647106647829904506884),(1299,91819959591047),(1300,62129320009798),(1301,62129655570480),(1302,67627347927110),(1303,9445872500153832251552),(1304,1153054008711315615),(1305,9445746393866908729503),(1306,9445818456958974943392),(1307,9076870067985174544455),(1308,1564797),(1309,563012082606833700),(1310,1049465721200459954),(1311,16510238759),(1312,10738671749),(1313,16711999717),(1314,140754200436967),(1315,508946894631018513),(1316,140750441668753),(1317,140753663172768),(1318,127005539819679),(1319,109408319979558),(1320,140750441676945),(1321,66498779337617297264885796),(1322,1153060609606951141),(1323,9076843046387410083975),(1324,3136320334185749331972),(1325,15235195044),(1326,887253111956381721),(1327,1153060607928934560),(1328,77380144857962415681773744),(1329,130303671771268),(1330,8892371100950437871782),(1331,360328106927792145),(1332,15503605895),(1333,495452589698654246),(1334,1031423832416747653),(1335,16510263471),(1336,139105066721452),(1337,127006345150639),(1338,15503704245),(1339,8560329696077853819015),(1340,1359955),(1341,62129655373895),(1342,901159),(1343,135251876954175),(1344,508966136420106257),(1345,56631627399206),(1346,463926292795432998),(1347,8389140511),(1348,8855121781692070961176),(1349,66498779297098099254927508),(1350,16711950529),(1351,8855391997672062066729),(1352,116558434312327),(1353,8855337958878606925848),(1354,1139534415078768788),(1355,1062976521021980836),(1356,12953370783),(1357,1130533264211607716),(1358,1153060607593136300),(1359,9298185943824139460677),(1360,16711663797),(1361,140754200363223),(1362,17181909224),(1363,16712007895),(1364,16711663794),(1365,16711999689),(1366,463918595274170393),(1367,1787976885721022468),(1368,1080990366486618164),(1369,8301759996829528236094),(1370,117110136447109),(1371,92919940923524),(1372,116009819324548),(1373,9445818456959444811983),(1374,990909030103941189),(1375,77380587593334830742765630),(1376,1130530513351917630),(1377,508960089106317320),(1378,508960090381459488),(1379,815207064065974345),(1380,1080994217999302821),(1381,31131979875570177766735876),(1382,131399223705648),(1383,9445872501804106162344),(1384,106115355779217),(1385,106114684551231),(1386,1837530776884428881),(1387,499953440211329074),(1388,34155733477832071730741252),(1389,901211),(1390,1837530777756901457),(1391,1108012514678292615),(1392,1139536614571532461),(1393,508967237811044429),(1394,138005219827910),(1395,4612194978517299568672),(1396,558478243121184812),(1397,3172975101312455720964),(1398,37480722248671019093557292),(1399,50583642480660),(1400,9076870067985376272585),(1401,135252883685535),(1403,1564794),(1404,15089576277628300705796),(1405,15089819475306847854613),(1406,53332421550148),(1407,140750441922593),(1408,53332421550112),(1409,88859811093664354990891014),(1412,633901768398830479986183807017),(1413,382823562593116179),(1414,25692551701197325070286852),(1415,75319768064036),(1416,508960089911697440),(1417,869299194170695825),(1418,3099287203109908037636),(1419,14831853600),(1420,4575211414528975290444),(1421,118211393142943),(1422,1139527817807634633),(1423,4169419068205819101221),(1424,3726625152843020312601),(1425,11732683208822041722910),(1427,77380144848943668064821359),(1428,106114684551327),(1429,483359),(1430,14647097623035846582297),(1431,68727060865116),(1432,8187682863),(1433,401455),(1434,59),(1435,33853465129440271045066768),(1436,33853243727977340482420752),(1437,56631627014151),(1438,37480832969667857997201452),(1439,98531217826241567481462790),(1440,1040453574143418569),(1441,37480832969667857997201457),(1442,1067478469435760772),(1443,4132530094103991951404),(1444,167679415926828),(1445,33852284393686771224117264),(1446,7382483003),(1447,990910129817288852),(1448,981902929958609095),(1449,25390246441303524251942918),(1450,240186060173064955812898922521),(1451,2324523968508660645906),(1452,14899929301),(1454,1153060609606778989),(1455,68726255427661),(1456,2662705),(1457,33853944789827131569438764),(1458,56631425687559),(1459,56631627227183),(1460,382828510462550021),(1461,59380540940324),(1462,210467337800197694562903515161),(1463,59380540940356),(1465,12396716470724299653136),(1466,1819489987478298665),(1467,55531578957860),(1468,2515249074903823188992562502352900),(1469,96114104160348151795269662),(1470,9076883579334148505775),(1471,140750441808047),(1472,140750441808031),(1473,14899929298),(1474,118211594494087),(1475,3320765255824458498092),(1476,563005484866117705),(1477,15503556767),(1478,454903699236519941),(1479,14905473675745324285998),(1480,139105066926284),(1481,9445818439365110784145),(1482,14899929159),(1483,8560329699926614810760),(1484,8892371093253386739848),(1485,132505782591689),(1486,8412674679794329354372),(1487,12148121769),(1488,138553499295951),(1489,1153060609002873019),(1490,53331616145440),(1491,436895898267099168),(1492,62128917127200),(1493,132504104681649),(1494,74357498236003469619675302),(1495,131947905490976),(1496,131954817900576),(1497,86867928424473),(1498,968391031363379333),(1499,8560226111637156855941),(1500,68726725247067),(1501,127008492937417),(1502,1044949476249747589),(1503,70126110207823587592184006),(1504,7382507551),(1505,62129319714847),(1506,959382182505652371),(1507,8389533799),(1508,8523409194030191599769),(1509,8154420255614295228580),(1510,12027664488512367419431),(1511,277331515718200808123054522372),(1512,56631426162767),(1513,463924644199129120),(1515,1013431426489106636),(1516,123709890928846),(1517,1106912743459221716996),(1518,136905372541121),(1519,53331213156369),(1520,53331213099025),(1521,1556519),(1522,9445746397715132653728),(1523,9445746389468392456351),(1524,1035950524204638342),(1525,563012083211083824),(1526,905307647540011140),(1527,110513066606745),(1528,13429788191944442880044),(1529,1139534415078654100),(1530,9445872513900143747292),(1531,64080447947945132722167952),(1532,1035941177416278153),(1533,74357424422001728391020681),(1534,1107983375136882823),(1535,139104395731104),(1536,815239503753126021),(1537,139104933036225),(1538,16980582641),(1539,14430027942),(1540,136905708314825),(1541,508960090381090833),(1542,1035950523265114246),(1543,87421443252359),(1544,508963389319012425),(1545,815235655193903236),(1546,87971199066247),(1547,247613700556333164107648778244),(1548,34155475209904794563493932),(1549,869299193298288785),(1550,68726389661769),(1551,53331683188767),(1552,1062977070912282788),(1553,135254360367302),(1554,139104932782273),(1555,8188207183),(1556,1842020078028251140),(1557,27204041026120539168776196),(1558,161084493905996),(1559,1031445275377049801),(1560,454917444139032612),(1562,1031445275242807497),(1563,106115691356337),(1564,67077793103919),(1565,1035932379779498118),(1566,1153060608667295957),(1567,77380144848956865694474416),(1568,140752589430929),(1569,9445818456959444656288),(1570,9224480049372071608498),(1571,120960574963845),(1572,8449631216137508806790),(1573,108314043252870),(1574,62128916783121),(1575,9445818456959444811977),(1577,35737349382161),(1578,127008023134406),(1579,70126147096801536703266948),(1580,110512261243028),(1581,77380587539282839456882836),(1582,1031441426750709908),(1583,5132046386948918436923737523142832),(1584,135254360342735),(1585,123708011389076),(1586,53332488495129),(1587,905310946544746641),(1588,761195758468890769),(1589,140754200355017),(1590,117112082899092),(1591,292768063391268881),(1592,122060220784775),(1593,136904097587413),(1594,131957436178606),(1595,9445872513898734264517),(1596,9335137999112780685444),(1597,1139528917520589001),(1598,869291496649777305),(1599,10805321820),(1600,14832377953),(1601,53332488216601),(1602,8560329692229227577479),(1603,77380144848956864553558185),(1604,1031445275242733716),(1605,8449599694788474871961),(1606,123709488226439),(1607,1031441426146295955),(1608,8302025739450421870751),(1609,1139548159779504321),(1610,1153060608667254995),(1611,1153060607123661005),(1612,7674750867053080682629),(1613,8781695141207319584934),(1614,9445746397715199697049),(1615,136905708331177),(1616,508967236401635369),(1617,127008023060627),(1618,8892362086054467592393),(1619,1062977070777794597),(1620,77380144848956864486310063),(1621,64987400661665223802036359),(1622,135254830178519),(1623,1062977070777917636),(1624,8892375602350102446216),(1625,1031441426146336915),(1626,110511657263239),(1627,130299711848496),(1628,9335178522157738754096),(1629,1139543212245655772),(1630,118210252128422),(1632,91816133935174),(1633,4501446951832146714645),(1634,1008928926910234782),(1635,1139534415078768836),(1636,15503605929),(1637,14429528199),(1638,1008928925903593630),(1639,2040040),(1640,14295670937),(1641,1139547611433148647),(1642,16711983305),(1643,139105000063069),(1644,1837521980522930254),(1645,110512261300377),(1646,7859249834636969386117),(1647,71637415128354257066598598),(1648,125906632220841),(1649,127006345150630),(1650,72241878047169870420320452),(1651,10847149439983603220486),(1652,127008962560169),(1653,1801508024964562988),(1654,1783494178157273166),(1655,3579028678406714892311),(1656,1842018980395655174),(1657,110016271317448632945680421),(1658,119859586490514),(1659,123709689569481),(1660,113262449524879),(1661,67103426629303556990189710),(1662,53331213148177),(1663,47834258989081),(1664,1013427028241260745),(1665,12027736547755672788998),(1666,47833118138390),(1667,47833118138393),(1668,130298906689572),(1669,7382687766),(1671,184665178586120209),(1672,118208238657671),(1673,10847149439983603220503),(1674,1031442526463664276),(1675,9335137994714801275044),(1676,490936345016475718),(1679,8449599694789079015572),(1680,8560081978854747472005),(1681,16712081639),(1682,135252682432678),(1683,1153045214430617760),(1685,12839492372788973043793),(1686,436896998047211552),(1687,14026547232),(1688,77380144848956866029813934),(1689,77380587593332632860598448),(1690,1139534415213011092),(1691,1157531218247622792),(1692,14430150854),(1693,139103321989265),(1696,454892702778163205),(1697,463893304023654407),(1698,9224480048822248685746),(1699,9445746396615218036881),(1700,463918595274121235),(1701,140754200436905),(1703,1049450876786745509),(1704,761192459464155268),(1705,495452590436966473),(1706,495452590638293065),(1707,1153060609002799277),(1708,1324083581899038729),(1709,207996898847158476719700115462),(1710,47834258939923),(1711,116560313360519),(1712,255042852133805447216663412740),(1713,2089311044680466314563716462460932),(1714,508962288800735305),(1715,88520954478622),(1716,99516540985491),(1717,117110136520857),(1718,391858250309730311),(1719,2064446),(1720,6644490262),(1721,117110136406169),(1722,1080973868241920017),(1723,62127776063527),(1724,7583981647),(1725,1157564208629153856),(1726,8892371098750475092164),(1727,1728702),(1728,1040455223410417811),(1729,279804977871408416812245041188),(1730,60478978252825),(1731,30830486416546749686530052),(1732,1139547611097530583),(1733,240187571441019956135555612716),(1734,139104932995287),(1735,274853822287857166369981636645),(1736,37480131907821365780660300),(1737,47834258989063),(1738,130857387729065),(1739,8412679160296561352741),(1740,6494015113553259995281),(1741,42041724001879494541936253008205717640),(1743,11544084639),(1744,8892402627796626940069),(1745,2140029502325107515398),(1746,508967237542551600),(1747,436896997912944708),(1748,14899929235),(1749,224305472921662),(1750,9445872506202421362892),(1751,454892702778335252),(1753,1153060608667254963),(1754,86863633391633),(1755,116551789518869),(1756,8781690621112601616550),(1757,3542193746401240399948),(1758,47834259382345),(1759,1764780107389889797933107610034182),(1760,391830761847857172),(1761,391848903789715476),(1762,1031423832416788613),(1764,990909029500002437),(1765,8117526773515532419205),(1766,3726656680787848798228),(1767,963883583378350217),(1768,30830929165428868883472390),(1769,436899746758729745),(1770,139625333820366856),(1771,382835107062530056),(1772,136904567349449),(1773,309519165997544756920166334510),(1774,22972247214602081519443974),(1775,8301994206003068993669),(1776,9445746396615688069265),(1777,549493036447842323),(1778,121502545084448),(1779,117108257218696),(1780,35737349382169),(1781,1139534415213011140),(1782,120960709206149),(1783,1139534415213011077),(1784,135254830145702),(1785,6778798125),(1786,224854490390574),(1787,56630687899710),(1788,31131795439656287464644612),(1789,3800484189480675614761),(1790,436884902143983641),(1791,161082346160172),(1792,68726725238869),(1793,16577372324),(1794,328789163828871193),(1795,4990042279903893563866238705410196),(1796,1108003719927357575),(1797,1035941177416278183),(1798,454911396825079828),(1800,162179173105668),(1801,31133455732189113677299716),(1802,309518561313305554164793163820),(1803,508963389520404553),(1804,62128917282889),(1805,34156176249234388490338350),(1806,116004651442196),(1807,1035941177416278159),(1808,454910297112125460),(1809,6678284360168126455881),(1810,454892702778204165),(1811,222852783928994738480156295172),(1812,8188125263),(1813,802210535703367721661031981077),(1814,6107619398),(1815,56630956449865),(1817,454899299512557576),(1818,454917444138770437),(1820,436891499951816712),(1822,7382507579),(1823,62128246104143),(1824,360328106927792153),(1825,283753167957860360),(1826,1783487582295244844),(1827,62129789599789),(1828,4575224926977527496780),(1829,563017031214809165),(1830,222105711403052),(1832,508946893221715985),(1833,720660062952104071),(1834,1040431031671529621),(1835,3578997148810471612447),(1836,67627347927078),(1837,7584145446),(1838,33551012273072582468943916),(1839,558481542058721324),(1840,56631426015279),(1841,117108257128581),(1842,62127776071725),(1843,8191250673024489439367),(1844,14647097629632178044934),(1845,77380587593330982452273328),(1846,10847144905045612494854),(1847,391835709247488007),(1849,319778115947659271),(1850,508942496181723153),(1851,76472970819353782246613160),(1852,123314603001751481291939888),(1854,92919471218760),(1855,88521356869648),(1856,9482765963555997745204),(1857,26391299301384),(1858,901257829432690471489281269780),(1859,441403896880578610),(1860,8389255239),(1862,2056302),(1863,123705729687700),(1864,68725315878991),(1865,283753167957860388),(1866,549493036112404539),(1867,139104060407918),(1868,140750441676959),(1871,1085497268072390852),(1872,4575080789796601602094),(1873,33551491978487742350098473),(1874,1564782),(1876,15503630489),(1877,7583809583),(1878,76473302878739515617616004),(1880,132506252222624),(1881,508966136890007593),(1882,8388993063),(1883,414377900465627161),(1884,106113677393950),(1885,106113677860894),(1887,222105711321134),(1888,8264952076524132671509),(1889,9298194932881452474438),(1890,79169199546393),(1891,8855247886883912065045),(1892,98966247743509),(1893,8412526029114077519893),(1894,77380144848953015792959657),(1895,132503634845865),(1896,123705863905344),(1899,15369412777),(1900,10847149441632870662150),(1901,25691629156803867679301638),(1902,86867257270295),(1905,77380144857960215047700649),(1907,123705863905296),(1909,15503630505),(1910,127007083511977),(1911,11275001941),(1912,130303201681506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8614986850665 0xc5442a80b510ae 0x20bc08d87e71dda 0x1d6e3da885b1042) (w 0x219c43283f70d69 0x1ad61b58dd1104a 0xa7c4878e610619 0x358c00f89a10c36)) (q (w 0x336438f87a50236 0x10477686b506f2 0xdac3ad84c70f92 0xb9c43a845f092e) (w 0x1bc0fe80f50e86 0x1ad607b806d07b6 0x59417e82590661 0xfec285867b0bf6))) (q (q (w 0xd2405a8dd107ee 0xb9c3ad84c70d6a 0x1041b583db0e86 0x3d443a845f092e) (w 0x1b40fe806f01ee 0x185c0ab84b280db 0x36f46df88191b56 0x33c4076847d067a)) (q (w 0x117c23f84970082 0x125c0208edb0f92 0x39c75b887518b2 0x3dc036845f08fe) (w 0x3d621e85ec80df 0x3dc03682d71119 0x6b2036ceef00de 0xf5c1d3406f8446)))) (q (q (q (w 0x55e50d856281ef 0x286a0fec11d0d49 0x33246dc82c304ae 0xbda173c1db1dda) (w 0x1ad61228349844e 0x81a3a1c6891a95 0x18ec64f475b9b9e 0x1e0e0da89b48ec3)) (q (w 0x2fd22f1c5e30ac5 0x173c51647858d06 0x22364da821890eb 0x24448b859111cd) (w 0x338452d888c9153 0x223610282090492 0x3542467c999138d 0x6e444648e7810a))) (q (q (w 0x2cc41e2488d91ce 0x150c018899491cf 0x173c6a9491b8a8a 0x2656068800e92bb) (w 0x22fa4e3c2370431 0xa9e15d82c1054e 0x376a45fc4cf08fd 0x5d43c549d98b4e)) (q (w 0x28b63098d8293c7 0x296e2fe83f90bf1 0x15962b285851119 0x22362db83530a91) (w 0xf4257ac4b509d1 0x1d6a582c4dd09ca 0xaac43f840d1d9e 0x1abe0ed8cc90d5e))))) (q (q (q (q (w 0x158a3adc2630789 0x100c1cd4acd959a 0x1512583c3bd0782 0x5e421b4b258c46) (w 0x2d6e50b800e886f 0x234a5b8c68d0f8d 0x192a5eac4d30996 0x133c70c45898b12)) (q (w 0x302e0ba8c0a9867 0xcb6462832d1a49 0x141217fc6a105fd 0x113428f4b3f967e) (w 0x327e224861098a3 0x2bfa65fc1a711a5 0xdec6b04aff85fa 0x6d414381fe99c3))) (q (q (w 0x27fa0dac08b1b3e 0x69c6c14cf18caa 0x346e2e083d09a1b 0x347615a82ef0359) (w 0x3aaa692c5ef0d29 0x142a694c6f71c9a 0xe5c2b54d3d883e 0x34fe2148c18872f)) (q (w 0x8626a5c05d1391 0xb3431882ab0bc6 0x397a2f1c63f0636 0x354e1688d4d8446) (w 0xa4c2de82db0665 0x358e0bc89649ac3 0x368a6cec4271c91 0x18ec6014d9f84d2)))) (q (q (q (w 0x36e62178a669b63 0x25e26dfc0691321 0x3a34336497982ea 0x373e0ba8d0e9b8f) (w 0x280e1b581c91405 0x39b40fb86e70e51 0xc540c483349ba3 0x23d43e24ddb8fc2)) (q (w 0x2e465c8866c9c1f 0x1912483c9070ecd 0x8bc0654e318b0e 0xa7453f890e845f) (w 0x19ac23483329c6f 0x38ee0c487da88d3 0x3a62724c5e10c1d 0x78c0074e4f8302))) (q (q (w 0x175c2ea8a2c9ce3 0x28b6595867b0cf2 0x39ee2a08ead0a89 0xd6e1ad81bf0a89) (w 0x15161e8843d0c21 0x150432c8bab06a6 0x3a361558ce29d17 0x3a2a462c8c5040d)) (q (w 0x16d452a8ba30c52 0x3a6616d87209d17 0x338a0abc1570acd 0x13c44494e9b85b6) (w 0x3a2a449c16102b6 0x2e7c16d4e8b8b06 0x39ae2288e6a9d3b 0x98260bc2a1182d)))))) (q (q (q (q (q (w 0x2e8c5d5426183aa 0x25161a989449d4f 0x862724c43d1c91 0x2df43388ead8b7a) (w 0x3abe33686290cb6 0x28722b0c5e10ac1 0x3ade33c86750602 0x44a4b3c4c512cd)) (q (w 0x308275ec5cd0392 0x5cc09c4c218ada 0x1045ed4ed380ca 0x3b6e66a87c89dab) (w 0x4da76fc3d915d9 0x28bc4434ee180ae 0x2f9c5828ee58a36 0x3bb603581389dd3))) (q (q (w 0x193c3364eef82ee 0x3b7e76f8ca09de7 0x264277ac5c30ce1 0x98c75f499180b6) (w 0x2b6c71e87269def 0x3bee02d81f49df3 0xfaa77ec19b0ded 0x18e412a43eb805a)) (q (w 0x2bc631e8af084ab 0x22326e2c2a51b89 0x1a0c699488d8b06 0x39ae3418e6a9a67) (w 0x15825bec63f16f9 0x119467f45618aee 0x2eb631e8bac9dff 0x2f226f8c6411be1)))) (q (q (q (w 0x1a146b04bc989ea 0x317e7358c5e9ac3 0x902147c28f1b35 0x1a1c6ed42418c5a) (w 0x1abe2bc86ae9b37 0x192431084e30cd9 0x11141474ddb8cfe 0x111631b8cd2851f)) (q (w 0x1f52669c67f18d5 0x19f445e4e6b816a 0x3c0647987d4917b 0x24f2781c1c9143d) (w 0x3ab249ec42700c6 0x3ab633686710cb6 0x5cc782c0670271 0x196426e866c9e0f))) (q (q (w 0x188431682cc9e13 0x44c20485ea9e17 0x77402880ad077e 0x1ec1df40ad871a) (w 0x17542e78d8683bb 0x3c3611385f88813 0x24f61d3893d0751 0xee2787c1a10569)) (q (w 0x50a0a2c145090e 0x18a44da8547076a 0xb6c47b85c30cd6 0xed619c8335061e) (w 0x92a4dac1770f49 0x39644404f11831e 0x3c4e10d86f29103 0x32422e2c5c507a1))))) (q (q (q (q (w 0xe340074c918876 0x173475282cc9e2b 0x44c78bc6311d4b 0x18fc24b836b0ace) (w 0x125c76a84989e33 0x3c6e314866c9dab 0x15dc31f89a70fad 0x5dc4e68138934f)) (q (w 0x3c7671989b8939b 0x20da4e6c9cd0f91 0x19143eb4f1f8c8a 0x1a0c42c4f218c7e) (w 0x21664e68f210cfa 0x269c42c85750fad 0x1b43e545758f4a 0x269e15082b490b3))) (q (q (w 0x27365ba8e4d1bf9 0x17c35282e905de 0x68c4d381391cde 0xbbc7264f2182ee) (w 0x269c6fe8f238d4a 0x4ca792c05f00ae 0xba46944f27822e 0x17c792819b0d4a)) (q (w 0x5dc793826d00ae 0xba41778d289e4b 0x3ca679087d09a53 0x1ce468184af092d) (w 0x47424c4d038e6a 0x3cae39c8d03095e 0x3caa794cf290f85 0x3ca43e24f2d883e)))) (q (q (q (w 0x3c8477788309e53 0x3cc677788349e5f 0x3cce21681770a15 0x3cd64348cd310ad) (w 0x1a9479bce4d0651 0x17c1778f3984da 0x68c4d3813900ae 0x218466988529e77)) (q (w 0x19ec2eb88a299a7 0xba41778323133a 0x3cf62338408933b 0x9b40fb80571339) (w 0x334c2a58f3b0346 0x19fc322499d9e6a 0x21a6434885719a7 0x3814417867f1e3d))) (q (q (w 0x20da78fc26d0346 0x9b40d18f1f1c0a 0x218466988529e3f 0x21a44ce8f1e9e6b) (w 0x1fea434c63f1e6a 0x203a4cec80319a6 0x2674434881719a6 0x21a631f85751e52)) (q (w 0x218278fc57b1e5d 0x1fd278fcf1f1e42 0x200c400857b1e66 0x3bbc4044f1f9e3e) (w 0x3c7c40b87f10af6 0x3c7e64b83d09ddf 0x215c33f84e3120d 0x3c86036884310be))))))) (q (q (q (q (q (q (w 0x20ba794c9730271 0x3cbe0d1826d1c0a 0x147c6938c971721 0x594797867f09c6) (w 0x1b43e58f211e52 0x3bbc3eb857b0fa2 0x325c4434b918f86 0x5a428f851b0fba)) (q (w 0x202477684e302ca 0x1fc4407857b0cfe 0x3bbc5c888171016 0x15d62ba806d10d2) (w 0x1e92434c03903a5 0xbc54545758aea 0x150473d82310cce 0x199e1ab89350c8a))) (q (q (w 0x210c5c8cf250271 0x149c03684450cce 0x325e0bb856f0c6e 0x9b44b08a031315) (w 0x3cc40bb8b909407 0x1f3a5c8cc97088a 0x15bc31b8b9119a6 0xbc5f94b918aea)) (q (w 0x15c41ab89351cf6 0x2e443eb4c978a4e 0x39ee27383d09723 0x1fd42228f331001) (w 0x18dc2b7899d0cce 0x1b45c888030fee 0x2052401c5750a4e 0x2024222880f1406)))) (q (q (q (w 0x18dc2b7866719a6 0x200c40b880b0fe2 0x1e942ba852700da 0x207434089ba8aeb) (w 0xe141a883d09007 0x2b541df83c1095a 0x17c354850b0832 0x269c09c805300ae)) (q (w 0x255240bc57b0346 0x26760f1838d00ee 0x19f441389ab102d 0x1b440186450d02) (w 0x208c40386370af6 0x15d42bd86450d02 0x29243e048178c6e 0x26ac3408a038f16))) (q (q (w 0x205c794816b02ea 0x197c44b89ba902f 0x1f2c6ed87ce912f 0x1e3a40bc81700da) (w 0x5ac0ba87db1492 0x1fec3fa842d0a16 0x26ec6ed88010af6 0x1fdc3f98681088a)) (q (w 0x26ac09c457b80da 0x206c035856f112e 0x149c40186670af6 0x26a4036856f0c6e) (w 0x15d42bd88170ade 0x15d63eb87a50c6e 0x27042bdc02f0921 0x9fc478466786c6))))) (q (q (q (q (w 0x904336427f866e 0x2e2a40bc4c51007 0x1f7c41188979dea 0x201c099811b120e) (w 0x125c2328ad89377 0x2b66285841f1b0e 0x30aa40bc8170a0d 0x18420d83a31c5a)) (q (w 0x1f5414b83369723 0x26aa669c3150f16 0x205c0ba816b1406 0x3bbe3b387d09c5b) (w 0x3bd640a876710bd 0x90434a85bd0cdd 0x38b42808b171716 0x3cda790c5750c86))) (q (q (w 0xbbc3528ebf04b6 0x3c843ef87dd1e4b 0x4e4099805f022e 0x3c863e18dc11cde) (w 0x1f52794cd2d0a15 0x4cc02f811715b2 0x152c7768e6f0272 0x2fc33a4f2f8d0a)) (q (w 0xad459a8617121e 0x2b6468180150e3a 0x113c2858037083e 0x2ea409c81330a0e) (w 0x3cbc3f888011e4e 0x152c790831f0d0a 0x374205fcdc11c5a 0xf6c1a74f21966a)))) (q (q (q (w 0x2b52797ce191586 0x2cfe2828b3f08ca 0x2fc42fe8b350e51 0x1cc43b48b3f0a06) (w 0x1a7434c86a90d42 0x2fc614e82cc967f 0x342a798c3fb1b0d 0x3cba79ac49d0812)) (q (w 0x68c6148b3f0e5a 0x4bc790819b0342 0x2cfe036865f022e 0x342c035805f1e79) (w 0x2cfc09a8499093a 0x1a1473787d50f8a 0x2fc716854b1356 0x17c474b40bf8f86))) (q (q (w 0x91435145f18b3e 0xbe44878e970e16 0xad42cf85a5166a 0x1c2e32f81a30ece) (w 0x207205fc0bf0f49 0x138c3e74b3f9e4a 0x170c1368ef49c5b 0xbf44c683290b7a)) (q (w 0x18b42cf82c70592 0x3c6c33686710c56 0x2cfc71689bb0c7e 0x47408b806d00be) (w 0x35ea4c6c7c30272 0x3ce43ea49bb9e4a 0x2741f94ef585de 0x13c41e8859f06a2)))))) (q (q (q (q (q (w 0x208c28c8c910ece 0x2e2c64b8453030e 0x3bd43ef881b0f26 0x2cfc71689bb0d2a) (w 0x19402f864300da 0x47408b811b1dda 0xca21f9c98d0272 0x2cfe72689bb9dee)) (q (w 0x1d9464b85370ff9 0x18400b80150fea 0x86c4008b3f0d4a 0x1f6c3fd8b8b0d06) (w 0x26341f987f70fe6 0x46c05f806d0272 0xfce2ba811d022e 0x3ba4194826d1d01))) (q (q (w 0x1e4435281871c9a 0x86c09c806500be 0x1f747768b8b1012 0xfcc3f88807101e) (w 0x2fc08d8117023a 0x138c40143f38266 0xb222bac7cb0f9e 0x68c0e487d115c2)) (q (w 0x1f5413681f703ea 0x74a3b2c63f1716 0x1b9450082ab138e 0x72434e82c30592) (w 0x9b40fb81f50342 0x138c34187650fda 0x1d9631f854b0f9e 0x19ba400c1a11cd9)))) (q (q (q (w 0x68c41185c30482 0x2e2c4138f2109c6 0x1d9441087df1af6 0x39bc05f85750f96) (w 0x45c08d806d0a96 0x9063e283f3025e 0x15d63e48c970fa1 0x1f3c44482b50346)) (q (w 0x4d403580bf10b2 0x117458e47658482 0x1f7428c88870932 0x1e446e184e308a6) (w 0x202c403880f1012 0x4d403580650eca 0x59403680bf0482 0x582120c7c307e6))) (q (q (w 0x114e27b83f38156 0x1d9629385711269 0x19b447881df1e15 0x2fc3e74887866e) (w 0x170c3b387e8817f 0xc3c10c8c3d0b3e 0x46c44383150626 0x9fa4c6c68709c6)) (q (w 0x1e724e3c68709c6 0xb6a570c93b192e 0x351c4e388310b86 0xad40d18c3d15c2) (w 0x4d403580651112 0x263634384e3131a 0x46c3ee8315110d 0x1e42443c68709c6))))) (q (q (q (q (w 0x1ac03288091a8e 0x138c4c68887026a 0x1e32443c7c30d0e 0x4cc08d87db00ca) (w 0x5940c481910272 0x90442c80bf110e 0x1d843eb40bf8f4a 0x193c4f84241817e)) (q (w 0x263621385f6910f 0x271e1498d610c21 0x2b862628c650f9d 0x324629381bb1381) (w 0xbf42e6887f0599 0x3c6430a887b0cea 0x325e0ed887f8c7e 0x138c3e54e2d817e))) (q (q (w 0x3a0648782b49cdb 0x35043508eab0de5 0x45c17782e9121e 0x3ccc4154ef5823a) (w 0xd9a77bc83d1086 0x18ac2448c4707d2 0x190c57086950cda 0x20d277bc06d1dee)) (q (w 0x91a785cf071cea 0x28c75f82630bae 0x1a8437586b903a2 0x2b0465c40a38d4a) (w 0x126c1b583a3064e 0x5402c80a308ce 0x3bd47408133026a 0x1f443e484010147)))) (q (q (q (w 0xb3417e8f0b0faa 0x15fc2bc81e70a96 0x76c7368dc30ae6 0x4d20e8c06d0c7e) (w 0xc6c77a82870a26 0x17ac1cb424785fa 0x114c44980a9014e 0x3c1c3c58187048e)) (q (w 0x124c3ea87d10f92 0x66431881db0c7e 0x15e40e8829d056a 0x2a605f85730afe) (w 0x3c1c6e1854b0145 0x45c0fe40a38802 0x2fc46a083230266 0xbbc05182fd1c9a))) (q (q (w 0x2a43f687e10fd2 0x18fc0f3806d1cda 0x370c2bf857903b6 0x3bdc3e280bf0ae6) (w 0x2fc2b9857f0af2 0x2632051c2411c5a 0x2a656d83c90b46 0x6a46a0834511dd)) (q (w 0x74615080da830f 0x2abc2328d651335 0x28c3e341fd8932 0x366c033878c8147) (w 0x59409981390236 0x1a1c2a78d3b1192 0x66444482b48483 0x14c464832d03fe)))))))) (q (q (q (q (q (q (q (w 0x91e099813502ca 0x86c0038b3519d5 0x1f843f482db030e 0x45c08e8a990586) (w 0x18fc32f82470236 0x1f72003c31f03b6 0x20245d4816b1532 0x904003880f102a)) (q (w 0x15cc2bf857903b6 0x1e05f80a3192e 0x3afa051c0170a6d 0x1a9405fcb3f0416) (w 0x2fc20f8d028483 0x15fc03e80ac848f 0x1e00387a4815b 0x32e2143c07512a9))) (q (q (w 0x18c46714397864e 0xdac2e682fd0ad6 0x126424e8d0b10f6 0x28dc24b44538c7e) (w 0x144e33d887b0b9a 0x3ba235ccddb0f95 0x1a1c28087a71142 0x23be20183d09143)) (q (w 0x193c57b862d19c5 0xdac2e688b492ab 0x7da4c6cce91b2a 0x39c3c34a378566) (w 0xd761ae83d09583 0x2bde3e78ac1000d 0x3cb259fc06d0f96 0x142c22780bf1752)))) (q (q (q (w 0x26ac3ea80bf98ca 0x325a5f8c54b0f8e 0x2cfc5f88cb98af2 0x2fe0bb80be99d3) (w 0x167c2da895b0fa1 0x33ae248888b0676 0x14043e187c715c2 0x1c0738ce917e2)) (q (w 0x2b8603687cb167e 0x902056c0ad0ed5 0x3a4077811d0256 0x26340fe87d08483) (w 0x2b43e484010482 0x1f1c3ea8d070f82 0x2ea056c0ef01ce 0x12746858aaf07f6))) (q (q (w 0x2b8405686948177 0x72422940ad800e 0x1f2413682411316 0x7f63e387c30faa) (w 0x1daa59fc1e31219 0x7f454a8b3f01ce 0x2b84003869501ce 0x1f3a056c859015a)) (q (w 0x2b657080ad0d06 0x342c1fd803b1b0d 0x3a4077812d093a 0x140465c869483fb) (w 0x242c182898097e3 0x106c615846515b6 0x1f24285844f1303 0x3a407787c71356))))) (q (q (q (q (w 0x1a9410d89cc99d3 0x4dc3e0811d1716 0x1f1c4d58d070e4a 0x33a41ce81fd0f86) (w 0x17bc07480ef0a96 0x2b45f885010d2a 0x2972056c00715c2 0x11944cd848f084e)) (q (w 0x273624c8aaf08ba 0x3b724a7c69d129d 0x76c1618453062a 0x4ac26289cc88a7) (w 0x39c5d484011c32 0x7cc0d187d0939b 0x3cd422e80431a3e 0x29763e48499093a))) (q (q (w 0x3bc08e812b15b1 0x5ac5014ad981d2 0x7f456c813712f2 0x152c3e187d5139a) (w 0x2b457b845301de 0x5d46694979800e 0x320c28387c102ca 0x114c3e18ceb098a)) (q (w 0x39c57b89790bde 0x1b43e580ad000e 0x25e434387ce92f3 0x17cc2824ae1815a) (w 0x297402184c503ea 0x7f479a849d1a16 0x114c3e189cd15b2 0x3bc073854b0faa)))) (q (q (q (w 0xd3a0fec68501d2 0x7f43e544538e46 0x25e4003806d15c2 0x15c79840ad815a) (w 0x4dc24e8d0b00d6 0x2b605687c483fb 0x21ea2f9c11d1dc1 0x2ec6858499048a)) (q (w 0x2b42be8c968177 0x1f3c33f87868afb 0x2b400380e712f3 0x3bc0bb81fc939b) (w 0x152c3e387c301d2 0x38e44c0850a94bb 0x20d456cc0ef01d2 0x1f1c095812d0482))) (q (q (w 0x1c31b8a2314ba 0x11144e6857d015a 0x7f43e1412d815a 0x1a042a5833502ca) (w 0x7f624c887b05fa 0x3bc0fe812b1761 0x25e43408c6b01d2 0x2b4096844501ce)) (q (w 0x1b43e5857d000e 0x3e2003c7a50f8a 0x3912056c6990d7a 0x109c2fe85fb0b56) (w 0x2aba07cc99b0e52 0x325a096c6a10242 0x119c24c41fd8afe 0x2aca112c0ad044a)))))) (q (q (q (q (q (w 0x1e4475814305fa 0x21ec32a8c188483 0xe5c19184270cf2 0x1e2c0538892872f) (w 0x359c3e08a81059a 0xca449b859f05fa 0xbbc4aa83970cde 0x78c12087c304da)) (q (w 0x138c31f800f0faa 0x3a02120c10501fe 0x36bc0d1829d14fe 0x78c17387c30aea) (w 0x90431f800f0f92 0x39c07f81050f9e 0x104c28c4241800e 0xb422183d113aa))) (q (q (w 0x122c236849106be 0xb4729800e805b 0x1f0c523878b1dce 0x11bc31987d51992) (w 0x138c248833b0916 0xb612080070f9e 0x15ac028841507a1 0x1ec1c6835103c6)) (q (w 0x2fcc31f87c9001e 0x2a54236846f0c5e 0xa746e487c8853b 0x904003802d09c6) (w 0x14620a8050805b 0x8b2016c02d0f9d 0x3b443e382418d0e 0xe4c028856a853b)))) (q (q (q (w 0xa76271829c80a3 0x3a173c02d000e 0xbf42894397804e 0x105616482c30c62) (w 0x9bc3cd44458c7e 0x5040c5805303ea 0x78c3fd892d027e 0x215c22281c903b6)) (q (w 0x119455780f8888b 0x111441045138932 0xb6003802d05ce 0xb9e003806d1181) (w 0x2fcc54a846f072d 0x2a543198bfd000e 0x203c003863f05ce 0x280414d402d805a))) (q (q (w 0x349c3ae80988537 0x15e475740998a3e 0xb9e31f868309c6 0x1a0c27188cb0131) (w 0x19b44438d668133 0x1a0c27180070132 0x2b044834397805a 0xb9c65d87f31046)) (q (w 0x2ffa173c68309c6 0xe5c1738445831e 0x862016c02d000e 0x18b432d85bd149a) (w 0x2af2173c66d0ce2 0xfec4bf439781ce 0x1f1401687ce8aeb 0xf42016c06d0f96))))) (q (q (q (q (w 0x15c41de457d9a4e 0x1f241ab808d070a 0x225c26289bd1c32 0x122a2d5c78b0f82) (w 0x32bc62e46bd81fe 0x1d762da83570b06 0x203e26f846d0911 0x3542443c091124d)) (q (w 0x6045ff489381fe 0x249e30c8496912f 0x25e63cf842f1065 0x27363c6842f0fc1) (w 0x294a1cbc39712b5 0xae2511c45d0c32 0x2f2c2a34a538362 0xc443168a5294bb))) (q (q (w 0x11a614988df08d2 0x268c4fd8ea70385 0x11a44c482a51702 0x27ee5a2848888d3) (w 0x29fe16281c91509 0xd72322c58d0c89 0x1b0e5fa86c30cb2 0x256a540c18f0131)) (q (w 0x25dc4af4ab38676 0x166440989f31aaa 0x1fc640488110fe2 0x1832408c62b0911) (w 0x268c0e149778822 0x1a6a4f9c2a51312 0x1a6e336862b157a 0x2a1255ec6330575)))) (q (q (q (w 0x32a410c4a3f947e 0x18a432d87831d9e 0x1eba3c1c5850b6a 0x23f2560c7b91aaa) (w 0x3a570c21305b6 0x11b424580ff1152 0x60c6e484ff038e 0x1e0e3c186c29153)) (q (w 0x63c28f8f091e3d 0x63c6934af789c6 0x7841c9856a9717 0x10ec28b41e18bce) (w 0x179e0e489508727 0x2bde2718b8b15ed 0x18b452985c71879 0x145a529c4e30cda))) (q (q (w 0x17b43064517888e 0x346c64a8cc69717 0x2cf25e5c4e306ba 0x25245b5833f1be6) (w 0xd2a5f8c5230346 0x62c5ff4c6b87ba 0x2ab43c787a9192b 0x1fd43f987db19fa)) (q (w 0x11942ec8bf09953 0x1f245f8c86d1aaa 0x32a4663c65f195f 0x10943834ca98bde) (w 0x17643d486e519de 0x355444b8d1308ca 0x1fcc1b989f710da 0x331a669c5230fea))))))) (q (q (q (q (q (q (w 0x32a66548cd30bde 0x33f45ff818b0f1d 0x1ffc3f987db000e 0x258c3dc4cc78fea) (w 0x1fac67e879f192a 0x334e64a878a92c7 0x27342854ce999fa 0x33a45ff8c9502ca)) (q (w 0x1f1c1578963000e 0x2ffc0b2881692c7 0xabc66389631036 0x225c00348179952) (w 0x32a43e382af0fa6 0x2fc442a4817902e 0x205c3fd882f005a 0x1f4415785ef0cbe))) (q (q (w 0x258e1778da2902f 0x27dc2ed89cd9676 0x1c943fa8a851aaa 0x2fc62f7865f195e) (w 0x1c943e08e570f91 0x7c412188d29953 0xc8c193890b0cf6 0x141428383f5084a)) (q (w 0xbbc17384c5137a 0x1f240d187250fa6 0x205c5f887c31952 0x92a173c7d10f9e) (w 0x41c34d88179902 0x84c141802097e3 0xa0e5f887c68043 0x19c4315810913f5)))) (q (q (q (w 0x1eaa34dc66d0d36 0xa5c64a80070fe2 0x201c3ee8cfd0f22 0x27ee64187a48fbb) (w 0x1f044fd84c50d35 0xb9c32187dd0506 0x355c26289fa8507 0x1f8440d89f317e2)) (q (w 0xa0e17382831012 0x1fc45f082970f21 0x201c44b80070f56 0x141c0b2824a852f) (w 0x1f1c40b869a8fbb 0xa0c1738643052e 0x2024234881a852f 0x1f3c1738283052e))) (q (q (w 0x96e12d83288507 0x124444580111689 0x47408b80e7162a 0x1e940358eed026e) (w 0x1b428384c519a2 0x11a666887a4852f 0x1f143e1829702ee 0x1f3c3e482e70506)) (q (w 0x11bc5f642838fa2 0x3a14bc48b027a 0x2d4c50842e78d7a 0x34c036844f0a0e) (w 0x39c51184991ada 0x68c28384c5120e 0xa5e6e482968d37 0x1f0235ec16517fd))))) (q (q (q (q (w 0x1af434d47f193f6 0x27ca35ec7c7073a 0x13143e288179aae 0x92c3e2488b8a0e) (w 0x1f0c35e888b02ca 0x1f3c3e882830f8e 0x222e0b887c08d7b 0x225e1ce87c30d36)) (q (w 0x243a112c6e30449 0xe41128daf0646 0x5dc193895103ee 0x5443e181a30d36) (w 0x1a6e1ce806d112e 0x2d5c106805f1c65 0x45c291861f041b 0xa9452687a50fa6))) (q (q (w 0x1f043e28ead19a2 0x12644f883050082 0x119432a890b092e 0x113c2628d2d1b22) (w 0x1b432f850b0a0e 0x225e34d87c30e4a 0xa5a234c4690f89 0x5dc2344a119182)) (q (w 0x1af4141869b112e 0x3922141c7cf0fa2 0xc1412d469b8aee 0x1734753860c84b7) (w 0x16d452a864f0cea 0x86459386748d7b 0x225e52a8ba30c9e 0x141420c86bd0f8d)))) (q (q (q (w 0x1af614188d1098a 0x1e2c0558021112d 0x5940bc89bd0f82 0x276c28285070832) (w 0x234427384c50b6a 0x863e782830d7a 0x9fa141c86903e1 0xe5c48346bd8316)) (q (w 0x1e7435e8006872f 0x217c4ff896510ba 0x1e4244bc66d0c9e 0x2ac44b280070d7a) (w 0x167c44b8397102a 0xbf433a862b0ce2 0xe5e336864f0cf2 0x2b3c1cb81650459))) (q (q (w 0x20521cbc0210f86 0x14cc0d183d51832 0x217a44bc87b0a6a 0x171c10d88971a7e) (w 0x193c309866b0b3e 0x225e33c890b10f6 0x1c3e985cf0fa9 0x141457f88969563)) (q (w 0x278c3d248978a0e 0x139c3ee889693c7 0x843e18397098a 0x1bac58143978f8e) (w 0x1041238d0315d2 0x91e23284970932 0x1f545d489ff1b22 0x19b432786790642)))))) (q (q (q (q (q (w 0x142c22784c51a5a 0x1b432f825b0a0e 0x19e23eec7250f86 0x19b432788978646) (w 0x2341f7813c95ff 0x1f243d280ab0832 0x26f470c85050f82 0x1f5457f84c50f16)) (q (w 0x5940bb817102f2 0xe5e01083970fba 0x1f764798b2313fd 0x195400389ff0fa5) (w 0x2c0e3278b5c95ff 0x21b2591c38707a1 0x1f52593c9ff0c2a 0x1af43ca4b578042))) (q (q (w 0x1af6336862b186a 0x6140738dc10fd5 0x1ee4419827f1a3e 0x1af4336862b0f3e) (w 0x23c4526819296bb 0x2d74116833315a2 0x27fc33c82fd0d7a 0x19b4316864f0cb6)) (q (w 0x2ea42838965098a 0x338a116c39716ae 0x393c0b746bd83c6 0x19b2478c16514a2) (w 0x117424b48119022 0xee41f7836b18ba 0x29461ab808d0156 0xbf40ba827f0f3d)))) (q (q (q (w 0x193c4ff86790f72 0x1f7213fc1650cda 0x2b6c11f8ad50e3e 0x1f4c5588e5b11e6) (w 0x9fc262850513f6 0x7841e8471f800e 0x40408481e1801e 0x18ac32c8a9d0916)) (q (w 0x9fc2e185c10c42 0x1c7c338866d1e36 0xe5c01087d511e2 0x29243f84021845a) (w 0x23c401084c513c6 0x26ac3d64021845a 0x8601087c6845b 0x1c6a13fcb230771))) (q (q (w 0x28ac123471f8422 0x131420f85f11b22 0x2ea4283844f0a16 0x9b4036865f04b6) (w 0x16ac3e942478e4a 0x24e46e385cf0f4a 0x91c0bb8d6304da 0x1f2421f8a508b57)) (q (w 0x1e2c70c87a50f82 0x5dc2d584c5137a 0x24e46b1824702ca 0x845ab87c304da) (w 0x2c0c5154021872e 0x843e7424793fe 0x27cc1458b288043 0x73c374871a872f))))) (q (q (q (q (w 0x36141bd823f0fba 0x173c5148a1311e6 0x1ba617789b88b57 0x21b4478cd4b16e5) (w 0x3afc4dc874b0d4a 0xc1432a817705de 0x119424c81171216 0x2abc08f812c93c7)) (q (w 0x27ce5bb8b18825b 0x140401086850f8d 0x292610a8b1293f7 0x17c438589eb12b5) (w 0x17c6283850b098a 0x34c05680631ba1 0xa5c24c8d6d0f92 0x1b438580e71446))) (q (q (w 0x512056c1a30252 0x1f243c5808d070a 0x141470c84190866 0x2cd405684c5137a) (w 0x2d43e985f102ca 0x1f1446088f4815b 0x1b43ea80ad052f 0x2b63e889fb0f86)) (q (w 0x27222f8c05f1851 0xde444d470b80be 0x2d0c29c45d18ba2 0x30ac1a281a50df6) (w 0x141c28281751672 0x27ec3ea49eb9632 0x148c73087dc9447 0x1c55887d30cf6)))) (q (q (q (w 0x1fc41cb878a94a3 0x302c38d816514a2 0x2c643848c830a0e 0x288c3d2806d0cbe) (w 0x1d421cbc9fb015a 0x97c13386570d46 0x14142fd867509b2 0x197c1cb841f0baa)) (q (w 0xe5e51187c300da 0x27fc17e875f15fd 0x2b451186551216 0x10408b84088ebf) (w 0x14cc30c84970932 0x27cc1ed81a51c82 0x10a42d185050bee 0x1e943af83970786))) (q (q (w 0x2b4036865f1446 0x8432186950f86 0x2b63e889fb0a02 0x25440fb80390449) (w 0x1f12112c1a31d0a 0x2dd4112839799a2 0x1ce44ed87690e4a 0x1b432f8b190e0a)) (q (w 0x17bc09487c3015a 0x21b41d18f1c8813 0xc847518d028ebf 0x142c28383051d7e) (w 0x142c3af84690fe3 0x19544858adb0646 0x119424b84990082 0x4a43e180ad0812))))))))) (q (q (q (q (q (q (q (q (w 0x148c4dc44098bde 0x14cc0cfc19f0c26 0x276e1ef8b7707b6 0xf54299819f0a71) (w 0x10244ed850507b2 0x67e2f787c3015a 0x1dbc5ba822508d1 0x141426c87570eb2)) (q (w 0x4a43e1806d0cbe 0x1c941e383c30bde 0x2b40cf8f2902e2 0xfdc1fc88b4844b) (w 0x190c34a819f044a 0x2b418f85010042 0x197c4f587a4833f 0x17bc0cf87c300da))) (q (q (w 0x14142588896844b 0x67c3d244098a16 0x1d5e3af849688d3 0x187c2918f2b171d) (w 0x2b6c12d87f1041a 0x45c3ab87251216 0x10428384b108d2 0x102423284970932)) (q (w 0x1f0c05685ef044a 0x834191890a841b 0x26d479480ad044a 0x113a106c19f015a) (w 0x67c056820d136a 0x190c056831f0d2a 0x2b63e885010042 0x21b437182651371)))) (q (q (q (w 0x142c7948eed1302 0x67e24c811702ee 0x396c479823f0fb9 0x8962e6860a841b) (w 0x102633a82450bbd 0x2eba234c61510f6 0x15c43e9475793f6 0x1f241ab83b70ebf)) (q (w 0xdac3ab87d513fe 0x36442328655092e 0x141c28584191e52 0x2b44fd806d0cbe) (w 0x29243904757889e 0x1a143ea476f862a 0x2cac36b817a8fbb 0x18c24a85130d42))) (q (q (w 0xdd45618a47074e 0x11942338b1907b6 0x3a541864375885a 0x1b5436987410e2a) (w 0x144e0aa812902f6 0x151c2a485270b35 0x7dc19d859f0332 0x9bc0348a670bfa)) (q (w 0x4b407c46d3873a 0x2cd437847159656 0x18c38a817b0daa 0x17f456185d704ce) (w 0x2c641ef83db0bee 0x4a421685050802 0x144a38ac65f00da 0x19544858adb048a))))) (q (q (q (q (w 0xdd424c86d30e2a 0x10b42828401164e 0x190c036865f0fba 0x4a43ab80ad0a56) (w 0x140401086850f86 0x1f7401043758f8e 0xb2c00345138a02 0x189448582fd0fa6)) (q (w 0xcec1ed84891632 0x100459387a51c82 0x1b432f8505098a 0xdd428987c3085a) (w 0xdd63ab8375045a 0x315a38ac9330f15 0x372461a8c8b0ebe 0x14142fd84c50b9e))) (q (q (w 0xd5c38a843304de 0x1f0c51181650f92 0x1c5605683750eae 0x1af23a0c16b0f49) (w 0x23d41888929056e 0x1f4c3b28007037a 0x144c3a087c1016a 0x1c5405683750f92)) (q (w 0x1d5c38a822d0eae 0xade0cc8c20845b 0xdcc30c8d130939 0x2fb41dc437590da) (w 0x117424b836b0a27 0x131420c8dc9186a 0x32cc1ab85070a16 0x26e41328e828d7b)))) (q (q (q (w 0x125c43683a30f86 0x106c6c884650962 0x141c227806d0cbe 0x34943e4850b045a) (w 0xc7c28080210c86 0x1af605686bd045a 0x1b432f8f291631 0x113c0cf4715889e)) (q (w 0x119425887a50f92 0x19ba0cfc5070e2a 0xd5c2c185410c52 0x141c26285b5033e) (w 0x8432187c30d2a 0x1af418f80ad0a02 0x843218d25045a 0x67e116831f0a02))) (q (q (w 0x5c233805b0d31 0x369c3a884970756 0x136658c84d906da 0xd8c0688e7110fd) (w 0x149c24a85411daa 0xdcc3e980bb0ada 0xe9c1d6806301a3 0x197c28284d907b6)) (q (w 0x67c0bb817100da 0x2b42da87c3045a 0x1f4c15b81f6892b 0x48a15bc3730746) (w 0x1864233846916ca 0x2dd415b8497093a 0x1c24363877f0e4a 0x125420d84250e72)))))) (q (q (q (q (q (w 0x8b40cf817702e2 0xade05685b50f86 0x18c192819d03ed 0x5dc06886791372) (w 0x21b424b83c702e2 0xadc32a85b508ca 0x1f0c116819f015a 0xa3c1e840d18f92)) (q (w 0x7043c58b1d00f6 0x41c082862f001e 0x345c3ae880f0a82 0x3441ab8cb30b06) (w 0x67c0bc80ad0b6a 0x843218695045a 0x3494116831f0a02 0xc7c28080210c86))) (q (q (w 0x8b40cf89b5045a 0x2b665c885c8043 0x346285842f19a5 0x3ab43e481d5110d) (w 0x1a1428384c501a2 0x3440b2833881a3 0x34601082930d0a 0x1e840cec18b1191)) (q (w 0x19ea0cfcba9085e 0x2d43cf422d8616 0xa3e4b2879503fa 0x142c0cf819d0faa) (w 0x67e0b288c8833b 0x6760688021033a 0x2d43e481fd0fa5 0x22c0c58142856f)))) (q (q (q (w 0xa3e5d787d5051e 0xc541188d9902dd 0x2554196866f05b6 0x1f4c0ed863f0586) (w 0xadc70c8b27098a 0x840ce828f0faa 0x1d4c69540d181a2 0x21b41ba84650dca)) (q (w 0x21b40e48a78833b 0x32e4412828f943e 0xcb632a86e8856f 0x141c2278d91033a) (w 0x17bc0f38f290a16 0x1b9c714899a878f 0x21b41ba861508ca 0x19e459e8998892b))) (q (q (w 0x125c1cf832305de 0x1c1c282877708d2 0x2f6a196c32d1632 0xeac1a28467006e) (w 0xdb46d38dbd093a 0x1254056832d0836 0xf1c0b885ef03ce 0x14cc0d38b46865b)) (q (w 0xe9c1b980ad16ee 0x109428283df07b6 0x4a415b832d0786 0x32e43f540ad8bde) (w 0x31a465c8978865b 0x364432a89f1065a 0x141c22784951182 0x79c1ce8f290a16))))) (q (q (q (q (w 0x31a465c879e868b 0x1a9c091432d865a 0x127401f84670dd6 0xdcc50f886d06ea) (w 0x5c40bc88c1065a 0x197c05682b7068a 0x4a401081e700da 0x11946c740ad81a2)) (q (w 0x148c24b889b0a6e 0xf04412836b0676 0x2442c881fd077e 0x106422788231036) (w 0x242c58c41fd8a16 0x3ca459581fd060e 0x7f2196c44f0a0e 0x1a9c75f41fd966a))) (q (q (w 0x187c2a689b8868b 0xd1409180d705de 0x126424b83050082 0x119432a890b15b6) (w 0x4a419681fd1632 0x113c2838f290bde 0x84036865f052e 0x39f2091c0ad01a2)) (q (w 0x2b409181fd82ca 0x48e5d780ad8042 0x372415880b51049 0x1f2214bc81b104e) (w 0x2dbc3e942b198b2 0x23043e882af1106 0x1224194833b0bea 0x1f244758ab905fa)))) (q (q (q (w 0xac408280ff001e 0x141c262850b0faa 0x141c2628123052e 0x2b4068802100da) (w 0x3440b887c6815b 0x31a43e04123815a 0xa5e01081790f16 0x23ac14382fd11d1)) (q (w 0x3c3c587c103b2 0x5e414b810501fe 0x34401081230f8e 0x1a1464340ad815a) (w 0x48e357881281a3 0xada0cfc685033d 0x48c58c84b10dd2 0x106420d819d01a2))) (q (q (w 0x197c2858507089e 0xe740f3806d0926 0x17bc2b285b50b0a 0x48c0cf82b68247) (w 0x1f4a0cfc021015a 0x1e2c64b81b51e06 0x67c0bc888b0b0a 0x1f5405680210246)) (q (w 0x2c9c4c687d28247 0x48e01080ad0246 0xd5c048858b0781 0x142c20c87c9033f) (w 0x10fc1e841b58042 0x48c0da80ac850f 0x2b6010812303fa 0x10642038de50d85))))))) (q (q (q (q (q (q (w 0x1a1414980d10c12 0x2512068c5b50b0a 0x2b43d241238c5e 0x3ab44908260836b) (w 0x34434282930b22 0x76446e82a681a3 0x7f655a82c311fa 0x4dc23380ef0d59)) (q (w 0x12741bd84990266 0x840f3849484c3 0x11940778b78852f 0x113c28384990266) (w 0x22541bc8d90854f 0x1d2447842b19dfe 0xc3438b871b0d3a 0x47408b861f053e))) (q (q (w 0x126424b82450a9a 0x1194258890b15b6 0xac414b8f291b22 0x1b42858507089e) (w 0x1c1a14bc1b50cbe 0x8342e7871715b6 0xac414b841f056f 0x197c2858507089e)) (q (w 0x202214bc1b500da 0x1064262849501a2 0x79c2858507089e 0x2d440a40d18042) (w 0x34614b880701a2 0x1a1414bcae11d59 0x141c2628021104a 0xac606880ad000e)))) (q (q (q (w 0xcc2196ceff1b21 0xcb43f58315030a 0x21944b2879f0522 0x141c2278f290562) (w 0x197c06888250a16 0x1c0da802100da 0xec15340d1815a 0x98409b849d0842)) (q (w 0x2f4c6c842618a16 0x278a153c61908ca 0x79c1308d91023a 0x1b41bc850b089e) (w 0x28a130c5070cbe 0x982051c9c90352 0x142c01081e7033a 0x197c03681b50a0e))) (q (q (w 0x364425889fe833b 0xa9c4378497033a 0x142c227806d0cbe 0x67606887c50a0e) (w 0x142c5c88ad90271 0x24fc56d41a9889e 0x3cac3bf8d911216 0x204c79480bf0352)) (q (w 0x142c283844f033a 0x6d4036865f01a2 0xe8205fc0ad000e 0x2fc3e380d19d3a) (w 0x3424337419d8042 0x66442f852314e2 0x6745cf89891dae 0x2fc0108507098a))))) (q (q (q (q (w 0x2adc103419d816a 0x14c34a85ff0c06 0x29c409c866d0cde 0x262407381010362) (w 0x14043218ab511ea 0x67428384c5063e 0x226405f81b50042 0xb7205fc021017e)) (q (w 0x2fc0bb87c702ca 0x1c3e980b5036a 0x23b449440ad815a 0x2b447a89ab0f82) (w 0x840da80bf02d6 0xd5c78a83bc8043 0x2b664880911966 0x2fe1f283e10a81))) (q (q (w 0x100c1e881231639 0x2440cf880f077a 0xc3c746412386ae 0x6e4003419d918a) (w 0x13fa056c765015a 0x1dac23681dd070e 0x1144083889d0306 0x1a0c2718c4f1196)) (q (w 0x6d61b9897a8353 0x205a0eec0210f9d 0x38ec3f942618d06 0x138c3418802854f) (w 0xb7677989f08563 0x1f52158c2b103b9 0xcb63e987c9164e 0x99c38f43458562)))) (q (q (q (w 0x91c10681cb0cae 0x1e1a106ce5b13fe 0x3be42aa43a1820e 0x7a42d285a31452) (w 0x315a1e1c5230b9e 0x89c57643c7820a 0x28ac65083d91c7e 0xf862e7826d15b6)) (q (w 0x39343a38e750869 0x16942d187390e0e 0xada24ac5f90bf6 0x173c6c281e90b46) (w 0x1a1c57b42b78ba2 0x1eda258c8270f76 0x91a26cc82315ee 0xe84403424789c6))) (q (q (w 0x6446a343a18f5a 0xe841238af71512 0x1e1c07384d9120e 0x2d32123c4b109c6) (w 0x2b6c39383a185a2 0x16942d18a291426 0x1a1c41185cf03d2 0x1f0a123c4b1048e)) (q (w 0x91c3ea87d10786 0xac41a281dd0f86 0x173c6c2820c848f 0x91c3ea84e30f86) (w 0x208a106c2b103ba 0x8343438827056e 0x91c0ee87c30562 0xf0402483b6841b)))))) (q (q (q (q (q (w 0xf0e15887d4856f 0x17442e78adb0929 0xd14123839d0042 0x1f0c10683c304da) (w 0x197c10683c307c2 0xd5c408420d8f86 0x1a1c3e3424789c6 0x1f52123c2470787)) (q (w 0x91c295865f07c2 0xac43e181dd041a 0x368a106c7d3068a 0x2cac1bd823f1a1a) (w 0x28a45098adb11e6 0x1f1a123c5230b9e 0x138c14b42b19502 0xac43d680211af6))) (q (q (w 0x772158c1dd041a 0x1744123429d853a 0x22843dd87b703ce 0x294c1a88810848f) (w 0x173c56082470f56 0x1edc3dd87ad0d0e 0x77427182b1053a 0xa5c1064247841a)) (q (w 0x846bd81dd09c6 0x385c3e442978f8e 0x2c9c418429d8faa 0x1f5214ec29d10be) (w 0x3b92158c1e70b56 0x173c6c287e90312 0x138c34382b110be 0x91c106829d03ba)))) (q (q (q (w 0x293a123c7c7052e 0x385c3f042978392 0x344c4fb429d8fda 0x245a158c52306e6) (w 0x2a121a2cc4f17d2 0x23ac1a287e117c6 0x124c17e83070fd2 0x1a0c27182dc87c3)) (q (w 0x60c6fb87e085bb 0xe1c45444b18132 0x245c1a281a91242 0x12c42c88451189e) (w 0x91c106849305ba 0xf8404c868309c6 0x1a0c2718247041a 0x7743d280990306))) (q (q (w 0x6a6495813e8133 0x2f0c3ea42dd9482 0x29044498142868b 0xa7614e81831d1e) (w 0x3fc0078d671969 0xa740488dc90282 0x1f442718021068a 0x360c0d387aa853b)) (q (w 0xc0418281fd1b46 0xdec47981e705fa 0x28a42e88a1315b6 0x28aa0fec5cf0a46) (w 0xdec6d18e1b04d2 0x28a42e88a1315b6 0x9a618283010b9e 0xa743db81fd0f75))))) (q (q (q (q (w 0x774123820d0132 0x226c1bd89628133 0x7f618283011426 0xa762a889cd0939) (w 0xbbc59d811712d5 0x19ec39289230bb6 0x3c8a1a2c90f1c4a 0x3afa1f0c49908ce)) (q (w 0xf8408b84b18d4a 0x7f414e855706f6 0x7f618283010a46 0x148c0fe83230145) (w 0x2cec70840a3868a 0x7f66a489f70562 0x2e3214ec8fd1539 0xdcc0fe82b180c2))) (q (q (w 0xbf46ab829c83fb 0xa721a2c4e30d06 0x355c6fb87e10636 0x341c1a284e30d06) (w 0x83404c824703ba 0x173412c8ee2853b 0x232c0b2867b0652 0x1a0c2718345053a)) (q (w 0xa76123820d03ba 0x384a1a2c4671ab9 0x28a1f0c3731a92 0x4043b540a383ce) (w 0x20d455a88eb001e 0x7f41348857102a 0x7f60f3802105fa 0xdec24a8b671b3d)))) (q (q (q (w 0x385c56d8a13169a 0x1f542e785d11452 0x79c01080a303fa 0x4741bd89f88147) (w 0x83405187d0823b 0x26604c829d048e 0x1a0c27187830f09 0x83404c81dd1cd6)) (q (w 0x26da051c7d30133 0xb405141fd861e 0xb666880218042 0x8363378ac9057d) (w 0x82123c02d0f49 0x9860ee84e304c2 0x1f1a134ca4d0fb5 0x77401084e31cee))) (q (q (w 0x1ac4e981f6853b 0xb040cc87c9092b 0x98401082470f86 0x90c0e94247853a) (w 0x1a9435486eb0152 0x9b420086fb1316 0x4d408b87d10faa 0x1f0c3e48e6f00d6)) (q (w 0xa7412380e70f4a 0xb4051854b04c2 0x18cc1a8820c8153 0x138c54a8bf30c56) (w 0x1f044ce878a83a7 0x4e4032820d9252 0x832123c0e71b86 0x370c3e1824702e6)))))))) (q (q (q (q (q (q (w 0x9843d281d301ce 0x2a401680210146 0x3ab2016c29d03ba 0x3bac05140a9842e) (w 0xafa016c02d0042 0x316a0e9c66f0a7e 0x77401084e30786 0x78410c420d805a)) (q (w 0x196c32c85c10b86 0x149c64986710c42 0x40408483c30f8e 0x77401084e3041a) (w 0x74a0f0c0a3005a 0x22745f9862b0c66 0x9a20e9c4e3020e 0x8363d48d07054a))) (q (q (w 0x3a123ca4d0f4d 0x196c18c89d115be 0x18fc15282190fb6 0x149c3d4820d1a0e) (w 0x3412106c0a3005a 0x1b9434e8247023e 0x91e2a5823710d2 0x19bc2cf853b1599)) (q (w 0x72412382190cb6 0x7dc0f8806300b6 0x1eec136863f054a 0x138c65d80a30a4e) (w 0x6f40df820d0332 0x83424a8021005a 0xb040cc81bd037e 0x840e984e31976)))) (q (q (q (w 0x74e01681dd03c2 0x18fc0f0c2a50591 0x24a4123c1e3041b 0x1f24051802103a6) (w 0x74c76b802083a7 0xe341db41d3805a 0x203c080800f19ee 0x6fc0ee84e31516)) (q (w 0x150405685c30042 0x74c3b283570ae2 0x86051802d0a4e 0x28e667802d8fae) (w 0x28c2cb8c050b31 0x2b631d8a3e8147 0xb20e9c177175d 0x5e45ef41dd9bb6))) (q (q (w 0x19f452280a284c3 0x5e43c54269805a 0xd464858a2c853b 0x28c17e8aa1000d) (w 0x1f0c4da89308787 0x1fc0d443c38786 0x5fc3e08c0f0286 0x10b4130878b183e)) (q (w 0x9a43e783c30faa 0x1f1a0d4c7c9005a 0x28c01686371806 0x28e0168ddb0352) (w 0x30c20d4c3411295 0x382c16142618346 0xf0e0438e6284d3 0x2fea24ac46b0941))))) (q (q (q (q (w 0x2ef400744d988e6 0x14fe6628c468a77 0xf2c22485ed1b41 0xf1c244454d8426) (w 0x249c5e843c78922 0x129c27d83988acb 0x188c2e44599894a 0x16ae01087ca8b4b)) (q (w 0x1b43e645c980da 0x2074010881e8ba3 0xf2408a8af88beb 0x16ae2d587cc8bff) (w 0x196e0b981690f19 0x196c3ef81670f25 0x1abe02782cc8d5b 0x203235ec6871e11))) (q (q (w 0x20aa361c80b00da 0x92a363c79700ce 0xb6c19a46e99192 0x1f2a384c989037a) (w 0x25bc16141dd83ba 0xb6c1998ea70532 0x34ec4c48687037a 0xbee6d482fa8e2b)) (q (w 0x39dc271850f1076 0x77434387150dd2 0x202c03289ca8dd3 0x1ec43cb87f7107e) (w 0x30f43808b448e3f 0x7240f2871f1bd6 0x190435982c90426 0x3400586e90d0e)))) (q (q (q (w 0x34ec0ee87cd055a 0x12861c184a08017 0x11ac6f7810b1529 0x2c3e587cd0e3f) (w 0x19c2005c6e903ba 0xe4a374c6870b82 0x13cc5e5439389e6 0x4e2393c46b1706)) (q (w 0x1c9c3e6474182ca 0x1f2c393c6870d7a 0x1c9a005c1dd0016 0x7743e6472783ba) (w 0x3441f48a5283bb 0xfa41e847498d0e 0x1d2438f8da909e6 0x1a1c39381dd1bd6))) (q (q (w 0x1aca005c00b0d7a 0x1f2a0eec2a5173e 0x19040ee400b8016 0x394187814c83bb) (w 0x19041568473058e 0x143c2e2867087d3 0x12922e2c4a9094a 0x17142538e0b09e6)) (q (w 0x1a1c46486410d7a 0x82402981388b8b 0x35841e884a90b2a 0x19ac0d984e50b86) (w 0x17143158ab90cda 0xb1c35982c90656 0x59412a86411992 0x153c1f489ad1192)))))) (q (q (q (q (q (w 0x12921f4c6bd0d0e 0xfa431686330a22 0xfa634388c90c82 0x153e20183e507a1) (w 0xfa22cac34116dd 0x2c23a81dd021e 0xfa672c8676821f 0x1e922e2c40d0c19)) (q (w 0x2c03687cd021e 0x1c7e2e8800a821f 0x25b2250c4f30941 0x1a1c46a4727898a) (w 0x2c23a82fa8e93 0x37344be42fb8e3e 0x1f0c3e889ad131e 0x1ea46e687b68ea7))) (q (q (w 0xbec3a987ab1d92 0x1c7c087800b09e6 0x1af427283d1098a 0x3b2448387c485f7) (w 0x43c00582fb1cee 0x1aaa3a9c7d10d0e 0x1d5e33884810b3e 0x1d4c3fa87fd0682)) (q (w 0x39dc00586871d92 0x1e2a17dc10f05f6 0x1d7e09987539b6a 0x4e44d9893b0fe9) (w 0x1eec54986d28ed7 0x1dac3d487af0f12 0x9040b281911976 0x1c54764871f0e92)))) (q (q (q (w 0x906005810f05f6 0x43c17d87150f89 0x59c568878a8e93 0xfc1668aeb0556) (w 0x4e409a81f50392 0xc2c61c478384b2 0xcdc4b987828f0b 0x25c40d0847f08c6)) (q (w 0x1e1e4b981348f07 0x2d942e18a970fd5 0x170e18a8aeb05b6 0x1f241e883f51031) (w 0x186423085c30232 0x120c23f86c10676 0x1e1c4b881990342 0x1af434387c30f06))) (q (q (w 0x1394262871f0c82 0xbec38a82411d92 0x1d24005806d021e 0x5940c8876a8483) (w 0x1c5476487a50482 0x906005810f05f6 0x387217dc4e50dd1 0xf441c984a1098a)) (q (w 0x1c5476482fb0b87 0x190408786bd0d0e 0xbee00582410e3e 0x1b0607388f51359) (w 0x343c3ce89070f21 0xe2445d87fe8dd3 0x18ac63b471586d6 0x1bac38a84a70772))))) (q (q (q (q (w 0x15402e81150d4a 0x1e3c09c813300a6 0x39dc37487fd054e 0x1b042e184e5088e) (w 0xc7c0b2819105f6 0x190408786bd0d0e 0x2e005871f0482 0x375202ac4f317c9)) (q (w 0x1541e8410f80ca 0x1a1c0058a2f00ab 0x1e9438f82410d7a 0x63c34383b48017) (w 0x2c3c0a242418016 0x9bc0a2c51d0816 0x213c3cc843b1b2e 0xa9e3fc83d1101a))) (q (q (w 0xa9a02ac18f00a9 0x512153ca2f00da 0x20fc547843b0346 0x34ec15383d10fee) (w 0x28bc02a86c3088a 0x90412584e30d7a 0x2324005818f0d0e 0x15f4005818f0d0e)) (q (w 0x63c35e8687145e 0x297c22c40558016 0x63c3438d270a3e 0x2c69d844500aa) (w 0x23243848f10828b 0x2fdc005818f0d0e 0x51427188c91a76 0x1a1c005818f00aa)))) (q (w 0x173c13785fa8017 0x5163108ae480ab 0x12ec27e42418cd2 0x19ea125c4a3094e) (w 0x4c09942a78baa 0x2fb826e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1139537711398584407),(5,16980385985),(16,139102516093015),(19,13221699717),(21,125355601207437),(22,139104865656919),(30,8412530502476195242009),(40,74357461319989074437668999),(42,508963388110741521),(54,712789),(55,1315106069458231300),(64,92918531629193),(76,9335088446317437706327),(81,9335079439123485098071),(82,44863027004546143139845368848773611526),(84,1153060609002799291),(86,9187280246072656191561),(88,549707644132965457774102315142),(90,925799),(93,4132530087506586288132),(94,4501496501875354517541),(95,1044961022799651021),(98,64986330637898063820193927),(104,1139543209829376169),(106,9445872512250003497128),(113,14161494171),(122,8892407130296810021038),(123,418877101442646084),(124,119687825511375798970826793),(134,9076870067983295496291),(135,184664628830322705),(137,1071984270166769830),(142,495452589698260999),(145,76473118411316922678583449),(150,1787976885721096196),(162,16846086342),(165,8043649699386536173714),(171,74357793388417197140197542),(175,67102983767833649421090950),(183,86871083065377),(191,88520953937936),(195,454903698095767557),(206,8560329687829369372808),(207,8449568166842304110745),(212,4612194980717128228937),(213,88255311515560969450618884),(215,10773389486384832880644),(218,3800421132488487018521),(232,3025504733163744821267),(233,1080917241782345753),(235,1013432526336262303),(238,118210453479593),(240,16510263462),(244,508966138433806377),(247,436892599463755784),(254,137451907014810),(262,15503630502),(264,220455974060076),(270,9076843046387410583687),(274,8892393620597372223599),(278,7382360095),(279,62870636653088118829883534),(288,9445872506202152952006),(291,15503630471),(293,9076807008792956420254),(298,139104932864215),(301,35737282355232),(302,727946524651288886296765857798),(304,3726683702386955296809),(308,1035941177416278206),(309,132506252427473),(319,65894131933376791251583111),(321,88859811093664354722414601),(323,981899631423725713),(327,6912925769),(331,109412614987874),(333,8855301951524279926928),(334,79171347292193),(337,436884899660726280),(339,7583948862),(344,454903699236659205),(347,1044949476249731207),(353,1556646),(357,16510337205),(363,83568588398613),(365,12953575596),(366,117108727029894),(369,1108009767241474203),(370,113260906021007),(371,8117526774611822297220),(379,288262265478955052),(381,17593863946245),(383,19647369056666438735020036),(385,1567320846489067599),(392,106115691282591),(395,106113543643272),(397,12819202207),(406,131956832010327),(418,5838675987),(419,1157557610485874752),(420,490927547648213038),(424,508962287391113247),(426,923348437818286213),(429,8560320698774204096645),(430,1031444175731146949),(442,1324114921134825512),(456,9076798001593970188423),(457,9445746396616157946057),(459,14295441460),(464,901179),(481,117111478493317),(482,62129655119919),(483,574473397349116151990498689177),(484,224306412503116),(496,255045269985431148634170245124),(500,60480052248614),(501,13221855373),(502,9445872512250809188533),(503,66800826099900788803485832),(505,8191286718314249969809),(510,495443793135919174),(511,136905708085417),(512,62128246087753),(516,13503566162689427882047),(522,135255433723991),(533,563003284902903825),(539,6815166954715201037145109479039009),(545,123709689569425),(549,68727060881470),(551,6510190624),(553,14315123807345938309124),(564,1648379043114541134),(579,125359158239381),(586,1108007568553976006),(592,9076811512392852299977),(593,14899929286),(596,123709488226505),(600,2398315445652467793924),(608,8191322730618124664967),(609,76171403451734880096239771),(620,74357424422001727719497865),(648,1139548159779528865),(649,62871559102898836952203396),(651,9445746397716005101769),(658,213861857525859),(662,22542538678277),(663,4501460462632102674469),(669,8560226109437932355718),(671,67708074105658291420119173),(674,633898146602654639921045250224),(678,72846340956972236735357093),(679,130306759336135),(688,9076883578784056991945),(690,463918595811434566),(692,1026937826452086931),(698,33854018585800178959499308),(701,990909029164556421),(708,136905708314793),(714,486445391383535689),(716,74357424376962982666821766),(722,76171440408285519812329668),(725,139102583201876),(732,8892375604550803300525),(738,77380144848943670346965168),(740,16979533911),(744,1753173),(745,508963388110798895),(753,8892375605646690926751),(755,752156666665238569),(760,15089828488003660734473),(761,391835709717291015),(762,9335016377178527531072),(767,27203708975695270909239300),(802,1153058410315260105),(809,563000537063768090),(813,711647910324084761),(814,2056254),(819,8560320698775479427205),(825,463926292661289037),(844,213856219611140),(845,9445818460256972906672),(846,216055242866692),(847,222855504085979434330626260996),(848,218254266122244),(849,213858904293420),(850,222652312633348),(851,3318039),(852,224851335888900),(853,59380406575172),(854,864777999537676313),(855,1107994922492248199),(856,3318025),(857,135252883685548),(858,4095668111911504265268),(859,67076719501344),(860,139104932864084),(861,3318031),(863,3252501),(866,7382507553),(867,7822320286348798533641),(868,140754468831411),(869,3350807),(871,3318043),(872,3350811),(873,5030631862141673035567899817091089),(876,3350817),(878,3252517),(880,3350821),(881,26391030702085),(883,3252519),(886,3350823),(887,1787960941393371154),(888,216057927548972),(889,217707194990636),(890,4612091385279905439790),(891,222105241501740),(892,224854020571180),(893,454889953395154949),(896,127008023158985),(898,213861052039244),(899,216060075294796),(901,238713322386694149),(903,3763586205431351590988),(905,3350845),(908,1031423831544316038),(912,15503704236),(914,532539),(915,121501739540500),(916,1783487578738401321),(917,3318085),(919,3187015),(921,3252551),(922,3318087),(924,222657145061452),(925,218259904036963),(926,68725987041312),(927,224307217989731),(928,88512363921416),(929,136905372737705),(930,37936372719621),(933,3318097),(935,35737349513248),(937,86871082541081),(939,77380587498685013277835284),(940,3318109),(941,62129655259183),(942,9335137994715606622356),(943,711647907639640084),(944,16711999657),(945,1035946125889519784),(946,1040457422299799716),(947,486444288650321940),(951,127006546321553),(954,16911966261),(957,8892362091552025682056),(958,1044962122311188646),(960,14429962421),(962,67077792981023),(1024,88859811116179601865359365),(1036,27203967239142594794635270),(1068,1736791),(1073,106115020169364),(1078,56630687973449),(1079,56630687973455),(1080,84122438606985),(1081,1024062),(1082,67627549253702),(1083,68725181653069),(1084,4612194980716322824228),(1085,679998),(1086,110511187443849),(1088,508967237945114662),(1090,328780366661992465),(1092,5838888982),(1093,86867928686625),(1094,1085493418036633764),(1095,99516071190662),(1096,959382182841196677),(1098,47833453682713),(1101,60480052568134),(1103,33854018585810625662386222),(1105,3763397025106856566790),(1106,140754200109225),(1107,454910297179234340),(1109,8707894651363880632489),(1110,14429962418),(1111,127008023134409),(1112,1024110),(1113,901203),(1115,990909030104408265),(1116,8389509182),(1118,139104932995273),(1119,563003285440184340),(1121,16577372308),(1123,990909029768831124),(1124,140750441750688),(1125,9445818456959310438560),(1126,9150274193224595308596),(1127,4612194984565687418948),(1128,1153060609002873052),(1129,3320765255823988736044),(1130,17181909207),(1131,2097401),(1132,117110136447129),(1133,14295670931),(1135,1153054008711561385),(1136,968384434159108228),(1137,16510238783),(1138,120960709206164),(1139,67077793480751),(1141,12752068743),(1142,106114214781063),(1143,119860794851527),(1145,7584145470),(1146,1482900),(1147,105015844151461),(1148,1153060609002799309),(1149,12013584516),(1151,62129655570512),(1152,9297843613625530097688),(1153,42540184495352216030265569345459986601),(1154,56631627382820),(1156,123709488152735),(1157,745534),(1158,1728678),(1159,507955),(1160,7010483411371183726734),(1161,9445872500154973159629),(1162,46733808001044),(1164,131407076188334),(1165,70126147164364328548991125),(1166,981901830849675412),(1167,67623522172948),(1170,14429864102),(1172,117110136283270),(1173,959350843269759108),(1174,117108257235078),(1175,905311496300560529),(1177,110511657263249),(1178,8560320698775009566884),(1179,35737349390367),(1180,53330676416543),(1182,2292135137996457148764911801876486),(1184,30226466255621554296102916),(1185,12148048020),(1186,9335097462319832735945),(1187,9335097462319832735908),(1188,463926291520200745),(1190,454917444139106381),(1191,30829121195326570865147908),(1192,454892702644117542),(1193,12013912236),(1195,8389492828),(1196,9335160511064878760114),(1197,486444289657053225),(1198,508963389319077961),(1199,360328107062009881),(1200,4169401049959085973529),(1203,995351048691007561),(1204,67626139820052),(1207,140750441799847),(1208,414377898519330836),(1210,454910296508121096),(1211,77380144848951916751347888),(1213,328801260268757017),(1215,33854018585804027250196524),(1217,563017029805252677),(1218,135252682326188),(1219,250093509938992619872183500836),(1220,1482916),(1221,328789163828887577),(1224,4169401049959085973511),(1225,15369412781),(1226,8993669139),(1227,563009333223923732),(1229,217709342736460),(1231,382843355278901268),(1232,382835108740366361),(1233,12148162693),(1234,136904701436071),(1235,29139474219027),(1236,1139547611433074881),(1237,105559626096665),(1239,900799097895395409),(1240,1482773),(1242,83569393803297),(1244,4501510013223724130348),(1245,14905478154053499658272),(1246,139103053717710),(1247,1139527817807642820),(1248,8560320698775009263749),(1249,108312969494662),(1250,328785314934104086),(1251,77380587593332631719649449),(1252,238708374114467845),(1255,3726571094801937383449),(1256,1126035161941188755),(1257,131945757810729),(1258,62870046267194771252543621),(1259,10268868641),(1260,37783101318059662709833774),(1262,33551713343925724385755180),(1263,116556621946973),(1264,135254830145749),(1266,8188207151),(1267,8302025743298779676831),(1268,67625669918740),(1270,130299712094256),(1271,118211795779732),(1272,8187813919),(1274,113260906135695),(1278,508946894765105169),(1279,8188207207),(1280,105565935476894),(1281,140750440611856),(1282,9076811512392852299974),(1283,1040455223679312073),(1284,135254360244371),(1285,14430027923),(1286,563009333827960868),(1287,68726255394893),(1288,66498779297091501177864244),(1289,60480052568102),(1290,125356876406952),(1291,135253286338695),(1292,12147007509),(1293,131957435981998),(1294,4095641104608263618604),(1296,1071984270167023791),(1298,14647106647829904506884),(1299,91819959591047),(1301,62129655570480),(1304,1153054008711315615),(1305,9445746393866908729503),(1306,9445818456958974943392),(1307,238717171281338376),(1308,1564797),(1309,563012082606833700),(1310,1049465721200459954),(1312,10738671749),(1313,16711999717),(1317,140753663172768),(1318,127005539819679),(1322,1153060609606951141),(1323,9076843046387410083975),(1324,3136320334185749331972),(1325,62129655373872),(1326,584376917884796161217141293220),(1328,77380144857962415681773744),(1329,130303671771268),(1330,8892371100950437871782),(1332,15503605895),(1333,495452589698654246),(1334,1031423832416747653),(1335,16510263471),(1336,139105066721452),(1337,127006345150639),(1338,15503704245),(1339,8560329696077853819015),(1341,62129655373895),(1342,901159),(1343,74355948470745069173530697),(1345,56631627399206),(1347,8389140511),(1350,16711950529),(1352,116558434312327),(1356,12953370783),(1357,1130533264211607716),(1359,9298185943824139460677),(1360,16711663797),(1361,140754200363223),(1362,17181909224),(1363,16712007895),(1364,16711663794),(1365,16711999689),(1366,463918595274170393),(1369,887268506998317097),(1373,9445818456959444811983),(1374,14161453204),(1375,77380587593334830742765630),(1377,508960089106317320),(1378,508960090381459488),(1379,815207064065974345),(1381,31131979875570177766735876),(1383,9445872501804106162344),(1384,106115355779217),(1385,106114684551231),(1386,1837530776884428881),(1387,499953440211329074),(1389,901211),(1390,1837530777756901457),(1393,508967237811044429),(1395,4612194978517299568672),(1396,558478243121184812),(1397,3172975101312455720964),(1398,37480722248671019093557292),(1399,50583642480660),(1400,1071983720276877513),(1401,135252883685535),(1402,1008928926910283980),(1405,15089819475306847854613),(1406,53332421550148),(1408,53332421550112),(1410,139103322218702),(1411,70126184003803232857030790),(1412,633901768398830479986183807017),(1413,382823562593116179),(1414,25692551701197325070286852),(1416,508960089911697440),(1417,869299194170695825),(1418,3099287203109908037636),(1419,14831853600),(1420,4575211414528975290444),(1421,118211393142943),(1423,4169419068205819101221),(1424,3726625152843020312601),(1426,1112516666678870180),(1427,62129319895113),(1429,483359),(1430,14647097623035846582297),(1431,68727060865116),(1432,8187682863),(1433,401455),(1434,59),(1435,33853465129440271045066768),(1436,33853243727977340482420752),(1437,56631627014151),(1438,37480832969667857997201452),(1439,15503876231),(1440,1040453574143418569),(1442,1067478469435760772),(1444,167679415926828),(1445,33852284393686771224117264),(1446,7382483003),(1447,990910129817288852),(1448,981902929958609095),(1449,25390246441303524251942918),(1450,240186060173064955812898922521),(1452,14899929301),(1453,1107994921686679684),(1455,68726255427661),(1456,2662705),(1457,33853944789827131569438764),(1458,56631425687559),(1460,382828510462550021),(1461,59380540940324),(1462,210467337800197694562903515161),(1463,59380540940356),(1464,141303956119616),(1466,1819489987478298665),(1467,55531578957860),(1469,96114104160348151795269662),(1470,1085495069049110703),(1471,140750441808047),(1472,140750441808031),(1473,14899929298),(1474,118211594494087),(1475,3320765255824458498092),(1476,563005484866117705),(1477,633898146602645627224366383278),(1481,9445818439365110784145),(1482,14899929159),(1483,8560329699926614810760),(1484,8892371093253386739848),(1485,132505782591689),(1486,8412674679794329354372),(1488,138553499295951),(1489,1153060609002873019),(1490,53331616145440),(1491,436895898267099168),(1492,62128917127200),(1493,132504104681649),(1494,8560329703775375245478),(1496,131954817900576),(1497,86867928424473),(1498,968391031363379333),(1499,8560226111637156855941),(1500,68726725247067),(1501,127008492937417),(1502,1044949476249747589),(1503,70126110207823587592184006),(1504,7382507551),(1506,959382182505652371),(1507,8389533799),(1508,1040455223410417817),(1510,12027664488512367419431),(1511,277331515718200808123054522372),(1512,56631426162767),(1513,463924644199129120),(1514,37782363340203724858834988),(1515,1013431426489106636),(1516,123709890928846),(1518,136905372541121),(1520,53331213099025),(1523,9445746389468392456351),(1524,1035950524204638342),(1525,563012083211083824),(1526,905307647540011140),(1527,110513066606745),(1530,9445872513900143747292),(1532,1035941177416278153),(1533,74357424422001728391020681),(1534,1107983375136882823),(1535,139104395731104),(1536,815239503753126021),(1537,139104933036225),(1538,16980582641),(1539,14430027942),(1540,136905708314825),(1542,1035950523265114246),(1544,508963389319012425),(1545,815235655193903236),(1546,87971199066247),(1547,2028451434957481429006789376000004),(1549,869299193298288785),(1550,68726389661769),(1552,1085497268072390820),(1553,135254360367302),(1554,139104932782273),(1555,8188207183),(1557,27204041026120539168776196),(1558,161084493905996),(1559,1031445275377049801),(1561,563012082338537545),(1562,1031445275242807497),(1563,106115691356337),(1564,67077793103919),(1565,1035932379779498118),(1566,1153060608667295957),(1567,77380144848956865694474416),(1568,140752589430929),(1569,9445818456959444656288),(1570,9224480049372071608498),(1571,120960574963845),(1572,8449631216137508806790),(1573,108314043252870),(1574,62128916783121),(1575,9445818456959444811977),(1576,9445818456959310471328),(1577,35737349382161),(1578,127008023134406),(1579,70126147096801536703266948),(1582,1031441426750709908),(1583,626470506219336877185846263984),(1584,135254360342735),(1585,123708011389076),(1586,53332488495129),(1587,905310946544746641),(1589,11953981098307493601284),(1590,117112082899092),(1591,292768063391268881),(1592,122060220784775),(1593,136904097587413),(1594,131957436178606),(1596,9335137999112780685444),(1597,1139528917520589001),(1598,869291496649777305),(1599,10805321820),(1601,53332488216601),(1602,8560329692229227577479),(1604,1031445275242733716),(1605,8449599694788474871961),(1606,123709488226439),(1607,1031441426146295955),(1612,7674750867053080682629),(1613,8781695141207319584934),(1614,9445746397715199697049),(1615,77380144848956864352297136),(1616,508967236401635369),(1617,127008023060627),(1618,8892362086054467592393),(1619,1062977070777794597),(1621,64987400661665223802036359),(1622,135254830178519),(1624,8892375602350102446216),(1625,1031441426146336915),(1626,110511657263239),(1627,130299711848496),(1629,1139543212245655772),(1630,118210252128422),(1631,250091091644622525645818544165),(1632,91816133935174),(1633,4501446951832146714645),(1634,1008928926910234782),(1637,14429528199),(1638,1008928925903593630),(1639,2040040),(1640,14295670937),(1642,16711983305),(1643,139105000063069),(1644,1837521980522930254),(1645,110512261300377),(1646,7859249834636969386117),(1647,71637415128354257066598598),(1648,31133160660864922755940356),(1649,127006345150630),(1650,72241878047169870420320452),(1651,10847149439983603220486),(1654,1783494178157273166),(1656,7584145499),(1657,110016271317448632945680421),(1658,119859586490514),(1659,123709689569481),(1660,113262449524879),(1661,67103426629303556990189710),(1663,47834258989081),(1664,1013427028241260745),(1666,47833118138390),(1672,118208238657671),(1674,1031442526463664276),(1675,9335137994714801275044),(1676,490936345016475718),(1678,722987208486467894123423760388),(1680,8560081978854747472005),(1681,16712081639),(1684,222108932644917),(1685,12839492372788973043793),(1687,14026547232),(1688,77380144848956866029813934),(1689,9335137996365679403184),(1690,1139534415213011092),(1691,1157531218247622792),(1692,14430150854),(1694,62128917176352),(1697,463893304023654407),(1698,9224480048822248685746),(1702,558481542058721317),(1703,1049450876786745509),(1705,558481542394265637),(1706,495452590638293065),(1707,1153060609002799277),(1708,1324083581899038729),(1709,207996898847158476719700115462),(1711,116560313360519),(1714,508962288800735305),(1715,88520954478622),(1716,99516540985491),(1717,117110136520857),(1719,2064446),(1720,6644490262),(1721,117110136406169),(1722,1080973868241920017),(1723,62127776063527),(1724,7583981647),(1725,1157564208629153856),(1726,8892371098750475092164),(1727,1728702),(1728,1040455223410417811),(1730,60478978252825),(1731,30830486416546749686530052),(1732,1139547611097530583),(1733,240187571441019956135555612716),(1734,139104932995287),(1736,37480131907821365780660300),(1737,47834258989063),(1739,8412679160296561352741),(1742,307043285439372167850207330377),(1744,8892402627796626940069),(1745,2140029502325107515398),(1746,508967237542551600),(1748,14899929235),(1749,224305472921662),(1750,9445872506202421362892),(1751,454892702778335252),(1752,16980582593),(1753,1153060608667254963),(1754,86863633391633),(1755,116551789518869),(1756,436889300593090577),(1757,3542193746401240399948),(1759,4169401049959085973521),(1762,125906229338245),(1764,990909029500002437),(1765,8117526773515532419205),(1766,3726656680787848798228),(1767,436871705521192977),(1769,436899746758729745),(1770,139625333820366856),(1771,382835107062530056),(1772,136904567349449),(1773,139104932864213),(1774,22972247214602081519443974),(1775,8301994206003068993669),(1776,9445746396615688069265),(1777,549493036447842323),(1779,117108257218696),(1780,35737349382169),(1781,1139534415213011140),(1782,120960709206149),(1783,1139534415213011077),(1784,14899929254),(1785,6778798125),(1786,224854490390574),(1788,31131795439656287464644612),(1789,3800484189480675614761),(1790,436884902143983641),(1791,161082346160172),(1792,68726725238869),(1793,16577372324),(1794,328789163828871193),(1795,4990042279903893563866238705410196),(1796,1108003719927357575),(1797,1035941177416278183),(1798,454911396825079828),(1799,1212468),(1800,162179173105668),(1802,309518561313305554164793163820),(1803,508963389520404553),(1804,62128917282889),(1807,1035941177416278159),(1808,454910297112125460),(1809,6678284360168126455881),(1811,222852783928994738480156295172),(1812,8188125263),(1813,802210535703367721661031981077),(1815,56630956449865),(1816,1153058410315161801),(1817,454899299512557576),(1818,454917444138770437),(1819,16510140467),(1820,436891499951816712),(1822,7382507579),(1825,283753167957860360),(1827,62129789599789),(1829,563017031214809165),(1830,222105711403052),(1831,140750441668761),(1832,508946893221715985),(1834,1040431031671529621),(1836,67627347927078),(1838,33551012273072582468943916),(1839,558481542058721324),(1841,117108257128581),(1842,62127776071725),(1843,8191250673024489439367),(1844,14647097629632178044934),(1847,391835709247488007),(1849,319778115947659271),(1852,123314603001751481291939888),(1853,1139532216391082190),(1855,88521356869648),(1859,441403896880578610),(1860,8389255239),(1861,9445872508951535886529),(1863,123705729687700),(1864,68725315878991),(1865,283753167957860388),(1867,139104060407918),(1868,15503728812),(1869,1040437628741451942),(1871,1085497268072390852),(1872,4575080789796601602094),(1874,135255970693286),(1875,9445872508951535820977),(1876,15503630489),(1877,7583809583),(1878,1153060609002799278),(1880,132506252222624),(1881,508966136890007593),(1882,8388993063),(1883,4501469474229873811500),(1884,106113677393950),(1885,106113677860894),(1886,1044962120431427623),(1887,222105711321134),(1888,8264952076524132671509),(1889,9298194932881452474438),(1890,79169199546393),(1891,8855247886883912065045),(1893,8412526029114077519893),(1894,77380144848953015792959657),(1896,123705863905344),(1897,292756517445337105),(1899,15369412777),(1900,10847149441632870662150),(1901,16711983176),(1903,20605326119331164229889256190248321065),(1905,77380144857960215047700649),(1907,123705863905296),(1910,328785314934104084),(1911,1026880092225478676),(1912,130303201681506),(1917,328789163828887559),(1918,14905230449475850674213),(1919,50033617788953),(1920,16106971198),(1922,328780366661976081),(1923,328798508603834385),(1924,140754468741339),(1926,62129789337645),(1927,238718270792957957),(1929,217714912608302),(1931,135255971094694),(1938,19647000108274715417690116),(1939,391830761445163027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa621dac3151159 0x31b214cc215042e 0x24a4245443b8c66 0x111e26483c8888b) (w 0x4dc01c803b0aad 0xab407244599676 0x207a25dc47301cb 0x170e2fa857d80da)) (q (w 0x16ca334c4310da5 0x2b8a343c6f90ee6 0x1a2446b46bd8852 0x1b0e1558baa8d83) (w 0x235a374ca27001d 0x26c409c47098d16 0x1b4010883c8e2b 0x98430c8e208e3f))) (q (q (w 0x1d262da8c2084c3 0x129a07bc3db01ed 0x19043b5cb59181a 0x17042a3478388d6) (w 0x17060768e688a8f 0x3b43c3c46308fd 0x1e3e38982f88f13 0x103c0ae479199b2)) (q (w 0xe620afc4a302be 0x2d2413943998806 0x1e7607982608f2b 0x1e7e2aa8bcd0aa5) (w 0x265a3d4c4c91771 0x62451947ab899e 0x1f6e26d851a8f77 0x1a923eec0390269)))) (q (q (q (w 0x375a3f8c0eb01e2 0x5ac5d447f380d6 0x1a3634686488feb 0xd0471082b30a71) (w 0x1ffe1528a6c8ffb 0x38da401c5d51161 0x115c6f048078c82 0x414246480b8d1e)) (q (w 0x31b46a7848c901b 0x2046453847c901f 0xf86030805907c1 0x1094409c4d10a19) (w 0x8a41188d30902b 0x6245f348178426 0x15ee019857a90bf 0x1502434c35718ad))) (q (q (w 0x21a462e487f8b6e 0x220e27c8cac90d3 0x221e019802f0919 0x254c359489388d6) (w 0x103420884a2912f 0x16401f81369133 0x18f41c78a04913b 0x15ee5ec857a9143)) (q (w 0x22a623584db0915 0x1df2456c4e118a1 0x11bc5e248b58a4e 0x23061ea834e9177) (w 0x3672462c5810c99 0x13bc65648dd883a 0x23c627c835c91d3 0x3622406c3591019))))) (q (q (q (q (w 0x37c00748fd8b1a 0x145409f4907805e 0x31ba48bcabd0916 0x16fc64f416d82da) (w 0x146c2208bd69243 0x248e2ea8bd48883 0x249e3988cf10e0d 0x278427c8b51094d)) (q (w 0x42a27cc46b18f6 0x13bc13549318012 0x198a135c51b0a3e 0x2f5a26ac9d909aa) (w 0x9ae1358a35115a 0x34e228dc0610759 0x1b0c199493b872a 0x24fe21685f68d87))) (q (q (w 0x1e7a4a5c63b15e5 0x99c2fe4953924e 0xb8e17184c292ab 0x37c25284bd0c69) (w 0x258e2db8e9e8987 0x1a824b2c6410955 0x314a4b5c06100b2 0x1a14745496d84e2)) (q (w 0x25e63428ea692e7 0x159a4bec16b0a15 0xe24293857104a6 0x94e2f485eb0c7a) (w 0x1c822f4c3cb1999 0x102433c49819836 0x19d41fd83a68813 0xec1c0498d8836)))) (q (q (q (w 0x14121c0c3a7075a 0x1ad4458498f8836 0x194443982d10cc6 0x26661ca8c548d6b) (w 0xb224cec1770d69 0xf424d6c641055a 0x88c29c49b189c2 0x26764ce85068a73)) (q (w 0x2cd446982f30619 0x194433c88b1048a 0x22b24d9c7390e3a 0x3449849b78d1e) (w 0x272e10f83289263 0x17aa442c1751109 0x1aac71049cd84ae 0x1592355c3410b42))) (q (q (w 0xecc5fc456587ee 0x24f24edcc61094e 0xd2a49ec46508ce 0x46417f49e3802e) (w 0x46435042ff822a 0xe3410e49eb822a 0x15841e8438d8c7e 0x288412b82cc93e7)) (q (w 0x23d212bc63f03be 0xb8453a49f781c2 0x149c31f89f70c6a 0x264c10c49f7854a) (w 0x18fc0f089f703be 0xd6c48d8a6c83bf 0x285c3be41e1837e 0xa94293863f03c6)))))) (q (q (q (q (q (w 0x149c0f081df001e 0x21fc1e841e1854a 0xb8431a846d06ba 0x864152855f059a) (w 0x7842938b7d0b72 0x1c62170c5e10c7e 0x2704007455f83c6 0x157e0f1855f0b73)) (q (w 0x149c0ef82e10ace 0x16e2170c63f03c2 0x158a2dcc00f037e 0x7840ef85270abe) (w 0x95c50d455f8c7e 0x149c2dc81e30efa 0x157c0f081df054a 0x8720f0c55f05c2))) (q (q (w 0x1f5210ec63f072a 0x256212bc1e10ada 0xd842a342e188e2 0x3a1b0c1bf07a2) (w 0x156c1064547935a 0x6f415f420d83c2 0x139e273866e857f 0x1f022afc99305b5)) (q (w 0x4243ff45b982d2 0x1c6646d8247001e 0x12ea3ffc55f14e9 0x18fc3e6847305c6) (w 0xb8e293806d054a 0xa946e28a69001d 0x15ac4e682cc90ff 0x14c0e480511237)))) (q (q (q (w 0x6fc0fb81f1001e 0xa94293863f0332 0x250c10681e10ada 0x14612b826d05c6) (w 0x7840dfc5730f85 0x14638c87cb00a2 0x262c0e48ea50ad5 0x1e9413682a50c7e)) (q (w 0x3f443f42e38f92 0x149c17187c290ff 0x15cc12b820d0ae2 0x146028887f03c2) (w 0x14602887ff0f8d 0x95e3d8806d0f65 0x246a171c5d10f95 0xb841b0800f03c6))) (q (q (w 0x15b4106871905c6 0x149c152805103c2 0x128a0efc1df0c7e 0xb8c0ef836189e6) (w 0x19b22b9c20d0e32 0x15cc34a814509d2 0xb8c17081df0796 0x15bc10687190ffe)) (q (w 0xa9402881e10ada 0x1232028c63f0a4e 0x194a0efc46d1262 0x23da0f0c4610996) (w 0x11241e0420d8556 0x198c168834885c3 0x142c2648d8a8693 0x110a2b7c44f0a0e))))) (q (q (q (q (w 0xf6468c457391d2 0x22c207bc0f712ae 0x1c664398653848a 0x2d6204cc54b0131) (w 0x138428b47ff89ea 0x21fe3428eac8a2f 0x204248dc68f1461 0x3a44d348118682)) (q (w 0x264e34289c692b3 0x381a1ebc3d71b21 0x1ac1f049a798c2 0x1d5e079875687c3) (w 0x2ca334c1e70cd1 0x2ce06780c7049a 0x310a126c2930401 0x258a4e0c68f031e))) (q (q (w 0x12d4465496386a6 0x187a4e3c18f1382 0x144404470f8e1e 0x1d4432884d49013) (w 0x18e41ff44d58e0a 0x163c345864687ff 0x1d4616d82c48c8f 0x27722bec57d1039)) (q (w 0x22c42828a1d048a 0x1a0c61e49cd90e6 0x1b4010884093bb 0xfe61fc88b093ef) (w 0x2663e580990fb1 0x1fde40280210fed 0x201611f82450ab1 0x23061d588c10751)))) (q (q (q (w 0x2efa3edc4f10fb5 0x259a1f3c3b707ce 0x136c61a496788ba 0x22469049f988da) (w 0x28160dd820893f7 0x2ef250fc2ef15d9 0x3f45ad4a2199ee 0x2062511c2a50206)) (q (w 0x120c23f846108c6 0x28b615289249453 0x2962517c69311a9 0xd042418e2107be) (w 0x132c2698b3687bf 0x6760ed819c9463 0x17c609985f10271 0x172a409cad51025))) (q (q (w 0x24ca1f8c23307e2 0x1cb44f149338316 0x17cc5a98d5b0be2 0xe7e1cf84968be3) (w 0xeb2519c1671659 0x7ba507c33f141e 0xd7c24841ef86da 0xdb60448bb686bf)) (q (w 0x18bc62b80251269 0xd263288348926b 0x232e34781891195 0xd8251ac11b1ae1) (w 0x2bec09b4361871e 0xf244cd896b0272 0x2c045d38ba51616 0x291617d8ce0947f))))))) (q (q (q (q (q (q (w 0x134428283d90cc5 0x46c1a28a44948f 0x28fa522c16b112a 0x35fc5c14a3f82d6) (w 0x28160448a049493 0x298a527c5a912a9 0x19c6ea42338466 0x17ec110879494a3)) (q (w 0x103c70f42218bee 0xaa407e82ba8f2b 0x25e450a8baa81fb 0x234456742a98526) (w 0x142c10f8e5c94a7 0x2ccc4858b2b089e 0xc1c0b883291782 0x22ac2a783bc82e3))) (q (q (w 0x1144481454f8b16 0x240e1ed89829157 0x320a4c1c0210fb1 0xf742f84a5f898a) (w 0x2c5229bc5370a6a 0x195420445f18a5a 0x299e036883e94c7 0x1a0c4894a6d8042)) (q (w 0x20e041800e9227 0x27fa53ac999001d 0x13841af487590ea 0x1f540b28ae686bf) (w 0x1f245ee87d494f3 0x2a1660982ba9503 0x2522544c2a90671 0x3d43044a8b8676)))) (q (q (q (w 0xf745e740f58c22 0x19845598490951f 0xe242894a93898a 0x138446345139946) (w 0x2a561c383b6918f 0x361a54bcc4b13dd 0x113c1fb803b148a 0x12741a283f78a16)) (q (w 0x291639e813705f6 0x4dc39e83f71129 0x1d8a17dc16b05f6 0x3c1568ca308e6) (w 0xfde65a8cdb1482 0x378a3b1c4fb12c9 0x11c1dc4a9d8542 0x27ec2e54aaf809e))) (q (q (w 0x164461f8a0506da 0x1144347800b0526 0xb0c4b7889686db 0xb1a4b7c2db0c82) (w 0xe245de46c38d86 0x125427649fb8aee 0xf2c1e784f30726 0x105a1c9c5ed1232)) (q (w 0xf4220bc38309e6 0x18342df841711d2 0xb6c18980af0726 0x292c36181910656) (w 0x1a3c3dd86410012 0x2be22889fb0016 0xb8a1c9c6410d85 0x232c27f4417815e))))) (q (q (q (q (w 0x105c24ac51709c2 0x2bc34783cb079a 0x8c2bb8cb0882f 0x136c6e584910736) (w 0xd64004845107a2 0xe161c28d7c89db 0x1fba195c32b1875 0x13fe3af811b12ae)) (q (w 0x1efa28bc95710a1 0x39c28b84ff12ae 0xfc42e58231006a 0x183453083b30b3e) (w 0x644262832b0c1e 0x270428e8c4f0312 0x11443478be9081a 0xe141b6800b0012))) (q (q (w 0x4da01ac35909da 0x14c3e0811b0ea6 0x21c42f87cd0f4a 0x13b401a8cdd0772) (w 0xd6228868f06b2 0xdb628e84b50a3d 0x365c1d9c0f312e1 0xd417143f19076)) (q (w 0xd63ea80af082e 0x1f0a057c33b194d 0x3ae43c5811b021e 0xb0a20bc591021f) (w 0x64408744ed808e 0x53407244ff8a02 0x172c03e8215001e 0xd5c24283bf090e)))) (q (q (q (w 0x1044672840d189e 0xa4c7718ecd0d36 0x2c280841709fe 0x6241e884510d1e) (w 0x3961718eb10322 0xcd220bc18f0f49 0xb7219ac87305fa 0xcd43df82dd996a)) (q (w 0x394347800b082e 0x76c12640e585c6 0x172c10982310bda 0xa4c2c88ee31d9a) (w 0x1e92126c68f0016 0x9341b68501021e 0x136c40583cf13f2 0x394228868f138e))) (q (q (w 0xd43ea87cd05c6 0x282c4748b50806b 0x12a41e840e58c82 0x936320810f91d2) (w 0x16fc5c54035806a 0xc3c16d83131756 0x15dc5c543358796 0x84c14689210b7e)) (q (w 0xf2c228868f12de 0xdb424a82e286db 0x1a3c01a83cb079a 0x2d8a01ac7c90faa) (w 0xdb6241890308c2 0x25c411381a308fe 0x7821e5c651132e 0x141c52389cd02a6)))))) (q (q (q (q (q (w 0x89c3288873166a 0x294a0a9c4cf12ae 0x1ad20f0c68501a2 0x373c3c54417863e) (w 0x285447a8b1301ce 0x12163e287c3062a 0x23b43e5892910c5 0x1c7459a830c892b)) (q (w 0x21cc38c8e290e72 0xc7c24280510fa6 0x54426484d10ca2 0x1f144ce84cf092a) (w 0x46c0b58a44890b 0x11ac5c28444892b 0x5ac79382fa888b 0x1f3447a80e70236))) (q (q (w 0x12143e087cb088a 0x1f244ce84c5099e 0x1f2a17dc7d90f8a 0x5bc28384cf19a2) (w 0x11163e287a51266 0x277a242cad310e5 0x60426284cf1422 0x1f243d28445082e)) (q (w 0xd43e782fb0fb2 0x24842bb833485f7 0x1dc00743358892 0x64c5ad84550772) (w 0xcd46d68cd111b6 0x121c06a81c30b7a 0x268c4b983331702 0x23d454482a903c2)))) (q (q (q (w 0xbec34280d11312 0xd43ea87c5054a 0x221c0e240d18f92 0xd64014848c81ab) (w 0x278428388488387 0x115430685ed0822 0x35411a81c3013e 0xb6c19a83130aee)) (q (w 0x18ac310830f1756 0x25cc5ff854502ca 0x13141878bab066a 0x19c4010866b0cb2) (w 0x36b434282db0b7a 0x16f41878bab066a 0x1f8a04fc68505b6 0x95c1f8806d1906))) (q (q (w 0xabc01a809e81ab 0x27e3ea87c901a2 0x11540ce80910325 0x1644464899301ea) (w 0xb6c5d585bd013e 0x1f5434287c9006a 0x27e1898315061e 0x3d63ea84c510fd)) (q (w 0x1f54342809f0725 0x6764fb884c8327 0x843f28c830f65 0x212206ac0f501aa) (w 0x64c06a80f58e3e 0x27c46f80d1006a 0x1f543e489730d0a 0x373c1ee8ddc81ab))))) (q (q (q (q (w 0x1e644a48d4316d6 0x1fe44258d970f66 0x5d44ac85368327 0x1ec43cb85230346) (w 0x840368a6d0fee 0x197c0ce80f50326 0x70e32084f88327 0x3545c983930325)) (q (w 0x27c46f80d1006a 0x1f543e489730d0a 0x52c006832a81ab 0x18840fe887f0972) (w 0x2ffc19986c31756 0x1a1404f88df01aa 0xa3439040d58faa 0x11fa0a5c6850666))) (q (q (w 0x52c06a41939166 0xcca06ac7d5013e 0x1a1404f80d50502 0x29b4425409f8faa) (w 0x52e2e487cc81ab 0xc320e2c4d11c29 0x21cc0f0c6f10e2e 0x8d60778e2683fb)) (q (w 0x1ac0bb80f30271 0xa0612d8ebe84af 0x19ba146c2f10f8d 0xf42154c5c709d2) (w 0x39c54942fb9142 0xc3e0d18a0d0ece 0xcae235892b1739 0xcac013810513dd)))) (q (q (q (w 0x11ac5558a431332 0x1e940838916820b 0x2dc4324432b91ae 0x18dc19587c505e2) (w 0xcd63b087c28657 0x250c0cc88790f91 0x39521acc7c50f96 0x1be21c9c7a5054a)) (q (w 0xe4c1ac43f185e6 0xcac17887c51556 0x1f4431b868d0f8e 0x15cc28c432b9486) (w 0x2a343e3435989ea 0x3c08488f48727 0x91e5558569048e 0x1f343e48e0d0f95))) (q (q (w 0x156c51644178fa2 0x1f8a222c4f50946 0x1aac3e444879bd2 0x13a46f487e889d3) (w 0x192c222826d090e 0x91c47a80e7082e 0x290c1958aab0726 0x91e3b087c30c6e)) (q (w 0x91c3e28a8d0519 0x1f6412a82e2848f 0x91c3ec8ddb048e 0xab451e42478faa) (w 0x1a94694432b94ea 0x20ac5b482a300ae 0x269425342a382ee 0x2aa41c9c2c30c66)))))))) (q (q (q (q (q (q (q (w 0x26944d644178c6e 0x3a222c6371412 0xaa2243ca75167e 0xcbc50086930bd2) (w 0x18cc23888d5058e 0x269425381450946 0x11142438a410c6e 0x12d42e3866e8553)) (q (w 0x1a4c2f484fd1402 0x18b41c788d5065e 0xb2460382c31be2 0x11142438a410552) (w 0x5441238637020a 0x9b449c42a99486 0x6a43df8db10f5a 0x14fc19544718f6e))) (q (q (w 0x11ac5538c7318c2 0x11c43e544e98c6e 0x290c15487af09d2 0x54419a87d5048e) (w 0x3aa43d242a99556 0x1f8453c87ee88e3 0x5fa27ccc030302 0x9b40d181f700d2)) (q (w 0x128a0bfc7df0fd2 0x105a27fcdf1134a 0x1f8220bc4ff02b2 0x290427c841702fe) (w 0x111455587cb090e 0x1f1419a8637020a 0x290c3ea82a908e2 0x311c6308e7a820b)))) (q (q (q (w 0x4143d2417f88d6 0x252c18a8392820b 0x11cc19542a98c6e 0x2ea43e4432b890e) (w 0x6a43f7439382d6 0x2aac3e883930fc2 0xe4e31b8c030552 0x211c21689df0a09)) (q (w 0x300c27483931056 0x1f5412386370552 0xaa65218aab020a 0xe4e0a884e90f95) (w 0x142a20bc4e90fc5 0x20aa222c42d1356 0x192c195844502fe 0x1f120bfcaab0c6e))) (q (q (w 0x5fc517432b807a 0x18dc1c984171106 0x5dc7658eec82ff 0x124c4118831007a) (w 0x10b459043938252 0x268415082a2882f 0xf43e281a301e6 0x11d41c984171036)) (q (w 0x124c3ea824702fe 0xcd45218aab020a 0x100439c41058552 0x141437b84d10992) (w 0xbb4216865113ca 0x28c3ec87cd05ea 0x1f242e887cb0f9a 0x290c3b087d5020a))))) (q (q (q (q (w 0x28e4550417f9556 0x28e55580a30fb2 0xa9401e8d6b0f65 0x1f1417187c30146) (w 0x1d84521810502fe 0xf412387ce807b 0x28e44e894e807b 0x4162f0838f0225)) (q (w 0x234a01ecd230079 0x1684467417f90ee 0xa8e2648504848f 0x91c35584790ff9) (w 0x305400742478b42 0xcd654b87c48553 0x29da1c9c5a1061d 0xaec3e2441794ae))) (q (q (w 0x31c11580a08577 0x286451d40a1819a 0x1e82063c3410d56 0x3cc3d540cd9aea) (w 0x11c63ce87ca8457 0x114a23cc2f50de5 0x2f1c3e944538e0a 0x1f6401e84e98faa)) (q (w 0x1fa427a884a89f3 0x20ac036882c89ff 0x13e46ed82550a2f 0x1d0c27c867f114a) (w 0x13e601e87d284ab 0x254a28ccbd5165d 0x148c7148b2f09a2 0x192a28fc5cf0ca2)))) (q (q (q (w 0xd5c2c3848d0c4a 0x14fe1ae84888a6f 0xbe22a2ce670735 0x6f415c45738e22) (w 0x171e4d187c48b7b 0x172e03080ef0269 0x326a2f0c3831635 0x14c424146218aee)) (q (w 0x18de6dd8b2e8c5b 0x17ea1c1c3831955 0x102233fc5d71666 0x1a3620d87070eee) (w 0x244a1e3c357078d 0x2a843e2444d889a 0x175c59885fa8d37 0x1ad63428d568d57))) (q (q (w 0x234c26a842d149d 0x240c21383ac89ab 0x1c3c06b849a8d87 0xe943508805127a) (w 0x3e47258beb0746 0x175c5988c390d56 0x18c02d84010ca2 0x256c39f8a9c8937)) (q (w 0x255475982f70df2 0x240c72584270b9e 0x276407c84d50d42 0x16c20086510936) (w 0x168439d42f780c6 0x35c186861f1d66 0x844352812d0e36 0xe8c52786f70de6)))))) (q (q (q (q (q (w 0x21cc59387190932 0x194417b8465092e 0x1f1206bc06300b6 0xae43e241b18362) (w 0xae615e87c48423 0x1f1215ec2cb0f89 0xb043e24107820e 0x42e157810a8583)) (q (w 0x1f12088c2af0221 0x40c3e241018202 0x42608487c48207 0x1f120dbc1b70f89) (w 0x6e43e242a5854a 0x6f60de87c48373 0x71a0e0c2af0381 0x26243e241c7855e))) (q (q (w 0xbde53787c48597 0x1f12186c3ed0f89 0x15a43e243ed8f02 0x126e44887c48933) (w 0x1f1226ac9290f89 0x30dc3e245699916 0x1c3e44787c48e0b 0x1f12388cbb50f89)) (q (w 0x35a43e2471b91b2 0x1c8660087c48e3b 0x357a39dcac70f89 0x380c3e24743855e) (w 0x1d7e6e287c48ea7 0x1f123b0ce230f89 0xabc760478194e2 0x1e861578ec68f3b)))) (q (q (q (w 0x1f123d9ced70f89 0x2fbc3e247bb9186 0x1fde50a87c48fcb 0x1f121adc35b0f89) (w 0x1c543e247fd94ba 0x7760ee87c48e2b 0x1f12003c2af000d 0x236c3e2480b9176)) (q (w 0x157e2af87c490bf 0x77a15fc2bf0f89 0xabc49841df855e 0x14602887c490c7) (w 0x24d243bca2d0f89 0x288c3e24879855e 0x223e6b987c4910f 0x1f12448ca890f89))) (q (q (w 0x294c3e2489d950a 0x3f607e87c4914b 0x1f12434c2af10d1 0x16f43e240c7818e) (w 0xabe15783c68b7b 0xf1e240861d1341 0x210200bc017002a 0x32fa3e2c845007a)) (q (w 0x184c43d8351129a 0x19ec2eb85d50cf2 0x148c2e7879e86a3 0x380447386f48f3f) (w 0x1bd632885a1184e 0x1bd2459c30911a5 0x3a241d546f596be 0x190c33448bb87f2))))) (q (q (q (q (w 0x3bc78748c38bde 0x8403687e29193 0x1f14036884c9197 0x14fe235853e919f) (w 0x144a1f8c2eb07e1 0x6ba289c3891932 0x6be2d085a91bfe 0x16a6072846b116d)) (q (w 0x11ac5c28ded001d 0x190425045a98b52 0x138426d846b07a2 0x13945a844a18b52) (w 0x31e46f544db89ba 0x137625089dd1bde 0x4ac350844f1335 0x2c2fa412b81de))) (q (q (w 0x21422d4c4930e3e 0x211c42d87ef0ffe 0x1f7c3ff85f48e3f 0x1c7c3e7800b103a) (w 0x17d42d487d88beb 0x2c4c10a88968b53 0x17d60fa80690f36 0x15c24084630d31)) (q (w 0xd3418b87b50f3a 0x16cc3b487710e56 0x17ec02981a107b2 0x25440fa81f10bf2) (w 0x19041f685f5013e 0x2c42487e70ff6 0x3ae419845b380da 0x21243208897050a)))) (q (q (q (w 0x1f6403685b30016 0x13d452445b38b52 0x16cc3ef857d1042 0x8fc12285a908ea) (w 0x82c182830b0476 0xd722d4c2fd046e 0x11ac6f58c6111d2 0x16ce1298af086bb)) (q (w 0x20422fac6270571 0x160c2a046278346 0x7022dbc3530b6e 0x1504246802f0462) (w 0xbe3118625164a 0x1922246c05703ed 0x189440745f58bea 0x62448d45f58bea))) (q (q (w 0x1dc601087cc8313 0xee41c383c3001d 0x1e761ab8cb310fa 0x1e741cd8aaf1219) (w 0xd5c1e083b90ae2 0x1e76659887d08d6 0x1f5a3dac3e309d5 0x33dc3da47e78b0e)) (q (w 0x174a3fdc46d0f3a 0x198428245d384be 0x1e2c1e98286901f 0x17f4151826f11a6) (w 0x1f3443785d3101e 0x106422e82ed05ea 0x1f3c3e987c30faa 0xabc2c185710fb2))))))) (q (q (q (q (q (q (w 0x1e7467b846b0ff6 0xd5c2a7428788da 0x32cc43e846d0c5e 0x251447742a38f3a) (w 0x139a157c62f077a 0x11b431583d107ca 0x213c02a879887cb 0x156010819d0ff2)) (q (w 0xf9421f846b0fae 0xabc2c385830ae2 0x106443e8357050e 0xa8c659846d0f3a) (w 0x1f3401087b4850f 0x15a408385370fae 0x11ac3ce8cf7050e 0x1545d0428788da))) (q (q (w 0x15620c83e308b6 0x10cc137880f0bf9 0x1f643e187d50f16 0xee41c389bd0f9e) (w 0x33dc13f405580aa 0x30d41ab89f909c2 0x2034659800f00f6 0x1341f7427f850e)) (q (w 0x1064282404d8772 0x1543e78c7f009a 0x3212026c07b098a 0x12d43da40558ae2) (w 0xe0c25183b9137a 0x136026807b0716 0x116c0a180c3040d 0xef45d083e3009e)))) (q (q (q (w 0x1342c58123033e 0x9fc03d805518ba 0x30d44068cb3001e 0x1f5a026c357050e) (w 0x302449986971c62 0x100c4de845b0b4a 0x1341ab827f075e 0x13e1438c3507c6)) (q (w 0x1ec02787e70779 0x2034659800f009a 0xf02027c357050e 0x1ec026804f0fce) (w 0x20341ab8cb3001e 0x2fb41e0404d850e 0x5942a2816e809f 0xe2c061c7cf0a1a))) (q (q (w 0x1541de84b50972 0x1064262807b07a2 0x11542288c3507c6 0x20342c1804f087a) (w 0xd5c143804d1966 0x32cc143880d001e 0x1e946e9878a809b 0x114420c804d0f9e)) (q (w 0x160c1ab83b708aa 0x18fc622404f898a 0x11b425b8c5d120e 0xe6c3b2896309d6) (w 0x13c24980211742 0x18c41da40558a02 0x255c3e0859f0a82 0xbc43e384c51906))))) (q (q (q (q (w 0x1f6402687a50b06 0x1f341ab8ca5137a 0x138c07a405580aa 0x48e02a87ce80f7) (w 0x14540ae86ad0271 0x1034307868f033f 0x23c0fd840b081e 0x42c0e080dd07a2)) (q (w 0x3174012823101ce 0x188c3128b250a82 0x11442c1804d06ae 0x1dec02984e113f2) (w 0x9fe34788aa83f7 0x64462e80230125 0x2fa413f851d10f2 0x11442c1804d06ae))) (q (q (w 0x27ca13fc68f0ef6 0x7e416442878a4e 0x14720fccda10382 0x1144047819f0e82) (w 0x304307419f80a6 0x145406540c18a3a 0x67c04980c10c06 0x39c0fc85490466)) (q (w 0x3c64780dd01be 0x11446728be9009a 0x103c13f83570b06 0x13840fd82870736) (w 0x13c091877b13f2 0x8c43c8c5c8127 0x1eb2060c3570112 0x1efc1c2827f05e2)))) (q (q (q (w 0x1384060809307a2 0x1ec091877b13f2 0x13c2c1804d06ae 0x12843e7407b80aa) (w 0x15602a807b0127 0x192a03dcc730fad 0x1ec24f87d70b06 0x1f5a03dc055009e)) (q (w 0xbc322405580aa 0xd5c1ce82550d12 0x19f4303402f8b06 0x10340178ba10b6a) (w 0xf4583839b0762 0xd5c027807b00aa 0x1dec275402f8b06 0x21a4317807d0b6e))) (q (q (w 0x218c0ef8c5d0eba 0x1341ab802f0012 0x199c085402f8b06 0x1224248862f08de) (w 0x160c0268357005e 0xf4421e8a94805f 0xbc405800e809f 0x112415b405586ae)) (q (w 0x18bc24d404f809e 0x13c02a407b86b6 0x160c017807b06ae 0xf3c20c80c2809f) (w 0x115425c84c513f2 0x188c2528527056e 0x202c2c1807b001e 0xd5c0178489096a)))))) (q (q (q (q (q (w 0x1e6a02ac04f08da 0x5940ae8db502de 0x27e402687a50272 0x12d422a84b901ce) (w 0x11b462e82b70912 0x1541de804500a6 0x160c03d804f001e 0x1561ab802f1016)) (q (w 0x14340b283391355 0x181430087a50f9e 0xadc20c80550a82 0x11b40078489098a) (w 0x202c03d804f13f2 0x160c0268357005e 0x1c44080800e805f 0x2cd472f404f9a2a))) (q (q (w 0x7ac6fc82b480ab 0x306264870680f7 0x242a061c03b0d51 0x1da45b186a30ca6) (w 0x37633085af131e 0x37206fc0431b45 0x255c52382d1044e 0x3763288873099e)) (q (w 0xeca091c3051d55 0x6641e3419f8cc2 0x3cc2a085430676 0x7ae398838083bf) (w 0x173c3558d771cb1 0x2cc411c8e5883f3 0x8ce3418c4e83f7 0x6b4230833d1859)))) (q (q (q (w 0xecc23f8483003e 0x1704514423981e6 0x7ae38381ea84ab 0x14e213fc42d11b9) (w 0x1a341c04287844e 0x165429987310c26 0xa8e2668b3d0e0e 0xdc42d885c10ed9)) (q (w 0x106c30983a70a66 0xa8e26682a3131a 0xabe74483f9074d 0x1ec215bc4e511f1) (w 0x3c9216bcdb705ae 0x2043e143578e16 0x79c32186d28103 0xfe42ec83fc86b7))) (q (q (w 0xe1603687b086e3 0x1f0a1c3c5cf1101 0x4c061438b8f66 0x1f62009c3ad074e) (w 0x10457540c393be 0xebe6a183568737 0x1c6093800300e1 0xf241f88b310e9d)) (q (w 0x19440bc842b0e7a 0x1243dd8c2282f3 0xee2024c1070282 0x8243e143b19736) (w 0x40c63187ce8413 0x63c38e800e876f 0xfb21dbc3b70f9e 0x2bd433643bd8abe))))) (q (q (q (q (w 0xf0625181450bd2 0x1f0a1b4c3690705 0x63c68841b98372 0xe0e3e683b70f9e) (w 0x3321dbca3907d9 0xedc3e640cd935e 0xfb419783c0876f 0xf063208e0f110e)) (q (w 0x1f241a08db90f15 0xf1e1c187c30fa2 0x1f243c5835b0fa9 0xe0c06683c70f86) (w 0xf1e16d83ec86b7 0x1a1444881810781 0xe0c28087cd06b6 0xd6e23a83b70fb2))) (q (q (w 0x62c07e875f0551 0x31444e43c186b6 0xa9416585c70056 0x1f341e087f715a2) (w 0xcd2015c35b0316 0x1f2c024c1070092 0x2c5c45240c58f9a 0xcd63f281650d0a)) (q (w 0x62c75d8c4d0f15 0xac3f283350faa 0xedc3ec8383018a 0x3160b7850c8057) (w 0xae3e681dd0055 0x20ca0eec3ff0fad 0x20dc418803d0a3e 0x6a447f8840866b)))) (q (q (q (w 0x21720d4c42d0b42 0xf438d81a9178e 0x6a459788608353 0xe0c01581dd066a) (w 0x16220d4c7d50f9a 0xac0d487d70c72 0x30943eb41a98f9a 0xac0d487d903bb)) (q (w 0x77406141a98f9a 0x1c6c01587cd0352 0x18e432341a98706 0xac3e681a90fae) (w 0xae01587d68353 0x62c38e87210551 0x33406180c483bb 0x31f414c80e2818b))) (q (q (w 0x16f4062831102b6 0x50c02289db0c66 0x1f9438e8597001e 0x18cc4ed40458092) (w 0x18e401e82bb0282 0x30c28440c5954e 0x7746128dd9019a 0x235434581650092)) (q (w 0x92c2f48368819b 0x3342cb88e10946 0x1140c080fd001e 0x309431c85010092) (w 0x2354345803d154e 0x40c062404583ba 0x1f340d4802b008a 0xa3c3e9402b8706))))))))) (q (q (q (q (q (q (q (q (w 0x383c08382e2808b 0x1f0a015c02b0926 0x36c43ec404980f2 0x1f5203cc4f9178e) (w 0x35ba03cc0790e12 0x34dc16182fd0cda 0x318427e8cc5097a 0x50c0c784a51c12)) (q (w 0x190418b8de7001e 0x33610287c2818b 0x37ca071cca3001d 0x353472f82b50c36) (w 0x6a612d8df482b7 0x7da0eec5a91871 0x16e43d242058506 0xa3e4da87ce8507))) (q (q (w 0x1c3c513887705c5 0xa660b289d7020e 0x27406588f70595 0x33d40ae84f707a2) (w 0x29c18c831b001a 0x1d4c114822e82bb 0xf3405080470592 0xc6c00482a502ba)) (q (w 0x115c7804047814e 0x59476287d3008e 0xa9453482fd051e 0xa643d282990506) (w 0x1f24192898a808f 0x1b404c8d0110e6 0x1f4c3e682e307a2 0x1e940b084f709e2)))) (q (q (q (w 0x1f5c0e4804b0f86 0xb0c47586250c82 0x29a402382bd0d36 0xa3c1418165054a) (w 0x36a400740478532 0x28627a82a50b8e 0x28417184d50575 0xa641478283054a)) (q (w 0x1a0c15b4047808e 0x29e54d866e8143 0x57635b873d170d 0x123a114c3df0b29) (w 0x1f0a117c0e7137a 0xd043ab42998b22 0xade27d8c708553 0x1f1a15dc19d119d))) (q (q (w 0x1b404c43118056 0xc5e15287508133 0x317a18cc63b17f9 0x38426143358942) (w 0x7ee11e81fa81c3 0xd6211ec4cf1461 0xde41b843598c82 0x5e078801686b7)) (q (w 0x1f0a1b4c52308b1 0xa143e143718b1e 0xa2614487c2850b 0x1f0a0d9c1b30f85) (w 0x9e43e141b18362 0xa4614887c284f3 0x1f0a149c2930f85 0x16143e143798b26))))) (q (q (q (q (w 0xede2c587c28707 0x1f0a1e0c5790f85 0xa543e143cd8afe 0x9f613e87c2852b) (w 0x1f0a13dc27b0f85 0x23c3e1408b8116 0x24604887c2811f 0x1f0a042c0850f85)) (q (w 0x1f43e1407580ea 0x6de0db87c280fb 0x1f0a0eac1d50f85 0x6ec3e141db83b6) (w 0x22604487c28377 0x1f0a0ecc1d90f85 0x7fc3e142018402 0x81e10387c283ff))) (q (q (w 0x792101c2030f85 0x79c0e041e583ce 0xf3e0f3859c8383 0x165a1efc1e70b35) (w 0x79c04a43e383ce 0x25e0f38096812b 0xaf20f3c5ef0cd1 0xa4c10343e58abe)) (q (w 0xff608a896a87db 0xffe31f81db0acd 0xc54206c1db0585 0x186c33085348857) (w 0xbd40f04433856a 0x10fe2f98356887b 0x3bc09a80150569 0x76c1e0820288af)))) (q (q (q (w 0x151a22cc2950407 0x2142a34025804a 0x11b630e8c1688b7 0x11be24083db0699) (w 0x33467181b305b5 0x2cec01c8dd68367 0x8a61b78228891f 0x126e3f887870d49)) (q (w 0x226a24fc3830c15 0x9f410c44b58bb2 0x13d43f144b78512 0x3fc09f44b99076) (w 0x12f60428dde81ff 0x130e0a184ed001d 0x44272c12d0f91 0x2cac17e86f30986))) (q (q (w 0x460c780ff10e6 0x13ae00080d71001 0x13b643982ed03c1 0xbb417a82f103c1) (w 0x1fbc278c71910e6 0x115c27244f79196 0x1c64379811b1112 0x1032272cb2b05ea)) (q (w 0x1ebc3dc812d09d6 0xbf437986e709ca 0x21cc5e3871905ea 0x103627b8b2b00da) (w 0x13963df80210f61 0x124c00380210575 0x173c284c7d90577 0x13dc20684e51b0a)))))) (q (q (q (q (q (w 0x76c20a440d80da 0x12400744158c7e 0x3fe25e80ff0286 0x232c3f782f10fbd) (w 0x1a9403181f4897b 0x48475f82ef1146 0x3414091826d023e 0x1b9c275812c823f)) (q (w 0x20a438c82f50de6 0x12f4595811f0b86 0x18c400411f8926 0x486373812d0002) (w 0x2b6c74c85d71e25 0x1f04595812101f2 0x1b42008415023e 0x291c008882e823f))) (q (q (w 0x1754543881b0e72 0x2cac38c86f71162 0x8441c865105ea 0x125a008c06d1056) (w 0x442328d9306fe 0x1c6437985d50e66 0x20e417a8b2b1162 0x1f84036882b0042)) (q (w 0x463e9840d023e 0x2c9c41c80211055 0x4403685cf1162 0x47e02480c48023) (w 0x9a2096c1d90585 0x19042358c2318c2 0x1036045814284d3 0x14ea173cc4705cd)))) (q (q (q (w 0x149c1298407082e 0xe2431e8af10ae2 0x37e401f894e84a7 0x36bc0c381350542) (w 0x61e4e7806b0346 0xee01d80410269 0x39c0798d151079 0x4fc04581948083)) (q (w 0x21473144178282 0x12f61bc864a892f 0xf438483e3154d 0x2466580c489cb) (w 0x331424544eb88d6 0x24235811e89ef 0x14562a681c0823f 0x71c10c82ab0365))) (q (q (w 0x81c066828504f2 0x5020d9c3cd03b6 0xa641f681d9125a 0x22bc0ed890c838f) (w 0x81c15584b68a3b 0x160c170451f924a 0x328c12942e186a6 0x41c2fa864c84a7)) (q (w 0xdc432643538c92 0x102c70545338cfa 0x14de5ad8d388817 0x14e608488930581) (w 0x116a29dc46b0ed5 0x93c0f2454583b6 0x93e15689ad058e 0x151e0a180491259))))) (q (q (q (q (w 0x8341034549827e 0xb02106c2c30592 0xf0410341b98372 0x90c4a8420783b6) (w 0x22d22a6c25f17d6 0x3322a7c1db037e 0x176c45c40cd841a 0x18ec25e420d860a)) (q (w 0x100e20185c4897b 0x36a2255c9770955 0x116c0078a0b0816 0x2c22205c049010a) (w 0x12aa22dc1a3114e 0x13cc55d44038806 0x157e005881c8957 0x63c64e88ad0881))) (q (q (w 0x3fe0c780fe8883 0x187423288c91855 0x6c416d456790da 0xcce14983330596) (w 0x3a0ebc7db03ad 0xab4024c049010a 0x15a60d882ca810b 0x1d60ec807503fd)) (q (w 0xbfe17f86a51375 0x15c64168a3f1075 0x34722bcc1d910ed 0x11ec009457f8c36) (w 0x87c73240ed81da 0x161e2578e868b0b 0x339a11ccbd50471 0x1626291836906fa)))) (q (q (q (w 0x380452d817f0bf9 0x120c230827e82ff 0x1514066427f9c42 0x6fc293821d03b6) (w 0x91e1a082468b17 0x120a2c7c1cd1df5 0x2642057c2b5015e 0x9440f2459186ee)) (q (w 0x1a8417686f284a3 0x296c21a45938f12 0x2c4469e8b548b2b 0x84c0f2459782d6) (w 0x1aa4409899a8b37 0x4cc02b80e90d42 0x1cf469e870b026e 0x16962688ac48b3b))) (q (q (w 0x34f439e85ff0b39 0x16760b585a50e16 0x942261ca410985 0x36ec331404b8096) (w 0xd34240425194f6 0x133c31687aa8b5f 0x208c01587b68b6f 0x45403084b08b73)) (q (w 0x12c609981390232 0xbbc099811505fd 0x4cc09c811900c2 0x129c6f388e0822b) (w 0xbfe23580910786 0x2241db81bb0411 0xede17a88d28377 0x3bb22e0c05303fd))))))) (q (q (q (q (q (q (w 0x4aa2e1c06b146e 0x4e409b80e90232 0x2b2c451411982d6 0x1b8c1688223047e) (w 0x9b44c58e050652 0x222c3e3412b9dda 0xe961d28b0c847f 0x4b22e2c50b0836)) (q (w 0x26b4024412d862a 0x17d61e081db0a3e 0x2e1c7268b330651 0x142c20d82ef0e72) (w 0x34722ffcba71602 0xce2300c6a101a6 0x1f6414a818b0d0a 0x8f43d2878b0f8e))) (q (q (w 0x141c2ff842f0836 0x62e5d885ef0a16 0x18402c8ba70b89 0x1f2c0c58db70272) (w 0x32dc338418b8f92 0x1614469423d864e 0x19fc59a84cd098e 0x1a5411e87d48673)) (q (w 0x8f618f85010c86 0x8f43e98295040d 0x140c26384cd143a 0x22c17887d9098a) (w 0x1c94280828f053a 0xc8c43d42078d8a 0xbbc103847f047b 0xa74045813b01ce)))) (q (q (q (w 0x81e0b28501051e 0x1f4459582fd06a1 0x76c2c587c10586 0x1f5405a87d30856) (w 0x131c3d287c717fe 0x238a147c6410186 0x11fc088887b055a 0x4ec06780e70052)) (q (w 0x1e94045c6410116 0x5940b7823f0522 0x22a067c5050832 0x22e3c98827052a) (w 0x75410c82850661 0xed409dc2c30556 0x10bc20c808b062a 0xa3c282842d019e))) (q (q (w 0x1e940c5820702ca 0x76c2cc408b8f92 0x4b432082c30c66 0x26ac3e08315076a) (w 0x1f2c0c5808b02d6 0x11f407684808117 0xdbc0318a590792 0x2bf41d383ad07a6)) (q (w 0x1504019833b06ca 0x131c25940638a86 0x296432b8b4d05b2 0xcf41a1868715da) (w 0x30442aa81ed075a 0x391c2cf80630a42 0x173c2e98da5127e 0x18e216852b0b22))))) (q (q (q (q (w 0x1fb41e58e4f0f41 0xbc44c78c33104e 0x397a067c4cf02a6 0x197c031412d8742) (w 0x1a4406787d880c7 0x1f4c280864300c6 0x1f243ea864307be 0x37ec3e840638116)) (q (w 0x22c03187d30f92 0x5ec36c83c880c7 0x131c2668a1e82df 0x397a0c5c5d51c32) (w 0x10b459581ed8cfe 0xdac75e81f4840f 0x9bc6df80691b4a 0x3acc0c58ca0847f))) (q (q (w 0x1f1c067852b085a 0x62e28086430d2a 0xc7c103876f0f81 0x1a4406742078436) (w 0x33e28086430cbe 0x62c103c2071d31 0x18c06788c30f16 0x81c34a418b8116)) (q (w 0x1f4411f845b0f16 0x33c3ec818b079e 0x18c04585010c86 0x2872031c7c90faa) (w 0x1b1426684c705de 0x952067c5ff0e4a 0x1ce44cd8b750b1e 0x163c12a86cc8317)))) (q (q (q (w 0x242c2598325028e 0x10940c584610caa 0x263c2ff87250a0a 0x51e0b880cf0f12) (w 0x3bec40c812501b5 0xe0446982430c2e 0xbbc362840908d2 0x1dfc5ba87310292)) (q (w 0x1c1c36886cb01da 0x131c0b88cd90e72 0x17fc2818725099a 0x4940a481d08317) (w 0x16c35386cf0d42 0x1bdc379834308ee 0xfec2ee83a70756 0x36aa02dc2ef0d8a))) (q (q (w 0x11ec07683a70646 0x1c94281818b00b6 0x5c426384cd0bfe 0x3b60cd82f880b7) (w 0x49650e822d11a5 0xa8a076c0ed0569 0x133c1a08261050e 0x95c02d4149898e)) (q (w 0x1904359405b819e 0x1f1c34286b51b66 0x5243e885b500b6 0x124c04584c50186) (w 0x26e202dc0630bde 0x11f40e086150436 0x3a7c3a4833b0066 0x1f442da81470fa6)))))) (q (q (q (q (q (w 0x189c2f782f10fb2 0x22c02d8063131e 0x5945ff87c68067 0x3743ec40c38a0e) (w 0xcc31385ef0186 0x1f24045806300b6 0x16e6a982b48067 0x18a42f280bf07a1)) (q (w 0x127a031c6110c12 0x14a407040bf8b6a 0x318463d8c2f07a2 0x11ac431810b0a76) (w 0x33e1b88aa68187 0x23c206ec31b1309 0x16d40ef40e189f6 0x333a085c5270ada))) (q (q (w 0x161c26b414787c6 0xf4006824e8293 0x12ac1e8400d8c72 0x62e341844d1e12) (w 0x18a0c6c18d0819 0x1ec2031cbf50b6a 0xddc11a41d19202 0x1c04061420786de)) (q (w 0x190423588e5188e 0x18e32c80628187 0xad2116c01f069d 0x8b61a7822d01de) (w 0x8d627784f30a7d 0x8fe4d681db17f5 0x248a121c3430a35 0x1e43e342558bae)))) (q (q (q (w 0x9be176847884af 0xf42142cb4b03e9 0x232454742879106 0x11fc24186630c3a) (w 0xa3e079896901e6 0x1904235823f0101 0x18cc0258cbc8103 0x3102025c79512ca)) (q (w 0x270c658423f8d1e 0xa6400780890412 0x34cc5a883348547 0xf9a16cc6831e12) (w 0x76c08942f989b6 0x12c0b043258712 0x9c20285128663 0x18f42438bbb0496))) (q (q (w 0x7fa013cca30712 0xa6c1ca8141120e 0x33ec198429b8092 0x36a432088e90306) (w 0x182a19ac4a30f2a 0x3742f685bf0512 0xa64048851f03aa 0x145219ec6410bc2)) (q (w 0x160c170888d010e 0x92c317856085c3 0xd0e1c4863d115e 0xd3e0e581fb03e9) (w 0x1fa20e6c1cd0ab1 0x26c411a43518ffe 0xb2211acb5909e6 0x13e21b2c6b30b36))))) (q (q (q (q (w 0x1f543eb83ad816a 0x13943eb80cf0797 0x33e1e587d70b02 0x2a8a1e7c4710fa1) (w 0x1f5c1e580cf0d16 0x36341e540cf8f8e 0x33e06787750fae 0xf7e42a87ff0fd5)) (q (w 0x1f1a1a8c35110a5 0xf2c2f7839d1502 0x1f621fdc0cf0fae 0x33c1fd82f111fa) (w 0x3a62067c7d70796 0x18fc0ed81570426 0x23ea109c527037e 0xc4c13c8a730376))) (q (q (w 0xf34293838d02ae 0x39ca0abc63f03b6 0x7820ddc37f00ae 0x9e677f88730e32) (w 0x149c0ed81bf0ac5 0xdfe0ed85e28627 0x76c16480850199 0x3a3a042c63f0782)) (q (w 0x27521c6c1830a8e 0x130a1e5c0b3081e 0xc5409f8cf91222 0x33c19687cc827f) (w 0x2542067c7d7007a 0x12f413685cf14fa 0x1e43e3803d0fa6 0x33c3eb8cd50fa2)))) (q (q (q (w 0x3b7c51540798faa 0x33e13685cf19e2 0x1f5401e8b270fa5 0x1ce21fdcedb065b) (w 0x1f400744058caa 0x18c5fa407d8112 0x2264ac83ae80c7 0x333a1d7c67d1189)) (q (w 0x95c3eb437186e2 0x1f5c602807884af 0x333a03cc2570eea 0x10dc28242578b1a) (w 0x10c46044098a0e 0x132461387388087 0xbb459786f709a2 0x87c786440d8ca2))) (q (q (w 0x10de1398e788837 0x14c444282730bf9 0x1bf4216838115d6 0x219a22dc69d0e62) (w 0xaee03c82bb082a 0x1f4c3e8863f0625 0x18400f8ac28627 0x5d421b8380803f)) (q (w 0x1b745d4872f0dfe 0x10b40d686db0dc2 0xad400f85d50bae 0x2b0c06c852e886f) (w 0x2c7c1c04469826a 0x266c381873304e6 0x4bc06d8d650e72 0x116c5d4817508d2)))))))) (q (q (q (q (q (q (q (w 0x17542eb87f5085a 0xeaa00fc2b5003e 0x10da06dc0590076 0xb4c16a890b003e) (w 0xaec72f865705a2 0x175c21680db0b0a 0x16143fa85d709da 0x16140f6401f885a)) (q (w 0x782097c3a1085a 0x4bc32888b90d56 0x1fd400f812f8742 0x15200fc42d0b0a) (w 0x7b62eb842d0b0a 0x25ac48586c311a5 0x1944176826f03c2 0x1fd42eb85d503da))) (q (q (w 0x7c074842d0b0a 0x10b43fa8585025e 0x6642e08138803f 0x7c3ea412f856a) (w 0x1641d5401f83a6 0x78422541ed86ee 0x7e472383a11cbe 0x1f5421685cf0fea)) (q (w 0x4da00fc01f03a6 0x1bcc15dc96b13d6 0xba413180ef01d2 0x98e49b811505de) (w 0x7e3d2801f0f9d 0x1e4168c0330f95 0x1e2c18a898085a7 0x10b44be87d30f82)))) (q (q (q (w 0x1f1c5d4817502ca 0x274c2e142d58faa 0xb5600f82d502ee 0x386419c86551631) (w 0x25841b7842d13fe 0x2b0c2e7893f07ba 0x7c16a8bc700d6 0x27ac07c401f8faa)) (q (w 0x2cac2ea86551192 0x55433d8679121e 0x7e00f87ce81f3 0x1cac352804303e5) (w 0x10e17686f70566 0xb5612f8e431871 0x1bc436a82f102f9 0xbd43f982ed01f2))) (q (q (w 0xce6035865105aa 0x1cda00fc01f0f49 0x219a009c3810026 0x1dc43ec419d833a) (w 0xe062648e1886df 0x26b4243857b03fd 0x1e8c45081db0522 0x14c19d8deb10ce)) (q (w 0xdac4fe83ab074e 0xeae23586411846 0x39c1eecd350fb1 0x26b404d8486885b) (w 0x76c0c880810166 0x2c43387a3072a 0x23a463084f507a2 0x10c43208c23094a))))) (q (q (q (q (w 0x11ac1ce83ab0832 0x646131871e8137 0xf7c57583951329 0x4cc08a805900c2) (w 0x34d46f780e70272 0x190461181910a02 0x26c3e384750a02 0x64600587d88137)) (q (w 0xdac61143958f8e 0x37ac19d83a70757 0x11d428086410e3e 0xa0a1d3c169003e) (w 0x106438f84e313ce 0x14041ca8169074e 0x26c0b2801f08ea 0x109c1d2409b803e))) (q (q (w 0x2c00f4283883a 0x1874148812e874b 0x2a7c78284810f46 0x211c0ed821301e6) (w 0xe743e383a510ce 0x1d640a4412f8136 0x6b436d86df0a4a 0x1e242408e2107b6)) (q (w 0x2bac150895908c6 0x526079824301b6 0x52402c80610505 0x4cc09c811505de) (w 0x140409787cb01e6 0x7a08ac09b003e 0x8f4240412f872a 0x167c0ef414981e6)))) (q (q (q (w 0x173429381bf0bee 0x1f4c1a083130fa2 0x173436241498292 0xd0413f41bf8626) (w 0x1f2c0798149037e 0x1f3404d8115025e 0x45600587c68137 0x2c40f412f803e)) (q (w 0xcec1d5897a8293 0x48c45141bf9bd6 0x1f2c3f982e9007e 0x9b4702819b1316) (w 0x6fe31e81be807f 0x4bc3e9803f0f9a 0xfe3ec801f0136 0xc4a04dc4f50f81))) (q (q (w 0x2cc41e285eb0b42 0x1f02097c651046e 0xff4379423d8ffe 0x9fe17681390266) (w 0xf445bb84ad076d 0xd7c17682b3184e 0x26b43e8800f165e 0x19440ed82131276)) (q (w 0xa0e23588a101ce 0x1e1417a827f0fa6 0xd7e146823d0ca2 0x228417a812f09d9) (w 0x4be235850107be 0x7fc59781990865 0x84c14880810fa2 0x1e14141878b03b6)))))) (q (q (q (q (q (w 0x4bc0b387d30ca2 0x2061af839d0f8e 0xd7c04081690479 0x10ac3e040818f9a) (w 0xaec137412f8fa6 0x1e1413f80ef01d2 0x194417a87c7025e 0x7fe01f82f1007e)) (q (w 0x36c7448bd50b25 0x10c44fe82430d56 0x3cc176865105ea 0xbb4401823881b7) (w 0x1212109c2f5048e 0x1e1410987970522 0x5943e3812f02ce 0x194400f81ff0102))) (q (q (w 0x20601f82f1007e 0x239427082fb0fa5 0x36dc0ffc46b1152 0x10a109ceed01ce) (w 0x1ac2e5813501d2 0x3e411e404388ea 0x194416a82f50086 0x7c1c9821300d6)) (q (w 0xce2021c03f0102 0x7c28087cb01b6 0xfc00f82130086 0x180201fc7cd0102) (w 0x25ac0e782a11426 0x1bcc72f86dd0dce 0x4cc02c80610742 0x1c7a021c5cf0272)))) (q (q (q (w 0x140402180e71a6a 0x2062e7841b08ea 0x10a06dc5a911e5 0x2043e580f30836) (w 0x173c03c850101b6 0x2062e7812c8087 0x81c09c41cf84c6 0x184c32a85530746)) (q (w 0x173c0fc8785084e 0x173c021841b039e 0x10e01f801f0f9a 0x15520e7c55f108d) (w 0x20206fc55301be 0x140406d85cf0d8a 0x34d43e5420780f2 0x173c20d82068427))) (q (q (w 0x10e021803f003e 0x2142103c7390ae5 0x2f1c02141498292 0xddc0e64043807e) (w 0x4ac1ee8148839b 0x39c07980e90f96 0x173c20d412b9dda 0x140406d80808473)) (q (w 0x33ca040c0790472 0x9b46508a2b084e 0x1dcc09389590102 0xe8437b86f90d4e) (w 0x73403581350472 0x1e428080db0b9e 0x52469a81ce8103 0x38f477e8e04848f))))) (q (q (q (q (w 0x1c7c352824704da 0x39c07980ef01d2 0x73428080db0102 0x73a040c0790b9e) (w 0x5243f98135085a 0x4ac040816901f2 0x7c03585cf039a 0xfc5e38043007e)) (q (w 0x10e03c8509007f 0x20637388010d41 0xe840f080cf1b45 0x47430981dd0cee) (w 0x10044ae823914d6 0x10c2e78aad1c2e 0x1e401f801f0a02 0x1b0c4ec82508087))) (q (q (w 0x10c403389fd0d56 0x4ec16240cf8ca2 0x18fc0ed87c7062a 0xbd413c80cf1cfe) (w 0xbb403685010802 0x4403c40cf8fa6 0x33e178839d019e 0x1ca40be8e511315)) (q (w 0x20417886d70de6 0x39bc09a81170236 0x33c0358eed05ea 0x782067c2ed0a02) (w 0xbb422582f5100a 0xbc4067837301b7 0x7c02180cf155a 0x28941d440cf807e)))) (q (q (q (w 0x9e207cc4531336 0x3e208bc2f505da 0x239a07cc06d0d86 0xbb44cd86f30b4e) (w 0x47632882f512d6 0x474361863701f1 0x1004328806d022e 0x140417880e901de)) (q (w 0xfc0678043003e 0x34d4421401f8faa 0x21ca01fc0e701e6 0x4e409a804382aa) (w 0x3e60fd84b0819f 0x287446988051171 0xd6c71780f705ea 0x1e9208bc2ed06e6))) (q (q (w 0x19041ae401f803e 0x95457788d2823b 0x4ae17688b10baa 0xbd406b82d503f9) (w 0x2f8441040d78ca2 0x19c0ba81388277 0x8743188a6882ab 0xa4c1f68201004a)) (q (w 0x1f1c012c1db0782 0xa241bf878c82fb 0x25640cc820308b2 0x14c02c806115d6) (w 0xf040aa81390266 0x4dc1cd83a882ab 0x1de4531899a839b 0x4c21281cd12d6))))))) (q (q (q (q (q (w 0x3a4117833b174a 0x17bc0bb815501de 0x414235817d0f9e 0x892009c3c103b6) (w 0x19541e886750b76 0x106414a83d7095a 0x25f45d28c830f26 0x11d4410813b02d6)) (q (w 0x941e081db020a 0x5560b887ce8277 0x1f643e980130276 0x22c3e74013803e) (w 0x1f3403c839d0026 0x1f6426e801e8027 0x1f2c15487d08277 0x2c1434188d10d06))) (q (q (w 0x7c1e081db020a 0x4c3e9813b0fb2 0x4e03c85090f9a 0x25ec0e4836b14c9) (w 0x3a7c0cc833b03e6 0x41603585b50e92 0x273c035870b0145 0x280a051c1a312b2)) (q (w 0x5ac0ba89ab0d0a 0x7c08287d10146 0x1f343e980130f9e 0x6fc08283ce8147) (w 0x7c3e980a30f9a 0x2ea009c7d90026 0x142400940a38b96 0x91444f401380f2)))) (q (q (q (w 0x22c443984c907f2 0x1944641897d148e 0x1f4c0be87cc8177 0x4ee009801f05e2) (w 0x19445988eb503e9 0x2ec17884ec82fb 0x6fe035817d05ea 0x5f40f9c2f509d9)) (q (w 0x6fc3e7417d80d6 0x4c00f85ef0276 0x39c0ff82d6837f 0x4c3e6817d019e) (w 0xbc409d806b037e 0x46c051413b8026 0x6fe20a87d28147 0x28c0be41f58276))) (q (q (w 0x4ec00981f50bde 0x4e00982f1003e 0x101c4de80630bd9 0xe0c2da86090c22) (w 0xa4c3428b8080c7 0x1f1c00f87c10fb2 0x187c40387cc8147 0x1f4432a84af0a46)) (q (w 0x152c0318b1903aa 0xa4c0b5844f174a 0x131443f84750d0a 0x18e00f80131906) (w 0x4ee03c808b0ae1 0xe7409d80630fb1 0x186c660880680c7 0x16e09c805b0746))))) (q (q (q (q (w 0x208c2918cc31209 0x39c5a7833b017e 0x19d418585cd00b6 0xf5c32a890b095e) (w 0x207c4148793052a 0x106409d847500c6 0x25f45d28be1098a 0x7c1ce816b1906)) (q (w 0x64405187cf0026 0x18e271818a80b7 0x49202dc05b0f8d 0x38a40b5873d102a) (w 0x176c45840a38ca2 0xbd405181fc817f 0x4c02d80bf05da 0x176c18588b88147))) (q (q (w 0x12140b2827e817f 0x10e209dc0bf05ea 0x7b452880f707f2 0x1d2c35289eb06ee) (w 0x3de05f86f70de6 0xcda051c0a30f9d 0x176c45c82fd1d72 0xbb4347850103fa)) (q (w 0xa4c09d417d85ea 0x25ba09dc29302fa 0x3ae459580f70436 0x3bc07487cb04d6) (w 0x1f34347813b01e6 0x7c2f780a30a02 0x16e3e3805b0026 0x37f2051c5510d89)))) (q (q (q (w 0x9d42918a1315ae 0x368c36e86fd1a3a 0x37f207bc6f30de2 0x3da09dc1fb060a) (w 0x2bac17482a101b2 0xbbc0998f0702e2 0x5dc09c806100b2 0x15fc5b240598276)) (q (w 0x4d409380011676 0x1f2a030c6dd12d6 0x8a438f87cf09ba 0x141508d1d1db2) (w 0x1b7437380610006 0x7c37b86f30d4e 0x19ea002c05b0026 0x3de2ed80618b52))) (q (q (w 0x4c00f85ef00b2 0x164002807900b6 0x16c174801f0bde 0x37a2002c7cd0026) (w 0x1202cc16901f2 0x4c02d805905de 0xddc1b488c0800b 0x1bcc39586a512d6)) (w 0x3cc1748ebf00b3 0x4ec0bb80e901de 0xf985de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,376371251816332429664333275156),(3,1139537709519003701),(5,16980385985),(6,136903627268137),(8,7379409264752982679605),(9,684603223352713241),(11,382835107062423557),(15,131951596478517),(16,139102516093015),(18,1085494518219284520),(19,8523404686581333999769),(21,12953264180),(22,139104865656919),(23,132506520821961),(25,64987585124560023428177973),(26,123708011053128),(29,39034340671495),(30,2040039),(31,626470203729582465514830241813),(32,567044245771607813137906212885),(33,68721691582487),(34,15435751497),(35,4362502177),(36,84122438541352),(37,69521425950593788385812521),(38,125908377215129),(39,8449577176790337634356),(40,15504023604),(42,68174016266284),(44,551274549926269205086128164729951772360708),(45,45942354314134547408945177),(48,558512881630183471),(49,9335137992517187461333),(54,712789),(55,1315106069458231300),(56,46196027622608639522112334557918339078),(58,792723704102576168),(60,983093),(61,255031667983396377978766172164),(62,110510717607976),(64,119989650971256303785148422),(65,905303799182205062),(66,132506654548008),(68,31132238170519606145581081),(69,64987585124560023427915816),(71,110510650499112),(72,110511187370024),(73,118211795820640),(74,7379346223155702169641),(75,7379382251952721133609),(76,68177841938519),(77,123710025162782),(79,1139516816717905992),(80,139104395993293),(81,463909798644342817),(82,44863027004546143139845368848773611526),(83,9335115476717939490980),(84,1153060609002799291),(86,9187280246072656191561),(87,584377824689260301902013677588),(88,549707644132965457774102315142),(89,515045321926098099812703469702),(90,925799),(93,4612190477667256229913),(94,4501496501875354517541),(95,68726389334047),(96,14499703845221684592716),(97,76472675626408758866018357),(98,64987622063123753298100356),(99,4612194980716322824244),(102,1108013062823149608),(103,562966997529427976),(104,106110388863028),(106,1139536064412590180),(107,20771479561851480124260863428532707358),(109,37783101291027068889767966),(110,135251608567967),(111,33249260510066138878935080),(112,8449613206687674048671),(113,1040449724912550020),(114,1013428127350202515),(118,782415583890212866594286411796),(122,1139533865389334624),(123,558512881160421423),(124,31133418852225511384621077),(126,10268860468),(127,1013427027099983912),(128,117107988783156),(129,84122639835188),(130,626470506182461405077612863513),(131,117108257234996),(132,117107988668468),(133,76473450461726237012697113),(134,9076870067983295496291),(135,1108009217821343945),(136,954845044417790005),(137,1071984270166769830),(138,16980385856),(139,563006584109211701),(140,29319771890897935279529992),(142,1139536614907371733),(143,7933059324528877953064),(144,119989651124396285650870303),(145,7583834159),(146,31133160620332525237403679),(149,309519165112037977241415942164),(150,558506831228813356),(151,106109717512222),(157,463924092295569433),(159,7600927841068019556496),(162,16846086342),(163,9187559539077065277481),(164,1013427572224737344),(165,16980295801),(169,68725986992159),(170,15032918047),(171,8855477612802079203368),(173,37480426938618659291381780),(174,309521885637853974523158036512),(175,67103315809226976193020038),(182,292768063391260689),(183,222852783929044282474708008976),(184,6510092319),(188,563003284970283025),(191,309519165960628739777614954540),(195,30528070408619120513982484),(196,132506252222623),(198,123705326968872),(201,60479314239508),(206,1035945570361876582),(207,4612176957519572533273),(212,1842007985279541280),(213,88255311515560969450618884),(215,309519165997400627436425879556),(216,95118829191208),(217,69823878703372083495608360),(218,3800421132488487018521),(219,90718635196456),(220,125904013918248),(221,807167736100484485985459273753),(222,125905692565556),(223,6845816872),(224,774709854475821097),(225,1139528917520556191),(226,37783027504065619404734508),(227,72845639850086446287355944),(230,1744467985712698982170746188529668),(231,1013426472713093184),(232,9298113859840010592280),(233,1080917241782345753),(234,11745419304),(235,77379554494589265062920351),(236,11208286248),(237,15503515688),(238,4575342035962545569839),(239,71335183677961887726084121),(240,2361467000100271521822),(242,1035923583015108649),(243,9150616447001911697425),(244,508966138433806377),(245,252566972018359216770139103300),(246,463914746983424007),(247,436896997912944648),(249,562985141350547486),(252,62129319837743),(253,6912614447),(254,4611974280692464189470),(258,10847144908894574551076),(259,37480021173309328807378988),(260,1044931881580167208),(262,68726389481519),(264,11946721332),(265,1139534415212478548),(272,279807697290302658488111005712),(277,4612172460519162552345),(278,802215371701812099755593318425),(281,9335137992517187502281),(282,1031448024357462229),(284,7584145453),(286,123709488275486),(287,132506252222609),(288,9445872506202152952006),(289,382849953690755077),(291,76472859792059384942198848),(293,9076807008792956420254),(294,123709488201929),(295,9076834030386760695849),(297,1080990919531618505),(299,16712081609),(301,35737282355232),(302,727946524651288886296765857798),(304,3726625148993387438100),(308,1035946126091026622),(309,9445818456958974992544),(316,37782289562226932693958681),(317,97318524297256),(318,132503030849576),(320,1819489987142688800),(322,2271788349465137299205109686861832),(323,1108003719659225247),(324,132503030833192),(326,12885925941),(327,20771459311630735788407439703673217049),(329,132504104607784),(331,109412614987874),(332,132506789158952),(333,21925100588709878053125939328728575875412479049768),(334,79171347292193),(337,72846082571934868997980200),(338,1466420),(339,7583948862),(343,68724778934340),(344,454903699236659205),(347,118211392823431),(348,97867541938228),(350,16510337076),(351,1031422182813761588),(352,11007066164),(353,1556646),(357,1343540),(360,7933054824775393484853),(361,968390481539768373),(363,116558433525781),(364,76473450466227646342176944),(365,12953575596),(366,117111478550681),(368,596756620619713267872695754793),(369,1753300),(370,113260906021007),(371,990909030103982214),(379,16510214196),(380,5132024102819174781986969403130057),(383,9076766475296462544936),(385,1567320846489067599),(390,9445872512250809188404),(391,7858875984734096629801),(392,10268180532),(393,130848729628712),(395,1107991622749306932),(396,1121494174018994311),(397,12819202207),(402,8781695141207319584808),(405,8412152194057900466201),(406,136905304498249),(408,569519521387264314457717989417),(409,1153054008710430760),(410,569520428339951001953434279977),(414,4888630231885561420267157672108072),(417,8892371098201658826910),(418,5838675987),(419,1157557610485874752),(420,4612100384781706362926),(423,56628003282952),(424,8412683688636140224542),(425,9445854479157917065268),(426,923348437818286213),(427,19647000108274715887550470),(428,8302025743295558443153),(429,68726389661775),(432,127008694264015),(434,9076834018294213165097),(436,463926289104052231),(438,170161456459304728462840461282468753145876),(439,117662039375993),(440,16712081448),(442,1324114921134825512),(444,136904835670056),(448,563012082338586697),(450,116558433804312),(451,62129319690278),(453,15368355880),(454,1013427024818282536),(456,9076798001593970188423),(457,7858875987482875699241),(458,15100510272),(459,14295441460),(460,1035942826683719814),(463,391858252994388037),(470,2039921),(471,139104932995301),(472,8892312538760978399368),(473,414377898519330841),(474,118210453455007),(475,37782252628212985698361390),(478,125908511367220),(480,132506789404712),(481,117111478493317),(482,62129655119919),(483,118210453405748),(484,224306412503116),(485,34563964486107510164466600366448885893),(486,128108608430120),(496,3800470679781304901641),(497,8855486620552901754921),(498,135255299727412),(499,70126110248358183530209478),(500,60480052248614),(501,13221855373),(503,66800826099900788803485832),(504,224858517020718),(505,8191286718314249969809),(507,118210990178457),(508,8389271631),(509,136905305661527),(511,1044962122311188520),(513,5192905997880644498999327948660912),(514,222659359653964),(516,831929559901807478700528697409),(517,8486470657787709956136),(518,37783101282034712303747116),(522,15502860328),(523,8265006123022021722152),(525,7584202797),(541,117111747141780),(542,37781293329957262450868254),(543,26296534892061089178263570),(544,77380144799411771429888153),(545,123709689569425),(546,864753257372262425),(547,15053106167432971141196),(549,68727060881470),(550,1139543211977195725),(551,6510190624),(555,238718269719232517),(566,247613700187312731283102154756),(567,802215372033894032627111985156),(572,1783494175808200750),(579,127008022610052),(582,216195324518277127),(583,31133566480214698580189191),(586,4612122915424830742553),(587,117108257103912),(588,1026937826451808308),(589,14942277077601376845828),(592,123709488275657),(593,14899929286),(596,123709488226505),(597,9445818456959310553295),(602,56631627472966),(603,132503634845736),(604,8302039252440206442526),(605,118207835963539),(608,8191322730618124664967),(609,104464343310482),(618,117107988676660),(620,74357424422001727719497865),(622,1139543211977138389),(627,1139548160517644493),(628,16108011645),(629,968391030826279047),(630,4611974277943685120030),(632,8389042206),(635,67708074105658291420119188),(639,8412728730129971986462),(644,5608368711288796930101),(648,1139548159779528865),(651,117661972889672),(652,309519165702374333741468598316),(654,127008023060520),(655,8892375596850195005480),(662,22542538678277),(665,139104932995112),(667,9076766475294918983812),(668,118211795263540),(669,9076834030391190421638),(674,8523364120095532040232),(676,117108727029800),(678,4612194980714175127593),(679,127008962560040),(690,56630687965263),(691,255041945107399344019871178777),(692,11610259496),(695,37782510860102123085201440),(698,33854018585800178959499308),(700,118206560108584),(702,117661972824128),(707,53882311630898),(708,54172004111704972054859685248264044569),(711,463910897015136263),(713,309512818251381413798393987076),(714,6815169433920379027678899676250128),(715,4169401056554209501209),(718,37783101263996123733024793),(722,563012082338471968),(724,558512880690389039),(725,139102583201876),(727,802215371738732613350342164484),(729,8855477612803018834121),(731,4612140935321770827796),(732,1026875694917255192),(734,125906028175412),(739,11946467380),(740,16979533911),(744,1753173),(752,118211393167519),(755,752156666665238569),(756,123160269267102),(760,25389360857959355314749446),(761,391835709717291015),(762,1085494518218956840),(784,8892402627247341117606),(813,711647910324084761),(814,2056254),(825,463926292661289037),(835,37480722248663321169739820),(844,213856219611140),(846,216055242866692),(847,222855504085979434330626260996),(848,218254266122244),(849,213858904293420),(850,222652312633348),(851,3318039),(855,1107994922492248199),(856,3318025),(857,135252883685548),(859,67076719501344),(860,139104932864084),(861,3318031),(862,508967237811183693),(863,3252501),(864,16712081633),(866,7382507553),(867,7822320286348798533641),(868,140754468831411),(878,3252517),(883,3252519),(884,752189108969947268),(886,3350823),(887,1787960941393371154),(888,216057927548972),(889,217707194990636),(890,563012082606972981),(891,222105241501740),(892,224854020571180),(893,454889953395154949),(896,127008023158985),(898,106115691323444),(899,216060075294796),(900,16712081601),(901,238713322386694149),(905,3350845),(906,28589450010632),(908,1024047),(911,9297717512285738139678),(914,532539),(915,121501739540500),(917,3318085),(922,3318087),(924,222657145061452),(925,454914145604149300),(926,68725987041312),(927,224307217989731),(929,116558232870965),(930,37936372719621),(933,3318097),(936,1107991623152009382),(940,3318109),(941,62129655259183),(944,4612140935321771122740),(945,968389382498730143),(947,486444288650321940),(952,139102583955577),(954,16911966261),(958,1044962122311188646),(960,139105066647604),(961,1035946126091026566),(962,67077792981023),(964,50583239565331),(967,1842040421610897452),(968,307038449625377209496021450796),(970,126457260597391),(975,98531623726679228825583688),(980,68726725288027),(994,116556286443604),(1006,175654130839355399),(1022,584376917884796161216939851828),(1023,123709488275615),(1025,8389533775),(1026,56629546967087),(1027,14429765683),(1028,1040457421426327604),(1034,563003284903239712),(1035,9445818460808271995045),(1068,1736791),(1071,14295392308),(1080,84122438606985),(1081,1024062),(1082,7584145478),(1083,14429765684),(1086,110511187443849),(1089,135254628819103),(1091,1107994920008982580),(1092,5838888982),(1095,117108995465268),(1098,47833453682713),(1099,135252883652780),(1100,16040779983),(1103,33854018585810625662386222),(1105,3763397025106856566790),(1111,127008023134409),(1112,1024110),(1113,27203708975712864504741919),(1114,1044962122512515238),(1117,68724778934280),(1118,139104932995273),(1119,563003285440184340),(1120,97926681115942210632744964),(1123,1013427027905683604),(1124,238718270792998917),(1126,9150274193224595308596),(1128,1153060609002873052),(1129,3320765255823988736044),(1131,2097401),(1136,968384434159108228),(1139,67077793480751),(1140,135255031505111),(1145,7584145470),(1153,68727664648261),(1154,56631627382820),(1155,98417364869254),(1156,123709488152735),(1157,745534),(1162,46733808001044),(1166,981901830849675412),(1167,67623522172948),(1170,14429864102),(1171,1472739207469973580),(1174,117108257235078),(1175,905311496300560529),(1177,110513871855761),(1179,35737349390367),(1181,127008023158919),(1184,30226466255621554296102916),(1187,9335097462319832735908),(1188,463926291520200745),(1192,454892702644117542),(1195,8389492828),(1196,29139474259987),(1199,360328107062009881),(1202,122060220809414),(1203,995411522904301641),(1206,62126769299473),(1210,454910296508121096),(1212,1139543212245393585),(1213,328801260268757017),(1214,53331682910233),(1215,33854018585804027250196524),(1217,117106310848599),(1219,250093509938992619872183500836),(1221,328789163828887577),(1228,127008023134343),(1229,217709342736460),(1230,563003285909700633),(1231,382843355278901268),(1232,382835108740366361),(1235,609136020496080754006671171732),(1236,1139547611433074881),(1238,14429765779),(1241,562999436679675934),(1243,8892344070555909496992),(1246,139103053717710),(1247,1139527817807642820),(1249,108312969494662),(1250,328785314934104086),(1252,238708374114467845),(1253,35738289020960),(1255,3726571094801937383449),(1256,1126035161941188755),(1258,62870046267194771252543621),(1260,37783101318059662709833774),(1263,116556621946973),(1265,11953868503918762827785),(1268,67625669918740),(1269,1787946096174227460),(1270,130299712094256),(1271,118211795779732),(1272,8187813919),(1274,113260906135695),(1276,1031448024424554697),(1280,105565935476894),(1283,1040455223679312073),(1285,14430027923),(1287,563005483926495240),(1291,135253286338695),(1293,131957435981998),(1294,4095641104608263618604),(1296,8560302679977648242821),(1301,62129655570480),(1305,14647097623035779424273),(1306,54431664300057),(1308,1564797),(1309,563012082606833700),(1310,1049465721200459954),(1312,10738671749),(1315,68727664812109),(1317,140753663172768),(1318,127005539819679),(1320,328779816906178577),(1322,1153060609606951141),(1327,121502544683033),(1331,125358553464919),(1332,15503605895),(1343,74355948470745069173530697),(1344,136902150586440),(1345,56631627399206),(1347,8389140511),(1349,887265758219247657),(1352,116558434312327),(1356,12953370783),(1358,549493036447866899),(1362,17181909224),(1375,77380587593334830742765630),(1381,31131979875570177766735876),(1386,1837530776884428881),(1390,1837530777756901457),(1396,558478243121184812),(1397,3172975101312455720964),(1398,37480722248671019093557292),(1400,1071983720276877513),(1408,53332421550112),(1410,139103322218702),(1419,14831853600),(1424,3726625152843020312601),(1427,62129319895113),(1429,483359),(1430,14647097623035846582297),(1431,68727060865116),(1432,8187682863),(1433,401455),(1434,59),(1435,33853465129440271045066768),(1436,33853243727977340482420752),(1437,56631627014151),(1440,1040453574143418569),(1442,1067478469435760772),(1447,990910129817288852),(1448,981902929958609095),(1452,14899929301),(1455,68726255427661),(1456,2662705),(1458,56631425687559),(1460,382828510462550021),(1462,210467337800197694562903515161),(1463,59380540940356),(1467,55531578957860),(1469,96114104160348151795269662),(1471,140750441808047),(1473,14899929298),(1474,118211594494087),(1476,563005484866117705),(1482,14899929159),(1483,8560329699926614810760),(1484,8892371093253386739848),(1489,1153060609002873019),(1490,53331616145440),(1492,62128917127200),(1494,8560329703775375245478),(1497,86867928424473),(1504,7382507551),(1507,8389533799),(1508,1040455223410417817),(1512,56631426162767),(1513,463924644199129120),(1514,37782363340203724858834988),(1533,74357424422001728391020681),(1537,139104933036225),(1538,16980582641),(1539,14430027942),(1550,68726389661769),(1553,135254360367302),(1555,8188207183),(1564,67077793103919),(1569,9445818456959444656288),(1572,8449631216137508806790),(1575,9445818456959444811977),(1584,135254360342735),(1586,53332488495129),(1587,905310946544746641),(1589,11953981098307493601284),(1594,131957436178606),(1599,10805321820),(1601,53332488216601),(1604,1031445275242733716),(1606,123709488226439),(1613,8781695141207319584934),(1616,508967236401635369),(1617,127008023060627),(1624,8892375602350102446216),(1629,1139543212245655772),(1630,118210252128422),(1634,1008928926910234782),(1639,2040040),(1643,139105000063069),(1647,71637415128354257066598598),(1651,10847149439983603220486),(1654,1783494178157273166),(1658,119859586490514),(1659,123709689569481),(1663,47834258989081),(1672,118208238657671),(1675,9335137994714801275044),(1678,722987208486467894123423760388),(1685,12839492372788973043793),(1687,14026547232),(1690,1139534415213011092),(1694,62128917176352),(1697,463893304023654407),(1698,9224480048822248685746),(1702,558481542058721317),(1706,495452590638293065),(1708,1324083581899038729),(1715,88520954478622),(1724,7583981647),(1725,1157564208629153856),(1728,1040455223410417811),(1730,60478978252825),(1745,2140029502325107515398),(1748,14899929235),(1751,454892702778335252),(1755,116551789518869),(1764,990909029500002437),(1766,3726656680787848798228),(1767,436871705521192977),(1780,35737349382169),(1781,1139534415213011140),(1785,6778798125),(1794,328789163828871193),(1797,1035941177416278183),(1799,1212468),(1800,162179173105668),(1812,8188125263),(1813,802210535703367721661031981077),(1815,56630956449865),(1817,454899299512557576),(1818,454917444138770437),(1820,436891499951816712),(1822,7382507579),(1830,222105711403052),(1836,67627347927078),(1839,558481542058721324),(1847,391835709247488007),(1860,8389255239),(1863,123705729687700),(1864,68725315878991),(1865,283753167957860388),(1867,139104060407918),(1869,1040437628741451942),(1872,4575080789796601602094),(1880,132506252222624),(1882,8388993063),(1883,4501469474229873811500),(1884,106113677393950),(1887,222105711321134),(1889,9298194932881452474438),(1896,123705863905344),(1897,292756517445337105),(1907,123705863905296),(1910,328785314934104084),(1911,1026880092225478676),(1912,130303201681506),(1919,50033617788953),(1923,328798508603834385),(1924,140754468741339),(1931,135255971094694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac35283771181 0xcfc25a843882fb 0xddc0f683a91182 0x62e395874b0d4a) (w 0xca202cc0590ded 0x1e402c81fb0b52 0x3afc2ed867a8323 0x5cc09883230316)) (q (w 0x3bc07982e90322 0x1f2a07cc0f901d2 0xbbc07c4131847a 0x17bc009805b000a) (w 0x1602d82f1003e 0x1403c81170131 0x87c70240058026 0x13b402a405b8336))) (q (q (w 0x16c776816b02ee 0x15207cc06b069e 0x5ce035834f00b6 0x5cc19380a31315) (w 0xc0c3c440a39dda 0x1d1435088c10872 0x1cac3a587590b1e 0xba475f83270de6)) (q (w 0x25ec1ea81731e0e 0x61c77680a312be 0x1ac02d834f01f2 0xbb406781fc8147) (w 0x1ac1a780a305e2 0x4c00f85ef00b6 0x2d8413b40a3800a 0x10bc2c78369045a)))) (q (q (q (w 0x2cac2858aeb039a 0x271402c8e39053e 0xa1202cc06b069e 0x1640ba8b351596) (w 0xd3c07480ef01e6 0x273c0be405980d6 0x3cc0358acb0dee 0x1f3a074c0e901de)) (q (w 0x39c595871f048e 0x3a42f7805901e6 0x3a4176806b069e 0x16602d806b069e) (w 0x3a40cd82651c09 0x1ac1a780590e4a 0x14009801f0146 0x6d41ea8566803f))) (q (q (w 0x7c1b9895f0aca 0x163d28013000a 0x4e32082ad0d65 0x19445988eb512a1) (w 0x1a4021817a803f 0x3a240f786d5093a 0xbb42b7897f0de2 0xc4a021c7191162)) (q (w 0x17f202cc12d0b9a 0x2dea02dc6870b2a 0x4dc46989eb0caa 0x2e405b84231392) (w 0x1a1c2fb85f904e6 0x1bc438b86fd0de6 0x286c2a787d080d3 0x8dc2f787d30626))))) (q (q (q (q (w 0xdc09c405980b2 0x2de05e82b48147 0x326a051c0a30265 0x52442440b9879a) (w 0x3a60e7883c817b 0x83c153890b040d 0x19543c78ad481f3 0x3e411d85fb0cea)) (q (w 0x1842eb86bd041e 0x1e402c80550bae 0x4e4051807080ab 0x195456a40598266) (w 0x1a1c56e85f680e3 0x1f220a4ce3d0df2 0x1f4c0ed87cd0172 0x142a0b9c5cd0173))) (q (q (w 0x38f437c867500e2 0x1012038c17702e6 0x34742d180b70846 0xa8406c85f90bf6) (w 0x164093827100ba 0x4e409986a70d62 0x5448f40b78146 0x2dc18389eb0cee)) (q (w 0x5636e81330272 0x1f2c3e68b410f91 0x5cc3628014816f 0x5617486f70de6) (w 0x19ec19089ed1d2d 0x2dc3e58411137a 0x17345e085cd0e3e 0x1f4c00a80f30172)))) (q (q (q (w 0x1402a812300e2 0x1e404f87c6802b 0x2144012882880ab 0x143ea87d300aa) (w 0x293463a4025802a 0x1df40898bad0c62 0x1fb41e6838903b6 0x1c641a8865109e)) (q (w 0x120419d8d2f0775 0x14c00b8aeb01b2 0x3cc09c81330146 0xe241e087010f96) (w 0x1c43e987cd0f92 0x196a038c17702e2 0x23c03e81391b02 0x281c67b8b9700a6))) (q (q (w 0x213c42b83cd007e 0x310a01fc83510d6 0x3c5c310408f89ea 0x18f41e081db07fe) (w 0x1f3401f87c90712 0x5400280710fa6 0x26b403e4015804a 0x27c40e40258366)) (q (w 0x1e42848014807f 0x1c600287c8802b 0x32f203ec12f0f8d 0x4543e740b78636) (w 0x18c43a887c68173 0x18f410d81db07fe 0xbbc3e98389079a 0x1f3200ac01500e2)))))) (q (q (q (q (q (w 0x54003c19d000e 0x20aa00ac7d900f2 0x13ec1f940338066 0xa7c61387908227) (w 0x1f446d78dcd0c2e 0xc540c281130b66 0x1f2c3c585970f82 0x27c16b8dcf0bde)) (q (w 0x2e43e38079000a 0x16bc69540b98e02 0x1954285844f0a0e 0x3646d7873f0c3e) (w 0x4e401b83570542 0x1cac0d4870b0266 0xb5c0bb82810eb2 0x5405c8701000a))) (q (q (w 0x43a01bc7d300e2 0xe24505848706aa 0x2db2089c7cf0f16 0x44a08ac16904b6) (w 0xdc6db86411da6 0x1f4c03880b90e02 0x17c7084037802a 0x99c0fb8205091a)) (q (w 0x208a05cc19b0416 0x89c3b38113813e 0x1f5401f80f30216 0x1e44ac87010172) (w 0x1f4c03882ef0336 0x1f6401b8015000a 0x1e3ec8079000e 0x560bb8345087d)))) (q (q (q (w 0x70c0618a5f0f81 0x1f7a01bc0050f92 0x8e4096403f813e 0xec1be40718b9e) (w 0x107c07c8927100a 0x8e403881f90852 0x2e6003800505ae 0x18a40798cd7015d)) (q (w 0x2e402a40af83be 0x17243e68037000a 0x27c40d405580f2 0xce01980788173) (w 0x34742918bd30b11 0x164093805d0542 0x1a9c39a86dd0dce 0x28c37b86f30d62))) (q (q (w 0xba417781330272 0x124c09d82d702ee 0x1c02a803702e2 0x1dc403c4059800a) (w 0x52202cc05905c6 0xbbc214841f0f3e 0x1cd413685cf0bf6 0x11b405740c38502)) (q (w 0x1f442c185b50146 0x143e582d70faa 0x2240d180370066 0x96c38580050186) (w 0x16402a800702ee 0x3cc48a40338926 0x16d441d833b015e 0x3540178d170b06))))) (q (q (q (q (w 0x20b442781990346 0x96c00a80c30112 0x14019807902ee 0xce02c8055000e) (w 0x2e40d800b105d 0x1bc4d040378126 0x88202ac0f308da 0x173c11c806907aa)) (q (w 0x35ec047882080b3 0x2c3ea809f007e 0x2f441ea8aec807f 0x7e41e286130caa) (w 0x8e402c81fb03ba 0x364237405980f2 0x1b7c34c872b0936 0x15607980550db6))) (q (q (w 0x195c50e80611a99 0x19cc30f81a70b0e 0xa8406c89590f12 0x64a034c52300f2) (w 0x1cc42c485d90606 0x1a8434e86eb0eaa 0x5c02a80690d4a 0x3cc09981390146)) (q (w 0x173c030807080ab 0x2ba030c079007e 0xa642da88d10e4e 0x2c3ea81131af6) (w 0x27a2034c07901e6 0x1c410781dd00b2 0x16603c80f300d2 0x3cc01d848f1505)))) (q (q (q (w 0x183c22a879a80d3 0x173416784b705b2 0xa646f9812d02b6 0x2c03887d51af6) (w 0x59c02c80f70a46 0x124c02a816500c2 0x1e401b80e901e6 0x1b401081ce80ab)) (q (w 0x15402cc0f5017a 0x39640ee405580f2 0x2cd407640618396 0xd34396871300df) (w 0x3643c4848107b6 0x1c6079846d15d6 0x1c4596870d00dd 0x4cc051870b08da))) (q (q (w 0x173c030406f81e6 0xfc2e78239025a 0xdc074806f02ca 0x1e402c849300aa) (w 0xd3c75081f6807f 0x18602f81a11192 0x3cc6a1846d1341 0x72c2d483e880df)) (q (w 0x16d405740718bb6 0x173c3ea81130b06 0xa7c32b83090cee 0xfc037819b1cbe) (w 0x3a403080710016 0x15403c8059006e 0x36bc14f815a807f 0xdc07480f3007e))))))) (q (q (q (q (q (q (w 0x1e402a807100b2 0x37a41c38274806f 0x4e4093805d060e 0xfe00080030266) (w 0x37c67385d906f9 0x49c22b861b00ab 0x46d1803f02d2 0x1bdc39a86a70006)) (q (w 0xba437886fd0dca 0x2d943ee85568007 0x186c15086a50076 0x1a8c36d80031a3a) (w 0xe17782e90dee 0x1b9437b873500a9 0x124c001403f8de2 0x1044294055806e))) (q (q (w 0x1540738213105e 0x4d401c8a828083 0xbbc01f8b3b0076 0x148c01b849305d2) (w 0x241463585348073 0x148c75f82b30e56 0xdc020803901de 0xe600280070066)) (q (w 0xee2ed83050cf5 0x148c03482ef007d 0x3cc001c2e90006 0xdc249803b0072) (w 0xe600380050066 0xa01fc5ab00f1 0xfc03680f30076 0x1c01980370072)))) (q (q (q (w 0x4744184003800a 0x12843e540399056 0xe45458dea8077 0xee3e7803b1056) (w 0x28ac2fd83d900b5 0x13fa01fc26d0b9e 0x12a4582823311a2 0x1f2401f87d50d06)) (q (w 0x1f3c37b874b0926 0x3b4c17482ef022a 0xdc038803b01e6 0x2564352403f80f2) (w 0x68c2918e3500d2 0xba417786f7007e 0x1e401b80710076 0xcc00180790296))) (q (q (w 0xe3ec8005000e 0x176c0e58e590ce9 0x7842eb88b0800f 0xbd4176803390e6) (w 0x169439e88d2806f 0x2cac69e878505ea 0x194403e80bb02d6 0xbb421e403b8006)) (q (w 0xc178803a807f 0x134417a81248077 0x5ac6418b2b0e7a 0xb0c14b8c228083) (w 0x1f4432083150a46 0xbc3e687c10f8e 0xec3e48bc70faa 0x38a402080050006))))) (q (q (q (q (w 0x156001803b0ca2 0x8ac0cf85b706d9 0xdc3e589df117e 0x194471482d705ea) (w 0x10401d80550006 0xc01d86511c52 0x7ca01dc00305e2 0x10638c82f1092a)) (q (w 0x115a02ac4d1088d 0x10401d405b9112 0x212a01dc003000a 0xd440d404182ae) (w 0x18601a87c680bb 0x16b45b740698f9e 0x2f1c034406f9206 0x1c602e882e80d3))) (q (q (w 0xc002806900f9 0x22d401240698076 0x21241e6838903b6 0x9642a882f1042) (w 0x1f32020c0411099 0xf34192407d8942 0x173403e88411076 0x282c24340899162)) (q (w 0xf3450383891442 0x1f1c2f780410fa6 0x943e480890dea 0x106002803b0006) (w 0x1402080610049 0x128440e40258076 0x6b2020c035103e 0xcec1b5899f1506)))) (q (q (q (w 0x5c6ac8cb1077e 0x3cc228829900a6 0x1bcc36e86e7019e 0x3cc17a80bf05da) (w 0x1f543e7805d0082 0xc0028025178e 0x6fa00bc0690076 0xbd437b86a506f6)) (q (w 0xc24185889500b6 0x46c67f887308ce 0xbc40018069002e 0x1f43e540178006) (w 0x1403e87c8804b 0x1401a828c8077 0x36c3e940618006 0x13d4251836b0712))) (q (q (w 0x1fa412987ea80d3 0x1bd45e385ef00d2 0x1f2c17882e300c2 0x1d9a030c0030076) (w 0x1c8c51d8b771c56 0x1a8c0d185a1165e 0xbd45958785107e 0x17bc5e3884104a6)) (q (w 0xbc417186510082 0x3a242ec855880d3 0x2fc03d859317aa 0x17c02b8b99104a) (w 0xbb417a80cf00a6 0x1f5401a845101e6 0x15c269849a80f7 0x33c37b812b00be)))))) (q (q (q (q (q (w 0xbb403d80578f0a 0x18403480f305ea 0x5c00282f105c6 0x18601d80030ca2) (w 0xbb417a803300e1 0xbd4176807100ae 0x18441580f305e2 0x5c00285010076)) (q (w 0x7ca019c0030ca2 0x7c276403b803e 0x1f5401782f50fa2 0x1534206401f85e2) (w 0xdc00f405785ea 0x19408c401f85e2 0x320c26884c91672 0x1862ce897d07f2))) (q (q (w 0x1d9a00fc01f0f9e 0x19607981a3033e 0x1f2c26782f5051d 0xbc401b82f10076) (w 0x1400b801f0f9e 0x215201bc0330006 0x22c42e68a1d15e2 0x2502034c4cb09a6)) (q (w 0x169c0d084611af2 0xecc23f8483051e 0xbb4429806912ae 0x20f4079806505ea) (w 0xdc030801f1092 0xc0198017000a 0xea00fc0050f92 0xd4411403385e2)))) (q (q (q (w 0xcc17887d5005e 0x1a9402f80808067 0x1bcc225873f153a 0xbb401f86f70df2) (w 0x194417a8e6f05e2 0x3a4c61c40378e32 0x255c4ec82b304be 0xf44262827907ea)) (q (w 0x1f444fc8c8905da 0xdc07388c705e2 0x194401982f50726 0x39bc15981ba8067) (w 0x3a2439a86a506f6 0xc2c44a82f50dee 0x21cc02d84670612 0xce019811b19fe))) (q (q (w 0x216201bcd791d21 0x5c00f87c90066 0x214a019c0050006 0xbc4bf89031292) (w 0x20f417a8e89076e 0x127422f83090616 0x18477f8d850faa 0x13c408d8cff10e6)) (q (w 0x540f9403b8ca2 0x1f3a00ac7cf0e32 0x1f2401d80150b3a 0xc002801f0066) (w 0x17d4001c7a5002e 0x34442a28142800b 0x1f3400287d4802b 0xa6c16140058fa6))))) (q (q (q (q (w 0x26b40c68925180e 0x5e00181db1792 0xc00b818f0029 0x1f4c00285ef0f9a) (w 0x21400140058f9e 0xe3454387ec802b 0x1f3c010801510d6 0x5e03c8003000a)) (q (w 0x5c00fc0851085 0x5e002800300da 0x1f3c00a80ff104d 0x1b400b801f0006) (w 0x110200ac0050006 0x63c34789b703ae 0x1e8c4b687ee802f 0x84178818d071a))) (q (q (w 0x1e400180050f9e 0x3fc1c687de803f 0x76c06640338006 0x441e680910c7e) (w 0x1f3c03c803302a2 0x54002801f0006 0x56002849305c6 0x1f4a00fc5490005)) (q (w 0x15140a04015802a 0x1f342358999125a 0x1f32019c4150006 0x1784143403b882a) (w 0xec28e808a807f 0x1e42a580150066 0x1e2019c7d3002b 0x30743e4403b9306)))) (q (q (q (w 0x71c3ea40338066 0xcc04887d3016a 0xec0018015051a 0x17243ec40338f9a) (w 0xce01982e28077 0xcf202dc1710f8d 0x2d401f87d50892 0x190400a87c10fa6)) (q (w 0x18602d80330006 0x24dc13880a10fa9 0x1f1c3ec8ee7021e 0x50c0b286410f9e) (w 0xc01980610122 0x50c0308d67051a 0x1d2030c0030122 0xd9c0ca827b0a7a))) (q (q (w 0xaac2f48489063a 0x285c0ac8cc5019a 0x125c630840b03b2 0x1e0c1348b591846) (w 0x1404045846b003e 0xc3208079002a 0x259c3e8401f8066 0x1f2c52a84ab18c2)) (q (w 0x28426e868307a2 0xc1c3e4865d0eea 0x196019864111d2 0x190400a84d90091) (w 0x1f1a024c0330006 0x18400f87cf00ca 0x1e2c13887d480cb 0x2d44134069926e)))))))) (q (q (q (q (q (q (q (w 0x50c0b2806500d2 0x14001818d0092 0x7c3e780330926 0x7c3e7400580c2) (w 0x359c0a1406580c2 0x7c00180650092 0x205a002c00500c2 0x241c44b82c7065e)) (q (w 0xa6428f820903aa 0x5040a186410526 0x2d43e9401f8122 0x1d0c00f87d500c3) (w 0x190417f80910282 0x1400180150066 0x22c08f8782803f 0x540018079003e))) (q (q (w 0x563e780050066 0x63c0a180910091 0x1600a80050006 0x12fc6e484bb11c1) (w 0x565ac84fd198a 0x24b400a81c30ee9 0x11ac6308c23170a 0x1f0200ac6410006)) (q (w 0x564357401f82e2 0x308c5ac89a70876 0x318444183d10a76 0x26fa019c64108d6) (w 0x36bc3e8877501c2 0x201c00f803301ce 0x318461180051c16 0xc5ac864108d6)))) (q (q (q (w 0x220c48e4015802a 0x5449d892d09ee 0xc2358c6116b2 0x1f0200ac7c70c82) (w 0x10843c5401f80b6 0x1f2c580850b0e72 0x14633829d0502 0xc320803f07a6)) (q (w 0xb842d88eee8067 0x21d437c87d50ee6 0xdac17887d3000e 0xf4c0018641094e) (w 0x12600282ef05d2 0x234c30986c517a5 0x131c0038eb7143a 0x11743e5847f0fa6))) (q (q (w 0x39c17482ef0092 0x7c01f83d30066 0x1e00a80050c82 0x1fa413685e70ad5) (w 0x94c0b887ed1132 0x190400283430496 0x7e457862f0712 0xd541dc829d1a5d)) (q (w 0xfc01981110062 0x328c1c4887d003e 0x540018641000e 0x1f3c00a82d30f8e) (w 0x1f0454387d8800f 0x15742ad8946802b 0x85416687d10382 0x53416f897507a2))))) (q (q (q (q (w 0x12ec1b584f317f6 0x282c6d482ad08e6 0x1fc03987c9001e 0x4f449787cb00a6) (w 0x190447480051a6a 0x23cc3e9401f8006 0x28401487d501c6 0x12a408787430166)) (q (w 0xc647484430942 0x37ac11a8b4509cd 0x24646874307a2 0x18d2004c64111d2) (w 0xab423984f31892 0xce3208a0b1b52 0x2cc1e584130945 0xcc088802913aa))) (q (q (w 0x24b43e582610fa2 0x197401887c90012 0x39c32088e90886 0x5b4773878b003e) (w 0x260028003060e 0x28043e881c1128d 0x28f42ae826107a2 0x26b43e584f3058e)) (q (w 0x36a412782ad08e6 0x3c3e4892d1416 0x14011808d00e6 0x39c001864111d2) (w 0x3b9c3c5801f0012 0x54002830702da 0x263e080070006 0x33d41b08a4d0161)))) (q (q (q (w 0x21c443e815f066a 0x60c002813d0982 0x18cc32088e91b52 0x5600184f51706) (w 0x58465e840f05c9 0x7e6d4815f19ea 0x110c1f780ab1609 0x444011801f06b2)) (q (w 0x23a431980150e86 0x19043ff8da91706 0xc0c189090eea 0x1f1c003800909ea) (w 0x3c651824e800f 0x19040028003010e 0x1f3c0a987ca8013 0x2406240158fb2))) (q (q (w 0x1c23584eb0786 0x543e040098006 0x54030809e802b 0x1e40048007073a) (w 0xc0c783f68013 0x9c0048015800e 0x4fa004c003002a 0x240c085e11266)) (q (w 0xb9a004c0070006 0x2d642758c61198a 0x1404168864108d6 0x2400380790006) (w 0x27406540158f9e 0xe3c14589f507a2 0x282c1278013135a 0x344404a800f0886)))))) (q (q (q (q (q (w 0x63c4748a410286 0x1c0048005002a 0x130a004c0030c82 0xc540c083b5055a) (w 0x1e0018009000e 0x1f32004c07906de 0xbd40214015800e 0x140018129022e)) (q (w 0x45c0908478803f 0x1443983090e32 0x291c0b78ba88047 0xc0948651184e) (w 0xbb406b40278702 0xbc4004402982a2 0x7e00f80148013 0xb72018c0570009))) (q (q (w 0x1f44187866118fe 0x1f3c00287c9009a 0x1e4003836f0006 0x190c0f3801e8067) (w 0x22ca01fc079000a 0x21cc01b8027148e 0xe0417a87190ca2 0xdbc01f801f002a)) (q (w 0x1c3e780790066 0xc400f40278012 0xdbc01980270fa2 0x2403c80070f9e) (w 0x5c01187c0803f 0x1c1b780150faa 0x1f1c16e87c900f2 0xc004801f1da2)))) (q (q (q (w 0x5c0148010802f 0x3b441b782dd0f92 0x1c0018009003e 0x1e4002801500da) (w 0x35547178a1c8007 0x1b400187ca800b 0x1e1cb8003802a 0x26001867d06a5)) (q (w 0x6e2008c0070f49 0x56001857909aa 0x5e3ec80210f9a 0x13a00fc02f0f91) (w 0x86001846b170a 0x9241f580c9032d 0x1abc1cc809703ca 0x3844b283310096))) (q (q (w 0xc6c320846b06c6 0x8e00182a5016e 0x53c201866513a1 0x58c10b82490a42) (w 0xdac3ca81e50aae 0x1d8c27d83910832 0x131426f89bd0a1a 0x2dc0e48023169e)) (q (w 0x190423582bf0636 0x8e00185b5054a 0x9e23580e10949 0x42400782b71379) (w 0x1e02014c0030202 0xa4053866f037a 0x5c43e08023004e 0x16d405c809f008e))))) (q (q (q (q (w 0x1904419882f0bde 0x202423a852b0072 0x1f6400b80070042 0x106c34340278006) (w 0x328412d8a2b0852 0x173c023826d1c7a 0xef440d40298006 0x20cc01388350052)) (q (w 0x8401c8809105e 0x5c3ec84750a56 0x8c3e040218006 0x414280839d000e) (w 0x3bb4073831f0fb2 0x5c010801102ee 0x4408281710fa6 0x5e3ec80170042))) (q (q (w 0x1ff40de8b7f0431 0x295436486710c52 0x16d434289791746 0x5c3e340238006) (w 0x209a00bc7d90046 0xc1de4023888a 0x4400b81d30046 0x4743e740178042)) (q (w 0x5e1b787d9002e 0xa9429c800d0a6d 0x5e00b87d6801b 0x5400b86390019) (w 0xebc1fd400d8006 0x1f6400b800d0f9a 0xc01587a4801b 0x5e001899c802b)))) (q (q (q (w 0x227a010c0030be1 0x15426486ed06ea 0x291c2838ba50e32 0x2ea4011c6511162) (w 0xa6001838a804f 0x6c296825d12f5 0x1b9c07d8001003a 0x4dc37980d30d7e)) (q (w 0x3bb4179825b05d6 0x6e001806b008e 0xc02884e90019 0x16f41e3401d803e) (w 0xc15287cd0f8e 0x3423a801d0036 0x72006c0110052 0xc028800d008a))) (q (q (w 0x176c1f883c8801b 0x22c4714873d102a 0xc42008c65102ee 0x22ec44f401d8006) (w 0xbe03b8082803f 0xae2018c0030421 0xc15e40338006 0xe600182c0806f)) (q (w 0x42201fc0030205 0xc15240438006 0x12600181bc808b 0xb2a025c0031199) (w 0xc707404d8006 0x14600182f6809f 0x1bba029c0030619 0xc24c40558006))))))) (q (q (q (q (q (q (w 0x16e0018ae880af 0x171a030c0030655 0xc38240658006 0x1c6001873a80d3) (w 0x1e02039c0030ec1 0xc38a40758006 0x1e6001885e80ef 0x135203dc0030355)) (q (w 0xc18b407d8006 0x206001887680ff 0x221a041c0030691 0xc44740858006) (w 0x22600180d0810f 0x31a045c003020d 0xc0d7408d8006 0xae001802a811f))) (q (q (w 0x6da048c00307c9 0xc02340938006 0x25600181b0808f 0x15a204bc00301f9) (w 0xc199409d8006 0x28e0018578813f 0xb8a001c0030b71 0x6243e340a7801a)) (q (w 0x2e00588388157 0x13402480dd0f81 0x1260aa864100a2 0x3182028c30100b5) (w 0x32ec52a8b050c56 0x1f543ec86830c82 0x88c02840498092 0xbf465e81c903e2)))) (q (q (q (w 0x114028c25b0652 0x124014826d008e 0x190451c80368053 0x1f1c0538029006f) (w 0x3417186410122 0x1e4032800e801b 0x28c03e804e8053 0x10c04980328093)) (q (w 0xb0c0ec80288067 0x1f6022809d0636 0x96c00d8b3500b5 0x2460358e33008e) (w 0x16a053c00d0fa1 0x1c944398b33043e 0x11416382fd0652 0x128a02dc0470c82))) (q (q (w 0x2be320804f010a 0x2c618389cb0229 0x16e3e6805b0f8d 0x3c02180930071) (w 0x190404e86b28087 0x4c00740b3808a 0x4e05180950126 0x52021c0790085)) (q (w 0x2cc02d406180c2 0x1f3c006806080f3 0x16e3e6807900b6 0x1f420b402d805a) (w 0xec3de88450096 0x1022025c05b00da 0x39340e280050e96 0xc042ec8df3148e))))) (q (q (q (q (w 0x194429188731162 0x2102002c00d0fa2 0x1e94003841500da 0x1c2be4005800a) (w 0x143d6849300c3 0x10a002c05b0096 0xec3eb404383b2 0x132459c404b80b6)) (q (w 0x3194285802702f2 0x16c0bb8a470d6e 0x12c00287c70ca2 0x1f6429987d4800b) (w 0x1a4c46b4027800a 0x9c32f837100f3 0x2c5c2484005800a 0xb601687d8804f))) (q (q (w 0x291c38c82f302b9 0x12c3e380470ca2 0x1f645e87d48097 0x24e41a80090f5d) (w 0x3401e8009028d 0x1ee402280ac8013 0x1f404980090f6e 0xf4002805b0fb2)) (q (w 0x1f52004c00d0096 0x1ac03b407d84ae 0x24e0bb883900ef 0x24c602832d1069) (w 0x1402d800900fa 0x1e2002c7c70096 0x12c004cccf0b1a 0x9a03cc0050cbe)))) (q (q (q (w 0x11c04383191386 0x340458057008a 0x9e02580790f4a 0x1f4a004c65f0011) (w 0x9c00487c90022 0x1f1c002804b007a 0x1442c805a800b 0x261ce8088800b)) (q (w 0x14044802300b5 0x3c0ec8a991766 0x15c00280450066 0xb400280150012) (w 0x1ac00f4011801a 0x132400487c9183a 0x1c644398a470106 0x44328831f1162))) (q (q (w 0x16c002802d002a 0x1b401d88448023 0xe1200fc01100b6 0x3453340238056) (w 0x1cc20a8840804f 0x302019cc1d004e 0x177c00b8777141e 0x22c445d883f048a)) (q (w 0xcc035887300da 0x8c0068089183a 0x1402d8011003e 0x27431d807e8023) (w 0x1a0455240178086 0x5c384886b07c6 0x34540839d007a 0x4424985d10f96)))))) (q (q (q (q (q (w 0x183200bc05b000a 0xb6c20c804d0462 0x29fc28585cd00d2 0x59431d80451162) (w 0x29c3e9868b1496 0x5c3ea803d1502 0x1602d80050022 0x234c4d98a351be5)) (q (w 0x9143d48b35148e 0x194461388731162 0x5e05380118b42 0x7e02583ad0009) (w 0x1f6434080531805 0x7c00285ef005a 0x5c00a4023801a 0x8c00f800500b6))) (q (q (w 0x13c5488364802b 0x145c4d48379008a 0xf43408b2700a6 0x1f6401d88450f8a) (w 0x17bc02d849300da 0x5400f802b000a 0x7445974017801a 0x197c015831f0006)) (q (w 0x440134003801a 0x7c00a80170006 0xe3e7805b000a 0x1bec30f8465130d) (w 0x163528055034a 0x114414c82f9189d 0x4600680630d06 0x562798b050151)))) (q (q (q (w 0x90200bc7250161 0xe242bb8cdf07ce 0x7e006868308a2 0x1ba2011c0f113d5) (w 0x2040a2803f0a22 0x13c04b8085015e 0x2afa013c0030c82 0x1e92016c0030d06)) (q (w 0xdc3ec87cd004e 0x4442340278f9a 0x37a2019c4a10972 0xa6401982d904b2) (w 0xce00184a1108e 0x2dbc017833b0761 0x2842cf80e516a2 0x5b412c8797005a))) (q (q (w 0x210422883071bd2 0x1a0c78484a1003e 0x1134126401f8006 0xcc00f84b9005b) (w 0x7e00184a1108e 0x26b4457836b1d85 0x28c15184731416 0x372017c29905b2)) (q (w 0x42019c7ef0c82 0x37a40198683002a 0x96425b828904fa 0x5a008c003005e) (w 0x26c016401582d2 0x7c00880150fb2 0x76c6a240118006 0x3c23989ad00ea))))) (q (q (q (q (w 0x1904051809d00ca 0x3e3ec800d008a 0x9c41c80150121 0x2444154017814e) (w 0xc00b84dd002a 0x3c05380270022 0xd0407581cc802b 0x2da43e4806b1dda)) (q (w 0x3c00a8131008e 0x29c01380030022 0x12840744011806e 0x122005c5010016) (w 0x2c135816500ee 0xc280834701d2 0x561ce80408017 0x33a00bc0491039))) (q (q (w 0x8fc363803901ce 0x62402487e30026 0x2e0058003002e 0xcec2878b9512f5) (w 0x3bb407389ef0916 0x1f2c235826b02ca 0x17400587c70d1e 0x440138003002a)) (q (w 0x4e1ca80028017 0x148c03d40158022 0x1f1a00bc24303d6 0xb6004801f8022) (w 0x1f045288023019d 0x1d1c00b843900ce 0xabc67687070dba 0x1741a08b8900e2)))) (q (q (q (w 0xc2808189005a 0x9c00a8b5f0022 0x5e005801f014e 0x2cdc5198eb91d61) (w 0x2e2459082af1336 0x5c004805d0682 0x2c00a8b5f003e 0x29c01380030a02)) (q (w 0xb22004c7cd0022 0x2e022863f03b6 0x132004c0090fa9 0x184c341866b1de2) (w 0x2a1c4f887d90c9e 0xc03680070fc6 0xb8a003c009014e 0xc2498007071a))) (q (q (w 0x182008c7a50012 0x443d284930056 0x2640ce40118012 0x5600484930016) (w 0x11941a280550c3d 0x8341ad88d30de6 0x1944179852300de 0x1f4c053800905d6)) (q (w 0x1f62005c0150016 0x56249850100b2 0x5e77f8b2b0249 0x38bc0b282b10d3d) (w 0xd475883e106e6 0x2400180170fbe 0xd6c6f980a70a46 0x29c328852300de))))))))) (q (q (q (q (q (w 0x1c642ba40178012 0x246c288951656 0x1f7c347809e803f 0x7c30c8df28047) (w 0x5c011801f99fe 0x2c05380090006 0x5400580030156 0x4400480030016)) (q (w 0xec004400b8fae 0x1e00387a68023 0x1c3d2808b1d1d 0xb8c0088a870006) (w 0x12003c0090926 0x29c291835b068a 0x1bdc37980090ca2 0x17c0108138800b))) (q (q (w 0x141a288a30d42 0x242f9806d0de6 0xbcc023825b05d6 0x160058011000e) (w 0x1400480150005 0x1400e87a4800f 0x2400f80a68023 0xd40b280768013)) (q (w 0x243ef868f1496 0xc0558003002e 0x2c00280070022 0x1b0400140058fae) (w 0x142002c7d5000a 0x114002800f04da 0x2f540124007808e 0x16845978c270eb6)))) (q (q (q (w 0xc17582f3014e 0x260038651000a 0x309c3ad8bd50f95 0xbcc05385a1165e) (w 0x1944002804905d6 0x23c702400b800e 0x20fc418817f16d2 0x14001850106a2)) (q (w 0x6c3e4400d801a 0x96c004800d0a32 0x37a440182f305d6 0x9c002800b04da) (w 0x12003c007008e 0x1c3e64009978e 0x282c0328486800f 0x4a005c0450712))) (q (q (w 0x2c3e44007800e 0x1f2a005c08d0fa6 0x1143e98a690052 0x1c00288b10b9e) (w 0x29c45885cf0016 0x1e3e68005000e 0x64052400b8076 0x10d41a589e30002)) (q (w 0x21cc19085fd073e 0x1864396874d0d76 0x14d45bb83f10dee 0xc03685011476) (w 0x239c54382f305d6 0x1c00585a10ca2 0x6640264001800a 0x16844ab8c270002))))) (q (q (w 0x2c3288005014e 0x3a6c3e94001808e 0xc40ec80950f8e 0x173c17180450052) (w 0x1c24980051162 0x14d2000c0010016 0x6640f18a17021a 0x1f4c026863f0052)) (q (w 0x22c42e682e3008a 0x29c2d081e90926 0x1400580070002 0x1ae43ec40018fae) (w 0x4003800300da 0x401e87d30012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h30 h44 h47 h52 h58 h59 h63 h64 h75 h78 h91 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),(R (R Z1983 u47 47) u167 167),Z2899⟩,⟨Z179,Z1217,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3303⟩,⟨Z495,(R u63 Z1557 63),Z2435,Z3548⟩,⟨Z809,(R Z1791 u33 33),Z2684,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),Z2020,(R u121 Z2935 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1245 57),(R Z2217 u108 108),Z3322⟩,⟨Z530,(R u30 Z1608 30),Z2488,Z3613⟩,⟨Z897,Z1822,Z2764,Z3914⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),Z2045,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z396,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2320 101),Z3417⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z1726,(R Z2588 u122 122),Z3668⟩,⟨(R Z930 u81 81),(R Z1870 u108 108),Z2796,(R (R Z3940 u14 14) u78 78)⟩⟩,⟨⟨⟨Z156,Z4145,Z156,Z156⟩,Z1190,(R u57 Z2070 57),(R u30 Z3178 30)⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2366,Z3496⟩,⟨(R Z775 u75 75),Z1757,Z2641,Z3767⟩,⟨Z981,(R u101 Z1932 101),Z2838,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1041 u92 92),(R u101 Z1988 101),Z2907⟩,⟨Z183,Z1221,(R (R Z2164 u108 108) u122 122),Z3307⟩,⟨Z505,(R u63 Z1569 63),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3560⟩,⟨Z813,Z1799,Z2688,Z3895⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z2025,(R u121 Z2939 121)⟩,⟨Z334,(R u121 Z1271 121),(R (R Z2221 u75 75) u108 108),Z3327⟩,⟨Z565,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3637⟩,⟨Z903,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2768,Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),Z2049,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z402,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2332,Z3428⟩,⟨(R (R Z642 u5 5) u14 14),Z1732,(R Z2593 u122 122),Z3692⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2803 u117 117),(R (R Z3949 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,Z4162,Z160,Z160⟩,Z1197,(R Z2086 u33 33),(R Z3205 u122 122)⟩,⟨Z462,(R u30 Z1501 30),(R Z2377 u78 78),Z3503⟩,⟨Z783,(R Z1763 u97 97),Z2645,Z3810⟩,⟨Z990,(R u101 Z1937 101),(R (R Z2853 u117 117) u127 127),Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),Z2911⟩,⟨Z187,Z1225,(R (R Z2169 u108 108) u122 122),(R Z3311 u127 127)⟩,⟨(R Z510 u78 78),Z1582,Z2471,Z3603⟩,⟨Z823,Z1809,Z2692,Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4106,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),Z2030,(R u121 Z2943 121)⟩,⟨(R Z349 u69 69),Z1296,(R u37 Z2284 37),Z3357⟩,⟨Z576,(R (R Z1653 u92 92) u94 94),Z2560,Z3644⟩,⟨Z920,Z1851,(R Z2777 u53 53),Z3929⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4131,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1167 85),Z2054,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z406,(R u30 (R u21 Z1449 21) 30),Z2343,Z3449⟩,⟨Z724,Z1749,Z2613,Z3742⟩,⟨(R (R Z960 u17 17) u27 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2812,(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨Z164,Z1202,(R u121 Z2102 121),(R (R Z3210 u94 94) u122 122)⟩,⟨Z474,(R u30 Z1513 30),Z2412,Z3519⟩,⟨Z787,Z1772,Z2676,Z3816⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2862,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2011,(R u57 Z2926 57)⟩,⟨(R (R Z272 u5 5) u14 14),Z1231,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3317⟩,⟨Z517,(R u91 Z1591 91),(R Z2483 u108 108),Z3609⟩,⟨Z883,(R Z1814 u97 97),Z2697,Z3908⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),Z2035,(R u121 Z3028 121)⟩,⟨Z373,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2311 101),Z3385⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1658 u92 92) u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩,⟨Z924,(R Z1866 u108 108),Z2792,Z3933⟩⟩,⟨⟨⟨Z150,Z4138,Z150,Z150⟩,Z1182,Z2060,(R u121 Z3137 121)⟩,⟨(R u1 Z421 1),(R u21 Z1461 21),(R Z2354 u14 14),Z3475⟩,⟨Z760,Z1753,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3747⟩,⟨(R u91 Z970 91),(R u37 Z1908 37),(R u63 Z2823 63),(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨Z175,Z1213,Z2124,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z481 u14 14),(R u30 (R Z1524 u14 14) 30),Z2421,Z3525⟩,⟨Z797,Z1782,Z2680,Z3821⟩,⟨Z1018,(R u37 Z1961 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4031,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u101 Z1985 101),Z2900⟩,⟨Z180,Z1218,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3304⟩,⟨Z499,Z1561,Z2450,Z3550⟩,⟨Z810,Z1796,Z2685,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2021,(R u121 Z2936 121)⟩,⟨(R Z322 u5 5),(R (R Z1256 u17 17) u27 27),(R (R Z2218 u75 75) u108 108),Z3323⟩,⟨(R Z533 u27 27),(R u30 Z1609 30),(R u57 Z2490 57),Z3632⟩,⟨Z898,Z1825,Z2765,Z3916⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z2046,Z3052⟩,⟨Z399,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u101 Z2322 101),Z3424⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z1727,(R Z2589 u122 122),Z3670⟩,⟨(R Z932 u81 81),(R u37 Z1873 37),Z2797,(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨⟨Z157,Z4146,Z157,Z157⟩,Z1191,(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),Z2367,Z3498⟩,⟨(R Z776 u75 75),Z1758,Z2642,Z3769⟩,⟨(R u91 Z982 91),(R u101 Z1933 101),Z2839,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u101 Z1995 101),Z2908⟩,⟨Z184,Z1222,(R (R Z2166 u108 108) u122 122),Z3308⟩,⟨(R Z506 u78 78),(R u63 Z1573 63),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3598⟩,⟨Z820,Z1800,Z2689,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4103,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),Z2026,(R u121 Z2940 121)⟩,⟨Z335,(R u121 (R u91 Z1274 91) 121),(R Z2222 u75 75),Z3328⟩,⟨Z566,Z1640,Z2541,Z3639⟩,⟨(R Z904 u17 17),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2769,Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2050,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z403,(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2335,Z3430⟩,⟨(R (R Z666 u69 69) u78 78),(R Z1734 u33 33),Z2594,Z3694⟩,⟨Z943,(R u101 Z1889 101),(R Z2804 u117 117),(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z4163,Z161,Z161⟩,Z1199,(R u121 Z2093 121),(R (R Z3206 u94 94) u122 122)⟩,⟨Z463,(R u30 Z1504 30),(R Z2379 u78 78),Z3505⟩,⟨Z784,Z1765,Z2646,Z3811⟩,⟨Z992,(R u101 Z1938 101),(R (R Z2856 u117 117) u127 127),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4043,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨Z188,Z1226,Z2170,(R Z3314 u127 127)⟩,⟨(R Z511 u78 78),(R u91 Z1584 91),Z2476,Z3604⟩,⟨(R Z825 u78 78),Z1810,Z2693,Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),Z2031,(R u121 Z2944 121)⟩,⟨(R Z352 u69 69),(R u30 Z1305 30),(R (R Z2299 u47 47) u173 173),Z3359⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1654 u92 92) u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3645⟩,⟨Z921,Z1854,(R Z2778 u53 53),Z3930⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,(R u85 Z1168 85),Z2055,(R u57 Z3111 57)⟩,⟨(R u1 Z408 1),(R u30 (R u21 Z1452 21) 30),Z2346,Z3469⟩,⟨Z727,Z1750,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3743⟩,⟨(R (R Z962 u17 17) u27 27),Z1905,Z2813,(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨Z172,Z1203,(R u121 Z2106 121),(R u63 Z3226 63)⟩,⟨Z475,(R u30 Z1515 30),Z2413,Z3521⟩,⟨Z794,Z1773,Z2677,Z3817⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1957,Z2869,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4067,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z2016,(R u57 Z2927 57)⟩,⟨Z286,Z1232,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨Z519,(R u91 Z1596 91),(R Z2484 u108 108),Z3610⟩,⟨Z894,(R Z1817 u97 97),Z2698,Z3909⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z2042,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z374 u136 136),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2313 101),Z3388⟩,⟨(R (R Z612 u75 75) u92 92),Z1712,Z2580,Z3663⟩,⟨Z925,Z1867,Z2793,Z3936⟩⟩,⟨⟨⟨Z151,Z4139,Z151,Z151⟩,Z1187,Z2061,(R u121 Z3138 121)⟩,⟨(R Z429 u137 137),(R u21 Z1462 21),Z2356,Z3488⟩,⟨(R Z771 u75 75),Z1754,Z2630,Z3749⟩,⟨(R u91 Z971 91),(R u37 Z1910 37),(R u63 Z2824 63),Z3963⟩⟩,⟨⟨Z176,Z1214,Z2135,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z484 u14 14),(R u30 (R Z1525 u14 14) 30),Z2426,Z3545⟩,⟨(R Z798 u14 14),Z1785,Z2681,Z3822⟩,⟨Z1027,(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u92 92),(R u101 Z1986 101),Z2901⟩,⟨Z181,Z1219,Z2148,Z3305⟩,⟨Z500,(R u63 Z1562 63),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3555⟩,⟨Z811,Z1797,Z2686,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),Z2022,(R u121 Z2937 121)⟩,⟨(R Z326 u5 5),(R u121 (R u91 Z1265 91) 121),(R (R Z2219 u75 75) u108 108),Z3325⟩,⟨(R Z537 u27 27),Z1614,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3633⟩,⟨Z899,Z1831,Z2766,(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),Z2047,(R (R Z3099 u108 108) u122 122)⟩,⟨Z400,(R (R u91 Z1389 91) u92 92),Z2329,Z3425⟩,⟨(R (R Z617 u92 92) u108 108),Z1728,(R Z2591 u122 122),Z3689⟩,⟨(R Z933 u81 81),(R u37 Z1875 37),Z2799,(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,Z4150,Z158,Z158⟩,Z1193,(R u57 Z2076 57),Z3187⟩,⟨(R Z455 u75 75),(R u85 Z1493 85),Z2369,Z3500⟩,⟨Z777,(R Z1760 u97 97),Z2643,Z3773⟩,⟨(R Z985 u81 81),(R u101 Z1934 101),Z2842,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u101 Z1996 101),Z2909⟩,⟨Z185,Z1223,(R (R Z2167 u108 108) u122 122),Z3309⟩,⟨(R Z507 u78 78),(R Z1574 u27 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3601⟩,⟨Z821,Z1801,Z2690,Z3897⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),Z2028,(R u121 Z2941 121)⟩,⟨Z343,(R u121 (R u91 Z1277 91) 121),Z2276,Z3351⟩,⟨Z567,Z1641,Z2548,Z3641⟩,⟨(R Z906 u17 17),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2770,Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),Z2051,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z404,(R u91 (R Z1393 u75 75) 91),Z2340,Z3445⟩,⟨(R (R Z668 u69 69) u78 78),(R Z1735 u33 33),Z2606,Z3696⟩,⟨Z946,(R u101 Z1891 101),Z2806,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨Z162,Z1200,(R u121 Z2096 121),(R (R Z3207 u94 94) u122 122)⟩,⟨Z469,(R u30 Z1507 30),(R Z2380 u78 78),Z3506⟩,⟨Z785,Z1770,Z2674,Z3813⟩,⟨Z995,(R u101 Z1939 101),(R (R Z2858 u117 117) u127 127),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨Z190,Z1227,Z2185,(R Z3315 u127 127)⟩,⟨Z513,(R u91 Z1585 91),Z2477,Z3606⟩,⟨(R Z827 u78 78),Z1811,Z2694,Z3906⟩⟩,⟨⟨⟨Z87,Z4110,Z87,Z87⟩,(R Z1128 u94 94),Z2033,(R (R u121 Z2945 121) u122 122)⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3372⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1655 u92 92) u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3649⟩,⟨Z922,Z1860,Z2790,Z3931⟩⟩,⟨⟨⟨Z146,Z4134,Z146,Z146⟩,(R u85 Z1169 85),Z2056,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z415 1),(R u30 (R u21 Z1455 21) 30),(R Z2351 u14 14),Z3470⟩,⟨Z730,Z1751,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3745⟩,⟨(R u91 Z967 91),(R u37 Z1906 37),(R u63 Z2814 63),(R (R Z3957 u14 14) u78 78)⟩⟩,⟨⟨Z173,Z1205,Z2117,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z479,(R u30 Z1518 30),Z2415,Z3522⟩,⟨Z795,Z1774,Z2678,Z3818⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1958,Z2875,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),Z2017,(R u57 Z2928 57)⟩,⟨Z289,Z1235,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3319⟩,⟨Z521,(R Z1603 u127 127),(R Z2486 u108 108),Z3611⟩,⟨Z895,Z1818,Z2699,Z3910⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4115,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),Z2043,(R u121 Z3039 121)⟩,⟨(R Z375 u136 136),(R (R Z1338 u92 92) u122 122),(R u101 Z2316 101),Z3412⟩,⟨(R (R Z613 u75 75) u108 108),Z1723,Z2583,Z3665⟩,⟨Z927,(R Z1868 u108 108),Z2794,Z3937⟩⟩,⟨⟨⟨Z152,Z4141,Z152,Z152⟩,Z1188,Z2064,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u65 Z437 65),(R u21 Z1464 21),Z2358,Z3491⟩,⟨(R Z772 u75 75),Z1755,Z2636,Z3756⟩,⟨Z972,(R u37 Z1911 37),(R u63 Z2826 63),Z3964⟩⟩,⟨⟨Z177,Z1215,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3301⟩,⟨Z488,Z1553,(R Z2432 u127 127),Z3546⟩,⟨(R Z801 u14 14),(R Z1787 u33 33),Z2682,Z3823⟩,⟨Z1031,(R u37 Z1971 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4035,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1040 u92 92),(R u101 Z1987 101),Z2906⟩,⟨Z182,Z1220,Z2161,Z3306⟩,⟨Z501,(R u63 Z1563 63),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3557⟩,⟨Z812,Z1798,Z2687,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2023,(R u121 Z2938 121)⟩,⟨Z331,(R u121 Z1268 121),(R (R Z2220 u75 75) u108 108),Z3326⟩,⟨(R Z538 u27 27),(R u30 Z1620 30),(R u121 Z2516 121),Z3635⟩,⟨Z901,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2767,Z3919⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u151 151),Z2048,(R (R Z3100 u92 92) u122 122)⟩,⟨Z401,(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2330,Z3427⟩,⟨(R (R Z639 u5 5) u14 14),Z1729,(R Z2592 u122 122),Z3690⟩,⟨(R Z934 u81 81),(R u37 Z1879 37),(R Z2802 u117 117),(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,Z4152,Z159,Z159⟩,Z1195,(R u57 Z2080 57),Z3198⟩,⟨Z459,(R Z1496 u94 94),Z2372,Z3501⟩,⟨Z782,(R Z1761 u97 97),Z2644,Z3774⟩,⟨Z989,(R u101 Z1936 101),Z2851,Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4041,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1050 21),(R u101 Z1997 101),Z2910⟩,⟨Z186,Z1224,(R Z2168 u122 122),Z3310⟩,⟨(R Z508 u78 78),(R u91 Z1580 91),Z2465,Z3602⟩,⟨Z822,Z1808,Z2691,Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4105,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),Z2029,(R u121 Z2942 121)⟩,⟨(R Z347 u69 69),Z1288,(R u37 Z2281 37),Z3352⟩,⟨Z570,Z1642,Z2551,Z3642⟩,⟨(R Z908 u17 17),Z1850,(R Z2776 u53 53),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4129,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),Z2052,Z3105⟩,⟨Z405,Z1447,Z2341,Z3447⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1737 u33 33),Z2610,Z3697⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1895 101),(R u63 Z2811 63),(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨Z163,Z1201,(R u121 Z2100 121),(R (R Z3209 u94 94) u122 122)⟩,⟨Z473,(R u30 Z1511 30),Z2409,Z3517⟩,⟨Z786,Z1771,Z2675,Z3814⟩,⟨Z1001,(R u101 Z1940 101),Z2859,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),Z2009,(R u57 Z2925 57)⟩,⟨Z191,Z1228,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3316⟩,⟨Z516,Z1587,(R Z2482 u108 108),Z3608⟩,⟨(R Z829 u78 78),(R Z1813 u97 97),Z2696,Z3907⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4111,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,Z2034,(R u121 Z3027 121)⟩,⟨Z372,Z1322,(R u101 Z2310 101),Z3376⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1656 u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩,⟨Z923,(R Z1865 u108 108),Z2791,Z3932⟩⟩,⟨⟨⟨Z149,Z4137,Z149,Z149⟩,(R u85 Z1170 85),Z2057,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z420 1),(R u21 Z1458 21),(R Z2353 u14 14),Z3471⟩,⟨Z736,Z1752,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3746⟩,⟨Z968,(R u37 Z1907 37),(R u63 Z2815 63),(R (R Z3958 u14 14) u78 78)⟩⟩,⟨⟨Z174,Z1206,Z2122,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z480 u14 14),(R u30 (R Z1521 u14 14) 30),Z2417,Z3524⟩,⟨Z796,Z1775,Z2679,Z3820⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 (R u21 Z1078 21) 30),Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z295 u69 69) u78 78),(R u57 Z1242 57),Z2213,Z3321⟩,⟨Z525,Z1606,(R Z2487 u108 108),Z3612⟩,⟨Z896,Z1819,Z2753,Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),Z2044,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z376 u136 136),(R (R Z1339 u94 94) u122 122),(R u101 Z2317 101),Z3415⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z1724,Z2586,Z3666⟩,⟨Z929,(R Z1869 u108 108),Z2795,Z3938⟩⟩,⟨⟨⟨Z155,Z4144,Z155,Z155⟩,Z1189,(R u57 Z2067 57),Z3158⟩,⟨(R u65 Z440 65),(R u85 Z1487 85),Z2361,Z3495⟩,⟨(R Z773 u75 75),Z1756,Z2639,Z3765⟩,⟨(R u91 Z980 91),(R u37 Z1913 37),(R Z2829 u53 53),Z3966⟩⟩,⟨⟨Z178,Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3302⟩,⟨Z489,Z1556,(R Z2434 u127 127),Z3547⟩,⟨Z808,(R Z1788 u33 33),Z2683,Z3824⟩,⟨(R Z1036 u92 92),(R u37 Z1974 37),Z2896,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
