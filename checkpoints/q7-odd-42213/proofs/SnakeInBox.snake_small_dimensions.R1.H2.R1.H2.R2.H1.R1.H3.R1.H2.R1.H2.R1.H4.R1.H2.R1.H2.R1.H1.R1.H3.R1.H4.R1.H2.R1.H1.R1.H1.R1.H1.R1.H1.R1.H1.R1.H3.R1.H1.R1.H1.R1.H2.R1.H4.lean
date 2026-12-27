import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2689654 : Store4 := (node (node (node (node (node (lf 57349) (lf 1941677) (lf 136903762026649) (lf 3178789)) (node (lf 11745239183) (lf 29140480991253) (lf 59380406698020) (lf 3187075)) (node (lf 12282175639) (lf 12819325111) (lf 7449927727) (lf 1867876)) (node (lf 125906229469349) (lf 16040714383) (lf 68727732019293) (lf 125906229469349))) (node (node (lf 10000343173) (lf 12819226767) (lf 68725987057755) (lf 3211569)) (node (lf 3422740499) (lf 135802505322663) (lf 56631426072614) (lf 1245208)) (node (lf 17593863946260) (lf 1459221259950268420) (lf 132507191877809) (lf 125359358771296)) (node (lf 56628540137479) (lf 1080978823360118928) (lf 141304224751809) (lf 56628540137479))) (node (node (lf 10134560903) (lf 62125695639569) (lf 16980386013) (lf 3162443)) (node (lf 10182981059645083369476) (lf 16845856923) (lf 136904835915945) (lf 126455112319016)) (node (lf 1269909) (lf 126457663250566) (lf 2023651) (lf 1269909)) (node (lf 1384489) (lf 50583239802900) (lf 3252619) (lf 1384489))) (node (node (lf 9740061028098481635332) (lf 132504104607913) (lf 1153045214430691536) (lf 3293535)) (node (lf 117110136283269) (lf 2072749) (lf 13429734148748914294828) (lf 126456051843126)) (node (lf 1297089473536073752) (lf 6241755149) (lf 2039929) (lf 1297089473536073752)) (node (lf 163831125229612) (lf 119311441748119) (lf 3326229) (lf 163831125229612)))) (node (node (node (lf 1106053) (lf 7449485359) (lf 1117012018962530456) (lf 3326245)) (node (lf 13892968591) (lf 3557064724) (lf 128108474179749) (lf 98965710602256)) (node (lf 118209782161559) (lf 4362584112) (lf 132507191861423) (lf 2064508)) (node (lf 125906229436549) (lf 62128917192781) (lf 68727664902236) (lf 125906229436549))) (node (node (lf 13221601413) (lf 1450033) (lf 68725987057741) (lf 3211583)) (node (lf 14161207443) (lf 1107986125593821334) (lf 131407143297191) (lf 125354526933016)) (node (lf 84122707067016) (lf 125908377182341) (lf 9445818464107210014896) (lf 138553498501216)) (node (lf 100617059377319) (lf 5704933395) (lf 141303956250849) (lf 100617059377319))) (node (node (lf 13355835527) (lf 97318524493969) (lf 794715) (lf 3293515)) (node (lf 12147925139) (lf 1532085) (lf 136905372803241) (lf 105565196386356)) (node (lf 120956615032972) (lf 181425459019852) (lf 2056403) (lf 120956615032972)) (node (lf 26940786647049) (lf 121510599237829) (lf 3326211) (lf 26940786647049))) (node (node (lf 84122371432581) (lf 3959857203) (lf 140752589619408) (lf 3228003)) (node (lf 30238247673863) (lf 4362592315) (lf 132507057823949) (lf 1572928)) (node (lf 55528357437477) (lf 15906480325) (lf 136905708339416) (lf 55528357437477)) (node (lf 12483674284) (lf 1108004270019068054) (lf 3293463) (lf 12483674284)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 8255152219) (lf 3326247)) (node (lf 792713258540826760) (lf 30239992635415) (lf 1062975421309026468) (lf 117657408552976)) (node (lf 12282159239) (lf 17248559295) (lf 1974385) (lf 126458065109076)) (node (lf 1368103) (lf 12396716465226540220432) (lf 16980599021) (lf 1368103))) (node (node (lf 1105927) (lf 62126769446959) (lf 123709890978005) (lf 3227973)) (node (lf 46730922074131) (lf 4228341787) (lf 9076843046387410583718) (lf 138548666662936)) (node (lf 118757524684936) (lf 56630687948871) (lf 1007715) (lf 138553901154406)) (node (lf 127005875314855) (lf 14698586323) (lf 1157563659344281824) (lf 127005875314855))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 745559) (lf 3162451)) (node (lf 12147957909) (lf 1581237) (lf 68727060930661) (lf 131953475846196)) (node (lf 12751945878) (lf 14631420108) (lf 1728691) (lf 12751945878)) (node (lf 26391030824968) (lf 972894631594852500) (lf 3326217) (lf 26391030824968))) (node (node (lf 756688309476966532) (lf 3959840787) (lf 194620404039779) (lf 3309933)) (node (lf 47832446984199) (lf 4228341815) (lf 1135039063399170220) (lf 125357211287616)) (node (lf 29140078338053) (lf 7449747535) (lf 8389615675) (lf 29140078338053)) (node (lf 7315234853) (lf 123709622509781) (lf 3244315) (lf 7315234853)))) (node (node (node (lf 1409392645) (lf 16040468655) (lf 16846119067) (lf 3260715)) (node (lf 936845489248239752) (lf 30239925518358) (lf 56631493189671) (lf 136349106503696)) (node (lf 1253401) (lf 55531042086981) (lf 62129789599792) (lf 125358687682646)) (node (lf 30239321546759) (lf 132506252353741) (lf 909375) (lf 30239321546759))) (node (node (lf 1543626759) (lf 35737416605713) (lf 123709890928845) (lf 3211591)) (node (lf 46732801155093) (lf 2056379) (lf 136904835916005) (lf 1376296)) (node (lf 1269907) (lf 127008023109831) (lf 811059) (lf 1269907)) (node (lf 127005338427527) (lf 981902380739747986) (lf 3162371) (lf 127005338427527))) (node (node (lf 22541666164741) (lf 106114751766673) (lf 6510321745) (lf 3293533)) (node (lf 117110136316053) (lf 2072769) (lf 68727060930605) (lf 116560447045686)) (node (lf 53328528744465) (lf 7315529805) (lf 16712130743) (lf 53328528744465)) (node (lf 1044931881915957384) (lf 5839151175) (lf 3178773) (lf 1044931881915957384))) (node (node (lf 13758505101) (lf 12148170899) (lf 59930162520101) (lf 3285391)) (node (lf 10268893331) (lf 12953575611) (lf 62129856897103) (lf 138551351017536)) (node (lf 10773348927599370608644) (lf 14027448519) (lf 16980598971) (lf 10773348927599370608644)) (node (lf 1417381) (lf 123709622509721) (lf 3211553) (lf 1417381))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 136904298930329) (lf 3227941)) (node (lf 13892722831) (lf 3557179428) (lf 55531914428452) (lf 3219847)) (node (lf 14429659287) (lf 12819292335) (lf 13503521126143398363182) (lf 1884262)) (node (lf 125905424130181) (lf 1071971074416623758) (lf 68727664902236) (lf 125905424130181))) (node (node (lf 11074084997) (lf 16040583343) (lf 68725718605909) (lf 3260721)) (node (lf 5570224147) (lf 855784546461073558) (lf 60480052314150) (lf 116558433779736)) (node (lf 13745371906056) (lf 125908377247941) (lf 132507057856721) (lf 126458870415456)) (node (lf 10846928735012546469894) (lf 1728595) (lf 141304224686305) (lf 10846928735012546469894))) (node (node (lf 11208302727) (lf 62126769446929) (lf 14832804045) (lf 3195211)) (node (lf 10268876947) (lf 12953542837) (lf 136905372803301) (lf 131952670539816)) (node (lf 1269901) (lf 647245) (lf 2023635) (lf 1269901)) (node (lf 26940786663461) (lf 46734747664404) (lf 3260675) (lf 26940786663461))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 123709823844560) (lf 3318163)) (node (lf 1237015) (lf 1135012671697354924) (lf 13429788193594314162220) (lf 131953610063926)) (node (lf 1297089473536073744) (lf 14027432133) (lf 1153058410315186392) (lf 1297089473536073744)) (node (lf 1433773) (lf 119311441649815) (lf 3211543) (lf 1433773)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 1117015867454570648) (lf 3211559)) (node (lf 44532435656713) (lf 99517749035156) (lf 1062977070778040516) (lf 100065222246416)) (node (lf 12282159251) (lf 4362584096) (lf 131407143362735) (lf 117661971955796)) (node (lf 810742502202318980) (lf 53331750395921) (lf 8389492828) (lf 810742502202318980))) (node (node (lf 11074183301) (lf 35737416622121) (lf 68725718556749) (lf 3277119)) (node (lf 7748434236364146507923) (lf 1107989974220062870) (lf 9076870068535266394310) (lf 126454038577176)) (node (lf 972861642219094152) (lf 116561924366468) (lf 8892402629997261095088) (lf 126459138850916)) (node (lf 96218610196615) (lf 5839151123) (lf 141303956250817) (lf 96218610196615))) (node (node (lf 11208417415) (lf 132503030849705) (lf 6510272591) (lf 3342667)) (node (lf 14295408787) (lf 16980074677) (lf 1080992019110461608) (lf 1474612)) (node (lf 10403111055) (lf 1695949) (lf 2056371) (lf 10403111055)) (node (lf 26391030841380) (lf 119311307415701) (lf 3350935) (lf 26391030841380))) (node (node (lf 92918464454789) (lf 3557187603) (lf 1153045214430691536) (lf 3309923)) (node (lf 47830433718279) (lf 35738356211759) (lf 132507057823917) (lf 116561118134336)) (node (lf 29139809902597) (lf 13758931085) (lf 140754200363224) (lf 29139809902597)) (node (lf 1417261) (lf 9076770979996205891734) (lf 3326231) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 745555) (lf 3162411)) (node (lf 936828446616682632) (lf 34638307581975) (lf 1062977070777794724) (lf 123154966773776)) (node (lf 14429642887) (lf 141300197744817) (lf 62129856946225) (lf 131955623329876)) (node (lf 30239724216359) (lf 132506252353743) (lf 141304224653533) (lf 30239724216359))) (node (node (lf 1543577607) (lf 35737416605737) (lf 15101305051) (lf 3260741)) (node (lf 46732801122323) (lf 549473243359494170) (lf 9076870068535266164902) (lf 98967321215016)) (node (lf 118757524668552) (lf 56630687883271) (lf 1007699) (lf 136355548954736)) (node (lf 127004935774343) (lf 14295916691) (lf 1157563659344281792) (lf 127004935774343))) (node (node (lf 1122313) (lf 106114751766697) (lf 712783) (lf 3227987)) (node (lf 14295441557) (lf 16980123829) (lf 62129722662989) (lf 138550545711156)) (node (lf 12751913102) (lf 1679437) (lf 1126035161941164210) (lf 12751913102)) (node (lf 792726454291169416) (lf 990909030104334484) (lf 3178765) (lf 792726454291169416))) (node (node (lf 1207006484530044932) (lf 11289668611578937106450) (lf 15504023779) (lf 3342701)) (node (lf 10256632912558071889926) (lf 4228309039) (lf 1135037413527748780) (lf 126456722931776)) (node (lf 55528894341157) (lf 647239) (lf 1007707) (lf 55528894341157)) (node (lf 11879686309) (lf 136903762043093) (lf 3277083) (lf 11879686309)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 1126020867820241050) (lf 3309867)) (node (lf 1543675923) (lf 34088551759894) (lf 61029808136231) (lf 138548129792016)) (node (lf 18143619768341) (lf 46734412128261) (lf 62129655382064) (lf 126458199326806)) (node (lf 56628540153895) (lf 123709085556881) (lf 8188182590) (lf 56628540153895))) (node (node (lf 2617434119) (lf 62126769446957) (lf 139103322218709) (lf 3227975)) (node (lf 46732801122309) (lf 12819325107) (lf 128108608659625) (lf 116559507521576)) (node (lf 1532059) (lf 118211393151111) (lf 679987) (lf 1532059)) (node (lf 127005875298439) (lf 1744981) (lf 3187075) (lf 127005875298439))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 6510321697) (lf 3342685)) (node (lf 12147925125) (lf 1482925) (lf 62129722466349) (lf 117659958689846)) (node (lf 53330676293657) (lf 6241755205) (lf 16577781975) (lf 53330676293657)) (node (lf 1044931881915941000) (lf 5839052823) (lf 3195157) (lf 1044931881915941000))) (node (node (lf 918828891648401540) (lf 12550856883) (lf 55531981545509) (lf 3309935)) (node (lf 100615582834835) (lf 106115691372719) (lf 7584211023) (lf 1736788)) (node (lf 99517413531813) (lf 16040730831) (lf 16846119099) (lf 99517413531813)) (node (lf 11611185293) (lf 136903762043033) (lf 3244321) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 1117015867454570708) (lf 3260709)) (node (lf 11745222791) (lf 3557179412) (lf 59380406452260) (lf 83572547584016)) (node (lf 100615582834823) (lf 1581121) (lf 132507192058063) (lf 1966192)) (node (lf 125906229502117) (lf 1712209) (lf 8389607532) (lf 125906229502117))) (node (node (lf 13221568645) (lf 16040452239) (lf 53332555767885) (lf 3326257)) (node (lf 3025491222364862709779) (lf 1107989974220161190) (lf 128108608413863) (lf 117657945423896)) (node (lf 17593863946248) (lf 117111747289221) (lf 141303419347121) (lf 131956428636256)) (node (lf 10847144907794660253702) (lf 5839167571) (lf 141304224686273) (lf 10847144907794660253702))) (node (node (lf 13355786375) (lf 91882494649641645491191824) (lf 16980353237) (lf 3244363)) (node (lf 99516071190675) (lf 1581243) (lf 132506789388457) (lf 138549740404776)) (node (lf 14832279693) (lf 745549) (lf 2023603) (lf 14832279693)) (node (lf 22542605918217) (lf 50583239688212) (lf 3293443) (lf 22542605918217))) (node (node (lf 92918464454791) (lf 1466419) (lf 140752589652184) (lf 3342687)) (node (lf 30238247673875) (lf 1564735) (lf 13429788191944442740780) (lf 136351656640566)) (node (lf 1351717) (lf 15906513101) (lf 140754200477928) (lf 1351717)) (node (lf 1532077) (lf 1108004270019068102) (lf 3227927) (lf 1532077)))) (node (node (node (lf 1204359) (lf 3154436111) (lf 1117015867454554264) (lf 3227943)) (node (lf 2951623176328392572936) (lf 1499191) (lf 1062977070778040484) (lf 1179664)) (node (lf 14429642899) (lf 35738289045536) (lf 131957436039342) (lf 123159530176596)) (node (lf 1026915284316102788) (lf 62128917192721) (lf 141304224768237) (lf 1026915284316102788))) (node (node (lf 13221666949) (lf 26941189333009) (lf 12839366271999406669900) (lf 3350935)) (node (lf 1220629) (lf 9076653868811560468630) (lf 9076870068535266394278) (lf 131951596797976)) (node (lf 118757524684948) (lf 125358017388676) (lf 9445818464106941382832) (lf 131956697071716)) (node (lf 127005338443943) (lf 12470404365078758055954) (lf 141303956119745) (lf 127005338443943))) (node (node (lf 13355901063) (lf 106114751783057) (lf 794711) (lf 3211601)) (node (lf 117110136283283) (lf 2072763) (lf 1117024664621449384) (lf 116560312827956)) (node (lf 104463940632718) (lf 1794253) (lf 1859795) (lf 104463940632718)) (node (lf 22542538801160) (lf 990910679573217476) (lf 3178761) (lf 22542538801160))) (node (node (lf 92919001325701) (lf 3959873587) (lf 1859683) (lf 3178861)) (node (lf 47832447000599) (lf 4362592311) (lf 139104127590573) (lf 117660629778496)) (node (lf 55528894308389) (lf 15906611405) (lf 1024123) (lf 55528894308389)) (node (lf 3288703013) (lf 1108004270018969750) (lf 3162395) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 11879702695) (lf 1007707) (lf 3195179)) (node (lf 936845489248256140) (lf 34088551858214) (lf 1892455) (lf 126453501706256)) (node (lf 14429905047) (lf 140750441922736) (lf 62129789829200) (lf 138552693194836)) (node (lf 25841275035655) (lf 123709085573265) (lf 1153060609606910172) (lf 25841275035655))) (node (node (lf 2617319431) (lf 26941055115281) (lf 14832853205) (lf 3293509)) (node (lf 29138736029701) (lf 1564859) (lf 9076870067985174806694) (lf 100066832859176)) (node (lf 155037179535378) (lf 1468220762757849094) (lf 1007667) (lf 138554572243056)) (node (lf 100617059360903) (lf 14698602707) (lf 1157563658807279808) (lf 100617059360903))) (node (node (lf 13745036271623) (lf 97318390276241) (lf 1576312652178309198) (lf 3178845)) (node (lf 99516071190661) (lf 1581229) (lf 62129722662957) (lf 105565330604086)) (node (lf 104463940632718) (lf 5436448837) (lf 16712130791) (lf 104463940632718)) (node (lf 1044931881915957412) (lf 990910679573102740) (lf 3260685) (lf 1044931881915957412))) (node (node (lf 9731940485) (lf 12282405043) (lf 1876069) (lf 3211631)) (node (lf 10256777027746147745798) (lf 11732417495893935570990) (lf 1957999) (lf 131954281152576)) (node (lf 55528894275589) (lf 909391) (lf 1007675) (lf 55528894275589)) (node (lf 1450157) (lf 119311441764505) (lf 3326235) (lf 1450157)))) (node (node (node (lf 4630683653) (lf 11745419407) (lf 1810525) (lf 3326251)) (node (lf 3422724115) (lf 105015642841255) (lf 60480052543558) (lf 100065759117336)) (node (lf 13745439023113) (lf 55531042021381) (lf 141303419363565) (lf 131955757547606)) (node (lf 56627600613383) (lf 132505178579089) (lf 141304224751857) (lf 56627600613383))) (node (node (lf 4764917767) (lf 35737416572945) (lf 15101305045) (lf 3293511)) (node (lf 10182836929063844724740) (lf 16845889723) (lf 136905372803303) (lf 123156577386536)) (node (lf 1794203) (lf 127008023044231) (lf 67076786634802) (lf 1794203)) (node (lf 819750800968704134) (lf 51132995510293) (lf 3195139) (lf 819750800968704134))) (node (node (lf 9739988966106397196292) (lf 132503030833297) (lf 6510223393) (lf 3211615)) (node (lf 14295408773) (lf 16980025517) (lf 68726792429645) (lf 123157516910646)) (node (lf 53330676293649) (lf 7315497029) (lf 16577781943) (lf 53330676293649)) (node (lf 385069) (lf 47834259308566) (lf 3277077) (lf 385069))) (node (node (lf 1216014783430647814) (lf 12282388627) (lf 59930162274341) (lf 3342703)) (node (lf 118207768879251) (lf 12953575607) (lf 7584210991) (lf 1753174)) (node (lf 125905692598437) (lf 16040714439) (lf 138555311210682) (lf 125905692598437)) (node (lf 15906218149) (lf 136904298930389) (lf 3293473) (lf 15906218149))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 1008925627905638552) (lf 3309861)) (node (lf 13892706439) (lf 29140413874196) (lf 130307766132933) (lf 92368640737296)) (node (lf 118207768879239) (lf 35738356162593) (lf 132507192058031) (lf 2031736)) (node (lf 125905692565637) (lf 62128917192783) (lf 8389607516) (lf 125905692565637))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 68725987057749) (lf 3309875)) (node (lf 10134659219) (lf 1107989974220161174) (lf 127008828350631) (lf 123155503644696)) (node (lf 17593863929864) (lf 125907840311429) (lf 9445818464107210014928) (lf 136354475212896)) (node (lf 10847144912193109417990) (lf 6107603027) (lf 141304224555201) (lf 10847144912193109417990))) (node (node (lf 11208351879) (lf 106114751783081) (lf 6510305367) (lf 3260747)) (node (lf 117108257235091) (lf 16980123835) (lf 136904835899561) (lf 100067638165556)) (node (lf 1810581) (lf 745551) (lf 2056419) (lf 1810581)) (node (lf 26940786663433) (lf 119311307530437) (lf 3318163) (lf 26940786663433))) (node (node (lf 92919001325703) (lf 3691421747) (lf 140752589652176) (lf 3162467)) (node (lf 47830433718291) (lf 35738356244535) (lf 139104396091621) (lf 138550679928886)) (node (lf 29140078370853) (lf 14832738501) (lf 140754200477912) (lf 29140078370853)) (node (lf 1532079) (lf 972895731106496662) (lf 3277079) (lf 1532079)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 761947) (lf 3309863)) (node (lf 2951695233922430500872) (lf 34638307680295) (lf 1044961022799544484) (lf 116557896908816)) (node (lf 118209782145171) (lf 4362469408) (lf 131407076245678) (lf 125358553464916)) (node (lf 1026919682631049348) (lf 12396644407632502292496) (lf 139105067180253) (lf 1026919682631049348))) (node (node (lf 13221798021) (lf 62125695688745) (lf 12839492374438441861196) (lf 3178821)) (node (lf 29138736029715) (lf 4228341811) (lf 8781695141208057757862) (lf 136349643374616)) (node (lf 972861642219094152) (lf 1630279) (lf 9445818463007429755056) (lf 136354877866086)) (node (lf 100616656707719) (lf 14430150867) (lf 141303419248833) (lf 100616656707719))) (node (node (lf 13356032135) (lf 132504104607919) (lf 794703) (lf 3342673)) (node (lf 10268876933) (lf 12953493677) (lf 1941613) (lf 123157382692916)) (node (lf 10335993998) (lf 1794255) (lf 1859763) (lf 10335993998)) (node (lf 26391030841352) (lf 990910679573217428) (lf 3227913) (lf 26391030841352))) (node (node (lf 92919001391241) (lf 3691405331) (lf 6913040483) (lf 3195245)) (node (lf 47832446984211) (lf 4362592303) (lf 1080994217999302828) (lf 123158187999296)) (node (lf 55528088969221) (lf 663631) (lf 8389615707) (lf 55528088969221)) (node (lf 7315267629) (lf 1108003719927611542) (lf 3195163) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 12819243183) (lf 14832853203) (lf 3244331)) (node (lf 936845489248256136) (lf 34088551858198) (lf 61029808365639) (lf 131951059927056)) (node (lf 118209782145159) (lf 1613893) (lf 62129789829168) (lf 123159664394326)) (node (lf 56628003282983) (lf 132505178595473) (lf 1007679) (lf 56628003282983))) (node (node (lf 4764803079) (lf 62125695672361) (lf 16980353243) (lf 3342661)) (node (lf 46730922074117) (lf 1532059) (lf 132506789404901) (lf 105564391079976)) (node (lf 155037179789339) (lf 1468229558850871302) (lf 811091) (lf 155037179789339)) (node (lf 127005875364007) (lf 14430134419) (lf 1157561459784024256) (lf 127005875364007))) (node (node (lf 22541666164743) (lf 132503030833321) (lf 1843297) (lf 3277149)) (node (lf 117108257235077) (lf 16980123821) (lf 68727060930637) (lf 1490998)) (node (lf 35736342700049) (lf 6241787981) (lf 16712130775) (lf 35736342700049)) (node (lf 8560081976655523119240) (lf 1761367) (lf 3211535) (lf 8560081976655523119240))) (node (node (lf 11611021453) (lf 12550840499) (lf 59930162520133) (lf 3244399)) (node (lf 10256777044238822162438) (lf 106115691405495) (lf 7584211047) (lf 136352327729216)) (node (lf 10773348923201055662084) (lf 647183) (lf 16980599003) (lf 10773348923201055662084)) (node (lf 15906250925) (lf 136904298930391) (lf 3178785) (lf 15906250925)))) (node (node (node (lf 4630814725) (lf 16040452263) (lf 53332555817045) (lf 3178801)) (node (lf 1812127763) (lf 100617327796375) (lf 60480052543526) (lf 105563317338136)) (node (lf 18143619751945) (lf 1459212463857246212) (lf 141303419363505) (lf 138552827412566)) (node (lf 56628540203047) (lf 132506252353681) (lf 141304224751841) (lf 56628540203047))) (node (node (lf 4765048839) (lf 62126769446953) (lf 15101305037) (lf 3342663)) (node (lf 10182981044251920580612) (lf 12550824091) (lf 132506789404841) (lf 125355600674856)) (node (lf 10403094669) (lf 117661570228358) (lf 2056439) (lf 10403094669)) (node (lf 1035923583082487942) (lf 50583239802948) (lf 3227907) (lf 1035923583082487942))) (node (node (lf 9740061023700435124228) (lf 106114751733905) (lf 53332488618016) (lf 3244383)) (node (lf 14295670933) (lf 2072757) (lf 68726792429613) (lf 125356540198966)) (node (lf 1297089471455625232) (lf 7315628109) (lf 16577650871) (lf 1297089471455625232)) (node (lf 483373) (lf 119311441748167) (lf 3293461) (lf 483373))) (node (node (lf 9731956871) (lf 1482805) (lf 59380406698052) (lf 3252619)) (node (lf 10268893319) (lf 12953575599) (lf 7449927759) (lf 1835104)) (node (lf 99517145063557) (lf 13893165199) (lf 2072701) (lf 99517145063557)) (node (lf 1417357) (lf 123709622493337) (lf 3326241) (lf 1417357))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c39bc069001d 0xa8c2a282aa80c7 0xaae05c81208547 0xefa39cc275054d) (w 0x1ea39dc5830a66 0x2e4142407b86d6 0xa5239fc2670e7b 0x5dc0f082f30326)) (q (w 0x16ec2e086010c2e 0x1d0600385b90b7e 0x1d0e2a2854f0959 0x166a3a2c0ed0241) (w 0x14d414b474789ee 0x1d2e065800e8e93 0x1d361e683cf005a 0x1d3e2ca8549079d))) (q (q (w 0xf023a8c267052d 0x3fc0074753874a 0x150c1f6475581f2 0x14fc2ca43e787ce) (w 0xbe417f81e887db 0x1d5e237849c85ff 0x1c1c3acc4010df5 0x100c37f475b8d42)) (q (w 0x1d7e350875d8e0e 0x190a3b0c0d9079d 0xffc37d47638d06 0xfe437e47658dfe) (w 0x157c15347678dfe 0x1dae2b6859a8ed3 0x17ba3b6c1b300a1 0x94c0f445ef8d06)))) (q (q (q (w 0x1dc613382868edf 0x836108820d0529 0x1bec108c0d90d95 0x171e2e385e88ee7) (w 0xd2430d86630c91 0x155c2b345e983c2 0x1dde38386fd0eeb 0xa9a3bcc5590acd)) (q (w 0x172c30e477b85ca 0xebc1e7461d83c2 0x1dfe0d782a28efb 0x14e4241478185fa) (w 0x179633f85e48f07 0xd423c2c445079d 0x17aa3c3c4350886 0xfec37e45eb8b96))) (q (q (w 0x12ca3c5c7070f13 0xa8a3c6c1b10aba 0x1544154478f8352 0x30c00747918a86) (w 0x1e5629d83c28f27 0xaa230dc61b03c1 0x3ec00747978abe 0xbb414d4799820a)) (q (w 0x1d363c3874c8f37 0xc2a3cec16d0511 0x99c142479f85da 0x1e8e063800e8f43) (w 0x33c3c947a581ae 0x1ea62b685868f4f 0x1d323d5c56d0b09 0xbb414a474d875e))))) (q (q (q (q (w 0x1ebe06781328f5b 0x154a3d8c36909e1 0x14ec14247b38af6 0x1ede053800e8f6b) (w 0x1ee61a487630ce9 0x13c23ddc67f0b7d 0x1ef6245848f03fa 0x13c40fb81fd03b5)) (q (w 0xb2c16e81e88f7f 0x1c3dd86448f83 0xca43de47bb8692 0x1f1613382828f87) (w 0xa2a3e3c67f0c89 0x10dc20d47c984ea 0x1f2e09e841a886f 0x154a21bc13d086d))) (q (q (w 0x99c14a47cd8af2 0xb3417081e88f9f 0x120a3e9c21d0fa3 0x172c2e447d582da) (w 0x172e13c80aa8b93 0xd242e986810c81 0x14943d847d780e6 0x12340ed848f03ee)) (q (w 0x14dc23f41f78302 0x7e40f44525877e 0x9d439c828b0602 0x36c064800e8f63) (w 0x1f6e13d85528fb3 0x72a3eec5030b35 0x9ec0f447df82da 0x1f8e2b685828fc3)))) (q (q (q (w 0x158a3f2c2ed0f9d 0x8fc18647e787e6 0x1fae26c85848fd3 0xbfa3f6c5130b09) (w 0x1fc618a87ef85aa 0x12943f9c5550ac9 0x185e30b81e08feb 0x1fde00385bf0b82)) (q (w 0x16fe2e085bf000d 0x14a4296836509e5 0x170609d815089e7 0x1fe638084d10e09) (w 0x56c3f4c2ed0fd1 0x1ba436b87050ff7 0xcaa3ffc6b90ffb 0xed43d9480186c6))) (q (q (w 0x200e017818a8f67 0x14aa402c61d0cf9 0x38c0904807899e 0x202e1ae85829013) (w 0xc2a406c1b10d71 0x1f84153480f82b6 0x1ea2408c1b70fc3 0x6b40f44813884e)) (q (w 0x205e3fc8582902b 0x1c0240cc0b90ee1 0x15b440b481b863a 0x20761b4832a902f) (w 0x14d4142481f804a 0x11fa410c5870172 0x19141a448238a62 0x205e21388168c8b)))))) (q (q (q (q (q (w 0x7a2161c2c303d1 0x161a412c2db0592 0xcaa299c3bf0a66 0x8fc3ef4827805e) (w 0x1ae438286cb0e02 0x1c143f486d69053 0x2e4143482b8d72 0x1ffc13a86cb105b)) (q (w 0xc32417c16504ca 0x1554153883185ca 0x1ffc37486b9047e 0x1684374815b105e) (w 0x8c038482f8b3a 0x15a41f1882e80e3 0x129435087f50aaa 0x1fd63fa859d0e0a))) (q (q (w 0x5ec13c87cd03d1 0x1b5c40c86ca8f9b 0x155400787cd105f 0x6c40b284a7009e) (w 0x5fc41747cd835a 0xf7c3fa81b10f9a 0x12942aa81650ad2 0x6b43e847cd8d42)) (q (w 0x20be2d085648feb 0x154c15f82bb02a9 0x173402f41558af2 0xaee00385b90b76) (w 0x1ffa419c38d0d19 0x13b424647ff8a22 0x7a439c8829106b 0x15540aa87ff036e)))) (q (q (q (w 0x55637485110322 0x129c0aa83df0ad1 0x1a843fa882f0f9a 0x5563e98555094a) (w 0x552253c1151055 0x56c28884a71062 0x1a8441786e9047e 0x1fd435c8555094a)) (q (w 0x129e2ce856482ab 0x55425285550e0a 0x16ec2dc800682ab 0x204c0aa87088b73) (w 0x1554203856882ab 0x5541dd84a508ae 0x16ee074812482ab 0xd42314c62905e9))) (q (q (w 0x2d409347cd827a 0x1fd61bc833e8fa7 0x1ffe37d83f30df9 0x1bea414c2670531) (w 0x113437e415582aa 0x2b420e83ce9057 0x20de1f9882a905f 0x123a41cc3391055)) (q (w 0x14ec1ee483b8652 0xce41f9874c907b 0x20e419f474d809e 0xbc0074839809e) (w 0x5543a68838907f 0x1d360b681cc82ab 0x161a41cc0770129 0x210e14288418a6a))))) (q (q (q (q (w 0x2522f6c6810bd9 0xca41ea484584ba 0x2126055800e908f 0x212e1d9827d0aa5) (w 0x32c426c1390155 0x214626787e2909f 0x1554429c3fb0ad1 0x54a0aac155094a)) (q (w 0x154c14ec29d053e 0x215e071812890ab 0x122a42cc4010ad1 0x554415485b9006) (w 0x2016402850282ab 0x154a42ec3af07d1 0x197215fc2c1057e 0xb8a160c3490ec6))) (q (q (w 0xb3c16142b7856e 0xb1416a81e88587 0x197608082a685c7 0xf523b1c3690919) (w 0xde4231485f862e 0x218e1d783d090c3 0xa1c432c5390901 0x21a61f9856890cf)) (q (w 0x21ae1ee85370939 0x21b618a824d0585 0x159a3bac3f70ee9 0x16a42b2486f87fa) (w 0x21ce2aa84bd10e3 0x155425c84730961 0xbdc17d81e890eb 0x1dd62d6877485ef)))) (q (q (q (w 0xfaa43bc3b507c9 0x43c0074879876e 0x21f6298858290f7 0x128a43fc05b0d19) (w 0x11bc24f488189ee 0x13402782a89107 0x221e1be850c910b 0x222627f85010bd1)) (q (w 0x128a445c4730959 0x220a446c4f70336 0x8c145488f89ee 0x1272448c0d50266) (w 0xbec171489389ee 0x93c1714895862a 0x145a44cc895112f 0xe4c234489b89ee))) (q (q (w 0x227e21f846a913b 0x4b2450c4d10b09 0x15a2010c1310042 0x15aa451c5550972) (w 0x229e2d488a5897a 0xb0c17f82150629 0x20411348a9859e 0x22a417f824d044f)) (q (w 0xa92454c2cf0586 0xfc442e48ab836e 0x22be02284b0915b 0xa2a458c0d907a1) (w 0x172400348b38a9e 0x22d604081528b93 0xa9245bc1890515 0x86c15448b9843e))))))) (q (q (q (q (q (q (w 0x22aa10dc2750e72 0x157439c48bb8aba 0x22fe0fc828a917b 0x230611f823d0d2d) (w 0xc0c151821d02a5 0x231623784a09187 0x1cd23d8c21b0f61 0x24234dc69b0482)) (q (w 0xc52463c043008e 0x10ec1e748c985fe 0xb5c16381e89197 0x233e23984aa919b) (w 0xa8a468c02507a1 0x40409648d385fa 0x235e20e846491ab 0xc841a487c70c61))) (q (q (w 0x1ee014807a8f8f 0x1f9a46cc5590e71 0x15642b247e78aae 0x21a62ab886891b7) (w 0x19723c0c1110f01 0x1574408465d8ab2 0x17162e280069023 0x1a2dec5bd000d)) (q (w 0x184c0f040078b86 0x184e30a81e08b87 0x9ca0f0c61903c1 0x19041a442738c4e) (w 0x186632183488c2b 0xd22313c6470691 0x192c1a446418c92 0x190e32983ac8693)))) (q (q (q (w 0x11c21d6c6510759 0x19ac23846478cd2 0x11c633384708c93 0x18522e1c6810b85) (w 0x1a041d646158d02 0x11c63408470875b 0x19ba2edc6830bb5 0x1a0c2de464b8d06)) (q (w 0x184e34186128b7b 0x173a30cc6830c31 0x19fc30145cf8cfe 0x183633f860c8c07) (w 0x18ea318c67f0c61 0x19fc321463b8cfe 0x191e33f86468c87 0x18ca302c6790c09))) (q (q (w 0x19e42ea46338cf2 0x188e33c86228bab 0x782003c679000d 0x19e431341e18cf2) (w 0x177e33185de8c4f 0x18d22fec6630bf9 0x198c31e46358cc6 0x194633186588c7b)) (q (w 0x1712329c6630cc1 0x198c32045c58cc6 0x182631686088c83 0x18422fac62d0be9) (w 0x18b42e846118c5a 0x178631685e08ba3 0x18922ffc62d0bfd 0x204415146258c5a))))) (q (q (q (q (w 0x7de26381f68c5b 0xa0a32cc16d10cd 0x1fda330c16d0f06 0xa140b5826b04d2) (w 0x8c0c646638512 0xa0a333c28b117e 0x1574258466990ca 0x13ba337c1b10cd7)) (q (w 0xf541b484ef8402 0x19fe21d86798e9e 0x7bc340c35d0bd1 0xc32341c4810906) (w 0x5fc145474f8486 0x13be27785948f07 0x13ba408c3b3001d 0xa0a432c3cd06d2))) (q (q (w 0xbec18a486782da 0x237e18b83d291bb 0x2386450853510cd 0x157c08b88c70551) (w 0x238e27a859a918f 0xc7a472c265052d 0x11fc30a816f0c5e 0x8fc187431f8902)) (q (w 0x21f643e848091cf 0x23a61d483a70f75 0xa12475c38908bd 0xfcc2b347958f2a) (w 0x6743fb48ed8aae 0x9340f447f7832e 0x3942df425984b2 0xe1c1c4834891df)))) (q (q (q (w 0x27e04f813491e3 0xd42479c4d30a29 0x66c44148f58106 0x23e607287ba91ef) (w 0x10da47dc5990a31 0x2aa21bc577076a 0x4e413c83b7021a 0x112432248fd8192)) (q (w 0x240600385e691ff 0x19c4272490381ee 0x3a42e449058c82 0x49c09280b70162) (w 0x3940588120920f 0x16402b85c89213 0xd22483c909120e 0x23c422f8425089e))) (q (q (w 0xa5a484c449120e 0x2436072890b84de 0x243e08a82fd054d 0x14f2488c55f04ea) (w 0x14ec14b491388ee 0x23ae21288ea922b 0x128248bc0070bb9 0x37c1e749198336)) (q (w 0x224e23788929237 0xfa248ec5350529 0x1dc048491f881a 0x248e48886d69243) (w 0x249637889110dbd 0xa64477c0e911dd 0x24a621387e2924f 0x1c3c495c56d1141)))))) (q (q (q (q (q (w 0x1344494492d8e2a 0x1be437886eb1253 0x24be16f823f05a2 0x247a498c4d10b15) (w 0x14f414b83a301c6 0x156c30d864904da 0x11242cc872b0c82 0x146427b84fd09f6)) (q (w 0x1174182892508ae 0x15b42c184d709b2 0x1c2449484270232 0x1cae48886e68747) (w 0xd2448fc3750a31 0x2424395493391e2 0xefc05b83208e57 0x18dc49983a70782))) (q (q (w 0xe244948925120e 0xe8c395842708be 0xe8e182892f05be 0xc7e298856f063d) (w 0xc3a1d1c3a30df5 0x242637c872b82b6 0x24960ad89290de1 0x2494494830f0de1)) (q (w 0x1cac37546f19212 0xb7c49783a30de2 0x11fc29888a08747 0xebc06f83d3062e) (w 0x13442c5841d09a2 0xe8c16f87010e12 0xc7c22c85828747 0x134428d83870712)))) (q (q (q (w 0xe1e2b88586863f 0x1bc611f82d10dd9 0x1c7c3788929063d 0xc7e16f83a30e32) (w 0xe8e0868113001d 0x166a378c11710f5 0xd22395c2070412 0x1864326487b920e)) (q (w 0x49401d81cc9213 0x19b4271492580ae 0xb7c384492f8c2a 0x24d60f7892e9267) (w 0x81c102891d0e55 0x9142e1861e923b 0x24264848390926f 0x89a49cc1ef09c5))) (q (q (w 0x71c14c42278606 0x7409341c7824a 0x3dc2f583489277 0x14e425045eb924a) (w 0x137418c8524927b 0x245e48b80c0927f 0x12824a0c7a91265 0x8144414943807a)) (q (w 0x2dc09349458412 0x11bc240494780b2 0x252e1ba849c9293 0x250a49dc0591275) (w 0x11bc23f49438076 0xb0c3e086f8929b 0xd1c1a283908f83 0x186421280c0868b))))) (q (q (q (q (w 0x26c12286210bb6 0x1f0409281270406 0x9fc0f681c902de 0xd6c1af84848723) (w 0x77c17a859a8bb7 0x19ec39582450a06 0x1904298862b0c4a 0x252424086270692)) (q (w 0x116c1c885db126a 0x1f5a17ac44f081e 0x240c01c808d06c2 0x17aa1c8c09b02de) (w 0x49c04d83910bb6 0xbd402d8235024a 0x116c22c840f089e 0x16f217ac31f1282))) (q (q (w 0x49431080e901ca 0x7b40e4816f048a 0x24ec47c81c68723 0x24d424084850a72) (w 0x1ca0e3c9250bb6 0x174c03e808d06c2 0x3942de85b90bae 0x5bc1c8812501d2)) (q (w 0x113c0e381ed0392 0x247422d8459081e 0x1f64a0831f05ea 0x3020e3c35f1269) (w 0x17a40f084250bba 0x49c04d830b05d2 0x9fc0e4816f024a 0x103c119822b02b6)))) (q (q (q (w 0x19d43ee41e1889e 0x14c42f4861905d2 0x7842ed84811292 0xc7c207844f038e) (w 0x1f4119822b1282 0x71e1af847e80fb 0xf4a0f0c46f1285 0x116404642f5875e)) (q (w 0x17543118073048a 0x245c06080390bba 0x116c09281270136 0x109c0f681c902de) (w 0xe62b6872b0852 0x69c30785c701ed 0x245c49d848308de 0x73409281270136))) (q (q (w 0x1ce492856d0e56 0x1f72060c4df0b09 0x494039819b0526 0x19d4122805b039a) (w 0x113c30a86190c3e 0x109c13f803908b6 0x30439584210852 0xba418540398ada)) (q (w 0xe4622785e900e7 0x1084214803902b6 0xe62b680c10e56 0x174e2c084790a79) (w 0x1f22eac8230b09 0x1c0418f89410072 0x1f60db82ac8073 0x73218fc0570b75)))))))) (q (q (q (q (q (q (q (w 0x28c1e045bb8036 0x7bc2c545d78162 0xe601c830e8bd7 0x191230fc2d10dd1) (w 0xe430f4621889e 0x18862df86208073 0x1896168815b0dd1 0x15441f440398072)) (q (w 0xd541ac85248c57 0x1f0616f86f88a4b 0x1f5e071832f07cd 0xe0a3eec5750b35) (w 0x20c1cb85050672 0xd541ac873a8707 0x190433884e08e77 0x8ac119861a9047))) (q (q (w 0x141c0db84ac91f3 0x17a426e8582924b 0x1124186822b0466 0xe1c176856d089e) (w 0x157c37883e89277 0x253e1d383be9283 0x12824a8c30103d1 0x66c23780e9066a)) (q (w 0x23de2cc88f692a7 0x254e322863b12a5 0x193c1a285251211 0x1d404a4345920e) (w 0xedc06d800e8a4b 0xaa40aa81bb07de 0x9d42ab81150f62 0x97403b88c68c9f)))) (q (q (q (w 0xaa418081bf03d2 0x193c08a88d90436 0x9d443f85570382 0xf441b3832c8603) (w 0x2c066864f879e 0x20c1cb8092918f 0x241c21a8350920f 0xf3c1e883670052)) (q (w 0x134463800f01c2 0xebc1f983e907ca 0x109c49d49078aae 0x10941a2845e9213) (w 0x1444227844910f6 0xe448386fb00b6 0x1b5c380887f00a6 0x49a180c0390602))) (q (q (w 0x155c08a87b1015a 0x141c25943458dae 0xc041a2803890f7 0xfa40718124868b) (w 0x241e1d7855707e6 0x24ee22784490c81 0x1bea47fc44f11fd 0xc061808039120e)) (q (w 0x1c22483c5350f59 0x1ba438082df1212 0xf3a180c3450602 0x24621a2c3af07e6) (w 0x20c446c490988de 0x1c1436b823f022a 0x20c601c83010dd2 0xc04418828d0ff9))))) (q (q (q (q (w 0x21b411182c28603 0x16ac43f87fd9152 0x21b61c5845e9063 0x11240928953084a) (w 0x248c3fe868d089e 0x1c0437d87031062 0x16ac2b284bd11da 0x1ff601c85570602)) (q (w 0x93e12d824f03d1 0x3841a2841d0fc5 0x1684384800f0ff2 0x96e1f983af118e) (w 0x205e37d88170e11 0xfaa169c8ed05a6 0x155c12d8113067a 0x21a426583f3075e))) (q (q (w 0xb4c2d088170382 0x189401c83010ffa 0x96e12880948073 0x12c4255821f0379) (w 0x220c0e1851685a7 0xedc00743018902 0x94404080948c4b 0x94618188aa812b)) (q (w 0x24201cc0390df9 0x13dc18047fd80fe 0xdec286430188de 0x20c64a2830c902f) (w 0x75a454c03f0669 0x67c14a48ab80a6 0x23bc0d08298918f 0x248e30d86170b8a)))) (q (q (q (w 0xd4211cc239061d 0x255621c89538862 0x255e2ab83fb0acd 0x25662e1866d09c1) (w 0x256e00385e701e5 0x145a4aec59f0acd 0x168c2ca495f89a2 0x258e021800e92c3)) (q (w 0x2596201855912b9 0x16524b3c43b07a9 0x93c46e496989ce 0x3a127c2c7119a) (w 0x40c1f4496b8272 0x22ba4b7c3f912db 0x13a424948af8086 0x6d60da82a292e3))) (q (q (w 0x13c10f84a9037d 0x93e2d2824e92e7 0x159a4bac0810299 0x16742b349778b42) (w 0x4243c883ea92f3 0x844b1813092f7 0x155c1db83e892c7 0x25fe07f813092fb)) (q (w 0x122601784890319 0x260609680410265 0xc824c1c1030259 0x632317c5b90c5e) (w 0x6142464985917e 0x12f42b2498789d6 0x55425649898aaa 0x11cc246498b8956)))))) (q (q (q (q (q (w 0x263e2618564931b 0x264606780690251 0x264e25c84730915 0x8540484995899e) (w 0x88c45c49978102 0x2666088800e9173 0xebc1f5499b8216 0x267e0dd8874933b)) (q (w 0x1fc24d0c59d131d 0x262a162c2c504b2 0x268e2aa84b908e6 0x26962aa84b90ac9) (w 0xfb627383ed1341 0x1df2244c8bf0911 0x8540df477d87e2 0x26a606d88b6934f))) (q (q (w 0xc3a4d5c1171339 0x104c1e045eb8bd6 0x3b41ee49ad881e 0x26c62398552935f) (w 0x11924d9c2ed052d 0xb41e749b58b5a 0x1b43d749b7879a 0x1fb63f6859a9373)) (q (w 0x1d824ddc22502a5 0xe7c233476187fe 0x118a4dfc5a3137b 0xe4c1a849c1870a) (w 0x27162b6853c9387 0xfa24e3c55b07d5 0x158a4e4c55707e6 0xd9c1e849cb8aaa)))) (q (q (q (w 0x8f418643d1879e 0x272e25c89ca939b 0xfa24e7c43907a9 0x11924e8c3e5009a) (w 0xfcc4e849d3887e 0xfba4eac557075e 0x16a42b149d78226 0x12324ecc55707ee)) (q (w 0xcec1f749db89ce 0x277e069878493bb 0x118a4f0c43d079d 0x13dc3b549e38732) (w 0x279e1d983ce93cb 0xc224f4c473091d 0x10fc23149eb85da 0x27be13389b293db))) (q (q (w 0x80427849f181da 0x106e219841a93e7 0x15a24e8c3b513a1 0x8fc28c49f58982) (w 0x27e6068812c93ef 0x27ee1ce80790131 0xefa284c5090a51 0xed41f449fd884e)) (q (w 0x28062af82ac93ff 0xaa2501c04f0681 0x3641454a058362 0x10c022897a940f) (w 0x156442c497b8abe 0x604062828a9413 0x283630681a69417 0x1f220fdc1fb0315))))) (q (q (q (q (w 0xcf43124a0f8302 0x18962ad83e707d2 0x1db619e807f0ed9 0x1dba508c2190a19) (w 0x92c294476f848e 0xa92294c7d10a0e 0xe941ee4a138aba 0x12bc2ad833e942b)) (q (w 0x103c1a44a17895a 0x15743ed4a1986be 0xbc417985e88fb7 0x28761fe85629437) (w 0x200e24581f91005 0x1274250820f0345 0x2886239866e943f 0x288e05980bb0b91))) (q (q (w 0x3361d980cd0b95 0x8042e5c2b503d1 0x172450c4a258b2a 0x161c14285850036) (w 0x4041514a278506 0x9ac00f895a9453 0xef4142828904ce 0x4241fc83e69457)) (q (w 0x288625d8a20945b 0xd7c2e981f112b1 0xf72517c5870b0a 0x28c60788299007e) (w 0x1ea2519c4011161 0x28de1e98a35883a 0x222a51cc0e10f05 0x133c240488b836e)))) (q (q (q (w 0x28f602d81269477 0x1db251fc5510515 0x13842c2476d80ca 0x290e21387529483) (w 0x285a43dc1ad10f5 0xcfa50bc4af06f2 0x291e2568a4586fa 0x292608280670251)) (q (w 0xa92525ca470cdd 0x100c2b54a4d84f6 0x29462ac8568949f 0x222a42fc0ad10bd) (w 0xd5c28d488b8aba 0xfc44654a5386be 0xebc4e44a55875e 0x262e2aa898a9393))) (q (q (w 0x26c2128c55d04a1 0x157c4d549b18aaa 0xfb62ce83ec9357 0x21ea3b6c1130ed9) (w 0x10ac49f487b897e 0x295e0ab89cc927f 0x12ca294c4bf0a51 0x282a257c4af0a82)) (q (w 0x10ac39d44b384f2 0x29e05388788e77 0xd2243cc16d0ee1 0x1f5220fc41f084a) (w 0x15c0e647d588de 0x12245034a0b833a 0x159c2a185451162 0x209a244c40101b2))))))) (q (q (q (q (q (q (w 0x122c246836786ce 0xf72413c4e707da 0x236a458c3ab01ce 0x10242324a598992) (w 0x2976076812294b7 0x11fa40bc219102d 0x9bc14c4a5f89a6 0x202c1df4a6181de)) (q (w 0x176405e4a638856 0x7b40bc4a658b72 0x3644c28a0694cf 0x281e1ff8132930b) (w 0x1c12534c0f9001d 0x3c45324a6b871a 0x119a536c0ed01de 0x1462537c399087e))) (q (q (w 0x8e2538c205041e 0x7fc2e5423982ae 0x5440a781490442 0xa5401d80f483ff) (w 0x13c1f34221852e 0x1141f345cb8096 0x1d242cd4a738082 0x29de31f833694eb)) (q (w 0x29e622884530bd1 0xd4239ec2690e79 0xf4a53dc39b072a 0x16742b1454d8a9a) (w 0x131c5284a7d8aae 0x2a062ab897894ff 0x692541c59d14b1 0xaa2542c5c50c1e)))) (q (q (q (w 0x12ec2564a878e86 0x1732544c4730362 0x17143034a8b8b72 0x18340d14a8d82ee) (w 0xfdc4ae4a8f8c2e 0xc3c17388f89523 0x14e424f4a938616 0xbcc3e74a958532)) (q (w 0x5b41434a97833e 0x76401181d49533 0x2a762a585949537 0x4ae0838a730255) (w 0x15442a18109054d 0x185432a842c953f 0xa1400d8a8c9543 0x26c5324a8d8506))) (q (q (w 0x112c22386449547 0x2a9e1048502954b 0x2812554c0d5116d 0x3b414b4a058aba) (w 0x15745444aab84ce 0x2abe022833e955b 0x2ac6322863b066d 0x12d24ebc33d13ad)) (q (w 0x66c3e74ab3867e 0x257e27b895e956b 0xa6a26cc4d90bd1 0x35c5034ab78b32) (w 0x2ae619784ae940f 0xcaa53bc5c914ed 0x14ec4d74abb805a 0x216c2464abd8532))))) (q (q (q (q (w 0x2afe1d5853c90b7 0xf72560c5970a79 0x10f42334ac392b6 0x3b448a89ae958b) (w 0x2b1e1fb833e922b 0x2b2621d83af136d 0xa6a1f4c79107d1 0x2b364628acb87b6)) (q (w 0x2082567c1030251 0x24f43d64ad1884e 0x2a2c02e493d8336 0x2b4e0ad830c9517) (w 0x160a56ac6030c2d 0x2b3256bc56f0846 0x2b2c49e4acd8336 0x277a565c19b05da))) (q (q (w 0x66c3f249df8a86 0x2b6e17689e495b3 0x4b256ec1650511 0x134c2f44adf81a6) (w 0x843124ae189aa 0x1241a04ae38206 0x2d4057892295cb 0x2ba6477861695cf)) (q (w 0xa0a575c02b0315 0xfc42314aed84d2 0x8cc0e84aef887a 0x42c4274af182d2) (w 0x48a427c3b304fa 0x2bd60738af38162 0x2bde0b7831d0905 0x23160ce83331189)))) (q (q (q (w 0x1f7257cc4530691 0x17fc0b14afb85d2 0xdbc48f4afd8692 0x185c0cc85be923f) (w 0x2c0611f830895ff 0x2c0e2b7840f0b05 0x2c1607380eb0b91 0xc22583c5710b09)) (q (w 0x195c2174b098476 0x2c2e22986278c4e 0x189a586c1350565 0xd455e4b0f86b6) (w 0x4da55ec0ed006e 0x184c30541378562 0x160c1ab85148563 0xac40d24b1189ae))) (q (q (w 0xbbc174861a8563 0x2c561d28a629627 0xa6a423c0dd108d 0x14c424f4b178322) (w 0x21b6214886c9633 0x2c6e1058213093d 0xc243e781c30505 0x24064808220963b)) (q (w 0x213258fc16d0f89 0x5744e64b2184fa 0x2c8e0c887ce939b 0x2c9602b80eb0245) (w 0xdc593c03f039d 0x2c141ee8b29866e 0x247c30c83490c72 0x55c3a74b2b935a)))))) (q (q (q (q (q (w 0x4c0b781d0965b 0xf0c1ad8b2a82df 0xf72595c3a50782 0x17145894b2f86e6) (w 0x2cce08d830e9663 0x2cd60e7811f061d 0xd6450c862f077d 0x2cd424d85190a2e)) (q (w 0xf7448f83330b92 0x2c405b83a51666 0xccc1ee4b37847e 0x253a59ccb050b92) (w 0x18dc1a48321081e 0x73c0198a148c6f 0xc224a7c19d0666 0x11fa50ac273055e))) (q (q (w 0x191418c83bf1432 0x2ccc1ee8373082a 0x16fc50a853d074a 0x2dc1d28b390b8a) (w 0x11fe237894f0162 0x71e18c81c7077d 0x13fc59dc4510691 0x24e44a481c31106)) (q (w 0x220a49ccb390ce6 0x120c32281c306ea 0x186c1c383bd0846 0x1714237822b0466) (w 0x70e05880b70b7e 0x1914185811b165d 0xe1c29e8423055e 0x17142df861b0ae2)))) (q (q (q (w 0x2cf605880b7074a 0x285421784110a79 0x104659c85c50cb6 0x2ce41a483311295) (w 0x137c4a4494b874a 0x2cfe0cb81c50bd2 0x220c0e581691111 0x15b429e8271167e)) (q (w 0x2bd41ee837308de 0xe94211894b01ce 0x55c02f488988de 0xdcc49a8948967f) (w 0x2bd41ee81c9135a 0xf041ad893901ce 0x24d61d283c3063a 0x1a0c2c082710a79))) (q (q (w 0xf740e483731292 0x108c4a580e715ea 0xf041ad846f126a 0x8ac1d283c3063a) (w 0x10461d284108d07 0x24d648f89ad0c4d 0x2c144d6865b085d 0xf041e1835b07ba)) (q (w 0xd1c2174b41874a 0x69c10583089687 0x73c07585bd0c16 0x2d1618e8af50246) (w 0xd6c13f8af50821 0x10461d283c10786 0x104443f839f08d5 0x1a0c44487090b46))))) (q (q (q (q (w 0xf041ad841d0a22 0x15841eb8409063a 0xf0c37f83bb0232 0x1046462846f074a) (w 0x1c1411f88891269 0xc741e0835b0822 0x118a208c3a50786 0x2d1443f8683873e)) (q (w 0x1a0c3464889883a 0xf0420e8889047a 0x4642b083d70812 0xe941e186ff0776) (w 0x1c1411f8b2a8d07 0xf0c18e84110d06 0x17a208c44d074a 0x2be202fc3490ba2))) (q (q (w 0x104435c4683960a 0x8ac59e89388823 0x71c23f823f0466 0x9fc1d2846f118a) (w 0x11fe20880b1016e 0x17241ee8057164d 0xdcc5944889960a 0x18fc59983a507ba)) (q (w 0x2c405b83a51112 0x24d655387dc918b 0x185c49ccb1308a6 0x17242df85c50cfa) (w 0x8cc28880b1016e 0x24d430b4b278456 0x14c42cd46778cee 0x19f41a48aa7038e)))) (q (q (q (w 0x14e40e38618926b 0x15d428182b30cea 0x17d430e81350fba 0xc1c2288935926a) (w 0x15c1ee812506e6 0x2c41d28b2701d6 0x231411582330a22 0x14c423c8584964f)) (q (w 0x182c0d38b3d039a 0x2dc08e80eb0b7a 0x2cae11582330162 0x191430b8423070d) (w 0x108c2b78586967b 0x23e411f8938968b 0x8fc16f87349273 0x104423f8b27118a))) (q (q (w 0x24fc5958b328e6b 0xc1c5a28934964f 0x2cf42df8057024a 0x231411f82330456) (w 0x24fc59383dd06e6 0x2c405b83a50e6a 0x2cea208c41108fe 0x104435c447f88a6)) (q (w 0x1cd618c83be8823 0x2ac40cd8a610f75 0x26b41ad831d157a 0xdcc1e083c314ba) (w 0x2b323ddc3a5135e 0xdcc53b4b2b85da 0x2cf605880b71677 0x15c14d8307039d))))))))) (q (q (q (q (q (q (q (q (w 0x2cac59e831f0332 0x3b41d289af0f76 0x55c55e805e9657 0x29744d6835b063a) (w 0xdcc1e083c30e8a 0x1b1202fc3a5135e 0x103c20a82df0b0e 0x11bc59c81c70692)) (q (w 0x2dc1d289af06e6 0x1044595805f0162 0xe9459d89ae8d8b 0x2cac02f80b1016e) (w 0x1e6a02fc6c50822 0x3b44d7805f007e 0x9ca02fc3a50822 0x8140d342af855e))) (q (q (w 0xd420d3c1cd03a2 0x2bf2208c433087e 0x48402d837308b6 0x252c0738af507ba) (w 0x2bdc02f83c1135a 0x10fe1d2846f038e 0x10fc05884511295 0xe942378af7038e)) (q (w 0x1b161b98614887f 0x26b42178b410caa 0xe941e083c306b6 0x484582841e8f37) (w 0xe941e0845b0896 0x172402b81229297 0x1419b4af5960a 0x2c1457a863907ba)))) (q (q (q (w 0x26b422983490c32 0xe941e083c306b6 0x2bf61d283c3063a 0xf7459dc03f0399) (w 0x69a5a0c0eb00ae 0x16f41ee860b023a 0x2dc1d28b41167a 0x11f42c44b478162)) (q (w 0x2d262078415077e 0xef45a5c47d0fc5 0xabc2e98584969b 0x90430d85030fba) (w 0x5a42b681630e56 0x4945a683bf055f 0x2c1444486750392 0xd2430c86410bfe))) (q (q (w 0x2d1c5a4893f016e 0xe9413f8afd0162 0xb7c37c844d08a6 0x49221fc43f00be) (w 0x19d40e4842f055e 0x17fc58288890caa 0xd2430a86190c82 0x2dc1d2845108a6)) (q (w 0xefa157cb470162 0x2d1c1d282af1696 0xb4421f42af927e 0x23de47b8acc887f) (w 0x5a410381c714f1 0xa6c29c826d039e 0x66451880571682 0x26bc3dd88f7167a))))) (q (q (q (q (w 0x10fc0b4c0ed074a 0x17c16886b6887f 0x4dc052405f887e 0x17d42e4890d04de) (w 0xd6c18e8abd0692 0xf041e18a5d135a 0x3b41d289af06e6 0x4de2208a5a814b)) (q (w 0x30450d443f8b4e 0x195421747bb88a2 0x296e073862e91ef 0x15c45204abd81d6) (w 0x18542f4866d1483 0xd743f1466d8846 0x116c2bf8b0a959b 0x90411a866c95fb))) (q (q (w 0x114c1a485ff02c6 0x2bf4102845b0df2 0x185433688f695fb 0x8fc119845311ef) (w 0x81422d8afd1617 0x5c00f81d1039a 0x2c941ad8a5b128e 0xf0402f83c3135a)) (q (w 0x8d447b4afd874a 0xd242ff81630482 0x7440e6820508b6 0x2bf40b1c30508a6) (w 0x296c00b801f128e 0xd6c59289ad00be 0x9061d283c10786 0x48c1b980590f8d)))) (q (q (q (w 0x26b41ad824107ba 0x17c1d283c10786 0x172422986368483 0x18de07580b70162) (w 0x2ccc57ec07311f1 0x18dc21587c18f82 0x2dc05885c50236 0x18de02f80eb0482)) (q (w 0x171408d87e30f81 0xefc55e835d01d6 0x2dc02f83a50c6e 0x18de16882410162) (w 0x22242e48a671681 0x62400747c18c12 0x15d424d859a957b 0x299c47c8307039a))) (q (q (w 0x165c1844b3d8c0e 0x73c50a84990a7a 0xdcc2e28a77167a 0x8fc3018676967b) (w 0x7b41158a67060e 0x2cf41998b411652 0x18fc1ee8373024a 0x2c4c18543078f82)) (q (w 0x165c24c853c9653 0x2bf41868b35142a 0x15c08f85c514ee 0x66453b4a15860e) (w 0x2cd61768acb0536 0x285259ec2ed0b35 0x2dc05883dd06e6 0xdcc59a4a15874a)))))) (q (q (q (q (q (w 0x285459ac3a507ba 0x2dc05886370dd2 0x17e13f805f0482 0x9060e68a67039d) (w 0x17e35c82d100bd 0x48c1b980170f8d 0x5c093463787ba 0xf0c1e0894b08b6)) (q (w 0x4ec0a6494b874a 0xd6c4d686368277 0x28561d283c10786 0x2d1e53a849b0535) (w 0x20b41358af515f1 0x296c31b4af582da 0xf0c1ad89ad164a 0x1b2a52dc3a50782))) (q (q (w 0xf0c1ad89ad15ea 0x17c52d83a50782 0x8fc237867694b7 0x1a0c59981c70456) (w 0x2bc422884531626 0x3ac08e85c50b7e 0x24e208ec0b1074a 0x2ce444486750466)) (q (w 0x19de1a486190c82 0x26fc368468388a2 0x8f411f86891113 0x71c23788c51273) (w 0x4741ee83730d06 0x2c41d286d30882 0x2cca08ec0b90d9e 0x2cac0758b270386)))) (q (q (q (w 0x171413941c3927e 0x11dc23e853d1682 0x105458183bf070e 0xdcc33b83a5081e) (w 0x47449f81c307ba 0x2e405883a51656 0x70e582847e823b 0x11441a48b39055d)) (q (w 0x24fc0e183dd06e6 0x5a4364843f0da6 0xf5c1dd8561023a 0x1b3c0588119074a) (w 0x24e4599411d8172 0x5a636786d30882 0xcdc3448b371111 0x18fc183805700b6))) (q (q (w 0x1b4c220811d0f82 0x5a41ee83730d9e 0x5a61d280b90162 0x2b2c14d8199066d) (w 0xdcc076863f05da 0x1f040b483a5135e 0xe9405880b9023a 0x15b458a834882d3)) (q (w 0x5a40e1c45108a6 0x2e408e87c10d92 0xe9452d80b100be 0x10fc0e186d282d3) (w 0x1b3c08e87c102d2 0xeec52d80b90162 0x46402f83a507ae 0x2c2c364411d8ac2))))) (q (q (q (q (w 0xd6c4a389ad02c6 0x744102831d0782 0x2dc1e1801f039a 0x47402c805f074a) (w 0x2dc1e1801f0512 0x47622683a5023a 0x2cfa0b1c1730511 0x48c0908169806e)) (q (w 0x9ce2e88b0507ba 0xf0c1ad831d15f2 0x1adc4d683a50782 0x47402f86b30172) (w 0x2c1400f8288855f 0xabc50a84530692 0xe941e083c306b6 0x47435980b9135a))) (q (q (w 0x27143cd42af80be 0x172419b826b08de 0x18ec1ee8123006e 0x114c1a48645160a) (w 0xc744d683c106b6 0x1acc1d280b90786 0xab2183c11d00be 0x4e42ae800f008e)) (q (w 0x99429c8a1f0d82 0x2c14008801f105a 0x1ad407580e30c22 0x5440a98af901da) (w 0x3b41ed86b505fa 0xabc1838a1501c6 0xf041e1835b135a 0xe9408e86b30172)))) (q (q (q (w 0x1acc05c894b00be 0x23da02fc05f023a 0x290430942af8846 0x69c30583078c96) (w 0x8cc11f82af0662 0x7c0e881cd040a 0x17a223bc35b002e 0x185a0cbc331032e)) (q (w 0x6ec258464b941a 0x16ee00985ba8cef 0x1a0e009801b03a1 0xa22116c22d0c2d) (w 0xc0c4a846b382ce 0xa0a369c62d0d83 0x18cc190479b82ce 0x18ce1ad842f0cae))) (q (q (w 0x1b5232bc6410c91 0x108c32247c185b2 0x8d411648898856 0x8d622086fe845b) (w 0x8b41028a8b0399 0x2d0a116c5bf0c2e 0x8b40e548c58686 0x5ac3b8422d8fee)) (q (w 0x194446247f78176 0x138c49786710896 0x19644d686b30bb6 0x138e0b683a50782) (w 0x732328c0371675 0x19441ee803b0066 0xf0458783c28ca3 0x23de05d87c6918b))))))) (q (q (q (q (q (q (w 0xc24185823d02bd 0x270a497c1671626 0x8d44b484670aee 0xd4c37f85a30e02) (w 0xd4247bc8f71273 0x24e4313494b8aee 0x114c46288f7077e 0x1c141d2844d08a2)) (q (w 0x176c39a48f78e12 0x2ec05985c90692 0x23dc0b684e30ca2 0x138e1d2845108a6) (w 0x16962d185a50ddd 0x189a47bc5af1131 0xd6c482851b08b2 0xf041e189ad0d66))) (q (q (w 0x146a49cc23f123e 0x294c313495186ba 0x7ee01381fa937f 0x26fe48f840f137d) (w 0x23c647889510691 0x117428d835d1209 0x288c3288167061e 0x24e411f891f11e2)) (q (w 0xc3a478c447074a 0x8fc47883bf08b6 0x166418448f1874a 0x19424a8c23f13ee) (w 0x19042ff8a23125e 0x11444a883550692 0x24e447889bf077e 0x17c1d2823f123e)))) (q (q (q (w 0xe9446245ff89c6 0x1ba2462c45108a6 0x24be2ff88f185b2 0x14c034869b039d) (w 0x3c14280ad0252 0x1574153826504fa 0x644023821d037e 0x40417e82a302a6)) (q (w 0x24bc37c86b10dce 0x138c288805f0bfe 0x286413585c880d3 0xf0c32c8287063a) (w 0x2b0a2ffc16d0782 0xc74135869b86e6 0xe941e182870bfe 0x9a411645ff82da))) (q (q (w 0x105429e84d5045b 0x29dc1a4846f1292 0xc644ad83dd06e6 0x17fc51180b30176) (w 0x1be61d2816d0ca2 0x176c2078aa5085d 0x16fc32d86f9077e 0x17fc05d80b31446)) (q (w 0x138c034816d0ca2 0x18ca034c05f074a 0xf041e189ad089a 0xaca271c3a50fee) (w 0x59c3a082f10aea 0x114409a828304ce 0x2cc00385f304ce 0x99c51887f709c6))))) (q (q (q (q (w 0x10ba271c069074a 0x11fa2edc5db081e 0xe942ed83bf0632 0x11fe511865b02da) (w 0x112c552841f0e69 0x2cc51185bf08fe 0x28c4271816d0ee2 0xe9403482670fee)) (q (w 0x11fe22987c680d3 0xf0c4d683c10856 0x5ac14444e3874a 0xd7431744e389c6) (w 0x194429a83bd0b12 0x2cc05d83a50502 0x16fc34d888886bb 0x2cc05d83a50ca2))) (q (q (w 0xa041ae83bf0b13 0x70a1aec4e3074a 0xef43d445db9446 0xf72317c06909c6) (w 0x179c319c37301e6 0xe9451180070692 0x2202003c0b30176 0x191c270819d0666)) (q (w 0x19c42b6853d0b0a 0x103c1d288890c82 0x59c00384530856 0xefc207842b0b12) (w 0x17c271835d0c5e 0x8b20cec3a500d2 0x11bc4a4853d09be 0xd1c20a83dd14ee)))) (q (q (q (w 0x2ec059800712b6 0x5b449f86510bfe 0x1a402f83a5033a 0x1a42ed87a0800f) (w 0x1c1d282671462 0xc8431a8606800f 0xf74019803b0482 0x43e3800106e6)) (q (w 0x1a600e87c680bf 0x1b2a0cec5470915 0xd1e384822d85be 0x12dc245435d800e) (w 0x138e077890a882b 0xf722c4c26f1582 0x5c0e683370522 0x162429e85c9003e))) (q (q (w 0xa4622983a50c92 0x172400f80170399 0x13b40c545db94c2 0xbb42718b348bcf) (w 0x10522ffc01d14da 0x9b429e441588e6 0x29842dd80bc8c0f 0x18d6147853c8c5f)) (q (w 0x902324c09b12b5 0xdcc1ee803b0066 0x17642ee86150c0a 0x19c60028001017a) (w 0xf7434dc3731561 0x171c31946498c92 0x69c305860f0c32 0x192400180130036)))))) (q (q (q (q (q (w 0x17240e146338ce2 0x166c11b8aa68c93 0x9b4147868314f2 0x19ec2c4853d14ca) (w 0x190432381990326 0x10ac44485e10c5e 0x1c1d281c30ada 0x8de0e0840f023a)) (q (w 0x299a147c5710c0d 0x1774328894f0c0a 0x1c1d280bd14ca 0x1b2a2c4c1c1023a) (w 0x70400385dd8c3e 0x18ec0cd82908c0b 0x2224320805f0bb6 0x114400383a50386))) (q (q (w 0x10ac2b681c108a6 0x112c56680688523 0xe944fe8427088e 0x112e11f851a888f) (w 0x3ce07983070bc5 0x8f43f58a2f0395 0x17417782e91626 0x126424b82410ed6)) (q (w 0x2a8c04e83dd0a7a 0x114c32086710b12 0x11442b68b150c66 0x174430483a5000e) (w 0x704302811d0386 0x8cc11f82ae80bb 0xefc02e86830456 0x114422383a500d2)))) (q (q (q (w 0x18142b68b1508a6 0x2b2c11b83be80bb 0xe94229805d0bfe 0x17630281c1000e) (w 0x8ac119823f01e5 0x5c23b81d107ba 0x17c5218003003e 0x26b41e0842b0786)) (q (w 0x474003860500ba 0xf0c23f83a50382 0x1741e0842b135a 0xa441e1405f874a) (w 0x17402f83a50782 0xf7202ec1c106ba 0x72a02fc1cf0066 0x17a4034c197128a))) (q (q (w 0x2a8c1ee83731562 0x15c423e84df0ca2 0x1c5a285870b16 0xc7449f81c1023a) (w 0x1d4c02e83a5077e 0x83c105876a81e7 0x14f42378ab08397 0x1404d809d07ba)) (q (w 0x11bc0d3409d8ada 0x4009801b15ee 0x18442f0809d017a 0x103c1d284530386) (w 0x474003805d0856 0x186a04ec0f30382 0x137c29e827100d2 0x1a623784810b02))))) (q (q (q (q (w 0x1a20d3c5811225 0x2841ee858508fa 0x1612034c46f0a7a 0x2ac41ee80a1034e) (w 0x19042b6800500d2 0x194423e858480d3 0x15b40e180690b92 0x2741e1831d08a6)) (q (w 0xe94079840f0856 0x65402f406980ba 0x18542e188f906e6 0x2f453285d90bbe) (w 0xf740cd869a80bf 0xe9400280ef14c2 0x103c02e8069127e 0xc740798649000b))) (q (q (w 0xdcc3dd409d80ba 0x6641ee85350536 0xe9404e80f11462 0x27602e8069127e) (w 0x24fc1d28a1b1269 0x232050c05d00d2 0x24dc2fe808d82c2 0x23412241618c36)) (q (w 0x17cc2f686230bee 0xa4c0b082b3013e 0xdcc1b7837707ba 0x5bc2dd81930142) (w 0x11bc53280130032 0x160426f84d10a72 0x1c24284830ca2 0x7042078427023a)))) (q (q (q (w 0x2741e180f3000a 0x4e02e8069074a 0x2f41ee86c50bb1 0xf0c009801b14da) (w 0x3cc2078005013a 0x70408e8007074a 0x4e02e8069127e 0x17e42f78b0d0c25)) (q (w 0xf74149830b02be 0x8ac11e80a106e6 0x11bc532816f0b76 0x1c24186510a72) (w 0x103c2138013023a 0x2741e180050382 0x137c2c08069074a 0x66079805d09a2))) (q (q (w 0x6c2e9826d00bd 0x1c08e84df0032 0x7042078013127e 0x2741e180f3000a) (w 0x175402e8069074a 0x1b2a002c05d013a 0x14499401385a2 0x160e080070d96)) (q (w 0x28c2003c0b90781 0x176511801984ce 0x13140be84eb0919 0x23343b788dc80bf) (w 0x2e434e4069858e 0x17204ec6c7011b 0x11f40bb405d874a 0x2f62c386b08143)))))))) (q (q (q (q (q (q (q (w 0xc22079c4bb13d1 0x4761418a8d03da 0x3a0b0c4990349 0xe944d7416f8216) (w 0x6662688484832b 0x242079c18101e5 0x5240a587d10492 0x20404841a780ea)) (q (w 0x15602a8124846f 0x7a2082c1050efd 0x2852120c24b04ae 0x14f2052c0a501da) (w 0x4e40ff416182c2 0x9160b9828283ff 0x24a047c08f02bd 0x1435c415f8102))) (q (q (w 0xa460d88a1284e3 0x44415183031049 0x32406d800f035e 0x165c17981608193) (w 0x1a20b0c2970532 0x3fc09443078b4e 0x3e40ff435d80ce 0xb1c3b788c883ff)) (q (w 0x26fa163c5a705ae 0xc6c28183bf0476 0x16f4309867d0386 0x69430586110c32) (w 0x126c107826d007e 0xf7453a82970536 0x114c228844d074a 0xc6e00282ed09c6)))) (q (q (q (w 0x9ca1bbc2750f05 0x141d283bd063a 0x70c22887530c6e 0x9ce2b68b15074a) (w 0x42c1388377001d 0x2092223c6d70222 0x1b5c22384779186 0x279428082ae888f)) (q (w 0xc6c07686a0855f 0x1a72223c4470bba 0x9cc1e1447f8192 0x287c3814273874a) (w 0x1614267849108da 0x9d4502881b0302 0xf6c07586d7160a 0x15b423f827301c6))) (q (q (w 0x183c1a48317000a 0x11443a9835b0c82 0xe9405683c308a6 0x1d4c1ad844d0c4e) (w 0x2b41e1845308a2 0x2943504273874a 0x177422380ad04e6 0x13f42cd40a584e2)) (q (w 0x1b5c080847684e7 0x11b60ff800e888f 0x111c052447f80ce 0x12063608a28888f) (w 0xefc20e847f0251 0x29b400883a5003a 0xd74007447f81c6 0x4418e87010966))))) (q (q (q (q (w 0xf0c1ad83490b92 0x9c41d2847f0ea6 0xc6c07882ed09c6 0x114c05284470bba) (w 0x29605280d108a2 0x71a138ca0f0dad 0x6044f441c788de 0x111e0ad81268637)) (q (w 0x2a22052c0a50d95 0x11fe2ae8a21110e 0x404094806d08d9 0x120e056846d9492) (w 0x121620e83a50786 0xefa24bc0ad0251 0xa0a242c3a5090a 0x144c18444b383e2))) (q (q (w 0x16143f58b130b36 0x2a9c18444e38ada 0x2e435045038b36 0x2941d283c30a27) (w 0x119a242c6d7090a 0x1ae22b8c5a30726 0x7a2242c005090a 0xaba2c0c6c10b82)) (q (w 0x140c2c2828908fa 0xb940f584e30b36 0x4140d784810dd2 0x33c061800f0f02) (w 0xef420e856d08da 0x1134052862706b6 0xd6c30c86750c82 0x416228848508a6)))) (q (q (q (w 0x120a157c72b0611 0x1ea43848753046a 0x2c3a082c105089a 0x11b6226845308a2) (w 0x282082c1050dad 0x161414481f1003e 0x120627e85168143 0x70c30483bd0141)) (q (w 0x1405284850ada 0x28400380bc8143 0x2942b6857f020a 0x11b424240a1874a) (w 0x1c35040a18142 0x29408280a1074a 0x221c18189ba800f 0x1ae2050c66f095a))) (q (q (w 0x2222003c005000e 0xefc05980bb0b7e 0x139c0ce40bd8786 0xa1a082c969098a) (w 0xb64384419d82ee 0x19c007446d8dd2 0x68c30686448907 0x14f424c8336890b)) (q (w 0xa5c30785970c7a 0x114c1ed81610532 0x834047830c82c3 0x472047c2ed123a) (w 0x18404781a5038e 0xd842fd85cd0c16 0x16fc2dc85bd06ae 0xf0c05e80bb0c4e)))))) (q (q (q (q (q (w 0x28ac13382ed0fca 0xf74077845308a2 0x14133801902c2 0x18600383a5014a) (w 0x23e133856d144d 0xf74077806108da 0x99c002845302c2 0x1c05283a50032)) (q (w 0x10fa05ec11908ae 0x1a7c04786b10776 0x6541ee806101de 0x15841eb845302c2) (w 0xe9400c8267000a 0x2f422b80a5000e 0x23e22686fe80c3 0xbb408e406180c2))) (q (q (w 0xd2418c846d04ce 0x1422884530386 0x2cc00c805d077e 0x1c1d280610782) (w 0x91c1714005814a 0xddc4cd8476800f 0x130452384b08033 0x18644384ac80bb)) (q (w 0x62052c4030259 0x76200cc6cb0192 0xdf40f48257155e 0x1d0c3378223110e) (w 0x9ec2a782a30982 0x1fca05ec5590552 0x5f441a40c98982 0x586002870681df)))) (q (q (q (w 0x25a20cac5070959 0xd7453441a58b46 0x100c4dc80d1014a 0x71e2d4856a8387) (w 0x2604534420d8992 0x23c0e1816084af 0xd5e40e848c8387 0xd761ae8a690259)) (q (w 0xd862cd84f50959 0x2cf21bbc3330b91 0x2b6c37443bf89ee 0x1c0c3848705087f) (w 0x138e2d686d708ef 0xb4423b45898b52 0x159426484778dae 0x16260b080190b12))) (q (q (w 0x169e0d6824903a9 0x1706384892b0e09 0x17022e1c1570d19 0x1c040b0858910e6) (w 0x170626488708b13 0x1a322c4c589011d 0x55c0a38467073e 0x51e07680ad0242)) (q (w 0x1ba413082cf1191 0x16a436b86a1028e 0x6423b85450516 0x5842c485550386) (w 0xef443e4147811e 0x5a44d741998332 0xc7407681210246 0x160c44485cf0786))))) (q (q (q (q (w 0x16b437484530332 0x252438184c10fe6 0x1fe40e083a50ada 0x1b5c35087090e0a) (w 0x5940e181610032 0xbb44714169828e 0xb4412086e909e6 0x1b5c384856d0592)) (q (w 0x640b484c90b52 0x1c040b0814702f6 0x15544fa4147811e 0x51e16f814682d3) (w 0x3240fb881f0919 0x60426384730636 0xda42e084f08333 0x123c24685450402))) (q (q (w 0x60426388b30516 0x1234016881c83ef 0x138c2b2402d891e 0x7dc01685410b82) (w 0xeec0cc8181098e 0x1514016828a8333 0x167c0cc41f78a82 0x7dc2b48565080e)) (q (w 0xeec0a384c70302 0x70c0b0801907ae 0x66610181e8828f 0x1b2a0e1c4d709b1) (w 0xb643644147828e 0xc6e107859a859f 0xc7628d83710a2d 0x11921b8c32b0f79)))) (q (q (q (w 0x100c10643bd8882 0xabe17782ae88ef 0x29620182570149 0x30c007806712fd) (w 0x29620189b9014a 0x1c1212bc2310901 0x1b8a240c92b0b52 0x138e35684d98e7e)) (q (w 0x12060b084810e11 0x4c205ec1b10179 0xd7408080c30906 0x27921aec4031372) (w 0x120438044f385ca 0x1760d8805c8903 0x29422c4c55908e6 0x128a2e0c4c70ebe))) (q (q (w 0x114c0c8834906ee 0xa14132826b054a 0x4438184f709e6 0x42c088800f0b12) (w 0x2e42ac83d70e0a 0x51c41084230856 0x4622b80050b82 0x51c00889ef0dad)) (q (w 0xc5c1e1401181c6 0x7c3ca4377891e 0x114c1a48b390b13 0x5941bb84730dc2) (w 0x108c142828904d6 0x1a7404e88210856 0xa9c2a783768b83 0xe942c084f302fa))))))) (q (q (q (q (q (q (w 0x1c0c46181470172 0x1c143af88c308fe 0x131c5288559000a 0x1c0a0bec5a908ae) (w 0x228c36b870515b6 0x27bc2e043778806 0x472279c27f074a 0x27413382ed01e2)) (q (w 0x1b5a04ec27f0166 0x13cc04e80f18f42 0x131c23a81c106ee 0x440be811d828e) (w 0x1c240b085a90902 0x5f640986fe8023 0x221400740118022 0x46008870886ef))) (q (q (w 0x120621584230bd1 0x440b085ad0dd1 0x13ce26385688023 0xf0a008c0110dfd) (w 0x1134008447b88f6 0x170618b89948023 0xc4e3b783131499 0xab22e6c3990655)) (q (w 0xe6423545cf8606 0x1762ac805c8ba3 0x174e0b0801114b1 0x1a8437489f10dad) (w 0x174c0b08477028e 0x174e26388da88ef 0x1756052892b0d59 0xd762ea835d0d51)))) (q (q (q (w 0xd722eac4c10ad5 0x440b085d308ee 0x176e052816086bb 0x1a744f7892b0139) (w 0x1e840a381c10d5a 0x1ba40a385db0d3a 0x1ac204ec47706ba 0x2760b0809d014a)) (q (w 0x1c14052c92b0e01 0x5842e9847706bb 0x24ac26c45d38022 0x4f40a444d9828e) (w 0x1cfc08e86de8bb7 0x4760a3816109b2 0x174c08e873f0da9 0x1c240a3809d08ee))) (q (q (w 0x131c2b2409d82fa 0x27604e8708823b 0x4423bc0070fe1 0x2a6c0c74011813a) (w 0x63e1c68518813b 0x5da26cc15d0e9d 0x6540f445d395aa 0x1b04156854f04f6)) (q (w 0x167c37f45dd8aba 0x46226801102c2 0x1f422efc9ef0dd1 0x8d423245e190f6) (w 0x17b6226875f0dfe 0x2a3a2f7c7790dad 0x269439045f38476 0x291416945f78e46))))) (q (q (q (q (w 0x20640e281228bf3 0x2e407682670532 0x122c2f3848e8bf7 0x17f602584b08bcf) (w 0x12c22ffc76f03b1 0x141c3e8406180c2 0x1774088833e8c0b 0x1f440db8571095e)) (q (w 0x2a1a302c2e10c0a 0x2b6436b46078aba 0x12340f9852e8c13 0x1b040a941f390b6) (w 0x183625b898c8a5f 0x2312307c59f011d 0x17b2308c44d0afe 0x24122f6c6110172))) (q (q (w 0x183c2f6461186b2 0x183e02b81248bdb 0x17a22f6c5ed0d95 0xd94277462384d2) (w 0x6dc2e743658b2a 0x173e19585e689df 0x1242313c1f91069 0x189c369462f83f2)) (q (w 0x1f43e8463388e6 0x13ba03ec55d0d82 0x89455944ef8aba 0x28e2042c089010a) (w 0x155c548408984ea 0x191e13a8aa88c6f 0x2492324c3f11591 0x157c1f446518aba)))) (q (q (q (w 0x19c6261882687d3 0x1f72042c21d0109 0x26dc196467585e2 0xf341b4856b090e) (w 0x10ec2ca83fd0a86 0x121e2cf886f0a7e 0x7fa33dc3f915c5 0x22144cf41ff8186)) (q (w 0x26842a086708cfb 0x17b616f85ec8a83 0x1462338c3790955 0x157405046118c22) (w 0x13dc53b40a18362 0x22d42c046a989f6 0x17b438346b18d82 0x16c0ab81248bdb))) (q (q (w 0x1b161ca846680b7 0x2292363cb190e8d 0x142c19f46c98b3a 0x17b600285ec8df3) (w 0x1c8623988030c19 0x14a62d184e70a51 0x11fa39ac45314ed 0x77c546447f8446)) (q (w 0x1bec50e86fe83bf 0x9ac14347418e0e 0x1bfc2cf87408e9f 0x1d4e21d84648e83) (w 0x1dbe37d84870dfd 0x1c8625b84e70e41 0x1dfe06583b30f09 0xca441d802b07a9)))))) (q (q (q (q (q (w 0xc3c0e482888057 0x1e062f686fa8393 0xbdc0db82650559 0x157416b88cd050a) (w 0x1e0e0db81e885af 0x1e1609381c90dd1 0x8041858a9d0ef5 0x1adc35e86d30876)) (q (w 0x38c2f687850d76 0x7242d2477b8aba 0x8fc598830c8393 0x72437486b30e0a) (w 0x49c07580e700b2 0x1b2c22686b90ef6 0x1b4a0e4c1210dae 0x1ace07185a585c2))) (q (q (w 0xf723bdc2510fa1 0xa1429d826b0e6a 0x16459284950e6b 0x1ace36586b30246) (w 0x4f40a58a7b0125 0x374029814b8292 0x38c4cd812300ea 0x55c21d86870b4a)) (q (w 0x1acc35d86b70d7a 0x1b5c0e485ed089a 0x1a1e04181528393 0x1cd216bc0e305ad) (w 0x125416b812300b2 0x72435c86cb164a 0xb5c18287c085af 0x19ba0e4c6a10392)))) (q (q (q (w 0x176260805d009a 0x7a216bca1103ad 0x13043a04217842e 0x15742f6844d0e4e) (w 0x322359c6d70392 0x157452546b78b3e 0x1adc38346bb8362 0x1af606e81a68d6f)) (q (w 0x1ace0e486b70d65 0x22aa35bc5a10191 0x1cd618781270452 0x1bba367c44d0d9d) (w 0x1ac4cd4741889a 0x1f4412484ef03ae 0x1cd40ad81570d26 0xa14144826502ca))) (q (q (w 0x8ec58947358362 0x1d0439a86ce8f0b 0x1d0603581a68e6b 0x1eee23981831075) (w 0xb5a39ac7350391 0xa1c337816506fa 0x6c4132854f0e86 0xd842a38a2485af)) (q (w 0x157415684ef05ca 0x148440b43618362 0xcbc0eb8467095e 0x14ec09183dd00a6) (w 0x148407183608a43 0xa24132853502ca 0xd860d88441050a 0x153c16b88af0d75))))) (q (q (q (q (w 0x13bc3e842d78aba 0xb5e1eb82d709df 0xcbc25782190fa1 0x14ec0b283dd03ae) (w 0x48c02982850512 0x75e0d882d701c6 0x75a10cc47f1559 0x18120ebc3610b46)) (q (w 0x1af434442d78876 0x48c0ab800f00a6 0x38c40481110216 0x1f42a780a086c3) (w 0x10ec16b836105c2 0x17b40eb86cd07ae 0x1f639a81c90dd2 0x152c2a888651539))) (q (q (w 0x158422285b709de 0x1a4c22286bc83af 0x56c0ab8053001e 0x44408581210246) (w 0x102c37d81d701c6 0x75e2b085ed07ae 0xb5e50282650509 0x3c06e81a70d19)) (q (w 0x14c0ab810b0222 0xb5c07181210246 0x17b40e484410df6 0xc2c3c2830e834f) (w 0x75c0d386ca85af 0x1f40e484bb097e 0xd8c196407d8d66 0x1f603e86e8834f)))) (q (q (q (w 0x1a41898add03a5 0x234a034c12300a6 0x6c42ae806901c6 0x72403e83070d9e) (w 0x1f62e282d680d3 0x1a635080690dad 0x24520e4c2690509 0x3b453a84f51572)) (q (w 0x1b2a0e9c0ed162e 0xc3a034c0690f42 0xe820ebc28903da 0xc4e1b1837914f6) (w 0x20541a8837b0969 0x119c17083630626 0x151c2a4857707a6 0x10ec2338365059a))) (q (q (w 0xd8636b83138aba 0xd8425f86050dad 0x10ec05683d708ea 0xc4e18986de86c3) (w 0x12c41b1c37906a1 0x15dc1e988150646 0x11cc29f85490af2 0x13405043658976)) (q (w 0x12ec2398a210d76 0x1140ec40a18dc6 0x13d411484af142e 0x205405085150a36) (w 0xd942ca84cf059a 0x11cc3138467070a 0x28618984bb0876 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(3,12953460905),(8,141298586280021),(9,1581108),(12,12282306612),(16,118757524684933),(21,70126147164368727669645445),(22,8560320698774942154901),(28,8412530502476195242009),(42,144128933447737351),(45,292756517445353489),(46,75264155684703895750516887),(47,1085493419445690537),(48,74357793388417197140197542),(49,84122438606985),(52,9335092931777203462164),(56,756695457309204614),(57,4362559520),(61,108313439240333),(62,4169256912227531800580),(66,9076838540038198648975),(68,959367338091946117),(70,6715299436706505596949),(71,1835095),(74,1085481871150817420),(78,574473093641755076055350427813),(79,155037179535383),(80,348491185430757985735500447488833779171382),(82,15301845105),(83,9076770979995400183955),(94,9187518997881305768086),(96,68727664844845),(100,140754200354985),(102,959366236768223379),(119,9335097462319832473769),(120,12214247444),(121,1040457421158785193),(130,77380587593330983257538729),(142,1153058410315161769),(149,972895727280881799),(155,77380587624853981223354520),(157,104466155225230),(163,92914571714612),(165,68010194600840240605266056),(170,1121523314164293729),(175,936844939492425864),(176,16643711061),(177,55528894341140),(180,136904701575337),(183,100615448477828),(190,15033409621),(199,508967237542346769),(202,74357830281905344559308966),(203,2089311044680134223620899460161575),(204,12483657775),(206,722987208043732522256977526788),(210,9335178533710396661980),(211,125358352932996),(218,855784546259615879),(225,37783101318059662709833774),(227,1121528813937500376),(228,3959857172),(229,8388993063),(233,8560329629548071542809),(235,292763115857379348),(239,30225322444884697820577798),(240,56631627014151),(249,5192893616968946859784893688610984),(251,9113736533434378395812),(253,98967322140813),(255,14765203603),(262,1121528813467664553),(264,117108257234996),(267,105015844151468),(268,8855477612801408032937),(269,1107986125795221654),(272,84023517582450822507331602),(275,8781474434586324025489),(278,2072628),(282,16980353120),(283,792729751416569992),(284,35737148006417),(288,132503634845865),(290,55528894382125),(295,139104395731127),(296,127005875388591),(299,62129655259183),(300,106115355779217),(301,8892267488467496321164),(312,1031423831812767798),(313,67077793103919),(327,563003834994483255),(328,1040435979809603753),(334,100617327796366),(337,104465886920854),(341,382835107532316694),(343,8187813935),(344,30829748429675369062522886),(347,1135012671294636187),(349,1475820599486753849348),(351,1108009767241474203),(352,192970331111500),(353,12953493678),(354,17181450385),(355,139103321989289),(359,139100301033524),(361,609136625549358428175966994566),(363,222108932644896),(369,1581230),(378,990910129817288852),(379,106115691372716),(383,12953575596),(384,508966138433806377),(387,1139534413736370345),(397,67074370428967),(398,62129655373872),(399,247720521641435143),(418,1121517267924459668),(419,1015860),(420,224306412503116),(427,70126147164364328347664516),(430,16107995261),(432,42540427886743339891812233746489720853),(433,119860794851527),(435,121510263562405),(440,623994323909329235074583462020),(443,9076694401208206639236),(449,1085494518219399313),(451,8389361723),(456,29319771881897334101344288),(465,14429642884),(470,14351972260597132320786),(478,140754468741336),(479,549501283858915383),(488,972894631594926228),(499,118761685827734),(500,972895729294295190),(502,1139547611097506012),(520,15101305038),(522,1085497268072390852),(525,1126023616599310490),(527,1837521980522930254),(539,16980336855),(543,864759855516016695),(547,436884899660726280),(549,508966136890007593),(566,1015872),(568,213861857525859),(571,17181450409),(573,3726688205987186515988),(576,37782363340203724858834988),(577,761192459464155268),(578,222852783928999253625931096070),(579,139104932864213),(580,77380439983340797851664537),(587,84122706968597),(595,1139547611433148648),(601,59926940893229),(620,508960088569397265),(625,8855256894083166806069),(633,1121531562515169449),(641,110621214004751793209745470),(644,77380144848956864486310063),(649,83568588398613),(658,936845489248256133),(660,9335137995816192188585),(663,100616857895054),(665,68725651447876),(672,1139547611097506004),(678,1022438075987951764),(696,1139543211977179343),(704,100616992293014),(708,382835107867820037),(722,139103724560534),(723,8560329677933764706449),(732,213856219611140),(733,22542538678277),(734,216055242866692),(735,218254266122244),(736,1121523316177084485),(737,79169199546393),(738,222652312633348),(739,3318039),(740,224851335888900),(741,118761685573767),(742,8892344070006422151300),(743,5132024103121443089840328007811204),(744,9445818456959310561485),(745,30225285519868054475153412),(746,1153058409308422313),(747,414377896640176147),(749,120960977109132),(750,72846340961463739788607638),(751,105556807688214),(752,9335160519312021176489),(754,3252503),(755,626467786025566774630070681732),(756,3320765255823988736044),(757,563000535318634528),(758,16979255381),(759,140754200231990),(761,2292073234949162710815533139550214),(762,3350811),(763,9445854485198653915232),(764,4990064567963310287404147288637574),(765,3210116305033915342873),(766,74357498236005667501695111),(767,8560158547195238596744),(769,3252517),(770,626470506219363905931711266999),(771,8781695141205171814550),(772,819711761392771113),(774,1085497268072390820),(775,184665178586136583),(776,2515298598551167508531403343396908),(777,216057927548972),(778,213861052039244),(779,217707194990636),(780,216060075294796),(781,222105241501740),(782,224854020571180),(783,1482816),(784,3579073716048766222340),(785,27203708975707367282163756),(786,1040450275608019076),(788,14462535618802949210158),(789,1108004270018814102),(790,1040435979809554582),(791,1062975421309026477),(792,3252549),(793,9335097463419545510038),(794,4501446951832817950759),(795,139104932864215),(797,3252551),(798,3318087),(800,222657145061452),(801,14647120165776485146642),(802,217709342736460),(803,1031424932129742981),(804,1139534415213011077),(805,30829748465705265861550086),(807,8412688192243149996164),(808,8892375605650314944687),(809,3318111),(811,3763586205431351590988),(812,486444288650321940),(814,1121500773102272665),(816,55529901039657),(817,1955562061588078952454),(819,8412530547011919970441),(820,59380406329380),(821,8560329705973257527462),(822,2535578529251835695787277539459116),(823,8560329705973257527465),(824,74357719601440902302277839),(826,7382458423),(827,74357498236005667501957255),(828,633901773527669423100053332116),(829,127008694263961),(830,75264709109552351511199879),(831,633901773527669425848832401556),(832,32946549349750620708782124),(833,26391030702085),(835,113812205387921),(845,459416645115895814),(852,4169464099250867585028),(856,100616857895057),(859,1139547610426122409),(864,12819292332),(866,1153045214430617745),(867,508967237945114662),(868,1139547611097522392),(873,127005875339414),(888,118209782145156),(892,8818584116408188526726),(912,9335137995816191819944),(917,8187682863),(923,689131017068421254),(924,1107989974220185750),(925,68725181653069),(926,46733204037657),(927,46732935602201),(928,76472675419209087589687429),(929,1071984270166614182),(930,391843406298685460),(931,67077793439806),(932,67624126308374),(933,117107988676740),(934,454892702174330888),(935,29139474219027),(936,34088551882774),(937,1153060607929024725),(938,10268893316),(939,60480052568134),(940,136903761535060),(941,119305065365528),(942,119307280253024),(943,119305065463832),(944,8302025742199402438809),(945,8560320698774472663204),(946,119307280056404),(947,119307280056406),(948,968378385771675798),(949,8389509182),(950,1040449722765156487),(951,139104931807316),(952,30240126828564),(953,84122639433780),(954,136904298913985),(955,140751984853078),(956,140754200232119),(957,139103724560562),(958,1013430876867567764),(959,139102718173331),(960,16980279383),(961,1040433780786299047),(963,14832804046),(964,136903761535062),(965,119307280253014),(966,8781695141206178586793),(967,855784546259771542),(968,116010759012502),(969,84122639843460),(970,46733808017428),(971,968374537145335958),(972,100615582834820),(973,29140413947945),(974,55528894308372),(975,4362526752),(976,3691421716),(977,959350843269759108),(978,117108257235078),(979,10268876934),(980,1024092),(981,1024108),(982,35737819299878),(983,118757524570245),(984,1107986125795016852),(985,9076816018191838306482),(986,5570469908),(987,83023128215684),(988,201766424133708),(989,8560329707623531487365),(990,76171182117838041390874820),(991,76171182140357687318487176),(993,623994323909329235074650570885),(994,3691421732),(995,3689754181594427990020),(996,100617461989524),(997,137453719216338),(998,13826097307),(999,34088551882790),(1000,2072750),(1001,238708374114467845),(1002,463926291520200745),(1003,118761684787223),(1004,12147925126),(1005,9224412492627606724791),(1006,7382483003),(1007,454892702644117542),(1008,9076653868811292082326),(1009,8389492828),(1010,35737819324454),(1011,1153058409375523029),(1012,508942495712092192),(1013,68727664943149),(1014,563017031214415921),(1015,1581247),(1016,17181450416),(1018,117661771554950),(1019,382836208453361669),(1020,131956697178221),(1021,4169401045560032829465),(1022,792713258406576263),(1023,136903760986196),(1024,116562259910788),(1026,33854018585804027250196524),(1027,8892402627796626964589),(1029,563017029805252677),(1030,127005875298344),(1031,53330676531225),(1032,117112149426308),(1033,8389402709),(1036,382836208453320729),(1040,563000536660877337),(1041,33853944789827131569438764),(1042,1482926),(1044,30240126844950),(1045,1753185),(1046,382835108740366361),(1047,972894631594008597),(1048,3800484178484821090336),(1049,79172421296209),(1050,9335097462319832473764),(1051,136903762026593),(1052,936845491127328910),(1053,8560320698775009263749),(1054,47833453846550),(1055,108312969494662),(1056,8389361715),(1057,68725651185684),(1058,8892267487367984693388),(1059,1031445275444158597),(1060,63475173264295088192798852),(1061,9224480046622218576019),(1062,945853788350218387),(1063,14295687315),(1064,15905824860),(1065,1121531562716487833),(1066,75566940541927565307469966),(1067,84122572750871),(1068,1121531562716471449),(1069,71335183677961894102401192),(1070,1108004270019092630),(1071,990910679572062229),(1072,1013430876934627527),(1073,972895731307806868),(1075,55528894382121),(1076,136904768676053),(1077,495452589698629654),(1078,563003284902903825),(1079,1153058410315129045),(1081,136905372786913),(1082,1121523316177813670),(1083,1108005919353659590),(1084,454893802491289620),(1087,79167588868105),(1089,60480052568102),(1090,1107994922022486151),(1091,131957435981998),(1093,8781695141208258961583),(1094,508963387439767593),(1095,62129320009766),(1096,972877037260972165),(1097,62129320009798),(1098,140750441865392),(1099,16174817457),(1100,140753663172791),(1101,62129655570480),(1102,1153054010859258063),(1103,1153045214162190541),(1104,68727664943205),(1105,136904701681880),(1106,1153058409979633880),(1107,1121528813870391512),(1108,1468220762757849127),(1110,1108009217821417622),(1111,9076843046387410083975),(1112,47833453633555),(1114,104465349918865),(1115,1031423832416747653),(1116,1108016912255041711),(1117,1040435979809603759),(1118,1040435979809628310),(1119,99517749108884),(1120,1080943079768596521),(1121,12282355862),(1123,463904850171019311),(1125,9335065929974743187604),(1127,9076870068535266418886),(1128,7969952822021810364549),(1129,106115154362518),(1130,118759537975444),(1131,140752589619293),(1132,1121500773102297238),(1133,140754200363191),(1135,990909030103941189),(1136,563012082606710825),(1138,98410451886102),(1139,62126769381408),(1140,3136320334185749331972),(1141,508960089911697440),(1142,140754200223957),(1143,1787959290313760772),(1144,2072640),(1145,508967237811044429),(1146,119860458823823),(1147,132506252222647),(1149,62127776194608),(1150,14429888659),(1151,26575904844),(1152,212944427136656475319624056836),(1153,3173083187703512612868),(1154,37480722248671019093557292),(1155,67624327634982),(1156,463926291654434857),(1158,34088551653395),(1159,1108003718786638002),(1160,118210453495989),(1162,391851654649405465),(1163,3099287203109908037636),(1164,463924642386993193),(1165,990910679573217461),(1166,3691388975),(1167,7583948848),(1168,792728651904958600),(1169,2089231806845254059076751080964100),(1171,14646962519995230396420),(1172,563012082607071317),(1173,8389533797),(1174,1135032464650936404),(1176,68727060865116),(1177,1482876),(1181,27179884620),(1182,463909248888660009),(1183,68726255427661),(1184,972895731106373764),(1185,56631425687559),(1186,56631627227183),(1187,382828510462550021),(1188,59380540940324),(1189,139105066926284),(1190,59380540940356),(1193,1013431426489106636),(1194,123709890928846),(1195,140754200223897),(1196,33853944789819433645621292),(1198,1139547611433017560),(1199,563012082741321776),(1200,9335178533710866424028),(1201,972869339001831570),(1202,1139547610023387289),(1203,9335065929974743072916),(1204,9445872513900143747292),(1205,10402971780),(1206,1108004270019068057),(1207,1108009217821393049),(1208,8892375604549394137252),(1209,131404995559591),(1210,855780146803818641),(1211,1139547611432943809),(1212,1139547611433148632),(1213,7969961814377993674887),(1214,1121515068900688019),(1216,118757524668551),(1217,118761685459092),(1218,68916630846258663591714948),(1219,8892375604550803300525),(1220,140754200436967),(1221,9187550532977523703905),(1223,1153058410315260133),(1224,84122707042437),(1225,1121526065091354820),(1227,788221753742688392),(1228,100615448576132),(1229,12282159236),(1230,9076770979996407218326),(1231,9187519006128649724039),(1232,1139547611433148645),(1233,1121527164602982497),(1234,140754200355045),(1235,1035925232349929606),(1236,125906229543045),(1237,7969961830873688367239),(1238,6107602964),(1239,391858252256043033),(1240,9224493560170953719986),(1241,35737819299862),(1242,1121520017039098049),(1243,990910679573217413),(1246,1153054010859290769),(1248,123709823844433),(1251,8523368657784919343254),(1252,136903627808918),(1253,1153058409308528856),(1254,436884902143926289),(1255,8302007727800557535380),(1256,1108005919353659527),(1257,140752589619405),(1258,136903627808903),(1259,1108012516356276359),(1260,1121528813937500375),(1261,9335137996365948010660),(1262,9076766473647597731975),(1263,1139546509908025497),(1264,1013428677710069908),(1265,1085491220020134093),(1266,68727060881470),(1267,990910679572709523),(1269,4362526768),(1270,123709555343565),(1271,35737819324438),(1272,391848905400557593),(1273,138554573168844),(1275,508967236401635369),(1276,118759403757718),(1277,1085480221950484616),(1279,1108005919353659542),(1280,7932955736241568268438),(1281,126457663250599),(1282,1040432131183288470),(1283,1013427024415490181),(1284,1121523864859762841),(1285,463893304023654407),(1288,131957436039345),(1289,1040435979809603750),(1294,9445854497302006997205),(1295,88859848212345678522023942),(1296,1040457421293019305),(1302,1013428126947401881),(1305,9187437930889862357145),(1306,1810557),(1307,959382182505382013),(1308,959366238378991749),(1309,130298906689572),(1310,184665178586120209),(1311,116010624778388),(1319,1153058409375604889),(1320,136904768684215),(1322,1139534415213011092),(1323,292768063391211537),(1326,391843405828882440),(1327,508962289807368260),(1329,563017029335531597),(1333,131947905556497),(1335,140753663434957),(1336,62127776063527),(1337,118761685328007),(1338,60477300727830),(1340,391854952915779628),(1341,123709689569425),(1342,9335174030110970544343),(1343,1121522215793647785),(1344,1139547611097399511),(1345,1139547611097129129),(1346,30829305680793252013326340),(1350,30225101070441715888963590),(1351,17531416839961858464342022),(1353,1819489987276906528),(1354,495452587550883862),(1355,56628540252207),(1356,454892702778335252),(1357,1044931881915957381),(1359,968389931113570457),(1360,3542193746401240399948),(1365,391847256133115929),(1367,117661570228361),(1370,463904850171043881),(1371,61026586640406),(1373,116561924366485),(1374,1031423831544316038),(1375,549493036447842323),(1378,140752589594832),(1379,9187491977934352736390),(1381,463918594737496105),(1383,118207768854664),(1384,563003285439946777),(1385,436884902143983641),(1387,68726725238869),(1388,463906499438485545),(1389,563012082741026871),(1391,118761551241366),(1392,34156176249234388490338350),(1393,127008090284185),(1394,126457663250575),(1395,2089231806845364757556692634509333),(1396,17531453733450004876681220),(1397,810742502202318997),(1398,3959857188),(1399,123709488275664),(1400,454899299512557576),(1401,382819713698390024),(1405,7382507579),(1406,1819489986874253344),(1407,143617668984422448746939432964),(1408,62126769553449),(1411,8389492795),(1412,62126769553453),(1416,563017031214809165),(1417,222105711403052),(1420,67627347927078),(1421,56631426015279),(1422,2398355982999265624105),(1423,55529028624425),(1424,945856537129287827),(1425,91813382119477),(1426,391835709247488007),(1428,222105711247392),(1430,508942496181723153),(1431,47834259382294),(1438,67077591801911),(1443,463909798443147286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689654,get4 s2689654 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689654 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a4166c6050dbd 0x2b41eb80a1097e 0x1a41b0843b00d2 0x102c22286788143) (w 0x4443fa431387ae 0x92c28385dd0a5a 0x12fc2f087d105c2 0x18ca1b0c1b10aba)) (q (w 0xc4c25d87bb1336 0xf5c05086dd06c2 0x1b5a050c069015a 0x1c12189c54b0ef6) (w 0xe1435c86e90896 0xc4c2ca84cf08ce 0x181435a43138876 0xd840b6866886c3))) (q (q (w 0x16542678523059a 0x29bc2b884671296 0xf5c18987210876 0xc4e1918350859b) (w 0x28605082cd0dfd 0xf5c05081370e19 0x1f2050c44d0bda 0x2bc05a80eb0236)) (q (w 0x42c3a0800e80fb 0x1f440f186b10222 0x2b40ab81378d1a 0x1542e242cd8882) (w 0x2b409b82d700fa 0x1c1422080af016a 0xa8a03ec6e9059a 0x1f436b4137809a)))) (q (q (q (w 0x1f603480a10b6e 0x1d0c08886f90961 0x6dc12888c30a9e 0xca400742cd8aba) (w 0x154413e811107a6 0x9463e882511186 0x94426682cd0fa1 0x16dc22080ad07ae)) (q (w 0x1f405086d700d2 0x168c37f407d8f02 0xb6422680a100fa 0x3ac307407d8d96) (w 0x94607685de8143 0x11142bb83b10f95 0x1f412886ca859b 0x272c33f407d85b2))) (q (q (w 0x2b437f859f07fa 0x1bfa034c07d00d2 0x1a4364836187fa 0x1a63c0844d00fa) (w 0x1a8203ecafd061d 0x176405f436580d2 0x1f3a04dc09b0b72 0xd9205fc2f30326)) (q (w 0x1fc04943dd81a6 0xf741ff812c8897 0x9409943dd86ca 0x232c1d98967001e) (w 0x3fc1b283ff01a6 0xf7637f83dd06ca 0x11fe2d183ff0ea5 0x1e7433080ad11bd))))) (q (q (q (q (w 0x198442f8288895f 0x13be273860c899b 0x15aa1eec3dd0f01 0x66c14c44898912) (w 0x1544152452184ce 0x3b429045238a86 0x277c20089768a43 0x15dc18945298802)) (q (w 0x25a2082c969020a 0x14141e483130aee 0x1b2427389a31326 0x122620084888a5b) (w 0x152429c8a3b12c1 0x5b421d84af10ce 0x124457583d2895f 0x90428481e88a97))) (q (q (w 0x139c2a3857901de 0xcaa077c105098a 0xc32082c5e70696 0xb3a115c2ef0456) (w 0x404469424185be 0x14265358696859f 0x2a522bcc1bb1425 0x1f4a2cac4f70336)) (q (w 0xcc43ab45b780b2 0x2bc2e444f989f2 0xf6424e45b9816a 0x12bc38043d98a6e) (w 0x11fc04744af8d72 0x12bc36545d98d42 0x18bc2a544af811e 0x152c2b883128a97)))) (q (q (q (w 0x6942a385490aee 0x23c21d84af09ce 0x2bec0cb44af85be 0x134c449849f08a2) (w 0x11bc27b830109aa 0x12bc35c87050e02 0x22c0e8419791e2 0x19340f8838f061e)) (q (w 0xd641b78619120a 0x8fc228889b13ee 0x11d435c870509ee 0x12bc226857f032e) (w 0xe3a045c70311e2 0x1864589864d165a 0x146426a84d30c82 0xc1c36b41978a2e))) (q (q (w 0x29d42cb86348603 0x182c13585bc860f 0x2c6c2cb81a30a7a 0x29c42698484871f) (w 0xf6c53a44858a2a 0xbb438284f71126 0x12be04788f108fe 0x135629883db0939)) (q (w 0x13dc1768a750b36 0x23c257847f0e5a 0x4b223fc6a111e2 0x1212257c0210f46) (w 0x220c22883331382 0x1b8c27b889309f2 0x4c40638482890b 0x31e08088d50042)))))) (q (q (q (q (q (w 0xffc0e0848507fe 0x31c36f44838876 0x226a241c3ff0906 0xccc5478ae10476) (w 0x224c27c888308a2 0x121617782e909ee 0x11fc2ec84830d41 0x245223fc08f0116)) (q (w 0x3b41768483968e 0x2a3c05a81628a2f 0x1d5c1ec8333071e 0xba423785991106) (w 0xd421c7c51705de 0x15c42338399059a 0xb3604785a30876 0x9140cb8945151d))) (q (q (w 0x220c3ee83330a6a 0x1c1427b88930e8e 0x11341c7845308a2 0x1c12122c5170382) (w 0xe3e28b81c1090a 0x17ca242c2df0da1 0x1f741998197128a 0x13e444984511106)) (q (w 0x9141c7848509ee 0x1c0428b81c1089a 0x22c478847f059a 0x3ac199886a832f) (w 0x10ec07781a4848b 0x21ac14984a281df 0x22c16386e8834b 0x168c0774293811e)))) (q (q (q (w 0x13dc26a874681df 0xb1e17689ef0e0a 0xffc16380c70dad 0x65c04780ef0526) (w 0x136c44d40c78116 0x2a3c305823b0c32 0x31c35041a38346 0x60451f8760818f)) (q (w 0x31c2f686cb0ee6 0x22c0cb808f0876 0x3bc38240c78d42 0x12641ec83068527) (w 0xa6414984f7034a 0x23c07682671556 0x69418086e8834b 0x65c0638241011e))) (q (q (w 0x9a40ef41a58116 0x8ec259889a83bf 0x68c24f8539151a 0xa1211dc4f703be) (w 0x95a120c26b015e 0x8ec0ee82310c22 0x21ac198824103bb 0x9144f881c108ea)) (q (w 0x77211dc4f708a2 0x77627b84510662 0x1d1c22982ef0345 0x774251849d0a62) (w 0x114411d80e703be 0x27c438284f7048a 0x3bc23a81c10afe 0x6940458197011e))))) (q (q (q (q (w 0x9c436540ef818e 0x77606f86ca8347 0x65c07785170346 0x1c0c06381a50116) (w 0x22e16f844d07ba 0x1242063c2ed03a5 0x1e42077c1890652 0x38445b419787c2)) (q (w 0x69628288ce8347 0xf020e9c5ad0ef1 0x167429641df8f6a 0x64e0c98afe8477) (w 0x14141f18885067d 0x90625684b10552 0x2bc05a8193124d 0x13c0de427184ce))) (q (q (w 0x1bf2027c4ad0956 0x15c41a841bd8bda 0xfc432489408527 0x1e0c25a42c7875e) (w 0xe1c30b42cd88e6 0x3e439b43018bd6 0x4cc09689810d1a 0xcce17e8768860f)) (q (w 0xf04019801711d1 0xe3e0908127078a 0x49401a80370941 0x37c3be41e183c2) (w 0xf7600286ec87b3 0x10ee30e867309c9 0x22f223fc38911e5 0x12e424744858202)))) (q (q (q (w 0x18b411186068923 0x1d6a259c1e3036e 0x943df44d58ac2 0x17b4045870c89b7) (w 0xcd431d861689cb 0x145e1cd89ec89f3 0x2a82296c43d0799 0xb0422a454986be)) (q (w 0xf461e8832c8583 0x99c05980bb1201 0x15c61d483c08a97 0xde41a040b38166) (w 0x127c454849c86f3 0xf5621e83d48aef 0x165e1218157061d 0xf622ecc1571479))) (q (q (w 0x1fb44f543d9887a 0x48a2efc56d05da 0x4543584035806a 0x179e08183e68bc3) (w 0x2dc2e245f387f2 0x87c28640b18162 0x196210fc4b10956 0xff4296460589a2)) (q (w 0xf561ff83d48a5b 0xafa307c275116d 0x20c2308c0cd0766 0x219a30cc46f1636) (w 0xf4451946279082 0xce40d243d18802 0x15642d5898e834b 0x18ce274848a8c5f))))))) (q (q (q (q (q (q (w 0xd8a31ac4d11291 0x119423484310872 0x19361be83e68c93 0xf922fec5fd05a5) (w 0x1742330c55b0672 0x7bc18744398872 0xade15b81488ba3 0x19a62d484c30ad5)) (q (w 0x11861c985a908c1 0xf3a248c4730921 0x34c1ea4679886a 0xf3c012881087ab) (w 0x10f41ea89810266 0x109c39d845e804b 0xfae07e83ea87ab 0x293a33fc323139d))) (q (q (w 0x3f40074689898e 0x18ec47f4697820e 0x1ad61fd81688d67 0xf8c25988870c0d) (w 0x18961d186248d77 0x10b60e1842d0b05 0x160e2af81151159 0x254a35ec37f15c9)) (q (w 0xfc4232889d0872 0xda426d44398b5e 0x136e0c1848d091e 0x2292364c33d1355) (w 0x156448746cd8b56 0x1ace35985768d9f 0x692368c8970fe1 0x157c1f741a58ab6)))) (q (q (q (w 0x40c4ff46df822a 0xf92371c55707f6 0xf962ab83f3075e 0xa7e2a8829f07dd) (w 0x69237cc7491679 0xcf44e341a5896e 0x1cd60ad879e8e5b 0x157c13e810f0551)) (q (w 0x35e06b88d08e6f 0x27223a0c0dd0e95 0x1d023a3c9d50f6e 0x44c396474993aa) (w 0x176e21a85da8ea7 0xbd2126c24d05c5 0x1d1c1a247578652 0x1d1e1d783f3136e))) (q (q (w 0x14323adc2ed1399 0xdac195477b8446 0x40c09840298052 0xad40fa821686d7) (w 0x1fac29a879a83eb 0x96417c813a842f 0x96608a8a048277 0x222c17cc2230559)) (q (w 0x22f23bec55d036e 0xcfa054c2b50152 0xae42a942b5821e 0x9d4239855d0152) (w 0x614100848c8153 0x11cc0db81e9030b 0xad43be42018152 0x12b41be818503d2))))) (q (q (q (q (w 0x3405482010cd6 0x3613a84730aba 0xb60c4802d116d 0x19aa054c4730309) (w 0x11cc2ae81bb110a 0xb4006800f04ea 0xd42016c27508e6 0x154c1d883130c66)) (q (w 0xcfc02682ad057a 0x261c0f482750952 0x157401684730ca2 0x6ec55e41858a0a) (w 0xab641d800e8403 0x12c4100c1bb0402 0xb4239800d030a 0x62415641858aba))) (q (q (w 0x80425642ad801e 0x1574016800d08e6 0x1343be88868403 0x11cc15681bb0cd6) (w 0x804016800d04ea 0x19da016c201030a 0x13c20c2c55d067a 0x12341a882cb0a0a)) (q (w 0x11cc007883f064e 0x80455e848e8403 0x6dc05481e90f66 0x9d42ae84b10956) (w 0x11cc0168185001a 0x6542c884f08403 0xed40f48553036e 0x123419383510f66)))) (q (q (q (w 0x2a40078189091e 0x61400682750aba 0xb4100833908e6 0xb639b800e801b) (w 0x1bf2054c13d029d 0xc0c1524195800a 0x34252855d04ea 0xb7c2be4201904a)) (q (w 0x43c06686110832 0x11cc13a83af0aa6 0xdb44f9410f8aba 0x3be3ab80ef0b1e) (w 0xab62ae811707dd 0x3a077c0e101dd 0x154c15680ef021e 0x9d4239855d075e))) (q (q (w 0x3be100800d096e 0x7a416681b705f1 0x43e10082750aba 0x106408782dd0af9) (w 0x157442580cd0c22 0x1432066c10b08e6 0x1ca2156c57d069e 0x16cc38f844d158a)) (q (w 0x22c37e42b58ed6 0x1dec1bd82b5057b 0x12dc17282230586 0x15740dd84b509ea) (w 0x12e4077820108e6 0x3be13a8579001a 0x3bc00780e10c1d 0xb6c08740cd819a)))))) (q (q (q (q (q (w 0x1437e81150592 0x12e438380cd0df6 0x79c2be400d801a 0xd642f440cd910e) (w 0xc3c185858b040e 0x13ba077c5eb070e 0x43e273841506ce 0x1614281835f0f71)) (q (w 0x161c207856d0f52 0x8063b583750ada 0x161215ac11b0615 0x255a161c30903de) (w 0x155c42942cd8b42 0xbe617d878e85bb 0xfaa17dc1150665 0x3641e84309876e))) (q (q (w 0xd9e057874e8667 0xada120c55d0481 0x13a0fcc1fb03f2 0x7ee29584ad042a) (w 0x14f21e8c43308cd 0x6041ab43eb8cae 0x1b2a079c47301e6 0x7c43e24357801a)) (q (w 0x15b421644198f56 0x1592216c6150caa 0x103c2c344338b56 0xf7437544678ade) (w 0x235c3d443dd8dee 0x17b438485a90806 0x16a424487770df6 0x8362018561041a)))) (q (q (q (w 0x1a2437d8a390665 0x150c2b08777028e 0x1b2c20185670a8a 0x224c19785f2894b) (w 0x1bf416e84c70e02 0x100c0b48703028e 0x12a637d85a90e0a 0x100c25480d90049)) (q (w 0x1fe42c244a98d96 0x1d5225ac56d1146 0x1b5c38088d90c8e 0x279456d895f05ca) (w 0x1ae411f84b50e06 0x1ba438487050952 0x100c2d6859f0b52 0xbb430f44a98d96))) (q (q (w 0x13dc2b6859b096b 0x8342f687050e12 0x155424487030df6 0x159c3bb84a50dae) (w 0x158420184a90ef2 0x32c4f3420d8d96 0x60440081fa8913 0x1834239855b0312)) (q (w 0x27620fdc4b7082a 0x1a6c4d744158986 0x12a617686e8894b 0x129621584230949) (w 0x1b2c07684b5052d 0x1c18a44b58bf6 0x23c17686e90b5a 0x12d435c80050e0e))))) (q (q (q (q (w 0x1e076829705ca 0x1e0038267028d 0x2843a280b11525 0x16405b8122828f) (w 0x1ae42fd8012896b 0x96e1cf825a89df 0x140e2f6808b0e21 0xb0221dc43b0a29)) (q (w 0x1534247452b935a 0x7a22a6c1830652 0x17e2a7827b00be 0x82e10582130945) (w 0x84e4e9836308d1 0x106a1b1c33f043d 0x9f432e413d827a 0x9060d882408837))) (q (q (w 0x17fc1be86bb155d 0x9ec3a18a510cde 0x54a234c1b10a9e 0x88c19f84a3809a) (w 0x216443837d010a 0xb4c1a5800906e1 0x214169c473043e 0x21625c89a308e6)) (q (w 0x17222a9c50b05c5 0x4423b456f82d6 0xccc2a8898488ef 0x10c43b043339146) (w 0x8c51f44318762 0x1e5a06bc0d901ae 0x16d44ab40d984ea 0x162e119830e8af3)))) (q (q (q (w 0x186a2c7c83d052d 0x138456b45918162 0x1eaa270c6730692 0x1dc42245d18ba2) (w 0x3be077845e8bd7 0xa6a270c61d09c1 0xbb40cd893d0fae 0x183621e84628bff)) (q (w 0x1272307c0ed156d 0xd6c405461186e6 0x66c483859a86b7 0x183c54a461585da) (w 0x16ee2dd89168c1f 0x187e23984b7130d 0x15d413682f10565 0x19562a187b08c67))) (q (q (w 0x8de171824d046d 0x50e0a1897505c5 0x8660d882191425 0x1cb2126c72d001d) (w 0x16ac3684657820e 0xe435c465d8e0a 0x19ce17988c68cd7 0xbea33bc26b157d)) (q (w 0x104151462b8c56 0x1438846898086 0x23dc382469b8e36 0x93c0be87088def) (w 0x208a0bec6f70e0a 0x73c0e681ed02da 0x4a415180530322 0x1ea421484210202)))))))) (q (q (q (q (q (q (q (w 0x4c22787ab0d72 0x1bfc382824f0e12 0x226418880d30dee 0x5f6382817d0df6) (w 0x5f408082f905c5 0x1eac0f8828882fb 0x9ac0ba862085f3 0x208a0bac2850512)) (q (w 0x782188c2f9089e 0x1ae4148870308b6 0x14e4188817502da 0x1eac142828904ca) (w 0x1c24210842905fa 0x1a8437b86ff05b2 0x1134321417582fa 0x2bc23c82810a7a))) (q (q (w 0xa440f087028503 0xa0414182650a72 0x102c37887688503 0x1534132800f0912) (w 0x1c040f884c50506 0x10743d582811046 0x191405684270df6 0x113c1a485c90062)) (q (w 0x10842b682fd08b6 0xb6438486ff0852 0x2d432e87050dee 0x5f43508175015e) (w 0x1d5c3a6870083e3 0x1bf401d884f001e 0xc402b80a1024a 0x1ae422783490b92)))) (q (q (q (w 0x2d405781f108b6 0x108437d8175015a 0x1c2420e8429084e 0x1a8437b86ff05b2) (w 0x1ea4384417582fa 0x5d40f8c2d902fb 0x1bfc488882a82eb 0x5d637b81750d96)) (q (w 0x1c5a140c5030e35 0x184c314429189ca 0x102e2d5850c8623 0x1244246832309e1) (w 0x11e60c584b908e6 0x1732087c10f07d9 0x62442d43ed805e 0x1ef4278832b091a))) (q (q (w 0x78c0dc833f0696 0x11cc02784ad0956 0x2b1c11284a28373 0x8961be88870ef6) (w 0x43a079c4b901e5 0x17c120410f8476 0x17e23984b90ca2 0x4de0dd8137133d)) (q (w 0x3436582650505 0x155433e423b82ca 0xa9c172880e8483 0x8ec120800f0216) (w 0x1474245848d005e 0x12e4239898b0aaa 0x11343c586a1134a 0x8ee25c8a510ac2))))) (q (q (q (q (w 0x1f0c194836d1325 0x90625c84730056 0xdb614280af1519 0xc1422b85b51349) (w 0x17405e423b8476 0x1554156884a80bb 0x11e40f281e308e6 0x13c442d40bd801a)) (q (w 0x288435d805c86fb 0x12e423981b114fe 0x13964b986ba8947 0x16344d883e10da5) (w 0x20fc246883507c3 0x228c2038185134a 0x342e7800b08ae 0x11cc25c823b0946))) (q (q (w 0x264c27683e089e3 0x87c1a5829f09e2 0x269420384e50962 0x262c22b85551146) (w 0x128c11d84b908e6 0x61c08243e18dae 0x1b4c25988350a1a 0x341f084a30202)) (q (w 0x8ec25c84731316 0xac00741058dae 0x216c2c685931096 0xebc330850d03c6) (w 0x128c1f987e7030a 0x155423984b9001a 0x61e1b286fc8057 0x2824015800d0476)))) (q (q (q (w 0x12e4239898b020a 0x8ec08786d70476 0x2a0c390402b8dae 0x17c53f4105801a) (w 0xae01586e880bf 0x2942087c6d70c5e 0x2f4007423b87f6 0x221c1a5899f0f86)) (q (w 0x168425c84730816 0x4dc19f40bd934a 0x6dc285822310ea 0x2f645183f3017a) (w 0x4de25c84690431 0x155445c85530815 0x12e44d284731316 0xd2c00483628433))) (q (q (w 0x12443de81fd0316 0x12e423985551326 0xe0414e84b083fb 0xdf40f1840b110e) (w 0x262c0068555064e 0x26942d084b908e6 0x12cc2864363826e 0xd8c1b887990696)) (q (w 0x115c006840703fa 0x262c09b80bd1146 0x12e44d285a108e6 0xa7c25840bd8432) (w 0x4dc10c80bd09ca 0x262c087802b1146 0x1b5c25c84730aaa 0x26942d686fe8057)))))) (q (q (q (q (q (w 0x43e1fb86fe817b 0x228a09bc32706a1 0xc9e0158219821e 0x21521b1c5350b09) (w 0x2c0f283b90afa 0xd3c1bf832b06fa 0xff456381fd0696 0x12b40dd84ab001a)) (q (w 0xdfe23985550972 0xdfc1f0c5b50bed 0x2f44518475092a 0xee414e89b086ff) (w 0xdc40f2800b055a 0xd2c1a7838106fa 0x1554258821f036e 0xff400684b908e6))) (q (q (w 0x216c1b4837c836f 0x7f40db888703c6 0xf8400684b908e6 0x228c23a849506fe) (w 0x1b5c0158327017a 0x1bec2f68716836f 0x6dc0c384031412 0x3425c83271146)) (q (w 0x21220dbc6d70056 0x177413d82bf0376 0x12320f2c65103d2 0x266c0f284eb03f2) (w 0xf2c1e483c70652 0x12e408284730aaa 0x16120f2c00d017a 0x15b40f28993099e)))) (q (q (q (w 0x1eaa0f2c1050e12 0x4143848993099e 0x12341f681f283f3 0x41400682b683e7) (w 0x13ac2748abb0052 0x12e400685a903e6 0x105c4d8402988e6 0xae43ed41058af6)) (q (w 0x2c01481050772 0x13a40f4832b04f6 0xfdc2d481f309d6 0x11cc25c8651001a) (w 0x2f40f281f90dfe 0xac36b81b71146 0x2c02f84a28017 0xf8c02e400b8dae))) (q (q (w 0xa94151854f0cde 0x130452881b10aaa 0x5ba014c1f5001b 0xa454d81d90082) (w 0x19bc2a78a050362 0x13040068223110e 0xa454d816e801b 0x181c02684c10362)) (q (w 0x13040d8800d0f1a 0x24ec16b400d8dae 0xae47086b88053 0x2352020c00d0d71) (w 0xd8c142405d815a 0x34015870080bf 0x2c0437440bd8016 0x9d441288bb05ca))))) (q (q (q (q (w 0x2f436586b905a2 0x74a05ec00d0dae 0x2e437d410587fa 0xef20b7c6cb0f3a) (w 0x167c0b7871907ee 0x1a8435c896506ca 0x1b5c4b2800d0016 0x1c2416f80bd0e12)) (q (w 0x2f43848487017a 0x2f60b684cc801b 0x2f605e841d0c4d 0x932006c00d0e09) (w 0x11141a2416f8de2 0x15c2df88fe836f 0x56c37d8947088e 0x55439b41d384d6))) (q (q (w 0x1e420f2c5550612 0x840b7800f0376 0x1b5c1fd810903ca 0x55414f416f8d42) (w 0x155436782fd0546 0x217437d41558dae 0xe436541bb8aaa 0x134c0e9882c83cb)) (q (w 0x1b2c0b680b90cb2 0x1c0401cc6e90072 0xf5c38281bb0776 0x554020800b02de) (w 0xf5c01c87048377 0x554020800b02de 0x2c38081bb07e6 0x4540dd83f30df6)))) (q (q (q (w 0x1bfa01cc82b0dae 0x1bfa006c039001a 0x1c2201cc00d10e6 0x26240064041830e) (w 0x5be3c389b682ab 0x61428f8a9b001d 0xe400684bd1316 0x61e36b873702aa)) (q (w 0x1b5c00684bd0475 0x2b440f241bb8dfa 0x9642a7818683a7 0x1ae20c3c6d70362) (w 0x1bf40c386a103a6 0x2e01c800b0376 0x12f437e88690df5 0x1c22005c00b001a))) (q (q (w 0x2c00681550b3a 0x2c22680388017 0x3606f87b08017 0x17a201cc5ad0ba9) (w 0x12f421940df8e76 0x91c0ea41558aaa 0xfcc1e64187835a 0x136c07941b1875e)) (q (w 0x3a079c4c108e6 0x6de0db877f01ba 0x13042aa88590d41 0x4406441bb8df6) (w 0x152a008c6fd0376 0xb7435041bb8076 0xa5c0dd829483a7 0x1ad435041bb84ce))))))) (q (q (q (q (q (q (w 0x15542b340118022 0x15843af86ff0b5a 0x14cc2e087e283e7 0x7cc254800a83eb) (w 0x7f61338b1c83f3 0x87e201855512b9 0x88e0fc81fd0015 0x100c11188a70d85)) (q (w 0x88e00886a10dfe 0x3fc00788e51121 0x1b2c4fc80e301f2 0x1bfc201800b0446) (w 0x1afa07fc6a103f2 0x100c451892b1602 0x1bfc10f870901fe 0x1ba400886a103f2))) (q (q (w 0xfec57140ff83e6 0x7e619c85e683e7 0x1c2210fc2cd0e11 0x1ba42aa84d512ee) (w 0x25dc2f6878a8447 0x15542b082230e12 0x155404242238dd2 0x7cc008800b051a)) (q (w 0x3fc32e85110afe 0x2144948700810b 0x3fc20087590cba 0x3fa042c2230dd2) (w 0x228c380865d1252 0xccc06b813283e7 0x197401586cb0ee6 0x1bec45180110e02)))) (q (q (q (w 0x1ba4111808503e6 0x21619c83e48057 0x1a8206bc1e308f1 0xec433c402b8056) (w 0x88e17681fc83e7 0x3fa11dc7630921 0x1b2a126c6fd089a 0x109c37d425981a2)) (q (w 0x115c2bc86a084f7 0x15fc015830501fe 0x12f40e9402b849a 0x74a015c24d0056) (w 0x93638081d38972 0x1c2a14ec75b0d1d 0x93442c80ff089a 0x1c0425c86a10aaa))) (q (q (w 0x9362aa856881ff 0xac0dec1bd0e11 0x3fe38081d301fe 0x1b2a0e9c02b0e11) (w 0x2b400580d110f2 0x4435c80ff1306 0x1bf43c081d28023 0x74c00882bd0022)) (q (w 0x1c243c087890023 0x1a8401580110802 0xae25e85688023 0x73c5798b070325) (w 0x34607684b515e2 0x24ca07fc23f13d5 0x64e36584b906ba 0x3342be81e7009d))))) (q (q (q (q (w 0xdc413c834d1362 0xa341698473001e 0xe82027c5550016 0x3363e6814900ea) (w 0x1bfa0c9c1930499 0x1ba435c87050ff6 0xb020e9c00b0022 0x17f432641e78ae6)) (q (w 0xdd4160424d8672 0x15540158192853f 0x46443984068057 0x8ea0c9c02b0022) (w 0x6e211dc4b908e6 0x167c07982d3044a 0x15542038193134a 0x4408c800b051a))) (q (q (w 0x43c25c802b0d96 0x5fc2d340f38056 0x23f43b6800f104a 0x6e6087802a8327) (w 0xf0208fc11f028d 0x34402b811f094a 0x3461d284d1047e 0xac0088119080d)) (q (w 0x1c35c411f8372 0x2c008870501a2 0x1bf43748873092a 0x3cc08f8701037a) (w 0x1b2a003c6fb0372 0xd8400340d1904a 0x27cc24640078056 0xcf402781890476)))) (q (q (q (w 0x13ba027c2d307be 0x1c37f85ad0192 0xff437d800b0022 0x1dd437e86ff0056) (w 0x101a003c0070dfe 0x2c1468555009e 0x115c01580110232 0x12e42398155000e)) (q (w 0x13e36589a50b42 0x42064c8370df5 0x3ce00386cb0cd6 0x2a08fc44d000d) (w 0x1ba400380110e6a 0x13ec0e141478cba 0x115c16885b482ab 0x15543658565000e))) (q (q (w 0x51c288857f0982 0x6e40fa80f28373 0x47c3ff8427023e 0x3ca08fc0070056) (w 0x74a0dcc4c10972 0x1c22b80f3009e 0x1c242f681470a22 0x1a32027c11f0776)) (q (w 0x1ba417684d90326 0x1b2c005804f0d6e 0x17b40dc8147000e 0x6f2027c11f0e12) (w 0xac064804f023e 0x1cfc3ff4007800e 0x4408c827f00d2 0x1712015c00b000e)))))) (q (q (q (q (q (w 0x1d4c007404f928e 0xac1d789b70193 0x1c13f80690dfa 0xac3bf80110232) (w 0x228a034c6fb088a 0x2a6435c40f38056 0xac133870102d2 0x1c03480f30172)) (q (w 0x1ba2015c00b0022 0x25543a340698cba 0x5ba079c3af0cc2 0x2161d783f3010a) (w 0x4208fc02b0e11 0x47c0a3c00715a2 0x193c06580c882df 0x228c1f98085075e))) (q (q (w 0x1cd40b786eb07e6 0x102a0b7c0110016 0x272c120824d01ae 0x155423984b91346) (w 0x1c13f800b051a 0xfcc0b486cd0056 0xebc05380c881af 0x29c19e874a814f)) (q (w 0xfcc1d785550c9e 0x61a042c08501ae 0x78c0d68247013a 0x2140a386fa813b) (w 0x229a042c11f02de 0x24b438940a787ee 0x4400580a70e7e 0xfdc07980070056)))) (q (q (q (w 0x1bf404282190dfe 0xe43cf86e8810b 0x1d1201cc00b07fa 0x1c01c86fb0172) (w 0xe604280110016 0x23a053c44d0109 0x32604280398072 0x1c0648b1f0d71)) (q (w 0xff445140c98016 0x11e40f1806081af 0x1c13f802b0012 0x2141eb84b90bf2) (w 0x2c146855508e6 0x3cc0c8829881e7 0x1bec06b86ff1346 0x1c13381c10bf6))) (q (q (w 0x2c008808501da 0x32606487010a22 0x21406480390d71 0x3262d6811c8073) (w 0x1c13f809d05c5 0x27c4003409d8982 0x47600880850016 0x248208fc8e1000d)) (q (w 0x1fc02584790276 0x17e40798009115e 0x5644d186e90d1a 0x12e406b86ff02b6) (w 0x1bec08f870108e6 0xa342aa81c10bf6 0x44005800704fe 0x144404283d70056))))) (q (q (q (q (w 0x32412840098072 0x2c2aa80a70dfe 0x1ae404280070022 0x27437440398012) (w 0xe400486b9023a 0x185a004c02b0e12 0x99c3cd87a104e2 0x287439f86fa8057)) (q (w 0x1c1437f84bd0b52 0x440058555014e 0x1b5a003c009000e 0x10f424440098b06) (w 0x24c421486b28017 0x4627b846f089e 0x119201cc55710ed 0x19241f2404b887a))) (q (q (w 0x6842c8408587ee 0xbcc216409d833e 0x1dac33a8b1108a6 0x20b2053c56d08a2) (w 0x2e429c853708f6 0x24402283788193 0x11635e80771072 0xd4206bc5d11625)) (q (w 0x1d417a83250bb6 0xbb437c40f38f0e 0x47e1ec86ca823b 0x1b2a09dc8d90d95) (w 0x188c142414784f2 0xc2c187820703ae 0x5be4b182a282d3 0x1f320c3c1010836)))) (q (q (q (w 0x64e34381510a2e 0x68627e872b0a31 0x1fac134892b06d9 0x23ec18641b98ada) (w 0x7d60cd860e83a7 0x1b2a103c2db0d95 0xa2c365417b82f6 0x89639c86ca8433)) (q (w 0x1b2a06dc0db0d95 0x35436540c5818a 0x38607086ca81ab 0x1b2a0bfc17f0d95) (w 0x9dc365423b84ea 0x93616486ca8483 0x1b2a128c2cb0d95 0x62436541818302))) (q (q (w 0x62e13f818a8313 0x1b2a134c7b10d95 0x22fc36542718f92 0x86e10d86ca84eb) (w 0x1b2a13bc8b70d95 0x26a436542798cce 0x22604486ca8517 0x1b2a146c6470d95)) (q (w 0x1f6436542ad917a 0x7de0fb86ca856f 0x1b2a15cc4850d95 0x10c436541a38346) (w 0x7ee0fd86ca857f 0x1b2a06cc0d90d95 0x1954365400d801a 0x10613f80408583))))))))) (q (q (q (q (q (q (q (q (w 0x1b2a13fc61f0d95 0x14ec41642c99236 0x5e00b80150786 0xa7e2b6829f0b35) (w 0xa22165c8ef0245 0x2ba205dc0bb0b12 0xbc41338299017e 0x59e0b581670f9e)) (q (w 0x34410a821d012d 0x961ff8024859b 0x29a0b9c1730c69 0x14e448c40a7889a) (w 0x160c3734295852a 0xb4638a87290e3e 0x862169c5ed0e11 0x66c14a42db8a8a))) (q (q (w 0x4c40618062852b 0x15c0e84063825a 0x996132821883a3 0xa6c01e826f01e9) (w 0x17940cd82950f5a 0x3d61768617100a 0x124a0fac0ed03e9 0x35c185426f90a2)) (q (w 0x10840f7839081af 0x56c157830f0852 0x7be2b687a90b0a 0x362af81090019) (w 0x1f1216fc03f151d 0x2e40dd41ed83da 0xe44e883408377 0x15da01cc55707ee)))) (q (q (q (w 0x166c30985310c72 0x81458c43098fba 0xd3c01c42058e56 0xec3a84039800e) (w 0xd541c7403b8f9e 0x2e40b44325878a 0x1c0a0b4c15b0892 0xcae3838327800e)) (q (w 0x2a12199c37b0ce1 0xc6c3e7433d8076 0x171403e42f385e6 0x374079407d8b6e) (w 0x1fac58989e481e7 0x2c4422884530c82 0x1b1a18dc4f70ada 0x20bc2c3434b89ee))) (q (q (w 0x1b6400286da869b 0xd4409b8970869f 0x1f6505807c826f 0xd5627b845913ed) (w 0x21b4224864101ad 0x76c35c40d782ba 0xd7653184e083b7 0x8620c0c1810d71)) (q (w 0x14220a3c0c5028e 0x42410d43619066 0xd9627986b886c7 0x17ba033c0670d71) (w 0xdb622686ff0806 0xdb61b685ad011d 0x161c44683310901 0x2a5c55a82f10fd6))))) (q (q (q (q (w 0xdb423b86b90ada 0x1c381865d0026 0x84539800e8663 0xfec081836b12fa) (w 0x25f2198c3310dfa 0x1bf21b6c3fb01fa 0x87e19882d3043e 0xcc62ab83fb12d9)) (q (w 0x87c37d85290e11 0x87e10f86fa86e3 0x1bfc082c1050dad 0xebc1984379843e) (w 0xd343d04331843e 0x1bfc2d6886f0a86 0x87c200801306f2 0x20aa10fc3710ada))) (q (q (w 0x9210fc21f0662 0x8cc30e402581a6 0x8ac185830f05d2 0xc3e1ba88048467) (w 0xd3629a8331967a 0x26a0f3c35903cd 0x6a4068409b8036 0x1a3a1b8c23b054a)) (q (w 0xde63488699000a 0x8ec34482750d81 0xdf610d80d086f7 0x354094802305b6) (w 0x2c8400740d58202 0x96409482c106f6 0x6d206ac0d50202 0xb6c181883f0222)))) (q (q (q (w 0x774068884f07a6 0x57a160c543087a 0x1a3c53d80750046 0x1a840028157001e) (w 0x57e085811101aa 0x8c013814b06f1 0x57c352800f02ae 0x158406a81110216)) (q (w 0x1c2406888c3146a 0x14fc09e822d05b6 0x52e2af82c10a86 0xd4409f839b0895) (w 0xa840218687029a 0x1fc2a1853f027a 0x53610386c0827f 0x55c1bc813f0546))) (q (q (w 0x36c4cd82b70d42 0x3542af82c10296 0x25438e413f8ac2 0x1c242b680d11142) (w 0x9dc11680750e32 0xdf20a5c23b01b6 0x1bec002814b1336 0x119411685b28297)) (q (w 0xe541cf84110812 0x4fc2b083790296 0xc1406a86a102ae 0x24443f81cc8297) (w 0x87410a800f004e 0xa9435c80710322 0xc0c0b2811106e2 0x344427821904d2)))))) (q (q (q (q (q (w 0x8ec350814b03ba 0xdf2038c13f01aa 0x4fc038814b822a 0x1a140ad869280e3) (w 0x55c0ae86a6827f 0x52e2af814a82bf 0x20410a82790121 0x1438680d10112)) (q (w 0x81c03a86c1054a 0xdf44cd80db04ee 0x28dc38640898476 0x36c16d8005005e) (w 0x22d2048c5431336 0x1ca404880d10606 0x56c38b80890522 0x57c09f814b0d42))) (q (q (w 0xdf2038c07101aa 0x24639380898ab2 0x2440ad80890d5d 0xa92044c0d500e2) (w 0x1b040688023132e 0x8e13a821900ea 0x1abc15b800f0ab2 0x36c01140918476)) (q (w 0x56c393899b0ab2 0x224088810b0122 0x35411d815f027e 0x1044066402380e2) (w 0x149412d83950736 0x3c04080db00ea 0x42c088821500e3 0x1d413c80928113)))) (q (q (q (w 0x29ec00c80db04ee 0x148c29f813d1336 0xc0c0408089054a 0x20601180d10476) (w 0x2262e180d50d41 0x2c8403840818102 0x642a181bf134e 0x53411282ad0546)) (q (w 0x1a241664019856e 0x2a453d814d0546 0x204044801900fe 0x65437d40198046) (w 0x1c619782948047 0x117a040c50f0a4d 0x42c590408986be 0x24e3f781428123))) (q (q (w 0x552054c2090409 0x15b415740cd89fa 0x5e05b801681ab 0x1ae206dc46f03c1) (w 0x94c35c413f8992 0x52e12a86b88287 0x1ae20a6c17b0d71 0x97c35c4155848e)) (q (w 0x59613086b882bf 0x1ae20bdc4c70d71 0x12ec35c41cd898a 0x81625f86b883c3) (w 0x1ae2104c2630d71 0x92435c42158496 0x1be03786b8848f 0x1ae2036c06d0d71))))) (q (q (q (q (w 0x19435c406b80d6 0x5fe0bf86b880cb 0x1ae20d4c1a90d71 0x6b435c41ab8356) (w 0x6ce0d986b8835b 0x1ae20c1c1830d71 0x75435c41af835e 0x7660ec86b883ab)) (q (w 0x6320dfc1c1037d 0x7040c5418d8382 0x7060e084ca8317 0x3d2053c005014d) (w 0x203425840f584da 0x100c0e342498aba 0x6a417141c7827e 0x92e08a82fd0546))) (q (q (w 0xd32129c5a910dd 0xa5c14d826d041e 0xdbc23380ee84ab 0x16fc18040ef88be) (w 0x95212dc0db0c32 0x15b41768b3d0182 0x48c00a828684ab 0x1b40164015816a)) (q (w 0x2c42b885c4805b 0x117c227841e84bf 0x11640d085e884c3 0x98e2b68429089e) (w 0x9de1e0853b1531 0xd4213cc13f13b1 0x16a44e9889d0072 0xfdc230428787ee)))) (q (q (q (w 0x57e0af80988523 0xbdc19f804d0c59 0x266c151404d8492 0x12644144295835e) (w 0xa5e29b80ed135e 0x281a150c0050df5 0x22c37d42ad80da 0x60e0c181d48117)) (q (w 0xabe0d781170545 0x4c4096897b0f25 0x48a010c0210212 0x6fa01bc037007a) (w 0xca4431403d8b96 0xf9c35e81528583 0xc060bd8a50859b 0x155c4ce832f1125))) (q (q (w 0xb6406802c8653 0x4b409880670f49 0x4c403387a6867f 0x604138434d825a) (w 0xbb42ef820086e3 0x203410281d886f3 0x7c00e877086f7 0x2bb42b78348803b)) (q (w 0x25621bec1c309ae 0x4fc253435f86be 0xe0603287fc86ff 0xe3e17785010ed5) (w 0x10c0f4814d03b5 0x110c17a40438356 0xbc0c5414d8626 0x139c1ab81fa805f))))))) (q (q (q (q (q (q (w 0x6ae1728b228317 0x3a021c04303a9 0x19e033839180da 0x31607d80c504d1) (w 0x3660d7811701b1 0x76a077c42701dd 0x93410a80430722 0x6040a381cd01a2)) (q (w 0x46c04e829a8087 0x3ee121818e813b 0x45e0e4895900bd 0x146a0a3c31914bd) (w 0x37e56b831d01be 0x63e299831704dd 0x55618a815505c5 0x3e609980f900cd))) (q (q (w 0x4ce247836913e5 0x11cc0f08181091a 0x1dc0a58098842b 0x20a43d3885680ef) (w 0x6fa04cc1910366 0x9043d941b3843a 0x11e02381b2837f 0x6ce02c868314b9)) (q (w 0x85e10b801911cd 0x89210ec3210785 0xb2c30b42258212 0xbac173802a8483) (w 0x9be08989dc849b 0x5220a5c14b1241 0x1e4032806b12d6 0x19610489fb0886)))) (q (q (q (w 0xd4400780790701 0x23bc41440f381e6 0x37606e87568597 0x1b7a0fec24d03f9) (w 0x65c1f74045808a 0x65e2af833b035e 0x1c220d7c1d71651 0x93622f8427086e)) (q (w 0x1ba421b85b10589 0x1c1422b85610052 0x23ac1a8824d06c2 0x6ac36b424d8e0a) (w 0x21c0cb815300a2 0x2b3c067800f0676 0x40c0ff80670262 0x1a1a028c45f083a))) (q (q (w 0x1ba4081807705fe 0xe141b0806f0052 0x1c14475824d00a2 0x18aa028c6fb0d42) (w 0x1ba447786d70abe 0x464206802911fe 0x38c38284570ac2 0xaac4758127002e)) (q (w 0x1de37d87050172 0xbf4157405180a2 0x2b3c05687a701e2 0x117c20e81ff00ce) (w 0x21e1a980290dd2 0xd84037807902bd 0xa43748087070a 0x1dc350870506a6))))) (q (q (q (q (w 0x424094405180a2 0x27ec47a809680ef 0x1dc05681ae810f 0x25c3cf86d6812f) (w 0x24ec03382d90dd2 0x109c21281ff0e12 0x242098c45f083a 0x25c03383b70186)) (q (w 0x99c1768220812f 0x24ec2f280970dae 0x25e35083d711fe 0x1a340378209010d) (w 0x1c2421b80970716 0x1164059838501de 0x17a2043c6a10262 0x106439d838705e6))) (q (q (w 0x92c38486d70ada 0x116404386e905b2 0x1a84224844f0262 0x5d40b486e8810f) (w 0x10942e480e50dae 0x25e227845f04c2 0x113c04b84590649 0x5c01982ab0172)) (q (w 0x21c05c82ab024e 0x5e02885110df6 0x1bc4c8879300ed 0x3c067807680a3) (w 0xabc153827d00ce 0x1fc0a540778abe 0x40c03b80510d82 0x6ec0ef405180de)))) (q (q (q (w 0x116c02886d705da 0x1a841eb815d0d1a 0x42417e807680a3 0x5c02886e90d42) (w 0xf1400e85bc80a3 0xec11081bb0bc6 0x2b3a00ec0b304ce 0x54409c80670282)) (q (w 0xf5c081801d05ca 0x14436b86a108b6 0x1cfc36b401d802e 0x740ad86e90496) (w 0x3ea00bc6fb002e 0x178200ec9cd0b32 0x1de346805185c2 0xb6438286e9003a))) (q (q (w 0x204c384401d802e 0x14ba00ec6d7003a 0x4541cb80830bd6 0x116c119841e80ff) (w 0x5d43748087889e 0xe2c1a440978a22 0x113c0ae823308be 0x1c24028868d0892)) (q (w 0x5f2028c0971026 0x25c02886e9049e 0x7600b801d0dae 0x109c384808711e1) (w 0x88c0f886e880a3 0x7600b801d00a2 0x109401440518df6 0xdaa04bc15b010f)))))) (q (q (q (q (q (w 0xdaa059c06f07f6 0x1f1a072c36d00ce 0x2cc34640ef803e 0x1c1c043815d0d42) (w 0xdfa043c705012e 0x21e04387070aae 0x1e54144816301dd 0x82403f80f2812f)) (q (w 0x1ffc2b140b3909e 0x21c1eb859d027e 0x1bea077c7070aae 0xca43804087810e) (w 0x1c19181130e06 0x5ec43440f387e6 0x6dc38280f3065a 0xebc0d883f3136e))) (q (q (w 0x107438380ef010e 0x3be09f8a7c810f 0x23b2079c1e10919 0x3ee18284570b6a) (w 0x9ea098c17b0ac9 0x1c24043870701f6 0x4fc43440fb810e 0x3ec38386fb0297)) (q (w 0x1b043f040fb884e 0x21c07d870882bb 0x1c1c3a386fa810f 0x8207dc41d084e) (w 0xd1437d402187f6 0x1d1a0afc41d015a 0x5a637d8163883a 0x1b5c010c1090041)))) (q (q (q (w 0x21c1aa870482eb 0xbc24541978656 0xbe4b4854713b6 0x21c383815f0f39) (w 0x10743a3871482bf 0xfcc2a0870e8357 0x1c1c0cb81ab1502 0xba0afc15f01f6)) (q (w 0x1c042ce84c309ce 0x1c2420e87d103c6 0xbc289879c805f 0x16743bc8608805f) (w 0x1b9a0d5c02f07f6 0xbc0d58ad90042 0x1c1c195819702be 0x227a017c08701f6))) (q (q (w 0x16a401c83510732 0x3ee1fb80878522 0x18dc017c02f0dfd 0x13a404a808082bf) (w 0x178203cc39d00f2 0x392022c3b5008a 0x1074043408187f6 0x280c1f4408787ee)) (q (w 0x1c08a83e710c2 0x1764345419787ee 0x23044f5869d011a 0x118c0cb803914f6) (w 0x5a420e808707ee 0x2b40784039805e 0x17cc43083410256 0x107401083f7000e))))) (q (q (q (q (w 0x1b5a010c02f0072 0x65c07d84e315b6 0x1aac39f86e08073 0x39400381970072) (w 0x1c2401783f70042 0x8620e816902be 0xbe2d18a6f0525 0x4f2010c0210e0d)) (q (w 0xe61da89ff0a7e 0x23c2043c51100d1 0x9ec384408d8042 0x3ee1eb87fe81cb) (w 0x2340b180e50dfd 0x1d5c007408d8e0e 0x1fbc0a840e58e82 0x8da095c10d0272))) (q (q (w 0x522035c07500d6 0x1d606581390126 0x60a049c55b13ad 0x12b419c800f1422) (w 0x203412481850e6e 0x32e0f0855f08e6 0x4f644a814305ed 0x107438383f71369)) (q (w 0x8601086e9011a 0x1ba2040c0810e0d 0x1d4007408d843e 0xd4421a806b0746) (w 0x1d612387d080d7 0xcc2e385d701ed 0x56c09382ab05ae 0x10dc05941438172)))) (q (q (q (w 0x5360a683508167 0x1b7c2a880471401 0x53a023c1530d7a 0xedc09c83ef0d7a) (w 0x213403341518206 0x15142a18103159e 0x1a5c03387ae82a7 0x1c1a07ec34d01fa)) (q (w 0x1cfc0a140fb81f6 0x1c141eb86a10287 0x248a07dc02101f6 0x57e133890d0e7a) (w 0x1c1c1fb80fb0dfd 0x92c07840fb91e2 0x1a84410870882c7 0x1c1c1f980210df6))) (q (q (w 0x45402340fb81f6 0x6dc089885c808f 0x1ba2089c7070aae 0x44c37d89770286) (w 0x3ec2ab802107ae 0x44e38287070d42 0x3a0a1c3650e01 0x21743a0810d0582)) (q (w 0x1bea086c55713aa 0x44380810d15a2 0x1a84003870307ae 0x1c1c08987090e0a) (w 0x4f40aa401181f6 0x24c40a1410d8b5a 0x1c142ab895d0e12 0x3ec38380210dfe)))))))) (q (q (q (q (q (q (q (w 0xb9416640fb8022 0x2162d680848227 0x2143748ad90011 0x21600387030dfe) (w 0x1c1c00886370dfd 0x4f44218708827b 0x1a8404286fb0172 0x1c1c07d80110042)) (q (w 0x17ca040c0810023 0x2b640ba40858426 0x87c37480070e06 0x4638380110102) (w 0xfcc16083a31391 0x130c43440818e92 0x2b441bf870881f7 0x1c2209ec5570df6))) (q (q (w 0x155c37d8ad11342 0x105437f40fb81f6 0x97435840fb81f6 0x3ec3504045808a) (w 0x4f60a5813c81f7 0x3be09e810f01dd 0x1c2441082790e19 0x1a8409e814b01de)) (q (w 0xfcc540801081df 0x43e010817d0e0e 0x1c0437d80b904ed 0x1c1c00880ef01f6) (w 0x3be350810f0042 0xfec2ab897902f9 0xfec2d4808481f7 0x3ec07740858dc6)))) (q (q (q (w 0x4601087070022 0x132010c7ef02a9 0x18425681e30a16 0x11cc0f0855d101a) (w 0x9ac0b585be809b 0x2e459282850512 0x18621584230c8a 0x2e44f280971625)) (q (w 0x11cc07940978c82 0x20340f084ac81df 0x19dc49140f388e6 0x1560ac805481f7) (w 0x15b43d485490b09 0x4f640685dc821f 0x50e18582391625 0x1ea010c5b10041))) (q (q (w 0xecc1e9814905aa 0x19c094407b8272 0x4a60698101109e 0x526008808f0df9) (w 0x20aa07cc0f90699 0xb4c37d414b8022 0x121c38441598dfa 0xb4c37d87070292)) (q (w 0x1bf20b4c0110dfa 0x234350416b8022 0x5562d68154811b 0x69a0bac17b0ad5) (w 0x21bc2a1852d136e 0x10f41fe85ad08d6 0x1ba41fe85ad02ea 0x1c6a0bac7070292))))) (q (q (q (q (w 0x1c1c003801115b6 0x460ba89f102d2 0x223c17782e905bd 0x1c040b9889313ca) (w 0x4419386d70602 0x1c1c0a483fd02d2 0x94350401182ea 0x460a4801102e7)) (q (w 0x440b585210655 0x52408286e882eb 0x1a32082c1750e0e 0x4440c9417d8b2e) (w 0x3c4f282e502fa 0xcac36b8701108e 0x5a40ba810511c2 0x5241fe800b087a))) (q (q (w 0x5240b987070022 0x1841e040118e0a 0x1bea030c3a508a6 0x2aac36b40118022) (w 0x1ba40aa810d05ca 0x524383816b011a 0x2e4030816a820b 0x234082801102d2)) (q (w 0x10ac04b40618e0e 0xc9c22988210846 0x5a403087070022 0x61c350401182d6) (w 0x2794172875f0dae 0x5a422b832b15b6 0x4438380610292 0x1c1c04380118e0a)))) (q (q (q (w 0x1b5c0b589f100c3 0x1c1c008813f11b6 0x21c2d48148810f 0x12a043c0110e0e) (w 0x1dbc384408d87fa 0xd9c03e409785a6 0x1bfc2d4808c80fb 0x236383814b0022)) (q (w 0x1e603c83d106a1 0x1e2046c08d0df5 0x16a4362839f0986 0x1c37f868d0e02) (w 0x52c00887070f3a 0x2e4421841d0bb2 0x2341698061010e 0x71a03cc6a102d6))) (q (q (w 0x4438380790446 0x1e72030c0610292 0x1b5c334870100ba 0x1e40e3840300c2) (w 0x460a480110e0e 0xb2a02ec599014d 0xac2030c6170562 0xad414240798076)) (q (w 0x4d447785f0810f 0xbc415984490ea2 0x2bc3e2801b0aea 0xeb200dc267050a) (w 0x1804238853d0826 0x1574079408d82ee 0x136065804c81e7 0x1cc2015c01b0055)))))) (q (q (q (q (q (w 0x1b243a040cb8502 0x724120410594aa 0x1cf42e98288821b 0x127416f849e826b) (w 0xbe410583108293 0x4120a5c1c913ca 0xc3c3b5410587e2 0x10dc01741558622)) (q (w 0x1c420b4c441005f 0x2320b5c011003a 0x1e843e280b5015e 0x23620c82670ada) (w 0x1eaa095c12b001d 0x24c095417589be 0xebc0d2878701ba 0x1cac0e581ce8127))) (q (q (w 0x10e4374412b8ada 0x5f62d786d082ef 0x2b4a0c1c26715cd 0x26ca054c0a905de) (w 0x21e13382ed010e 0x27aa09ec2e10279 0x72c3ef418583da 0x6d20c3c56d0e56)) (q (w 0x3743e8800f0606 0x1f3a06ec84f088a 0xcc0934193867a 0xe340e940338242) (w 0x3cc38041978486 0x13d436b870301e7 0x1de03b86d6834f 0x22428a41ab8e12)))) (q (q (q (w 0x2260d380290712 0x20340d687d10dcd 0x1f4403a8226834f 0x6ac36d871f0d22) (w 0x1d627a8703034e 0x22403a847f0051 0xa60ad8735032e 0x1d617680790fc9)) (q (w 0x1bfa03cc0f30dad 0x1bf437d86d7020a 0x51c295408985a2 0x13ec03c80890192) (w 0xa1203cc70309ea 0x3ce2e380f704d6 0x11541a1836f0875 0x77a082c089135a))) (q (q (w 0x3240a389ad085e 0x1d403c81050112 0x72430e865b0cca 0x64a03ac0290e06) (w 0x224381407985da 0x2bc03c80b90052 0x79a014c075016a 0x146448f827315a6)) (q (w 0x8c412b84fd05de 0x4f2014c46d0052 0x81438486d7022a 0x1cd438287030dfa) (w 0x1bfc11a802e80eb 0x1d437e87050e12 0x32a014c46d0052 0xa41eb802f8082))))) (q (q (q (q (w 0x1060c288f08053 0x1d636b824b0dd1 0x1d411c85e10d19 0xa402086d703d6) (w 0x23c2014c02f0e12 0x1692014c0290446 0x1da020c6d7022a 0x10203bc0b90bb2)) (q (w 0xbc38487030052 0xbe169808a8053 0x6aa020c0510021 0x23c439a815b032e) (w 0xcc079861a80a3 0x56c0e481d70242 0x1d5c137800e8067 0x50a03cc3af0626))) (q (q (w 0x1e438080db0b8a 0x2cc21b82f50d1a 0x1c142af84450122 0x2d405683af0dae) (w 0x56c0548033015e 0x23c4028873507ae 0xce00880170052 0xce01982bd02b1)) (q (w 0x1b5c380811501b9 0x56c03e816d0082 0xcc478802915b2 0x14c430840339056) (w 0x1461768b3d0612 0xcd203cc08711e1 0x14e40a48a1f09fe 0xc00080f7002a)))) (q (q (q (w 0x182c30d863d0b8e 0x1282000c1c90c26 0xe01b8943006a 0xa1429c826b0b8a) (w 0x60e4861b0002 0xc48182bb0245 0xa2429c826b02e2 0x40eb8157050a)) (q (w 0x23c41eb80790003 0x1bfc52a86fa8007 0xa40198003015a 0x115431d865e8007) (w 0x15cc24e83730aee 0x1404177859b0a62 0xf0c1d38454806b 0x186c00f84ff0ca6))) (q (q (w 0x61440c815f00a2 0x1cf405c803505da 0xc05c8001003f 0xcc47883d7006a) (w 0x22c37e40038052 0x7c01a8000806f 0xc01b80050172 0xa401988f10022)) (q (w 0x1bec16386d68003 0x1dc4788ad90dfe 0xdc001c8f115b2 0xcc0008003032a) (w 0x638480110052 0xe37e81630dd1 0x112406682630fc5 0x24ac046401f8ed6))))))) (q (q (q (q (q (w 0x1941c1806a8053 0x15434680290e0a 0x5c030803101d2 0x106437e87030dd2) (w 0x442b682f30036 0x2d405c80ad0002 0x1d437e40298006 0x7bc22680290067)) (q (w 0x60c3d040298002 0x6c20c82670ce6 0x7bc00080290066 0x1bea00dc44d0002) (w 0x2782014c6fd02ee 0x1bfc019c3af07e2 0x2e400d86fd0df6 0x292001c003015a))) (q (q (w 0x1c0c37486d7009a 0x1bdc36b40358a22 0x17455540378dd2 0x400180350022) (w 0x1360be86e8806b 0xdc37f40558dfe 0xd402a8704806f 0x5407d40358036)) (q (w 0xa5c54b841905e2 0x15b41338aab01da 0x14e400a819c80ab 0x18740a58b1b07b6) (w 0xd240dc86030b72 0x2c4412284d10c8a 0x114427b87eb0f56 0x154229856d13ca)))) (q (q (q (w 0xd6c26e894c802b 0x5402a803680bb 0x6c0008003006a 0x114c228810e8007) (w 0x6c0088005002b 0xcc37d40358002 0xd405c80ad0dfa 0x4d2019c01b0dfe)) (q (w 0x1e54144847d01aa 0x15605d82f900be 0x1bf437d858301e1 0xc019803500aa) (w 0xe00d86ff0002 0x2637e81fd0011 0xe1401881a10cc5 0x118c3f5800f015a))) (q (q (w 0x1c04423800b079e 0xa421e8705017a 0x1bf41f883af0012 0x42b680030776) (w 0x120411f891e8013 0xa2406a816d022e 0x210c21582f90392 0x7140b3400b8172)) (q (w 0x13ec22a401b821a 0x186c3b58653135a 0x2c4429540298622 0xa411784fd123e) (w 0x72417c856d006e 0x2fc00d88188053 0xa405c82f90fee 0x2437d80b90016))))) (q (q (q (q (w 0x26000800308ae 0x9ac051814b07d5 0x18ec2df8121066a 0x2c4422488ff08ba) (w 0x13f40d0805900ae 0xbe400f83110256 0x15b422786050392 0x6e188801e8017)) (q (w 0x1f544a484490d01 0x5d45768155089e 0x11a00fc16d030e 0x1c1400f87010126) (w 0x7e37486d705fa 0x10841be803101c9 0x6c1c38b07083a 0x6e2b6844f0fd6))) (q (q (w 0x2bc00d820305c5 0x7c470800b0e02 0x1ba437e86d7109e 0xaa005c6ff03de) (w 0x2c020401b817e 0x2437e86ff0036 0x52001c0030002 0xc008800508ae)) (q (w 0x1a84001808f0002 0x2001c0250003 0x1bfc38186fd0cf6 0x1e6403687ae8013) (w 0x2005c001069a 0x3f400040158206 0x7e40682ce8037 0x2001c0030dfd)))) (q (q (q (w 0xc37d4029867e 0x260088009000a 0xa615687550051 0xae00081290db5) (w 0xb6084802d025d 0xebc32b87a50dae 0xae000802b07ea 0xfd436487a50059)) (q (w 0x12542268008805b 0xa12015c02b0063 0x408c82830136 0x99c1dd87510076) (w 0x6a015c02b05da 0xac374401b87ea 0x141419988068067 0x1ec20e87870fc6))) (w 0x4e405585450a9e 0x19c03787550766 0x34c0b2820500da 0x358002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,14294974517),(2,8120885333),(3,2040039),(4,6845890613),(5,118759537156136),(6,968391030155190324),(8,983093),(9,1581108),(10,14429642805),(11,7933054781343073214504),(12,100609676443681),(13,968391028141105192),(14,7933054781343073476661),(15,1040437629076840488),(16,9298276037813631197224),(17,14363033721),(18,15101239449),(20,8302007727797066702888),(21,1040448616273453096),(22,8523364153083968036904),(23,16979558487),(24,15502860341),(25,1040448624796278824),(26,596756922260818282789504196648),(28,1013430327178879126),(30,8486475169635084066857),(32,118211727859765),(33,1085493414545752104),(34,72846267120461842346066065),(37,140752589619413),(38,16175079488),(39,122406875367138913148878854),(40,33249260456026792245182508),(45,292756517445353489),(46,563017030543646797),(49,118757524684945),(51,84122438541352),(52,16711024704),(56,896272954856759337),(57,4362559520),(63,1085485721589309585),(64,136904567349461),(66,1121528813467656345),(71,1835095),(74,1085481871150817420),(75,136897519943767),(76,69821627984390967299317800),(78,2089298657723290842374773225496597),(79,155037179535383),(80,391835709717291015),(83,4612231016112089391159),(88,1824004580007124998),(96,68727664844845),(98,1107986123915943988),(99,8560329629548272869401),(104,1425460),(107,563003284970283025),(108,968374534258720808),(111,309519165960628739777614954540),(112,117107988668468),(119,1062976521021718568),(122,152464945163502311546574480529446278602776),(124,118757524668456),(126,118761685458984),(127,62126769496105),(137,1035946675980648511),(142,60477502054422),(143,123709488275508),(152,1153058410315161640),(153,76171182140357688996675748),(155,72846340952475784269037701),(157,1121500773102043188),(159,136905372803112),(166,8449590688689537269908),(168,1108011966599995539),(169,1112507315729367080),(172,14363033724),(174,1107986125325435030),(176,16643711061),(178,132504104607784),(180,139104395993303),(181,8486470664381356843061),(183,7969849224387309518994),(185,15101239320),(189,136904835899432),(191,90718635196456),(192,125905154768936),(196,125905155432500),(197,626470506440724837014913581108),(198,1026915284114505769),(199,8560320664684242632789),(204,12483657775),(209,1031441424602669108),(210,1085494519158989007),(212,100617059360808),(217,3209981193195998093317),(222,14362312789),(223,9076816018191838306356),(224,1080992019110461481),(225,37783101318059662709833774),(230,132506789388328),(232,216195324518277127),(234,1044931881714614312),(236,1044931881714384936),(237,1044931881580167208),(238,14295408692),(240,128108608659496),(242,8412152194057900466201),(249,120411020501140),(250,463918594066292761),(251,9113736533434378256436),(252,1040450275608486041),(253,4888650045273899197649841059971124),(256,563011532918104126),(258,132506789404712),(259,1417268),(262,136904298405940),(264,117108257234996),(266,9298240004069144297512),(267,6752071343057886617641),(268,97867541938228),(269,1107986125392363572),(270,97926681120450758465191940),(273,35737819324457),(274,9076766462650870865972),(277,35737282355232),(278,2072628),(285,12282388532),(296,16980074548),(297,1121531563320549589),(298,37783064393052364340650006),(300,10268876852),(301,2535556246633323030260554492166148),(303,14942277077601376845828),(306,90169886015539),(308,1107986123714625588),(312,100616321007668),(314,97868145918004),(319,1085494519158644788),(323,136905372737751),(325,125906027847732),(326,1031424930250530868),(327,563003834994483255),(330,855784543575113768),(334,64078381538763922316124201),(335,4612118413475410706494),(336,14228070487),(337,104465886920854),(347,10000318516),(348,1040435979809398836),(351,1013430326977044532),(353,563017027993190445),(356,990910679573217332),(358,1035946675980976278),(361,8322211925),(365,135800693096500),(366,136904768675993),(381,118210453495986),(387,118757524668432),(397,563012082741207105),(399,247720521641435143),(408,302091223272010553594334265388),(419,1015860),(420,224306412503116),(421,62129319690278),(422,118757524684840),(423,963886880704634934),(427,127008962437172),(430,20771662165439751099645084773223088172),(431,33853944789828779494457388),(433,9076766458802043297844),(434,1121531562515169320),(440,1031424929914322984),(443,9076694401208206639236),(444,68726322372663),(445,8892371075659052679208),(455,68726389481519),(479,549501283858915383),(488,140752589643984),(490,563003285440143392),(494,1117010369560707136),(520,15101305038),(543,864759855516016695),(577,3800421126440300519446),(587,84122706968597),(599,972894627769270406),(636,25994783133577488414113798),(661,3542162218454667067412),(704,100616992293014),(709,35737148137504),(711,391851654649405462),(714,508963386433019926),(733,25389360857959355314749446),(735,218254266122244),(738,222652312633348),(751,68727060570167),(756,3320765255823988736044),(757,1085481871016599694),(761,123709488152729),(762,3350811),(767,7969961770391622311977),(769,3252517),(774,123709555384528),(778,495452588222111785),(779,217707194990636),(781,222105241501740),(782,224854020571180),(786,127008090284164),(792,3252549),(793,3959873562),(805,30829748465705265861550086),(811,8523368657784918974599),(820,1121528813736173784),(822,2535578529251835695787277539459116),(829,127008694263961),(831,8449622214436684669076),(845,1035945576267456614),(852,4169464099250867585028),(864,12819292332),(922,53330676473881),(928,14295408774),(938,10268893316),(942,119307280253024),(943,119305065463832),(946,119307280056404),(947,119307280056406),(949,8389509182),(956,140754200232119),(976,3691421716),(980,1024092),(981,1024108),(982,35737819299878),(1009,8389492828),(1012,508942495712092192),(1030,127005875298344),(1033,8389402709),(1041,33853944789827131569438764),(1045,1753185),(1063,14295687315),(1070,1108004270019092630),(1089,60480052568102),(1112,47833453633555),(1133,140754200363191),(1156,463926291654434857),(1158,34088551653395),(1162,391851654649405465),(1166,3691388975),(1167,7583948848),(1173,8389533797),(1181,27179884620),(1182,463909248888660009),(1183,68726255427661),(1187,382828510462550021),(1206,1108004270019068057),(1207,1108009217821393049),(1217,118761685459092),(1228,100615448576132),(1229,12282159236),(1241,35737819299862),(1246,1153054010859290769),(1265,1085491220020134093),(1266,68727060881470),(1279,1108005919353659542),(1285,463893304023654407),(1294,9445854497302006997205),(1302,1013428126947401881),(1323,292768063391211537),(1326,391843405828882440),(1329,563017029335531597),(1335,140753663434957),(1340,391854952915779628),(1341,123709689569425),(1359,968389931113570457),(1370,463904850171043881),(1381,463918594737496105),(1387,68726725238869),(1388,463906499438485545),(1391,118761551241366),(1399,123709488275664),(1408,62126769553449),(1411,8389492795),(1412,62126769553453),(1416,563017031214809165),(1417,222105711403052),(1431,47834259382294),(1438,67077591801911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689654 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x401a809903b1 0x840198165040a 0x2422b80110ac2 0x86019857f092a) (w 0x416c801b0e3d 0x8601980210062 0xb6376802d0da9 0x84016801f0db5)) (q (w 0x6c000802b0062 0x33c3aa401b8002 0x7e000834d01f2 0x115c0088561080a) (w 0x5c00d84950012 0x4400d84950012 0x1bfc1ff80288013 0xa8437e8001089a))) (q (q (w 0x2b7a00dc6fd0022 0x4010c3f50206 0x6a015c01b0053 0x5e0158011002e) (w 0xae2158423053d 0x125c0a9815100cd 0x6c00487a1015a 0x2600d80150002)) (q (w 0x5c36e83f9003d 0x2600d80010012 0x400487670015 0x2600d83d7002e) (w 0x2e36c829d0dd5 0x7436c8ad90dd5 0xa4008800902d6 0xebc32b84ae802b)))) (q (q (q (w 0x5400081030002 0x2c0818062802b 0x240008015003a 0x88c377400b8022) (w 0x1baa00ac0090dba 0xfd400e86d90446 0x2400080150016 0x42442e400b8022)) (q (w 0x10400580010abe 0xfd4020400b8dfe 0x1d9c0058001002b 0x2e1eb80010016) (w 0x400583f91305 0x1240a0814e802f 0x33c00781070be6 0x400580170186))) (q (q (w 0x240898ab48017 0x2638180010206 0x241fa80410ecd 0x2636b83d70002) (w 0x41fa83af12d9 0x1bfc02080090ab6 0x2600080090cf6 0xbec13e801502dd)) (q (w 0x2c17e80010212 0x2a7c4b786ff0012 0x242af800b05fa 0x2641580018002) (w 0xa000c0010df9 0xa8400040038012 0x1602000c0110006 0xe04183970bd6))))) (q (q (q (q (w 0x532004c001037d 0x4541ab807f008a 0xfc354400b8002 0x47448a890d0536) (w 0x8fc0d980ed05da 0x5600082148023 0xd1a00bc0010025 0x4116401b8002)) (q (w 0x7e0008250803b 0x1bf2014c0010085 0xb94038402d8042 0xffc3064031859a) (w 0x415f83510726 0x1bfc1ff82110cfe 0x12a019c001089a 0x15fc01985b307fe))) (q (q (w 0xb422686ff0036 0x13dc053402d8d42 0xb600b802c8067 0x15fc0f0813301dd) (w 0x29ec30640358036 0x5c39a86e8806f 0x54381403b8dfe 0xb200ac01b0afe)) (q (w 0x2b4132403b8076 0x14c0c88a5d0532 0x7340b281db03aa 0xfe00080ed0302) (w 0xec020c11f0df9 0x126c38140458002 0x2cf4063858f0536 0x11e076856d05da)))) (q (q (q (w 0x6c0e6803f0dd2 0xfe01680450e0a 0x1bb2022c5df0035 0x114000811f002e) (w 0x14440198014808b 0xec01f80450036 0xdcc27c40158e0e 0x1c0c49e822b00e6)) (q (w 0xcc2019c31f0b16 0x162c2b6822b00e6 0xce00d8033092a 0x1a3437f839f15dd) (w 0xee0ad81570dfa 0xec38e811f0e49 0x1fa4000803302b6 0x402086fe8067))) (q (q (w 0x54019815b0077 0x12dc3814033805a 0xfe00d81f5008e 0xcc01f80110e09) (w 0x208a008c015005a 0x5c374401586b2 0x16ea008c011005b 0x400640338002)) (q (w 0x4436b400d8d42 0x40ee83708023 0x113c06b868c807f 0x1bf401d86e90016) (w 0x40ee80130036 0x2c4c588893a8017 0x1ba44f284f7042e 0x6c2b687030076)))))) (q (q (q (q (q (w 0x1c14000801306ae 0x2e008803f0016 0x1cc3d4835f0f55 0xee2c584750456) (w 0x1444000801b0032 0x1c0c18d87048083 0x4401f83570082 0x1ba4000801b0016)) (q (w 0x1ab2005c0010026 0x4634e86ab077e 0xb6a01fc0810015 0x2c0c0836503ba) (w 0xfc37e40418002 0x1041fe808f007f 0x10f416440418016 0x2874022c5430002))) (q (q (w 0x130c22686ff0b52 0x23a023c03f0016 0x2c023804987fa 0x940084047807e) (w 0x2c003844d0dfe 0x11c00d856d007e 0x3b40cd829a8023 0x7740f98036808f)) (q (w 0x11c391805b0d2a 0x1134076800b000e 0x44024800105da 0x1b5c020803f0016) (w 0xde226803e8023 0xff42d680450acd 0xdc00586e90dfe 0x266413440118022)))) (q (q (q (w 0x8ec0d181dd109e 0x4008800b0ab2 0x1c2440986fa8017 0x2c37d40118016) (w 0x4600e8010806f 0x5201fc7350dad 0x56227845f0892 0x2b2c38583f90bfd)) (q (w 0x1a8c00986eb0086 0x4438680010016 0x62c0ac40418016 0x1c2400f81e90a0e) (w 0x7e000827f0016 0x1bac021c2ed0401 0x7c000800b0026 0x2c38980410e22))) (q (q (w 0x10600082188027 0x382022c001040d 0x411d40498002 0x15600081788097) (w 0x4ea02dc0010311 0x4134405f8002 0x18e00080d080c3 0x9d2032c00104e1)) (q (w 0x410d40678002 0x1b600081e480d7 0xa32037c0010515 0x415b40718002) (w 0x1de00081f680eb 0xae203cc001023d 0x41ab407b8002 0x1fe000820c80fb))))) (q (q (q (q (w 0x9fa040c00103f5 0x412c40838002 0x2260008180810f 0x62045c00102fd) (w 0x41b140198002 0x23e0008370811b 0x362048c0010189 0x411240938002)) (q (w 0x63c215866c8003 0x1dac28084ff0586 0x224176856d08ea 0x266009801b039a) (w 0x26404dc0170d3d 0x1dc09840298052 0x4437f40998b52 0x17cc08180308147))) (q (q (w 0x3d2018c3f9092a 0x140427f87ad0586 0xf742b682ed0c2a 0x2960cd8561000a) (w 0x443ae86690e0d 0x2c00b80a5014f 0x6c01480a30062 0x9b41ae40298026)) (q (w 0xe3c1b982c30a76 0x66c49e82ed0f5a 0xa435040318ada 0x240cc40298e0a) (w 0x7e00f87028013 0x27fc312805b026d 0x69425b83f90206 0x10c00f405b8ab6)))) (q (q (q (w 0x16c37940a98052 0x28c00b80290152 0x16e00980050dfa 0x16e02d80a70145) (w 0xd4421580090bd1 0xdd43f18ad7160e 0x20416184cf09d2 0x2c176876b09ea)) (q (w 0x6942b6808308e6 0x1a9404d80098ab6 0x1aac00386af000a 0xa4009801f00b6) (w 0x7402187088027 0xa400980170dea 0x1bec015818e8027 0x6c17680110016))) (q (q (w 0x461eb8089039a 0x1bec00480310e05 0x4400d800b08ea 0x4600580228013) (w 0x14ec08d8a630a55 0x4200ec7ad0536 0x2c04c401f8012 0x7c38381cd0112)) (q (w 0x11c37e40238146 0x1c38182ed0026 0x2400f80230e0e 0x2636b8705005a) (w 0xd2c584819f00a1 0xb400484f705da 0x26ca009c70307ae 0x9b431985f5013e))))))) (q (q (q (q (q (q (w 0xd200fc5e90692 0x1444044801308e6 0x1fc38340138012 0x3fc00440238d42) (w 0x44009c02d0026 0x10fa014c7070023 0x1c0c03b81310b5a 0x6f4014800702f6)) (q (w 0x240058089006e 0x1c0a014c0130146 0x8c00380ed0b2a 0xa400886fd0e0e) (w 0x2600980a30012 0x1b5a008c3f901f9 0xc0c14a40098012 0x12c037806300ea))) (q (q (w 0x1f8a009c009011e 0x18200ac427002a 0x45400a86a7010e 0xdc2c5855f08ea) (w 0x5600980090032 0x70c00084490d4d 0x2c0448f80df05ca 0x162c2af8015047e)) (q (w 0x6401b822b00e6 0x87200ac0130012 0x171412f83a90856 0x1c8c50580298162) (w 0x4c004807d08ea 0xac1ea893a8057 0x18c400a894700aa 0x8ac30b861b0c06)))) (q (q (q (w 0x6423a858b00e6 0x560098009006e 0x12c03883771459 0x157c04880090abe) (w 0x5600a86a10012 0xea014c4750051 0xae00980090032 0xac11f81d10051)) (q (w 0x186c301863100aa 0x1cc11589470c2e 0x6423a80150b16 0x6c0098009006e) (w 0x2402286c08027 0x4c37e401580be 0x5600a80088027 0x4e01b81610025))) (q (q (w 0x444085806f001d 0x4c007c04b002a 0x1140ae40138012 0x562af811500d6) (w 0xf72014c0090dfa 0xa41eb80130016 0x26004800f002e 0x1bf437d80210d41)) (q (w 0x3e00487008017 0x1bfc374803f0015 0x24c3a080608017 0x4542af800d00da) (w 0x102006c6fb0012 0x2a009c0490116 0x2e37f86fd001a 0x1bfc00588130035))))) (q (q (q (q (w 0x70416e400b802e 0x2a00bc007001b 0xc0c151400b889a 0x4c4cd80630352) (w 0x9c04a40138096 0x1940338063031a 0x1bfa010c0090096 0x2cbc19b400b8016)) (q (w 0x28407383ab1162 0x46008800a804f 0x2474107801d0619 0xdd4176800b08ae) (w 0x1a9200ec56d167a 0xa60058079004a 0x802015c0110df9 0xc600d82ed0bfe))) (q (q (w 0xb9410084950079 0x424000808d0552 0x2c1fc804b0abe 0x2c1fc80310dae) (w 0xde2000c02b0036 0xac00d8305014a 0xc601480010e16 0x8f43b38087060d)) (q (w 0xd60058457061a 0x1c6c0c885991105 0xd4172807b0546 0xc41a780190202) (w 0xa4007802b0002 0x278c1a840018d42 0x242439781f90822 0x40c04283f90072)))) (q (q (q (w 0x3c00585f3065e 0x5c39940298022 0x5e00480110052 0x424014c0870259) (w 0xae00583f90dca 0xac00380850019 0x240058011002e 0x1ab414386ae801b)) (q (w 0x2c00086fd001a 0x5a43844001805a 0x27412d400d8016 0x103c23780b7051e) (w 0x7c100852b074e 0x2c22b801d127e 0x15b4161876b06ea 0xbb4000800f121a))) (q (q (w 0x403c86fa8003 0x1b5a000c00d0016 0x2a000c001002a 0x1bf4000800d809a) (w 0x14c114837a8003 0x38c00c8125061a 0x203415282e50552 0x1c12008c04b0aba)) (q (w 0x9437d40018002 0x1a84000800b000a 0x54011800a802b 0xbb42418254802b) (w 0x5e007800101da 0x4e00d80130dae 0x1a6c02e838f14f1 0xd3c00c801100e6)))))) (q (q (q (q (w 0x15b400b80c10026 0x3c00083d70036 0x363838015001a 0x163c14d849b0ed5) (w 0x4600082ed01da 0x4e000802f0e11 0xde200ac1730015 0xa200ec0011596)) (q (w 0x2c00284570eca 0x741a781010002 0x141eb80150d46 0x56000800d0026) (w 0x15b4007805d14f1 0xcc093401d8002 0x18fc01385bf00b2 0x28430e86170c96))) (q (q (w 0x8ac039801d000a 0x3c2b680c10032 0x5c36b80170002 0xb40068013002a) (w 0x39c02740058e0e 0x15c058400d81d6 0x2c4c00681250242 0x4169856d0182)) (q (w 0x1584011400d801e 0x25a007c0050016 0x44381401388ae 0x4fc46d80070dae) (w 0x14009800f0b52 0x14034800b0002 0x1c02387028023 0xbb40008011000a)))) (q (q (w 0x12000c6d7001e 0x1d7a000c00100d2 0x1e2b0800b08ae 0xd4408880950005) (w 0x841e88075028a 0x1a34537839f137a 0x4400c800d14ae 0x1bec2d48779000e)) (q (w 0x142ac800b04a6 0x1c1400280690002 0x24380801b1256 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h80 h92 h94 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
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
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689654 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u94 (R u85 Z1111 85) 94),Z2265,Z3488⟩,⟨(R u79 Z334 79),Z1296,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3866⟩,⟨(R u79 Z544 79),(R u79 Z1591 79),(R u63 Z2824 63),(R (R Z4106 u36 36) u100 100)⟩,⟨Z924,(R u101 Z2000 101),Z3166,Z924⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1169 85),Z2332,Z3546⟩,⟨(R u1 Z420 1),Z1385,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3928 u36 36) u100 100)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1735 u33 33) u36 36),Z2895,Z4133⟩,⟨Z956,(R Z2060 u100 100),Z3303,Z956⟩⟩,⟨⟨(R u65 Z116 65),Z1201,(R u78 Z2371 78),Z3661⟩,⟨(R Z484 u14 14),(R u85 Z1493 85),Z2682,Z4027⟩,⟨(R u94 (R u78 Z703 78) 94),(R (R Z1814 u97 97) u100 100),(R u121 Z2936 121),(R u94 (R u78 Z703 78) 94)⟩,⟨Z989,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322,Z989⟩⟩,⟨⟨(R Z165 u36 36),Z1226,(R Z2482 u111 111),Z3755⟩,⟨Z505,(R u94 (R u78 Z1546 78) 94),(R Z2776 u53 53),Z4058⟩,⟨(R (R Z800 u14 14) u15 15),(R u37 Z1914 37),Z3052,(R (R Z800 u14 14) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2200,Z3420,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R Z2273 u100 100),Z3496⟩,⟨(R u79 Z346 79),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2583,Z3901⟩,⟨Z548,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2842,(R (R Z4112 u36 36) u100 100)⟩,⟨Z929,Z2025,(R (R (R Z3183 u30 30) u58 58) u190 190),Z929⟩⟩,⟨⟨(R u65 Z68 65),Z1182,Z2343,Z3608⟩,⟨(R u65 Z447 65),(R Z1391 u92 92),Z2639,Z3932⟩,⟨(R (R Z612 u80 80) u92 92),Z1758,Z2907,Z4139⟩,⟨Z967,(R u57 Z2074 57),Z3307,Z967⟩⟩,⟨⟨(R u65 Z127 65),Z1214,(R u63 (R u47 Z2385 47) 63),Z3668⟩,⟨(R u78 Z491 78),(R u94 (R u78 Z1532 78) 94),Z2691,Z4035⟩,⟨(R (R u78 Z719 78) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2940 121),(R (R u78 Z719 78) u80 80)⟩,⟨Z1001,Z2154,Z3327,Z1001⟩⟩,⟨⟨Z178,(R u57 Z1242 57),(R (R Z2486 u80 80) u111 111),Z3769⟩,⟨Z520,(R u63 Z1557 63),Z2791,(R (R Z4067 u36 36) u100 100)⟩,⟨Z896,(R u101 Z1937 101),(R (R Z3102 u92 92) u122 122),Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2219 u111 111),Z3428,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),(R u37 Z2284 37),Z3506⟩,⟨(R Z400 u80 80),Z1355,(R Z2592 u122 122),Z3908⟩,⟨(R u79 Z555 79),(R u94 Z1636 94),Z2859,Z4117⟩,⟨Z936,(R Z2034 u36 36),(R u94 Z3193 94),Z936⟩⟩,⟨⟨Z88,Z1191,Z2356,Z3635⟩,⟨Z463,(R u21 Z1461 21),Z2644,Z3938⟩,⟨(R (R Z616 u80 80) u92 92),Z1782,(R u57 Z2923 57),Z4152⟩,⟨Z971,(R u121 Z2096 121),(R Z3311 u127 127),Z971⟩⟩,⟨⟨Z139,Z1218,(R u63 (R u47 Z2394 47) 63),Z3697⟩,⟨(R u78 Z497 78),(R u94 (R u78 Z1538 78) 94),Z2764,Z4046⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2944 121),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2167 u122 122),Z3359,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z191 u100 100),(R u57 Z1254 57),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816⟩,⟨Z532,(R u63 Z1566 63),(R Z2803 u117 117),Z4071⟩,⟨Z900,(R u37 Z1961 37),(R u57 Z3112 57),Z900⟩,⟨(R u21 Z1083 21),Z2250,Z3445,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1159 85),(R u101 Z2322 101),Z3522⟩,⟨(R Z405 u80 80),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2610,Z3915⟩,⟨Z565,Z1729,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4125⟩,⟨Z944,Z2051,(R u63 (R u47 Z3231 47) 63),Z944⟩⟩,⟨⟨(R u1 Z99 1),Z1196,Z2366,Z3644⟩,⟨Z475,(R u94 (R u85 Z1482 85) 94),Z2675,(R (R Z4022 u36 36) u100 100)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1808,(R u57 Z2927 57),(R u79 (R u78 Z645 78) 79)⟩,⟨Z981,(R Z2112 u97 97),Z3317,Z981⟩⟩,⟨⟨Z155,Z1222,(R u47 Z2437 47),Z3747⟩,⟨Z501,(R u94 (R u78 Z1542 78) 94),Z2768,Z4054⟩,⟨Z795,(R u37 Z1908 37),(R u121 Z3029 121),Z795⟩,⟨(R Z1040 u92 92),(R u47 Z2181 47),Z3412,(R Z1040 u92 92)⟩⟩,⟨⟨(R u78 Z288 78),(R u121 Z1271 121),Z2548,Z3823⟩,⟨(R u79 Z539 79),(R u79 Z1582 79),Z2812,Z4077⟩,⟨(R Z908 u17 17),(R u101 Z1985 101),(R u121 Z3138 121),(R Z908 u17 17)⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2256,Z3470,(R u94 (R u85 Z1107 85) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,Z2268,Z3491⟩,⟨(R u79 Z335 79),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u79 Z545 79),(R u79 Z1596 79),(R Z2829 u53 53),(R (R Z4107 u36 36) u100 100)⟩,⟨Z925,(R Z2009 u111 111),(R (R (R Z3179 u58 58) u64 64) u190 190),Z925⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),Z2335,Z3548⟩,⟨(R u1 Z421 1),(R Z1388 u92 92),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3929⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1755,Z2897,Z4134⟩,⟨(R Z957 u17 17),Z2064,Z3304,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),Z1202,(R u78 Z2373 78),Z3663⟩,⟨(R u78 Z486 78),(R u94 Z1527 94),Z2684,Z4030⟩,⟨(R u94 (R u78 Z705 78) 94),(R u37 Z1873 37),(R u121 Z2937 121),(R u94 (R u78 Z705 78) 94)⟩,⟨Z990,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323,Z990⟩⟩,⟨⟨Z172,Z1227,(R (R Z2483 u80 80) u111 111),Z3756⟩,⟨Z512,(R u94 Z1548 94),(R Z2777 u53 53),Z4061⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1932 101),(R Z3099 u122 122),(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1060 85),Z2205,Z3424,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),(R Z2274 u100 100),Z3500⟩,⟨Z371,(R (R Z1338 u92 92) u122 122),(R Z2588 u122 122),Z3902⟩,⟨(R u79 Z550 79),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2851,Z4114⟩,⟨(R Z930 u81 81),Z2026,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1187,Z2346,Z3610⟩,⟨Z455,(R Z1392 u92 92),Z2641,Z3933⟩,⟨(R Z613 u80 80),(R (R Z1760 u97 97) u100 100),Z2908,Z4141⟩,⟨Z968,(R u57 Z2080 57),Z3308,Z968⟩⟩,⟨⟨(R u65 Z128 65),Z1215,(R u47 Z2387 47),Z3670⟩,⟨(R u78 Z492 78),(R u94 Z1533 94),(R Z2696 u100 100),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u79 Z761 79),(R u101 Z1889 101),(R u121 Z2941 121),(R u79 Z761 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2158,Z3328,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z179,(R u57 Z1245 57),(R Z2487 u80 80),Z3773⟩,⟨Z521,Z1558,Z2792,Z4068⟩,⟨Z897,(R u101 Z1938 101),(R (R Z3104 u92 92) u122 122),Z897⟩,⟨Z1076,Z2220,Z3430,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R u47 (R u37 Z2287 37) 47),Z3517⟩,⟨(R Z401 u80 80),Z1358,(R Z2593 u122 122),Z3909⟩,⟨(R u79 Z556 79),Z1641,Z2863,Z4120⟩,⟨Z941,Z2045,Z3198,Z941⟩⟩,⟨⟨(R u1 Z90 1),Z1193,(R u78 Z2359 78),Z3637⟩,⟨Z469,(R (R Z1470 u30 30) u157 157),Z2645,Z4017⟩,⟨(R (R Z617 u80 80) u92 92),Z1785,(R u57 Z2924 57),Z4162⟩,⟨Z972,(R u121 Z2100 121),(R Z3312 u127 127),Z972⟩⟩,⟨⟨Z141,Z1219,(R u63 (R u47 Z2399 47) 63),Z3701⟩,⟨(R u78 Z498 78),(R u94 Z1539 94),Z2765,Z4048⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z1905,(R (R u121 Z2945 121) u122 122),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨(R Z1036 u92 92),(R Z2168 u122 122),Z3372,(R Z1036 u92 92)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1256 u17 17),(R u121 Z2516 121),Z3817⟩,⟨(R Z533 u15 15),(R u63 Z1571 63),(R Z2804 u117 117),Z4072⟩,⟨Z901,(R u47 (R u37 Z1969 37) 47),(R u63 (R u57 Z3117 57) 63),Z901⟩,⟨(R u85 Z1103 85),Z2252,Z3446,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1166 85),(R Z2325 u111 111),Z3524⟩,⟨(R u1 Z408 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2613,Z3916⟩,⟨Z566,Z1730,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4126⟩,⟨Z945,Z2052,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z945⟩⟩,⟨⟨(R u1 Z102 1),Z1197,Z2367,Z3645⟩,⟨Z479,(R u85 Z1484 85),Z2677,Z4023⟩,⟨(R u79 (R u78 Z647 78) 79),Z1809,(R u57 Z2928 57),(R u79 (R u78 Z647 78) 79)⟩,⟨Z982,Z2117,Z3318,Z982⟩⟩,⟨⟨Z158,Z1223,(R u47 Z2439 47),Z3749⟩,⟨(R u78 Z502 78),(R u94 (R u78 Z1543 78) 94),Z2769,Z4055⟩,⟨Z796,(R u37 Z1910 37),(R u121 Z3039 121),Z796⟩,⟨(R Z1041 u92 92),(R u47 Z2188 47),Z3413,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1274 121),Z2551,Z3824⟩,⟨Z541,Z1584,(R u63 Z2814 63),(R (R Z4103 u36 36) u100 100)⟩,⟨Z920,(R u101 Z1987 101),(R u121 Z3150 121),Z920⟩,⟨(R u85 Z1108 85),Z2259,Z3471,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),(R Z2270 u100 100),Z3493⟩,⟨(R u79 Z343 79),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3895⟩,⟨Z546,Z1606,Z2838,(R (R Z4110 u36 36) u100 100)⟩,⟨Z927,Z2011,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z927⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),Z2340,Z3551⟩,⟨(R Z429 u137 137),(R Z1389 u92 92),Z2630,Z3930⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1756,Z2900,Z4137⟩,⟨(R Z959 u17 17),(R u57 Z2067 57),Z3305,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),Z1206,(R u78 Z2374 78),Z3665⟩,⟨Z488,(R u94 (R u78 Z1529 78) 94),Z2686,Z4032⟩,⟨(R u78 Z715 78),(R u37 Z1875 37),(R u121 Z2938 121),(R u78 Z715 78)⟩,⟨Z992,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325,Z992⟩⟩,⟨⟨Z173,Z1235,(R (R Z2484 u80 80) u111 111),Z3757⟩,⟨Z515,Z1553,(R Z2778 u53 53),Z4062⟩,⟨Z883,(R u101 Z1934 101),(R (R Z3100 u92 92) u122 122),Z883⟩,⟨(R u85 Z1062 85),(R Z2217 u111 111),Z3425,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1141 21),(R Z2275 u100 100),Z3501⟩,⟨(R Z375 u136 136),Z1341,(R Z2589 u122 122),(R (R Z3906 u36 36) u100 100)⟩,⟨(R u79 Z551 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2856 u117 117) u127 127),Z4115⟩,⟨(R Z932 u81 81),Z2031,Z3186,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1188,(R Z2351 u14 14),Z3613⟩,⟨Z459,Z1393,Z2642,Z3936⟩,⟨(R (R Z614 u80 80) u92 92),(R (R Z1761 u97 97) u100 100),Z2910,Z4144⟩,⟨Z969,(R Z2086 u33 33),Z3309,Z969⟩⟩,⟨⟨(R u65 Z129 65),Z1216,(R u63 (R u47 Z2388 47) 63),Z3690⟩,⟨Z495,(R u94 (R u78 Z1536 78) 94),(R Z2699 u100 100),Z4039⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1891 101),(R u121 Z2942 121),(R (R u79 Z771 79) u80 80)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2164 u122 122),Z3351,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z181,(R u57 Z1248 57),Z2488,Z3810⟩,⟨Z522,(R u63 Z1560 63),Z2797,Z4069⟩,⟨Z898,(R u101 Z1939 101),(R u63 (R u57 Z3106 57) 63),Z898⟩,⟨(R u21 Z1077 21),(R Z2221 u111 111),Z3441,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1156 85),(R u47 (R u37 Z2290 37) 47),Z3519⟩,⟨(R Z403 u80 80),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2594,Z3911⟩,⟨(R u79 Z557 79),(R (R Z1657 u80 80) u92 92),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4122⟩,⟨Z942,Z2046,(R Z3205 u122 122),Z942⟩⟩,⟨⟨(R u1 Z91 1),Z1194,(R u78 Z2362 78),Z3639⟩,⟨Z473,(R u94 (R u85 Z1475 85) 94),Z2646,Z4018⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1787 u33 33) u36 36),(R u57 Z2925 57),Z4163⟩,⟨Z979,(R u121 Z2102 121),(R Z3314 u127 127),Z979⟩⟩,⟨⟨Z146,Z1220,(R u47 (R Z2404 u15 15) 47),Z3742⟩,⟨Z499,(R u94 (R u78 Z1540 78) 94),Z2766,Z4050⟩,⟨(R (R u79 Z776 79) u111 111),(R u37 Z1906 37),(R u121 Z3027 121),(R (R u79 Z776 79) u111 111)⟩,⟨(R Z1037 u92 92),(R Z2169 u122 122),Z3376,(R Z1037 u92 92)⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1265 121),Z2541,Z3820⟩,⟨(R Z534 u15 15),(R Z1574 u15 15),Z2806,Z4075⟩,⟨Z903,(R u47 (R u37 Z1972 37) 47),(R u63 (R u57 Z3118 57) 63),Z903⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2253,Z3449,(R u94 (R u85 Z1104 85) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1167 85),Z2329,Z3525⟩,⟨(R u1 Z414 1),Z1378,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3924⟩,⟨Z567,Z1732,Z2887,Z4129⟩,⟨Z946,Z2053,Z3301,Z946⟩⟩,⟨⟨(R u1 Z103 1),Z1199,(R u78 Z2368 78),Z3649⟩,⟨(R Z480 u14 14),(R u85 Z1488 85),Z2678,Z4025⟩,⟨(R u79 (R u78 Z648 78) 79),Z1811,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z983 u81 81),Z2135,Z3319,(R Z983 u81 81)⟩⟩,⟨⟨(R Z163 u36 36),Z1224,(R u47 Z2444 47),Z3752⟩,⟨(R u78 Z503 78),(R u94 Z1544 94),Z2770,Z4056⟩,⟨Z797,(R u37 Z1911 37),(R u121 Z3040 121),Z797⟩,⟨(R u21 Z1044 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3417,(R u21 Z1044 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u121 Z1277 121),Z2560,Z3825⟩,⟨Z542,(R u79 Z1585 79),(R u63 Z2815 63),(R (R Z4104 u36 36) u100 100)⟩,⟨Z922,(R u101 Z1996 101),(R (R Z3155 u117 117) u127 127),Z922⟩,⟨(R u85 Z1109 85),Z2261,Z3473,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R Z2271 u100 100),Z3495⟩,⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2579,Z3900⟩,⟨Z547,Z1614,Z2839,(R (R Z4111 u36 36) u100 100)⟩,⟨Z928,Z2019,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z928⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2341,Z3560⟩,⟨(R u65 Z434 65),(R Z1390 u92 92),Z2636,Z3931⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1757,Z2906,Z4138⟩,⟨(R Z962 u17 17),(R u57 Z2070 57),Z3306,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1213,(R u47 Z2383 47),Z3666⟩,⟨Z489,(R u94 Z1530 94),Z2688,Z4034⟩,⟨(R u94 (R u78 Z716 78) 94),(R u37 Z1879 37),(R u121 Z2939 121),(R u94 (R u78 Z716 78) 94)⟩,⟨Z995,Z2145,Z3326,Z995⟩⟩,⟨⟨Z175,(R u57 Z1239 57),(R (R Z2485 u80 80) u111 111),Z3765⟩,⟨Z516,Z1554,Z2790,Z4063⟩,⟨Z894,(R u101 Z1936 101),(R (R Z3101 u92 92) u122 122),Z894⟩,⟨(R u85 Z1066 85),(R Z2218 u111 111),Z3427,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),(R u47 (R u37 Z2278 37) 47),Z3505⟩,⟨(R Z376 u136 136),Z1352,(R Z2591 u122 122),Z3907⟩,⟨Z554,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2858 u117 117) u127 127),Z4116⟩,⟨(R Z934 u81 81),(R Z2033 u36 36),Z3192,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),Z1189,(R Z2353 u14 14),Z3632⟩,⟨Z462,(R u21 Z1458 21),Z2643,Z3937⟩,⟨(R Z615 u92 92),Z1765,Z2911,Z4151⟩,⟨Z970,(R u121 Z2093 121),Z3310,Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1217,(R u63 (R u47 Z2390 47) 63),Z3696⟩,⟨(R u78 Z496 78),(R u94 Z1537 94),Z2753,Z4041⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u101 Z1895 101),(R u121 Z2943 121),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2166 u122 122),Z3353,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z184,(R u57 Z1251 57),(R u57 Z2490 57),Z3811⟩,⟨Z528,(R u63 Z1562 63),(R Z2802 u117 117),Z4070⟩,⟨Z899,(R u47 (R u37 Z1960 37) 47),(R u57 Z3111 57),Z899⟩,⟨(R u21 Z1080 21),(R Z2222 u111 111),Z3443,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1157 85),(R u101 Z2307 101),Z3521⟩,⟨(R Z404 u80 80),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2606,Z3914⟩,⟨Z558,Z1712,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4124⟩,⟨Z943,Z2047,(R u63 (R u47 Z3227 47) 63),Z943⟩⟩,⟨⟨(R u1 Z92 1),Z1195,(R u78 Z2365 78),Z3641⟩,⟨Z474,(R u94 (R u85 Z1481 85) 94),Z2674,Z4019⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1788 u33 33) u36 36),(R u57 Z2926 57),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z980,(R u121 Z2106 121),(R Z3315 u127 127),Z980⟩⟩,⟨⟨Z149,Z1221,Z2435,Z3746⟩,⟨Z500,(R u94 Z1541 94),Z2767,(R (R Z4053 u36 36) u100 100)⟩,⟨Z794,(R u37 Z1907 37),(R u121 Z3028 121),Z794⟩,⟨Z1038,Z2170,Z3384,Z1038⟩⟩,⟨⟨(R u78 Z287 78),(R u121 Z1268 121),Z2547,Z3821⟩,⟨(R Z538 u15 15),Z1580,(R u63 Z2811 63),Z4076⟩,⟨(R Z906 u17 17),(R u47 (R u37 Z1973 37) 47),(R u121 Z3137 121),(R Z906 u17 17)⟩,⟨(R u85 Z1106 85),Z2255,Z3469,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1168 85),Z2330,Z3545⟩,⟨(R u1 Z417 1),Z1381,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3925⟩,⟨Z576,(R (R Z1734 u33 33) u36 36),Z2894,Z4131⟩,⟨Z954,Z2057,Z3302,Z954⟩⟩,⟨⟨(R u1 Z104 1),Z1200,(R u78 Z2370 78),Z3651⟩,⟨(R Z481 u14 14),(R u85 Z1490 85),Z2680,Z4026⟩,⟨(R u78 Z702 78),(R (R Z1813 u97 97) u100 100),(R u121 Z2935 121),(R u78 Z702 78)⟩,⟨(R Z985 u81 81),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321,(R Z985 u81 81)⟩⟩,⟨⟨(R Z164 u36 36),Z1225,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u78 Z504 78),(R u94 (R u78 Z1545 78) 94),Z2771,Z4057⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1913 37),(R u121 Z3041 121),(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1046 21),Z2198,Z3418,(R u21 Z1046 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1288,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3854⟩,⟨(R u79 Z543 79),(R u79 Z1587 79),(R u63 Z2823 63),(R (R Z4105 u36 36) u100 100)⟩,⟨Z923,(R u101 Z1997 101),Z3158,Z923⟩,⟨(R u94 (R u85 Z1110 85) 94),Z2262,Z3475,(R u94 (R u85 Z1110 85) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
