import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 55530236715013) (lf 1071983720075411622)) (node (node (lf 22541666230281) (lf 10469228572) (lf 22541666230281) (lf 22541666230281)) (lf 1532079) (lf 1053962173398220994) (lf 17181909176)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 117112082825364) (lf 3277077)) (node (node (lf 12416393365) (lf 15772221512) (lf 12416393365) (lf 12416393365)) (lf 16845889723) (lf 69825498701911) (lf 3408193))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 8412670172895966150788) (lf 15906676909)) (node (node (lf 7379454317793297612932) (lf 139648446742556) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11611185293) (lf 7449747535) (lf 1720444884832075870)) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 14430150809) (lf 3440927)) (node (node (lf 103914654638235) (lf 16644751446) (lf 103914654638235) (lf 103914654638235)) (lf 103916399665309) (lf 140202833862871) (lf 3424585))) (node (node (node (lf 13221666949) (lf 9663922192) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 127008023109831) (lf 140203773452495)) (node (node (lf 96216999387271) (lf 2031646) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 53331750363153) (lf 141304358969569)) (node (node (lf 47830836387863) (lf 123157516910646) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091735) (lf 1008923978503880856) (lf 3522857)) (node (node (lf 88521223381137) (lf 139653412798566) (lf 88521223381137) (lf 88521223381137)) (lf 34638576148511) (lf 106993846205060452603936802) (lf 3490133))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 14027399367) (lf 140753327751344)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 6107619411) (lf 3490053)) (node (node (lf 118209782145171) (lf 15302418532) (lf 118209782145171) (lf 118209782145171)) (lf 101716973658265) (lf 6510305309) (lf 3473717)) (node (lf 55528357437477) (lf 21475344432) (lf 125909249589412) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (lf 6641602578041397330052) (lf 97926681079912863791333380) (lf 876643)) (node (node (lf 79791760605864921497911300) (lf 98966515908636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064430754) (lf 630853) (lf 1007675)) (node (node (lf 29138736029701) (lf 109962437656616) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 3375385)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 69825498701855) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (lf 88859811120685952352403462) (lf 56630687899719) (lf 1957999)) (node (node (lf 9887797121271134789636) (lf 12080021534) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433647) (lf 7449862223) (lf 14093884496544365527102)) (node (node (lf 99516071190661) (lf 123157382692916) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 16711868617) (lf 3227941)) (node (node (lf 846764701413228692) (lf 15033262176) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916332482716) (lf 1008928926708973774) (lf 3162443))) (node (node (node (lf 1006706695) (lf 98965710602256) (lf 1006706695) (lf 1006706695)) (lf 22542605918217) (lf 7896134315035445444742) (lf 16040960177)) (node (node (lf 10035244958226898321416) (lf 12080021539) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16040583343) (lf 14027448521) (lf 3162371)) (node (node (lf 30238650327059) (lf 15772074038) (lf 30238650327059) (lf 30238650327059)) (lf 105015642742935) (lf 1117015867118911640) (lf 3260715)) (node (node (lf 1335331) (lf 17047576702) (lf 1335331) (lf 1335331)) (lf 69823216607263) (lf 59930162520101) (lf 3424599))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 828755251310133384) (lf 936859236700815496) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 15301640227) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 797232803100295312) (lf 14698586323) (lf 3383707)) (node (node (lf 963870386017198214) (lf 1597547) (lf 963870386017198214) (lf 963870386017198214)) (lf 833265998702641304) (lf 794701) (lf 3408183)) (node (lf 55528894341157) (lf 581699) (lf 61029808136231) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 125907571875973) (lf 1925347)) (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 15906513101) (lf 17114816731)) (node (node (lf 46732801122309) (lf 125355600674856) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136010772) (lf 14967038151) (lf 3490073)) (node (node (lf 120407060603027) (lf 15772319828) (lf 120407060603027) (lf 120407060603027)) (lf 4094124085) (lf 69825364418639) (lf 3293509))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 47834057990151) (lf 69826438094895)) (node (node (lf 112710479093893) (lf 13422362654) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 14966972615) (lf 140204578824415)) (node (node (lf 117110136348821) (lf 15772057652) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036711974) (lf 15101239449) (lf 3227943)) (node (node (lf 52231030431771) (lf 126459138850916) (lf 52231030431771) (lf 52231030431771)) (lf 4228341791) (lf 193520556818512) (lf 3293515))) (node (node (node (lf 2617368583) (lf 117657408552976) (lf 2617368583) (lf 2617368583)) (lf 1333088032240467976) (lf 44535120453641) (lf 17248919729)) (node (node (lf 97317584773261) (lf 548899) (lf 97317584773261) (lf 97317584773261)) (lf 3288719377) (lf 14027432081) (lf 3252619)) (node (node (lf 47830836371463) (lf 13423370312) (lf 47830836371463) (lf 47830836371463)) (lf 855785096552431766) (lf 6376087635) (lf 3457327)) (node (lf 811043) (lf 105015844192430) (lf 1603340847750594596) (lf 3178845))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 483375) (lf 1695949) (lf 2056419)) (node (node (lf 14161207443) (lf 876579) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 14698569875) (lf 3293453)) (node (node (lf 153933305790484) (lf 17046683715) (lf 153933305790484) (lf 153933305790484)) (lf 4094124059) (lf 696349) (lf 3522871)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 1612349146650951718) (lf 3506533)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 30239321546759) (lf 125908377182341) (lf 7315693613)) (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 1062963875027648652) (lf 1007725)) (node (node (lf 86321931657363) (lf 16644374568) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 999917328870719638) (lf 3277083)) (node (node (lf 1946378261) (lf 125358687682646) (lf 1946378261) (lf 1946378261)) (lf 4094009373) (lf 105784551419033653416149022) (lf 3293511))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 127007486189767) (lf 16040911055)) (node (node (lf 43432789811215) (lf 15301640222) (lf 43432789811215) (lf 43432789811215)) (lf 91277957943850287122137102) (lf 53331750412361) (lf 1153061709118423230)) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579116744491030) (lf 16711950537) (lf 3408169)) (node (node (lf 10551960965571011592206) (lf 139653278580836) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8523341879) (lf 15101206689) (lf 3211601))) (node (node (node (lf 4765048839) (lf 139647641436176) (lf 4765048839) (lf 4765048839)) (lf 101716168335525) (lf 1477220814650114056) (lf 140753462198448)) (node (node (lf 7674638256168252850316) (lf 13422362659) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215841098488869093392) (lf 1728595) (lf 3326211)) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614297269) (lf 16846119067) (lf 3326257)) (node (lf 1859747) (lf 175926021685296) (lf 125909316706469) (lf 3375457))) (node (node (node (lf 13745036271621) (lf 10201423896) (lf 13745036271621) (lf 13745036271621)) (lf 1417379) (lf 1695939) (lf 1859763)) (node (node (lf 1220629) (lf 2031651) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 1531270608053633044) (lf 3457297)) (node (node (lf 10268893333) (lf 123158724870216) (lf 10268893333) (lf 10268893333)) (lf 12685107355) (lf 53332690034775) (lf 3522875)) (node (lf 125905692598437) (lf 46734412161093) (lf 130857387704518) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 55531042086981) (lf 1925227)) (node (node (lf 40133852274697) (lf 10469269532) (lf 40133852274697) (lf 40133852274697)) (lf 1925295) (lf 1679437) (lf 2056315)) (node (node (lf 15944596496389) (lf 100066832859176) (lf 15944596496389) (lf 15944596496389)) (lf 6863008549520194945170) (lf 1761367) (lf 3326229)) (node (node (lf 10805780617) (lf 16644636744) (lf 10805780617) (lf 10805780617)) (lf 12550824091) (lf 53332690001951) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 1630279) (lf 15906480301)) (node (node (lf 7379454317793767399558) (lf 286750) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15906218149) (lf 5436465167) (lf 1720444884832075838)) (node (node (lf 86321931657349) (lf 109963242962996) (lf 86321931657349) (lf 86321931657349)) (lf 828761849185206420) (lf 15101255881) (lf 3490079)) (node (node (lf 103914386186381) (lf 139652339056726) (lf 103914386186381) (lf 103914386186381)) (lf 103915996946589) (lf 140202833862863) (lf 3457353))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 118211393151111) (lf 9372022478413690945710)) (node (node (lf 113261375774854) (lf 17046683678) (lf 113261375774854) (lf 113261375774854)) (lf 12819226791) (lf 12396644407632502292552) (lf 17249067233)) (node (node (lf 30238247673863) (lf 125356540198966) (lf 30238247673863) (lf 30238247673863)) (lf 101717107859607) (lf 1117015867253227672) (lf 3162411)) (node (node (lf 123705863938201) (lf 2031723) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705591) (lf 15504023779) (lf 3539285))) (node (node (node (lf 10134610055) (lf 92369177608216) (lf 10134610055) (lf 10134610055)) (lf 6789194545579406164104) (lf 13490512009) (lf 1007715)) (node (node (lf 1812111379) (lf 14362632278) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 5839151123) (lf 3514795)) (node (node (lf 118209782145159) (lf 15435874371) (lf 118209782145159) (lf 118209782145159)) (lf 136901614280873) (lf 745557) (lf 3506485)) (node (lf 29139809902597) (lf 21475328048) (lf 1062975421309026468) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855906) (lf 97926681115943859833552900) (lf 1007723)) (node (node (lf 84122371432583) (lf 100066027552796) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 7315497029) (lf 8523833435)) (node (node (lf 46730922074117) (lf 116559507521576) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136125460) (lf 1540278906820018198) (lf 3408153)) (node (node (lf 10404369013426501156891) (lf 125358553464916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124085) (lf 69825364451415) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 100617059377319) (lf 47833655336967) (lf 69826438291535)) (node (node (lf 86321394720901) (lf 12214255646) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 7449731087) (lf 141304358985951)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 34638307680295) (lf 16711868569) (lf 3309861)) (node (node (lf 846764701413228684) (lf 15772418144) (lf 846764701413228684) (lf 846764701413228684)) (lf 103915929829532) (lf 1144037465621479630) (lf 3195211))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 8486430125394151096454) (lf 17248936145)) (node (node (lf 10035389073414974177288) (lf 12080930868) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 8781505959783715618958) (lf 15101206735) (lf 3187075)) (node (node (lf 47830836371475) (lf 16644489270) (lf 47830836371475) (lf 47830836371475)) (lf 855785096552530086) (lf 1794139) (lf 3309867)) (node (node (lf 303139) (lf 17047683198) (lf 303139) (lf 303139)) (lf 96114251522628260181950494) (lf 55531981545509) (lf 3473751))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (lf 828759099802173576) (lf 647235) (lf 811059)) (node (node (lf 10134659219) (lf 15302156388) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14295916691) (lf 3178761)) (node (node (lf 1253401) (lf 1925315) (lf 1253401) (lf 1253401)) (lf 1116994424628641944) (lf 6510190621) (lf 3424567)) (node (lf 55528894275589) (lf 680003) (lf 1612349146651181126) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 125908377247941) (lf 2056427)) (node (node (lf 84122371432581) (lf 116558702215196) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 15906480325) (lf 17114816699)) (node (node (lf 83417800140907063963435012) (lf 126455112319016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916265447603) (lf 14967038103) (lf 3522841)) (node (node (lf 120409073885339) (lf 16644735060) (lf 120409073885339) (lf 120409073885339)) (lf 4094074925) (lf 52232641437727) (lf 3342661))) (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875314855) (lf 56630687883271) (lf 13503516619794991923246)) (node (node (lf 112711552966797) (lf 14227767326) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 16040714439) (lf 140203773386943)) (node (node (lf 117110136283269) (lf 16644472884) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036711958) (lf 16711852233) (lf 3309863)) (node (node (lf 52228882882575) (lf 15301697636) (lf 52228882882575) (lf 52228882882575)) (lf 8523341883) (lf 15101321425) (lf 3342667))) (node (node (node (lf 4764852231) (lf 123154966773776) (lf 4764852231) (lf 4764852231)) (lf 1333091880732508168) (lf 44535120437257) (lf 15906513073)) (node (node (lf 6493974569610265067656) (lf 1597475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 15101206729) (lf 3260675)) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 6376087579) (lf 3178801)) (node (lf 1351843) (lf 139650796044470) (lf 1603336999258325028) (lf 3342685))) (node (node (node (lf 22541666164743) (lf 123155503644696) (lf 22541666164743) (lf 22541666164743)) (lf 876591) (lf 1679555) (lf 2056403)) (node (node (lf 12013756563) (lf 1925155) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 8043744303020015894674) (lf 3211535)) (node (node (lf 1261021641035644936) (lf 17047249022) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 94905178124558541550665754) (lf 630813) (lf 3359035)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 13208364209366475784230) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 7822338331541218279556) (lf 7315497005)) (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 1695823) (lf 892989)) (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 15101255893) (lf 3293467)) (node (node (lf 4093878293) (lf 126458199326806) (lf 4093878293) (lf 4093878293)) (lf 499757) (lf 105785658228184424664121374) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 113812943986823) (lf 16040911023)) (node (node (lf 43433863536647) (lf 15435874334) (lf 43433863536647) (lf 43433863536647)) (lf 11879702695) (lf 44535523123217) (lf 1153061708313116862)) (node (node (lf 47830433718291) (lf 109963377180726) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957927) (lf 15101141145) (lf 3424553)) (node (node (lf 10551960982613777399830) (lf 15435915366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4228243487) (lf 1153045214564843680) (lf 3375445))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 92919941079177) (lf 1477224663142154248) (lf 130857723101360)) (node (node (lf 7674638256168252850312) (lf 13423108168) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 5839167571) (lf 3350935)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 1126021967331868826) (lf 3375413)) (node (lf 1351717) (lf 175926021685296) (lf 130307497435301) (lf 3408225))) (node (node (node (lf 22541666164741) (lf 15771828248) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 1794255) (lf 1728691)) (node (node (lf 15944596496403) (lf 2031779) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 14295916741) (lf 3358995)) (node (node (lf 10805780631) (lf 125357748158536) (lf 10805780631) (lf 10805780631)) (lf 16845873339) (lf 69825498701915) (lf 3277119)) (node (lf 99517145063557) (lf 55530505183301) (lf 130857387704486) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 55531042021381) (lf 893035)) (node (node (lf 40134926016521) (lf 10940022812) (lf 40134926016521) (lf 40134926016521)) (lf 1532067) (lf 5436448837) (lf 1040507)) (node (node (lf 29139004497941) (lf 11274838056) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 52232641372183) (lf 3211543)) (node (node (lf 12416393353) (lf 139651399532616) (lf 12416393353) (lf 12416393353)) (lf 16845856923) (lf 69825498701903) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 47834058006599) (lf 130307497500845)) (node (node (lf 7379454317793767399556) (lf 1335326) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15906349229) (lf 6375989319) (lf 1720444884831944766)) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 16711950551) (lf 3522847)) (node (node (lf 88521223348365) (lf 125359358771296) (lf 88521223348365) (lf 88521223348365)) (lf 103916332548268) (lf 140202699612375) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 10939924496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 127007486173319) (lf 17248936173)) (node (node (lf 1187857) (lf 11274616867) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 12396576851988690042896) (lf 17249018081)) (node (node (lf 47830433718279) (lf 126456051843126) (lf 47830433718279) (lf 47830433718279)) (lf 105015642841255) (lf 1117010369560772760) (lf 3195179)) (node (node (lf 123705863938193) (lf 2031851) (lf 123705863938193) (lf 123705863938193)) (lf 69823216672815) (lf 8634112179769926238370) (lf 3359063))) (node (node (node (lf 11208351879) (lf 98966247473176) (lf 11208351879) (lf 11208351879)) (lf 828759099802173604) (lf 14027399365) (lf 1007699)) (node (node (lf 1812127763) (lf 15033172003) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 6107586579) (lf 3522821)) (node (node (lf 963853893275631750) (lf 15436636262) (lf 963853893275631750) (lf 963853893275631750)) (lf 136901614280857) (lf 745501) (lf 3522869)) (node (lf 55528894308389) (lf 1597507) (lf 129757741613220) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 125907840344261) (lf 1941739)) (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 893005) (lf 8523833403)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 3424537)) (node (node (lf 10404369013426366930962) (lf 126458065109076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124061) (lf 52232909938719) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 56629748359175) (lf 69826438291503)) (node (node (lf 95118293082253) (lf 548894) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 100949364644900102929432590) (lf 141304358985919)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 30239992635415) (lf 15101239497) (lf 3326245)) (node (node (lf 846763051944411276) (lf 16644833376) (lf 846763051944411276) (lf 846763051944411276)) (lf 1564735) (lf 1843297) (lf 3244363))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 1646665) (lf 17248936113)) (node (node (lf 10035389090457605734408) (lf 12214255651) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1450033) (lf 14027432137) (lf 3195139)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530070) (lf 778331) (lf 3326251)) (node (lf 319523) (lf 140200551866551) (lf 59930162274341) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 109961363914776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 828759099802157192) (lf 745551) (lf 679987)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 14698602707) (lf 3178765)) (node (node (lf 13745439023113) (lf 2031683) (lf 13745439023113) (lf 13745439023113)) (lf 1116994424494424216) (lf 794653) (lf 3473719)) (node (lf 88253503491431971867082756) (lf 811075) (lf 1612349146651181094) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 117111747289221) (lf 1941613)) (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 13758931085) (lf 16846119099)) (node (node (lf 83418980732527781374738436) (lf 11275165736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996995749) (lf 14430036119) (lf 3162395)) (node (node (lf 119859250946194) (lf 139652204838996) (lf 119859250946194) (lf 119859250946194)) (lf 4094074909) (lf 69825364418591) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 98531217785703672605851654) (lf 13503584176538449985582)) (node (node (lf 1171471) (lf 14362001438) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 16040845519) (lf 1153061709118554334)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 14295834777) (lf 3326247)) (node (node (lf 52231030431767) (lf 15772450916) (lf 52231030431767) (lf 52231030431767)) (lf 4228309039) (lf 15101321377) (lf 3440975))) (node (node (node (lf 2617434119) (lf 9664552976) (lf 2617434119) (lf 2617434119)) (lf 1333091880732491784) (lf 1477224663142154308) (lf 17248690353)) (node (node (lf 7674566190327676371080) (lf 1335363) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702993) (lf 14027399313) (lf 3293443)) (node (node (lf 47832446984199) (lf 14228676692) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974313) (lf 14967070931) (lf 3211569)) (node (lf 1368227) (lf 139650796044462) (lf 13134568224772871192612) (lf 3211615))) (node (node (node (lf 40133852209159) (lf 125354526933016) (lf 40133852209159) (lf 40133852209159)) (lf 10994736881380318609442) (lf 1794253) (lf 2056371)) (node (node (lf 14161240211) (lf 1335403) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 1744981) (lf 3293455)) (node (node (lf 153933305790472) (lf 116561655005256) (lf 153933305790472) (lf 153933305790472)) (lf 12819341499) (lf 12839366270349736509468) (lf 3391803)) (node (lf 99517413531813) (lf 1859779) (lf 127008828350631) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 56627600613383) (lf 8412634141899923931268) (lf 13429720636300764741676)) (node (node (lf 110512261243017) (lf 10469859356) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 5436465223) (lf 208915397443644)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14430150857) (lf 3326235)) (node (node (lf 4093878285) (lf 14362173526) (lf 4093878285) (lf 4093878285)) (lf 499741) (lf 105785658223678075989245982) (lf 3375433))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 127008023060679) (lf 17114718415)) (node (node (lf 43433863667727) (lf 876574) (lf 43433863667727) (lf 43433863667727)) (lf 12819243183) (lf 53331750412305) (lf 1148555359906676926)) (node (node (lf 17044108140551) (lf 116560447045686) (lf 17044108140551) (lf 17044108140551)) (lf 101717107957911) (lf 16711950489) (lf 3457321)) (node (node (lf 10551960982613777399822) (lf 15772467302) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8523341871) (lf 1859683) (lf 3391829))) (node (node (node (lf 10134560903) (lf 10200793112) (lf 10134560903) (lf 10134560903)) (lf 101716705222823) (lf 1477224663142137864) (lf 1153052362329948336)) (node (node (lf 7674638256168252833928) (lf 14227767331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 6107603027) (lf 3416479)) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297257) (lf 6510305365) (lf 3391797)) (node (lf 29140078370853) (lf 21475344444) (lf 129757741859012) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 16644243480) (lf 40133852209157) (lf 40133852209157)) (lf 1925293) (lf 1925327) (lf 137454121795762)) (node (node (lf 29138736029715) (lf 17046683683) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 14295916693) (lf 3178773)) (node (node (lf 12416393367) (lf 126457259802696) (lf 12416393367) (lf 12416393367)) (lf 12819325107) (lf 53332690034719) (lf 3350935)) (node (lf 125906229469349) (lf 55531042054213) (lf 127008761233574) (lf 3506535))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (lf 125906229436549) (lf 97926090784102505085681668) (lf 909419)) (node (node (lf 40134926082057) (lf 92369446043676) (lf 40134926082057) (lf 40134926082057)) (lf 1925307) (lf 663629) (lf 1007707)) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 1540282755446358086) (lf 3293463)) (node (node (lf 6789122479188201341064) (lf 117661971955796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9224227824150620029082) (lf 53332689936415) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 56630151028807) (lf 1067481769849749676)) (node (node (lf 9887797121271134814221) (lf 11274616862) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906218125) (lf 7449731143) (lf 1720444884026638398)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 15101255833) (lf 3178789)) (node (node (lf 720662262378037388) (lf 126458870415456) (lf 720662262378037388) (lf 720662262378037388)) (lf 103916332548252) (lf 140202699579599) (lf 3539273))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 127008023044231) (lf 16040960209)) (node (node (lf 44533509398537) (lf 11275624488) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 12396644407632502292496) (lf 141304291852512)) (node (node (lf 47832447000599) (lf 12214689846) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 1117015867253129368) (lf 3244331)) (node (node (lf 123156108083344) (lf 17046683755) (lf 123156108083344) (lf 123156108083344)) (lf 69823216672799) (lf 1876069) (lf 3408215))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 14027399305) (lf 1007667)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 11879653521) (lf 14430150867) (lf 3547567)) (node (node (lf 963870386017198226) (lf 1925187) (lf 963870386017198226) (lf 963870386017198226)) (lf 136901614182553) (lf 794709) (lf 3359031)) (node (lf 55528088969221) (lf 565315) (lf 1892455) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 8412526037914533249156) (lf 125908377215173) (lf 1958123)) (node (node (lf 92919001325703) (lf 13087506460) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 14027432133) (lf 8255135803)) (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 14430134471) (lf 3473689)) (node (node (lf 102814874558611) (lf 14227955796) (lf 102814874558611) (lf 102814874558611)) (lf 499771) (lf 69825364451359) (lf 3227973))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 56630687948871) (lf 61029808201775)) (node (node (lf 112710479126669) (lf 1597470) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 14027448519) (lf 141304358756543)) (node (node (lf 117108525670533) (lf 12080472116) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 16711950549) (lf 3211559)) (node (node (lf 846764701413179532) (lf 139653010145376) (lf 846764701413179532) (lf 846764701413179532)) (lf 4228341815) (lf 6510338129) (lf 3260747))) (node (node (node (lf 4764803079) (lf 116557896908816) (lf 4764803079) (lf 4764803079)) (lf 1333091880732508196) (lf 40136939708425) (lf 17248919761)) (node (node (lf 114908697059465) (lf 12215148598) (lf 114908697059465) (lf 114908697059465)) (lf 3288719401) (lf 15101206733) (lf 3227907)) (node (node (lf 30238650327047) (lf 13422362691) (lf 30238650327047) (lf 30238650327047)) (lf 828762948696850582) (lf 745555) (lf 3440943)) (node (lf 417827) (lf 140200551833775) (lf 1603340847750594628) (lf 3539287))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 385069) (lf 12175328519692063703106) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 14430134419) (lf 3195149)) (node (node (lf 1261021641035644936) (lf 2031811) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 696397) (lf 3506487)) (node (lf 88255274414894044227608610) (lf 1614019) (lf 1612345298024710182) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 125907840311429) (lf 7315693645)) (node (node (lf 92919001325701) (lf 123155772080156) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 15906480269) (lf 1144052309766652090)) (node (node (lf 83418980840616371454885892) (lf 15771959336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996995733) (lf 122609976533143) (lf 3244315)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 499765) (lf 69825364353055) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 98531217821735768159698950) (lf 17114718439)) (node (node (lf 25840603766799) (lf 15033171998) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 1712209) (lf 1153061709118554302)) (node (node (lf 17044108140563) (lf 12214362166) (lf 17044108140563) (lf 17044108140563)) (lf 1396149973036613654) (lf 16711852185) (lf 3375401)) (node (node (lf 10551816850382935736334) (lf 16644866148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 4228309023) (lf 17248821457) (lf 3178833))) (node (node (node (lf 4764917767) (lf 16644177936) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 12101424440460528091144) (lf 140753462198480)) (node (node (lf 7674638247921714299016) (lf 1597603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 15101206673) (lf 3318163)) (node (node (lf 84022336846697872777953286) (lf 14362001475) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107974297) (lf 14698569883) (lf 3309873)) (node (lf 1466531) (lf 139650796011694) (lf 1603340847750348836) (lf 3318163))) (node (node (node (lf 40134925950983) (lf 126454038577176) (lf 40134925950983) (lf 40134925950983)) (lf 1433773) (lf 1925325) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 1925283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 5704818709) (lf 3326223)) (node (node (lf 153933305774088) (lf 117661166649416) (lf 153933305774088) (lf 153933305774088)) (lf 12685107379) (lf 1826911) (lf 3440955)) (node (lf 95119098552453) (lf 1613893) (lf 131407143297191) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724199943) (lf 8412670170696942895236) (lf 15906676941)) (node (node (lf 7379382255801213173892) (lf 16644276252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 6376005711) (lf 2089087)) (node (node (lf 117108525670547) (lf 12080144436) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 16711868629) (lf 3359007)) (node (node (lf 88521223397525) (lf 15772336214) (lf 88521223397525) (lf 88521223397525)) (lf 4094074925) (lf 140202833862875) (lf 3408201))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (lf 8486322024707362447522) (lf 127007083520135) (lf 17114718383)) (node (node (lf 9961593105863934074886) (lf 1925150) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 53331750395977) (lf 17249067257)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091751) (lf 16711753881) (lf 3506473)) (node (node (lf 10551960982613777367054) (lf 16644882534) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8523341855) (lf 6913040483) (lf 3473749))) (node (node (node (lf 11208302727) (lf 10200834072) (lf 11208302727) (lf 11208302727)) (lf 101716705222821) (lf 13490512069) (lf 140753461969072)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (lf 11879702673) (lf 5704933395) (lf 3449251)) (node (node (lf 118209782161559) (lf 15301640259) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 794715) (lf 3424565)) (node (lf 24741763391493) (lf 175926021685296) (lf 129757741858980) (lf 3473761))) (node (node (node (lf 40134925950981) (lf 139648178307096) (lf 40134925950981) (lf 40134925950981)) (lf 1433763) (lf 1794243) (lf 17249018041)) (node (node (lf 46730922074131) (lf 17046986878) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 14295802005) (lf 3227925)) (node (node (lf 10268876937) (lf 13422649416) (lf 10268876937) (lf 10268876937)) (lf 12819325083) (lf 53332690001999) (lf 3375425)) (node (lf 125905424130181) (lf 46734143692805) (lf 130857387475110) (lf 3539303))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141a4e6c3b707b9 0x15fc28349cf8852 0x20743ee49d1885e 0xe8c19349d38e1a) (w 0xd324eac12d0402 0x7ec19349d785ee 0x1a1435249d9825a 0x14224eec3c713b7)) (q (w 0x199435249df89b6 0x1fae41387ea93c3 0x1c2437487c50a19 0x160c4f2c17513c7) (w 0x27a62c1850c93cf 0xbb44f5c10d0615 0x27be41987c493db 0x20cc3b349f18f3a))) (q (q (w 0xccc4fac70913e7 0x27de08682ed02e2 0x6b24fcc8271049 0x1ec00549fb892a) (w 0x19e42fd49fd80e6 0x28060a3817093ff 0x69c0d783790329 0x28164f787089407)) (q (w 0x199c1994a078a12 0x20dc3b78a098d4a 0x1f243e686df0dc6 0x283633685089417) (w 0x54c507c2ed0665 0x46c094801e9423 0x285641988309427 0x9841904a179046)))) (q (q (q (w 0x54c2854261864a 0x282c2844a1989b6 0x286e26d81530b2a 0x28761ca81050615) (w 0x5044f44a1f8cda 0x28862df85ea93d3 0x24cc49185331249 0x14dc29f89749447)) (q (w 0x260c29a8992944b 0x14cc4374a27944a 0x28a6513887d10da 0x28ae29f853d12f1) (w 0x26b4516c53b1305 0x14e44394a2b9456 0x28be515887d10da 0x28c63e288330f75))) (q (q (w 0x1eaa519c8270f01 0x11bc3798a359042 0x28de41987d88de7 0x28ee2d88a399062) (w 0x19ba518ca3109f1 0x2462409c6e91026 0x1d7a51ec36106ca 0x20443e5475f903a)) (q (w 0x27cc3ad4a3f8ff6 0x290e41387bc9483 0x1f8251bca370f89 0x29163c387e18fc6) (w 0xf64523ca330eb9 0x292e33286a09493 0x1f6a526c6e31075 0xd9c4994a4f904e))))) (q (q (q (q (w 0xa2251eca3d1202 0x74c0fa81fd136a 0x294e1dc86a494a3 0x55a52ac8330efd) (w 0x27cc3bf41578e0a 0x295e1f083310e0b 0x29663c1875f0621 0x224a52dc1f50511)) (q (w 0xcc252ec8890256 0xbb41864a5f8ece 0x242c095890094c3 0x24cc095899294c7) (w 0x1b5e36b870694cb 0x11bc3a587d70f61 0x18fc144470784ea 0xbec1904a678c1e))) (q (q (w 0x7a535c12114d3 0x1b6c3a64a6d8242 0x2784283474d84ea 0x29c633585d294df) (w 0x2492539c3ad07c1 0x297652e8125024e 0x29d62d88a4507c1 0x1d7253bc2990511)) (q (w 0x25bc00f4a79904e 0xd9c4a5496f91f6 0x1f8c3b14a7b86b6 0xc3453fc7c114fb) (w 0x2a0e1768a8189f2 0x13e43f788110f7d 0x8cc2ff4a858ba6 0x2a261e68288950f)))) (q (q (q (w 0xf84545ca551061 0x2a3e52383e2951b 0x1a023e0c7e30f81 0x70c45b4a9186c6) (w 0x74c0ea82689527 0x2a5e41987f4952b 0x1a2c3524a998fd2 0x2a7633d834e9537)) (q (w 0x9d254fc66d09f1 0x8d4135474b8e96 0x2a8e24986569543 0x156e27881910ab5) (w 0x7a552c9e10a11 0x1962457c8a5115e 0x56c00f4aa78546 0x2aa64b9894d02ba))) (q (q (w 0xcd2555c70507b9 0x20a2556c6e90ece 0x2abe185875f8ebe 0x29b2558c81d1051) (w 0x15b44484a6d8266 0x2ad6313865a9567 0x1a7255bc5df1315 0x1afc43f4ab9942e)) (q (w 0x21941ac88669577 0xd7c1b2891c957b 0x15b442d4abd957a 0x2b061dc8330957f) (w 0xcc2561c77f07b9 0x2092562c3b91556 0x209c39c4a339466 0x1afc4ca4ac78eba)))))) (q (q (q (q (q (w 0x1cec40e87829593 0x2b361db88b29597 0x19f2567c40f0bc1 0x28d44034ad18d2a) (w 0x29ba569c63308de 0x1b7c37188370f9a 0x1604198876b0ede 0x20743e44a6f8772)) (q (w 0x141c56bc83715ab 0x199c3368a5315b3 0xf82537c58114de 0x2b7642e8adb877e) (w 0x278456fc3bf10b9 0x1ba43e288310a0e 0x197c1668add0efe 0x20743d04add8b02))) (q (q (w 0x116c571c7dd15c3 0x97432f4ae58b62 0x1aec19f82c3047a 0x2b760ea8add10fe) (w 0x20dc3b5c81d0ed5 0x2ba6352833115cf 0x2b72575c15310b9 0x21441f4add8cfe)) (q (w 0x2bbe40d86ce95db 0x219a578c00b0e8e 0x1cea579c23314de 0x2b7c4ed4af5903a) (w 0x1e74374883115bf 0x21c42c0842308aa 0x160441b8ade95ef 0x2c57787ac95bf)))) (q (q (q (w 0x13840738aef88de 0x141c286807700fe 0x1b7c3d087c908b2 0x108c57b84bf15be) (w 0x1604434887910be 0x54442e47a190e2 0x2bde434885f0016 0x1b3c57b803104a1)) (q (w 0x39c23787ad0da2 0x1f24283850d09c2 0x114c56f86df0e76 0x21a443c8213097e) (w 0x2b8456f44538b02 0x11ba57cc02708b6 0x1b3c36887ad0912 0x21e427080e715ee))) (q (q (w 0x1b7c56f40e790d2 0x39c2864adf8f92 0x114c57c8adf0a0e 0x21c42c084230f42) (w 0x112424d886d10c6 0x84c579806b07e2 0x108c299851f10e2 0x114e411869c81cf)) (q (w 0xc223d0ca5b0645 0x206c3d64a5b85da 0x2bce33185d095bf 0x2aea57bc2f70645) (w 0x12c456e868101ce 0x147c4388449095e 0x1ac21183f10a66 0x160428340e78bee))))) (q (q (q (q (w 0x1ef4413879e9577 0x2b761dc8a568f7b 0xa2252fc6e914bd 0x19ac1984af985f2) (w 0x2bf6176833095f7 0x174a57fc2c50185 0x28e43524b0183ca 0x28e61df85890b62)) (q (w 0x3da36cc6db0db1 0x194413646db85f6 0x2c0e1b181fd0bbe 0x19f2582c11d003d) (w 0x159c4374b0785fa 0x1f32073c0e71613 0x2c363b78b0b8fc6 0x7c534c11d14d1))) (q (q (w 0xbf41444b0f93b2 0x2c4e30a86569623 0x84c562c3971589 0xf1c5744b1585da) (w 0x1d7258bc6850b12 0x118432f4a4f949e 0x27b258dc4491633 0xe5c1854b1d872e)) (q (w 0x2c8626d8506963f 0xf72591c2bb0cbd 0x2c961858a47948e 0x1202593c2ed072e) (w 0x197c32c84af0c46 0x188c32b4b2987e2 0x197c14e86569657 0xb0c19f83d0965b)))) (q (q (q (w 0x12c435a86bb0d26 0x261c34085330892 0x1aea597c06b07e2 0x144435a4b318a22) (w 0xb0c19f83d10702 0x2cbe59786811662 0x16a2599cb0d0a19 0x1aec35b84b10d22)) (q (w 0x12c42aa85a8966b 0xe041be86b50cfa 0x2cd4161833f07a2 0x16b459785030d02) (w 0x189a1bec5f50bee 0x8f22aac657165a 0xdf2597c2bb04ba 0x1a4c144437d8ace))) (q (q (w 0x2cde519869c966b 0x2cee1cb8b3987c6 0x185411e8359124e 0x197c32b82cd04ba) (w 0xbb45624b3d83aa 0x2c8c3428b3c958b 0x261c2998449095e 0x17dc03583f11346)) (q (w 0x2cf658683349647 0x2cfe0a382ed0a1a 0x12bc32f4b418b02 0xfc458c8b438892) (w 0x75411e82bb168b 0x5044f34b4780d6 0xb3430a8b3893cf 0x12bc32f8b398cae))))))) (q (q (q (q (q (q (w 0x2ce458c4b498bee 0xe5c5a4844908c2 0x17dc03583f11446 0x2ce604389e69633) (w 0x2cea5a4c9011152 0xb3432f4b139626 0x11242578b491626 0x2d1c1ac8b19089a)) (q (w 0x1ac21183f10d0a 0x1e92589c5f71646 0x2c6639f87a58fc6 0x279c4614b4788b6) (w 0x26542998985010e 0x2c8c2118b131236 0x2c4c12e8b449627 0x2492589c5f700d6))) (q (q (w 0x8cc1b1893d158a 0x28e44594b238426 0xaec5a5c65f096e 0x2d3634281d5047a) (w 0xc240ed81e5156d 0x18543c086dd0eba 0x2d3e1cb8b3b07c6 0xa940bb80f90359)) (q (w 0x1b74144870b015a 0x120441286950ab2 0x213c30a84910d3a 0xb3416b865f0cb2) (w 0x26442b68893169e 0x1b9c3894b51872e 0x2d2e3428b4a8e27 0x1cec0bb83070499)))) (q (q (q (w 0xf8c3c186df0e1a 0xe5c5a88b4b059a 0xcec1ac867d124a 0x7541f88b4d0472) (w 0x17d42fb806b0426 0x2c8c48580870d0a 0x147c287899512ea 0x39c589843d0882)) (q (w 0x2d1c128437d86fa 0xdf61be86809627 0x2a444c1071111 0x5da591c6d10d9e) (w 0x12dc32b4b478e16 0x2d362ac80f69697 0x196432f84910c4d 0x2d4e043817696a3))) (q (q (w 0x5d25a3c087168d 0x159c1be4b558102 0x10c247841a86fb 0x2b425abc5df0cb6) (w 0xa2424084ed89da 0x2d6630686210c3e 0x11625abcb570bb9 0xff44954b5b810e)) (q (w 0x1d344074b5d9246 0x2d8630a865a96bf 0xff449d4b63896e 0x21c4484b659286) (w 0x2c441a64b67910e 0x2d625b4c1d50472 0x75411c8b69068a 0xc7a1a2c60d0c42))))) (q (q (q (q (w 0xe0433e4b6b85ee 0xa245b482fd16db 0x1d025b4c23903aa 0x1b9c3b847418dce) (w 0x2dbe17d801e8ee3 0x29825b8c22f0511 0x1b9c3b24a61821a 0x1d9657882748dcf)) (q (w 0x2bda578c20316d5 0x1afc49a4b7386b2 0x2dde3a3827496eb 0xa223d6c7ad08dd) (w 0x2dba5bcc3a30742 0x2dbe193832103f6 0x1e825bdc6bf1391 0x1e86309867506f6))) (q (q (w 0x1c2a1e8c27b07a1 0x1e7a3aec75d104e 0x1fac39c4b7d8fd6 0x2e0601f832096ff) (w 0xc825c1c0370141 0x4341864b85853e 0x1e8e40887a2970f 0x4344444b898e1e)) (q (w 0x3ce07983029113 0x13e2181c0c301ad 0x199c52947bd8f7a 0x1ba43b388311582) (w 0x2e362d887d91717 0x2daa5c7c2eb0649 0x1e0c1f04b9186b2 0x21c04188469727)))) (q (q (q (w 0x2e5e1ac89d6972b 0x1a925ccc13f066d 0x27d40ba4b9b8cce 0x1c2a5cfc337173b) (w 0x5dc27c8ba19486 0x1b2c364800a9747 0x1b2e04382508d93 0x2e62587c363161d)) (q (w 0xfc5824ba5878e 0xd645bc8b910642 0x3c433e4b0585ee 0x2ea64f7875a974f) (w 0x1c3c5d5c8110e79 0x2ebe502850a975b 0x2ec626d81471402 0xbb45d9cb3d0a15))) (q (q (w 0x4d42864bb5828e 0x2ee62c188a8976f 0x2e5a5c3c6e7170d 0x2cd25ddc135075a) (w 0x8e45824b358c26 0x50c0ba4b0583aa 0x2efe4f488c2977b 0x1e0c5e0c81d0e19)) (q (w 0xf845e2c1711787 0x2f261db8336978f 0x2f2e0a3813f1169 0x268a597c1d5165d) (w 0x5044554bbf977e 0x2f3e2998448979b 0xadc31983b316bd 0xc325afc6a10d4a)))))) (q (q (q (q (q (w 0x2f4e0bb8bd18eba 0x2f56374877f07c5 0xf8c52aca550f89 0x1f144f488aa97af) (w 0x7945894bd98dd2 0x108c4f488b29627 0x14345dd89e097b7 0x16043e288311576)) (q (w 0x115e1fb84569777 0x2da25eec9e9114d 0xe400f4bdf8516 0x9b433d82fb0a02) (w 0x2dbc0fa829b0646 0x13ac00f4be194da 0x29b4191867d03f6 0x112423e8be115f2))) (q (q (w 0x2dbc3d0851f0a66 0x29b42fa822f06c6 0x2be61f881d500d6 0x2c145f0c56d110d) (w 0x1ac0ea83f1047a 0x2f244534be3922e 0x51c3e686e30ede 0x2434481842317ba)) (q (w 0x84c28f8be30472 0xcd2371caf901ce 0x1aea5eec50b0cda 0x11ec2fb86970d7e) (w 0x1ac1f884490962 0x2f9620c85e097c7 0x13ac5f3c01f156a 0xc4c18c8be30cfa)))) (q (q (q (w 0x9dc0ea85f50bee 0x11c415d82c30502 0x14cc1f88449095e 0x2f9a189c06b0506) (w 0x11c4536832305f6 0x2f8e1f88449095e 0x2ad600f82071569 0x12bc238867d09d6)) (q (w 0x2f8c18a83f10892 0xa0c15d85330626 0x1ac2fb85f504ee 0x19b42854be383aa) (w 0x1d9c3e28bdc97cf 0x2f8c35f869697bb 0x11ec14083130d02 0xa0c29983f10892))) (q (q (w 0x279c455431380d6 0xc4e28f831297c7 0x1ac2fb867f1689 0xc9c17d8ab4968b) (w 0x17dc5a28ab58642 0xaec13b81d514da 0x112425784710626 0xa0c29983f10a3e)) (q (w 0x2f0c0ba431380d6 0x21c5f4c3e3168b 0x9325f6c97717d7 0x26141f180871596) (w 0x2fbc5ea8bba97df 0x189c32d82cd17da 0x13ac09a801f040e 0xdd435e867d172e))))) (q (q (q (q (w 0x12bc258828906f6 0xe24224847108fa 0x76c14f851f0a66 0xd6417b8b730642) (w 0x2be43718313047a 0x75421183f114da 0x17d42fb806b0426 0x2de4587431381ce)) (q (w 0x22ca371c1d5045e 0xee410987671732 0x5d409f88b28ecf 0x1d9c374870914db) (w 0x261c21e8975010e 0x108c35f899514de 0x242c073837d0426 0x224c582893d0dc6))) (q (q (w 0xfc403589910ada 0x2ada189c3130ace 0x2d0456446e383b6 0x2ade1cb869c8ecf) (w 0x1c3457cc10902ed 0x1b3c36f800b13fa 0x1d1c2d886d10fba 0xb4c5af82750942)) (q (w 0x1a841d983bd169e 0x254c46e85e713b6 0x1afc4ca8685131e 0x1a741668b628d9f) (w 0x1f6441183e30b62 0x51436746d18efe 0x141c286866d09c6 0x1b4437487c51062)))) (q (q (q (w 0x26541cb86850b02 0x24f4119890b0d7e 0x17dc10984230ece 0xc4c49280e70bea) (w 0x262a367c56706fa 0x196c5ab84b71626 0x1d1e4ba842307e2 0x2d623b3c1e504a1)) (q (w 0x1d9c4c583450676 0x1c2c39c8175026a 0x185434e88250dba 0xe5c043821303aa) (w 0x8e435f89950d0a 0x1d9c371824c868b 0xf8c3c186df0e76 0x24f41a28747059a))) (q (q (w 0x1afc4ca8397158a 0x17dc10983f1010e 0xc4c49280e70bea 0x10f44ba844106fa) (w 0xd162b386cf130e 0x24f435f8ac51329 0xdf41a2890b0466 0xc4c2b38213124a)) (q (w 0x1b3e2b6888a868b 0x2f3a371c51f0689 0x1b4239dc06b07e2 0x24fc2c0839717b2) (w 0x108c3718685162a 0x3623a3c0e70bee 0x160c45549fd815a 0x2c3e3c083dc960b)))))))) (q (q (q (q (q (q (q (w 0x1cea38ac81f0e29 0x1afc4a64b138a3e 0xb345b04b158e8e 0x208c5a0c3e30d3a) (w 0x19945ee86e90efe 0x1afc4d18bb5028e 0x108c58984af0882 0x1d1c1a285f70426)) (q (w 0x1d1e1cb80e7162a 0x5c43888a7d0615 0x143451b85b094fb 0x2c565c481749627) (w 0x1a5a5a7c1411161 0x2da41a6827b0d5a 0x2d5e33a86730c26 0x2d025acc2cd0cb5))) (q (q (w 0x1b7436f88250f06 0x4d40b8870b0e1a 0xe5c2fa867f16ae 0x1cec257847b0d06) (w 0x39c1a287470dc6 0x6b44404b418bee 0x1e0c5ac83e296c7 0x6a236fc70d0dbe)) (q (w 0xba45b381ad01a2 0x1a5c13d838506f6 0x1b7c0ba86bf0cb6 0x1a0c309869d0c2a) (w 0x21c45340d1826a 0x1afc5df46df9162 0x5d41ee86df077e 0x1b743e2870b0f02)))) (q (q (q (w 0x34441188250dd2 0x3461cb8423026a 0x3e4068867f16ad 0x11ec25784391682) (w 0xd142fa85f70e76 0x39c3a382390466 0x16244ed40d18dc6 0x1b7e45a86dd877e)) (q (w 0x19f45af833b17bd 0x136445e88a3026a 0x160455d89e90a1a 0x20c45df86850dbe) (w 0x17d42f384230f8a 0x261236fc49b08fa 0x230c48d89a31672 0x196c30a869d0d0a))) (q (q (w 0x1dfc41183e3059a 0x17dc21186df0dd2 0x10e425783970466 0x39c220856d01a2) (w 0x21c3b340d18e8e 0x34635f80d08dbf 0x1b8e27582ff0cf9 0x21c5ad8b190ecd)) (q (w 0x249c5a489228dd3 0xc4c073842301a2 0x2dd2068c4390882 0x249c48e80e794de) (w 0x84c06882330e8e 0xdf422083130846 0xfc428f8bce81a3 0x346035834501a2))))) (q (q (q (q (w 0xf52189c8330f39 0x20cc39b4345831e 0x1c361e38a1a86fb 0x1cee1cb8a470611) (w 0x11223a3c3bf0d49 0x14dc45948258a7e 0x19f2418c56701a2 0x22ca1c2c3850706)) (q (w 0x28543684a478ace 0x1a141cb83bf0d4a 0x1b4641885f70b12 0x2652418cad50a0d) (w 0x2ce629b8b198ace 0x1f52368c0d10da2 0x167451ac46f146a 0x2d061bc83a48b3b))) (q (q (w 0xf8a368c6bf0da1 0x2c342854b4985ae 0xcda19cc33916af 0x14ac0684b599556) (w 0x160c0a98b1296cf 0xd94073892696d3 0x5ac2118213157a 0x39e5b386d101a2)) (q (w 0x14dc5bac5671249 0xea2368c6d101a2 0x29bc5644b89853e 0x2b261098239127a) (w 0x2de45ddc56d1125 0x11f421181d51592 0x261c03583f10892 0x1b4429f853716ce)))) (q (q (q (w 0xaec55a4ac981a2 0xbdc00f823d0402 0x2dbc193832105f6 0x159c5644ab583aa) (w 0x11f423884af156a 0x1b44509853f0892 0xfc40ea8b6701ce 0x39e06885f700d6)) (q (w 0xe9e1d3827b0755 0x8f41d5c3670d01 0x39c068806b03aa 0x284e1af86808da3) (w 0x294a55ac0e701a2 0x2d9e2c08ac98d0a 0x2cc435d84b11049 0x14fc5a1482587e2))) (q (q (w 0xaec03583f10a56 0x3440738ab50da2 0x14f44d740d18bee 0xd7c1b3823c81cf) (w 0x39c41282c30d02 0x2c6a073c06b03aa 0xb0c59886bb0962 0x2cbc1f881d5047a)) (q (w 0x136c5da46d180d6 0x1a445948b34904b 0x2c6e0ea8ab58c26 0xcda5b7ca410615) (w 0x11225dac3e10e0a 0x2c6c35a84b10a72 0x17dc59786d1045e 0x24a25dfc06b07e2)))))) (q (q (q (q (q (w 0x21cc4a08997167e 0x2c6c35a8577177e 0x1ac59784230426 0x344368822f1522) (w 0x27d40b84b1b8bee 0x4fc0868b3f866e 0x22dc4a089291312 0x2abc34e4bbf8b42)) (q (w 0x2efc55a86b4955f 0xeb428f81d50426 0x14944394ab59662 0x2a441178b1b156a) (w 0x17dc0358b2f0da2 0x118459646d181a2 0x1aec59a84b10892 0x8e419f8b310d6e))) (q (q (w 0x1ac1f881d50da2 0x2652368c6810bee 0x149429789a3104a 0x14945a148258846) (w 0x24d4548823d0576 0x14e41f881d5104a 0x1ac43f89af129a 0x34407386d10426)) (q (w 0xd6434048258bee 0x1ba61fe86e8956b 0x93258dc3f71745 0x17840ed8311158e) (w 0x197c16683971636 0x26140438995021a 0x12bc37489b91236 0x11244ca898509b6)))) (q (q (q (w 0x149429785391346 0x8cc48d8ab5126a 0x1b4443f89af104a 0xfc4211821301ce) (w 0x3442fb85f500d6 0x34436289ae81cf 0x124c2ef45f581ce 0x1c3c0ba46d18bc2)) (q (w 0x94c374c73d1022 0x20965e283e28e7b 0x17d2563c3b7116d 0x22da073c0e70d7e) (w 0x20cc3f445f5939a 0x1d1e2ca87469637 0x1962598c66b0ba1 0x2e62248c65f0922))) (q (q (w 0xee45a1c13f173a 0x2e8e0438252973b 0x2efe00d801702c9 0x2f1628586690bd5) (w 0x20da5e7cba102dd 0x29344ed4bd5903a 0x2f663628680949b 0x2f7613b827b07a9)) (q (w 0x5925efc5c30bf9 0x59a5f6c00f001a 0xa7c19082fb05ee 0x2fb45df820f041a) (w 0x1a7455887ec97df 0x2fc61ba83a89563 0x2e0617b8b811721 0x21325f9c16112dd))))) (q (q (q (q (w 0x22ca5fac0870102 0x83418f4bf78282 0xd3a5fcc27b05f2 0x11625fdc06900d6) (w 0x18b43834bfd96fa 0x19a42f74bff8c56 0x300e4f884589803 0x902602c5c30bf5)) (q (w 0x19ec54e834d0586 0x27762ca89dc980f 0x19ac3f187fd0bdd 0xce628583390f9a) (w 0x1fc23f6c81d0fd9 0x2f543fc4c098fc6 0x1fee40887fa97ab 0x113426d8b5d09f1))) (q (q (w 0xdf61be87f496bb 0x276a605c4230c01 0x4d41a74c0d875a 0x20443f74c0f8426) (w 0xc841ba8b888fdf 0x108c2fe4b898646 0x8e41a54c118426 0x305626c850a9827)) (q (w 0x174a60bcc010a15 0x18a42fc4c1987ee 0x263426d899a9837 0x174c58d87c4983b) (w 0x16fc21483fd0a16 0x29de15e8a769637 0x1ada60fc0610bf9 0x19e418f4c218ce2)))) (q (q (q (w 0x309633c83229847 0x2a613c4d30cbd 0x8ec1a746d98db2 0x30ae21483389853) (w 0xf52616c4290be1 0xf3c5444c2f86ea 0x30c614083a89513 0x1ada619c2070645)) (q (w 0x6640dd4c358c52 0x20743dd872109f2 0x14243e287c91066 0xd2a0ccc4db07fa) (w 0xb0c1a74721858e 0x1a9a3e2c2f713ae 0x16fc2f647c99516 0x275c3e28c2e986f))) (q (q (w 0x2e165c28322985f 0x1e2261cc37b0cf9 0x30ee1ef87898f16 0x2a244eb4c3d907a) (w 0x310626b80dc987f 0x310e21485bf0bdd 0x16543a38ad70a11 0xc82623c685188b)) (q (w 0x1f32624c2f7185e 0x302438847cd949a 0x3026076867c949b 0x59e0b4801502cd) (w 0x5a63fa831308b1 0xd2a189cc4307fa 0x113c27c47f580ce 0x1fe640e87f89897))))))) (q (q (q (q (q (q (w 0x207630f840d0bb9 0x17e260dc4231835 0x10a44df4c4d8b86 0x16544184c4f8a0e) (w 0x1e2c3924831906e 0x2ae655c89da8e4b 0x2d22628c6850d45 0x1a143a34c53873a)) (q (w 0x1ae431f8b3498ab 0xe7444d4c578d76 0x316e1ce889098b3 0x1a0c19983ad0d71) (w 0x2b7c3c74c5d8cce 0x2a3256fc40908de 0x178a62fcc55077e 0x16544ed4c618ce2))) (q (q (w 0xec150820c98c7 0x2bfe0328afe98cb 0x8fa632c1d318c9 0x184c34b423f83aa) (w 0x190e30786428d2f 0x1712225c3f10895 0xfc422445c587ea 0x13ce1f984f28893)) (q (w 0x106a210c3ef0841 0xfbc20e441b87de 0x107e1f7841e883b 0x90a11ec1d50479) (w 0x754120424383aa 0x189e30686268483 0x822106c1d30419 0x74c107420983a6)))) (q (q (q (w 0x8460e98210841f 0x3ca105c1d30415 0x74c53b40f38706 0x1876302861c8707) (w 0x8a2112c1cd0449 0x7341134229839a 0x102e1f3840a844f 0x10da204c3e70811)) (q (w 0xfa421a443787d2 0x7b60e581ec886b 0x101a31ac6070c69 0x181c319440787ce) (w 0x170630485c08c67 0x7ca0f8c1cb03e1 0x72c0f741f38396 0x29de47f8aa883df))) (q (q (w 0x2f22554c3591701 0x9f45944b8182a6 0x2fe61428bf89653 0x2a5ffc60717fd) (w 0x1b3400546d58daa 0x2e369800a8d9b 0xca369c6e10065 0x1bec07440338dca)) (q (w 0x1b863a1827481d3 0x9d2372c74504e9 0x1d4415c42758e92 0xae63a782b88df7) (w 0xdca3a1c77306e5 0x1ddc1b947458eea 0xdce3bc83728e93 0x11ba3a7c7a908dd))))) (q (q (q (q (w 0x1ebc23747518f56 0x1dd63d8846e8ee7 0x12b2237c7b308dd 0x1f9c2e044ad8f6a) (w 0x1dde40a866e8b83 0x19ba3bcc8190cdd 0x20cc38f466f902e 0x3a641980e88e3f)) (q (w 0x1d123a1c8330e85 0x209c3bb4745904e 0x1be640886f88eef 0x1c4237dc8110df5) (w 0x1f8c39147118fc6 0x1b4e3f186d28e47 0xdca019c78b0065 0x207c37043738f16))) (q (q (w 0x1d3e40f874e8dc3 0x1b32377c8210ddd 0x208437246cd9042 0x1d4641087508dcb) (w 0x1ca237fc81b0dfd 0x206c39847299036 0x1e2e40d878e8e63 0x2a3c7c81b0f2d)) (q (w 0x202c13a400b9016 0x1dce405877284eb 0x1bd2378c7d70de1 0x1f5c38d46f58fae) (w 0x1e463eb87908e37 0x1b523cbc7d70f31 0x1f5c3ba46d58fae 0x1bde3be86f68eeb)))) (q (q (q (w 0x1c72396c77d0e59 0x1df439a471d8efa 0x1c0e3be87028e6b 0x7a3acc77d0eb1) (w 0x11e400f477d92d6 0xfce1f9801e88f3 0x7a1f7c3ef003d 0x25a400f479991a6)) (q (w 0xf961f2801e8f53 0x7a1f8c3f1003d 0x11cc00f43f587ea 0x11fe23f801e88e7) (w 0x7a3d5c907003d 0x254400f47af92c2 0x1ece4aa801e8f63 0x7a3dac973003d))) (q (q (w 0x24e400f47d792b2 0x1f9e4b2801e8fc7 0x7a405c86b003d 0x248400f481192ba) (w 0x205e425801e902b 0x120200fc88f003d 0x235c240401d803a 0x4e00984809033)) (q (w 0x206200cc0190901 0x23dc3be448191ee 0x17160ec85c48efb 0x1e62079c1d701e5) (w 0x23d43d447998392 0xf9646a83e48f53 0x17021fac1d907e9 0x231c3d545c183a2)))))) (q (q (q (q (q (w 0x1ebe47587ae8f57 0x1eca3d8c8db0f61 0x23fc3da47b391be 0x1f5e47187d68f6b) (w 0x1f9a3f1c8cf0fc5 0x218440547e791de 0x204647388109017 0x205a40ac8cb1029)) (q (w 0x221400f4817908a 0x7945388308803f 0xbc417787649033 0xc4418581e31037) (w 0x29e43f58818903f 0x6400e896e9033 0x25ba410c9c50026 0xcca413c15d02b6))) (q (q (w 0x17f2419c3b702a6 0x1dc419948458466 0xd2a435c83d1097 0x18841d448859712) (w 0xc9c19185df05f2 0x195a447c1fd184a 0xc82469c61f099e 0x19d43498b850752)) (q (w 0x23de544834c91af 0x1814148848b0e0d 0x24b2483c5d10ba6 0x2c8a490c9230852) (w 0x142428684e30856 0x164c2c687749273 0x26e41fe898492a3 0xefc1db894c92ab)))) (q (q (q (w 0x2576176883292b3 0xbdc4b0c1fb0645 0x2a7411883f292cb 0x22c41db893a92d3) (w 0xd2c1e6838292d7 0x18dc4ff826b04d2 0x18dc4ff49738466 0xbb45b78a1094e3)) (q (w 0x282c4ef4a9d876e 0x31a611985fa98cf 0xc22635c13f1181 0x12dc06e4a8f951e) (w 0xfe01f831e98db 0x101a5fccbf905f2 0x13745774c6f8f1a 0x76c2e94c7189be))) (q (q (w 0x290c54f830a98e7 0x8743b24a9f94f2 0x4e45914c75842e 0x2a6e2bd8a9a98ef) (w 0x62263cc11d0f65 0x86c61b4c7b81ca 0x5d4197825298fb 0x18a42bb86b498ff)) (q (w 0x320e17987649903 0x32160e681cb049d 0x31fe3a0871318fd 0x321e03d80730db1) (w 0x1b6417981390665 0x78410c82150e9a 0x322612a825303ce 0x4e4645c2f50665))))) (q (q (q (q (w 0x32346438c88991b 0xcb42e58776990f 0x172e0ba825504a6 0x322607f813702e1) (w 0xcca647c5a51041 0x76c1924c918cda 0xedc4604c9381f2 0x325e1df88c0992b)) (q (w 0x50c64cc00b0e01 0x954646802d022e 0x1dc463f817702ea 0x17ba63fc7410e26) (w 0x1d046434c9b8436 0x3ec36a4c878ee2 0x327e3c483e2993b 0x328604383fd08b9))) (q (q (w 0x1ed2651c2190669 0x32964e480130032 0x329e039813d02e9 0x5d263bc14318ed) (w 0x28543844ca9810e 0x32b650a8a089957 0x32be3f287d90ee2 0x32c6302860b0d39)) (q (w 0x2fca659c39d113d 0xac43514bf382c6 0x3e40bb4cb5855a 0xc9417b836a996f) (w 0x1541284cb9864e 0x1d04389807302ea 0x32f601785d69977 0x131465fc74f0f6d)))) (q (q (q (w 0x101c36c8792898b 0x5da660c3e7005e 0xf9c5ad4cc3805e 0x18242e84cc587d2) (w 0x332633585ee998f 0xcda665c75908dd 0xcc2666c2ad0556 0x72c1284ccf855a)) (q (w 0x326408b4cd1839a 0x334e0ed8cb89933 0x30da66ac0570bdd 0x5da66bc2b10556) (w 0x17aa66cc07b0216 0x33762528cdb8952 0x1e4c0bb8087080d 0x330a66fc6d91932))) (q (q (w 0x38436c4cc380f6 0x92c0f3817702ea 0x335602a8cd499c3 0x173a671c6370cbd) (w 0x79c65e4ce58b7e 0x33866538ce0997b 0x339e30586070d41 0x33a61d9868d0d49)) (q (w 0x33ae15682af037d 0x196a676c48d0b9d 0x16fc66a4cef89aa 0x33ce273850099e3) (w 0x1a8267ac38907b9 0x33de2c285b10942 0x1a72663c605198d 0xf7267cc619051e))))))))) (q (q (q (q (q (q (q (q (w 0x12e422d4cfb8766 0x33fe0708c9899fb 0xfba680c4a30b61 0x1a6c2eb4d038086) (w 0x1b5c1d881589a0b 0xf7439787330dca 0x175c2df869b0452 0x1ec66182510ba6)) (q (w 0xf72001ccc70006 0xf720acc38f0762 0xcbe19786d78d36 0x330e15682af036d) (w 0x33e630c8af319f1 0x1cc65d8c9302ed 0x1cc5de4c938e26 0x32ee0168250977b))) (q (q (w 0x4c00e80190f5d 0x79c03d82549a0f 0x5dc02a8cfe9a13 0x342e642825302ea) (w 0x10da686c71102e1 0x2eb412a4d0f8f2e 0x18dc2ff4d1182ee 0x34563318cf69a27)) (q (w 0x5dc12a80f919a5 0x139c098850099a7 0x340e0e98d029a2f 0x334a684cd091a15) (w 0x9140b587130e82 0x342e1dd83e099a7 0x346630286090b9d 0xd4a68dc68d0d45)))) (q (q (q (w 0x187268ec1350426 0x18ca68fc7751006 0x274c0ba4d21901e 0x33ee1c78cfa9a47) (w 0x349616782d30e95 0x349e31d82390bf5 0x7400980190fad 0x76c0014d29933e)) (q (w 0x32e416782d31932 0xc140b58cd31926 0x1fac3a08789048a 0x5d40bb80e10f3e) (w 0x112a001c7a70e26 0x167411b82390936 0xf741e781b506a6 0x1464001838916f2))) (q (q (w 0x1e243898175026a 0x15dc2d7845d0f4e 0x15a42b6856705ee 0xc0a0dac0870abe) (w 0x215c0ca80150142 0x9ec14c847108ea 0x107425b84c104ee 0x10c22e81ad041a)) (q (w 0x5ac65c800318ca 0x26dc4b688f9048a 0x345c1fb894b05ee 0x4c428e8983010e) (w 0x264c4d0856d113e 0x2b8c22e40038ace 0x347412843038b62 0x2f0457a817519c2))))) (q (q (q (q (w 0x1c1c46081590f06 0xf3c15488f905a6 0x16764b689c308de 0x1e0c5e08af51a11) (w 0x12e41814ae387c6 0x23ec4e581b50b3a 0x25b44e289c311f2 0x157c2b4894b05ee)) (q (w 0x260c0438d1707ee 0x227c09884e70a3a 0x159c4c989a10ada 0x16763c48cfa836b) (w 0x161422e87070f4e 0x324e2af85690b5e 0x32e63bf8a150d49 0x12e438383b319f6))) (q (q (w 0x6d43428c930606 0x2de41548ae305a6 0x260c04380030712 0x227c68b83f70a3a) (w 0x15b42b4855f1326 0x23e447d83050ace 0x26dc4b689c51386 0x1dec1e540039342)) (q (w 0xf845658252836b 0x32f419782508797 0x5d40bb8cff03ce 0x1c4c3a087eb177a) (w 0x11743d3879f0f12 0x345c4c183f7010e 0x16bc4c9889f0a3a 0x23e418285670ada)))) (q (q (q (w 0xed41e5432f92da 0xcbc4d0477b842a 0x622197c003136e 0x2f040ba813f0272) (w 0xf743bf87830e86 0xe3c34483af05e6 0x2b8c1cd874a8313 0x1c740c48d250ef6)) (q (w 0xc0c25c877508de 0x33cc4c183f7010e 0x264c44f81310a3a 0x159c2b685690abe) (w 0x25b44e188f9060a 0xc4d089b7065e 0x6246928c868007 0x11bc22e871d0f4e))) (q (q (w 0xee42c285af0eea 0x21c2af85690ada 0x1dd467d8d248313 0x20f425c878918fe) (w 0x21c0c48a530606 0x1d0e33886bc865f 0x14623bdc78907b9 0x32e41ee4ae389ce)) (q (w 0x1c4c65b8cf2990f 0x16c418187e507ee 0x32de67487069927 0x32f65e0878307b9) (w 0x1a9a669cbc302ed 0x1f241f04ce1942a 0x33a636a8d248f93 0x1dfc656c9f31959)))))) (q (q (q (q (q (w 0x1e8c22e4cff87c2 0x100422c4d098e1e 0x174c5bf82509a3b 0x18ca5bfc5bf0436) (w 0x2fc35486f5101a 0x14410d82150cce 0x28540df8ba50666 0x5d4384871f13e6)) (q (w 0x17ba354c3c7027e 0x86c2df8c7d094e 0x34b63898bbc9a57 0x21c28f856712e9) (w 0x27d64fa8c8c9a5f 0x33ec1f08c8d19d1 0x276c41e87890ee2 0x34bc0014ce98772))) (q (q (w 0x34c635f8ab49a5f 0x33d2699ca4d02ed 0x1ecc5e08aa90f06 0x4d40b1816102ea) (w 0x30bc5fc83d499eb 0x2fe65cb87c51892 0x22cc4ca83bf19ea 0x2ad41ac86bf0a3e)) (q (w 0x2aa41064c2f848a 0x17fa67ac35916d6 0x34de28a8d358c76 0x30ba69cc1351689) (w 0x334c1f04c2f8ace 0x34f62b3898a9a77 0x2c8a5d6cbad04a1 0x329e6538c8919b2)))) (q (q (q (w 0x147c69fc5671279 0xc6978c2f1a83 0x350e00c8d02985f 0x1ad46a2c6710bf5) (w 0x28226a3c6bf0c6e 0x26346a389950b12 0x285419b82130436 0x4fc0ba870913e6)) (q (w 0x19c42fc4a09876e 0x351c31b80d10d6a 0x1dc43ff4d478d7e 0x32345de8cde9a93) (w 0x1cdc39f89f30e22 0x22ca6a5c95311ba 0x2cdc1ee4a099412 0x16142bd8774966f))) (q (q (w 0x33a4696883c9a9b 0x34946a68d2d8d4a 0x9442e68b37071e 0x10041fd8d4b04a6) (w 0x15b44a9898f11ba 0x11626a5c3b90d0a 0x2b846928bbd1a1e 0x12e4179871318fe)) (q (w 0x2e34574883d106e 0x23746a581890d4a 0x1a142b68953131e 0x2b9c6464c7f8772) (w 0x11bc31986d90d46 0x35342c2857b101a 0xee420083fb19d2 0x34141ee4d0f8d0a))))) (q (q (q (q (w 0x20d40f387890fd6 0x6243528ce9107a 0x31fc10a82191a1e 0xee44a9898f11ba) (w 0x79c6964c7f8d0a 0x86c6a58b7f0312 0x263c46e868518fe 0x1eb20c4c3b912a6)) (q (w 0x172a5bfc5850af6 0xbcc38987411a4a 0x2ba441e88350cda 0x12e43d6868b1536) (w 0x31dc36a8b7f171a 0x50c09c840107f6 0x5d22e5c3b9173e 0x27d663b8b2313ea))) (q (q (w 0x32340bb819b19bd 0x1e243b8871307ba 0x12e45724b8d907a 0x2a6c35387ad094e) (w 0xfec4fa8b7f171a 0x28224fac3b90802 0x30bc69780030a3e 0x1f7468081be9413)) (q (w 0x5d43848bc10e3e 0xb5c5c947dd827e 0x1f740ba86a91782 0x290c27c46a9827e) (w 0x297e52f87368fbb 0x32925c6cacb07b1 0x5d263fc9c9003a 0x159c5044bad975a)))) (q (q (q (w 0x329628f88b29413 0x4fc6524cdf876e 0x33a60018cdf173e 0x26544c685111a25) (w 0x147c0014d018a3e 0x343c0c489749a1f 0x86c1098d01060a 0x1aa445c800319d2)) (q (w 0x337c10985771a02 0x34bc0018ce90436 0x2d0a0c4ca09185e 0x159c0c446a9876e) (w 0x75c0e9831e8313 0x5dc4e985b09413 0x146433b85fc9687 0x4c4099801e985f))) (q (q (w 0x1dfc4f9833299bf 0x34061ee866719d3 0x337a519ca3307c5 0xee46564cdf8242) (w 0x17e4163823c995b 0x2f045c94d0f8bfa 0x171630885c49727 0x2ed267fc3b919fd)) (q (w 0x27cc19b4d2d8436 0x352e10d83ca9a5f 0x62201fc03f0641 0x1a820c4c0030a52) (w 0x1bcc05f4d4f8d0a 0x130425c84bf0a96 0x108c258845b0b52 0x18dc2bb85ff037e))))))) (q (q (q (q (q (q (w 0x1c7c3d1899b1a8e 0x84c10d82150432 0x5d45cf87090e1e 0x16b445a813f076e) (w 0x152e043899d12ae 0x24fa379c63d0aa9 0x25dc35f8ab50a96 0x22d22a5c1890006)) (q (w 0x2fbc5b94d518d52 0x2fe42b688950262 0x2de41904bef86b2 0x2fbc2a04bf98262) (w 0xc12285ad02d6 0xcba5f7c1890a96 0x15a42b386850ada 0x8644fa432f8abe))) (q (q (w 0x24fc2b3832f0b96 0x255c470830517de 0x26644bb8087133a 0xcbe0c4854b1346) (w 0xcbc2b38533130d 0x1f22001c0030312 0x261a0c4c589077e 0x1e6c21b432f8ace)) (q (w 0x172e1688d0a8a97 0x33b24fac42719b5 0xedc1994bef87f6 0x1aa44604cdb827e) (w 0x337666e85b09a17 0x6fa6a9c6350bd5 0xcc26aac13f076e 0xcd26abc3b50442)))) (q (q (q (w 0x1b5463b8d598446 0x17aa6adc74b16ee 0x33746aec4a1093a 0x84c166826a99bb) (w 0x201c31a4d5f80de 0x10744ea86269ac3 0xb541f14d638926 0x161c2d84d658736)) (q (w 0x35a6115834a9acf 0x2f226b5c29503d9 0x39c2fd4bc9827e 0x35b634f85f901cf) (w 0x1a425885170891 0x1ab41c086968a2f 0x35be26085b08d5b 0x20d26b8c1250641))) (q (q (w 0xa041eb4d738eee 0x17c60f43d387a6 0x307e30f866087af 0x14226bac42915c9) (w 0x30942f04d778cca 0x1b243c684089af3 0xc8c5c2820c8813 0x35f627485009af7)) (q (w 0x273a6bfc9ff0695 0x80c2ef4c019802 0x3442fd4d818c42 0x160c2d840d18bf2) (w 0x36162e185de9b07 0x1a02381c70308dd 0x170c2ee4d878d7e 0x1c8616487209b13))))) (q (q (q (q (w 0x2e5a6c5c23b17bd 0x3423fac2f70fea 0x51436c4d8d8b86 0x1eb423789390276) (w 0x143451f85ea9b1f 0x364e51f85ee9b23 0x1aec35c87211669 0xff45424d959512)) (q (w 0x2a5c5e24d978b7e 0x134c3304bc593de 0x2f565ea86a29b33 0x1742578c3a315e1) (w 0x8846414d9b8b7e 0x320e19b8333191a 0x36760e681cf0661 0x19f26cfc1470a15))) (q (q (w 0xbb41854da18b86 0x369668687629b47 0x24126d3c10502e1 0xd8c6d4c175010e) (w 0x36b61db83e09b57 0x36be2c083b91415 0x36c61f583e91b3d 0x16ea6d9ca7f0615)) (q (w 0x10e42fc4db589ae 0xc9a6dbc6410873 0x1ad26dcc36103fa 0xe5c1ee4dbb8c6e) (w 0x2c60588a029b7b 0x18f46dfc5a30d75 0xfb41f38b009b83 0x371615182089b87)))) (q (q (q (w 0x22b26e3c6410c01 0x28140b84dc999b6 0x1d6c1854dcb8a16 0x1fbc2e94dcd9026) (w 0x33a41ee4dcf8ec2 0xedc6e9c3971ba3 0xb5c1f04dd585da 0x2c2c41d8ac89baf)) (q (w 0x1ff43d28b5a9bb3 0x37761dc86a29bb7 0x255c4a781471b55 0x2aaa6d5c5250a72) (w 0x1c8c3b74ddf876e 0x336c1db81bb1bc3 0x106c2f04de3827e 0x379e0438ae49bcb))) (q (q (w 0x367a6f4c6290bfd 0x37b622c8deb93e2 0x1a0429e8dab10d1 0x36ae6d887cf0e26) (w 0xbb46f7c3b90665 0xfac08684f89be3 0x376455d4df387ce 0x37d61f583e90b02)) (q (w 0x37d66fa86bf12e1 0x2b026fbc08302e9 0x29ba6fcc7ff0ee2 0xbb43bb4dfb8436) (w 0x37fe31b86569bfb 0x13e2700c5c30bc1 0x2bc0d54db39b66 0x38160a38df09c07)))))) (q (q (q (q (q (w 0x37cc48f86c51b55 0xfac6cf87c71486 0x24dc292895707d2 0x14bc4a9853d10d2) (w 0xe5c1844dab92da 0x38262b389529c0f 0x1a9a705ca970bdd 0x159c4ad4e0d9476)) (q (w 0x3822708cdab1c1f 0x384e6d5895b0a66 0x38264ad85371c11 0x13fc1914e159b56) (w 0x134405780dc9c2f 0x247c1768dc889a3 0x1f3c3b88df51522 0x256c70a88691b62))) (q (q (w 0x1c4c6d489371b56 0x24dc6d881470f9e 0x384c4a78e1510d2 0x147c7088952926f) (w 0x24de4b6893712ae 0x197a6d4c3ad1b79 0x37142ee4dab8c7a 0x371633b8db18bc2)) (q (w 0x38226e4c23304d1 0x1dda6fac96d0a7a 0xb5c12a4e09860e 0x384e119834e9c23) (w 0x196a70ac12b0645 0x66c1ee4e19891e 0x38762d086b49c37 0x82270fc7310451)))) (q (q (q (w 0x64407b4e218542 0xd541904e2389e2 0xd540fe8af69c4b 0x38a627f85e09c4f) (w 0x1bca715c10d1401 0x1bce36184710996 0x69a716ca0d0669 0x3843b24e2f815e)) (q (w 0xcc46ab8335075e 0x7f417c831e9c63 0x8bc16e826a9c67 0x10a412484589c6b) (w 0x15342374e379886 0x10c1044e39891a 0x38f62ee829f1c77 0x17ac2f782b50449))) (q (q (w 0x39062e188449c7f 0xbdc1ac81310645 0x40408886d89c87 0x6400e880a9c8b) (w 0x1b6a723c87b0026 0xcca724c4eb0242 0x27bc4f98147141a 0x206e40d830a9c97)) (q (w 0x1ca40aa8ca303e1 0x39363a58b770daa 0x393e13b82810749 0x39461dc85811549) (w 0x29ba729c6bf11f9 0x73c7034a6f8852 0x2c2c4ef4e558396 0x28440a9876f1caf))))) (q (q (q (q (w 0x160472b866e9cb3 0x395e0e881cf09b6 0x395272dc77f07b5 0x136c58d4e5d94f2) (w 0x310c51f850c9637 0x1a1472b4e5f8852 0x3e409a8c489caf 0x39861ac817702ea)) (q (w 0x39843878bab19a1 0x45a731c69f010e 0x20ec0b88cf70e06 0x27bc58587130fb2) (w 0x14242b4856d0f9e 0x23c44688009000a 0x162af86850b02 0x358c004ce190839))) (q (q (w 0x398c4628e2705ba 0x1404021853311b2 0x2fe40988e430e42 0xd6417b88f30392) (w 0x1c0c2b688828e07 0x2374182800509b2 0x2fe444140059cae 0xf742b3839d11ba)) (q (w 0xeb44ed883d0f12 0x1409a8b970f8a 0xd6417b88f30392 0x1c0e00180058b02) (w 0x1e642e283811811 0x7d411882330512 0x234617b88f30392 0x159c46c853911c9)))) (q (q (q (w 0x290c27c83fd11e3 0x2bc447481710e16 0x136c62388fd1512 0x1fd40b188a311c2) (w 0x4c409688dd0f32 0x4d41ac88f30392 0x5c2474c0eb01f2 0x3e409a8af1997a)) (q (w 0xeb44748883073a 0x2372604c3590fea 0x30243cc81330ae2 0x23a607588e91106) (w 0x3342604c6c51569 0x2eb265ec0870dd2 0x4d465e4bad810e 0x2f040378e60997b))) (q (q (w 0xf741c1878304d6 0xd2c1d683751512 0xd6417b88f30392 0x17145d34cd18712) (w 0x8ac11987990f42 0x389c0fd8cd100ce 0xc840e48cbd118a 0xd644748b73170a)) (q (w 0x1472947a185ee 0x1e8446c852911c2 0x1660488e5156a 0x1e86043842913cd) (w 0x23cc5bc85711105 0x7241ac80050f8a 0x10a4705877e91d3 0x147c46c88e107ba)))))))) (q (q (q (q (q (q (q (w 0x23b40e881cd0a66 0x48409987990476 0x2de45c488e911ba 0x1f1447981c90712) (w 0xeb41ac82f7069e 0x2342474c005172e 0x28e447248d183fa 0x34ea2dbc4b70b6e)) (q (w 0x35a5d3c08105ae 0x1a920d2c0db034a 0x1dfc4728a150b12 0x69416683e10d8a) (w 0x1e6402f80650b6e 0x1a045d38843023a 0xc7c1a788d1118a 0x23a419080f91552))) (q (q (w 0x23f434283ad05ee 0x1f140e488a3187e 0x145cb88f306b2 0x1b142b688e48393) (w 0x1a0410181c91106 0xd6417b88e9063e 0x239438188fc8393 0x1a040e486c50d7e)) (q (w 0xc7c1a788d1118a 0xbdc47483211552 0x145cb83590f8a 0x73421485ee800b) (w 0x14f442f41c983a2 0x159c46e45b7800a 0x1442f85370e07 0x1b2a002c5b711ca)))) (q (q (q (w 0x25822dbc1cb039a 0x1447c46cb8266 0x1e661ce8af0800b 0x2592441c3fd0ba5) (w 0x9a2468c3550252 0x301201ac1fb006a 0x292c28448e98472 0x136c29688dc91e7)) (q (w 0xb343148cee92c3 0x301604081769497 0xcd265ec67b0645 0x9141b54cd1828e) (w 0x36741db88a286d7 0x34ee25b85b099df 0x1c0a160c2c113fd 0x358e29288e50a3e))) (q (q (w 0x36761dc8ae70d45 0x1a02705c4930835 0x27744514e198d82 0x1dc441e86c111fa) (w 0xd9442f8147066a 0x23345ec8d6311c2 0x228e0e781cd000a 0x7440e784db0eed)) (q (w 0x277429788dc93bb 0x51c19a87690d0a 0x358c470836510be 0x73400288cd17b2) (w 0x18dc4764e53839e 0x367c34184290d6a 0x236426d89dd0aee 0x14bc29c88dd13be))))) (q (q (q (q (w 0x1da44518e5311fa 0x51c19a876f1616 0x358c470836510be 0x73400288cd17b2) (w 0x73466848a3839e 0x16043504e53839e 0x14cc3814e578d0a 0x294a381c8a311ca)) (q (w 0x1a142c089dd106a 0x233434086bf11fa 0x23946b188e1000a 0x14dc46e49dd9146) (w 0x2a424eec36513ba 0x23f44628a538d7e 0x20f40ba8e51010e 0x1dbc3b887111616))) (q (q (w 0x277442f81471ca6 0x228c472870311b2 0x144668d6311c2 0x8bc69a400591f2) (w 0x228e09a85188e07 0x17ec4eec4b30891 0x1472e88c89a6b 0x1472a88c89cbb)) (q (w 0x398e20785009cc3 0x39962db853311b1 0x25845258e5711c9 0x16dc16b88d91086) (w 0x204c41a8739190a 0x18543ad81d1039e 0x1b9c41786850d3a 0x1446483971caa)))) (q (q (q (w 0x23e439c8e649087 0xd7446288dd1cba 0x3344466496191f2 0x1da40e781cd12c2) (w 0x14dc47c41cd9cba 0x73442f896191ba 0x8cc1d68d7e839b 0x233446283dd0c52)) (q (w 0xe5c72988431cae 0x1a0447286bf11fa 0x23640e488ed17b2 0x1e0400288c90a66) (w 0x397441a87f70ed2 0x217c46e88f9039a 0x16dc46241c992c2 0x16de31b8d6c839b))) (q (q (w 0x210e6778e5d0ed1 0x23e2462c2fd0695 0x210e42188cd1426 0x23e4362856711c9) (w 0x394a421c8430392 0x23240e58a611482 0x210c42f81c9000a 0x72e1ae8e18800b)) (q (w 0x2eac2b388e5039a 0x73642f8e610ec2 0x23c242fc75b1cc1 0x204c34288fd039a) (w 0x136c0e881cf10be 0x1446681c91086 0xefc1ee400591f2 0x12743328aba8393)))))) (q (q (q (q (q (w 0x358c47041cd99ee 0x10c20d4005800a 0x7461fb85d4839f 0x23e2421c06f15c9) (w 0x37d44344005800a 0xfb61f685c090bf 0x217a2e0c3590fe9 0xd544b247f59be6)) (q (w 0x2326662885e90d3 0x38e2466c1c51c5d 0x11f437948d98c0a 0x23761468cf88de7) (w 0x28e051800d0149 0x29648c809112dd 0x2c02470c4950355 0x40c64e48e58b7e))) (q (q (w 0x746a14103800a 0x2fd4576886c91db 0x23e670484f891e3 0xdbc0708cd50ec9) (w 0x93c1868309055a 0x1d043738afd066a 0x1410d82ed0ee2 0x93c147830886df)) (q (w 0xbb43a086e706de 0x297c127436f8436 0x31f410d8cd7056e 0x335407086d48ecb) (w 0xc342e98335005e 0x1cdc53c87eb13e6 0xca449b82ed0e72 0x1410d81e50b7e)))) (q (q (q (w 0xdbc011830c805f 0xca449b82ed0dce 0x1a1c26f877886df 0x113c24586d5080e) (w 0x174c2e88907004e 0x93c027836f0fe6 0x1d2c3c8802f04a2 0x17bc6958329126e)) (q (w 0xbb43b285bf0436 0x1463e860703ca 0x1a3c2728778805f 0x101c638877889cb) (w 0x122c3d6878b0d12 0x13746374765800a 0x1a3c27287790d92 0x122c148802f0eca))) (q (q (w 0x1fcc2e985d1089e 0x34ac194893706de 0x13c1278c7d0c0e 0x16fc10d85ef04a2) (w 0x7ac186436f800a 0x87403982508917 0x1026002840889bb 0x1a02272c6c31b69)) (q (w 0x29fc188468f86ba 0x27cc4f78e2c8ecb 0x138c09d850a8f17 0x373c18647918852) (w 0x16ec269854491fb 0x259650289de92c3 0x2bec2f64a1382e2 0x17ae21485ea9497))))) (q (q (q (q (w 0x51c0b94a5f8b7e 0x2bb64da8d0694ff 0x330257dc3611ae1 0x140bb817501c2) (w 0x31c609d850898df 0x141c09d842f15dd 0x166a577c00513be 0x142a2cdc7510faa)) (q (w 0x158c23747d58852 0xcd263ec0050db2 0x44a642c14d05ea 0x44e00286c90dfa) (w 0x268a0f9c28d03e5 0x230a64ec5890b06 0x327664e88b50b02 0x44a662c56d113d))) (q (q (w 0x33460a3814d02aa 0x3892677c4cf0b75 0x33a41ed4cf985ee 0xcda674c3b905da) (w 0x1a82683c3c702a6 0x1422695c68b0b16 0x10d26a1c1410b1a 0x16443834d638f36)) (q (w 0x27aa6b8c0050b16 0x19dc28049eb85de 0x36d60a081749aff 0x2d7a6e7c4870b61) (w 0x145ff4b5f800a 0x207e002881e97ff 0x241a63ac00518e9 0x143644907800a)))) (q (q (q (w 0x2e002800a8d93 0x1b62366c0050d99 0x1459146d9800a 0x1b5600286d49647) (w 0x1d323a5c0050e95 0x145bb474d800a 0x1b8600286e096ef 0x9d2372c0050dc9)) (q (w 0x1449c4275800a 0x32de0028cb69273 0x3492383c0050e0d 0x146534d25800a) (w 0x32660028c98994f 0x31da660c0051981 0x146ad4c77800a 0x320e0028c829ab7))) (q (q (w 0x38c26c7c0051b1d 0x1440d4df3800a 0x37d60028e449037 0x1c1a002c0051c99) (w 0x14844d04e258972 0x14dc4384e2d90fa 0x38c67168e2f8a3e 0x9aa71cc3fd0ba9)) (q (w 0x173a722c08f0462 0x21ba726c70707f6 0x25ba729c9870a56 0x89a72ac1190246) (w 0x1d2a72ec6d50e66 0x38c0dd4e618daa 0xb5438341bb81c2 0x38c47294e65898a))))))) (q (q (q (q (q (q (w 0x399e4ff834e9ca7 0x2432634c5c318d1 0x11ba734c99903ca 0x190c32d4e6b9bea) (w 0x1dee3bd883c8c87 0x1baa36ec3bf0dba 0x1caa044c0890d92 0x284a375c1f10daa)) (q (w 0x1b642374e6d828e 0xf8c1d78d249cdf 0x7941864e7187ba 0x9ac01b82649ce7) (w 0x2dc60ea8b70806f 0x2ff42e74e758bfe 0x1d3c3e8857497fb 0xc2c01686ea8fa3))) (q (q (w 0x1b340ab46eb8612 0x39de0a08a1282af 0x17f273cc35516d5 0x44a73dc235088e) (w 0x15e43d6411381c2 0xac43194e7d8afe 0x2c461158b109cff 0x3a061ae8351069a)) (q (w 0x2c461a88b1111ed 0x3a0e09483571865 0xcca742ca890d79 0x39ba743c3b71bbe) (w 0x4cc2804e8987f2 0x302e1098c0a9d17 0x3a3617681470665 0x11dc2ee81cf0bbd)))) (q (q (q (w 0x11220e7c6110c1a 0x79412a447780c2 0x17ec03585f89d1f 0x3a4e308860f1d23) (w 0x3a563d6878f0869 0x2bf274bc1530671 0x86c5cc4e998436 0x276c2c78bfe9733)) (q (w 0x4340b94e9b8d46 0xf0c14b802e9d3b 0x29e41768e990612 0x174439b8a9713e6) (w 0x16fc0f287390fd6 0xc41884e9f849e 0x3a8e0a3878a9d43 0x358a752c1470a19))) (q (q (w 0x108c5db4d638db2 0x3a9e3008bb786a6 0x367a754c0410835 0x1772755c3350cda) (w 0x9f471dc5df1c76 0x61a756c6110c1a 0x5342844eaf8246 0x3ace1c483249d63)) (q (w 0x1b1475ac4d70cad 0x51c67f4eb79356 0x36bc2864cff8b02 0x29442ef4eb98b02) (w 0x18341438283136a 0x3444e24a518c22 0x3aee308860f1356 0x112275ecc911b3d))))) (q (q (q (q (w 0x17e475fc5250a72 0x11f430789c51d26 0x140223ecebb0c22 0xedc45f4c199832) (w 0x3aee17b834a9d27 0xa4e14982970ba1 0xa5e30786131c39 0x252270ec5671321)) (q (w 0x1a3c4cf887b1d1a 0x27cc70e851f0a6e 0xeb41cb83db0efe 0x184c54886b71262) (w 0x271435f82cd0c1e 0x21ec0868e769d83 0x15dc4cf88bf0a7a 0x1ad414b89911262))) (q (q (w 0x26ac360852f1522 0x271430786131d82 0x3b06362868e852f 0x1b145a54ec3938a) (w 0x24c452883fd08aa 0x1f2c3b887a31d1a 0x25241dc8d9f0f9e 0x260426d84291d86)) (q (w 0x14e44c8887b133e 0x183c297853d0a4a 0xa5c4e489c50c1a 0x26aa5a5c47d137a) (w 0x2d2c4c88ec38ace 0x14341cb8bd69d8b 0xd4417b81351262 0x273a5ebc2cd0696)))) (q (q (q (w 0x3b1e4f78a1513c2 0x2f5c1d683e10efe 0x10a467f894906ba 0x267c43d89810b02) (w 0x3b1428f85370a66 0x26f41668b4b1356 0xa5c4e489c508fa 0x2d2e36289aa852f)) (q (w 0xea245fc13f117d 0x3b1618f8323024a 0x3a7a764c28704fa 0x31d274fc21b03ca) (w 0x2dfa63ac2ef05e2 0xfec66a80fd1646 0x5d40bb8af90b62 0x2a5c38887e10ba6))) (q (q (w 0x1ce439b873f0fd6 0x26d42df81e504aa 0x21ec4988ead010e 0x259c301835f06b2) (w 0x245c23e89bd059a 0x3ab604383ca8c07 0x21ec2958a6f133d 0x252410d83b91d5a)) (q (w 0x13544d589810c06 0x19fc32b84b709ae 0x26f4166860d0c1e 0x9f4174891708fa) (w 0x14dc70e46038506 0x35d62c08d7494df 0x3b2e4cf851f1c39 0x2f5c1d68a8d13b5)))))) (q (q (q (q (q (w 0x33fc2c084291292 0x26f416689811d96 0x29bc43d860308fa 0x14cc70e4bd7852e) (w 0x18343078eb717ae 0xa0c13e829705d2 0x3ade0f1830897af 0x2712766c3d506a5)) (q (w 0xe6c3834bd797ae 0x29ca768c38f1d9f 0x1b0c32b4a73859a 0x3b4e306860f09ae) (w 0x305a600c4291801 0x29d260bc43302aa 0x195c1d68577096e 0x271435f86b70d6a))) (q (q (w 0x2f5c4e48ed31356 0x184c13e829705d2 0xb3430682830c1e 0x29d66648330852f) (w 0x9525ebc14113c9 0x2a5c6004cc9810e 0x95c2ef4c0193de 0x3b4e14b86110c1a)) (q (w 0xc2276ac06b0895 0x4b41d44ed783b6 0x2dcc33e80ed0efa 0x9f412182f71722) (w 0x184414382830c26 0xa5c4e2825708fa 0x21ec45f8824850f 0x95c12e82cd1d92)))) (q (q (q (w 0xa5c14382311292 0xc5e18b838901f2 0x252410982cd14ad 0xc7c17582870462) (w 0xa5c12e8257062e 0xa1c11889491d26 0x2b745bd4317852e 0x8c44a48213059a)) (q (w 0xc8c54882eb050e 0xa5c12b825d062e 0x327c3ff4287938a 0x3b0a18bc9811886) (w 0x1a044e2477d8a72 0x3b0a45fc29704ba 0x271428f89910a4a 0x14cc1cb83169293))) (q (q (w 0x26f416685671322 0x24c414b821308fa 0x271476989b5050e 0x27145a58949133e) (w 0x135c7614287917e 0xba4306860f0cae 0x9f613e82870506 0x9f418bc6c51d85)) (q (w 0x300439b427d938a 0x3b2c043858104a6 0x84c16685331302 0x1afc4e486c51356) (w 0x264429b887b137a 0x271423e829704fa 0x272213ec287122e 0x1a0419f86030d6e))))) (q (q (q (q (w 0xa1c11f860f0c26 0x271423e82970506 0x18342ef423f84fa 0x2aac746427d8c22) (w 0x183c11f86588507 0x4ac19042878c1a 0x283443586a6852f 0x16040a383b91b5e)) (q (w 0x180e35f828688fb 0x22fe1438a6f1695 0x1cca4a4c9ef0fa9 0x29be71f8a578daa) (w 0x21c54b81470276 0x1f64589807500fa 0x16c42df84291aea 0x196c2c089bd096e))) (q (q (w 0x26ac4cf898101a2 0x183c297851f0a66 0x8fc4b386110c1a 0x259e4e488bf10f6) (w 0xa1c5a586031c3a 0x21c25b8302937b 0x267c4c0865b0b02 0x14bc28f85331356)) (q (w 0x21ec11f860d0c1e 0x196a181c9c9117e 0xfdc18181cf08ca 0x26d452885dd122e) (w 0x1844306860f137a 0x2642181c603047e 0xa1e1438967062e 0x12dc2d88a4f0611)))) (q (q (q (w 0x19f432d858105d6 0x147c27d89ab133e 0x8fc30786130a5e 0x18442ee83971392) (w 0x26d413e81db0c1a 0x180c1818931050e 0x26443be81ce847f 0x180c14389b5047e)) (q (w 0x28342f48ae8839f 0x11f42c08daf1d72 0x17aa11fc1470772 0x2b543fc89cf0cd2) (w 0x9f62c08e57106e 0x1152143c10d153d 0x36d2181c5cf16fa 0xf8a18bc3e11786))) (q (q (w 0x2834435460399a6 0x51c306cac91416 0x1fe42f5460f8772 0x3a6452083088bd7) (w 0x794184461185da 0x1df61dc8d4a8c27 0x21ae1f18acb04a9 0x3a9243dc3fd09f1)) (q (w 0x4e40b848bf8b02 0x174c6b585ce922f 0x259e17783089263 0x1a824c0c2f30661) (w 0x2a7a4c8c5850c56 0x141a4cfc10d07fa 0x26ae21484e10b16 0x34924dac6e11001)))))))))) (q (q (q (q (w 0xb4c12a49bd8daa 0x32fc26349c983c2 0x79c20285d29483 0x2aae2c8846e94a3) (w 0x2b2e25f848908b9 0x271256ec02d0ba5 0x1ec36a41cf839e 0x2ddc10c8b22938b)) (q (w 0x2d2e2718b2295d3 0x2dee09d81450db1 0x11525bec0690891 0x13475543fb87f6) (w 0x1b6264fc147009e 0x7b42eb4cbf80b2 0x89c372872e83db 0xef41d9874a8baf))) (q (q (w 0x35ae33185ec9a97 0x20ca6bac0971d5d 0x38762c18153141a 0x2bf2749c1551645) (w 0x305a752c3db048e 0x4445914c178446 0x1cc0a281729d57 0x33b62018cec9d5f)) (q (w 0x164428384a71a9d 0x3b0e08e80f6894f 0x150e23484d30a85 0x3b260a2807302e9) (w 0x1a72765c141114d 0xaac1144ed38c32 0x94276cc25104aa 0x1a2434e4edb80b2)))) (q (q (q (w 0x3b7e39a8ed89dbb 0xec41ee8371036d 0xdc61678d25017e 0x7ce12881f304a5) (w 0x1294013844f15bd 0x277c2a6850b02e6 0x113e26d84f90912 0x3b86302860b156d)) (q (w 0x22a2771c10d1151 0x15bc2374ee58282 0x11ba773c58b0b22 0x7a41884ee9884a) (w 0xe6c7694eeb8726 0x258636189609da7 0x3b72776c357069d 0x10947374edd871e))) (q (q (w 0x387c5bb4eef87fe 0x3bc611d85fc9c3f 0x95265dc0231975 0x3bb2779c023005a) (w 0x18244094eed85ee 0x1cbc76c4ef58c16 0x7741c983109def 0x1a2e345846e9df3)) (q (w 0x313277dc29104a9 0x158c3d64efd8c6e 0xe444b34eff8ade 0xec41dd8b7692cf) (w 0x11bc39a82289e03 0x781c4250852 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,28317776298909169624835092882556359134184931999748),(4,71939794157203906228519044),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,886396201694690895436865437737),(25,130868728892618215167950853),(26,6789217063577542893701),(27,828759099802173573),(31,846777897163571333),(68,178283314408939000453610389508),(81,900812294652559497),(82,9150490364358582894632),(88,65894021054729772913016965),(104,1121527164602957921),(115,9187550532427432124542),(116,124824616366432827151122451),(121,100067639189659),(129,14942159953224739758086),(137,163423802254450953630540414980),(171,163424406791147737239764647940),(172,21475319839),(179,117659959230615),(180,1616832403098599432),(196,572017632325533727),(204,2048756128993477216217928327995414),(210,62870636581021727692275848),(218,120897230824728158263427102),(221,10551960982613777358867),(228,175930383761439),(229,1148554809278128297),(230,945892588104301574292467490895),(231,235),(232,13134969048988199436324),(246,7221260808527661011177004509495300),(247,10773348927599370633253),(248,10773348923201055662084),(249,732948758531360015135107252228),(260,810742502202318980),(261,1026919682631073957),(262,1026915284316102788),(263,1026919682362613892),(264,1026919682631049348),(274,10846928735012546469894),(275,10847144907794660253702),(276,10847144912193109417990),(286,819750800968704134),(287,38387896242242555199545369),(288,1035923583082487942),(289,1035927981531652230),(304,6936791021115222950025),(314,1806001728584532012),(318,4685968447312595968073),(321,3210012724991399206937),(323,15384967400829514850329),(329,1603336999258267693),(331,7859159753297432559769),(348,126941269622481847775969294),(352,1040429932092973222),(385,32644723813294625893433412),(393,255046176679849920946541740040),(395,3210012718392718598152),(407,117661972045910),(412,255041945254946268964603609110),(418,9371806272641328963731),(437,1116994424628510761),(439,59488956659663841706005026728650768388),(440,4505186139058222038194040807846737250074361862),(441,130870721258093759498174490),(446,2941225),(449,1053947328648847525),(450,124258908332187),(467,12685050012),(469,140754199847065),(485,279249567927812104),(488,105015575691437),(489,17047216310),(491,127008760733831),(498,80273342496835),(502,222108194734179),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(509,12101519019901463371846),(515,11953868503918762827780),(516,247610980104290664207699984388),(517,11953940565911115702276),(525,954875284611965060),(526,1026932878649892996),(527,1026937276696404100),(528,1026937276964839556),(538,12027736546106405347334),(539,12027736550504854511622),(540,1071983720075485385),(548,963883583378350214),(549,1035941177416278150),(551,465562775817001839479646700767038520082452),(553,226507583488060),(555,12101951365465422479368),(567,15053020595190753755202),(569,923326993851793540),(571,963883583378350217),(572,932334193106534532),(574,4685968444013389733913),(575,986377388634980484),(576,119860593524899),(581,11363649242107861958661),(584,140753461944496),(595,14094852773211485651023),(598,126941269766614630185615374),(610,262470492148165809933201719312),(616,7563957791726800871560),(622,10920936384940078211079),(626,1148541614937079953),(630,1017933926738911410),(633,981902380739747986),(651,122608969900183),(673,614082944839222818653569482888),(677,15053002578593220976646),(682,9445804951108767580364),(685,1126021967331434643),(717,2555846082366163931527589801771038),(718,29059178555),(731,140204444541154),(736,1121500773102297223),(738,15436906723),(741,175925014814737),(747,262474118076930293647676858374),(757,15532653962653879427145),(762,1441275032503812151),(769,270242367599181832),(774,4685896380920115945494),(775,572008835561480217),(776,31132127521588059002183716),(777,11363649245956354228265),(782,1639370194458083372),(787,130307430383788),(793,1648378493358686254),(794,1648386740299874350),(801,76775497444674020832575662),(823,1927607717301207090),(837,123315119627687931564097602),(839,140754199961769),(843,139654822838458),(852,247718872306884616),(854,141304090280127),(868,1751936540138848260),(869,7859141737249454235781),(870,1769950938648330244),(871,100066027905078),(872,125909249663140),(873,129659803073003585993244677),(874,1823994134176776196),(875,21475729470),(876,1842008532686258180),(877,7748447747163028619411),(878,69825498415135),(879,89464237222577360865640473),(880,1751958533056086060),(881,1126024165952250003),(882,1769972931565568044),(883,3547445),(884,163279154626568),(885,51177306242105847302383458256748167174),(887,3219725),(888,3318029),(889,140203035205839),(890,3318031),(891,3350799),(892,3481873),(893,128452426897000134244352014),(895,3252501),(897,127006881996969),(898,2629943),(899,262470492037476332793191841836),(902,572004987136565279),(904,3514649),(905,3547417),(906,3186971),(909,3318043),(910,3350811),(911,3383583),(912,1076461478293684399),(913,3514655),(914,3547423),(916,3252517),(918,3350821),(920,3252519),(922,3350823),(925,34088417640484),(926,1771072099553237975048),(928,3547433),(929,1148548762098712766),(930,126035017979635242799349786),(931,1720444884831887391),(932,126941712344346214680379418),(933,1819512527466643500),(934,1842030525603495980),(935,14352044320389790793794),(936,14499618272979467206722),(940,3350833),(942,2531609),(943,3121461),(946,1535760461839237140),(947,10920927384338228887560),(949,3449143),(952,3547447),(953,14794766178158820032578),(954,14942340130748496445506),(955,1878068121400131634),(956,1945622115810689074),(957,25703202876),(958,4685936895723636596744),(964,3547457),(965,15237433991081509568534),(967,3252551),(968,12618036865012607426579),(971,3318087),(972,279239121493475348),(976,31133418915280303409061913),(977,3481929),(978,3514697),(980,80273342496875),(981,756685010740740136),(982,14610298737421724516418),(983,1026900988382969956),(984,900800198816596040),(985,954843394345042004),(986,1143994578694602878),(990,1481731012152557588),(992,3514709),(994,828762948898250902),(996,572017632124321840),(998,188574767759422),(1000,262472305868963647901279993884),(1002,12618036865013211799574),(1003,963850593599782998),(1006,1878047779361161236),(1008,3514721),(1009,819735405523927094),(1011,1035908187637710950),(1013,3416421),(1014,3449189),(1015,3481957),(1018,186922681524277),(1020,3449191),(1021,3481959),(1029,684627416702812184),(1032,1008886589873487968),(1033,1860053722890649650),(1034,810728206269186100),(1035,657604719426961424),(1036,15385039458423552778281),(1037,51177427936563469212387987540404125700),(1038,125909249663177),(1039,51177427936563469212387987541813526534),(1040,136354073264332),(1042,270242367599198228),(1043,1116993323170717828),(1048,14130777965448451899423),(1049,1396163716932059167),(1057,5054844777042687893574),(1058,1040455772025577641),(1061,1950092727203282966),(1071,548888),(1076,824258248953725061),(1077,270242368673054728),(1085,12544240880419607224340),(1089,13134536697925339783204),(1090,55617340025853319962656916),(1092,810733700538114069),(1095,8449437547607555801236),(1105,999917328870719511),(1111,80273342496798),(1119,103367843486942513972305945),(1122,855786745887121574),(1124,180324806451241),(1126,8301958157414907936913),(1128,824258248953766021),(1129,1153052361860325581),(1131,9408969982265559056532),(1132,1837528577726857282),(1134,1711563578248929325),(1136,7564052382712339865754),(1138,13134545706772720951337),(1140,1071983720276615343),(1142,8634058124478226407589),(1144,900803498021822473),(1145,115465033918161135642271766),(1147,631420148985217471730276384918),(1148,8458606640825314068308624958464037),(1150,30528992813381748808515604),(1155,59152694578462176571797440854736879652),(1163,1261038133911388179),(1168,8486403092793753395252),(1176,881501563282706316697627066372),(1179,1491011),(1180,983027757818548728225922727940),(1188,15237474523479968129046),(1192,122407650373614628820762655),(1194,9371972920119111884869),(1196,139650191056927),(1198,1396163716932083743),(1200,631424381738394797155932176536),(1202,1265563178176782358),(1203,169328750534692),(1204,522466313918402277334697787524),(1205,109963377180735),(1207,136349240836228),(1209,77077655117091787232321672),(1216,1396149973305188390),(1224,14093884496543895789647),(1231,126034243319974085320417305),(1237,12618144960200965808201),(1242,1643872141999194156),(1246,262463237744567271133242507268),(1250,122406174390860263425384454),(1252,1333121018059104264),(1254,175925887426591),(1255,12618036868861838114889),(1256,12618036870511105556559),(1257,2892057),(1258,828761848849604741),(1259,855785096552554646),(1260,6936804533563372576901),(1261,210015244501054),(1262,1076477972109123718),(1263,1540282755446382614),(1264,1720444882952806462),(1265,1265563178176659478),(1266,3468379737509561810952),(1267,3579060201952221798408),(1268,12618009843414641926169),(1269,11363577188362718978073),(1270,11363577188362450542617),(1271,3383639),(1272,2810185),(1273,3383607),(1274,13208332681420103868489),(1275,3136225745947647483926),(1276,3416445),(1277,7564052382712138514580),(1278,62870636653085369849487502),(1279,130857387319462),(1280,1261055728110739476),(1281,8043501078399339872396),(1282,2810137),(1283,1265563178176757782),(1284,103366442524835),(1285,12655038443398636167190),(1286,1540282755446104086),(1287,1396149973036736534),(1288,11437373172956055117855),(1289,3468379745755899019284),(1290,3383679),(1291,3137917),(1292,12617964806318856790047),(1293,4685864854623212724255),(1294,1387137825643929625),(1295,1387154318519672857),(1296,1612349146651205702),(1297,98961684234292),(1298,136899466002504),(1299,10268344392),(1300,5637734424),(1301,10268442696),(1302,136354542592072),(1303,6443040792),(1304,1544781406935744532),(1305,25568968752),(1306,12950091770787864870978),(1307,2892119),(1308,572024229395562527),(1309,210562987049040),(1310,101715093651496),(1311,2941271),(1312,262472305868950137102397882384),(1313,3416405),(1314,2892097),(1315,14227873822),(1316,169878707732528),(1317,108210298332287599078989862),(1318,2924825),(1319,2892085),(1320,13134536697925339521029),(1321,140204444131497),(1322,2810177),(1323,1328598175166021636),(1324,1445688469291827220),(1325,1387141674270367780),(1326,689132662241525788),(1327,13208364209366677250121),(1328,11363577185613537116185),(1329,6198795141428650868776),(1330,1116976830227316788),(1331,1148549309102653602),(1332,846777897163399315),(1333,959370087072440467),(1334,10331131490581531009032),(1335,59485042142221567771490256506192969732),(1336,140203236155558),(1337,21476401329),(1338,108210298300744259745538086),(1339,9371635123209427206198),(1340,3416373),(1341,101716168220726),(1342,2213848007114865426452),(1343,10330568524683177787400),(1344,25692699239112873404039188),(1345,25692699239113973116993556),(1346,30528992889958886600376340),(1347,1071983718196240553),(1348,9408893424920318804130),(1349,3137857),(1350,25703202864),(1351,270245118056202276),(1352,140754199945385),(1353,725165861937872926),(1354,101166412488840),(1355,3383655),(1356,2941285),(1357,1720444883154198590),(1358,3210003715043230998548),(1359,15384967400829514850324),(1360,8523224521153614774407),(1361,1153052360450875589),(1362,115465033918152339079282710),(1363,1153052358303129765),(1364,1121499673590669445),(1365,1010197459362780703868869771330),(1366,1860016886029533206),(1367,4501491975733792620564),(1368,196271013724220),(1369,109961632555080),(1370,140754199961781),(1371,208915397443637),(1372,4686022493256701952060),(1373,12618144956902162448454),(1374,1121498015665127448),(1375,85772108308504),(1376,1396185707164614694),(1377,27649359932),(1378,69822679785510),(1379,123151745278007),(1380,210015244501047),(1381,1477234009259450376),(1382,116553870204983),(1383,1031448573777617060),(1384,1017933926403367090),(1385,274854729019115366590001463342),(1386,3449175),(1387,3137879),(1388,1724930340168548422),(1389,175930383663135),(1390,13134536697924198506501),(1391,2150183033198643116711202311913476),(1392,3449161),(1393,999917329072046230),(1394,3579091732649990471688),(1395,3137847),(1396,17613609726801645310645872814238875652),(1397,684594975807307799),(1398,1026940575633997924),(1399,31240779577655527425639675988981227375052806209540),(1400,279256163923705876),(1401,1603349094557589540),(1402,3449129),(1403,828762948898160788),(1404,1261037034399662085),(1405,6936791021115223023769),(1406,1396149973036736550),(1407,13825794191),(1408,13134536697924198768681),(1409,77682671420237203461447816),(1410,819708464871432246),(1411,1126024165750956215),(1412,116558433886232),(1413,3514711),(1414,2810167),(1415,27917795388),(1416,5172593862300327173842513933123734),(1417,3579091736498750930966),(1418,180871340670984),(1419,4685909874126006566943),(1420,139652204839009),(1421,31133566489239492302766102),(1422,1387155418165714969),(1423,169328347856916),(1424,1540282755446382662),(1425,1787965337157812228),(1426,279256165802983444),(1427,34088551882772),(1428,9445804942310728138925),(1429,1153052360450875565),(1430,140753461969069),(1431,833265998501306502),(1432,1603340847750209572),(1433,1400671166997774358),(1434,1148555905367113890),(1435,67077457559612),(1436,1144051204818452577),(1437,67077457485872),(1438,1544764912113598486),(1439,2287643984011888607252),(1440,103915929829531),(1441,3579091732646768836616),(1442,176473294159880),(1443,1873537579912208404),(1444,175925887311889),(1445,14647106653327127003140),(1446,75868175800576053846638739),(1447,900767759061950487),(1448,9445804951108767318188),(1449,1261048030589820948),(1450,1261030437330010129),(1451,1400667318371532822),(1452,279256165937102870),(1453,12101392913613734617113),(1454,841868142126996347231526092820),(1455,945824577910286286126261583916),(1456,130855843790957),(1457,6936669407430662406172),(1458,8412616117598292582454),(1459,1720444883154165815),(1460,3579060207452397428767),(1461,846777897297813668),(1462,1017928977325973682),(1463,1400652473018236948),(1464,8634116660276118233255),(1465,1121496924677243028),(1466,116560312934452),(1467,1783483730447679532),(1468,8633927506343123763357),(1469,15089828501747556081668),(1470,963883583378350231),(1471,119688342092277903713206338),(1472,1396163716931960863),(1473,7379454324941129851014),(1474,828761849185280148),(1475,15975263202941212065817),(1476,7047484998006233858196),(1477,1860056471401062438),(1478,163281637965872),(1479,846776246755033139),(1480,1121499673590669476),(1481,18858098736),(1482,756683907134595081),(1483,1121500773102297238),(1484,93695551328666361425813529),(1485,1720444882952634419),(1486,4685720713594532995080),(1487,2287643984011888607240),(1488,2793753),(1489,10920801280799883444249),(1490,11437553313091718209561),(1491,279245718563225617),(1492,2810165),(1493,3481897),(1494,2693409303239453777942),(1495,1265559329550417942),(1496,3210116313280386637844),(1497,26297162157928486757777430),(1498,279253416688271382),(1499,846811137941312940441556729943),(1500,810701265616691252),(1501,116558702321748),(1502,1261038134985170951),(1503,117658684162199),(1504,3449113),(1505,2629913),(1506,15237506057473788264470),(1507,279249566853939220),(1508,1396146123605008409),(1509,117651435364375),(1510,819702964561322007),(1511,1535741218305245192),(1512,1265540635704983572),(1513,1955580071587468181512),(1514,1616862093402554430),(1515,3468379737509964488712),(1516,16711950520),(1517,103370979892807705287098393),(1518,17047216301),(1519,127008962560166),(1520,92369446510632),(1521,55009703852667581214433288),(1522,1031448573777313925),(1523,1540278906014556182),(1524,270242367599198216),(1525,2693494877130267500566),(1526,117657945956485),(1527,1603336999258398793),(1528,105016045437084),(1529,1117010917370028164),(1530,900799093062967305),(1531,954810955395702807),(1532,579420320474669516182225436829),(1533,896317493198864519),(1534,32644723813290777401393160),(1535,314470321470415540720478142508),(1536,15237474527328594370598),(1537,1544774809060671496),(1538,1261030437329993745),(1539,569516195697485668369336287366),(1540,136904298651829),(1541,1071983720074371111),(1542,210019539738718),(1543,828762948695810071),(1544,127008760193063),(1545,8523251547150365376687),(1546,1540347076876484630),(1547,13209409044479287418887),(1548,107602257204514689204895780),(1549,127008760520775),(1550,1035945576267300947),(1551,1153047412648550576),(1552,1153061708313157822),(1553,1022420481855627428),(1554,1022418282630906004),(1555,1153052361591693488),(1556,8523224525002509566087),(1557,255041945254959779763485720598),(1558,13208364209365737611302),(1559,8523395679381877997718),(1560,103915594285212),(1561,8449437547608159715461),(1562,1153061709118161007),(1563,1612349146651205670),(1564,1017928977191755954),(1565,238048428654640),(1566,210560637960240),(1567,631420148985217473379543826582),(1568,8301827554674377588872),(1569,13208332683068834390054),(1570,4686022481711024300054),(1571,572004986935042070),(1572,9371774752393350267028),(1573,102761830983071316857487369),(1574,130857387729094),(1575,103372308197990951555842121),(1576,210015244632126),(1577,175924612145169),(1578,210015244443679),(1579,9445881505702812680354),(1580,126454307012669),(1581,109961632350269),(1582,93701196901639459355156502),(1583,69824827228191),(1584,1130533264211607716),(1585,1720444882482872351),(1586,125355601207437),(1587,38386863152510234679238678),(1588,1071983720276615337),(1589,136343133036567),(1590,6493974569610130817105),(1591,693271812246254257468029861894),(1592,12617996332616565071891),(1593,1603372183831986244),(1594,2150190453584401461496005454520324),(1595,14647012062339038109700),(1596,64079746868077093224218708),(1597,10404368998033204142103),(1598,262468980880201814504038776836),(1599,1144034165945630846),(1600,1153061709117513823),(1601,421967749342159460831587756568784098344964),(1602,1396163716931960851),(1603,572024229194088508),(1604,1261054626988498963),(1605,1396149973036482579),(1606,1396149973036507155),(1607,9408956492909435797708),(1608,1396161518378606614),(1609,532378595771699729860166623240),(1610,16643514423),(1611,16644038719),(1612,207993875794555023565875363844),(1613,13208332681418425950249),(1614,139652338819167),(1615,103374594950219900188172295),(1616,99135643833552435346219033),(1617,11437229051169969717255),(1618,136903626752030),(1619,119996218156275477900419097),(1620,1261048030589820950),(1621,3137817),(1622,1860056471401062422),(1623,13023973324872827199510),(1624,25502244924),(1625,16644276285),(1626,1720444884831576111),(1627,63473212927221098099327446318045315116),(1628,1445725307562344510),(1629,1333088032240345093),(1630,950360688592978068),(1631,15089756444154457636868),(1632,25390246441303524251942918),(1633,10551758312384208519190),(1634,16644276321),(1635,195720251220004),(1636,10920801280799883427865),(1637,11252991316006586122306),(1638,1396146124343336982),(1639,11437229051170506792998),(1640,215421516141055859897210675204),(1641,176473294143496),(1642,1612345298024325127),(1643,1612345298225864751),(1644,1261054627659587589),(1645,1396146124410314777),(1646,13209454080476299665487),(1647,959366236432547868),(1648,1860056472475123774),(1649,1153061707843240112),(1650,1603340847884836932),(1651,210015244607582),(1652,4685743240939995267094),(1653,10551960975468025602070),(1654,1603336999258464333),(1655,1153045214564819104),(1656,1612345298225651719),(1657,118211795779732),(1658,75264044833085625088704680),(1659,14094897809210108289103),(1660,846777347407683732),(1661,21475876923),(1662,12101501004952929615880),(1663,4685909891718528237593),(1664,553976843054014486),(1665,108312969494662),(1666,1603336997245001764),(1667,11437553330685045162015),(1668,1265555480655724552),(1669,1116922946707988488),(1670,235846922059796),(1671,8523413684433464918150),(1672,1771072098453726330888),(1673,140203236311206),(1674,14094897809208564785231),(1675,968391031027835037),(1676,195720251220036),(1677,1720444884026376251),(1678,12101519016052702380037),(1679,269902968788186869195566759980),(1680,1837529677708247086),(1681,194065480204296),(1682,1819512527466668073),(1683,127008761110703),(1684,981902380337037398),(1685,1720444884026613847),(1686,3800308532600855928854),(1687,1860020734655774742),(1688,140204444147893),(1689,196264503443464),(1690,69823804974946436332699782),(1691,1040449723167981719),(1692,176481749901320),(1693,193528073035870),(1694,125358553464929),(1695,116560447152182),(1696,1121514516929847350),(1697,12617982821817683009561),(1698,138004683088038),(1699,1148554809681100897),(1700,2941239),(1701,1819524075560099884),(1702,122408425186410819356295234),(1703,210015244632158),(1704,7895593803354762059784),(1705,906280312266797301755026128942),(1706,10551960978765486694414),(1707,1396172513025081391),(1708,11437445226701466550279),(1709,3456759802610970293228846808983953707041439748),(1710,1612345298024800335),(1711,828755243457372169),(1712,1765480330611507246),(1713,252563344724350999821138575364),(1714,21475205137),(1715,1585320400517718047),(1716,7010591510958326538409),(1717,1612356293946564646),(1718,1148554810150936802),(1719,1585320401457192977),(1720,2576128491667288936085707345477676),(1721,1724945734069534770),(1722,55616823422432118175875205),(1723,1540298698834763798),(1724,8449491592453157060756),(1725,68915560935102388437680260),(1726,120410819035284),(1727,124808865546388),(1728,125909249466541),(1729,1585320400987488287),(1730,129757876101284),(1731,17114800312),(1732,129757876101316),(1733,1040457421293019271),(1734,1121527164602982497),(1735,465523892125557326400555437718122614956036),(1736,33249260510085932839911446),(1737,1544791303614152742),(1738,5192928278685214803058177340702882),(1739,31133566480230643780583444),(1740,1153051262080065712),(1741,1603340847884836900),(1742,1400689311288770615),(1743,12617964804669589348377),(1744,1126026915805282482),(1745,1387141674270367764),(1746,169876224393236),(1747,1261037034668236822),(1748,21476401205),(1749,1153061706299728048),(1750,175925551824927),(1751,12655038445049581330454),(1752,8449626707038980866180),(1753,25692699239116721896177684),(1754,1261055726500126728),(1755,1148544913740783817),(1756,8449455562006065258644),(1757,1153061709118496990),(1758,21475344437),(1759,9445881514501254799550),(1760,1153061707440578750),(1761,1603336997177827369),(1762,8449559153044570308740),(1763,9408879933364501004454),(1764,8523224525001905701000),(1765,3210102802479491235860),(1766,36875853429412795251048468),(1767,193520556818509),(1768,279256165937201174),(1769,279253417023914006),(1770,30240126787606),(1771,175926021529617),(1772,188574767759415),(1773,13245091046183726817305),(1774,1720444884832075831),(1775,170978085101599),(1776,2547999),(1777,3468235611326772363289),(1778,69219342056134121580953732),(1779,29319919473868721944338457),(1780,127006881923183),(1781,12138349458753141006361),(1782,215426352508498191853126098952),(1783,1396185707164614678),(1784,1396185707164639254),(1785,421967749342159458715783104809592705564676),(1786,15089819494550180372486),(1787,1261048029516054545),(1788,1616862088905768998),(1789,38387195238940657773371433),(1790,15385134050509878386741),(1791,1153061708178972880),(1792,127008962543780),(1793,7564011834922329391249),(1794,11437553330685045284889),(1795,169328347856932),(1796,126035018141776923609833493),(1797,1067469673342738564),(1798,4685968444013859700798),(1799,15033081923),(1800,1333088032106094600),(1801,8523224525002509721750),(1802,7859141737249454194841),(1803,7859200285694078894244),(1804,140204444491960),(1805,175926021431317),(1806,12618969115633971027999),(1807,262474118076966323544475885574),(1808,810740302977540228),(1809,8080475631340185878675),(1810,17614238560735380151456110419145769004),(1811,1031424932129874068),(1812,1031448573777313941),(1813,10330568541177865740313),(1814,136353736736792),(1815,136903492550680),(1816,14294892568),(1817,8449455565305607004329),(1818,1040432680737775752),(1819,7261914757906635710466344683380773),(1820,107598382897339361951031332),(1821,8707894651362471149736),(1822,71335072983966311997833381),(1823,886453927976544622506294968326),(1824,1040457421293019305),(1825,9187437916045448609949),(1826,6789226074625289691271),(1827,981897982155882520),(1828,959366236768223379),(1829,15237433991081979469849),(1830,3969679664935280474793129573946818688950059052),(1831,12685050031),(1832,115465033918153988346667030),(1833,136894969708568),(1834,1116979029519540358),(1835,1720444884026662999),(1836,28412966877252667945951263),(1837,226503556562992),(1838,252559716987521837668862312452),(1839,31133566520765789206003734),(1840,262463237744553761983627837444),(1841,1031441426750709908),(1842,17614096561584327188257083268694155310),(1843,8781690611767021191318),(1844,8412679160296561352741),(1845,2150158272886700134584118252052486),(1846,3468379745757912309780),(1847,262470492037476332790507159556),(1848,14906410421716219519017),(1849,11363649242107862130708),(1850,71939720383737310022566057),(1851,3468379745756301697044),(1852,846777347407683748),(1853,1040455773166313607),(1854,119687567288493311217205314),(1855,1648378493358686257),(1856,616564868735153834017265303702),(1857,8449433044008532385925),(1858,631424986680973997978596769954),(1859,270246217567690774),(1860,17614096571487847391846150224063021060),(1861,959382182505652357),(1862,11437373172956055117849),(1863,10920927384338698674184),(1864,130857387704455),(1865,119989097627488584571437060),(1866,2150187984958800258232302042628102),(1867,255041945254946268964603609119),(1868,11437445230550093045801),(1869,63473212966837898922990863073946206239),(1870,10330559516384411435016),(1871,38387195256937462955900969),(1872,11363505130768278126597),(1873,15237433991081509568537),(1874,792375319181330021054232731685),(1875,56829324605287432133439569433671221335),(1876,954875284611965077),(1877,119989023840511190087385094),(1878,2693503884329522348057),(1879,10330568516986596392967),(1880,12617996332616565317651),(1881,815249400095998013),(1882,1153052362330087569),(1883,11363464594523139940357),(1884,4685909891719534927894),(1885,855785096552554662),(1886,846844681832268996679970267158),(1887,1121520016099434630),(1888,136904298651817),(1889,63475284052849770200481939),(1890,56221839829148782371831961),(1891,124826276812127629019258942),(1892,1261055727171215367),(1893,756652568838610967),(1894,76773652558580972569018518),(1895,262470492037476332793393266734),(1896,32039854985043497655443502),(1897,208915397386285),(1898,1035941177416278183),(1899,1387199398966370354),(1900,732949363068065805943653335046),(1901,10920792269752002215943),(1902,25502253115),(1903,1012724416409471555385442762758),(1904,25502244917),(1905,810694664184340501),(1906,810695765172363287),(1907,123315119551120691188899906),(1908,1010191111911895880212456988738),(1909,1387164214124453908),(1910,824258248752439446),(1911,144294679154210597108698960016868626284550),(1912,1040455772025577607),(1913,1333091880732368901),(1914,227056332455986),(1915,970634455073768626038872539142),(1916,1387137825308483604),(1917,10920963408737201324040),(1918,140203236565190),(1919,1783483732259881026),(1920,1783483730783207455),(1921,144294679154188313281223648958407906746374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102627c84890811 0x3bbe1fc842b1ddd 0x11bc28581511be9 0x40426d83f91dde) (w 0x3c1664e89ae87f3 0x94276dc04f1db5 0x3b6c28580550096 0x3b6e6a583dc8097)) (q (w 0xd2a710c03b1c41 0x1ada783c1d703aa 0x18dc2fd4f098c6e 0x1162786c5c31e17) (w 0x17c2787c42b00ee 0x5346454f118436 0x24d4786892c9917 0x73c1444f139256))) (q (q (w 0x2d460e78b508513 0x15525bcc1cf16f1 0x73c1c14555839e 0x2a260e78a888707) (w 0x23da61fc1cf187d 0x73c4b948f7839e 0x4e0e7801292e7 0x7200cc1cf0031)) (q (w 0x73c5fc401d839e 0x36560e78d9497f3 0x3a02476c1cf11d9 0x73c7424e81839e) (w 0x39d60e78e749d0b 0x2c425b8c1cf16e1 0xbcc40941cf839e 0x217c07081569027)))) (q (q (q (w 0x204e344881282af 0x1d2a588c0131029 0x643f34f15876a 0x1ad278bc013003a) (w 0x127c22a4f198ce2 0x7f46bc4f1b894a 0x7400c8b109af3 0x3c7631085de9623)) (q (w 0x74c1914f1f83f2 0x18842f24f2183ae 0x9b2792c1f91e47 0x1eaa793c41b012e) (w 0x219a794c013003a 0x2172795c91d021a 0x335471f4ee39dc6 0x11605580449e5b))) (q (q (w 0x2e046458cbf0a15 0x166c23783b702a6 0x3cbe14683da997f 0x1d2a798c3090dd6) (w 0x221a799c38b0726 0x4344944f35873a 0x10ac2854f3790e6 0x164c2c68cbe9e73)) (q (w 0x3cf62df85d29e77 0x222442d810f10c9 0x3cfe0aa8f389113 0x9aa549ca931101) (w 0x7f47004f4185ce 0x2de45448d689e87 0x24a26b4ccf90746 0x1c40ba4bb99772))))) (q (q (q (q (w 0x3d1e0a081709e8b 0x15bc2b3854d0b36 0x46409188109e93 0xb7417182889e97) (w 0x3d3e0a08da69e9b 0x39e279cc1511e71 0x39044e04e7983fa 0x73e54481ce9ea3)) (q (w 0x75c0ea834f119d 0x3d5601884089ea7 0x3d5e1c981e90611 0xf8a7acc05d04c5) (w 0x647944f5b851a 0x3d7617b8e129e53 0x3d7e70986791089 0x322c7b0c2b3044d))) (q (q (w 0x8cc1a54c85990a 0x3d967a6826a9ec7 0x229a744c3ff1d11 0x165445b4f678b2a) (w 0x3fc08586d89ed3 0x13e41fe844e9ed7 0xade15b86329edb 0x158c237810b16f5)) (q (w 0x1fac2df8cec9edf 0x43c549818699db 0xbf47b2410f81f2 0x8cc7af8e1308c6) (w 0x1a8c73f83da9527 0x3d9626585ba9cff 0x3bfa7b8ccb507b5 0x4040888f739646)))) (q (q (q (w 0x300c2834f7589f2 0x75c70988ee9eef 0x3dde2148f769ef3 0x22127bdc53b02cd) (w 0x2dcc47d488585ee 0x17f27bec1d31196 0x2f644604d359a6a 0x227c083887c9eff)) (q (w 0x22dc2ca8f7e9f03 0x272a7c1c5950b02 0x2f646b4c2f71ad2 0x28fe51f87d49f0b) (w 0x3e1449a81cb1265 0xf3c78241cb9efa 0xc845bc822b0696 0x140c0e58bb905ee))) (q (q (w 0x15c444f41cb9efa 0x19f407887b49e0b 0x8cc1bd85c51c32 0x22141d48b970b82) (w 0x2e141908e271712 0x3c145b981fb05ee 0x160c460488581f2 0x21fa7c4c9ad1f0f)) (q (w 0x312453b88a1020e 0x365253bc0f90652 0x2e140fd8a770d7e 0xbdc4428f8916e6) (w 0x24ca442c57701f2 0x22145dc88890a7a 0x3e47be8f830396 0x221646888268397)))))) (q (q (q (q (q (w 0x2de41158c0d0695 0x3e417b83211efa 0x136c6238f7e9113 0x3e434f8c49026a) (w 0x15c42b3889691a3 0x2c2c41d888911a2 0x3e4624813513be 0x24ca0e5c69f0396)) (q (w 0x24a2444c1cb1d82 0x72c44488d18ace 0x22262b389ae8397 0x8ac1a583cf1f0a) (w 0x2ee617b832116f2 0x3e047c1c827187d 0xbdc5c288691396 0x3c41f9486981f2))) (q (q (w 0xd2c11985c50cfa 0x235c61f8a890b82 0x2dcc5c281fb14ee 0xbdc7138bb910d2) (w 0x361c49a486981f2 0x72c434893314ef 0x3dda0e5c0f91efa 0x260c2ca806f07fa)) (q (w 0x70c29d8f7f030e 0x26fc71389b709b6 0x159c4d648699eba 0x21a644288691c4f) (w 0x2304442c141188d 0x21a47c4c87d1f0b 0x1654460486989b6 0x3e3662388c09f17)))) (q (q (q (w 0xbdc1a784db026a 0x474096896f0462 0xc7a434cf0510d2 0xf3c5448b7903ea) (w 0x4b44b782310696 0x23ec17b8d69023a 0x21a678288691396 0xf3c4578c470f69)) (q (w 0xd2c09a815b02ba 0x2de40fd822b0f8a 0x49457d8f7d16e6 0x159c45b4d6985ee) (w 0x136c6238f7f1f1f 0xaf47ac81649eff 0xbdc5bc822b0696 0x3dfe09a8f7e9eb3))) (q (q (w 0xf544b483f516d9 0x8c4624811d025a 0x2e5c3e2834f03aa 0x21a417b869f1efe) (w 0x2db67be8bb892d3 0x2ee608e831d1eb1 0x11a4340865504d5 0x365c542898507ee)) (q (w 0x19342ff46558b7e 0x19544e0868104d6 0x2fec02e8a891372 0x7d40b285c10462) (w 0x2ee45c88e7903b6 0x47417b84db0a06 0x30fa32ac503177e 0x2de43da8b9103ea))))) (q (q (q (q (w 0x1f141a781d50462 0x2db408e812d0caa 0x72c26d8d6912d2 0x3c1a0e5c86905ee) (w 0x3b0444b465587aa 0x72c43485710ace 0x21a616e80368397 0x2a4c4b4c47704d5)) (q (w 0xb24259828905c6 0x19e41a889ff108a 0x31525b6c34f05fa 0x3b0446848319062) (w 0x1c1a0e5c1cb1266 0xd544994bb98516 0x72e0e58bbf86ba 0x23026b4c2f31ae1))) (q (q (w 0x277a783c94b0e1a 0x3c1a6ecc5811bb2 0x18ec2fd4f598396 0x9a408e80a49efb) (w 0x3dfe4ec8245064e 0x1b0c31f82dd16a1 0xe8c7c9c5c71f23 0x17fa7cac8fb16f2)) (q (w 0x2d446dd82570a2e 0x1b0c7c98637166a 0x2c6c4df85c711f6 0x7d44c1813503b6) (w 0x59c0928f95064e 0x140c7bd89cb0a06 0x2bea12bcf590396 0x23c4b782fb1f2a)))) (q (q (q (w 0x4940e18187012e 0x13e45d08a0095f7 0x2bec2a24f7b89b6 0x2bee4e5850309ea) (w 0x27bc725856f1e75 0x2bc43bf810b13e6 0xedc0a384db139a 0x2dc37d87849e77)) (q (w 0xb3431485cb0442 0x185c6cc86570e0e 0x1bee26983b70c2a 0x29403583f70a85) (w 0x3e408e82431ef6 0x140c27a83271efe 0x276443e894b048a 0x88c03c8b228a87))) (q (q (w 0x2e046458db516ee 0x1e243b887130b96 0x150c0ed85d10fe6 0x24dc4df85bf0df6) (w 0x14ec43e894b076e 0x36ec5968b348a87 0x71442b85430c6e 0x15dc2c9858d12c2)) (q (w 0x14ec47d850309ea 0x2e022a1c4d30d86 0x1dc41f08db51abe 0x392c3e7877f0e12) (w 0x1bee1db814713be 0x1bec2a182771f21 0x14ec43e85c71296 0x3cec1c4838f0736))))))) (q (q (q (q (q (q (w 0x2bec29d887d1182 0x252c49b85ad04ae 0x95e7ac89cb0396 0x389a2a1cd931b3d) (w 0x3c9a12bcf0504ae 0x2de42ef849305ba 0x4941938c251af2 0x2e7a37dc1fd0a76)) (q (w 0x9941098c9500de 0x23ec5bc82dd04da 0x99402f896e95f7 0x27647a6811d04da) (w 0x21f457d8e33064e 0x1bee0fe88fb0df6 0x290c3888b0b089d 0x227a57dc7690ede))) (q (q (w 0x252c27a85710df6 0x230237dc9ad136e 0x252c37d8d5f82a6 0x95e12b81cb0ace) (w 0x361c4a646fb8a7a 0x38ce2b389409af3 0x3e3a793c6fb0396 0x3c9e79386fb0e1a)) (q (w 0x159c79dcd87135d 0x1bec79382571eff 0x3c9e2b888968df7 0x177a7c8cd871371) (w 0x15c44484f939c16 0x4945bc83269f2b 0x3e663628a909f2f 0x3dac2374f9b84ae)))) (q (q (q (w 0x212e335884a9f3b 0xcdc6cf80591ac5 0x1fcc3f4877113de 0x51c6864f9f828e) (w 0x3e860838f7a9a1b 0x382a7d1c2210e99 0x382e2f085df0082 0xce621982230671)) (q (w 0x1a341798d731a35 0x3e962b388729ae7 0x21fa37dcf9b0df6 0xef44ed4fa79b0e) (w 0xbe40fa82889f53 0x2de47d5c321064e 0x34343b78c8c9f5b 0x286c45b4faf8db2))) (q (q (w 0x51c6ec8a1b8772 0x1bec7cd81cb1c66 0x38ce64f81748df7 0x95c7cd86fb1efd) (w 0x24d438688a884af 0x24cc29e89288df7 0x24727bfc8650ace 0x3dfa37dc1cb0df6)) (q (w 0x386437d4f7f84ae 0x150437dc2571266 0x140c27a8f7f02d6 0x95c29f89329eff) (w 0x376453b4f7f9efe 0x72c48e81471266 0x3dfc43286fb1252 0x945e7425784ae))))) (q (q (q (q (w 0x3ebc2028a8509f2 0x16fc2b7846f1ed6 0x1bee26d81470672 0x7b61cd869b03d9) (w 0x18cc3bf821f1a5d 0x87e1dc86a31cfe 0x2b5419b80591b3d 0x87c41e88370ee2)) (q (w 0x42c7b58f9f03da 0x319c2c884db01fe 0x87e34281470772 0x5cc6cf8c9f0869) (w 0x1eec3b8871313de 0x136c10f84f90f86 0x51c1dc8c670b22 0x1a8c15a8632843f))) (q (q (w 0x34343b7883b066e 0x1e3c406821f09ee 0x3bfc23787750e52 0x162c2c886850ade) (w 0x87e0a383b918ce 0x3d623c7cc9f02e5 0x1512406c25706c6 0x39b253bc50309ea)) (q (w 0xc942bb8bcf81f2 0x29c45bc8b351b76 0x2cb412e825f05ba 0xd8c47d8637184e) (w 0x320a12fc4d30d86 0x13e42e7810b0c32 0x1f1c3b88a430fd6 0x1bec2178d9f0f9e)))) (q (q (q (w 0x158c0a384db0672 0x13dc5d84a718b7e 0xedc37d8a71085e 0x29dc12f89bf1182) (w 0x26dc43e8f050ac6 0x20341b189cb135a 0x252c1228a3d126e 0x159c12b83630396)) (q (w 0x29c626d8f8c901b 0x151253bc87d028e 0x320e28184f5089a 0x230419c85931ee5) (w 0x29dc4e5825f137e 0x51c26d8c831306 0x21f408580ff1e0a 0x37ac78d425f86c6))) (q (q (w 0x97c4d64339884a 0x3bbc5d8425f86c6 0x29de2b1887d1ef6 0x16474a839b1f45) (w 0x164c5d88af108de 0xccc1798a771182 0x97c57d8337191a 0x21f42e38147126e)) (q (w 0x158c2b783631296 0x97e1b1894b192a 0x13e253bc4251ee5 0xc9264fc173004e) (w 0xbac1ee8389179e 0x1f3c3b887890666 0x97c64a814713be 0xd8c4a5887d03fa)))))) (q (q (q (q (q (w 0x2e4e5c9817484bf 0x72c406856704bd 0x97e1228257147a 0x203679f842b1805) (w 0x3dac23784251bd9 0xf72406c4db101a 0x392c3bf87e903da 0x1b54237872b0672)) (q (w 0x136c40680751ed6 0x42c07f85630ade 0x14e449141ed89ee 0x24cc49481ed179f) (w 0x95c48e8a3d10ca 0x97c12281cb126e 0xce403e8f7283db 0x392c64681731e7e))) (q (q (w 0x1eec3b8871313de 0x136c1fe8b5d0f86 0x32fa5aec92b028e 0x27cc4f786fb043e) (w 0x3dec38484a5080a 0x2d740b88bb11cda 0x136c2b7856303da 0x28f44328147126e)) (q (w 0x95c0e5891d048a 0x5d20f6c25f1256 0xedc454421f9a12 0x72c48e81ed0df7) (w 0xa3c16c41ed84be 0x1dc41f083dd199a 0x367c72587cf0efe 0x11bc3ab84250672)))) (q (q (q (w 0x20c03a8f6b0daa 0x3fc08584f7101a 0x158c2b7814709b6 0x16444fa8f128673) (w 0x1fec0b980751d12 0x367c3e787cb0e26 0x51c26d8f7b1dde 0x22a23abc2130b8e)) (q (w 0xccc33587571cee 0xce457d8c8d066e 0x2f3c2b185c7028e 0x7b437d89331252) (w 0x95c48e8a3d10ca 0x97c12281cb126e 0x50446041cb8ace 0x95e4a4870883db))) (q (q (w 0x97e2cf85a31041 0xce61448b711ef9 0x2c6c3e38a4311f1 0x16fc1fe84db0faa) (w 0x13e418385d28df7 0xc1e52187eb0eee 0x11bc0ed8df51b2d 0x1bc6ae821304d2)) (q (w 0x116422a8c4319aa 0x10a4183879f0fee 0x72c26d85bf0df6 0x29c44e5475787fa) (w 0x3d344b4480d8d86 0x3d7c17e89ff0966 0x2a0a47cc2331c26 0x11bc5918df503d6))))) (q (q (q (q (w 0x25a62b1856f1dfe 0x10945648ad71641 0x5544b48a838b22 0x23e44a58969829a) (w 0x1d5c4df880d026a 0x260c1fe856f0ac6 0x23ec4b684db0a06 0x72c36189cb0d0a)) (q (w 0xc442e68ab695af 0x1f3c3e386e713f2 0x2aac57745cd872e 0x20d462a88c09557) (w 0x1a140e584db060e 0x2aaa183c5bf1396 0x5145bd85cd0ac6 0x100c29d887d021a))) (q (q (w 0x136c5388307080a 0x272c342896d0396 0x51c549894a860f 0x29c409a853b10fa) (w 0x26dc47d8307137e 0x1b0c4db8ad71396 0xff426d8968860f 0x25a61de8f708b9b)) (q (w 0xc4477581eb1036 0x1e0441a87c30dce 0x4340a2899f09f2 0x20342e68a7b10fa) (w 0x25b426d898307fa 0x1b0c4e58685072e 0x136c29d8f88901b 0x72c40686c31396)))) (q (q (q (w 0x5ca183c9b7060e 0xc1a406c14500ea 0x8cc5b643078d8a 0xee40a389f694e3) (w 0x23e456a8c4e94f7 0x165462a8135106e 0x260c47d8503188e 0x3e2429d84db1182)) (q (w 0x30ec3d34a9389b6 0x272a555c45b075a 0x272a549ca930d86 0x2bbe26d8ad79f0a) (w 0x2c6e1ad8ad710f9 0x2c6a5aeca0d0615 0x2a4e26d8a930d86 0x2c2c3bf8f391e61))) (q (q (w 0x1da43b789f314f2 0x2a7441983b70202 0x3cc258dc2ed09b6 0x23025e7c7890dce) (w 0x171c12289831636 0x72c4a5839712da 0xfb460b8df49807 0x1fec58587750616)) (q (w 0x29e477387770ade 0x1db43b785910b16 0xee41998c670ed2 0xbb41cb84db0d0a) (w 0x1c443e0844e87db 0x113e3ad876313de 0x14ec43e810d13da 0x300c6af839712da)))))))) (q (q (q (q (q (q (q (w 0x171c0e58a931296 0x8cc69a4307860e 0x17ae2f588369527 0x22aa601c8851161) (w 0x1b141834c17910a 0x8cc62189be860f 0xc1c7134c3b8426 0x26bc62388b6989f)) (q (w 0x1afc633c4db0ace 0x14fc4bc4cbf826a 0x313c1838cbe99ab 0x158c3ab8cd4997f) (w 0x5ac42f83670ade 0x26bc5388685134e 0xd9c28188e7134a 0x172434e47578ace))) (q (q (w 0x29e44fc87770612 0x2742e689788b93 0xccc166821304d6 0x1e043b483db1582) (w 0xbb434283b90b92 0x136c4a089a5135e 0x159c0b5885f072e 0xd9c18381cb0eae)) (q (w 0x313c35f8cbf189e 0x1d5e5ea8c368b9b 0x26bc5eac885116d 0xc1c62784db0d7e) (w 0x32fe2528f48986f 0x17341838c3710e5 0x2fec1f845cd8ace 0x335628285ee986f)))) (q (q (q (w 0xd746c3813518cd 0x43a633c307189e 0x2c2c037883b18aa 0x13dc7b485071eee) (w 0x3a02684c42909b6 0x1a941fb83ad1e4a 0x2c2c521883b09f2 0x34247b485070f8e)) (q (w 0xd7426d8a2b0852 0x21ca684c68511ce 0x29c44d38d0917aa 0xd7426d8503135e) (w 0x72c6338d8711ce 0xc1c62785cd06ba 0x2c6c45b4c678ace 0xe5c122853f12f2))) (q (q (w 0x113a58dc1cb0b8e 0x3cdc439830b028e 0xc144a082ed1636 0x17342e38c4f060e) (w 0x319c49b81cb072e 0x90e15d8242860f 0xc1a2e6c2130669 0x30043ec43078ace)) (q (w 0x396258dc5831b06 0xfdc3ee4c4f876e 0x15bc2b187068fbb 0x26d64da861c98cf) (w 0x141c2128eef1ee9 0x20dc2b18a4315aa 0x16540a58151106a 0x2304684cc4718aa))))) (q (q (q (q (w 0x25b426d853b1306 0x1da2686c9ad0396 0x136c1f683330b92 0xee41768685072e) (w 0x1bec34c85ce87db 0x1f1c3f585bf07fa 0x30d22e4c4db0faa 0xd2417185f1166a)) (q (w 0x9a413682130456 0x1fec2e489b703fe 0x26fc21487d50f96 0x4d447d84db12e6) (w 0x209c04b835b0396 0x34344e58307145e 0x39144b745c990fa 0x70c6ba81870232))) (q (q (w 0x73c1718571113e 0x30ea08cc35b11f6 0x106a0b4c3fd02d2 0x3c9433086fb899e) (w 0x10a40b489b70c42 0xbfc709834f137e 0x1bc04b808f12de 0x73c27a82e30232)) (q (w 0x272c226835b11f6 0x28b418389ad1a1a 0x46643e89ad0b92 0x2c2c1fc8f391ee9) (w 0x1dbc2c9858d1486 0xedc5088e590ed2 0x5a61cb84db153a 0x25b40e581cf9182)))) (q (q (q (w 0x46608c8a2f1296 0x3c020e7c96d039d 0x159c08c43f99646 0x17260b58c828233) (w 0x13c05484c30195 0x1edc775885700a6 0x2b7c0e28b230dda 0x142c4b08eff0e9e)) (q (w 0x283417885770b26 0x1be4188830b0062 0x158c53c8a9f13de 0x1c2c384870f0ade) (w 0x15c444f88c102e2 0x25b426d850309ea 0x26b4086816b072e 0x2bbc0e585c903da))) (q (q (w 0x1982029c5670232 0x334c1ee4119899a 0x17260a383ec8987 0x1ede02983070d1d) (w 0x219c42e815307d9 0x172460b43ed926e 0xfb61f6893709b6 0x230c08683971539)) (q (w 0x1edc1f6887f129a 0xfb6029853d0396 0x142c4a284231df9 0xff422749618faa) (w 0x277a227c9ed1b66 0x27bc3888d9f197e 0x113a4b9c75b0ec6 0x51c176810d09b6)))))) (q (q (q (q (q (w 0x27bc4b08b64889f 0x5c43858709050e 0x113422788ab0282 0x113e49b810d09b6) (w 0x219c42e8169145d 0x16b40e5885f0f6e 0x27b20b4c0530a7a 0x24ea4b0ce2b0eba)) (q (w 0x113c4b08a2d8a72 0x14c0e583970f6e 0x20ca0b4c3ed02d2 0x2f321f6ca19161a) (w 0x136c4b9444f828e 0xedc4fb4961828e 0x159c1d5887292e7 0x27b2029c053060e))) (q (q (w 0x159c4a085c912c2 0x72c1cb8053021a 0x14e3db893702d2 0x9920b4c57110b5) (w 0x9aa183c1d303aa 0xeae119884508c6 0x118e219842f1cdd 0x11622e4c4231bd1)) (q (w 0xb6c14447b7804a 0xebc78a42db85c2 0x2a7c7aa831085c3 0x29c24b0ca791486) (w 0x1c240b849f786ba 0x2bbe0b5854094e3 0x2eca59ecb3d0a11 0x16ea5e6c2190856)))) (q (q (q (w 0x343a258c4b1095e 0x19ac54249dd93ba 0x108c1098bde986b 0x320e1f38e889877) (w 0x250265fc62901a1 0x1d740b94a2d945a 0x104410385e09a1b 0x35d603385fc9a5f)) (q (w 0x27646d809d1529 0x2eac3fd8a5106dd 0x16fc3b4876d0fd6 0x102254ac2ed03ca) (w 0x1ec2204c7f505e2 0x1fd600e80130032 0xc426d9cdfd125d 0x18e463f4dd98eba))) (q (q (w 0x11846894c7f8c6e 0x1f22230cb2d067e 0x18e421c46318c62 0x37a615d86588873) (w 0x2a561dc8a951d31 0x2e6a163c2c71bd1 0xa643304b9b9516 0x38ec2ef84651bd3)) (q (w 0x37a42ef44658bba 0xa642ef4de99c76 0x84c2e442999c76 0x1a041af85408b93) (w 0x1a841d98bfe9bd7 0x31fc0684dfd8d4a 0x37ee2148dfa9c27 0xa22715c8f108b1))))) (q (q (q (q (w 0x3d1c4534e459a4e 0x22da73bc7131cb3 0xcfc2ff4e7f9e8e 0x3b9e0408d109d13) (w 0x12e39c87c70095 0x1c1a789c0871685 0x1fec2f84f1585de 0x180e04386028be3)) (q (w 0x1c220c5c5530315 0x2bc24c45539c96 0x3c960ee83089e37 0x13ca5cdcb9b1649) (w 0xe1c07ac0f50aae 0x2f322abc2fd160e 0xbdc7414bcd82aa 0x3cc61aa8f5c9d07))) (q (q (w 0x44a6a1c4e11a85 0xfa46b1411390be 0x3d267908fac9ac7 0x2b7a7aaca091f55) (w 0xfa474a4adf87ce 0x3bbe1f48eee9d2b 0x25ca231c3e908c5 0x1c6424973827e)) (q (w 0x35ce1e18d72990b 0x3c0a1b7c1e506dd 0x339c5af4f038856 0xdc616b837096bf) (w 0x362a781c3e91e05 0x21c53f4f5997f6 0x3d762e185b694ff 0x3a5a7afc3651b0d)))) (q (q (q (w 0x1c3442e4e97876e 0x3dc643c80529ed3 0x72a7bbc41b0bc9 0x271c0294f7b92fe) (w 0x3e1604181769eff 0xd4a7c4c4630bdd 0x12cc5be4f8d8cea 0x2df66348e4111f2)) (q (w 0x1c22720cd490bdd 0x2e6c1ee4aad955a 0x306e60d86a69737 0x51c2a1866b1765) (w 0x2e4e0408b928a87 0x9327cdc8190e71 0x51c575424d9a4a 0x3a0c5c28f8295d7))) (q (q (w 0x3e0e47d835705ee 0x35b27cfc1530331 0x2e7a6b6c5c30c82 0x1c3445d4fa38426) (w 0x30ae10d8c2a9f57 0x2304622c1411889 0x1dc43fd8a749f5b 0x1dfa53ac7cf0f96)) (q (w 0x3ec61f08faf9c96 0x27cc4f78bc11c65 0xd32719c77f0f06 0x38f46c24fb38cf2) (w 0x306c2834e3d8b86 0x1a9a60dc3bf0b2a 0x19e43148353075a 0x108c09a85fd0bfe))))))) (q (q (q (q (q (q (w 0x27bc50a8abb0a12 0x3c2c47f4fb58b02 0x39d2785c1d503b2 0xa0431d8e3508ee) (w 0x39d664b8b9a88ef 0x3ede7a38141140d 0x2f4a7dcc52f12f1 0x5c25e9c08703ca)) (q (w 0x36941864a07940e 0x3eee178813b1b4b 0x281a7deccf716bd 0x229a503c4e30276) (w 0x278c0b84fbf877e 0xc440f5881a93c7 0x1bd43994fc19dd6 0x3f0e26a865e8deb))) (q (q (w 0x3b627e2cd2507c1 0x12946b14ed983c6 0x3f262e18ace9f8f 0x3f2e3a385951aed) (w 0x179c1ae8f7916d9 0x1a44224b6d8466 0x9d40da4a939526 0x9d615e8288836b)) (q (w 0x27bc50a862911e5 0x16c421187d90bfe 0x2e6a15ec5811626 0x27fc5db4f79877e) (w 0x1a841d686290bfe 0x16047da866513c2 0x21125dbca1513de 0x34a7dac3f507e2)))) (q (q (q (w 0xe643a540d38346 0x8cc5db41a3871a 0xe66177830a871b 0x22fc3c585c911e5) (w 0xe4c7ad83108b93 0x27bc50a85c88727 0xa0a2e4c581028e 0x28547e548bf876e)) (q (w 0x741f74f5b93de 0x106420984810032 0xfa41f585069f97 0x3f3e03483509f9b) (w 0x3f4603a842b13c9 0x3bda7e9c04f1ac5 0x121422c4ef78d9a 0x3f5e0a28fd09fab))) (q (q (w 0x12728c1471ca1 0x2aea002c1e503ba 0x2a921f5c3e907d6 0xee46f88daf15ce) (w 0xecc6924aa58b02 0x127ecc3e307ba 0x16194893705da 0x3f4a60ac4231829)) (q (w 0x3f4e284850b0afe 0x16a623884750b51 0x162c7edc4e10a11 0x1b2437e81149fbb) (w 0x54449c4fdf90be 0x138c7584fe19646 0x55c27185089d63 0x55465141579fbe))))) (q (q (q (q (w 0x79459886129947 0x34863a68d209663 0x184a7f1c1c9116d 0xbb43094a499492) (w 0xc441788cc09fcb 0x3f9e55681709983 0x3edc3858a79143d 0x368a7a7c1051e9e)) (q (w 0x2d727dbc1710eba 0x1c2c3848a7913de 0x12fc1fd4b5d82e2 0x13643348c1887f7) (w 0x54c59988329833 0x27bc70e4b3385da 0x20c4c14e1d93e6 0x38c6f14fe990ae))) (q (q (w 0x9dc1e84de385ea 0x1c244f789e887a3 0x3fb60828b5c9fd7 0x397a7f7c66d1575) (w 0xd2c1a68213026a 0x21fc3d089849fe3 0xdf43b34ff39186 0x37640bb437d9886)) (q (w 0x3fde1ca81051feb 0x29c27fcc70b02e9 0x2c5422d478b8f16 0xcd43348e4094e3) (w 0x17342fe4b159766 0x390604188588b9b 0x3fee0ec85b711dd 0x150e2a1866d1629)))) (q (q (q (w 0x36d27fec59f1b75 0x40064c18fff810e 0x174a801c21b1885 0x3eda802c1e70802) (w 0x5045ae5007828e 0x402e1798e60a013 0x86c2a1c1470a85 0x86c2148542a01b)) (q (w 0x2dbe5b78e8ca01f 0x404672587091b69 0x29fa809c21b134d 0x7947fb4bd197a2) (w 0x405e21489a6a02b 0x3d1a240c48107e5 0x1f522a9c3b70aa6 0x165480850198cda))) (q (q (w 0x108c75e501b8772 0x1c242ff89f313de 0x51c5cf81750426 0x2f5e2ca8bd69d7b) (w 0x349280ecb2d1511 0xb3c1f0501f8eea 0x38460428e10a043 0x54c306502383b6)) (q (w 0xef481043c7878e 0x408670e87d88c1b 0x3f7a812c2df0511 0x282446550279d62) (w 0x40a61df88b69413 0x3f8649c814b1fc1 0x7943098cc11031 0x40ae03d8b7a9983)))))) (q (q (q (q (q (w 0x16c2816c07b15f1 0x73650a89ef039a 0x127441b8ad51575 0xadc3504abb99ee) (w 0x40be11d85fe856f 0x1a9a818c4bf08dd 0x3d444a643c98792 0x3a4e0a68e929ea3)) (q (w 0x40ce3038a5f1375 0x310c3a882b51ac1 0x3d426b0d03314be 0x17327a8c4230852) (w 0x369a2e6c4230a0a 0x3f436c4da7828e 0x1e5c39950358212 0x40de20784688f2f))) (q (q (w 0x1ed281ccaf90da9 0x1f8469d503b8242 0x40fe70e88baa07b 0x2b3a69dcd3b0cbd) (w 0x2d6a820c1d303b2 0x19944e750438852 0x28544f787470b2a 0x36d445b4747916e)) (q (w 0x40e08181a2a08b 0x35620d1cc910fa9 0xb845bb86d51d26 0x3f45034d59875e) (w 0x411e52b8f2c940f 0x1432824c07d1a39 0x31c2825c1450866 0x1e445374c7189c6)))) (q (q (q (w 0x1ac2244a6f8852 0xca826c5f90bf6 0xd5475d403383ce 0x2a5c5374ebb8466) (w 0x1d403e87d913de 0x29be2148ae50b62 0x1d4e16c86e10ea5 0x10a40438bd7116d)) (q (w 0x1cc21989e4a09f 0x51c75c5051828a 0x8fc6d78d76a0a7 0x230211fc581028e) (w 0x40846c14d7797ae 0xf1e2ca83c6a043 0x7ac372838b0611 0x3d5c1138e5d0e5e))) (q (q (w 0x2bf4645833302aa 0x89e17687710dce 0x2cda57ec1c50b75 0x19b45424f57872e) (w 0x41560f283fd11fa 0x331c3f7882b156d 0x20ae305860503ca 0x2ada82bc1331865)) (q (w 0x147c4c7505993f2 0x2adc497505b8ace 0x267482d89c2a0bb 0x26a429289c2a0b7) (w 0x1a8a82dc99d20b6 0xff468c505f9516 0x418631c8c4c9a33 0x3d5a50bca17156d))))) (q (q (q (q (w 0x285c6734f57877e 0x331a831c60b0c0a 0x181c0f28a211532 0x2ba610a8ae8998f) (w 0x3f7a832c615156d 0x2c8c3d68eff0aca 0x19a4283506790be 0x22ca834cd5d093e)) (q (w 0xedc18b506b8b06 0x14545fd8448862f 0x17ec2fe834f0c72 0x2ba463b8334a0db) (w 0x31de17680fd0212 0xf161e282210ead 0x17ec2fc806b0479 0x1f045858f6c8eaf))) (q (q (w 0x2a027b6c4db0e22 0x1b62837c1e307fe 0x41c62378137027a 0x258633682f112c1) (w 0x41ce0eb81d90cf9 0x95283ac06b06a5 0x79404387670556 0xdc04f826aa0ef)) (q (w 0x33961fe8ce4806f 0x41e62ef82a11c75 0x17e2691c0871a45 0x5c283dc6410882) (w 0x150a011c1750046 0x21aa83ec2230866 0x1b62435c2d30736 0x27cc5e08c8d0046)))) (q (q (q (w 0x2e0283fc77f0f06 0x1240268d551bc2 0x5d42b38c990093 0x154c3848de30046) (w 0x35560a385831c3a 0x1f640ba80c70b61 0x37860a38e4b0e12 0x15fc840c56908dd)) (q (w 0xe3c168874d1bc2 0x157c1ee83e10736 0x15a40268e6e9bc3 0xcdc2bf802302ea) (w 0x27cc7258bc1191a 0x157c6f0877f0f06 0x1ac7864de1828e 0xe7c7924e6f9dfa))) (q (q (w 0x55e81381569e4b 0x409e1038c2517c9 0x1312841c55f08dd 0x58407b42d185a2) (w 0x1ed2842c4ef05fe 0x421e31486370d46 0x15b43d98d17003d 0x14ac4c3401f8ace)) (q (w 0x14f435f8deaa113 0x422e29f90890a06 0x5740ad80210f65 0x29743d68c491fc2) (w 0x12fc56a856d0abe 0x315451c88370972 0xc144c789530d0a 0x26242c0816b1452))))))))) (q (q (q (q (q (q (q (q (w 0x422c84489950a7a 0x22ca0aec35f1166 0x1b72844c3970dba 0x20ec62a508b872e) (w 0x42362c1850d1616 0x952847cd871329 0x2e3616b8085171a 0x22cc1cb86dd211d)) (q (w 0x26240ae892506be 0x3204286415d8a7a 0x3582640c9ef178a 0x2a5c5f787d50aa2) (w 0x1c2424f87eb13de 0x27940ba8a710e16 0x154621485bf0bce 0x254c347890b010e))) (q (q (w 0x1a7c4c5815d10de 0x5744378bf70d82 0x3c2433885b697ef 0x197a849c6c12123) (w 0x213c31b84d705ca 0xeb45448397171a 0x424c0f286c111be 0x424e0758164971b)) (q (w 0x242c5c68d311249 0x1b045fb898d0d1e 0x11346f54b8d9316 0x2e365c686bf0a06) (w 0x140c22685ad0a81 0x15dc6a74bf782ba 0x31544594deb8c52 0x2cc284ac737142a)))) (q (q (q (w 0x20bc41486e70fda 0x135c3308615156e 0x95416682d7109e 0xe5c34281e5212a) (w 0x265460489250d8a 0x5744378087171a 0x1fb64c58bf71312 0x242c5fb8ec11311)) (q (w 0xd746e447ed8fda 0x2cc62818bec9053 0x190e238848f0c85 0x1f525b7c2ed16dd) (w 0x1c2453c89ef143e 0x287e08281710e16 0x24325c6c6270cb5 0x10742804bf78006))) (q (q (w 0x11c400784b31b1a 0x3ac29980690892 0x19a443d4c0981e2 0x7642fe4dc9a0aa) (w 0x79439d509583aa 0x3b1284bc3b905da 0xa140e981d704f2 0x3840168e5c9d8b)) (q (w 0xc2c12382ab00aa 0x1b9c1ed8df114b6 0x421c41e87890ee2 0x6c1dc82ed158a) (w 0x1a1446a80170022 0x1842843c8ef072e 0x352480146118772 0xe5c72d50999d32))))) (q (q (q (q (w 0x239c16685811d8e 0x231c1b3853d060e 0x195272dc3b92132 0x4400d87e306be) (w 0x1956142827f002e 0x6c04e90970f55 0xba04ec0170022 0x1db4169838b0ff6)) (q (w 0x79474c8e9f0c22 0x396c04e83670f56 0xee400b80110036 0x2761b28ec4805f) (w 0x238c47f802f0ca9 0x5c04e88150a56 0x273a017c01b0022 0x1f1c3fb8d6113ea))) (q (q (w 0x1eac40c856f0ac6 0x237c1fe84db00a6 0xe5c29f85370f62 0x5c40a88f511aa) (w 0x16fc2f3801b0022 0x14ac471802f0d3e 0x421c47f402f813a 0x76447d85fb1ff6)) (q (w 0x3fec32a88ef03aa 0x23ec04e8815005e 0xbe00d8011002e 0x4429f85370835) (w 0x74c2f085df0926 0x23ec01788eb03b2 0x5c69a402f90c2 0x1f4204ec1d903aa)))) (q (q (q (w 0x28d42cc438b891a 0x7640e985de8b33 0x357421384548c23 0x1eae1d783dc8cab) (w 0x1b423e8c1011d55 0x346a0ecc1d903a6 0x4346e446d18786 0x23565d48d9e902b)) (q (w 0x282419181310751 0xa140e981d704f2 0x12c422442799196 0x23ae1768dd28963) (w 0x402a477c5670f65 0x8c646833300ea 0x1dae5e0876b02ea 0x23d607f810b0da9))) (q (q (w 0x1c1a4fac0871d39 0x28262b4855f0afe 0x28d62b68cdf0a01 0x136c53f8ba110f5) (w 0x373c21290829743 0x142a5d4c58313d2 0x8c41314d1b8cca 0x3f43664d5d86aa)) (q (w 0x322c7468c989b93 0x27b26e9c329126e 0x402246ac4db11aa 0xebc5044e5b821a) (w 0xf8c1ee85b1055a 0x3f40f28fba9413 0x3a7e29b89949d3b 0x1c242bc8a971ac1)))))) (q (q (q (q (q (w 0x5d44f284b9097e 0x358621485e714e2 0x1bc0418f4110b1 0x150c1098d611d57) (w 0xd8c43f8971028e 0x26e429789af126a 0x261428f89a30852 0x2fa6b0c9950a66)) (q (w 0x1d404182250dea 0x8940dd8a568deb 0x1e8c028816f2092 0x6fc25586f50e26) (w 0x1f2c1d682b50e4a 0x3fc472f8d910f9e 0x230c64e814113d2 0x10a46b0894d05ee))) (q (q (w 0x91443f89710b7e 0x26144dc893506c6 0x268c29789af0a66 0x2e22028c9950a3e) (w 0x5bc39080f917f2 0x1f9421187130bfe 0xbdc2608d6f1626 0x17460487b48377)) (q (w 0xb6c390826b0bfe 0x14bc4d783630512 0x8cc17b851f13ee 0xb6e4a688ff126a) (w 0x4843da808d1e81 0xb6c14083751eaa 0x14cc4c281bb10b2 0x4d411983631346)))) (q (q (q (w 0x23fc49a8ebb13ee 0x26bc4a6851f193a 0x25341198eab0a5e 0x24d41b18533130a) (w 0xb6e1b18f408377 0x28d2255c56d1141 0x1f94504861903a2 0x1c4438987eb0f0e)) (q (w 0x25c44e381750e16 0x7461c48147135e 0x27cc66688dd05b1 0x1c2c38487eb13f2) (w 0x11bc5f4875902ea 0x74425c84bf0abe 0x51c4d78971138e 0x84c69a41d18712))) (q (q (w 0x74433585bd066a 0x5d438489f3048a 0x7464d18147130a 0x392237ac08d1541) (w 0x9ac5b8837902ce 0x1ed427581d100de 0x216419482e70dea 0x76c43f89cb06c6)) (q (w 0x7f44dc81f503f6 0x272c28f852f0a66 0x23411a82da83a3 0x21640e88a6b0f6a) (w 0x7464e5836303f6 0xb0619082c11ea9 0x1be4066819d17d1 0x4c40b788a10e1e))))) (q (q (q (q (w 0xd8c16682c101f2 0x67609884aa819b 0x8bc1eb80cd04d5 0xc847aa87b50cf2) (w 0x2822066c36314d6 0x1c4438987870fca 0xe245f482d502ea 0x1304041819d019a)) (q (w 0x27040dd814703a2 0x26144d789a300a2 0x7d4299852f0a3e 0x25c44e381fd03f6) (w 0x3a7c43f8935132a 0xb4c50440519396 0xe244b889c717d2 0x1c4c3f287110f0e))) (q (q (w 0x39c2066c14702ea 0x12e425f855f0eea 0x5d43888787019a 0x26bc4d18087028e) (w 0x14cc297851f130a 0xe244e58971138e 0x2f644d740cd9236 0x83459880028377)) (q (w 0x21fc48d829f0b8e 0x170437187b483a3 0x2fe41448b8906f6 0x81c2e18d8d0e42) (w 0xc5414f81d11372 0xc6418e88ff1892 0x272c43f80cd129a 0x3364e583190376)))) (q (q (q (w 0x14cc28f8ff31345 0x270429789af1236 0x230a066c9cb019a 0x74609a816f1fd6) (w 0x504600870902dd 0x84c4d188c3193a 0xc8407c81d1069e 0x40344a682f706b2)) (q (w 0x268c29789af0852 0x14cc4c280870a3e 0x1ba412a41d19236 0x15fc21289e484ab) (w 0x1f9476f8ba88583 0x1c4c4f78e1d1756 0x36d47e887090e1e 0x246c0438971138e))) (q (q (w 0x230c64e8141135e 0x26144d789a303a2 0x76c299852f0a3e 0x110483041d190fe) (w 0x2704807898485b7 0x14406681d0862b 0x26544e589351d3e 0x33629789ae80a3)) (q (w 0x2f420e8c5331309 0xe5c7fa431d85da 0x261404381db01f2 0xde648d887f0a66) (w 0x3624374cff31381 0xa8c299851f1346 0x279c2118d8a91bb 0x1ed46d088c301e6))))))) (q (q (q (q (q (q (w 0x34463f81910ab2 0x26bc1828ff31382 0x228443f8985010e 0x21fc4c280871fee) (w 0x13ec2ec8413035a 0x82414f82a111ba 0x268c29789af060a 0x3fdc45083790a3e)) (q (w 0x14cc4c2808703b6 0x1ba20c8c91b10fe 0x13a42ee861f1c26 0x26bc20c85011afe) (w 0x147c4d1852f0322 0x64648d853306f2 0x14040d684e90329 0x9ec14f800f0086))) (q (q (w 0x644632820b041e 0xc140ed8ff71142 0x21fc2998985010e 0x5d20c8c3791236) (w 0x6560a38a5b0eba 0x272a105c61f0bb9 0x256439d41918322 0x2c52107c94d05da)) (q (w 0x6421bcc21b0852 0x272a0c8c9cb0a6e 0x12e458945d98a6e 0x2ab40ba46e98afe) (w 0x237603a82231143 0x283247ec5bf11f9 0x256639d8dbd14aa 0x27043e586350be1)))) (q (q (q (w 0x3d445be89e90dd2 0xa2c7408bed0422 0xeb41dd8f01044a 0x1b54407873312b2) (w 0x3f408486d91646 0x26140a08b5d1fa2 0x147c29989a3193a 0x23fc107832906ba)) (q (w 0xc140ed8971138e 0xe5c461887f048a 0x26bc760820e8423 0x6444e581db0422) (w 0x265402888c30bb2 0x1d402a817480a3 0x83e6ba8d0e8323 0x2ba2108c4a90c69))) (q (q (w 0x129474a42258722 0x5147a282d88be3 0x1d2c37286d50eaa 0x1b961f183dd055a) (w 0x69e0d38b41035d 0x23f24acc4850815 0x106402248fd83ca 0x170c0738c4c808b)) (q (w 0x29563618ce281cf 0x295e3068d4d0e95 0x16c208cc6230231 0x30442864aa19a46) (w 0x2ab60a389ef1d46 0x2c2573cae71a0d 0x340459b40b188ea 0x2cc60e58924962b))))) (q (q (q (q (w 0x18025a0c2d718bd 0x1dc45c046019e32 0x2ea6164828896fb 0x292e3b887f91495) (w 0x2f462df8ddb0bdd 0x2c4626584cf1621 0x198432f82a51751 0x30840684ba986ea)) (q (w 0x304607a83849803 0x20da610c2f315d1 0x292e351883d1496 0x31342fd806b0961) (w 0x2cba632c5390b86 0x2cbe2fc85fb00d6 0x276a60fc4cd183d 0xc0407b4c3d987a))) (q (q (w 0x338e30f8d8881ef 0x1d45914d019f96 0x7fc5674d0780fa 0x3bf473784489a47) (w 0x358629289269a6b 0x1e4065802902ed 0x35d64e887068053 0xd1e33d83470a31)) (q (w 0xd3a15bc2b70d49 0x40da352c2ff02c2 0x1eb221dc0910876 0x160431589cf1696) (w 0x36462be87069697 0x33ca6edc51f1265 0x1a442ad4e138832 0xf8c1dd8ece8ab7)))) (q (q (q (w 0x359a724c15907c2 0x299c7424d678972 0x3a0668387ac94cf 0x1af21bfc37f04e9) (w 0x48c0584e9f8a22 0x106a091c1c3001e 0x1dd201ec03d092a 0x1a742c88d4b091a)) (q (w 0x20bc6958d4f0d46 0x1a143ad86e7142a 0x37260848dc89a57 0x732751c49d20d1) (w 0xa6c13a41cd8b02 0xd45b9427586ea 0xd60fd823306aa 0x11dc23884af1719))) (q (q (w 0x2fe45c6c2dd0e06 0x14cc28f80d10cf2 0x33c45a54eab86c6 0x273c286840109c2) (w 0x2b543fc8bef0ba6 0x160441a88370fd6 0x33c613e84290b7e 0x13845a584010f6d)) (q (w 0x297c2868bef00aa 0x10a46788c43139e 0x2b5441a87eb0b02 0x16fc41b87f915c2) (w 0x297e2b38a288f6f 0x179c52f90330f6d 0x1ede41b87f910be 0x3cb25a5c027080d)))))) (q (q (q (q (q (w 0x27bc28685070cd2 0x4f41fc4cf1952e 0x4f459143f9826e 0x10fc7784ec1826e) (w 0x2b462788ad09d8b 0xbdc19083430db5 0x23a416483528db7 0x207422442c98472)) (q (w 0x17f42598edf803a 0x13c427780150b86 0xdd419f83209e33 0x10e400e4f4185ee) (w 0x177c249841b1e8b 0x155c4eb83190bc2 0x13ac339800f0b86 0x3c627880f109de))) (q (q (w 0x3c47a08f190bf5 0x3b7a076c5c301da 0x17ec1a984b302c2 0xe0434a80150bfa) (w 0x170c17b80ed0cfa 0x177c2498f4481e3 0x275c18d8e0b0bc2 0x3c436d812101d6)) (q (w 0xe141bd86950702 0xbdc2e180ed0cfa 0x3c61ce889281db 0x170c11c8d810511) (w 0x3c7218cc0ed0036 0xb241a782890636 0x3b400d82f701d6 0xc92164c5c30632)))) (q (q (q (w 0xc6e10185df054a 0x22da278ce271325 0x275e4cb86db98aa 0xb2418d8f7d0511) (w 0x170c00d80ed0632 0x382c61940ed85ee 0x30e2164c2071a5e 0x11ec192828909e6)) (q (w 0x177c2248e0b0c42 0xc6600682071a5e 0xfc2619cfa510dd 0x23a40ea823b0632) (w 0xbdc2e185fb0bf2 0x3b141f7431981da 0xc6c2f080411c16 0x3b417b85c30406))) (q (q (w 0xd641ab85448083 0x3b1411d85fd17f6 0x25ba18dc2f70b86 0x1774474c645156a) (w 0x170c18d83ef17f7 0x151218dc31901da 0x3a0c69782c906b2 0xb2617b85c30636)) (q (w 0xc6e3228ab511f5 0xc6416481d30bbe 0x410404e42c98b86 0x3f2c10580188633) (w 0xd4c1c0867d09d2 0xbdc2fb844900d2 0x170c6938d810512 0xe0631c82c90632))))) (q (q (q (q (w 0x17de11d820712dd 0x30e62f08be507dd 0x30e43228ab50bed 0x3b41c085fd0476) (w 0x177416483190b86 0x17f411d8c391a06 0xc6407685c30702 0x81c61c43818592)) (q (w 0x17ec2fc823b07e2 0xb2418c80ed0b86 0x34bc2078bfa8bef 0xb242fb83811d8a) (w 0x17e2164c0ed0b86 0x340c1f885dd11d2 0x170c0768c39040e 0x184418d85fa8703))) (q (q (w 0xc6e2e1838103aa 0x4a1c0c4471de1 0x17de1f784170c72 0x17842ee820711d1) (w 0x10414484ed0bee 0x17f42fc90950472 0xe0418d80ed05ee 0x39122fbc5c30592)) (q (w 0x178420b801309da 0xbdc02083f1040e 0x170c1c0831b01da 0x10616485f70882) (w 0x440e981d91bc9 0xc6c2fb843d0082 0x1062e182c90702 0x2612076cc551235)))) (q (q (q (w 0xb264bb88b118aa 0x1a1418dca8d0d45 0x11060b18c28887b 0xbdc5c288f71891) (w 0x18465a28ada8bef 0x371a474cfcb0bb9 0xe0a546c23b088a 0x1e5c7b04b4585fa)) (q (w 0x8bc5bc4797886a 0x382c6dc888f0bf6 0x223e1b085c303fa 0x24d4745903b0a01) (w 0x135c57e4bfb932a 0x13960e284e495fb 0x373c2d8855f1c49 0x34be2b487069873))) (q (q (w 0x36e61998f610669 0x3bfc07f810b1645 0xf6c148869c9b8f 0x1d9427c4de58736) (w 0x51c5ab83368ecb 0x4cc8134b5789b6 0x2c600780b09c4b 0x2ea2022c12f0089)) (q (w 0x1643cb4ba984ea 0x34863038d208f2f 0x190a1b7c2ed06dd 0x109437446438926) (w 0x17de79085f68dd3 0x3b9a49ccfcd1271 0xb5c5c94e4585ae 0x11de13b84769727)))))))) (q (q (q (q (q (q (q (w 0x3f82745c0fd1f75 0x51c3c54edf9f9a 0x9ce13982d08f17 0x2372168c11120dd) (w 0x29e466048dd8286 0x9ce1398e649983 0x37406a82bf0185 0x39962698a54857f)) (q (w 0x182c3048db3128d 0x3b9e302905c9b67 0x1f3a671c40d19c5 0x1a447fe4b7d96fa) (w 0xbfc7114ef18d86 0x315e5448c569c47 0x1552462ca891189 0xd547a44aa39546))) (q (q (w 0xaec2fd43558e06 0x3e4a15dc671166a 0x3c662e18f4303fa 0x203c237858b056d) (w 0xe4324826c856f 0x7f478c888f0bbe 0xd861b085c31e86 0x30c215bc68b056d)) (q (w 0x132c576468b84ee 0x2a2c0e4488f899e 0x50c7b54c3198aa 0x341c78ec17702ea) (w 0x3c862c28b7f08de 0x1d436c8f6b122d 0x126248bcf1d00fa 0x3d060598f1d8c46)))) (q (q (q (w 0x1782667cccf049d 0x11148304f458822 0x11162e1820b0032 0x37727a8c3b91495) (w 0x14223bdc3b90ef6 0x51c6cf85f18be2 0xccc194896a9ec3 0xbb47bd4f93828e)) (q (w 0x15bc74a4f7b9f26 0x15bc6f287069f27 0x1f3c3e3878913f2 0x86c10c8f931b3e) (w 0xcdc2c8858b042a 0x51c26d83b90c1e 0x1ec08581729f27 0xcac6f28ae89f77))) (q (q (w 0xcae17a82f30cce 0x10bc3888ca71dfd 0x86c5cc8b570ede 0x19c42db897d1f9b) (w 0x3f464c1894f12fe 0x2c2c4ef857709c9 0x2e645cf876f11e2 0x3f860a3816b0436)) (q (w 0x23c41bf80f91199 0x3af45968e6d0fea 0x16cc2d1865f0d6e 0x3bc46dd86370aee) (w 0x25ac7e88fe112fa 0x242446d893b1162 0x1fd60b589850d86 0x349405480b70191))))) (q (q (q (q (w 0x1d3442688f103c6 0x3be418889eb0dda 0x1be43a7846f09ca 0x15dc2c9895114f2) (w 0x1c2c387856f0ac6 0x4341cb817116ba 0x361c0a083591246 0x24244a7897f1162)) (q (w 0x1fd40cb816b1306 0x722054cf95130a 0xcda05bc3bf1972 0x24dc1dc83330656) (w 0x3c7c14440c98652 0x1162195c67905fa 0x1f52376c45b12b2 0x21ea3fac4db1462))) (q (q (w 0x21c80848cd89b6 0x35b469a4951876e 0x39cc084836e92b3 0x1fec5d5876914f2) (w 0x27ae19a836f8eda 0x3c00681650bed 0x28144fa4a319af6 0x410a4fac4db0faa)) (q (w 0x320a3dec4db0f7a 0x2e1a502c58b0b22 0x205482a87c30cd6 0x17da40ac10d03ca) (w 0x30d45404b8786b2 0x1dc43c48ea4986b 0x8cc1d5906c9973 0x1c4c3f281cc8757)))) (q (q (q (w 0x11845444e6d8e12 0x92453044618c6e 0x1f3c38986e702e6 0x51c08689df167a) (w 0x343a752c2ed09b6 0x355c6ac44498892 0x3f462d485549ab3 0x30027f0c2d70795)) (q (w 0x1c2a7f5c6bf0c6e 0x290c46647dd8fba 0x3ff617b834e9fe7 0x29062b1856f1481) (w 0x1bbc36680a70065 0xce24384c70f72 0x9141ac82f71461 0x2ba45d146ef8b8e))) (q (q (w 0x158c63d4ae99a4a 0x41c3898175027e 0x42c07f8b230e2e 0x1a241798373010e) (w 0x27244ce82e115d2 0x42c07f80870e82 0x26821b9c95711ea 0xdcc344c93f0dde)) (q (w 0x3e440a892702d6 0xe3c574868886e7 0x26744ab88f506e6 0x272440a892702d6) (w 0x3fc07c80870e82 0x2ef449f43738216 0x3e41b989a10dde 0x1c4c40a892702d6)))))) (q (q (q (q (q (w 0xdce389808702ee 0xb5c34d80571049 0x290452885cf0db2 0x121c33484df08de) (w 0x2d6c43d8563093a 0x1e9c3e187f31942 0xff44ce895706e6 0x205449385c70006)) (q (w 0x127402b8f7289bf 0xdcc3d38ca116b6 0x26744ab80ff0216 0x2fbc7ce405787fa) (w 0x152a344c5bf085a 0xb5c39e454b9ed6 0x15bc3a887b9098e 0x1274344854b00b2))) (q (q (w 0x1fcc6508b5b0ac6 0x15c1b980030f4e 0x21c40a892709be 0xff42e3899d12ae) (w 0x5c4815817680af 0xa9c24b862686e7 0x125e2c08fa8854f 0x1d446838fd508b5)) (q (w 0x116e31a88071012 0x248c29c88d11445 0x159c6ed8924898f 0x2c4480e86b689bf) (w 0x16dc31b8ef10ce2 0x33f22a5c6c51196 0x1a146ee4635884a 0x6ae1bf81aa8d13)))) (q (q (q (w 0x361c49a83c71151 0x5ac1228369123a 0x1ee62c0860e8ddf 0x20961c782f31ba1) (w 0xcca468c1471c65 0x288e4f989ef17ce 0x410a528cc451151 0x20f46ee4ae987ee)) (q (w 0x24bc2978b309623 0x2f9e17290249663 0x249434284db14a1 0x21942a5852f126a) (w 0x2ebc6da454b8a7a 0x136c4548a518282 0x2194043852f124a 0x248459889010a7a))) (q (q (w 0x2194377854b089a 0x131c59889010a7a 0x23d43a5454b9ac2 0x3ce079867c8ddf) (w 0x137e2a584df1251 0x183476984a7196d 0x1e244fc89ef142a 0x1a143f287db0fb2)) (q (w 0x1c1c2ce883c924b 0x2aec2d8459d996e 0x28cc7694abb8b02 0x1832519c39b05a6) (w 0x16744ed8b319516 0x249455d87751a96 0x15a448f892f0abe 0x24a43428a330b02))))) (q (q (q (q (w 0x2a2c24b4cfd8a96 0x1f840e64d618c1a 0x21aa6edc77f0f0e 0x2dd449441df83be) (w 0x28fc64d4b758a96 0x28fe1bc866b0cda 0x2dd2719c4b71659 0x3d40794b758a6e)) (q (w 0xb4114824c81e7 0x1ee41b98d6119f6 0x27da114c0010e6a 0x341c11489011526) (w 0x11bc3ba87ad1b1e 0x1f8463885b10972 0x1e24389874115aa 0x20dc41d855f0ad2))) (q (q (w 0x3443148e57107a 0x24d43dc8581123a 0x24bc46589270b6e 0x24a44328923123e) (w 0x93626f85e70a96 0xb9c2008c7304c9 0x1eb44248ad51272 0x15a43f484c1106e)) (q (w 0xe3415e89db0abe 0x24d41d686e90b02 0x27dc35f8f63026a 0x232c347835d0466) (w 0x152c494891f125e 0x10945724849924e 0x2b962ce89f78972 0x3584519856909c2)))) (q (q (q (w 0x24bc342858119fa 0x21c2a58929123e 0x2a247198aa0925f 0x18dc7f585771dca) (w 0x24bc49a86bf1a8e 0x219446588491202 0x249c495854b1252 0xb343ec8d3a9093)) (q (w 0x15dc1d68fb11c96 0x1afc6a386371fd6 0x212448e87b9126a 0x152c4948865124e) (w 0x19e42de85c309be 0x9365ba8923049a 0x29c226fc4df124d 0x355448e48498b5e))) (q (q (w 0x1e84480856d0d1e 0x22a42a58929123e 0x4232465c8650d7e 0x232c49a88a90282) (w 0x2dd443289231242 0x934496854b1252 0xe6c5ff424d89be 0x113426344df871e)) (q (w 0x10da126c933049a 0x116422e879b093a 0x347221bc16d1ed6 0x2cd4583445d80fe) (w 0x12e42d844c78512 0x2fc07181b88a97 0x31c40118462817f 0x1e6e2c189e90282))))))) (q (q (q (q (q (w 0x2b4a432c55f15a5 0x9c6138856f0ac6 0x170c34a8f1f0671 0x232e34a83869153) (w 0x8543b88741199d 0x24762d18f649203 0x247e2cf85a31a51 0x3602490c057130d)) (q (w 0xf0c3a249238b86 0x2a821e1c68d05e6 0x38a4193468d8b06 0x18a459647459846) (w 0x24a61ab85f6924f 0xb40a4814f1fbd 0xbb439d8b251ba2 0xdec1444149876e))) (q (q (w 0x1404299841c829f 0x16045068dd09257 0x12a468f492d9b5e 0x20bc4ed86a3156e) (w 0x24be3ad86e7142a 0x24ce3738cb914b5 0x93249ac5a7191d 0xbd461048d791ae)) (q (w 0xbdc1ab8e14960f 0x2ae63428ab896eb 0x3a624f5c21b13d5 0xa621b7c2ed06de) (w 0x18dc07342998c92 0x27ae17689ea8c93 0x32420abc02d02ad 0x168462b4c218ee2)))) (q (q (q (w 0x17c02e835098e7 0x8dc06082ca991f 0x13ac0b28c489923 0x333e2b38bba9973) (w 0x1d7e55b875f0621 0x253267ed08b1155 0x136c2e185b7182e 0x14bc49e8525127e)) (q (w 0x305e4a0853d10ce 0x1bea68ecb2f0cbd 0x16e468e46fb8086 0x34a656c8d4e9a3b) (w 0x34ee49e8567182d 0x368412682eb1c0d 0x13ec0ed81fd1152 0x17742ef88e90dce))) (q (q (w 0x395c31c8645107a 0x34431488cf129a 0x147c49f85c3182e 0x22a633f8d871a76) (w 0x25343428a171cad 0x23a612686150b6e 0x1b9c56a8fef0611 0x285e72b883d106e)) (q (w 0x108c50b86491299 0x177c0ed825917be 0x2a44126839711d2 0x147c49f88a90d02) (w 0x305c06886291a76 0x33f412648a98b86 0x23a660b8f5d129a 0x32643ba822908dd))))) (q (q (q (q (w 0x11c2d881770972 0x1f8463886390892 0x1e24389874115aa 0x160441e88371076) (w 0x21c7ae894d1cae 0x147c433893b127e 0x15a449e85370a66 0x179c2b3856d0abe)) (q (w 0x3443148947126e 0x22a448185c3182e 0x3f62114c8e9060a 0xeaa224c60d1e66) (w 0x1a3c32683070656 0xc1e2e18d2706ba 0xeb411d8fcf1b15 0xbac17f873b1a06))) (q (q (w 0xcae0ed8041049a 0x3ac077856d16c5 0xeb482f8dbc9153 0x3d641f788a9069a) (w 0x144342908b0656 0x177c71e90790086 0x18a4322867f0bba 0x170c06883070b6e)) (q (w 0x23a6020824d0ace 0x13fc27d8b4d0dc5 0x422c454841b11da 0x1440218d03091e) (w 0x11943308e3d20f2 0x93431c85b70bbe 0x34402083070532 0x2b4400e42998b86)))) (q (w 0x4c276854088cb 0x11941f784190822 0xa64310861f0512 0x34431c8d270b5a) (w 0xa662b3816b0b86 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(2,421967749017621098016838501415330152333316),(4,71939794157203906228519044),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,64986994743195018181247073),(17,153933305790469),(20,84634842762101855451463685),(23,1335320),(25,2654357862722302268673719455478703465825589107182023016454),(26,9187518980838741319813),(27,495231632795869496454140788870),(30,116561655931021),(31,846777897163571333),(32,127008962437301),(34,69218862224589580804358277),(36,28412966742127634680979463),(37,15348082927576656674823),(40,139649050722388),(41,92915846799445),(43,64681257979041852273532953),(68,178283314408939000453610389508),(78,127007955943587),(81,900812294652559497),(82,9150490364358582894632),(84,557133470168075365317259886617),(88,923325895078477957),(91,572024229194072095),(95,389327891109150978405987316355696630562822),(100,7708108024709214375016174016708612),(102,1144051208844984416),(104,1121527164602957921),(105,467994533489602041545992814728),(115,1121527164602982526),(116,124824616366432827151122451),(118,14094456478984265072671),(120,116558702215229),(121,75566202618122520841584795),(122,117661972979867),(123,7748474768760792842387),(129,262463237855234218180017823750),(135,3732342222063664866699353446924309),(137,15717068780757343856017412),(140,1153034218039017645),(145,1013422626637553797),(164,25389656068923176459141144),(167,1130507421997170850),(171,56826403581734852466719862751823568902),(172,21475319839),(174,1121512867729973332),(179,117659959230615),(180,85772108210200),(196,572017632325533727),(197,10404391531424638009371),(200,1261048030455603207),(202,26296350433634148675690504),(204,2048756128993477216217928327995414),(206,9371905355680884703329),(209,846844682422641374280125177878),(210,62870636581021727692275848),(211,6641602573642813833356),(213,472949921051459262882946195596),(218,311992928758686608703401328670),(221,1144051206898827360),(228,175930383761439),(229,761166616981053492),(230,15238595941778422685775),(231,74957311917710536981536821),(232,1144051208844984392),(236,15369609379),(239,24741763153925),(246,136345280520215),(247,10773348927599370633253),(248,10773348923201055662084),(249,732948758531360015135107252228),(260,810742502202318980),(261,125909249663172),(262,1026915284316102788),(263,8523413684433464918167),(264,1648386740300013614),(271,2951807851951399550984),(274,17613609734229285804612571495567343620),(275,589386673847065438610858651662851745628200),(276,1121523316177682486),(286,819750800968704134),(287,4685936918815998140441),(288,1035923583082487942),(289,1035927981732978822),(294,1474612),(298,1771072098453726347272),(299,10367534088020646502422),(303,1148554259522642124),(304,6936791021115222950025),(312,33551602663463482494042171),(313,2150158271677774314972788484948017),(314,105016045478050),(316,117110337724468),(318,4685968447312595968073),(321,3210012724991399206937),(323,15384967400829514850329),(324,102266259734690),(329,1603336999258267693),(331,7859159753297432559769),(332,348490520634213446620917227183868377571353),(339,15906668685),(347,8276168942867201505423600160178242),(348,126941269622481847775969294),(349,77078282337941328869294242),(350,69821590973787791239544854),(351,62871743399174749788635270),(352,29319661214948087363190792),(355,140753327480999),(356,1720514709995192392),(360,25692699261630871540932613),(365,127008962699471),(368,1819512527802261548),(385,32644723813294625893433412),(387,9187555036027260690601),(393,255046176679849920946541740040),(394,628943060570866151695617171481),(395,3209981193195327004680),(396,1040457422367006883),(397,572024230267830320),(398,215423631761244696245591810068),(405,69823915578840887758053541),(407,117661972045910),(412,8523413677835724071074),(418,9371806272641328963731),(419,8191322751510859112615),(426,69822771817656272775520404),(432,571997516975338931219116343449),(437,1116994424628510761),(439,31133566376633007601950745),(440,549949479865505619896733497051603668221958),(441,123622995624126564679229460),(444,31133049917338539434254358),(446,255046176679795866753950859272),(447,860284847150874779),(448,1040455773166428295),(449,105015844151461),(450,124258908332187),(453,269902968640612919904559448092),(454,124830114095224165166227543),(457,1441321209106374676),(460,1387141674538803220),(467,12685050012),(469,69823804839829100253544617),(481,15385156547615750807578),(482,38387896273771052065546287),(483,69824827285535),(484,14093884489946221633567),(485,279249567927812104),(488,12819284141),(489,17047216310),(491,127008760733831),(498,80273342496835),(501,1540300898059345987),(502,3210116313280386842655),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,262463237929012188375112933380),(509,12101519029247312207942),(515,11953868503918762827780),(516,56494218272293882079840806851290644484),(517,11953940565911115702276),(525,954875284611965060),(526,1026932878649892996),(527,1026937276696404100),(528,1026937276964839556),(538,12027736546106405347334),(539,446467414801715219527454442009022712422406),(540,127008761307337),(541,69218862422775455957721223),(542,69826370846768),(544,8523364137141049639047),(546,1040457422635303047),(548,14906410433264178602025),(549,1035941177416278150),(551,100061396803607),(553,226507583488060),(555,12101951365465422479368),(557,3657493733317138947983921969512596041415991314),(558,12101519016052702650373),(560,633902377658416223952930529442),(561,262474421489161483201370275844),(562,8338856175002692501651),(567,15053020595190753755202),(569,923326993851793540),(571,69823362217059869277937833),(572,932334193106534532),(574,4685968444013389733913),(575,986377388634980484),(576,65894242622850078675615876),(581,11363649242107861958661),(584,140753461944496),(587,1720444883154165807),(595,14094852773211485651023),(597,139648446742625),(598,126941269766614630185615374),(600,77379554454049721255460998),(609,279256163923689480),(610,262470492148165809933201719312),(611,77077359874610465344946338),(616,7563957791726800871560),(622,10920936384940078211079),(623,38387490413869084560605245),(626,1148541614937055377),(630,1017933926738911410),(632,16644833492),(633,981902380739747986),(651,122608969900183),(673,3800421130838347137049),(677,1585320401457242185),(680,2555838656236790269291253364604936),(681,3468379729263627280404),(682,1153052361793077452),(683,619038331847659695132846284983),(685,1148539965468287123),(716,2150173131189928875084353894891550),(717,2555846082366163931527589801771038),(718,2576128491365168170659189658861612),(724,123160269340877),(731,140204444541154),(736,1121500773102297223),(738,15436906723),(740,124830113842983000930181145),(741,175925014814737),(742,767592648161374726387134816306),(747,262474118076930293647676858374),(748,139652272169086),(757,14130701413051953504329),(760,465523892287816603229916375061740881362950),(762,1441275032503812151),(763,828762948898046100),(768,77380661366797578859495590),(769,2693494877130267500564),(774,175930383654953),(775,572008835561480217),(776,4685689184548448026632),(777,11363649245956354228265),(782,1639370194458083372),(787,130307430383788),(792,4685896376522069377071),(793,1648378493358686254),(794,12101501009351378804744),(801,9371981930071911170222),(804,1148554809681158270),(810,108210962383546307593183300),(823,1927607717301207090),(836,210015244632119),(837,12685009052),(838,240186664709748228623375212566),(839,140754199961769),(843,139654822838458),(850,968375087236694163),(852,247718872306884616),(854,141304090280127),(868,1751936540138848260),(869,7859141737249454235781),(870,1769950938648330244),(871,100066027905078),(872,1720444884026351671),(873,129659803073003585993244677),(874,1823994134176776196),(875,21475729470),(876,1842008532686258180),(877,1720498211481452631),(878,69825498415135),(879,89464237222577360865640473),(880,1751958533056086060),(881,1126024165952250003),(882,3568500365629886830936668127471297031057850372),(883,3547445),(884,436896997912944662),(885,51177306242105847302383458256748167174),(886,812186592452325402544458235908),(887,2150145887743171632728846970822662),(888,3318029),(889,140203035205839),(890,8523224521153614848135),(891,3350799),(892,3481873),(893,8301989711202689261733),(895,3252501),(897,127006881996969),(898,2629943),(899,262470492037476332793191841836),(902,572004987136565279),(904,3514649),(905,3547417),(906,3186971),(909,3318043),(910,3350811),(911,3383583),(912,1076461478293684399),(913,3514655),(914,3547423),(916,3252517),(918,3350821),(920,3252519),(922,3350823),(925,34088417640484),(926,1771072099553237975048),(928,3547433),(929,1148548762098712766),(930,8449568155846047080612),(931,124829855588569268135583817),(932,126941712344346214680379418),(933,1819512527466643500),(934,1842030525603495980),(935,14352044320389790793794),(936,14499618272979467206722),(937,32038674262801896899411984),(939,8781690634856698331304),(940,3350833),(942,2531609),(943,4501491975733792505876),(946,25692699239116721896062996),(947,10920927384338228887560),(949,69952773394358380187960934883754450966),(952,3547447),(953,14794766178158820032578),(954,14942340130748496445506),(955,1878068121400131634),(956,1945622115810689074),(957,572024230267813943),(958,4685936895723636596744),(964,3547457),(965,3468379729264097042452),(967,6937351691901245574964989965533191),(968,12618036865012607426579),(971,30830486416546752706707495),(972,279239121493475348),(973,56830176156968597781785874137180528665),(976,31133418915280303409061913),(977,3481929),(978,3514697),(980,80273342496875),(981,175925887459383),(982,14610298737421724516418),(983,1026900988382969956),(984,900800198816596040),(985,954843394345042004),(986,1143994578694602878),(987,115759333165021759170863128),(988,572010484828921881),(990,255041945365640247503338283028),(992,3514709),(994,828762948898250902),(996,572017632124321840),(998,188574767759422),(1000,14647097636781151133702),(1002,12618036865013211799574),(1003,963850593599782998),(1006,1265619802891370516),(1008,3514721),(1009,819735405523927094),(1011,1035908187637710950),(1013,3416421),(1014,75264044941172009836642377),(1015,3481957),(1018,31133049971391631775154196),(1020,3449191),(1021,3481959),(1029,684627416702812184),(1030,10330568534578782437383),(1032,1008886589873487968),(1033,1860040527677186103),(1034,3726625148993387438105),(1035,657604719426961424),(1036,15385039458423552778281),(1037,51177427936563469212387987540404125700),(1038,125909249663177),(1039,51177427936563469212387987541813526534),(1040,136354073264332),(1042,34088820334614),(1043,1116993323170717828),(1044,9187518980837935972488),(1045,58830650515497),(1048,572004986935361567),(1049,1396163716932059167),(1057,5054844777042687893574),(1058,1040455772025577641),(1060,29319956335830019684352008),(1061,1950113068638199830),(1071,548888),(1074,274854729019146891787393056814),(1076,828758550046359685),(1077,24741763383304),(1085,12544240880419607224340),(1089,13134536697925339783204),(1090,572004986935042073),(1092,139653010145365),(1095,1026944424730042468),(1104,2029367048981818032136),(1105,999917328870719511),(1111,80273342496798),(1119,3210003715043230998553),(1122,77075920911479125554020514),(1124,180324806451241),(1125,8080529691580627828890),(1126,12544240881519320178708),(1128,1445703312832929799),(1129,1153052361860325581),(1130,26297272838395678129823769),(1131,9408969982263881269300),(1132,1837528577726857282),(1134,3800358072196891090951),(1136,7564052382712339865754),(1138,13134545706772720951337),(1140,77682671429246052117790817),(1141,34088551882774),(1142,981897982156251301),(1143,954843394345042017),(1144,900803498021822473),(1145,115465033918161135642271766),(1146,14942245541958624911366),(1147,77075810226508334890238102),(1148,571992983060721462096155656342),(1150,31133566403653505653219348),(1152,15975128093302922223652),(1155,59152694578462176571797440854736879652),(1163,123622995615123215393153049),(1166,1153061707440578720),(1167,9408852910117939150934),(1168,64685353223780759960363033),(1169,127008962420909),(1170,480499805736983706237857572119982908129321),(1171,140751448416367),(1172,824258247879999636),(1173,75264044945690460723249284),(1174,38386973832962032418611222),(1175,420610109483429471540511901671447543062572),(1176,881501563282706316697627066372),(1177,15975159623998408925225),(1178,1148554259388358860),(1179,1491011),(1180,119998505593084561550655492),(1188,15237474523479968129046),(1192,28412966823205623187103769),(1194,9371972920119111884869),(1196,9408961000908049268936),(1198,1396163716932083743),(1200,69288037731720674820661510648021286918),(1202,1265563178176782358),(1203,169328750534692),(1204,14094753694022032130095),(1205,109963377180735),(1207,136349240836228),(1209,382836208453279769),(1216,1396149973305188390),(1224,14093884496543895789647),(1231,126034243319974085320417305),(1237,12618144960200965808201),(1242,32947139744644019507281964),(1246,262463237744567271133242507268),(1250,122406174390860263425384454),(1252,1333121018059104264),(1254,175925887426591),(1255,12618036868861838114889),(1256,12618036870511105556559),(1257,2892057),(1258,828761848849604741),(1259,1720498217320177760),(1260,6936804533563372576901),(1261,210015244501054),(1262,591805162583386717836973244550),(1263,1540282755446382614),(1264,1720444882952806462),(1265,3468379737509561810964),(1266,3468379737509561810952),(1267,3579060201952221798408),(1268,12618009843414641926169),(1269,31133566345106709893292054),(1270,11363577188362450542617),(1271,3383639),(1272,2810185),(1273,3383607),(1274,255041945365640239257001074710),(1275,3579091736498683846664),(1276,3416445),(1277,7564052382712138514580),(1278,62870636653085369849487502),(1279,130857387319462),(1280,1261055728110739476),(1281,8043501078399339872396),(1282,2576128491667288976621953020477446),(1283,423386197285609491),(1284,58492522448082074932023239892409966636),(1285,12655038443398636167190),(1286,1540282755446104086),(1287,1396149973036736534),(1288,11437373172956055117855),(1289,3468379745755899019284),(1290,3383679),(1291,314470019017586194080850157604),(1292,12617964806318856790047),(1293,8264713354956952477751),(1294,1387137825643929625),(1295,31133049917337438513209366),(1296,1612349146651205702),(1297,15237402456538739040278),(1298,136899466002504),(1299,10268344392),(1300,5637734424),(1301,10268442696),(1302,1121496369216421942),(1303,6443040792),(1304,4624919283586735025270950215221396),(1305,67076987658281),(1306,7859258839086304116833),(1307,2892119),(1308,572024229395562527),(1309,210562987049040),(1310,101715093651496),(1311,31133049917346786107006998),(1312,32040076377500329146073104),(1313,3416405),(1314,2892097),(1315,14227873822),(1316,30527664611779644701933609),(1317,38387896273771049448300582),(1318,2924825),(1319,2892085),(1320,3210102802479893913608),(1321,140204444131497),(1322,1148544913673683120),(1323,53171695959888906963146080612499423273),(1324,1445688469291827220),(1325,1387141674270367780),(1326,689132662241525788),(1327,6510149656),(1328,11363577185613537116185),(1329,6198795141428650868776),(1330,1116976830227316788),(1331,77078245372370848803291298),(1332,846777897163399315),(1333,959370087072440467),(1334,10331131490581531009032),(1335,140212620182001502745039476981979731525657),(1336,2951807853050911178760),(1337,21476401329),(1338,12654930343813439741990),(1339,2150150845246279932343731276005380),(1340,3416373),(1341,4685864854622742945817),(1342,2213848007114865426452),(1343,84628017435285879810891796),(1344,25692699239112873404039188),(1345,4685864854624353722423),(1346,30528992889958886600376340),(1347,1071983718196240553),(1348,1148522920622260386),(1349,3137857),(1350,9408879933364500881543),(1351,270245118056202276),(1352,140754199945385),(1353,69823804974946435258982551),(1354,38387195256953955764576297),(1355,3383655),(1356,2941285),(1357,1720444883154198590),(1358,3210003715043230998548),(1359,15384967400829514850324),(1360,29319919473868719998050326),(1361,1153052361793077445),(1362,4685909891718528278550),(1363,1153052358303129765),(1364,1121499673590669445),(1365,57729159694451596352421896),(1366,124830114288837714772418585),(1367,4501491975733792620564),(1368,196271013724220),(1369,109961632555080),(1370,140754199961781),(1371,208915397443637),(1372,572016532612694076),(1373,106390158148574576292544591),(1374,1121498015665127448),(1375,85772108308504),(1376,1396185707164614694),(1377,27649359932),(1378,69822679785510),(1379,123151745278007),(1380,210015244501047),(1381,1477234009259450376),(1382,116553870204983),(1383,1031448573777617060),(1385,274854729019115366590001463342),(1386,3449175),(1387,1144050650633093145),(1388,1724930340168548422),(1389,175930383663135),(1390,13134536697924198506501),(1391,262473514794756239832910438404),(1392,3449161),(1393,999917329072046230),(1394,1416241615949065265646378809304199602884673544),(1395,14130777965446639697951),(1396,99139185689483229163495449),(1397,83568722632727),(1398,1026940575633997924),(1399,1008923978503880729),(1400,279256163923705876),(1401,1603349094557589540),(1402,3449129),(1403,828762948898160788),(1404,1261037034399662085),(1405,6308091860250353609142682482032660),(1406,1153045214564425873),(1407,13825794191),(1408,13134536697924198768681),(1409,77682671420237203461447816),(1410,819708464871432246),(1411,262463237633895815541051154436),(1412,116558433886232),(1413,3514711),(1414,2810167),(1415,27917795388),(1416,1945624866200600631),(1417,3579091736498750930966),(1418,486422848643457046),(1419,4685909874126006566943),(1420,139652204839009),(1421,31133418915284153847300127),(1422,1387155418165714969),(1423,169328347856916),(1424,1540282755446382662),(1425,1787965337157812228),(1426,279256165802983444),(1427,34088551882772),(1428,9445804942310728138925),(1429,1153052360450875565),(1430,140753461969069),(1431,8781690634856899723441),(1432,210564999929897),(1433,3468379737511575330847),(1434,1148555905367113890),(1435,67077457559612),(1436,1144051204818452577),(1437,67077457485872),(1438,28412966863738020437475350),(1439,2287643984011888607252),(1440,572004984183578641),(1441,3579091732646768836616),(1442,860288146155643045),(1443,1873537579912208404),(1444,175925887311889),(1445,11953868503918762827785),(1447,900767759061950487),(1448,1153052361792815276),(1449,1261048030589820948),(1450,1261030437330010129),(1451,26297272838396777641328665),(1452,279256165937102870),(1453,12101392913613734617113),(1454,28412966764657727445843988),(1455,115457101795687044351639596),(1456,130855843790957),(1458,8412616117598292582454),(1459,1720444883154165815),(1460,3579060207452397428767),(1461,846777897297813668),(1462,9187518997881305768086),(1463,26296424243129542303227924),(1464,1040433780048076967),(1465,1121496924677243028),(1466,959367338091905177),(1467,1783483730447679532),(1468,851279847053607069),(1469,15089828501747556081668),(1470,1544782504635187231),(1471,119688342092277903713206338),(1472,1396163716931960863),(1473,7379454324941129851014),(1474,828761849185280148),(1475,1121496924677128340),(1476,7047484998006233858196),(1477,1860056471401062438),(1478,4827785482883915231904952137121961),(1479,846776246755033139),(1480,1121499673590669476),(1481,279245718563242001),(1482,756683907134595081),(1483,1121500773102297238),(1484,93695551328666361425813529),(1485,4685896367176086364180),(1486,4685720713594532995080),(1487,2287643984011888607240),(1488,250090185208498719256916205588),(1489,10920801280799883444249),(1490,11437553313091718209561),(1491,279245718563225617),(1492,1153035866635477154),(1493,3481897),(1494,2693409303239453777942),(1495,1265559329550417942),(1496,3210116313280386637844),(1497,26297162157928486757777430),(1498,279253416688271382),(1499,124830114095222515898785879),(1500,428359293447726618612752400430),(1501,116558702321748),(1502,1261038134985170951),(1503,101717107875892),(1504,3449113),(1505,2629913),(1506,15237506057473788264470),(1507,279249566853939220),(1508,1396146123605008409),(1509,117651435364375),(1510,26297162171439285639913479),(1511,71946493676245762537683182017566621702),(1512,255046176163273530137538510873),(1513,30528070408622419048865812),(1514,8264713354956952453145),(1515,4685864846374794895368),(1516,16711950520),(1517,103370979892807705287098393),(1518,17047216301),(1519,127008962560166),(1520,92369446510632),(1521,55009703852667581214433288),(1522,1031448573777313925),(1523,102266460979345),(1524,270242367599198216),(1525,2693494877130267500566),(1526,117657945956485),(1527,1603336999258398793),(1528,105016045437084),(1529,1117010917370028164),(1530,900799093062967305),(1531,68916667739741308687400985),(1532,64382089111547529435299997),(1533,76774538060819113305604148),(1534,32644723813290777401393160),(1535,314470321470415540720478142508),(1536,77380661416341023655182433),(1537,7379269634470756024345),(1538,1261030437329993745),(1539,569516195697485668369336287366),(1540,616563962926367961414462759009),(1541,1071983720074371111),(1542,210019539738718),(1543,828762948695810071),(1544,1017931177758515355),(1545,8523251547150365376687),(1546,1540347084392816662),(1548,13135041128572469796900),(1549,945889561695021226211794370591),(1550,1035945576267300947),(1551,1153047412447191216),(1552,1950104272545177622),(1553,1022420481855627428),(1554,1022418282630906004),(1555,1153052361591693488),(1556,8523224525002509566087),(1557,255041945254959779763485745174),(1558,13208364209365737611302),(1559,8523395679381877997718),(1560,69824827326495),(1561,123159530635288),(1562,30528513261094473681895444),(1563,60150848751903525773131908),(1564,7139670653093635932187386523795500),(1565,127008961519655),(1566,572008833883799600),(1567,77075810226509984157679766),(1568,8301827554674377588872),(1569,13208332683068834390054),(1570,4686022481711024300057),(1571,572004986935042070),(1572,9371774752393350267028),(1573,102761830983071316857487369),(1574,130857387729094),(1575,3468379745757912539167),(1576,210015244632126),(1577,175924612145169),(1578,210015244443679),(1579,9445881505702342918306),(1580,126454307012669),(1581,109961632350269),(1582,93701196901639459355156502),(1583,69824827228191),(1584,1130533264211607716),(1585,1720444882482872351),(1586,633900564528076347923328843936),(1587,32039670517597262464794668),(1588,1071983720276615337),(1589,136343133036567),(1590,6493974569610130817105),(1591,693271812246254257468029861894),(1592,1540282755445891091),(1593,77380661308241984993198242),(1594,2150190453584401461496005454520324),(1595,540419908405385789073630399235132445892629),(1596,64079746868077093224218708),(1597,10404368998033204142103),(1598,262468980880201814504038776836),(1599,1076487319165960318),(1600,1022615853111144877463259627542),(1601,262470492295739760873408970758),(1602,93702598165064096694992915),(1603,572024229194088508),(1604,1261054626988498963),(1605,1396163717401862163),(1606,1396149973036507155),(1607,855785096552194183),(1608,71938096854073946101915783),(1609,532378595771699729860166623240),(1610,16643514423),(1611,16644038719),(1612,207993875794555023565875363844),(1613,13208332681418425950249),(1614,139652338819167),(1615,841883854657747412419073966085),(1616,99135643833552435346219033),(1617,11437373169107428777991),(1618,136903626752030),(1619,119996218156275477900419097),(1620,1261048030589820950),(1621,3137817),(1622,1860056471401062422),(1623,13023973324872827199510),(1624,25502244924),(1625,16644276285),(1626,1720444884831576111),(1627,63473212927221098099327446318045315116),(1628,42207329829252494783949345044596686982),(1629,1333088032240345093),(1630,950360688592978068),(1631,1121523315975774305),(1632,8458014894000928654900112006651910),(1633,10551758312384208519190),(1634,16644276321),(1635,3948067158065498464297),(1636,10920801280799883427865),(1637,11252991316006586122306),(1638,1396146124343336982),(1639,14228357217),(1640,215421516141055859897210675204),(1641,176473294143496),(1642,108202661326193491427246103),(1643,1612345298225864751),(1644,1261054627659587589),(1645,1396146124410314777),(1646,13209454080476299665487),(1647,959366236432547868),(1648,1860056472475123774),(1649,127008962617545),(1650,13134568225872584286281),(1651,210015244607582),(1652,4685743240939995267094),(1653,10551960975468025602070),(1654,1878057676241018957),(1655,1153045214564819104),(1656,1022627332297918447693611843624),(1657,118211795779732),(1658,75264044833085625088704680),(1659,14094897809210108289103),(1660,846777347407683732),(1661,21475876923),(1663,4685909891718528237593),(1664,8523427206229543993549),(1665,108312969494662),(1666,1603336997245001764),(1667,14647043593583743614985),(1668,2576128489249363536905600749707295),(1669,1116922946707988488),(1670,1391626030229389320),(1671,8523413684433464918150),(1672,1771072098453726330888),(1673,140203236311206),(1674,14094897809208564785231),(1675,968391031027835037),(1676,1603340297994674249),(1677,1540298698364862486),(1678,633897239723795470461319954593),(1679,269902968788186869195566759980),(1680,4095636594410358423596),(1681,8449626716386238996613),(1682,1819512527466668073),(1683,127008761110703),(1684,4685968442364122513478),(1685,765085331731898899973743804460),(1686,3800308532600855928854),(1687,262472608100391523362531557420),(1688,140204444147893),(1689,196264503443464),(1690,9408879935014238273736),(1691,1040449723167981719),(1692,176481749901320),(1694,125358553464929),(1695,116560447152182),(1696,1121514516929847350),(1697,1540281106178498585),(1698,138004683088038),(1699,1148554809681100897),(1700,2941239),(1701,1819524075560099884),(1702,122408425186410819356295234),(1703,210015244632158),(1704,7895593803354762059784),(1705,906280312266797301755026128942),(1706,240186664193158335813529075737),(1707,1396172513025081391),(1708,421967749342211455522458759613479662010372),(1709,3456759802610970293228846808983953707041439748),(1710,55315034761450421757214855),(1711,136345280765975),(1712,572010484828856361),(1713,30830486416546749686530052),(1714,21475205137),(1715,1585320400450560031),(1716,21103644603738430964414112925221240876),(1717,1612356293946564646),(1718,1148554809681158351),(1719,1585320401457192977),(1720,2576128491667288936085707345477676),(1721,4685968444562810036279),(1722,3813571725788089097428966604677465285943738412),(1723,9150157065546067288072),(1724,1121497474499854390),(1725,68915560935102388437680260),(1726,120410819035284),(1727,124808865546388),(1728,125909249466541),(1729,1585320400987488287),(1730,129757876101284),(1731,17114800312),(1732,129757876101316),(1733,1040457421293019271),(1734,1121527164602982497),(1735,465523892125557326400555437718122614956036),(1736,17614238573113873849913672600012554271),(1737,1544791303614152742),(1738,633902377326298265033976938658),(1739,31133566480230643780583444),(1740,1153051262080065712),(1741,1603340847884836900),(1742,1400689311288770615),(1743,12617964804669589348377),(1744,1126026915805282482),(1745,1387141674270367764),(1746,1955580071587468197908),(1747,10330568524685056909337),(1748,21476401205),(1749,1153061706299728048),(1750,175925551824927),(1752,8449626707038980866180),(1753,1878101112252096594),(1754,1261055726500126728),(1755,1148544913740783817),(1756,767611684168060962188527058950),(1757,1153061709118496990),(1758,21475344437),(1759,9445881514501254799550),(1760,1153061707440578750),(1761,1603336997177827369),(1762,8449559153044570308740),(1763,32039670517597260249997318),(1764,14499438108649850052614),(1765,3210102802479491235860),(1766,36875853429412795251048468),(1767,193520556818509),(1768,279256165937201174),(1769,51509349614293674749765282574907785220),(1770,30240126787606),(1771,175926021529617),(1772,1265544484197007380),(1773,1445725305884565583),(1774,1720444884832075831),(1775,170978085101599),(1776,262472607989657013525521047569),(1777,3468235600881009205267),(1778,1711543788449021997),(1779,29319919473868721944338457),(1780,77379960349987631531458728),(1781,210022761750655),(1782,215426352508498191853126098952),(1783,1396185707164614678),(1784,1396185707164639254),(1785,421967749342159458715783104809592705564676),(1786,15089819494550180372486),(1787,1261048029516054545),(1788,1616862088905768998),(1789,38387195238940657974698025),(1790,7748194942240954539450896461873196),(1791,1153061708178972880),(1792,127008962543780),(1793,7564011834922329391249),(1794,11437553330685045284889),(1795,169328347856932),(1796,126035018141776923609833493),(1797,8449626715836416032917),(1798,4685968444013859700798),(1799,15033081923),(1800,1333105624627838993),(1801,1031442526463230085),(1802,7859141737249454194841),(1803,7859200285694078894244),(1804,140204444491960),(1805,175926021431317),(1806,1860039978256883743),(1807,262474118076966323544475885574),(1808,98967322140813),(1809,8080498149338322731155),(1810,1031441425005715589),(1811,16644833365),(1813,812149117670648948683478433833),(1814,136353736736792),(1815,136903492550680),(1816,14294892568),(1818,1040432680737775752),(1819,7261914757906635710466344683380773),(1820,107598382897339361951031332),(1821,8707894651362471149736),(1822,8707903660211597377704),(1823,886453927976544622506294968326),(1824,9371594577064925274121),(1825,9187437916045448609949),(1826,184667377609375761),(1827,981897982155882520),(1828,792313664997628419433094840351),(1829,15237433991081979469849),(1830,3969679664935280474793129573946818688950059052),(1831,12685050031),(1832,115465033918153988346667033),(1833,136894969708568),(1834,1116979029519540358),(1835,1720444884026662999),(1836,10330933333846187515924),(1837,28412966877251568299925529),(1838,252559716987521837668862312452),(1839,31133566520765789206003734),(1840,262463237744553761983627837444),(1841,1031441426750709908),(1842,1148544913673625776),(1843,8781690611767021191318),(1844,8412679160296561352741),(1845,2150158272886700134584118252052486),(1846,1265581320789745743),(1847,140203236565127),(1848,14906410421716219519017),(1849,11363649242107862130708),(1850,9150157069393687126036),(1851,15975637020401310310420),(1852,1031427681043259561),(1853,1040455773166313607),(1854,119687567288493311217205314),(1855,10331185540376276705300),(1856,2150158270771006149771421596925961),(1857,1031424932129742981),(1858,77078245444448234050519202),(1859,270246217567690774),(1860,8781690619464139612343),(1861,391842307055493139),(1862,11437373172956055117849),(1863,10920927384338698674184),(1864,130857387704455),(1865,14647106643980540108804),(1866,262474119257666047147497807878),(1867,31133049957879182753316895),(1869,63473212966837898922990863073946206239),(1870,3726634145196720463891),(1871,9408965508355027689662),(1872,11363505130768278126597),(1873,13209409044479287631951),(1874,28412966877248819520938009),(1875,56829324605287432133439569433671221335),(1876,954875284611965077),(1877,338960786671930494340168389144995450560609),(1878,2693503884329522348057),(1879,10330568516986596392967),(1880,1540282755446136851),(1881,815249400095998013),(1882,1153052362330087569),(1883,11363464594523139940357),(1884,4685909891719534927894),(1885,1040435979809628329),(1886,71939609054679745840750600),(1887,1121520016099434630),(1888,14647012049144898576388),(1889,63475284052849770200481939),(1890,1040455772226904199),(1891,124826276812127629019258942),(1892,1261055727171215367),(1893,756652568838610967),(1894,76773652558580972569018518),(1895,262470492037476332793393266734),(1896,32039854985043497655443502),(1897,208915397386285),(1898,1035941177416278183),(1899,1387199398966370354),(1900,6004321182253595136336352428212229),(1901,14906410433264178659372),(1902,25502253115),(1903,119998505593084561550729220),(1904,25502244917),(1905,810731501514899477),(1907,208919289872491),(1908,1010191111911895880212456988738),(1909,1387164214124453908),(1910,824258248752439446),(1911,262470492369558262365773406226),(1912,140203236532443),(1913,1333091880732368901),(1914,227056332455986),(1915,49183504813245866964854251157456994308),(1916,1387137825308483604),(1917,10920963408737201324040),(1918,140203236565190),(1919,1783483732259881026),(1920,1783483730783207455),(1921,2150158273491089243907087965470759),(1922,16644276309),(1923,1116992771669549141),(1924,1153061709118496958),(1925,15503483006),(1926,140203236565158),(1927,12101455965657785245703),(1928,13208364209364596613161),(1929,29319919473868719998050324),(1930,2150158270771006118239079124811820),(1931,1035947774888738918),(1932,69823915646403678127333508),(1933,8707800064226497896593),(1934,936861435589664908),(1936,25577694894906750154112539950533017660214971932690),(1937,125907236135076),(1938,1387137825644060713),(1939,123155772080213),(1940,981897982156013608),(1941,6715425574331791884309),(1942,886453927976544622506294968343),(1943,1441185969645920293),(1944,1040432131384615062),(1945,1819512527668027438),(1946,92369446215720),(1947,8264952076524132671509),(1948,12617964804669790478343),(1949,1121519464866627680),(1950,1603338098971279396),(1951,12617964804669790674951),(1952,936861435589664925),(1953,1040457421158785193),(1954,1031448572972007557),(1955,1261055726500126740),(1956,6789217066326523355284),(1957,8264848494286016135264),(1958,102266461036706),(1959,3468379728164115685401),(1960,4686022494356817502246),(1961,101166009729078),(1962,6936804533563708219540),(1963,572024230133538847),(1965,1860056470931103766),(1967,140204444131481),(1968,465523892287816603229916375061739807645702),(1971,756674562762661928),(1972,5608382203394840256536),(1973,15089819494548301324294),(1974,8701416189552167964401422949335060),(1975,2150150845246464422302466978275349),(1976,761191905748492312),(1977,32039670517597259780112388),(1978,6896281734222595728917461140414470),(1979,71335072920924164893999236),(1980,4685896366076104794132),(1981,767583276883307858711678476313),(1982,127008761045158),(1983,1144007222541082709),(1984,1116978479696093205),(1985,77078171616918101954863252),(1986,1261048029516038161),(1987,136345952182359),(1988,59485103001838242485684987619474292740),(1989,136347965448279),(1990,1130507972356915350),(1991,15033081886),(1992,1121521663889883236),(1993,3456788389487519510242689031360462231110492185),(1994,109961632456776),(1995,55617266207344130883035289),(1996,136904298635433),(1997,10957820880733260390441),(1998,2150158272886700134584116373004294),(1999,2048756128993477216217929938624541),(2000,3210116312180875042841),(2001,6161491774034134876168),(2002,123155503554584),(2003,1121497472486588440),(2004,210015244501039),(2005,8486074287140001980471),(2006,9150157084788662091801),(2007,11843233081519421972505),(2008,3468379733113528778777),(2009,1022421581367271574),(2010,69822218352273219801628804),(2011,2213857015963387609108),(2012,1121513418626170952),(2013,10330559509787341668357),(2014,945892580172179107348673708076),(2015,92367500075048),(2016,6247244631740855176926266120110086),(2017,1153052359980875921),(2018,14906410421716353761321),(2019,30831113605845255811284996),(2020,1040457422299799716),(2021,1031444175731146949),(2022,17614360247766570382601559963886411801),(2024,77380034132459228237578448),(2025,56826565865771390820551685318968942596),(2027,423386198627786759),(2029,1540282755714834454),(2030,1540300897656692758),(2031,25388475337673277540712452),(2032,279245719435616264),(2033,1441275034584481852),(2034,11363649245956488470569),(2035,2029367048981818032148),(2036,1117002668414541833),(2037,1148554809680838753),(2038,28412966764657727714304022),(2040,3854113441943198152676959230550089),(2041,15385039468870591127572),(2042,2213847999418284015624),(2043,238710573406298120),(2044,228700096479240),(2045,140204443983974),(2046,828762948898177174),(2047,10330568534579856269337),(2048,84633957858852359148658713),(2049,108202661339699891323461673),(2050,13134536697924534214661),(2051,3210003715043230949396),(2055,3800421132487614603289),(2057,8486511133003174191143),(2058,3726481016211514793992),(2059,8486511133005321936967),(2060,12618036865012607639574),(2061,4685864838128457687048),(2062,77380661366784932395278498),(2063,262470492037476332793191866409),(2064,436896997979906079),(2065,1333156204310241297),(2068,123153825923135),(2070,1261037035473543173),(2071,1071983718196240519),(2072,1010191112170163810792387452994),(2074,15089733919008555704326),(2076,1002816059063739968965534875654),(2078,235859270705246),(2079,15238046488879988138039),(2080,125908377215139),(2081,99135717629532080812924953),(2082,10331185540376276705288),(2083,487301465229079083184048181301482392436740),(2085,12618036868861837647879),(2086,8781690634858846077128),(2087,554635524795084800213154865177),(2088,3800452665380647936007),(2089,4685909891719534927897),(2090,30528992889953937791459348),(2091,8449568153646822473861),(2092,229256362557493),(2093,876630),(2097,69826169782325),(2098,208923115077685),(2099,262466865185996300688509943812),(2101,954816453692547156),(2104,2150158270771006118226982751887364),(2105,16778936483),(2106,7342659925882862485639),(2107,89464237222577361268318233),(2108,8707894651362471116941),(2109,1148544913740849359),(2110,463918594066161671),(2111,1012731970867714610003559235590),(2112,15053020599039849775170),(2114,968374535534575763),(2116,954832946501156917),(2117,69825498357791),(2119,1121512867796861012),(2120,1153061709051388094),(2121,963853893275656326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1440d68a171129 0x177c71e907903b6 0x156459b856d0c2a 0x13ec7e58da10d06) (w 0x150421183ad09fe 0xe046c5806906a6 0x16b414c823b1d8a 0xe5c31c85b70c52)) (q (w 0x5ac2e180d1060e 0x23a4020824d0ace 0x285472b89868533 0x2adc33e882309d2) (w 0xa2434284ed0d2a 0x185431080510026 0x36247008db10416 0x349c2db86290532))) (q (q (w 0x170c06883070c72 0x82e020824d0ace 0x285c14cd08b1169 0x340c0ed80510702) (w 0x188421185dd0bbe 0xbf419d828917be 0x23a4340820b05fe 0xe5c69385b70c52)) (q (w 0x9342b385c301a2 0x147c18c420b8082 0x82e2b3820b11be 0x14dc43f908b10b9) (w 0x21ba19dc24d0633 0x159c19d838182ba 0x1042e185b70416 0xcee5498b6c8417)))) (q (q (q (w 0x1d7a105c20b0451 0xe5c08684118d0a 0x2cea20cc975130a 0x105c00945598d0a) (w 0x22a63338ab68ebf 0x20b42ef830b0c2a 0x1f0c3e081db0dce 0x43426d84f90eca)) (q (w 0x30c445948e9872e 0x12ce2598ebe9527 0x22da568c2ff0699 0x2d8e1cb8b4d9862) (w 0x14bc28f8997135e 0x170c2db8041049a 0x3cdc29589d696db 0x208c3738a150622))) (q (q (w 0xe5c3428ab7105e 0x275e12689af1312 0x306c43f810d1329 0x2adc41189ef142a) (w 0xc2418886670cda 0x3ffc43f4c17872e 0x285438882c918aa 0x3b260dc75b0ec6)) (q (w 0x305c3ad8c1b142a 0x305e3428f5681db 0x1042076c0ed1346 0x3b446188b31dc6) (w 0x155a076c24d072e 0x149407644118d2a 0x76c4eb85390a7a 0x1046c48e010c2a))))) (q (q (q (q (w 0x3b65b685c30b6e 0x155e2ef86fb1bd1 0x14942dc864718c9 0xcfc20845b98d8a) (w 0xe9c25a85fd0026 0x69c2dd8c650962 0x104600680410b86 0x12c64c38a931329)) (q (w 0x20d40bb8b950591 0xb260868a9f0e16 0x21fc42e8b41107d 0x12c4164886310e2) (w 0x9341c483a7038a 0x197c1668b3a8593 0x1a0c34a875f0c72 0x2f7a1d3c041049a))) (q (q (w 0x13cc19f847b1d7e 0xb241d38da1070e 0x14f41fb85b70822 0x3aa430a803d17b2) (w 0x106c006800f05fa 0xa2460885b90c3e 0x10436285570c42 0x149429c809d1a4e)) (q (w 0x285436d42c98b86 0xb242db89af1046 0xe9e0768b6d0b86 0x1a5c07a832b0cf9) (w 0x106c07c847513f6 0x76c021827b0eca 0x18542ef8e3b1c7a 0x11341af83a7156e)))) (q (q (q (w 0x136c4748a2f10e6 0x225c3428397132e 0x16dc4d789890ae2 0xfdc5b682c90b86) (w 0x3d6020824d01da 0x3cdc4bc8a9f168d 0x3d4295852910e6 0xb244878989072e)) (q (w 0x9345b680ed07ee 0x2d344cb40ed8082 0x82c076822881eb 0x3b41838c6881db) (w 0x145419d40ed8452 0xd2c1a88679108a 0x2212105c23306ba 0x26e445c822989b6))) (q (q (w 0x1fb44ba427b9332 0xc1e26d8c468593 0x14ac49e8053127d 0x3f02195c9470a6e) (w 0x36d4455433b901a 0x10461828368874f 0x2aba23dc39b0e99 0x12c61cb866d0cca)) (q (w 0x33d225ac8a90615 0x13ce2e08bdd17e2 0x2d6c2abcf6b1dd1 0xf3c60945b99e1e) (w 0x1bee5bc83208db7 0x35842b4855f15c9 0xb3c61c47ed8b02 0x160c0ac83e305a6)))))) (q (q (q (q (q (w 0x20fe7448c00901b 0x41dc664866b120d 0x259c309855f0c6a 0x29e43f58ae115ea) (w 0x21c0f287810f06 0x341c37487ac908b 0x932454c0fd02da 0x50434648e98006)) (q (w 0x41543348c348d1b 0x275e2948978920f 0x206458749fb902a 0x27ec2958872955f) (w 0x2c3e3c08fe293f7 0x26944fd851f1311 0x29645a449fb81da 0x14fc4394a59821a))) (q (q (w 0x1c4473f4b3b92f2 0x2cec08683110ec6 0x27ec4cb8989072e 0x14cc07689a503ca) (w 0x15bc15b4b3b92f2 0x3c3c4d78df5094e 0x1e7c3e388351b0e 0x21cc3b2881906be)) (q (w 0x136c40a83fd072e 0x7944d4895b0bce 0x265c3859044856f 0x2d344d744a7810e) (w 0xfdc07c8d7f0b6e 0x129c53c88190622 0xe5c29b887303ca 0x25044d282b71312)))) (q (q (q (w 0x2cec07689fb132e 0x21cc4cf8b0e856f 0x147c4c4852b13ae 0xd746c389af072e) (w 0x3b44d2839701ea 0x243c1ae8d87135e 0xeaa07ac941056e 0xade11985fb0c9a)) (q (w 0x2a1c67c80eb186d 0x3aec17b864d04ea 0x2b5428643ab9e62 0x31542ca8423106e) (w 0x5845c4899706aa 0x9ac02e83f501d6 0x4d445b82b70756 0x8cc75d80351e62))) (q (q (w 0x361c4d782f711ce 0x214a253cab506b2 0x17fc5d3864b034a 0x8ec279805d00c6) (w 0x204461b8873077e 0x3e40758179116e 0xbdc47380ed1af6 0x2ad41ac8d87135e)) (q (w 0x3d412684a7121e 0x15c44c440639282 0x4b40998179912e 0x4d48148af0834b) (w 0x14cc5d689788477 0x4d411d81071312 0x14dc2b8815c820f 0xd2c109810710e6))))) (q (q (q (q (w 0x361c4d788971712 0xd641c484a7121e 0x41e5b981db05ee 0x311c29b84db02b9) (w 0x34dc45b899702ca 0x6940838b790472 0x18c007800d1552 0x361c4d788e7026a)) (q (w 0x250407a824d06b2 0x474090817880c7 0x17dc61481a51022 0x40ba0b2c2f706b2) (w 0x35ec0758811186e 0x41a075c2f711ce 0x9d40d28c1316f2 0x18c32680eb1552))) (q (q (w 0xbdc55a84a702ca 0x250407a824d06b2 0x1552031c0ed11ce 0x3ae75f84710996) (w 0x21c207ac2c9130d 0x41e4cc8977102a 0x3ae36284b301d5 0x26e44c2881510fd)) (q (w 0x5e66ec8f4682cb 0x42440b2c1651235 0x14f4347834101ea 0x93434085250a72) (w 0x1b1429780ed156a 0x59e2928166834b 0x5f60d28d7902fa 0xda2075c06901d5)))) (q (q (q (w 0x18a029c94700a6 0x59e031853d02ce 0x9ec61890551161 0x43434f8107072e) (w 0x229c1cb8c30834b 0x21720d2c1a5121a 0x16f40d28871060e 0x5f409a80eb0bfa)) (q (w 0xd741af8ab5049a 0x149429c80f50686 0x2f6407686c50a5e 0x18a075c06302ce) (w 0x1c2c72c416797b2 0x24344888909133e 0x2a220bec397021a 0x1adc576888f1656))) (q (q (w 0x3bc437988150ce2 0x59405485b70c6e 0x1b1455a824d01da 0x59434f827a82cb) (w 0x3d4126817d020e 0x2ad429e816706ba 0x18c07686c50a5e 0x21343148eb4834b)) (q (w 0x296430a86191a56 0x25fc4a784190622 0x1a7c0d2881503ca 0xe5c0be810702ca) (w 0x14f407680f5021a 0x1b1455a824d0a5e 0x14e40b3835d00c6 0x41e031852500c6))))))) (q (q (q (q (q (q (w 0xff41268397155d 0x218c07688750702 0x14f442e83bf06ba 0x18c3628ab50a5e) (w 0x16cc80e416582ce 0x18dc33886b50d6e 0x28ba0b3c6c50b6e 0x41c0b3887f02ca)) (q (w 0x3b32083c0630a7a 0x75413f82851ff6 0x3ac2f3810703ae 0x41e29c806281d7) (w 0x149449e8053127d 0x3ac031852f02d6 0xe5c4b4833a80a7 0x1a141268947126e))) (q (q (w 0x1e2438986e7142a 0x24fc46687c30f76 0x3cac0298d790a4a 0x24ec0b580ed1286) (w 0x14bc075893d020e 0x1094019405380c6 0x27245ad8ca10276 0x1e8c7578f8502e6)) (q (w 0x1f0c3df87130e82 0xce0438571119a 0x29da0b2c087074d 0x1c3c3d18b5b1e1e) (w 0xcc07f810b02ca 0x2a442928903127e 0x41c49d8b6500a6 0x3b44a18947126e)))) (q (q (q (w 0x1b1429780eb127a 0x14f4433403380c6 0x18c075803300a7 0x14ac00188668067) (w 0x34fc0194063927e 0x35e429b836881d7 0x1fb2083c305048a 0x251c49b808710d6)) (q (w 0xcc076894303ca 0x219a083c0eb020e 0x3ac08381658a6e 0x5f628f893e82cf) (w 0x9320b3c0eb02ce 0x249455d406380c6 0x15a42af859d034b 0x1a142c08d611466))) (q (q (w 0xc945538b5083af 0xb0c7568b79059a 0x2f8c21185ff0426 0x18dc04388cf0262) (w 0x3fac33c86cf075a 0x75c4a6823b8b6e 0x251c49b853710ce 0x3b407580631286)) (q (w 0xa160198167049a 0x25344a3893703ad 0x59c03182850d7e 0x59e07689430066) (w 0x16046b0856915c9 0x1afc11d41d79466 0x59404381d7129a 0xcc126806309c2))))) (q (q (q (q (w 0x3b44a18947126e 0x18e0b3866501d6 0x41e075817d020e 0x1d8409387ef1831) (w 0xe5c2b686131116 0x18c0f2810710ce 0xcc07581670cda 0x219a031c0ed1286)) (q (w 0x3ae03189030656 0xecc7e08a4f1871 0x41e1cb8b9b077a 0x11bc6a58ddb1b79) (w 0x42407e86d90daa 0x16047eb8569020e 0x33dc56941078abe 0x20b450a87e11cae))) (q (q (w 0x41c1378ed31046 0x24fc083c5690abe 0x24dc2b3893d0a3e 0x21920b3c685128e) (w 0x395c24b81cd0ad2 0x20b43f08823142a 0x75e6a08032839b 0x9dc11dc63b1d55)) (q (w 0x222c142c1311e92 0x9340eb85410ada 0x16b42f38d7902ce 0x11340768943119e) (w 0x3ac0b580631206 0x12dc6ff41678066 0x1e1c30a87e10b62 0x15dc1d68dbd166e)))) (q (q (q (w 0x25346a386bf1fd6 0x251c49b85e7020e 0xcc07580ed1286 0x59c1b1824d072e) (w 0x363a0ebc0631206 0x7ac4f787e10a96 0x1cec3bf87870ad2 0x3fac2bb83ad1b7a)) (q (w 0x1a14343894d1a8e 0x251c49b81d70cce 0xcc07580ed1286 0x240c0b38363049a) (w 0x159c49e817d00c6 0x14cc69f40638066 0x18e01980631276 0xca075c5331275))) (q (q (w 0x20c5a141678ace 0x75e347806282fb 0x183461c8acb1a99 0x7ae043886b0892) (w 0xb261fe81e5120d 0x1c1c61c85870369 0x157c83b8dbd03d6 0x1e1c3f289670ad2)) (q (w 0x1c4c53c8bab0f46 0x21ac385870f0e22 0x64477b4307810e 0x6d2195c0870ece) (w 0xf8c0f582ad07f2 0x1f843c289671b7a 0x1cfc5d58a790f4a 0xc1c654832b0e72)))))) (q (q (q (q (q (w 0x21ac7fa80fd0212 0x14cc4bb833b810e 0x39a41cb8567130e 0x179c486899912ae) (w 0x9340eb803301da 0xd0e82d8063156a 0x242c4ba81e50675 0xe5c2b3898b12a6)) (q (w 0x179c1a1851f0a52 0x9340eb803301da 0xcee82d8063156a 0xcec1a1c5671ca5) (w 0x2b84256433b8066 0x12e431a80bb0c52 0x1d3c3708e7d01a2 0x10ac37e86ff1afe))) (q (q (w 0x4541fb861900ee 0x401458085d11fbe 0xc4407c896710be 0x184c178866b03ca) (w 0x157c2b68569072e 0x16b4226854109ea 0x3b443a88790a06 0xcec0eb835f10c6)) (q (w 0x18c55a824d0d02 0xb3c78140778066 0x3f7c7798cbb08ba 0x1fac3a087a50096) (w 0x157c03b87f30fe2 0x19b417885690ada 0x79443c83110c26 0x21d455a824d072e)))) (q (q (q (w 0x13d40eb886301da 0xcc2d6844d0a82 0x1a041af833b0a06 0x203442e404b80c6) (w 0x1d8c53c87e10f02 0x218c42f833b0096 0xcc1af887903ae 0x2ad41268681072e)) (q (w 0x12e0198a5f00c6 0x1de3ed88351f79 0x1c1c08484310da9 0x259c1888ee70e96) (w 0x157c03b8a7913f2 0x3a745198d610ad2 0x7942c08685072e 0x69205dc3e9049a))) (q (q (w 0x184c690866d08d6 0x181c03b8a7912ce 0x2ec50b8a330ad2 0xe5c2af8d6103ca) (w 0x2ee2c0824d0d0a 0x262c08ac53312f5 0x159c07685e70176 0x18c55a833b0096)) (q (w 0x2a2c72b41a58066 0x35843ba8ad30892 0x38481c8448874f 0xb046ed8e6d1e26) (w 0x15a42af83a70972 0x2ec7eb895f1366 0x2ee0438581049a 0x41c48441a5834a))))) (q (q (q (q (w 0x2414488890b0a66 0x75c07685e7122a 0xcec02585670d0a 0xcc0318ab5049a) (w 0xcc07685e7034a 0x12c19d8063156a 0xe9e53c8966834b 0xcac15681b50e72)) (q (w 0x211457c8dbd07c6 0x2614043830710d6 0x271c0f28e9d0a66 0x246c4dc899512e2) (w 0xcec0eb80ed0bce 0x2ad41268567072e 0xcc0258063034a 0x108c25b8de687d3))) (q (q (w 0x118459688b1114e 0x3fac5448577107e 0x3c2c1f48d470c6e 0x1a040eb8033034a) (w 0x2c4a0d2c04b00c6 0x20fc5968423096e 0x18c31b8feb1512 0xcec0a085830d02)) (q (w 0xfa6019804b034a 0x14cc4c283071951 0x26544b889c703ca 0x159c1f4891b1372) (w 0x18c55a824d01da 0x69419d814103ae 0x422c78580330096 0xcc55a824d034a)))) (q (q (q (w 0x4c4518404b80c6 0xfd415b41a585ee 0x12c17b80350882 0x18c1ae82330d4a) (w 0x25dc28f897483af 0x232419542b782ce 0x79438587390f3e 0x1f843c281ea8677)) (q (w 0xcac39f8bab0f4a 0x1fac4b38dc3060e 0x3f4084833b14f2 0xe5c04381e51fea) (w 0x93484588b903d7 0x416c07685e70006 0x147c485432b8066 0xe02195c1670656))) (q (q (w 0x59c031832b0a3e 0x7ac474432b856e 0xcac4cc8871121a 0x416c01980ed0bce) (w 0xd545c441eb856e 0x1747da81211812 0x238c07a83ab04d6 0xd475d8f3103ae)) (q (w 0xcc076824d05ee 0x18c119835d0096 0x422c65288b4806b 0xd60b38033006a) (w 0xd40f5853702b9 0x244201ac06302ce 0x41e3428915020e 0xe34105877f1b51)))))))) (q (q (q (q (q (q (q (w 0x75e01a80630066 0x2ec0eb8905020d 0xd418280ed0bce 0x14dc42e40bb8066) (w 0x41e05d80332116 0x41c0ebc5670701 0x22c401980630176 0x8ea05dc0332116)) (q (w 0x6947218bf903ea 0xcc2d680ed0a82 0x18c1ac82f7013a 0x41c2b38a24820f) (w 0xcc281856d1122 0x7ae05d824d006a 0xcc0b5853703ad 0x30a466f41d780c6))) (q (q (w 0x5ba105c2f70bee 0x341c334840115ba 0x2b5463885091272 0x2d7c41e88370e26) (w 0x4d4374855f0f5a 0x3b4c03b87eb0416 0x226444e8569039a 0x16042f3885b111a)) (q (w 0x1504083856d0d0a 0x9341ac81eb03ae 0x3b401a85030176 0xd603180330b5a) (w 0x31e203bc56d0065 0x159c05dc893025a 0xbdc01985f71852 0x18c1ac853300ee)))) (q (q (q (w 0x2ec37d4107806a 0xbdc1ac85c11826 0x5ba0e6c89311be 0x1c04000804f022e) (w 0x143424e87731d2a 0x20dc3848ad518e2 0xd244ed8bb7057a 0x15a42af81cd075a)) (q (w 0xe044c789530b02 0x41c09a8567130e 0xc14294853300ee 0x113403180330bce) (w 0x2a2c4ed4077806a 0x59c84441079b7a 0x14cc03b824d0066 0xf5c3da4035806a))) (q (q (w 0x13fc27e8bfa80ef 0xc140d28b7309e6 0x75c33f806301da 0x265428f8051048a) (w 0x12c35f803502ce 0xcec1d381b4822f 0xf8c57c8db5059e 0x2114183886b1b7a)) (q (w 0x9341cb81e51d3a 0x26144d18087022e 0x59c4ca85330a3e 0x26e44e389710bce) (w 0xd40eb887f01da 0x3b6019804b0d7e 0xb9c02e8bed013d 0x147c132882911f2))))) (q (q (q (q (w 0x3c2c4ca80510a66 0x246c11981d70cfe 0x12c35f803501da 0xce019856700c6) (w 0x27bc388878f1ec1 0x1d8c2b7856313e6 0x51c08689ed0eb6 0x268a01ac39709b6)) (q (w 0x10ac7ce404b9efe 0x10942158f7280c7 0x2e846f6810b01fe 0x173417a8d62813f) (w 0x3abc7dd8d9f094a 0x1eec38989ef155a 0x179c57d84f90f86 0x51c26d8329126e))) (q (q (w 0x21c52888c281db 0x246c4d184db130a 0x14e444441178096 0xc5a08bc11702cf) (w 0x1dd42cd86f706e2 0x24dc2b7856308de 0x109404381470652 0x1e1c384871f0856)) (q (w 0x51c0ba89c70e22 0x12c48d80870066 0x15042d689a3130a 0x13d40b5811702ce) (w 0x29fc07f8f7282df 0x277c3e787131f76 0x2614212842b02de 0x24dc0a3811702ce)))) (q (q (q (w 0x246c4d189c70652 0x2222025c0330096 0x12e025887f0a7a 0x1d2a08bc2ed163d) (w 0x1b9c48088131e4a 0xbb444187f30fd2 0x19142ef416783ca 0x12c292888882df)) (q (w 0x6961178f7c8097 0x3c647a180391605 0x26520dac5c31522 0x2fa20e6c04b0a66) (w 0x189a0ebc08105ae 0x13fc4ca41eb854a 0x39045f4420b8096 0x228211dc2cd05ce))) (q (q (w 0x9b4132806f0426 0xbb41cb823b056f 0x1da15ec87f028e 0xa6c5b840778072) (w 0xbec03b826904da 0x3094191832705f2 0xcc33f82bd049a 0x14dc0e6898500a2)) (q (w 0x8ea03bc04b132a 0x1b92183c147072e 0xf8c07e832b851a 0x1dfc6d183090046) (w 0x1dbc4f98a790e22 0xebc19489370ed2 0xbb40a383971ba2 0x1c1c25f8a088677)))))) (q (q (q (q (q (w 0x1c4c14687870fca 0x5d45f481950e22 0xcd4109826700de 0xed41d783070676) (w 0xbb41cb855f1ba2 0x1ba403b8a91049a 0x246c29b887f028e 0x1444e38329126e)) (q (w 0x82c28f89a30066 0x26144d7804b132a 0x91c19a4077839a 0x1c240ca8be913e6) (w 0x21c0a38175072e 0xd5612682ed10fe 0x147c4d180770a6e 0x265401981cd130a))) (q (q (w 0xe245c743718096 0x1dd45ad8e710b9a 0xca449b8c7f0906 0x1e8c4f983f7138e) (w 0x2ab438887870e1e 0x51c04381750e12 0xbe434a8da0871b 0x11d449589230512)) (q (w 0x277431d800d071a 0x91447f832901a2 0x7344c280870582 0x14429b887f028e) (w 0x13ec28f89a30066 0x1dd21c6c04b132a 0xc941c48e711596 0xca449b838d0cf2)))) (q (q (q (w 0x1c3c3d182c1138e 0x21c0ba87110f0e 0x21fc0a381cd130a 0x147c4d180510a6e) (w 0xb06019804b132a 0x27bc16085791fb5 0x21c0a381750e12 0x1dc1b8853710fe)) (q (w 0x26bc105851f1346 0x261402589950066 0x12c4ca852f039a 0x30e42d78a0880ef) (w 0x1c4c0f487870fca 0x1bc0ba81950e22 0xed41d7821304ce 0xe5c1838e8d066a))) (q (q (w 0x2a4412682ed0676 0x271c19489371236 0x14403b8e011372 0xcc29b887f028e) (w 0x14bc4d781cd130a 0x12c4ca851f1346 0xb841c78fc48417 0x15a44e487751ce2)) (q (w 0x1c445d587870abe 0x82c0438ca90e1e 0x26bc43f81470dd2 0x147c29785371346) (w 0x271c0198329126e 0x26e40e68985132a 0x12c02880771c02 0x12c28f89948417))))) (q (q (q (q (w 0x26140ce83548583 0xcc29789af1236 0x268c4ca81cd0a6e 0x14020cec04b0582) (w 0x246c0ce8355197a 0x1dc0e689850066 0x19fc16089a300a2 0x12c4ca85370416)) (q (w 0xbe47a682b680ef 0x8d4132419d85d6 0xe2409087b50476 0x67418f83230d96) (w 0x261415e824d11fe 0x82c33f8051039a 0x265429b887f028e 0xcc16089a30096))) (q (q (w 0x13c7b0404b80ee 0x1de1e88b50809f 0xc24658832b07c5 0x29e44fc87110efe) (w 0x3f43b4876f13e6 0x2ada0cec3970212 0x32c468d874d11b2 0xa342bf89f913de)) (q (w 0x2fa44f2870b0e12 0x13402c8175032a 0xebc0ce83351cba 0x24dc1cb8283076a) (w 0x3f417681470652 0x179c01982450212 0x1c2c53c8116833b 0xcc0a3819d02e2)))) (q (q (q (w 0x7361d78824833b 0x12c0ce8a530499 0x21742b681488417 0x2a441b3824d072e) (w 0xcc2b386bf1b0e 0xa0e0fe87448477 0x171c2b6828510b5 0x21bc297887310c2)) (q (w 0x36340fe816e850b 0xa1443a816f8b86 0xa1629788730d02 0xaac11342b790de) (w 0x5343c48bcf07b6 0x2b14552883d00aa 0x8ec02583b916ce 0x21cc15b824d05da))) (q (q (w 0x179c28f88710a5e 0x9140198329126e 0x55a113c86f10f2 0x37c4184830b02aa) (w 0x20dc3b886e715aa 0x2d9c36e856d107a 0xbb411d804b0b02 0xd8c12683970066)) (q (w 0xe5c0a441579ca6 0x55c29788728293 0x26220abc36710de 0x89c29b86c52112) (w 0x55c3408157072e 0x8ee6c3804a844f 0x2e32113c157044e 0x224c7a482770c76))))))) (q (q (q (q (q (q (w 0x140c0ab856d14ba 0x2624514844d1ca6 0x89c126886f0a7a 0x1134017886f06c2) (w 0xade113824d1452 0x93415b85370509 0x21c20abc157044e 0x14f47b842278a7a)) (q (w 0x12a113c22702ae 0xd9c6c382859436 0xcc1138873132e 0x10ac735422782ae) (w 0xfb454e858d0b26 0xbb41948937189e 0x55e2b38156856f 0x21cc2928227844e))) (q (q (w 0x55e113852b02ae 0x16dc4388f690095 0x21bc01985c30a4a 0x6aa113c8730a5e) (w 0x16d432b8b2d054e 0x1adc35a84cf0922 0x1bcc77886711c8e 0x6ae36285b70c6e)) (q (w 0x21cc2928f6910e1 0x21747cf885a857b 0xeb45d485770356 0x391c35b86b5099e) (w 0x18dc3798ef10ce2 0xaf4438804b0b6e 0xcc3628525145e 0x21cc297886f005e)))) (q (q (q (w 0xcda0d5c22710ea 0xca449b8333160e 0xaf63208dbe844f 0x6ac019853d158d) (w 0xade2b782b68583 0x243c30989591349 0x2692183c03305da 0x16dc32485bd02ce)) (q (w 0x1d6c4f98c8b0daa 0xbb41688bcd060e 0x243c4d48329126e 0x265c26d80330d3e) (w 0x3d7c12641679312 0xc1a0b3c167060f 0x28bc29b8167072e 0xb040d5852b0a7e))) (q (q (w 0x265c019828502ae 0x6ac29b89890a56 0xb3c524861c82af 0x1dd4569880304de) (w 0x1a8c2a6848d0952 0x39320b3c69d1592 0x32c40b342858526 0x1a14499882f107a)) (q (w 0xe5c1768329126e 0x6ac29e815682cf 0x1d5c13b8b5082af 0xe7c11241ab965e) (w 0xc24112c329126e 0xb062de8cbe8527 0xcae02583c710b9 0x16a481084b70aa9))))) (q (q (q (q (w 0x1afc31b8d4710ba 0x21c401981570b5a 0x171c43880330656 0x170c2db832a8677) (w 0x21c419d88750066 0x59e1dc81668657 0x9341b283c70475 0x55a11dc15311d6)) (q (w 0x3fac025433b8686 0xd561d683b90687 0x2ada1b0c1570066 0x8ec195437195e6) (w 0x8ee1b080330676 0xcac0ab8537148d 0x38c4437423b8476 0x8ec281852b0ace))) (q (q (w 0x3eec064415782ae 0x208c38487710193 0x367c51187cf0efe 0x8ee26d83b9028e) (w 0xc195c5671215 0xd861ce877a8677 0x3c2a1c6c0130901 0xfc440887d720a6)) (q (w 0x18a43bd43a78846 0xebe1e388b68757 0xf4635f83b58096 0xfa631c8fcb0889) (w 0xd8634283611129 0x22e220cc4470bfd 0xe7444a443192a2 0x37dc51187088883)))) (q (q (q (w 0x11865fb899688bb 0x5da235c9211331 0x1e7c0ba8bbd086e 0x21c19489370e16) (w 0x81c3af8e00886f 0x11bc25c8e0c88eb 0xca449b89171e42 0xb4c52b44818aba)) (q (w 0x1e1c36886a707c2 0x24dc3848711142a 0x1202253c3b90652 0xee42538ca90272) (w 0x120645388b3117a 0x22dc253c13f02e9 0x367a256c83d0e26 0x1dc456a83371876))) (q (q (w 0xee46ee883d106e 0x12ce0198157028e 0x37742598c211079 0xcc0ab81470772) (w 0x27e45e580c88967 0x20d43c487710e26 0x26744c38ddd107a 0x55c01984b3121a)) (q (w 0x12c1b186290d0a 0x5ac2a08bd90b6e 0x32612685c302ae 0xcc1948d1d18c9) (w 0x2f6406486c50b86 0x3260ab816b0a82 0x2d5a259c6850965 0x31342fd84230426)))))) (q (q (q (q (q (w 0x12c1dc84b30c52 0x14e44c489970b6e 0x170c0ab80330192 0x84c5ce88b68193) (w 0x170c01980e70bf6 0x6d44878979010e 0x55c2928529049a 0x1a142568ddc81cf)) (q (w 0x39c31485b70096 0x25e404385c30066 0x14a412681b5121e 0x32606481570a4a) (w 0x196410982cd1d59 0x173c28886150bfe 0x19c42de83ad0d6a 0x1afc2db86372122))) (q (q (w 0x14a4292897902ae 0x19dc4518b9e81cf 0x6d62ff85f90426 0x32345de8cd91cc1) (w 0x1dc43898cfb0c1a 0xee419489370f12 0x15dc31481b4895b 0x2d6c5648ddd0846)) (q (w 0x28cc25687a7107a 0x39c02586850772 0x243c04384370fd6 0xff44d485030bce) (w 0x14944d2852912f2 0x1662073c1570066 0xac45da813f0ade 0x12a41388d21056a)))) (q (q (q (w 0x158c7698ac91bba 0xca449b882f107a 0x3e120dac3b90d0a 0x19e4429826101f2) (w 0x8d473d86f504d6 0x225c53489d91022 0xf741668389073a 0x6d43c4871307c2)) (q (w 0xee44d485030bce 0x39c1b18d870096 0x25e412681570066 0x262429289a50a52) (w 0x3f42073c0c90a4a 0x1ad45c9885309aa 0x18dc8488671075a 0x265c0a386bf0b6e))) (q (q (w 0x3e4a0dac03302ae 0x37746b9883d0ee2 0x1a1426d8329126e 0x11c154823c84c3) (w 0x9c46f28e951ae2 0x27cc4fc856f0efe 0x17fc10983370ed2 0xca449b85e70c52)) (q (w 0x162c2c883b90d0a 0x212c41e42718846 0x8ec1388ddd04c2 0x1a141dc860f04c3) (w 0x26a448781b50096 0x265c0198147089a 0x15044cb81cb02ae 0x3240ab816b1352))))) (q (q (q (q (w 0x3dec05441b581ce 0x183c4ef87cf0ee2 0xee41304271828e 0xd8c48480a90d0a) (w 0x9344bf827117b2 0x55c01981470a72 0x24dc043809e8153 0x27e1fe84db0652)) (q (w 0x15545d4837f1c05 0x18dc8488a55165a 0x2bf42bb860f0096 0x55c01984d7038a) (w 0x3cfc2ab42618d8a 0x27bc2b188cd1b3e 0x1c2c3848a430ade 0x9c626d8329126e))) (q (q (w 0x10ac2128dc71199 0x36e43358930886f 0x23d43958733013e 0xff40a385e70216) (w 0x1fbc3e187710856 0x24dc0ab84370f7e 0x9c450080330652 0x10de01981570152)) (q (w 0xd8c4438261108d 0x1e8c5ad8bd9013a 0x37dc21b850b0f96 0x51c29c824d04e2) (w 0x2a41fe8fa109b6 0x3aca04ec03302ae 0x32c417580f903b6 0x27e43bb88cd0baa)))) (q (q (q (w 0xff426d8a430fd6 0x986304860b0c0a 0x21542bb84e50095 0x20d46fb89df1bba) (w 0x2274130870b0f8e 0x3e8404e860b0c0e 0x51c12680a907fa 0x243204ec03302ae)) (q (w 0x2744bb80571f32 0x27629c824d02ae 0x10c2054cf990499 0x18dc33886b50aee) (w 0x1b140ab80330b6e 0x55c29c897b04f6 0x2744cc80a91222 0x27607380c9036a))) (q (q (w 0xeb41dc90910095 0x51c7fc40a98066 0x25d40438033130e 0x6d60ab89890a72) (w 0x1dc402586291621 0x16f419985b70356 0xcc194866b0cc6 0x20f434441ab8152)) (q (w 0x18a431b87710096 0x185430c8657044e 0x29b2130c0a90066 0x784113876f0e22) (w 0x6ac80282610ba2 0x21c4c58245131e 0x2a45c9884f09ae 0x55c01981470d8a))))))))) (q (q (q (q (q (q (q (q (w 0x14e44ba898717b2 0x6ae0da87eb1312 0x26240d58f991215 0x93406480e7013a) (w 0x21c31b8ebc813b 0x243c054853312f2 0x55c019851f132e 0x265c1da809d0a5e)) (q (w 0x27429780330a3e 0xcc28f899707a2 0x385a064c09d0a5e 0x3d0c0fe833906ee) (w 0x39e2e189230506 0x11bc1ee88d120fd 0xe245bc88970ae6 0x239c1268329126e))) (q (q (w 0x16441dc81471352 0xcc0ab860f0b16 0x274297851f132e 0x3a441ce83aa8357) (w 0x4cc0988811112e 0x6940d58a6b1eaa 0x361c02586850066 0x93404e852f06c6)) (q (w 0x4c43cc8896836b 0x7ac32d426181f2 0x18ec23b8471095e 0xc840d5870305ba) (w 0x39c0da867904c2 0xd8c6c3804b0772 0x239c299824d0192 0x55c28f8997028e)))) (q (q (q (w 0x27604e852f0066 0x55c04e87b90685 0xe1446540c98066 0x2de414484e905f2) (w 0x36344ee863b07d2 0x238c5fb85c31246 0x55c01983290a3e 0x1462073c09d049a)) (q (w 0x13b416d869f0b56 0x934491828905f2 0x111c1078d8d0c76 0x16b40ab816b0a82) (w 0xcc194844d013a 0x2e7424041ab8b86 0x55c0cf80d5172a 0x2746c686290066))) (q (q (w 0xb340c48480833f 0x67c190867f0cc2 0x1940d58673070e 0x124c24784830426) (w 0xf5c00c8bdf007a 0xb6c0198447088a 0xbe42768b790c52 0x5ac06480e70a82)) (q (w 0xa2422685ad02ae 0x363431d824d1246 0x3b0a01ec5c3013a 0x143c28a83f1070a) (w 0x13b423a803d1a1e 0xcc194828905f2 0xb6c12689230b86 0x5ac06480e70a82))))) (q (q (q (q (w 0x18ec22685ad02ae 0x380201ec09d1b1a 0x440e981d90836 0x113406480e7007a) (w 0x55c04e824d0676 0xd0c22680c901ce 0x38e445c403d813a 0x1fac5e084a71166)) (q (w 0xf7430a87810f06 0x29a406783890cb6 0x1840ed83f5006e 0x99475582cb00de) (w 0x18ec71a88690b7a 0x8bc38181a505ba 0x11340b5827704fe 0xee40ab824d06c6))) (q (q (w 0xf47f5804b0066 0x8d420c4037813a 0x3382032c0d107ea 0x5dc61787090aee) (w 0x111c135806f00ba 0x18a4326801f046a 0x4742a0841f00ca 0x3d2407c8131025a)) (q (w 0x11342d6816b006e 0x55c12683631522 0x3fac02580330772 0x27200fc09d007a) (w 0x7c1268a9102de 0x1afc1e9401f807a 0x934548801f0652 0x15dc30040378066)))) (q (q (q (w 0x84c5118e4b0846 0x51c6548b9f0e12 0x2c2c758403d810e 0x5c46e98c990ede) (w 0x1504384807d09ea 0x51c7258ebd1fae 0x5ac19489370a06 0xb345da4065889a)) (q (w 0x229c1098491027e 0x16942d38d131e52 0x93403284610a22 0x7c1d681970b5a) (w 0x1afc0198157006e 0x15dc31b869f0c92 0xa01bc09d1a8e 0x192431b8037007a))) (q (q (w 0x274126869f0d7e 0xcc0ab801f075a 0xde00c838c8007 0xc019832907a5) (w 0x16040254003803e 0xcc75e8e4b0c6e 0xd5400fc09d02ae 0x2746548709010e)) (q (w 0xf60198157028e 0x12c00f86bf0151 0x28546428e511a0e 0x24dc2f389f313de) (w 0xcc0ab809d0652 0x3ec683401f8e62 0x7c3848a0102ea 0x51c19489370f5a)))))) (q (q (q (q (q (w 0x221c48a803302ae 0x1ba42b0856b0006 0xcc0a3803d110e 0x7e04e81570006) (w 0x18a44ac83610095 0xcc00f8bf71b1a 0x113404e824d02ae 0x1924025401f8006)) (q (w 0x2740018cce807b 0x226200fc01f0a3e 0x15b444a40658ada 0x16c42288eb88153) (w 0x160438487d902ea 0x147c05481470b92 0x361c02585671776 0x2740ab80030066))) (q (q (w 0xe00f824d06c6 0x14cc28f87b912ed 0xc04e81570066 0x3263dc8986803f) (w 0x12c00f89750a52 0x55c01983631b0e 0x7e001809d049a 0x3ec442782cd1f85)) (q (w 0x351c1d685771bc2 0x12c31b8feb0d7e 0x27419489370f72 0x261c4c781570066) (w 0x33e00189750a52 0x1dfc3f486d70ba1 0x3af47258fb10496 0x25ec2de83ad0aee)))) (q (q (q (w 0x16dc31b8feb1a8e 0x25dc3dc804b12b2 0x33c299851f1212 0x7c0ab809d0066) (w 0xe04e85670006 0x7e299851f12ed 0x7c4ba8529130d 0x2be43ae848a813b)) (q (w 0x39ca067c10900fa 0xc0423240d19a1a 0x55c0ce832e81cf 0x1342eb40fb8006) (w 0x283c0b98e730566 0x1f3c3b887130dce 0x142c5d9839f0722 0x51c08684db11aa))) (q (q (w 0x265c4d489a51312 0xcbc4cb416f85da 0x6763dc820a8313 0x67e3428d9d1be1) (w 0x1d6c4f985cd1559 0x69617688d513da 0x26a454084891ec1 0x159c26d8ca30a9a)) (q (w 0x27cc08682ed1d4a 0x6ae530875b13de 0x6ac0dac567132d 0x14e40ab80330bce) (w 0xc0f2844d0a52 0x174430b8b4a83d7 0x1fbc364878d0ba6 0x3443b0807300f6))))) (q (q (q (q (w 0xbb419489371ce6 0x1864170420f83ca 0x1e342b484070baa 0x3a3465186d50d92) (w 0x1d6c3b089f30fde 0x7941768329126e 0x14cc4c785391312 0x19a4271820f0212)) (q (w 0x11340f5809d028e 0x381c0ab80030066 0xcc00181e505da 0x4247e98250841f) (w 0x2eac585830d01fa 0x1da43b6876f14f2 0x79417685e7066a 0x14e429989890006))) (q (q (w 0x11340f5809d028e 0x92e107803302ae 0x27bc2858fc70a11 0x8641128fe50eb6) (w 0x42403d80d0844b 0x34474e822481a3 0x263c0a3820f0496 0xbb42f381eb013a)) (q (w 0x113429981570066 0xe5c5b740d18006 0x1e5c21a87951b92 0x179c2858509094a) (w 0xc2268329126e 0x7ae0198157028e 0x368c0f483910bad 0xacc3978dc9061a)))) (q (q (q (w 0x1dc43738e8d1b72 0x24dc2f381eb0f9e 0x34400182ed0652 0x83e0198157028e) (w 0x1a1472b82c10eed 0x2c2c485883b0416 0x5bc6cf85670f8e 0x14e40ab82ed0bce)) (q (w 0x171c00185290a66 0x1f1a0b7c03301a2 0x1640f5820f1b66 0xc14019832902de) (w 0x62202cc0d10006 0x7ae29485330a72 0x36cc0b9856f009d 0xc14194810d0a9a))) (q (q (w 0x1604105404f828e 0x2c2c02789891216 0x2cf43b4876f0e22 0x51c0b78059066a) (w 0xc17685e703d6 0x14cc29c81570066 0x242a027c0d1089a 0x7ac26d8989033a)) (q (w 0x55c01980d1009e 0x242a027c5330a72 0x14cc29c898901f6 0xe5c0d240598a52) (w 0x1642b389a50b86 0xc29c81570066 0x3b202cc1eb009e 0x269470085c307ee))))))) (q (q (q (q (q (q (w 0x6ac2b381db1352 0xcc00185e7021a 0x13c226853902ae 0x3f9a068c1eb00b2) (w 0xbb422f8bdf0426 0x55c0f581470006 0x14cc068898b0066 0x76c6d240ed809e)) (q (w 0xc17680ed1c02 0xcc0ab81eb028e 0x13c29980d11316 0x1b9c149833481db) (w 0x343a07dc2ed0ee2 0xca4104800d17b6 0x14e44c48245060a 0x1f3c027898b0b86))) (q (q (w 0x3f408481db01f6 0x14cc068898f01da 0x55c02c81eb028e 0x6b20b7c0330006) (w 0x1034476869101e6 0xa7c0258d891ada 0x20f40b78e570546 0xca40ed8e2101f6)) (q (w 0x1641228529060a 0x263c01981eb028e 0x363431485c31126 0x3444c585391312) (w 0x3f407c804f0a66 0x55c00180ed0212 0x20f472b803c80b3 0x2f7c10983350ee2)))) (q (q (q (w 0x18a402c8e0108be 0x3444c4898b1b1a 0xc17681eb028e 0x14cc29c81570066) (w 0x1c446d3403d809e 0xbb401e8a1d0ec6 0x7ac0ab80330006 0x1fbc4178370807b)) (q (w 0xe5c18487610dce 0x5d407e8d06809f 0x346566803280b3 0xbb40ab8cdb1165) (w 0x1dfc4f980330006 0x147c06880031b7a 0xee447540d18ace 0x29e43c085f481db))) (q (q (w 0xcc28f898913da 0x3ce001839702ae 0x24bc3c0882f1bc9 0x15bc2b18a790dce) (w 0xe5c194893713da 0x3ca07dc3b90d0a 0x22d2068c0d10a4a 0xc079cbcb1baa)) (q (w 0x34606881570066 0x138c07481b10315 0xc740f180051272 0x2ddc3a58c770e36) (w 0x3a344f78329126e 0x51c4f98335042a 0x1ee4019400585da 0x142a074c0d102ae))))) (q (q (q (q (w 0x1f1c3e081731896 0x1de43bb866f0e26 0x14bc4c7810d09b6 0x51c17686091352) (w 0x55c06880030066 0x2874792800482df 0x123455b400585da 0x164415889f915a6)) (q (w 0x183c0cf87690b16 0x24dc1cb8ce91c0a 0x179c34281470652 0x5bc0ab80330006) (w 0x344025868501d2 0x14bc01a897482df 0x3a40b7897f12f2 0xc0ab80330bce))) (q (q (w 0x12e02580d1007a 0x2564194825d00ed 0x18dc6c3803d0a06 0x2c2c28684231a26) (w 0x42441d68e8d0ede 0x19c46dd85770006 0xcc0a386bf0b6e 0xda4025815701a2)) (q (w 0xc140b583291b0e 0x55c02580330006 0xce1b1824c8007 0x1f3a01ecb270499) (w 0x136c765850b1cee 0x12e00189130852 0x2e0c15f80af1e51 0x167c2d985b5108e)))) (q (q (q (w 0x36546fb85c10b46 0x2dcc17b8b851512 0x3e4086824d06b2 0x142c3e787130096) (w 0x136c46386c11d96 0xc4898429089a 0xdec34b404b90c6 0x34651a824c80ef)) (q (w 0x1bba01fc03f0499 0x2fa074c2210446 0x341c760817119d6 0x33c205fc07d00ea) (w 0x15c444341578852 0x62e09f8af082df 0x3e40b781250079 0x14e4484403d876e))) (q (q (w 0x244c48681a302df 0x27bc48c80030a4a 0x4fc0b8870913e6 0xf44318567121e) (w 0x93201ec0f9076e 0x3cd41cb819d8262 0xedc07c818a833f 0x62e01e890b033e)) (q (w 0x1e045318a791b45 0x67c0c583dd10c6 0x3e41db803d1216 0x158c0c681b6807b) (w 0xf6416680db016a 0x341c07487170736 0x3d1c64482f300de 0xfb41db8a511702)))))) (q (q (q (q (q (w 0x1c4c3b88789028e 0x367c2b887cf0e4a 0x71445384db0852 0x15c4423888709ae) (w 0x367c3e787131bee 0x10a448a8905028e 0x242c26d80031226 0x147c19540db921a)) (q (w 0x9340988be08317 0x51c5c389028263 0x14dc43141a3826a 0x6ae6838af8834b) (w 0x35d20d6c57f0a95 0xf8c33682ef055a 0xc2c1c9855f1b7a 0x1c4453c89ef0f0e))) (q (q (w 0x6c61cb870b0e12 0x2f82092c1250499 0x6de2b3890b024e 0xeb40f5cb970499) (w 0x160c578890316ba 0x67c4868141007a 0x229c07c85671216 0x67e2b481b0807b)) (q (w 0x244c48a89050262 0x159c485890d0006 0x4d401e413181f2 0x62c07c813102e2) (w 0x315a01ec1b710c6 0x1afc1ac82f7170a 0x6de17d824c8263 0x1c9445380bf1c91)))) (q (q (q (w 0x1f3c37b87890e26 0x143423787ad0982 0x1ba42b48b1313ca 0x157c29989090852) (w 0x93429b88630346 0xc4898915120a 0x22a45ae40bf8aee 0x27920d1c9e70282)) (q (w 0x5da105cb5d1152 0x68c45341b18362 0x218c214855f0ad2 0x241429985371212) (w 0x15dc0018913122a 0x3c5418541a3872e 0xf741f182ad0726 0xf40d180be841f))) (q (q (w 0x2fe195818b121a 0x68e2b385371215 0xe2461881311235 0x240c1ac82f70642) (w 0x68c431856d1aaa 0x4c64638905049a 0x118c10585331211 0x244c48a89050ad2)) (q (w 0x42407e855f0006 0x242c0a0839716ba 0x242c0d285830ace 0x4c645381310ace) (w 0x4c20d1cec71585 0xf40c5890d017e 0x2fe554824c807b 0x932098c15306f1))))) (q (q (q (q (w 0x80412641a58746 0x7d60fa824c8403 0x932105c3650499 0xc8c1264225863e) (w 0x9864ea824c8497 0x932138c3210499 0x4ac126427b86b2 0xa0e192824c8257)) (q (w 0x932149c3270499 0x474126412d825a 0x46e08d824c823b 0x932090c1210499) (w 0x4cc12641298252 0x7ee0fd824c8267 0x932156c3570499 0xbe412642b385ee))) (q (q (w 0xb2e1d0824c8583 0x9320fec1fd0499 0x81c12642038406 0xbde182836c840f) (w 0xe92104c3050411 0x2dac12642f9860a 0xc065c8824c85f7 0x932186cb790499)) (q (w 0x2ad4126431d96e6 0xc865c2824c863f 0x932191cb890499 0x30fc12643259892) (w 0xcae3e2824c864f 0x93219acc230499 0x345c1264339984a 0xd0e698824c8677)))) (q (q (q (w 0x9321aacbf90499 0x1704126435799be 0xd8670a824c86b3 0x37121b1c3051c9d) (w 0x2bdc1264365860a 0xdb6721824c86d3 0x9321b8ce830499 0xc1479b43779dda)) (q (w 0xe1673c824c86f7 0x9321c6cf970499 0x3e0c12643a194d2 0xe96712824c8747) (w 0x69a14bc2970499 0x357412641a7860a 0xeae535824c860b 0x9321dac5f70499))) (q (q (w 0x415c12643d19b02 0x106020824c87a7 0x9321ebcffd0499 0x24a412643e996ea) (w 0x101e3a2824c87db 0x93205dc0bb0499 0x248c12644199972 0x264c001898c849b)) (q (w 0x10d60a98dd48863 0x3d1221bcf071395 0x12a42cc44458b86 0x114634286a313b6) (w 0x1036057840d0931 0x187c330848f0bc9 0x1a4c160867c88c3 0xb04165828288cb)))))))) (q (q (q (q (w 0x11de19c85e088eb 0x11ea240cb531305 0x167c272447b871e 0x29e44fc84b48913) (w 0x129673a89ca8917 0x326a257c6851d35 0x12ce54b83310cd6 0x12d60a985831cbd)) (q (w 0x3412270c1dd1df5 0x3742279c3fd0fd6 0x187227ec2ed072a 0x35aa287cab7091a) (w 0x144652586671bf2 0x86c7a8454b8772 0x155e29e89a08a9b 0x155c4cb8537065d))) (q (q (w 0xd7c6c345579342 0xfcc264843a86bf 0x4104275803706ca 0x2f2c49f4365881e) (w 0x13a401b443b889e 0xbdc603403789d6 0x17c02e83528abb 0x1a483a456188d2)) (q (w 0x188410185e480d3 0x5c407c8d7e8ad7 0xd9627483648af3 0x1e6a274c0690ac1) (w 0x153c2b4871315aa 0x276c442883d106e 0x2a244e588c1193a 0x28a482084e9075a)))) (q (q (q (w 0x26b44e184f5089a 0x26fc207856b0a5a 0x14cc28e89a11f92 0x15e22a7cacf0cf2) (w 0x51c4608e1d0e12 0x252c207852d135a 0x28a428e85331342 0x33122b0c4f5089a)) (q (w 0x15b46aa4579833a 0x153c4a5859d9182 0x25b427a844d1452 0x14cc4d0852d135a) (w 0x19dc068454f8a3a 0x26b42a780d08b3f 0x19dc207852d0a66 0x1584567454f959e))) (q (q (w 0x3e423a889e8ac3 0x8dc602828918a6 0xeb40ba813506a6 0x1e243898a1513b6) (w 0x16042d887e50fb2 0x1ada11bca290102 0x8dc48c45a99512 0x16a44e5859f060a)) (q (w 0x191c32788570ac2 0x12dc26a84670ca6 0x179433886790a9e 0x410427a844d159e) (w 0x14cc4d0852d135a 0x8de207856b0a3a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,68627642527023791811712725483641970713),(4,71939794157203906228519044),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,136903492550728),(17,153933305790469),(20,84634842762101855451463685),(23,1335320),(25,136901614182452),(26,262474119147017105702467837977),(27,117112150016204),(30,136900472741928),(31,846777896961876020),(32,127008962437172),(34,69218862224589580804358277),(36,28412966742127634680979463),(37,347129391044721335895867911192447378071592),(39,486444288650395684),(40,139649050722388),(41,1121520014487633944),(43,64681257979041852273532953),(44,983009018693486863787871092757),(49,144294679154210597713272559296924237373461),(50,125354795368545),(52,896320791733747847),(59,139654822838461),(68,178283314408939000453610389508),(78,136894969708616),(79,262473816915562202594929877017),(81,900812294652559497),(82,9150490364358582894632),(84,117658213949526),(88,923325895078477957),(91,572024229194072095),(93,7822090597270244720668),(95,1121499673590276148),(100,64685353340880398324260889),(102,1144051208844984416),(103,3726571094802541256709),(104,7859258839083149697076),(105,467994533489602041545992814728),(109,5050877129012297882201357136756761),(115,1017926779175133331),(116,17614360242809067532637432951517421589),(117,1121513417418014774),(118,69822679785494),(120,116558702215229),(121,963817602948702233),(122,75264044950195159594098772),(123,7748474768760792842387),(125,38387305932914798394515481),(129,262463237855234218180017823750),(131,69825297104949),(135,3732342222063664866699353446924309),(137,15717068780757343856017412),(138,1121521665835827272),(139,169328482099220),(140,1153034218039017645),(141,84122639949876),(142,86321663205428),(144,117107988783156),(145,1013422626637553797),(146,86321931657268),(148,84122639835188),(149,117108257234996),(150,86321663090740),(152,31133049917338539434254367),(153,117107988668468),(164,3099300731501848789016),(167,1130507421997170850),(171,1022627332297918447693813170216),(172,21475319839),(174,1121512867729973332),(178,1121513417417867288),(179,572013231460491305),(180,85772108210200),(183,1121520013548257320),(188,26296350424617603236569108),(190,29319919473868718924267537),(196,123159665344598),(197,1121514515990323240),(200,1261048030455603207),(202,26296350433634148675690504),(204,2048756128993477216217928327995414),(206,117108525670452),(207,695754342413069678347645526036),(209,38387195225429859092643900),(210,103915459944500),(211,6346400623618061074485),(213,983009018693486863787871059973),(214,1585320400987480137),(216,17614360272525976000171867548571303944),(218,123159664312405),(219,12013690932),(221,1144051206898827360),(228,175930383761439),(229,761166616981053492),(230,3959873558),(231,74957311917710536981536821),(232,1144051208844984392),(235,270238519308501009),(236,15369609379),(239,24741763153925),(245,1121500773102043188),(246,136345280520215),(247,10773348927599370633253),(248,10773348923201055662084),(249,732948758531360015135107252228),(250,95119098552372),(253,92919806599220),(254,125905424130100),(256,95118829854772),(257,125905692565556),(259,125905155432500),(260,774711505958502453),(261,136901614051380),(262,1026915284316102788),(263,53175367076025051668119190957935992852),(264,1648386740300013614),(271,2951807851951399550984),(274,846777896962129972),(275,767554863178799545422083964932),(276,572004987136368665),(283,1031441426146426932),(285,314468809722822690777894035481),(286,819750800968704134),(287,4685936918815998140441),(288,1035923583082487942),(289,1035927981732978822),(293,828760198978109492),(294,127008962355252),(298,1771072098453726347272),(299,10367534088020646502422),(303,1148554259522642124),(304,828757449729155124),(312,846777896961998900),(313,2150158271677774314972788484948017),(314,105016045478050),(316,117110337724468),(317,136901614297140),(318,4685968447312595968073),(321,846774597487591476),(322,3969679664935280474793129573946818689151483950),(323,15384967400829514850329),(324,102266259734690),(329,846777896022474804),(331,7859159753297231028276),(332,963840145755914293),(339,15906668685),(342,101717107744820),(345,12282388532),(347,262469585601352524755626270751),(348,126941269622481847775969294),(349,77078282337941328869294242),(350,9445881510652964102334),(351,62871743399174749788635270),(352,12550823988),(355,140753327480999),(356,3726625148993387438100),(357,103916399468596),(360,25692699261630871540932613),(365,127008962699471),(368,1819512527802261548),(379,1116994423688986677),(380,103916332482613),(381,846777897297674292),(384,1121499673590530100),(385,32644723813294625893433412),(387,140204443902004),(390,851275997957562420),(393,255046176679849920946541740040),(394,628943060570866151695617171481),(395,3209981193195327004680),(396,9372067502856165826584),(397,572024230267830320),(398,1121496923536261172),(399,140754199961652),(400,828760199582089268),(401,7047484996355489955892),(402,9371774752391269875764),(403,77075810226505035684167732),(405,828762948495392820),(407,117661972045910),(410,1022420481855488052),(412,1022418281489924148),(413,968391031027638324),(417,140204444147764),(418,9371806272641328963731),(419,8191322751510859112615),(426,64382089098034530724585524),(427,959348643239198748),(428,1121500773101920308),(431,140204444147865),(432,7859141735599247138868),(433,12685008949),(434,69218862436284605572087861),(436,828762947757178932),(437,1116994424628510761),(438,9187437916044307701812),(439,31133566376633007601950745),(440,1031424930250530868),(441,123622995624126564679229460),(443,824250001542791220),(444,31133049917338539434254358),(445,8264825944947502260245),(446,255046176679795866753950859272),(447,860284847150874779),(448,1121512867729408024),(449,105015844151461),(450,1031427681043161140),(453,269902968640612919904559448092),(454,55617007907890002828402740),(457,1441321209106374676),(460,1387141674538803220),(464,846777895552704564),(465,77078171616918100075774004),(466,1031441425005322292),(467,4685791280266009529418188837019673),(469,959370087072161844),(471,1008876141962518583),(474,828762946817654836),(481,15385156547615750807578),(482,38387896273771052065546287),(483,69824827285535),(484,14093884489946221633567),(485,279249567927812104),(488,125909249400884),(489,8449568153646620778548),(491,828762947891413044),(498,80273342496835),(500,959367336950964276),(501,1540300898059345987),(502,824242854515867700),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,262463237929012188375112933380),(509,12101519029247312207942),(515,8449568155846046941236),(516,56494218272293882079840806851290644484),(517,11953940565911115702276),(518,71335072902910316207382673),(520,833265997897203765),(524,42207329829252494783949329101409534004),(525,954875284611965060),(526,1026932878649892996),(527,1026937276696404100),(528,1026937276964839556),(536,14227914836),(538,47832447229983),(539,1144050657008476245),(540,127008761307337),(541,117659958190103),(542,69826370846768),(544,117658213859389),(546,1040457421494190213),(548,14906410433264178602025),(549,1035941177416278150),(551,100061396803607),(552,63473212927221702562273282429651763230),(553,226507583488060),(555,12101951365465422479368),(557,3657493733317138947983921969512596041415991314),(558,215423632314687558549367865361),(560,1153047412446986404),(561,262474421489161483201370275844),(562,1148542163887808564),(565,68916667879307815548166169),(567,15053020595190753755202),(569,923326993851793540),(570,842263300809064500),(571,8449491592452016078900),(572,932334193106534532),(573,224857241919534),(574,4685968444013389733913),(575,986377388634980484),(576,10331293683938851233812),(580,1148541614735728785),(581,1878060422268362772),(584,140753461944496),(587,1720444883154165807),(594,9372062933833113575444),(595,1261038134314082312),(597,139648446742625),(598,1072094461327004662373212823577),(599,7748194936497560645985243628929055),(600,59379198369812),(601,1022632168001088806074351689766),(602,255046177048793809618980880415),(609,279256163923689480),(610,262470492148165809933201719312),(611,77077359874610465344946338),(616,7563957791726800871560),(622,10920936384940078211079),(623,38387490413869084560605245),(624,10920963413135516311560),(626,1148541614937055377),(628,62871559093888341176107143),(630,1017933926738911410),(632,16644833492),(633,15385039467770274095140),(638,279253417023741974),(647,14021164873360542703660),(648,4685968447310246895654),(651,122608969900183),(673,3800421130838347137049),(677,572017632728244262),(678,4686022494356817502249),(680,2555838656236790269291253364604936),(681,3468379729263627280404),(682,1153052361793077452),(683,14362550358),(684,69826236555312),(685,1148539965468287123),(686,41210733346007243077729047507654197301),(693,125907236134964),(700,1117009815576256564),(716,2150173131189928875084353894891550),(717,2555846082366163931527589801771038),(718,74956979876306763641159705),(724,77380661420844620061180066),(732,3657466507238176405808966495660835705779855381),(738,15436906723),(741,175925014814737),(748,139652272169086),(757,14130701413051953504329),(760,465523892287816603229916375061740881362950),(769,2693494877130267500564),(774,175930383654953),(775,572008835561480217),(776,4685689184548448026632),(777,11363649245956354228265),(782,1639370194458083372),(792,4685896376522069377071),(793,1648378493358686254),(794,12101501009351378804744),(801,9371981930071911170222),(810,108210962383546307593183300),(837,12685009052),(838,29319661219451688064376857),(839,140754199961769),(843,139654822838458),(850,968375087236694163),(852,247718872306884616),(854,141304090280127),(868,1751936540138848260),(870,1769950938648330244),(871,100066027905078),(873,129659803073003585993244677),(874,1823994134176776196),(876,1842008532686258180),(877,9408879910273146044591),(879,89464237222577360865640473),(881,1126024165952250003),(883,3547445),(884,436896997912944662),(885,51177306242105847302383458256748167174),(886,812186592452325402544458235908),(888,3318029),(889,140203035205839),(892,3481873),(898,2629943),(899,262470492037476332793191841836),(902,572004987136565279),(904,3514649),(905,3547417),(906,3186971),(910,3350811),(911,3383583),(912,1076461478293684399),(913,3514655),(914,3547423),(916,3252517),(918,3350821),(920,3252519),(922,3350823),(926,1771072099553237975048),(928,3547433),(929,1148548762098712766),(931,124829855588569268135583817),(932,126941712344346214680379418),(933,1819512527466643500),(934,1842030525603495980),(936,14499618272979467206722),(937,32038674262801896899411984),(940,3350833),(946,25692699239116721896062996),(947,10920927384338228887560),(949,69952773394358380187960934883754450966),(952,3547447),(954,14942340130748496445506),(957,572024230267813943),(958,4685936895723636596744),(964,3547457),(965,3468379729264097042452),(968,12618036865012607426579),(973,56830176156968597781785874137180528665),(976,31133418915280303409061913),(977,3481929),(978,3514697),(980,80273342496875),(981,175925887459383),(982,14610298737421724516418),(983,1026900988382969956),(984,900800198816596040),(985,954843394345042004),(986,1143994578694602878),(987,115759333165021759170863128),(988,572010484828921881),(990,255041945365640247503338283028),(996,572017632124321840),(998,188574767759422),(1000,14647097636781151133702),(1002,12618036865013211799574),(1003,963850593599782998),(1006,1265619802891370516),(1008,3514721),(1009,819735405523927094),(1011,1035908187637710950),(1013,3416421),(1014,2576128492271751832382222111154184),(1015,3481957),(1018,31133049971391631775154196),(1020,3449191),(1021,3481959),(1029,684627416702812184),(1030,58492522448082074931991714695018258463),(1032,1008886589873487968),(1034,3726625148993387438105),(1035,657604719426961424),(1037,51177427936563469212387987540404125700),(1038,125909249663177),(1039,51177427936563469212387987541813526534),(1040,136354073264332),(1043,1116993323170717828),(1045,58830650515497),(1048,572004986935361567),(1049,1396163716932059167),(1057,5054844777042687893574),(1060,29319956335830019684352008),(1071,548888),(1077,24741763383304),(1085,12544240880419607224340),(1089,13134536697925339783204),(1090,572004986935042073),(1092,139653010145365),(1111,80273342496798),(1119,3210003715043230998553),(1122,77075920911479125554020514),(1126,12544240881519320178708),(1128,1445703312832929799),(1129,1153052361860325581),(1130,26297272838395678129823769),(1131,9408969982263881269300),(1132,1837528577726857282),(1134,3800358072196891090951),(1136,7564052382712339865754),(1138,13134545706772720951337),(1140,8412152194057900466201),(1141,34088551882774),(1143,954843394345042017),(1144,900803498021822473),(1145,115465033918161135642271766),(1147,77075810226508334890238102),(1150,31133566403653505653219348),(1166,1153061707440578720),(1167,9408852910117939150934),(1171,140751448416367),(1174,38386973832962032418611222),(1178,1148554259388358860),(1179,1491011),(1188,15237474523479968129046),(1192,28412966823205623187103769),(1194,9371972920119111884869),(1198,1396163716932083743),(1200,69288037731720674820661510648021286918),(1202,1265563178176782358),(1203,169328750534692),(1204,14094753694022032130095),(1205,109963377180735),(1207,136349240836228),(1209,382836208453279769),(1216,1396149973305188390),(1224,14093884496543895789647),(1231,126034243319974085320417305),(1237,12618144960200965808201),(1242,32947139744644019507281964),(1246,262463237744567271133242507268),(1250,122406174390860263425384454),(1252,1333121018059104264),(1254,175925887426591),(1255,12618036868861838114889),(1256,12618036870511105556559),(1257,2892057),(1261,210015244501054),(1263,1540282755446382614),(1264,1720444882952806462),(1265,3468379737509561810964),(1266,3468379737509561810952),(1267,3579060201952221798408),(1268,12618009843414641926169),(1269,31133566345106709893292054),(1271,3383639),(1272,2810185),(1273,3383607),(1274,255041945365640239257001074710),(1275,3579091736498683846664),(1276,3416445),(1278,62870636653085369849487502),(1279,130857387319462),(1280,1261055728110739476),(1281,8043501078399339872396),(1282,2576128491667288976621953020477446),(1283,423386197285609491),(1285,12655038443398636167190),(1286,1540282755446104086),(1288,11437373172956055117855),(1289,3468379745755899019284),(1290,3383679),(1291,314470019017586194080850157604),(1292,12617964806318856790047),(1295,31133049917337438513209366),(1296,1612349146651205702),(1297,15237402456538739040278),(1299,10268344392),(1300,5637734424),(1301,10268442696),(1302,1121496369216421942),(1303,6443040792),(1305,67076987658281),(1307,2892119),(1308,572024229395562527),(1309,210562987049040),(1310,101715093651496),(1311,31133049917346786107006998),(1312,32040076377500329146073104),(1313,3416405),(1314,2892097),(1317,38387896273771049448300582),(1318,2924825),(1322,1148544913673683120),(1325,1387141674270367780),(1330,1116976830227316788),(1331,77078245372370848803291298),(1335,140212620182001502745039476981979731525657),(1336,2951807853050911178760),(1337,21476401329),(1338,12654930343813439741990),(1340,3416373),(1341,4685864854622742945817),(1342,2213848007114865426452),(1345,4685864854624353722423),(1346,30528992889958886600376340),(1348,1148522920622260386),(1350,9408879933364500881543),(1351,270245118056202276),(1353,954832945830068284),(1354,38387195256953955764576297),(1355,3383655),(1356,2941285),(1357,1720444883154198590),(1359,15384967400829514850324),(1360,29319919473868719998050326),(1361,1153052361793077445),(1365,57729159694451596352421896),(1368,196271013724220),(1369,109961632555080),(1371,208915397443637),(1372,572016532612694076),(1374,1121498015665127448),(1375,85772108308504),(1376,1396185707164614694),(1377,27649359932),(1379,123151745278007),(1380,210015244501047),(1381,1477234009259450376),(1382,116553870204983),(1383,1031448573777617060),(1384,855785096552300691),(1385,274854729019115366590001463342),(1386,3449175),(1387,1144050650633093145),(1388,1724930340168548422),(1389,175930383663135),(1391,262473514794756239832910438404),(1392,3449161),(1393,999917329072046230),(1395,14130777965446639697951),(1396,99139185689483229163495449),(1397,83568722632727),(1399,1008923978503880729),(1400,279256163923705876),(1402,3449129),(1404,1261037034399662085),(1405,6308091860250353609142682482032660),(1406,1153045214564425873),(1407,13825794191),(1410,819708464871432246),(1411,262463237633895815541051154436),(1412,116558433886232),(1413,3514711),(1414,2810167),(1417,3579091736498750930966),(1418,486422848643457046),(1419,4685909874126006566943),(1420,139652204839009),(1421,31133418915284153847300127),(1422,1387155418165714969),(1424,1540282755446382662),(1425,1787965337157812228),(1426,279256165802983444),(1428,9445804942310728138925),(1430,140753461969069),(1432,210564999929897),(1433,3468379737511575330847),(1434,1148555905367113890),(1435,67077457559612),(1436,1144051204818452577),(1439,2287643984011888607252),(1442,860288146155643045),(1444,175925887311889),(1447,900767759061950487),(1448,1153052361792815276),(1450,1261030437330010129),(1451,26297272838396777641328665),(1452,279256165937102870),(1453,12101392913613734617113),(1454,28412966764657727445843988),(1456,130855843790957),(1457,1008876141962518581),(1458,8412616117598292582454),(1459,1720444883154165815),(1460,3579060207452397428767),(1467,1783483730447679532),(1469,15089828501747556081668),(1470,1544782504635187231),(1471,119688342092277903713206338),(1472,1396163716931960863),(1477,1860056471401062438),(1481,279245718563242001),(1484,93695551328666361425813529),(1486,4685720713594532995080),(1487,2287643984011888607240),(1488,250090185208498719256916205588),(1489,10920801280799883444249),(1490,11437553313091718209561),(1491,279245718563225617),(1492,1153035866635477154),(1493,3481897),(1495,1265559329550417942),(1496,3210116313280386637844),(1498,279253416688271382),(1500,428359293447726618612752400430),(1501,116558702321748),(1503,101717107875892),(1504,3449113),(1505,2629913),(1506,15237506057473788264470),(1507,279249566853939220),(1508,1396146123605008409),(1510,26297162171439285639913479),(1512,255046176163273530137538510873),(1513,30528070408622419048865812),(1514,8264713354956952453145),(1515,4685864846374794895368),(1518,17047216301),(1522,1031448573777313925),(1523,102266460979345),(1524,270242367599198216),(1525,2693494877130267500566),(1526,117657945956485),(1527,1603336999258398793),(1529,1117010917370028164),(1530,900799093062967305),(1534,32644723813290777401393160),(1535,314470321470415540720478142508),(1537,7379269634470756024345),(1538,1261030437329993745),(1541,1071983720074371111),(1542,210019539738718),(1543,828762948695810071),(1546,1540347084392816662),(1547,69826236555295),(1550,1035945576267300947),(1551,1153047412447191216),(1555,1153052361591693488),(1557,255041945254959779763485745174),(1558,13208364209365737611302),(1560,69824827326495),(1561,123159530635288),(1562,30528513261094473681895444),(1563,60150848751903525773131908),(1564,7139670653093635932187386523795500),(1566,572008833883799600),(1568,8301827554674377588872),(1569,13208332683068834390054),(1570,4686022481711024300057),(1571,572004986935042070),(1576,210015244632126),(1578,210015244443679),(1579,9445881505702342918306),(1580,126454307012669),(1581,109961632350269),(1582,93701196901639459355156502),(1583,69824827228191),(1584,1130533264211607716),(1585,1720444882482872351),(1587,32039670517597262464794668),(1589,136343133036567),(1590,6493974569610130817105),(1591,693271812246254257468029861894),(1592,1540282755445891091),(1593,77380661308241984993198242),(1594,2150190453584401461496005454520324),(1597,10404368998033204142103),(1598,262468980880201814504038776836),(1600,1022615853111144877463259627542),(1601,262470492295739760873408970758),(1603,572024229194088508),(1604,1261054626988498963),(1606,1396149973036507155),(1607,855785096552194183),(1608,71938096854073946101915783),(1609,532378595771699729860166623240),(1610,16643514423),(1611,16644038719),(1612,207993875794555023565875363844),(1614,139652338819167),(1615,841883854657747412419073966085),(1616,99135643833552435346219033),(1618,136903626752030),(1619,119996218156275477900419097),(1620,1261048030589820950),(1621,3137817),(1622,1860056471401062422),(1623,13023973324872827199510),(1625,16644276285),(1626,1720444884831576111),(1627,63473212927221098099327446318045315116),(1629,1333088032240345093),(1632,8458014894000928654900112006651910),(1633,10551758312384208519190),(1634,16644276321),(1635,3948067158065498464297),(1637,11252991316006586122306),(1638,1396146124343336982),(1639,14228357217),(1640,215421516141055859897210675204),(1641,176473294143496),(1642,108202661326193491427246103),(1643,1612345298225864751),(1645,1396146124410314777),(1646,13209454080476299665487),(1648,1860056472475123774),(1649,127008962617545),(1650,13134568225872584286281),(1651,210015244607582),(1654,1878057676241018957),(1655,1153045214564819104),(1656,1022627332297918447693611843624),(1657,118211795779732),(1661,21475876923),(1663,4685909891718528237593),(1664,8523427206229543993549),(1665,108312969494662),(1667,14647043593583743614985),(1668,2576128489249363536905600749707295),(1669,1116922946707988488),(1672,1771072098453726330888),(1673,140203236311206),(1674,14094897809208564785231),(1676,1603340297994674249),(1679,269902968788186869195566759980),(1681,8449626716386238996613),(1682,1819512527466668073),(1684,4685968442364122513478),(1686,3800308532600855928854),(1687,262472608100391523362531557420),(1689,196264503443464),(1690,9408879935014238273736),(1692,176481749901320),(1694,125358553464929),(1695,116560447152182),(1697,1540281106178498585),(1698,138004683088038),(1700,2941239),(1701,1819524075560099884),(1702,122408425186410819356295234),(1703,210015244632158),(1704,7895593803354762059784),(1705,906280312266797301755026128942),(1707,1396172513025081391),(1708,421967749342211455522458759613479662010372),(1709,3456759802610970293228846808983953707041439748),(1711,136345280765975),(1714,21475205137),(1715,1585320400450560031),(1716,21103644603738430964414112925221240876),(1719,1585320401457192977),(1720,2576128491667288936085707345477676),(1723,9150157065546067288072),(1724,1121497474499854390),(1726,120410819035284),(1727,124808865546388),(1729,1585320400987488287),(1730,129757876101284),(1731,17114800312),(1736,17614238573113873849913672600012554271),(1737,1544791303614152742),(1738,633902377326298265033976938658),(1739,31133566480230643780583444),(1740,1153051262080065712),(1741,1603340847884836900),(1749,1153061706299728048),(1750,175925551824927),(1754,1261055726500126728),(1755,1148544913740783817),(1757,1153061709118496990),(1758,21475344437),(1760,1153061707440578750),(1761,1603336997177827369),(1763,32039670517597260249997318),(1764,14499438108649850052614),(1765,3210102802479491235860),(1766,36875853429412795251048468),(1767,193520556818509),(1768,279256165937201174),(1769,51509349614293674749765282574907785220),(1771,175926021529617),(1773,1445725305884565583),(1775,170978085101599),(1777,3468235600881009205267),(1778,1711543788449021997),(1781,210022761750655),(1783,1396185707164614678),(1785,421967749342159458715783104809592705564676),(1787,1261048029516054545),(1789,38387195238940657974698025),(1790,7748194942240954539450896461873196),(1796,126035018141776923609833493),(1797,8449626715836416032917),(1798,4685968444013859700798),(1799,15033081923),(1800,1333105624627838993),(1801,1031442526463230085),(1804,140204444491960),(1805,175926021431317),(1806,1860039978256883743),(1807,262474118076966323544475885574),(1809,8080498149338322731155),(1811,16644833365),(1813,812149117670648948683478433833),(1814,136353736736792),(1815,136903492550680),(1816,14294892568),(1819,7261914757906635710466344683380773),(1823,886453927976544622506294968326),(1826,184667377609375761),(1827,981897982155882520),(1828,792313664997628419433094840351),(1829,15237433991081979469849),(1833,136894969708568),(1834,1116979029519540358),(1837,28412966877251568299925529),(1841,1031441426750709908),(1842,1148544913673625776),(1843,8781690611767021191318),(1846,1265581320789745743),(1847,140203236565127),(1854,119687567288493311217205314),(1856,2150158270771006149771421596925961),(1858,77078245444448234050519202),(1859,270246217567690774),(1861,391842307055493139),(1862,11437373172956055117849),(1863,10920927384338698674184),(1864,130857387704455),(1865,14647106643980540108804),(1867,31133049957879182753316895),(1871,9408965508355027689662),(1872,11363505130768278126597),(1873,13209409044479287631951),(1875,56829324605287432133439569433671221335),(1879,10330568516986596392967),(1883,11363464594523139940357),(1888,14647012049144898576388),(1892,1261055727171215367),(1895,262470492037476332793393266734),(1896,32039854985043497655443502),(1897,208915397386285),(1898,1035941177416278183),(1899,1387199398966370354),(1900,6004321182253595136336352428212229),(1901,14906410433264178659372),(1902,25502253115),(1903,119998505593084561550729220),(1904,25502244917),(1909,1387164214124453908),(1911,262470492369558262365773406226),(1912,140203236532443),(1914,227056332455986),(1916,1387137825308483604),(1918,140203236565190),(1919,1783483732259881026),(1920,1783483730783207455),(1922,16644276309),(1924,1153061709118496958),(1925,15503483006),(1926,140203236565158),(1927,12101455965657785245703),(1928,13208364209364596613161),(1931,1035947774888738918),(1933,8707800064226497896593),(1934,936861435589664908),(1937,125907236135076),(1938,1387137825644060713),(1939,123155772080213),(1942,886453927976544622506294968343),(1943,1441185969645920293),(1945,1819512527668027438),(1948,12617964804669790478343),(1949,1121519464866627680),(1950,1603338098971279396),(1952,936861435589664925),(1955,1261055726500126740),(1957,8264848494286016135264),(1959,3468379728164115685401),(1961,101166009729078),(1965,1860056470931103766),(1971,756674562762661928),(1973,15089819494548301324294),(1974,8701416189552167964401422949335060),(1975,2150150845246464422302466978275349),(1978,6896281734222595728917461140414470),(1979,71335072920924164893999236),(1980,4685896366076104794132),(1982,127008761045158),(1984,1116978479696093205),(1986,1261048029516038161),(1987,136345952182359),(1988,59485103001838242485684987619474292740),(1989,136347965448279),(1990,1130507972356915350),(1991,15033081886),(1992,1121521663889883236),(1994,109961632456776),(1997,10957820880733260390441),(1998,2150158272886700134584116373004294),(2001,6161491774034134876168),(2002,123155503554584),(2003,1121497472486588440),(2004,210015244501039),(2005,8486074287140001980471),(2006,9150157084788662091801),(2007,11843233081519421972505),(2009,1022421581367271574),(2011,2213857015963387609108),(2012,1121513418626170952),(2015,92367500075048),(2016,6247244631740855176926266120110086),(2020,1040457422299799716),(2021,1031444175731146949),(2022,17614360247766570382601559963886411801),(2027,423386198627786759),(2030,1540300897656692758),(2031,25388475337673277540712452),(2032,279245719435616264),(2036,1117002668414541833),(2038,28412966764657727714304022),(2040,3854113441943198152676959230550089),(2041,15385039468870591127572),(2042,2213847999418284015624),(2043,238710573406298120),(2047,10330568534579856269337),(2048,84633957858852359148658713),(2049,108202661339699891323461673),(2050,13134536697924534214661),(2051,3210003715043230949396),(2055,3800421132487614603289),(2057,8486511133003174191143),(2058,3726481016211514793992),(2059,8486511133005321936967),(2060,12618036865012607639574),(2061,4685864838128457687048),(2063,262470492037476332793191866409),(2065,1333156204310241297),(2070,1261037035473543173),(2072,1010191112170163810792387452994),(2074,15089733919008555704326),(2078,235859270705246),(2079,15238046488879988138039),(2080,125908377215139),(2081,99135717629532080812924953),(2083,487301465229079083184048181301482392436740),(2085,12618036868861837647879),(2086,8781690634858846077128),(2087,554635524795084800213154865177),(2088,3800452665380647936007),(2092,229256362557493),(2093,876630),(2097,69826169782325),(2098,208923115077685),(2099,262466865185996300688509943812),(2101,954816453692547156),(2104,2150158270771006118226982751887364),(2105,16778936483),(2107,89464237222577361268318233),(2109,1148544913740849359),(2110,463918594066161671),(2112,15053020599039849775170),(2114,968374535534575763),(2117,69825498357791),(2119,1121512867796861012),(2121,963853893275656326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc73185791359 0x14cc29684cd0992 0x13a45448ad6860b 0x398c26c84eb12de) (w 0x28a42b6889f033a 0x14b44d684f5089a 0x14744d083050566 0x15ac11b82070a66)) (q (w 0x167211bd041081e 0x8dc4a58a2912da 0x14b44d6851d1342 0x8de22684f50a66) (w 0x84c10d8f0d137d 0x119e7c389a0860b 0x14b429989ad0a3a 0x35fc40e8036899b))) (q (q (w 0x2d7201bc40f1cc6 0x13a607c84d983da 0x346918bed0ab9 0xdc40e843906ca) (w 0x13342748e631afe 0x268429a840f2082 0xe5c2998a290a3a 0xd9622684f5046e)) (q (w 0x2c8c2d885691cf9 0x1d8c03880790fc2 0xdc07c83111fea 0x12dc26a84c910ae) (w 0x3a2c1cb89c312da 0x26b427a844d1452 0x147429989a10a5a 0x27bc60a4037846e)))) (q (q (q (w 0x1bc3ad8e6308d2 0x3edc0ca8a5b01f2 0x2684207894b028e 0xe5c2998a290a3a) (w 0xdc22684f5046e 0x1e60ed803786ca 0x5c4237802516f5 0x67c3e389d10362)) (q (w 0x122c258855f0ad2 0x11345148037072e 0x26b44e1896d09ea 0x8dc28e89a10a5a) (w 0x18542998fc9137e 0x2b3c6bf80f90bca 0x40d201bc40f00f2 0x1e6a03cc3731d92))) (q (q (w 0x2eac26e41959a86 0x8de03c86d90e1e 0x28544f7858111e5 0xdce01e891886cb) (w 0x2e605c84bb0195 0xa0a065c6c31b81 0xa0a100c1a50402 0x54c27e440f8406)) (q (w 0x14bc4874439876e 0x243a258c919007a 0x5ba0c5c5250316 0x243448784db139e) (w 0x2b5448c818b007a 0x276a0b7c4b11216 0x5be0b788371f7e 0xdcc48785251231))))) (q (q (q (q (w 0x13260868f848317 0x240a266c53d1231 0x15c4443804b01b6 0x14e448484cd10c6) (w 0x62c48689190097 0x5bc48d8373121e 0x246206dc4b11216 0x36e06d89130006)) (q (w 0x11ba0b7c28d14b5 0x3922146c58f0b2e 0x12c486437384e6 0x246401e890f1216) (w 0x246a01ec4b10316 0x62c486803d1ece 0x11ec146403d81b6 0x36e80789748097))) (q (q (w 0x62e41080031e2d 0xa364bf8d191365 0x272c258c3c71181 0x13560a389e2899b) (w 0x11221e0c3c11421 0xf2274d02d0daa 0x359c6c84385870a 0x2147f044fd9872)) (q (w 0xbe61ba82f88a9f 0x4e609c81430d91 0x179c0a1c5670861 0x157626d8d0886eb) (w 0x3fd22b0c53912ed 0x13a22bcc10900f6 0x1e24389874109ba 0x163e0868a7c89bb)))) (q (q (q (w 0x9c2136c26d0079 0x7f401e459d8cf2 0x46c0db824a83fb 0xe1e16083868237) (w 0x26222cfc67504e1 0x23c01e45aba0d6 0x9a6134803c811f 0x124635b8a730921)) (q (w 0xc9e0af82ad064d 0x25da2d7c0031335 0x133c78e405780ae 0x14bc47d40b38166) (w 0x14e420d45b387de 0xfbc2d988fb03b2 0x76429c841e83b3 0x7661f785b311f6))) (q (q (w 0x7642d9c5671021 0x23ec28f85b58f66 0xfba2dbc3ef0fae 0x14cc47d45c1805e) (w 0x9e22e4c5b507de 0x233c3f588e504f6 0x1f9c821900f0f3e 0x1ebc1f783f70006)) (q (w 0x25bc2e085b70b6a 0x236a2e4c5c90f62 0xb9c40b80830a66 0x754681806f04ce) (w 0x172401e85b50b82 0x15422e6c3ef11f6 0x1a3c3d887e3028e 0xf9447f86bf0a66)))))) (q (q (q (q (q (w 0x16d42e085b70f5e 0xc3f385c9007a 0x17062e683ef11f6 0x1e8c40b87df1add) (w 0x10a4321845905ce 0x9fc1fb87b1083a 0xc3f385c9007a 0x1a7c2e683ef11f6)) (q (w 0x16dc0ec88110b02 0xfbc47d85b50a66 0x1944132427f8b82 0x1076467868f06ba) (w 0x22922dac8ef1021 0xfbc28f87d7086a 0x177c1f781d5083a 0x75668183f504fe))) (q (q (w 0x410c34190590f3d 0x147c27d87d720e6 0xc3f3802f07ee 0x340c1fa85df0c2a) (w 0x9fc1f790410f62 0x233a0eac1d5007a 0x1ed413c823f04f6 0x76440886bf03aa)) (q (w 0x1f5c00187e7005e 0xf220ec3ef0a3e 0xcc3f185430436 0x10a40178279063e) (w 0xc3f3851f0fae 0x9fc1f790410f62 0x204447781d5083a 0x1ed2017c96f03b2)))) (q (q (q (w 0x25cc45741d5847e 0x2ee1ab80ba83b3 0x247213fc5a1123d 0x11c468043578d86) (w 0x10763618c7287df 0xf12238c6051369 0x181c56943c58c5a 0x16de3028d1e89f7)) (q (w 0x27da2e0c3b91259 0xe5c24545c98afe 0x17362b38a408917 0x10622e7c68512d1) (w 0x3d4c47b441989ce 0x175e15985d38652 0x19d4190814f0b3d 0xd9e1b3803c829f))) (q (q (w 0x16fc67286991c11 0x1e8c71b803d0396 0x171c14687cb0ff6 0x1fac79e87f5089a) (w 0xff426d87d50f8e 0xa36171803c8397 0xf20fbc1f70079 0xd7401e41f583ea)) (q (w 0xb9e173803c85c7 0xf216ec2dd0079 0x26c01e425d84ba 0x25e04b803c8137) (w 0xf204ac0950079 0x24401e408d811a 0x7ee0fd803c8123 0xf21adc35b0079))))) (q (q (q (q (w 0x8ac01e435d977e 0x8b6116803c8457 0xf2117c22f0079 0x8cc01e4235846a) (w 0x7e60fc803c8467 0xf20ffc1ff0079 0x96401e40998132 0x96e12d803c84b3)) (q (w 0xf2118c2310079 0x99401e40338066 0x98e131803c84cb 0xf2135c26b0079) (w 0x91411e403d84ce 0x9061228240847b 0x822106c2450419 0x9140514209848a))) (q (q (w 0x99e12282e88147 0xbda050c2450141 0x91420842e9848a 0xbde303845a848b) (w 0x822208c1fd0bc1 0x116e2ee85e10546 0x16fc6218a991105 0x25bc12c86808b3f)) (q (w 0xfcc01780d084b3 0x341c0d845dd83a6 0x18ac28087ad01f2 0xe5c7458a170ad2) (w 0x1ec4214855f0bba 0x20443da85dd8a66 0x1f5c12c86c50d7e 0xbc3d483e50a3e)))) (q (q (q (w 0x11fc0c583f303b6 0x25bc0e9847308f2 0x1ed42ee87d684b3 0x1afc28f87e71c8e) (w 0x1ea41f280030a6e 0x11cc1f981db005e 0x20440e9847908fe 0x8f6161823c83a7)) (q (w 0xa5e15982ad052d 0x25bc29e85370b69 0x159c29288108587 0xfc42fc447392de) (w 0x1ed41fa86371e16 0x339434d899e87e3 0x147c3d944798fd6 0x16d64b7847388e6))) (q (q (w 0x25ba2eecd651db5 0x185c02745f58a5e 0xdf42e4846f18ea 0x8dc043855f10d6) (w 0xe5c0f285791d16 0x8de29987b0809f 0x13e22d87af009e 0xfd401787a907ca)) (q (w 0x17d440885b50fae 0xc3f382c31016 0x196c41190648bef 0x205c39a82e719e2) (w 0x12e4260862908de 0x16fc537827d096e 0x1a040e985e10f5e 0x1a1411f85810ad2))))))) (q (q (q (q (q (q (w 0x10a42af8d870f6a 0xf942fb85330f62 0x202c1fa802f0f52 0x1f9c2fa88110586) (w 0x74e2da87d70006 0x237437486d92101 0x42407e85330f62 0xbb40a390070abe)) (q (w 0x1ea41f282e30fc6 0x20441cb82c31016 0x1f5c00187e70bea 0x1f9c02781d30b6a) (w 0xbc3d483e50006 0x202c2da87d707ea 0x25bc2fa88110586 0x13c0ec87b2809f))) (q (q (w 0x1a020e9c2c31016 0x74c3f181d985c6 0x1ecc2b388110d8a 0x14e440841d3809e) (w 0x1ebc40a87b10ace 0x1ecc4b781d308b6 0x202c1fa802f009e 0x303c5e8404f8586)) (q (w 0xf9618f87e283a7 0xb0c405804f201e 0x1f9c29c87b10d8a 0x51c0e5445b8006) (w 0xc7c3d787e30b6b 0x14e43d8845b0822 0x202c1fa802f0d8a 0xc3f3804f0586)))) (q (q (q (w 0x361c0ea402f8b66 0xc3f3804f0066 0x8da0eac2c31016 0xb0c40581d5201e) (w 0xbc3d980030fce 0x754297881083ab 0xf940eac02f0f66 0x90412c4237809e)) (q (w 0x1dc1a582810602 0x11fc33e86ad0d2e 0x8dc35f827907e6 0x7543f182b304f6) (w 0x202c1fa802f0f66 0x13c4b780030586 0xbc23987d6805f 0x32d43a9402f92de))) (q (q (w 0x31020eaced300ef 0x9661738237838a 0x19b420442798156 0x1b8c118802e8503) (w 0xb0e1718fb306a2 0x80633a812d0401 0xf964e180031375 0xfce14682dd0511)) (q (w 0x139c20a812f0a01 0x64009802e87eb 0x104c2f24013803a 0x7b44f240198c3e) (w 0x16c06c401d8aee 0xec104405b81ba 0x187c2f184990542 0x10dc4c940d9899e))))) (q (q (q (q (w 0x2d3c43640dd9342 0x403f8ed88413 0xdba000c7311dbe 0x63c07b42a18772) (w 0x264048802e81ef 0xdbe31485a8831f 0x8d621f82350bfd 0x2f92204c2e704d9)) (q (w 0x27aa20ac5c303fe 0x7ec149443f828e 0xab419241298252 0x84c189898888b7) (w 0x56c17f834f0a6e 0x1bc04780971022 0xc4d3842906ce 0x9b412182688627))) (q (q (w 0x22dc62a8f3a8487 0x4d43ea8b0b1076 0x25e41b38003134e 0x11ce29b898909b6) (w 0x5fc22c83f708ed 0x3a5c109826900de 0x1dc43d1895d03fa 0x72c3e787cb134a)) (q (w 0x10a41b381531432 0x136c00189a712f2 0x6a223bc5371312 0x361c5ee834505f2) (w 0xd3c1a688970456 0x23c40882ff0ae2 0x11dc4a083b50306 0x26242398367116e)))) (q (q (q (w 0xeb456841838a6e 0xb3411883df1022 0xe5c0c1826d04d2 0x22dc23b8941076a) (w 0x3dd20c1c47306ce 0x158c0a585931906 0x290c79c87d5139e 0x60c3bf878113de)) (q (w 0x269c4d4895b076a 0x262426d89790006 0x25041b384730a6e 0x3c9a0c1c8b708ee) (w 0x5fc13482311e96 0x14dc4c483670306 0x60e45b84771282 0xd441a78b4504d5))) (q (q (w 0xd16115828885f3 0x23dc54482fd06a2 0xf7c0fc818287bf 0x262426d8831135e) (w 0x269c4bc84290a6e 0x22dc23b89410006 0x60e473836708e6 0x411a23fc72f1e59)) (q (w 0x365c3f48111152e 0x16fc0ed81f51106 0x16a6146826c8933 0x72c0a8814b0932) (w 0xf7c0c189a50626 0x11dc4a08831135e 0xd9c473895b116e 0xc4d389790852)))))) (q (q (q (q (q (w 0x11cc29b898909b6 0x11dc54b847e8307 0x43c3f480550d9a 0x365c441859f0202) (w 0x7fc4d285bf0396 0xd9c4ad81db03f6 0xc4d389790852 0x11cc29b898909b6)) (q (w 0x1560c180970042 0x20c44d785a907bd 0xc4d3842911ce 0x25e41b388b709b6) (w 0x25c23985371312 0x15412180550306 0xc0c1800d012e 0x3bfa02ac53f06ce))) (q (q (w 0x1fec5908f110952 0x37cc170876d14ea 0xbb410d81171e4a 0x2c841088f10821f) (w 0x27cc4f78a971aae 0x1b5408782ed0eb6 0x2f34749814d1012 0x256c17682d106f2)) (q (w 0xc4d384291352 0x14dc4c4830709b6 0x1a7c02a853f12f2 0x8746c98f3880ab) (w 0xd7c4a0410f8852 0x20c445b405580aa 0x10a429b898909b6 0xc4d3853f12f2)))) (q (q (q (w 0xda202ac055135e 0x1544d6411783fa 0x60e119826a80ab 0x2602108c3910731) (w 0xb461698d2505c2 0x9a2183c48d08e1 0x8c404882f985f2 0xd2c13a82648627)) (q (w 0xef43168c5086bf 0x1c07e881a86cf 0xda63c88d06800f 0x37341788c751f11) (w 0x366c30c85630d32 0x1d6c3b08a970fde 0x2a141888403080a 0xde626d85bf03ca))) (q (q (w 0x5142198baf1d5d 0x18640f485d08723 0x7a61cf86191562 0xe662258ae30a91) (w 0x9b211ac6370469 0x8b402f828903ea 0x8b60fa826480bf 0x33921cfc22f1ef9)) (q (w 0xa3433044038fd6 0x2cb415d44058c42 0x112e31b8a550577 0x1894102841718c1) (w 0x105e2658daa840b 0x1202fc05f04c9 0x132c00940058782 0x133c311865c8783))))) (q (q (q (q (w 0x19c420980d888e3 0x104e3108d8481b3 0x13e0478097009d 0xa7614e82a304d9) (w 0xf5a239c2ff009d 0x58e1ae823102c6 0xba23bc055132d 0xb7402f826d012e)) (q (w 0x46c092838d08ea 0x143a08dc1fd147a 0x7c60f8872d100a 0x118420bc4170025) (w 0xba23fc6c303fa 0x4600d8011002e 0x3dda00bc0ab18d9 0x7d42d4401b8c42))) (q (q (w 0xd2413a82628157 0x123623b88728693 0xf3402783f30305 0xd6c733834b02b6) (w 0x60e31b823313fe 0x112c83d84cf0025 0x1b0c2d08dbb0ce2 0xb0412544999de2)) (q (w 0x7f41cf8e0b0512 0x12a600885c3049a 0x9aa287c2c10449 0xfc22a4c2dd045e) (w 0xe7c6db828901ce 0x9340fe8ce3088a 0x39e11a869f0b86 0x11fc073825d0951)))) (q (q (q (w 0x39e77880111e1a 0xf3454483f30459 0xacc1ae82330696 0x8d63e8881a845b) (w 0xafa12ec4650511 0x69420742bf8142 0xcd619a8e0a87e3 0x13f2207c2c109d9)) (q (w 0x1c9c0f944458ad2 0x4e665d813902da 0x7ce1dd82351e01 0xaec7324235843a) (w 0x134c36186371e12 0x3c34737823c8577 0x1ae43488012847b 0x11962d086c30196))) (q (q (w 0x13f2254c6211b31 0x33bc20b44ed8762 0xb9436181c50912 0x3bc44698012882f) (w 0x1c1a27ec6370d86 0x19c28c45a98936 0x7f401e45b39daa 0x1464033805d0ba3)) (q (w 0x7fc02240678886 0x934117825c808b 0x9760088f0d0b86 0x18f417e8ed506a5) (w 0x110e0088e8514ce 0x110c7c6822b1669 0x4424c44438022 0x14667e58cf28933)))))))) (q (q (q (q (q (q (q (w 0x6322f1c2331a25 0x3960df81bd01ca 0x6f65ff83c90e0d 0xd4414582fd0689) (w 0xc45d4345869a 0x17d60188ade8793 0x1c4453c8787041d 0x1c94072420f8e16)) (q (w 0x6f43e4883d055e 0x3832072c26f0c5a 0x6f62c284b90c56 0x2a7c1888eeb0be9) (w 0x345466e426f94f2 0xabe3f287ff107a 0x290c50a89e110f5 0x3fa42608c928beb))) (q (q (w 0x38c22fbc98310ae 0x3a1a2fcc9930a06 0xbb446085fd827e 0x159c2fc83971296) (w 0x3d0481e87868bff 0x441d68a891b7a 0x1abc35986568c03 0x1ac43558aa28c0b)) (q (w 0xfe453e460b8dc6 0x29146de4617964a 0x2c8c3d68f011ace 0x33c145861701fa) (w 0x30417582fd0512 0x23411880d706a6 0x1814305802f008e 0x26dc2e285f705ce)))) (q (q (q (w 0x1464249848f092a 0xe5c4b689c319e6 0x169449a85771306 0x3a02046c0110b4e) (w 0x1c443f081771ace 0xc2c53e8763026e 0xbc118835305d6 0x3e427f811f0c02)) (q (w 0x24d428983f5011a 0xe5c4b689c30aee 0x2bc2046c8c11306 0x6ac760405980b2) (w 0x359c3d68059026e 0x1e0c3c38bc10fc2 0x2ee202cc3971b7a 0x2b8c1cc84430936))) (q (q (w 0xd1c32682628183 0x19f435c86bd067a 0x7a42d48820819f 0x145406786830d22) (w 0xe402185bf0182 0xfd467989b70b8a 0x270c006812f1c26 0x33e4df84e712da)) (q (w 0x1f9401e86e71dad 0xa2c14682eb09da 0x1ac221806100d2 0x33c5f98ae30182) (w 0x1641d683bb0762 0x270c2d688c1011a 0x157c2b4839712da 0x260c0b5889f1326))))) (q (q (q (q (w 0x17fc2b3856d0bf2 0x145c1a940619396 0x344c2fd89ff0e86 0xeb41db894b0466) (w 0x260c4b689c300b2 0x147403088c10c6e 0x157c2b489cb0bf2 0x2302030c5671326)) (q (w 0x1860308069a116 0x361a035c2ed0bf9 0x1ac459408d85c6 0x26541cb808d1a7e) (w 0x140c72985670a3e 0x352a060c56700c2 0x33e00883ad068a 0x184060908b1949))) (q (q (w 0x40b41fc40618ace 0x12e42c387131542 0xeec27687070fca 0x23da060c0590762) (w 0x2fac547813505d6 0x30414582d303ba 0xe5c02c83b71296 0x5ac174896d1386)) (q (w 0xfbc41040598022 0x77443540d785b6 0x16602c88c0823f 0x164034c0691395) (w 0x14742818e311306 0x47c06040599326 0x254c4ba88b3010e 0x157c02c851f131e)))) (q (q (q (w 0x14a403085670ad2 0x159c2b4855f00b2 0x157c02c8e5300c2 0x18428185670ad2) (w 0x23f43368c3480b3 0x14944c4406183ca 0xf2097c0590a3e 0x2f0c5a441ab83fe)) (q (w 0x72219ec4c905d3 0x25e404388b719a6 0x30121a2c37b072e 0x2a5407d42e985d2) (w 0x21cc294834481f7 0x19c4310836e868b 0x31d42f085e50bda 0x2a5c18583f70cd6))) (q (q (w 0x1c2c3848a79153e 0x5dc0ed81dd03c6 0x361c35f82451fea 0x21c4d28345135e) (w 0xe5c2948979102a 0xc4d3895b1352 0xd16008887306f6 0x1b620f8c3ff03e1)) (q (w 0x236453c8a9f1d42 0x165c3c0813d026e 0xefc7bc81c915e2 0x256c1cb88b7182e) (w 0x250209bc87306f6 0x26bc45b8973011a 0x4bc4398345026e 0x4be292852b00b2)))))) (q (q (q (q (q (w 0x4bc4d6851b1325 0x2f0c240413780b2 0x148c4c1434587c2 0xc4414a85b7133e) (w 0x7242cb878114f2 0x26b446084a5182e 0x21f4086896d00b2 0x15bc2b183970d3e)) (q (w 0x3c8a1a3c12f026e 0xa1c4db81db07ee 0x10741cb84791fea 0x12644df89731296) (w 0x215c7f484c90e16 0x43429184e51306 0x230400885a110fa 0x26b409b83471396))) (q (q (w 0x26b4293812f00b2 0x264a09bc12f00b2 0xdbe28d83478ae2 0x1644d68137113e) (w 0x13040be4059825e 0x4de2b3898c825f 0x5f647280871a65 0xdee25c8a3b1321)) (q (w 0x21ba1ccc5970e0d 0x54501416982d2 0xa260088288802b 0x2a22186c0110619) (w 0x441aa43ef8022 0xfd60088d9486ab 0x2ea21c6c0110719 0x4413a43f98022)))) (q (q (q (w 0xdfe008837e84eb 0x30da221c01118ad 0x4426344798022 0x124e0088be6891f) (w 0x53a20ec0110839 0x44193414f8022 0x46e008811a864f 0xd220c1c0110305)) (q (w 0x441f943498022 0x17e008805e87e7 0xd7a225c0110895 0x441ef435f8022) (w 0x125600888c487bf 0xaea116c0110459 0x31d412940118022 0x126e31f82888577))) (q (q (w 0x129609a8611116d 0x1b7a0aec15d1279 0xa3c3878c751756 0x34440bb8bd30802) (w 0x21c0f2817d1fea 0x22cc1cb85fc82fb 0x59c4a244b985da 0x131e29289ae82cf)) (q (w 0xe5c276cc311181 0x144e21a88c089ff 0x1ba4237903516b9 0x67c0b845159fae) (w 0x341c81a81b08a2f 0x157c2bf8e7d08de 0x119e02c84668a33 0x25222d2c3951fd9))))) (q (q (q (q (w 0x3d1c53e87090cda 0x1644d08141072e 0x27bc2cd89de8b4f 0x2c7446a875b085e) (w 0x274c6b7459b872e 0x27cc00245a99bee 0xd9424b84fa800b 0xd963848e6d142a)) (q (w 0x41dc2158f251c3d 0x259c2868a0d0ece 0x1c3c53c89ef1756 0x794043870b0e12) (w 0x1f40cf8af88857 0x11bc28a8b7b206a 0x16041bd8fd70ad2 0x14520cfc3970d0a))) (q (q (w 0x160c2af84978ad2 0x25b41cb88c10282 0x1644c189a11386 0x212227dc87d135a) (w 0x8cc6a245e1810e 0x26fc31b86c31b76 0x230461885a71396 0x227c08290071296)) (q (w 0x21f402c89831342 0x17b62bb839709f6 0xf8c46c82910e99 0x1e1c34e836719f6) (w 0x1c2438889f9142a 0xc2a2fbc6850e16 0x1c2453c89ef2032 0x115a2fcc1730e16)))) (q (q (q (w 0x18840fc85e5096e 0x10a42a889b7080a 0x2ca4689445792da 0x26fc11986371de2) (w 0x252c221828d08ae 0x1c3c4f987a312ba 0x5044c18db50e12 0x21f461889cb0d86)) (q (w 0x13ec02c89a1072e 0x115c57e8fe888af 0x230461889cb0d86 0x21f402c89a10bda) (w 0x115e2bb839709f6 0xe2e342838b0d39 0x26fa2f6cae918c1 0x287c4db81db0826))) (q (q (w 0x50404390151fee 0x29e4002894b0886 0x115c7ff87090e16 0x13ec36189c31306) (w 0x230461889cb0aee 0x1644d0839710fa 0x26fc20989b68bfb 0x3fd42d381db03ca)) (q (w 0x144a58443010e 0x3ffc384870b14f2 0x1b0c4e1898308ae 0x30c44e5857709f6) (w 0x26841cb887d1182 0x1a44410400580b2 0x26dc06586b901b2 0xb5c1ec8e8f075a))))))) (q (q (q (q (q (q (w 0x4344c984e510ae 0x1e1c2fe889f000a 0x1c3c38886c31756 0x23046188fff1396) (w 0x26842bb8457010e 0x13ec43e80591306 0x3f041834005872e 0x29e424587870726)) (q (w 0xe5c0bb870b0e22 0xc4414a81f081b3 0x27e42458a9f133e 0x252a0f8c39714f2) (w 0x27cc4df895d0bc6 0x272c38484230852 0x5046188db513ca 0x1644c189a11182))) (q (q (w 0xa56002839710fa 0x18ca183c3b31379 0x15d46a7904308da 0x186c50a8ae10816) (w 0x15643bf87831466 0x1f4c69284491a96 0x40d436a88070f26 0x43408480fd1b92)) (q (w 0x321c1de83b301b2 0x36634283971fae 0xe5c02c84ed1341 0x10ac77e89b68623) (w 0x27942118429137e 0x23040a08fff12a2 0x270c14a83111396 0x21f402c89831342)))) (q (q (q (w 0x3d3c4604295800a 0x1402c89a1113e 0x97c2dd400590fa 0x1b0c00281c509a2) (w 0x135c17383111396 0xa540378fe9010e 0x1643e898309f6 0xa5602c8f8b1341)) (q (w 0x142b8852d1325 0x1a4419f86b88623 0xa8c14e8821007a 0x10146cc81190de6) (w 0x1b0c22184d3051a 0x15b418889ac853b 0x9bc6a54311913e 0x4340bb84c30e16))) (q (q (w 0x83e1cb820e84df 0x2dec01280270ec9 0xe5c137820f02e2 0x11bc3ba84db021a) (w 0x40d484040258ade 0x156c052402780e2 0x1bcc08c80991042 0x134c14e8405051a)) (q (w 0xa02038c6c30886 0x3bf44c989bf0722 0x7940f189b7006e 0x19b4285842300e2) (w 0x27bc460830b0282 0x1c2c3848a791486 0x401c0bb8ff51296 0x15dc226887d1342))))) (q (q (q (q (w 0x1640028311072e 0x119c4d682951396 0x20427288568133 0x401c04c894b00e2) (w 0x264c43e810d072e 0x272c23389ad0a5a 0x142bb8311052a 0x1032038c0591342)) (q (w 0x13644d040998c3e 0xe5c038887d00b2 0x2c4c25e8026814b 0x268427f89ca804f) (w 0x117c6bf411980b2 0x18dc1198d130bf6 0x157c01389e4841f 0x26fc2b48462804f))) (q (q (w 0x157c4e184230bc6 0x26fc2df85f284df 0x128402687fb041e 0x2243e58569098a) (w 0x27942868b13004e 0x11344e1896d04de 0x46407e810901f2 0xdc4db80710abe)) (q (w 0x14052810d1326 0x230445f894b0282 0x1644d0839710fa 0x27bc5068612804f) (w 0x136385870914f2 0x1f1a044ccc10fb5 0x12744f441199982 0x11bc04485b10232)))) (q (q (q (w 0x15a40268ec900f2 0x157c4608141004e 0x1644d089c312da 0xdc4db8071089a) (w 0x21f4052810d1326 0x26b2013c397000a 0x4344c980270a5a 0x1643e8005014a)) (q (w 0x68a013cad90d41 0x11cc17c404d8b02 0x1c61ad8233069e 0x2266b78a451691) (w 0x252c02c85131341 0x98c1098b1a814b 0x3f7c2008f3c8233 0x76c0fc830f136e))) (q (q (w 0x4620d1c00502d6 0xa3433681a31086 0x1fac4f783df0a0e 0x4d40a581510dce) (w 0x2c4c3f287db0fb2 0xe5c27a84c11ade 0x60c4df842906b6 0x23042c1898300d2)) (q (w 0x268400280a50ada 0x5c589411980b2 0xb9c0c38135104e 0x46442b81c10136) (w 0x26fc46084290b06 0x260c034818306b6 0x49c05280591342 0x5e002856d113e)))))) (q (q (q (q (q (w 0x3c9478081e31dbd 0x1b9c4f783dd0612 0xe5c3f287d90f12 0x29e475b8ede80d3) (w 0x1dfc3c087ad13de 0x1a44068569035a 0x1a61cb85830abe 0x27bc57a89cf0001)) (q (w 0x6b43bf87830f5a 0xe5c2c1855f101a 0xb4c21287068003 0x27bc1f18507059e) (w 0x43f287d90f12 0x1a433682ef0ad2 0x5c46085830abe 0x260c4e1896d072e))) (q (q (w 0x29419480591342 0x4662b38992802f 0x14d40024017802e 0x264a00bc119002e) (w 0x14c40024127839e 0x49c0a8c017135a 0x1644d089c31306 0x8c417c41279296)) (q (w 0x136c41888c08347 0x26fc21481511326 0x68c72a407180e2 0x15c444f81c3030e) (w 0x2941ad8017135a 0x61e0a88993000a 0x9b412f828d0885 0x26dc44f81ff0246)))) (q (q (q (w 0x60c4df81cb0ae2 0x230462389cb0d86 0x26b40c38135104e 0x14052835b002e) (w 0x260c0a8899309b6 0x1c20c1c0591342 0x2940c1804f02b6 0x260c02c89a1000a)) (q (w 0x6e230801a80e3 0x107c37980b31041 0x227c72a8e230036 0xd3c146825b0ae2) (w 0x1c44e586c307be 0x23c04b815b05fe 0x5444c98183009e 0x2941ad8017135a))) (q (q (w 0x26b4002853b000a 0x3a4c77f401b802e 0x270c4b6855c809f 0x1644d089cb1306) (w 0x16c06140719182 0xd8c14d80ad13fa 0x36ea052c1af034e 0x2ce2d184cb0896)) (q (w 0x227c2b881511325 0x54403889928187 0x3a3c1fe8f9a80e3 0x1ae42148aaa82a3) (w 0x20847788691137e 0x1b0c2dd8cef096e 0x78c11a415b86ae 0xf64708825303ba))))) (q (q (q (q (w 0x1f3c3c487410dce 0x26dc69a89bf139e 0x14c44c984db02a2 0x21416b815b0aee) (w 0x6c4d089c312da 0x230402c83971306 0x30c0e1807106ae 0x6e0028017135a)) (q (w 0xb942498aff0929 0x6040bf805b01aa 0x208405780a51caa 0x6c42b84d70912) (w 0x1c400281c306ae 0x5c4d681270186 0x6c29d80048037 0x15e2002c017135a))) (q (q (w 0x155c438401783c6 0x16e61888ba8037 0x12038cc311161 0x50445d40858792) (w 0x2c4c81a9030814b 0x51c26a88dd0dd2 0x15a428c40c385da 0x401c46e80fd01ab)) (q (w 0x4c2093c39705da 0x1ac45a413185da 0x3b845e2882280d7 0x27e41c541518c0e) (w 0x3b60a380ec82b7 0x26520bfc0830aa1 0x4dc4d341819112 0x60e15b885c826f)))) (q (q (q (w 0x24dc3ad8ef50b35 0xbb458e8147117e 0x15bc26d83970652 0x57443741878ac6) (w 0x68e2c2837a82bb 0x265a0d3c0590531 0x140d381c18a5e 0x24fa0d3c059130e)) (q (w 0x268c6c382e300d6 0x1402c8397034e 0x157c06088b480d7 0x47c4ab899d0ad2) (w 0x261c2998977010e 0x70402c800500d6 0x1ae02c8005130e 0xb9c57e8deb0cbd))) (q (q (w 0x20d4264885109ae 0x15c40f888950e16 0x624362810d0d0a 0x1ac002805909ea) (w 0x3ce02c80f28183 0x268c079808d127d 0x158400280590182 0x13d402c80050312)) (q (w 0x3de445a408d80d6 0x22544288afd0aee 0xe5c0868571067a 0x16404681890d8a) (w 0x306002806b09ea 0x29e45d582bb0615 0x5c385870f03ba 0x43416b84c91c8a))))))))) (q (q (q (q (q (q (q (q (w 0x9fc27240f3810e 0x15c42f288950c3e 0x1c2c0ed828707ee 0x3cc42881771fea) (w 0x11ac04380c11346 0xc4cd899d12ae 0x6241cb808d021a 0x164002806b09ea)) (q (w 0x1ac27a81890ac2 0x4202035c00500b2 0x51c374808d8abe 0x49c2af80c28183) (w 0x27044e389af0852 0xe5c80340c3926e 0x40d40a880c0823f 0x10d4042842911ba))) (q (q (w 0x1ac0a382ed126e 0x310c11082d88183 0x1fec1ec8df70dd6 0x1db43bf87090eb6) (w 0x51c1708e8d1446 0x49e17688dd0852 0x29e43bf8f2f0611 0x336c1db876913e6)) (q (w 0x1b543aa8127116e 0x42417688dd1b92 0x3044d389a901fa 0xc0358937023e) (w 0x23aa060c397000a 0x14060853312d6 0x30625c806b028e 0x11ba08fcb0500d5)))) (q (q (q (w 0x5b681a816d0b92 0x47c2b4843b0a29 0xe5c299893b0abe 0x3044a0893d128e) (w 0x14035893700b2 0x47e29780048183 0x1dfc3ad816f07b1 0x1d540938acd1446)) (q (w 0x42407e8dc90daa 0x51c17688dd1f6e 0x2634214898f072e 0x140018937023e) (w 0x12093c06b0182 0x47c4ba816f8a72 0x24f2093c0c1024e 0x7640608127023e))) (q (q (w 0x3b40c340c1800a 0x159c27a8941026e 0x47e002800300d6 0xe5c6188a7b1155) (w 0xd2093c0c100d6 0x1d8c77a8f6d030e 0xbb458e81470eb6 0xd62b3810d09b6)) (q (w 0x164214843b1b95 0xd44a2810d09b6 0x1ac06089370006 0x159c5168005024e) (w 0x30449b8005006a 0x140ec812700d6 0xc07689448183 0x67a093c00500d6))))) (q (q (q (q (w 0x250407581878abe 0x24dc076893d128e 0x1ac06086c5023e 0x742075c127000a) (w 0x3ac4ca894d0186 0x1b1435f8003023e 0x30e03580050182 0x1b5433a80210585)) (q (w 0x4ec075c0cf069a 0x15a41d68515026a 0x1604083855f1fae 0xc4b189bb134e) (w 0x37f2076c39705c6 0xa2c4f78a1507d6 0x8ac18582890eb6 0xd341a882eb05fa))) (q (q (w 0x47e2c089e3026a 0xf8c55b829100ed 0x5443c489f91076 0x16a43e787c71616) (w 0x10a434283970a1a 0x5462c081070766 0xa240fb803904d9 0x8ac161850107e6)) (q (w 0xd4433a867b05fa 0x3e40a88135069a 0x41c2b483ad023e 0xe5c17185810abe) (w 0x30c07684290d0a 0x1ac00280c10d8a 0x1ac06086c516c6 0x1642268541000a)))) (q (q (q (w 0x1406086c502d6 0x25f4299813681db 0x2644139411f8006 0x2c2c3c4883b07c6) (w 0x118c589850d0f9e 0x1a1428b810901fa 0xecc1cb85690abe 0x25fc0a8c581020e)) (q (w 0x5140754189929e 0x253c0c481350276 0x47c171853312fe 0x30436280c301da) (w 0x160408383ad000a 0x8401740eb80d6 0x33c1a686d505fe 0x4d409d81450626))) (q (q (w 0x15044c7895302a2 0x160408383ad01d6 0xb8c0b580590ace 0x30c076811f00d6) (w 0x8600280c10d8a 0x1644315842f1a51 0x262426d8563004a 0x256c4d489790a66)) (q (w 0x1b14076811f0042 0x8603580050182 0x844d780591939 0x1406086bf0d8a) (w 0xe5c4e38971092e 0x265429989850abe 0x8436289af0ace 0x1ac00280c10d7e)))))) (q (q (q (q (q (w 0x1bc2048858819f 0x271c4b881b1025e 0x5b42b4856700a2 0x4ec0a280d50ad2) (w 0x14cc4c2855f019e 0x27044e38567132a 0xb8c0108971135e 0x30435f86c50186)) (q (w 0x8603580050006 0x10a4060cbd71155 0x1ac0438127201e 0xc0b340c38042) (w 0xef465b40cf800a 0x7a441e82af0abe 0x137434281070ad2 0x250c0f285bf1d16))) (q (q (w 0x251c49d893d006e 0x24dc2c0823f0ace 0x8406180cf00d6 0xa8401b89a481ab) (w 0x33c297894112f2 0x1401080c301aa 0x250407d898881d7 0x29ec4ba40ed9352)) (q (w 0x3ac07685391276 0x1406180cf01aa 0x2702061c02100d6 0x33e00280031b0e) (w 0x5ac01082450186 0x3ae3d088aa81ab 0x914067900f1af1 0x84035816b000a)))) (q (q (q (w 0xdc4dc40cf8186 0x35e2076cd87130a 0x30c03580ed087e 0x8400280cf048a) (w 0x60206ac0d502d6 0x1412280c31b0e 0x3ee06a816b0042 0x14e449d803512e9)) (q (w 0x30c06780d501f6 0xd60358005126e 0x11bc36a8ddb0891 0xc1cb805a8187) (w 0x410a02dc06b000a 0x33e1f383eb13e2 0x181c30485eb19cd 0x1604067818701ab))) (q (q (w 0x1124242877481f7 0x1c443d187872086 0x21c53881750e1e 0x41e2c8858b0852) (w 0x180c00b83070985 0x4160438105072a 0x13a4082815b0f01 0x41c2fb813b028a)) (q (w 0xe5c07d858b0b22 0x36409d8104820f 0x21c0838fd713ca 0x207a06cc0fb0852) (w 0x122c41d84e10b9e 0x2c2c3c487410dce 0x4161cb87cf0f8e 0x8402d84f501b1))))) (q (q (q (q (w 0x14bc4ad410780d6 0x14bc4d4411f800a 0x8407d811f020e 0x3ee02d806b000a) (w 0x5142b48b7b0185 0x5442af80170276 0x3ec02d8021072e 0x1fac6e140c380d6)) (q (w 0xfac01b87c712be 0x418c0614107929e 0x1ac0108581020e 0xb4c00340c381f6) (w 0x1b9c30683e309d2 0x15cc1c5882f0f12 0x17dc764807908de 0xe5c00b858b0b22))) (q (q (w 0x1e601b8fb8800f 0x412c36a4107822a 0x321c26e8d4b0f9e 0xe5c00b80071d16) (w 0x79403584f50d0a 0x41c2df802103d2 0x30c342805b01f6 0x14cc4a74007800a)) (q (w 0x4544158006822b 0x8407d80c3020e 0x254c06c4007800a 0x14001898d131e) (w 0x30e010806b000e 0x1a1426d8c450109 0x273a042c06b0186 0xf9c26d8a05020a)))) (q (q (q (w 0x1ef41c8813b117a 0x1a14622808513ea 0x21c06184db021a 0x2a4a042c02100d6) (w 0x1e003806b072e 0x1644315842f004d 0x158c0428024804f 0x136c342805b004e)) (q (w 0x22f4456806b000e 0x1c34284db188a 0x2834034400780d6 0x160c7ff870913de) (w 0x8403588bb0282 0x1400189bb12c6 0x21c2f089e4804b 0x27e4770846e80b7))) (q (q (w 0x1e4c376879f0ad2 0x16c00b85c916f6 0x8404383970abe 0x16e03580250852) (w 0x1b9c4e48c750c25 0x18d46a940858e82 0x3ccc04287a70ffe 0x42436c86d5101e)) (q (w 0x5f47458217043a 0x7942df837d198e 0x84043800700b6 0x22b403580250852) (w 0x8403580250f42 0x263429789a6804b 0x16e01280050006 0x22da042c0cd1329))))))) (q (q (q (q (q (q (w 0x30e00280250a5e 0xbdc33482b50bdd 0x2a5c5e287a30faa 0x164c2c680fd13de) (w 0x27942fc87090e1e 0xe5c06181411ffe 0x16c2148021010e 0x110a061c00700d6)) (q (w 0x15dc25b8bc5124e 0x3ffc4f28a710e12 0x1afc06188b30282 0x1c0028035010a) (w 0x10a40108025010e 0x254a02dc06b00b6 0x96012805b023e 0xbc41438eef1b95))) (q (q (w 0x396c53e870b0b1a 0x26ec45d81411ffe 0x43426d80050006 0x84012806b072e) (w 0x50400388c280b7 0x1e010806b13ea 0x18f4042cb2d07dd 0x187c78d40c38196)) (q (w 0x135c24480c30026 0x22f445c80f31082 0x1c35f88b71102 0x1ef40a083f707ce) (w 0x159c2b8805b13ea 0x9408682c9072e 0xd4010806b000a 0x2634299897c800f)))) (q (q (q (w 0x7444ca40258006 0x6e40ac818c806b 0x1f3c25187890e4a 0x11bc38c89e91626) (w 0x2e2b4800b08c6 0x145c00b855f206a 0x16948288a07072e 0x253c45882090b06)) (q (w 0x840b5853312fe 0x140358007004a 0x281c36c800a80b7 0x22cc2d5814120a2) (w 0xe5c2af80170ada 0x16b402d898f12a6 0x1400380250042 0x14cc7dc400b80d6))) (q (q (w 0x5e0058005000e 0x5c4ba85391311 0x2e00380050016 0x3d1c2c789610e15) (w 0x8241c88379002f 0x25f44bf894f1162 0xe5c08684db02d6 0xc29c89a680b7)) (q (w 0x22dc0a08016819b 0x159c1cb810d12b6 0x22f41bc40178a72 0x794030817907ce) (w 0x16c0668391002e 0x136c08683970ace 0x1ac00180070016 0x219a003c0050042))))) (q (q (q (q (w 0x5e29b800b83b2 0x12010c53710ed 0x57202dc0070632 0x16c4ca88b3078e) (w 0x164003801b000a 0x1861d687cc80b7 0xc4c68dfb02b9 0x21dc29b898c80d7)) (q (w 0x10e40a440cd8006 0x16400d801710ba 0x16c35f8537000e 0x2ccc4594017800a) (w 0x10a400b815d0b56 0x1c00d8005019a 0x8200bc5ad00b2 0x14001898d000e))) (q (q (w 0xca41228d868043 0x28dc00040cd800a 0x1a43368569139e 0x21e4066885d0b06) (w 0x164003801b10be 0x1400b80210a6e 0x4c4459400180b6 0x5c010800102ba)) (q (w 0x164003801b000a 0x21b401b88748003 0x86299886c802f 0x600380011451) (w 0x164003852f0919 0x21ba02dc001000a 0x1400380698a7a 0x1c000848d00b6)))) (q (q (q (w 0x16e2b3800180b2 0x123429e88790305 0x41cb800500b6 0x2c02c80070036) (w 0x16c24686c50a7a 0x2e0028059000e 0x18bc69280bd0571 0x1b5440f81f30ff2)) (q (w 0x31d408785ef1906 0x8441ff866b05e2 0x29e454f830b1df2 0x41cb84db10be) (w 0x16400d842910f2 0x1c002800310ee 0x320c71540bd8016 0x15dc2c9814b15fa))) (q (q (w 0x1f1c4e787d51e72 0x10a422684db0f3e 0x3ce44f88f0e819b 0x30b4124830881b3) (w 0x116432a84a10cd6 0x1f2c3d187fb08aa 0x3648338593139e 0x2f4080811109ee)) (q (w 0x5a442e80cd14f2 0x136c27a856f0ac6 0xe5c02d848d0d8a 0x6c21488790002) (w 0x14001887700b2 0x1429e800b000e 0x164003805b091a 0x1c0b7886c8017)))))) (q (q (q (q (q (w 0x2f62b3848c80b7 0x1c000800b00b6 0x159c02a400b80b2 0x164003801b0002) (w 0x2c002853d0016 0x16115834a8003 0x2bc0588015057d 0x21641738264800f)) (q (w 0x133c1e0400b8426 0x1562cb85b6802b 0x8f202cc56f0ac6 0x34d426582bd0186) (w 0x41c42cc405b8d86 0x15fc75185b08163 0x3660b0802e8187 0x13f2061c0c30e0d))) (q (q (w 0xfea059c6c30166 0xf52079ce7d0a0a 0x1a9407b834d0456 0x116a07bc2ff09de) (w 0xf1c45d40fb82be 0x406000840e81fb 0xe7c2088fcb0512 0x42e1824d05b6)) (q (w 0x97427583a6820b 0x47378efd082a 0x25e411f893a8213 0xcc340410d92fa) (w 0xf441d4410f8002 0xa4c16080010236 0x7f451e83610672 0xcda088c0010256)))) (q (q (q (w 0x6a08aca231816 0x407c1f0411f8a42 0x1f646e78159035a 0x38742c1855f0efe) (w 0x140c194893708ee 0x16c4df4127876e 0x260c2988126825f 0x12ca098c5351386)) (q (w 0x4c4460413b93e6 0x44643e8111023e 0x47e0db81210495 0x2302098cc6b0221) (w 0x174417a8213162e 0x8c03780751932 0x13d4098817502e2 0xdc4c18329126e))) (q (q (w 0x67423a83f30222 0x51600081fd113e 0x2a6c67d8de51a5d 0x27e450a878706ce) (w 0x51438587090e22 0xee44e18329126e 0x4144df86850346 0x3b420a2c0371306)) (q (w 0xd9c54d83dd0ad2 0x1c243888a150f0e 0x5120a4c6850346 0x16ca0a2c9ad0ada) (w 0x174406f896f00ce 0x1d47f48c99008a 0x5d40b8802300de 0x444194893709ea))))) (q (q (q (q (w 0x41427380371306 0x227c0ce847507e6 0x3b3a022c00103fa 0x27342af8d670442) (w 0x15a419489371792 0x27cc3c387e51182 0x11438487110e26 0x260c4e18131039a)) (q (w 0x24d408289bf006e 0x408881fd0032 0x19e6ef8bc8808b 0x1bc7f482e70ba1) (w 0x15b402241058002 0x146c4d681451396 0x1f464c40459342 0x279c2a98de31fae))) (q (q (w 0x419489370b06 0x26b44c184f51182 0x4244df84290ada 0x1143dc89cb0a06) (w 0x26b401b89830222 0x47e000811e8213 0x230442b83b708b9 0x12c44e5825f09ca)) (q (w 0x2b0a098c1471306 0x4c465981459446 0x1144c18429028e 0x6464a8111006e) (w 0x66000810903fa 0x644df80b30999 0xda200cc109008a 0x5c45bb8dd3161a)))) (q (q (q (w 0x1c241cd81750046 0xca449b8a23028a 0x1162148147039a 0x2e2c16885691a99) (w 0x5dc09c873713e6 0x86c3be8149173e 0xee40438329126e 0x176c08f41098002)) (q (w 0x3df474882c712de 0x4046be82890c76 0x170c12680d7074a 0x1a7c3638109137e) (w 0x6744c189c30b8e 0xdac01b851b135a 0x4440b580190652 0x86c68541098002))) (q (q (w 0xdc00c8983010e 0x1a4474f41318222 0x35c77e8637047a 0x4244e58131137e) (w 0x35e44f80190652 0x4fc10f83f70675 0x21c68541098002 0x65c66241319306)) (q (w 0x26b206bc9a101ae 0x268406b81398a36 0x140c2d6854681af 0xdc088816b01ae) (w 0x21c80d88c08293 0x26b4281805b1396 0x35c80789bf0292 0xdc4c180190222)))))))) (q (q (q (q (q (w 0x409580fa8033 0x9a413a8c8e80b7 0x4118835d04ca 0xf4c08f802f01af) (w 0x7f41c282b306ba 0xe2427640fb8002 0x16c4d089cb052e 0x644a5812b0746)) (q (w 0x25ba088c00110fa 0xe1408f83d301ae 0x252c15981fd06ba 0x2da095c0010032) (w 0x52646080b78b12 0xe3c38e80e508f5 0x2dc2b4855f011a 0x3963428589077e))) (q (q (w 0x68c4b689c31182 0x260c02089bf0d0a 0x644a5851b135a 0x5220a5c001006e) (w 0x26b4342814b073a 0x1b620a4c9a10a36 0x6cc5e086f90052 0x161c04680e1027a)) (q (w 0x75c17487830f0a 0xa62608b490112 0x226000819d1c25 0x421416281a101a5) (w 0x2fcc4b780a106a6 0x215c2498c910112 0xa241c4863f0052 0x25b44e184750506)))) (q (q (q (w 0x26b4095816b1306 0xfbc01b81110a36 0x252c0ce82b307e2 0x3922014c0010032) (w 0x157c6b38159203e 0x1e943f087851596 0x84c128873f1756 0x76c1038bf306a6)) (q (w 0x21c4b689c30052 0xdc08889830256 0xfc41f7851b135a 0x644a5819d0566) (w 0x26b466288c10002 0x26840a489cb0a36 0x10a44f388c08053 0x4ac0438041137e))) (q (q (w 0xdc4c180290222 0x22600080191296 0x44409580871aed 0xdc4c180290852) (w 0x644a58041137e 0x1e8c2f640a18002 0x3ffc384870f1902 0x188446084290282)) (q (w 0x7436184430406 0x4ac04380a11396 0x260c01484290222 0x252c02089bf006e) (w 0x404489ad0032 0x62014ce2f0033 0x194402f40898a3e 0x92c08785df0582))))) (q (q (q (q (w 0x341c26180f90672 0x27cc646856916fe 0xee464383dd0efe 0x26746c389a30d0a) (w 0xcc08f83a5005e 0xe2400081fd0032 0x24dc0fe8033080e 0x14bc4cb801f127e)) (q (w 0x401480890032 0x86c0438d508143 0x266c00f80a101a7 0x640018089127e) (w 0xee402640298052 0xcc0fe84070712 0x14cc436800310ee 0x14bc281848d0a6e))) (q (q (w 0x219c7d380010032 0x6401985370052 0x405c0a2404d8002 0x51c1dc85c1021a) (w 0xb2c16e805e8113 0x12ac02fc001061a 0x14bc2038d87135e 0xe940fe811f005e)) (q (w 0x22400080190066 0xe2429980290006 0x7f4203852f009a 0x13600080190066) (w 0x25042b6805f1115 0xe94297802f009a 0x7f4019811f080e 0x3f2026c0010032)))) (q (q (q (w 0x316c5ac4089a01e 0x2860a3900f0436 0x28a443b8dfb0919 0x10a451f40e18a06) (w 0x21dc086caeb01fb 0xa427a85371452 0x44602680190006 0x34946f180731389)) (q (w 0x34b459f8b9f0b06 0x51c49b896b1162 0x734807897f0436 0xdc0a3900f00f2) (w 0x64014804d0222 0x5d481f870880e7 0x1cc01289a7010e 0x6400184f50a5e))) (q (q (w 0xa40888147009a 0x1cc0b2801880e7 0x321c0ef8d4a80f3 0x1dd42378b7b08f6) (w 0x157c2b489e50c5a 0x21c2c0827d0346 0x302088c6850852 0x3064a28429010e)) (w 0x24ec29780eb1281 0x25140268029006e 0x1e400c800300e6 0x53)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,2040039),(2,7010591510958326538280),(3,296760788061632742173303915893671681204265),(4,71939794157203906228519044),(5,76773578686007688514822160),(8,1148544913673625790),(9,14631420108),(10,15101280465),(11,959350290225102872),(12,16644874453),(13,14362001432),(14,9150589411110294855688),(15,136903492550728),(16,1121513415404748824),(17,153933305790469),(18,136896043450440),(19,4686022490507453284431),(20,15369674934),(23,9798992004),(25,136901613223976),(26,1144051203006169160),(27,15369674953),(30,792724804889280552),(31,846777896961876020),(32,127008962437172),(34,144296839149701270809813592791957320704006),(36,28412966742127634680979463),(37,314468810017930061361979965471),(39,262469585601375046052297760772),(40,139649050722388),(41,1121520014487633944),(42,2576135920818977133846715439611935),(43,64684910501922991736430617),(44,314469716896847791909572542495),(45,1144032517147779225),(47,6973698012364137357352),(48,188579062997086),(49,144294679154210597713272559296924237373461),(50,125354795368545),(51,270246216762384409),(52,1121520016501145624),(53,5050844916272896769773550717706264),(56,900789750301524028),(59,7748194942241065057763209997778960),(66,9445881514500113817783),(68,69517920492689203218685977),(70,1837526928593633346),(71,84121834545192),(72,110510113611816),(74,79723788017704),(75,84121834528808),(76,8449545647194899718289),(77,84122371432488),(78,136894969708616),(79,262473816915562202594929877017),(80,495223167621538206937763880985),(81,900803498022608937),(82,1035883995226906647),(84,117658213949526),(85,828757448319205416),(88,144295676237479095047708894060146988343300),(89,140203236565217),(91,572024229395398687),(92,82209870648138246358401032),(93,671110017394835484),(94,123159664304152),(95,1121499673590276148),(96,569507428881932240106652246041),(97,32705024531957786492596703319439691634372833034284),(100,64685353340880398324260889),(101,140202833731774),(102,38001897372269107204508552490148207331607906164767),(103,314467903397401870129531527193),(104,7859258839083149697076),(105,64681331766011548834013209),(106,4685954936513512529993),(107,851280945893924904),(108,968374535333134468),(109,524947026748403106550892535833),(110,1144050659156983990),(112,4665508851921351058081004229304344),(114,314468810313172548730912759836),(115,77077544427642687653838888),(116,17614360242809067532637432951517421589),(118,9187437916591512911944),(120,116558702215229),(121,65803438684177150741179631945483042839),(122,75264044950195159594098772),(123,5152264409161756918952342985007144),(125,125908377067560),(126,3800421132487614603286),(128,124259512541371),(129,262463237855234218180017823750),(130,74961850325703955430187017),(131,1121513411915284552),(132,4361245474695134940864766137278472),(134,5608274117002978058281),(135,17181909032),(136,2576128494085509559739884614524953),(137,15717068780757343856017412),(138,8377402761072106501554490648748054),(139,8449437548705657290792),(140,16644735073),(141,1031410636598706216),(142,86321663205428),(143,117110337732755),(144,117107988783156),(145,1013422626637553797),(146,86321931657268),(147,554643382923552219650612076575),(148,6936804518167793008680),(150,86321663090740),(151,631424381885982260543684919337),(152,9150485810724733239321),(153,117107988668468),(155,126458871316582),(156,136353871994976),(157,124825391219775708923764774),(161,14227914849),(162,3210048754888265359382),(167,1130504673217904692),(171,1022627332297918447693813170216),(172,21475319839),(174,1121512861085384728),(177,968374534258720808),(180,116558702772248),(191,2555838656236790269291253364604945),(197,119860593524838),(199,110510717607976),(200,1261048030455603207),(202,6937277362911205783907758458003481),(204,2048756128993477216217928327995414),(206,117108525670452),(209,4686022490508124348489),(210,103915459944500),(213,8449401510561984847912),(218,123159664312405),(219,12013690932),(221,1144051206898827360),(222,4685936918815461417022),(228,175930383761439),(229,3800484190580992712726),(230,3959873558),(233,250478231754738244685796994649033583829015),(234,63478344428852766693067362175996461072),(236,140754199961640),(245,1121500773102043188),(246,136345280520215),(247,10773348927599370633253),(250,95118829191208),(253,90718635196456),(254,125905154768936),(256,1130498624762978356),(258,1130529414310109317),(260,900803494196871191),(261,136901614051380),(262,1026915284114505769),(271,2951807851951399550984),(274,846777896962129972),(275,767554863178799545422083964932),(276,572004987136368665),(277,100617059360808),(278,1148544910853832744),(279,127005338427432),(280,100616522227752),(283,8301827553025110147208),(285,314468809722822690777894035481),(287,4685936918815998140441),(288,1035923583015108649),(289,69520023849405603923410984),(293,828760198978109492),(294,127008962355252),(298,1771072098453726347272),(299,10367534088020646502422),(300,8301741978034784763944),(301,91820295004200),(303,1148554259522642124),(304,828757449729155124),(305,6789194543930004275240),(306,828759099600830504),(307,797232803100098601),(309,828759099600601128),(310,828759099466383400),(312,846777896961998900),(314,12819341489),(316,8301741978034516303912),(317,136901614297140),(318,4685968447312595968073),(321,846774597487591476),(322,3969679664935280474793129573946818689151483950),(324,12483674284),(329,846777896022474804),(331,959370087005102132),(339,15906668685),(342,101717107744820),(345,12282388532),(352,12550823988),(357,103916399468596),(360,122112945239815046927032358),(365,127008962699471),(366,11879702568),(371,11879456808),(379,446471402992775195278099527827597432135698),(381,846777897297674292),(384,1121499673590530100),(385,32644723813294625893433412),(386,9408956496197231910951),(390,103915527053364),(394,628943060570866151695617171481),(395,3209981193195327004680),(397,572024230267830320),(398,1121496923536261172),(399,140754199961652),(400,828760199582089268),(401,7047484996355489955892),(402,9371774752391269875764),(403,9408807852128613900340),(405,828762948495392820),(407,117661972045910),(410,567040618440688148629901451316),(417,140204444147764),(418,74960779792986060580134932),(419,16644735005),(420,472950223541218124266982146088),(426,7859141735599918260276),(427,140202833731744),(428,1121500773101920308),(430,101717106917416),(431,57128534202866953104949288),(434,5699671566227285349614145916911638),(438,9187437916044307701812),(439,136354543099933),(440,1031424930250530868),(441,53171269989668312690467255199698731039),(442,15503884385),(443,824250001542791220),(445,38387896242242555669504073),(447,105015240130715),(448,1121512867729408024),(449,105015844151461),(450,1031427681042202664),(451,9224227824150619832372),(454,6789185535630768283700),(460,21103644603739337658778825546034151455),(463,127008761045032),(464,846777895552704564),(465,77078171616918100075774004),(469,959370087072161844),(471,1008876141962518583),(474,828762946817654836),(481,15385156547615750807578),(482,4686022490508392587311),(485,279249567927812104),(491,828762947891413044),(495,9408668240540165390376),(498,876646),(500,959367336950964276),(502,824242854515867700),(503,140200551833772),(504,8449410521610939695156),(505,12483698728),(506,77380661294714143680905388),(508,140751448563901),(513,15385071002865149583433),(514,1153047412648288296),(520,1031448572635545640),(523,9408852909565431488657),(524,5152259465561886070412827560034356),(525,954875284611965060),(526,1148541614467506348),(527,1026937276696404100),(528,1026937276964839556),(536,14227914836),(539,1144050657008476245),(541,117659958190103),(542,69826370846768),(544,117658213859389),(545,1153061707239055532),(546,7139670653092861137406694479200287),(549,9445881521648483180752),(551,100061396803607),(552,63473212927221702562273282429651763230),(553,226507583488060),(561,262474421489161483201370275844),(562,1148541614467678398),(567,15053020595190753755202),(568,9445804946159421489325),(570,842263300809064500),(572,7342632904285098229892),(573,224857241919534),(574,4685968444013389733913),(575,77077470622648143599534120),(576,10331293683938851233812),(580,1148541614735728785),(582,123159664394264),(583,9408857406568660320428),(584,11807069268883231588557),(585,12483698833),(588,140203236532439),(589,140203773083820),(594,67705417387139426523750408),(595,1261038134314082312),(596,9445764413762506719405),(598,1072094461327004662373212823577),(599,7748194936497560645985243628929055),(600,136347965382711),(602,255046177048793809618980880415),(609,279256163923689480),(610,262470492148165809933201719312),(611,1144051208979202144),(616,7563957791726800871560),(623,38387490413869084560605245),(626,1148541614937055377),(630,136347965382716),(632,16644833492),(633,15385039467770274095140),(647,846779546632224820),(648,4685968447310246895654),(673,3800421130838347137049),(676,1040432680737505320),(677,572017632728244262),(678,4686022494356817502249),(679,328796860410282001),(680,2555838656236790269291253364604936),(681,3468379729263627280404),(682,1153052361793077452),(683,14362550358),(693,125907236134964),(716,2150173131189928875084353894891550),(718,1022420481855356980),(719,31133566489239492302782500),(724,3579091728798478155793),(725,1008922871139590228),(727,136903559790678),(730,31133566489239492302921753),(732,3657466507238176405808966495660835705779855381),(736,4685909891718863839254),(738,15436906723),(740,436896997912944648),(741,175925014814737),(742,3911092594130207391760),(745,9408668240540568223894),(747,9408668240540165390388),(748,139652272169086),(750,14906410433264178659345),(760,465523892287816603229916375061740881362950),(762,8458787381582317729345535205687316),(775,572008835561480217),(776,4685689184548448026632),(782,1639370194458083372),(792,4685896376522069377071),(794,12101501009351378804744),(810,108210962383546307593183300),(837,12685009052),(838,29319661219451688064376857),(852,247718872306884616),(871,100066027905078),(873,129659803073003585993244677),(874,1823994134176776196),(877,9408879910273146044591),(881,1126024165952250003),(884,436896997912944662),(888,3318029),(889,140203035205839),(892,3481873),(898,2629943),(899,262470492037476332793191841836),(902,572004987136565279),(904,3514649),(905,3547417),(906,3186971),(910,3350811),(911,3383583),(912,1076461478293684399),(913,3514655),(914,3547423),(916,3252517),(922,3350823),(926,1771072099553237975048),(928,3547433),(931,124829855588569268135583817),(932,126941712344346214680379418),(933,1819512527466643500),(936,14499618272979467206722),(937,32038674262801896899411984),(940,3350833),(949,69952773394358380187960934883754450966),(952,3547447),(954,14942340130748496445506),(957,572024230267813943),(964,3547457),(965,3468379729264097042452),(968,12618036865012607426579),(976,31133418915280303409061913),(977,3481929),(978,3514697),(981,175925887459383),(987,115759333165021759170863128),(988,572010484828921881),(990,255041945365640247503338283028),(996,572017632124321840),(1002,12618036865013211799574),(1006,1265619802891370516),(1008,3514721),(1013,3416421),(1014,2576128492271751832382222111154184),(1020,3449191),(1021,3481959),(1043,1116993323170717828),(1048,572004986935361567),(1049,1396163716932059167),(1071,548888),(1089,13134536697925339783204),(1090,572004986935042073),(1092,139653010145365),(1126,12544240881519320178708),(1128,1445703312832929799),(1129,1153052361860325581),(1131,9408969982263881269300),(1136,7564052382712339865754),(1140,8412152194057900466201),(1144,900803498021822473),(1179,1491011),(1192,28412966823205623187103769),(1194,9371972920119111884869),(1202,1265563178176782358),(1205,109963377180735),(1237,12618144960200965808201),(1252,1333121018059104264),(1254,175925887426591),(1255,12618036868861838114889),(1261,210015244501054),(1263,1540282755446382614),(1268,12618009843414641926169),(1271,3383639),(1273,3383607),(1276,3416445),(1280,1261055728110739476),(1281,8043501078399339872396),(1285,12655038443398636167190),(1289,3468379745755899019284),(1290,3383679),(1296,1612349146651205702),(1297,15237402456538739040278),(1299,10268344392),(1300,5637734424),(1301,10268442696),(1302,1121496369216421942),(1303,6443040792),(1305,67076987658281),(1308,572024229395562527),(1310,101715093651496),(1313,3416405),(1317,38387896273771049448300582),(1318,2924825),(1330,1116976830227316788),(1335,140212620182001502745039476981979731525657),(1345,4685864854624353722423),(1350,9408879933364500881543),(1355,3383655),(1360,29319919473868719998050326),(1369,109961632555080),(1372,572016532612694076),(1374,1121498015665127448),(1375,85772108308504),(1376,1396185707164614694),(1379,123151745278007),(1380,210015244501047),(1386,3449175),(1389,175930383663135),(1392,3449161),(1395,14130777965446639697951),(1399,1008923978503880729),(1400,279256163923705876),(1405,6308091860250353609142682482032660),(1406,1153045214564425873),(1411,262463237633895815541051154436),(1412,116558433886232),(1413,3514711),(1418,486422848643457046),(1420,139652204839009),(1425,1787965337157812228),(1432,210564999929897),(1435,67077457559612),(1436,1144051204818452577),(1439,2287643984011888607252),(1448,1153052361792815276),(1450,1261030437330010129),(1451,26297272838396777641328665),(1453,12101392913613734617113),(1456,130855843790957),(1458,8412616117598292582454),(1459,1720444883154165815),(1460,3579060207452397428767),(1467,1783483730447679532),(1470,1544782504635187231),(1472,1396163716931960863),(1481,279245718563242001),(1484,93695551328666361425813529),(1486,4685720713594532995080),(1487,2287643984011888607240),(1488,250090185208498719256916205588),(1489,10920801280799883444249),(1490,11437553313091718209561),(1491,279245718563225617),(1493,3481897),(1496,3210116313280386637844),(1498,279253416688271382),(1501,116558702321748),(1504,3449113),(1507,279249566853939220),(1508,1396146123605008409),(1512,255046176163273530137538510873),(1514,8264713354956952453145),(1524,270242367599198216),(1526,117657945956485),(1527,1603336999258398793),(1529,1117010917370028164),(1530,900799093062967305),(1534,32644723813290777401393160),(1535,314470321470415540720478142508),(1537,7379269634470756024345),(1542,210019539738718),(1550,1035945576267300947),(1551,1153047412447191216),(1555,1153052361591693488),(1557,255041945254959779763485745174),(1560,69824827326495),(1561,123159530635288),(1564,7139670653093635932187386523795500),(1566,572008833883799600),(1570,4686022481711024300057),(1576,210015244632126),(1578,210015244443679),(1580,126454307012669),(1582,93701196901639459355156502),(1583,69824827228191),(1585,1720444882482872351),(1587,32039670517597262464794668),(1591,693271812246254257468029861894),(1592,1540282755445891091),(1597,10404368998033204142103),(1598,262468980880201814504038776836),(1601,262470492295739760873408970758),(1603,572024229194088508),(1604,1261054626988498963),(1606,1396149973036507155),(1610,16643514423),(1611,16644038719),(1612,207993875794555023565875363844),(1614,139652338819167),(1615,841883854657747412419073966085),(1616,99135643833552435346219033),(1619,119996218156275477900419097),(1620,1261048030589820950),(1621,3137817),(1622,1860056471401062422),(1623,13023973324872827199510),(1627,63473212927221098099327446318045315116),(1633,10551758312384208519190),(1634,16644276321),(1637,11252991316006586122306),(1638,1396146124343336982),(1639,14228357217),(1640,215421516141055859897210675204),(1642,108202661326193491427246103),(1643,1612345298225864751),(1645,1396146124410314777),(1648,1860056472475123774),(1654,1878057676241018957),(1661,21475876923),(1663,4685909891718528237593),(1665,108312969494662),(1669,1116922946707988488),(1673,140203236311206),(1687,262472608100391523362531557420),(1692,176481749901320),(1694,125358553464929),(1695,116560447152182),(1697,1540281106178498585),(1700,2941239),(1707,1396172513025081391),(1708,421967749342211455522458759613479662010372),(1709,3456759802610970293228846808983953707041439748),(1711,136345280765975),(1714,21475205137),(1716,21103644603738430964414112925221240876),(1719,1585320401457192977),(1720,2576128491667288936085707345477676),(1724,1121497474499854390),(1726,120410819035284),(1727,124808865546388),(1729,1585320400987488287),(1730,129757876101284),(1731,17114800312),(1750,175925551824927),(1754,1261055726500126728),(1757,1153061709118496990),(1763,32039670517597260249997318),(1767,193520556818509),(1768,279256165937201174),(1771,175926021529617),(1777,3468235600881009205267),(1778,1711543788449021997),(1783,1396185707164614678),(1787,1261048029516054545),(1790,7748194942240954539450896461873196),(1797,8449626715836416032917),(1799,15033081923),(1804,140204444491960),(1805,175926021431317),(1806,1860039978256883743),(1811,16644833365),(1814,136353736736792),(1816,14294892568),(1823,886453927976544622506294968326),(1828,792313664997628419433094840351),(1829,15237433991081979469849),(1833,136894969708568),(1842,1148544913673625776),(1865,14647106643980540108804),(1875,56829324605287432133439569433671221335),(1888,14647012049144898576388),(1892,1261055727171215367),(1897,208915397386285),(1902,25502253115),(1911,262470492369558262365773406226),(1912,140203236532443),(1919,1783483732259881026),(1922,16644276309),(1924,1153061709118496958),(1939,123155772080213),(1948,12617964804669790478343),(1950,1603338098971279396),(1952,936861435589664925),(1955,1261055726500126740),(1965,1860056470931103766),(1973,15089819494548301324294),(1975,2150150845246464422302466978275349),(1984,1116978479696093205),(1986,1261048029516038161),(1991,15033081886),(1992,1121521663889883236),(1994,109961632456776),(1998,2150158272886700134584116373004294),(2001,6161491774034134876168),(2002,123155503554584),(2003,1121497472486588440),(2004,210015244501039),(2005,8486074287140001980471),(2006,9150157084788662091801),(2007,11843233081519421972505),(2022,17614360247766570382601559963886411801),(2030,1540300897656692758),(2036,1117002668414541833),(2040,3854113441943198152676959230550089),(2041,15385039468870591127572),(2047,10330568534579856269337),(2048,84633957858852359148658713),(2049,108202661339699891323461673),(2050,13134536697924534214661),(2055,3800421132487614603289),(2057,8486511133003174191143),(2065,1333156204310241297),(2081,99135717629532080812924953),(2085,12618036868861837647879),(2086,8781690634858846077128),(2087,554635524795084800213154865177),(2088,3800452665380647936007),(2093,876630),(2110,463918594066161671),(2119,1121512867796861012),(2121,963853893275656326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753262 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc128803108b1 0x2172018c79d0e6e 0x1a140d1856d01ca 0x5c43c887710fe) (w 0x14dc00185c710be 0xa400c827b1b0e 0x39445a40178002 0x13682d8957032e)) (q (w 0x13422080b71169 0x268c4cd86850346 0xe24038404d92ee 0x4159819d04e2) (w 0x1342e380ed1566 0x9ec01b8d870a3e 0x400c80030052 0x33c06a811080e3))) (q (q (w 0x1c43d088c30b02 0x147c07d8017009a 0xa413d80371b0e 0x1c600080190006) (w 0x32a455084bf06c9 0x270405285810abe 0x134038896312fa 0x361c01b8003002e)) (q (w 0x6407d827b0a3e 0x269a00bc0010052 0x26bc4cb848d209e 0x361c29781070a3e) (w 0x6413d80030b8e 0x400b802901f6 0x451e887c802f 0xa600b81188033)))) (q (q (q (w 0xde2b3844d1451 0x2654035811b1775 0x14ac2ab801712ea 0x159c000820b1b0e) (w 0x5c5848029006e 0x4165850e806f 0x1ae19a8292809b 0x361c29480c91329)) (q (w 0x1c600080170066 0x1aa46f1807b1931 0x16ac459878b20a2 0x5c0cb80010436) (w 0x19c45940738b5a 0x86c04e807301e2 0x113400b843100e2 0x5c69f40718ace))) (q (q (w 0xa449b807100e7 0x3944594071806e 0x5c4c780798ada 0x361c4ca86850346) (w 0x5c4ba84310066 0x1aa4459407f8002 0x25d403f80870436 0x24dc2b380170862)) (q (w 0x1cc014803700e2 0x400b806a8053 0x1ae00081fd0066 0x26244c9801700d1) (w 0x692038c029002e 0x411240738002 0x296000824a80ff 0x9c205bc00104c1))))) (q (q (q (q (w 0x414140c98002 0x3560008292819f 0x482072c0010339 0x409940eb8002) (w 0x3c600081b681db 0xb0207dc0010565 0x416541078002 0x4ae00081ee8243)) (q (w 0xbea099c00114c9 0x418041498002 0x54600081ea8297 0xc320adc0011579) (w 0x418e415f8002 0x2fe00080be82c3 0xc820b2c001063d 0x419141678002))) (q (q (w 0x5be000832a82db 0xd0a0bcc00111ad 0x464c417d8002 0x60e00088e88303) (w 0xd620c3c00106a9 0x401f41898002 0x636000836c807f 0xdc20cec00119a1)) (q (w 0x4089419f8002 0x68600083768227 0xe320d2c0010649 0x41d041a78002) (w 0x6c600083a2835b 0xeaa068c00101a1 0x41da41b38002 0x1060008040836f)))) (q (q (q (w 0xfa20e0c00107ad 0x41f641c38002 0x2ee00080ba839f 0x9320e8c0010831) (w 0x408e41d78002 0x77600082ac823b 0x4920efc00104f5 0x409641258002)) (q (w 0x78e0008474825b 0xca0f2c0010ad5 0x40fe40338002 0x53e000814e83d3) (w 0x16720f5c001070d 0x40fd41ef8002 0x7ce00085d683e3 0xd720fbc001064d))) (q (q (w 0x40fa41f98002 0x46e000811a83eb 0xe120fdc00108fd 0x408b41fd8002) (w 0x7fe0008296822f 0x2aa094c0010251 0x420840ab8002 0x58e00081628407)) (q (w 0xfc2100c0010401 0x411642078002 0x600080e68417 0x26b2073c52510f9) (w 0x3c12107c48d0a56 0xa408d820f0a7a 0x43e362810e8237 0xa408d887310fa)))))) (q (q (q (q (q (w 0xa4107411b80e2 0x8465738c62841f 0x14f45158d5f01f9 0x4ee10d813a842f) (w 0x149c00d8029042d 0x21ca107c11b041e 0x39e014820f01ce 0xee409d8031009d)) (q (w 0x136c10d8685004e 0x28ba027c0fd0852 0x83c0738871021a 0x26b2073c0290236) (w 0x39c01489a70006 0x26fc0598436821b 0x1c4293801b0a7a 0x21f2038c10d01ce))) (q (q (w 0x39c03888770006 0x165c1488c6680e3 0x321c59b806f17d2 0x90c154813f039a) (w 0x24dc02f815f116e 0x5c01489891352 0xe2434283b903d2 0x14a44d7806b1e4e)) (q (w 0x262400180331b0e 0x2e6202fc0170052 0x1ae1dc81c90e0a 0x1e243b882d107b5) (w 0x11ec0358451107a 0x18b4315877508de 0x15bc2b183b90436 0x39e35488b680d7)))) (q (q (q (w 0x86c2948979010e 0xc4d3807100be 0x3e8a02fc029135a 0xee4136826500de) (w 0x361c02689af07e6 0x1360a381e90066 0x2bec21784331b8d 0x2b1c086c33716ae)) (q (w 0x15c444b804d0436 0x269c4d489370b8e 0xa44c481470006 0x26b402f8997002e) (w 0x3792026c0710052 0xb6441a805f93f2 0x27342ee83db08a2 0x1dd4237875508f6))) (q (q (w 0xee4316862b0ea2 0x8843b5411b8d0a 0x4ee1dc813f174a 0x187463d87151001) (w 0xe3c76e83c3041f 0x4ac369421793f2 0x3e1439483ff014e 0x3a45bb8d5b0de2)) (q (w 0x323419682170e96 0x3a2053c2210772 0x29c199817305e6 0xee42e38213020a) (w 0x260c00b89931386 0x27e46f2813b1496 0x20dc41d87710e26 0x46c628883d106a))))) (q (q (q (q (w 0xa449b856f0ac6 0x264c0cb89c30d0a 0xee42918983002e 0x13429280710a06) (w 0x11642b18c82814f 0x84c11185e9020a 0x5c4c980711386 0x18ac2288ba51306)) (q (w 0x3234628856f0ac6 0x1e0c4f98a1515c2 0x24dc29180a70efe 0x5c4c983b90052) (w 0x149403885031386 0x5c4c98f05009a 0x1d22053c04d0a4a 0xe3c76e8333041e))) (q (q (w 0xac27c410585e6 0x1d2c07480b90daa 0x4fc0e68d6518ce 0x290c35482230442) (w 0x1e1c38786f90e16 0x27cc66d866d0e22 0x27cc64684a70e12 0x215c46084a70e12)) (q (w 0x1b0c4e18afd1fd2 0x260c00b89930b42 0x23041db85250a46 0x264c4e58f050a4a) (w 0x1c449b8017014e 0x62a015c04d0a4a 0x3614144861f0202 0x170c0eb82db073e)))) (q (q (q (w 0x149401581e9137e 0x4b4017402b809a 0x2e6035854c814f 0x1c2463385971959) (w 0x129c0e6821505a6 0x40609f8b9d0c22 0x20d43c4805f0959 0xee40808451107a)) (q (w 0x24dc2b1856f0d0a 0x264c4e185030052 0x148c4c18087002e 0x1c4026802b0a4a) (w 0xc14291813080bf 0x1494015805f1396 0x2bea015c071009a 0x2d5c19b84331b8e))) (q (q (w 0x14e406e405f828e 0x35c208dc69f002e 0x1dc42b78de5020a 0x2b54110877f1046) (w 0x1f545ab8a230f9e 0x51c34283b90852 0x162c386857109b6 0x8bc0d541058c1e)) (q (w 0x106c1f982890072 0x80c705861f03c6 0x26fc2e181d71b0a 0x26844c18f05020a) (w 0x46c08789931386 0x24dc00b85c703d2 0xe6038804d0056 0x37202fc21b00bd))))))) (q (q (q (q (q (q (w 0xac00b80dd8d3e 0x261a082c04d0a72 0x267405c40db81b6 0x36c3428029126e) (w 0x17a05cc01700e2 0x136c807802712fe 0x5c2e380db0172 0x1a141dc8071126e)) (q (w 0x266c7d5843080bf 0x41406e800300be 0xe601580170072 0x2ddc0748c9f1645) (w 0xccc33382f31bca 0x1eec3e78771191a 0x277c3bf88230e12 0x88426d81471c96))) (q (q (w 0xe6c074405f8446 0x7341998dd115f6 0x88463340b9828e 0x42c30d846281bb) (w 0xe6c5788b37028a 0x51c2c6859301ba 0x17c05c866705ea 0x17e0a381cd076e)) (q (w 0x3e461381e30935 0xcdc5da8afb059a 0x1b0c0a385c700be 0x26fc44f88c1076e) (w 0x1b0c0008571080a 0x264c4e189a11396 0x7a400b84d30a72 0xb9c24481fa80bf)))) (q (q (q (w 0x1f3c3898df710ae 0x15c44df889f0faa 0x272c0a384db0002 0x43c4c989a11306) (w 0x432000c01700be 0xc1405989bf192a 0x270c4d089cb028e 0x400b85c71326)) (q (w 0x403c097405f8a72 0x2ce4d089831396 0xc4bb80d31335 0x197c34984928173) (w 0x15dc009863d0d6a 0x122463e89df0906 0x1ec58580ff09ae 0x2bec217843317ea))) (q (q (w 0x2e645ab8b9f0ede 0x15c444888b112d6 0x86c06d900f12fe 0x51c49b80170b8e) (w 0x13e42b78f9c81a7 0x288c10c8c8d1dde 0x164c2c68a4313e6 0x25443858709173e)) (q (w 0x21c45d8fff076e 0xf9460e843112fa 0x2e40a3831501a6 0x17c05980030d8a) (w 0x5c01580390002 0x60268071126e 0x3ffa015c09504f1 0x22ac21d803984ae))))) (q (q (q (q (w 0x219c51684db127e 0x14f40878945127e 0x25044a580030a4a 0xa400b8001127a) (w 0x1c7463d8dee8003 0x11bc179838f0786 0x41c14440298e0e 0x21b429e8982809b)) (q (w 0x1c6078802e80bf 0x2ec204ac5af1341 0x2ce07480dd085e 0x264c0878ccf1311) (w 0x5c06b80bb032e 0x7f40fc811703d2 0x57c78240b98002 0x7a41af822b01a7))) (q (q (w 0x40fe80fb03f2 0x3c9c2b380b881af 0x2e41af822b02be 0x7f407d81f903d2) (w 0x35c05c40e98002 0x264a05cc0e9021e 0x68c03c40d7802e 0x14944ca89890d0a)) (q (w 0x254c281905b1b0e 0x14a44ba8041131a 0x400b80d703be 0x3a60928f0480f3) (w 0x67c0ee8827036e 0x1e2078c00100f2 0x329a07fc9ad0ace 0x4165bb84af1956)))) (q (q (q (w 0xe3c59b8055190d 0x140c82d85c7020a 0x1044df868512da 0xb3c078887d0002) (w 0x158c2b780b905a6 0x166202ac8c100f2 0x15bc2b18eff194e 0x18ac50a8bc113b6)) (q (w 0xf8418d877f0f06 0x1e4281905b00aa 0x1044df868512da 0x2e4078887d0002) (w 0x15664b80ff0b5a 0xb5c42b84171e09 0x3fc03c841d0b42 0x2e400080551396))) (q (q (w 0x3e41038f8081e3 0xd12086c00101f6 0x43443e80b901e2 0x407f8527083a) (w 0x45e03c80551396 0x8141098bf306a5 0x2eac23286b91746 0x120408b870f075a)) (q (w 0x434291898301e2 0x1684361841d10fa 0x2e407d80ff0a4e 0x1544e5800100f2) (w 0x1e42958fa480ab 0x15bc08240f180aa 0x1042b389a7135e 0x77c6c380f100f2)))))) (q (q (q (q (q (w 0x416c16982cf00aa 0x3fe05c80010a06 0xe3c6438059166d 0x26bc34283bf01fe) (w 0x2e42e382d30ace 0x1540ef8d871c1e 0x10f202cc00100f2 0x3bfc4d389af0c56)) (q (w 0x1e0c5e08ca70ace 0x16444483bf15b6 0x416c0208d871c1e 0x15400081df0a06) (w 0x3e3c05c80f100f2 0x15602a852500f2 0xde02a80370919 0x227c1c481250191))) (q (q (w 0x77407d85711862 0x15400d80d710fa 0x3a40d840598002 0x35c43e80591396) (w 0x26ec63340598002 0xe3c1678429084a 0x30c462f88310736 0x136c05c885f0082)) (q (w 0x6c01b853900be 0x400b838100aa 0x1e429e8fa680f3 0xdc000805903be) (w 0x1661d68188806f 0x264c11480551341 0x110a03cc037002e 0x42548c1f04be)))) (q (q (q (w 0x18fc13340d78d86 0x110c12f88d30132 0x436184d30172 0x95c800409981ae) (w 0x3d1a06bc1411306 0x26408681e50fba 0x159c4d68f0501ae 0x268426d89cb137e)) (q (w 0x10400b80791326 0xdc0b580550002 0x2b540ca40798172 0x20f441b85690e26) (w 0x1a043628c631312 0x5c4c7898d130e 0x77c01b80550082 0x1061df800100f2))) (q (q (w 0x77c34086c50369 0x1e402a80410002 0xde01b80410452 0x40ef8017211d) (w 0x40ef81ba8083 0x40ef85671b0e 0xde03c80370082 0x322020c1db0295)) (q (w 0xdc45940558712 0xdc4604017802e 0x1a043628f8e80f3 0x403c81df006e) (w 0x1a2c1204001802e 0xde7168992802f 0x378c4c180750301 0x8c0b8851d0336))))) (q (q (q (q (w 0x1dfc38489cd094e 0x230409f8589195a 0x26844c989371296 0xba01bc9ad006e) (w 0xba01fc1b3007e 0x29203cc0eb01da 0x6da04cc0ed03e2 0x2645f9802f01d6)) (q (w 0x21f40c181f902c6 0xdc07d899300b6 0x26b44d080010d3e 0x158c2b78450806f) (w 0xf84063817480b7 0x32bc3bf87090b62 0xda05cc3b9195a 0x47405340379c4e))) (q (q (w 0x31e0008d3c814f 0x1fac1c7869b0509 0x20d464383c50abe 0xee42df81bd0d0a) (w 0x10c44c7809d1592 0x35e0638329126e 0x35a074ca4d1105 0xdc28f80370ace)) (q (w 0x6940f880d881af 0xcc0b180a702c2 0x147c06b8d3e81b3 0x35e34f803701b2) (w 0x1e0430c89f30051 0x11ec1ee8b370efe 0xa62b483c508de 0x262c4c783b90d0a)))) (q (q (q (w 0x36449b81970862 0x147c2b380010d3e 0x35c2bd85850b12 0x35c2c488ab006e) (w 0x35e01b869f01b2 0x14cc6ab8c3912ed 0x1dc43f080c905d6 0x20ec1c4838f0736)) (q (w 0xcc5648c87107a 0x254342899d12ae 0x161401440eb8772 0x39407585890af6) (w 0x1a144ce8957032e 0x41dc8999012a 0xb62014c037065e 0x2ae426087590522))) (q (q (w 0xeb451c808d187a 0xe241a588b5193a 0x324154822b0346 0x1a7c0728187003e) (w 0x1a144ce89570066 0x24fc19780fb012a 0x7e01b80d70052 0xdc00f851f199d)) (q (w 0xd3c11880788053 0x7c01480a881af 0x20d434d8402803f 0xee43428ac9190e) (w 0x109c24f83028053 0xe3c1cd869b18ce 0x16a054c3fd0b7e 0x18644f98a150276)))))))) (q (q (q (q (q (q (q (w 0xf7459b877f0f06 0xf141dc80290152 0x3644a080298d0a 0x21cc4d4895b0d3e) (w 0x25e428f89890a56 0x269c4d289970a52 0x3c9c00080370006 0xdc4cb851f1312)) (q (w 0x147c01b401f803e 0x2a60c18b0880b7 0xda06cc56702b9 0x2a400f40eb8a56) (w 0x2a6000805b01d6 0x26a44ad806b0a21 0x3ac439805b1312 0x2504035c21b0772))) (q (q (w 0xc05489a703be 0x269a076c01f006e 0xdc00180a900d6 0x91c074406b803e) (w 0x70409a84a502ea 0x404389a50426 0xe3c7b584c281d3 0x15bc2b18c6708de)) (q (w 0xefc1e582cf01e3 0x10b445b86851466 0x256c0748bd1084e 0xc4d385bf1352) (w 0xff400f8087006e 0x14a44bc8001134a 0x21cc076806b1282 0xdc02d898901d6)))) (q (q (q (w 0x86c2a540378152 0x265c0c1887080b7 0x400f80370aae 0xde00089b6803f) (w 0xdc00f87b716cd 0x61a035c01f047e 0x1362a480ab009a 0x26c5138d6f10ad)) (q (w 0x1f8466284f5009a 0x16044df8ac91076 0x6443e8143003e 0x1284665406b80d6) (w 0x16c416c8dcf1fba 0xa3c1588caf1416 0x11f41dc85c10172 0x24dc2c089c319fe))) (q (q (w 0x7c03581470652 0x59c3908b5080d7 0x416e81f901f6 0x7e407d80e5030e) (w 0x252c2b6889f0232 0x1ae34f806b0d8e 0x14dc43a87b710ed 0xc00f85811592)) (q (w 0x7c3dc806b0002 0x54c38e8c7a8153 0x1434237838f0786 0x26ac769862b17fe) (w 0x262c4c7827d0852 0x14fc2b389750862 0x27e456a85691612 0x2b242b68835106e))))) (q (q (q (q (w 0xca449b86850b02 0x7a055c01f0002 0x1ac05480ab0f72 0x3fc43db8c0c8153) (w 0x219c01080ab81f6 0xc2c0887510ee 0x8629b80010066 0x8ac28680610695)) (q (w 0x6942148187026a 0x26c44a1897b01f6 0x18600080e50d3e 0x196c0ab861508a5) (w 0x23425b86290e6a 0x16fc1bd8a6f04fa 0x24dc4a389451276 0x22046c6850b02))) (q (q (w 0x2ae40e880d10c2a 0xd2c13583ad00ba 0x2340d2822b0e42 0x61c06482dd0712) (w 0x3940b5869f0132 0x26000858100c2 0x23413e855f09bd 0x24dc4a2893b07e6)) (q (w 0x15a400480fb020e 0x14cc019800300c2 0x403240098b02 0x11c3fc8e3e80c3) (w 0x276c03c8733106e 0x157c1d6816d0eea 0x10a47f8837b0b7e 0x2234448889b113a)))) (q (q (q (w 0x3ec03085690ada 0x160429980090d9e 0x8434280330006 0x26054806b003e) (w 0x2ae41f9872116c1 0x3ec1c4812102be 0xdfc0e388e08043 0x11a4135842105ce)) (q (w 0x63c23c81890462 0x3240d681f50176 0x12dc01080bf0292 0x276c41d87e10b62) (w 0x3ec019801f0b02 0x322010c0011126 0xd2c053822b02be 0x224c01083ad0312))) (q (q (w 0x159c07a80fb0066 0x5ac281856d1a7e 0x24000801f01b2 0x280a004c06b0152) (w 0xec6be81cf02f6 0x59c106800f0086 0x252c07d81dd0386 0x4cc2b6889f0962)) (q (w 0x427a801f10fa 0x31bc2ea400f8012 0x2c8c283807b0cd2 0x31c42d8849d03b6) (w 0x1c1c0678b771d92 0x1c4c3f58ad50fc2 0x157c1c4838f0d36 0x20f441a88371076)))))) (q (q (q (q (q (w 0x15a427a89db190e 0x325c3428a330b02 0x252c07d89c312da 0x15b444f80e50f72) (w 0x86000844d136e 0x1fb201dcb311f51 0xec0108983010e 0x25b44e189b71466)) (q (w 0x400f86850b02 0x3e08c8009001e 0x832010c1670419 0x10e0d2816717da) (w 0x382023c533001d 0x13d4001801f0a6e 0x219c055886c80c3 0x56c29b887510ee))) (q (q (w 0x7c2c0804700c2 0x400780030012 0x251c0888944808f 0x1863dc89371276) (w 0x223444d889d0221 0x632032c56d1122 0x77c03280e50086 0x5ac299806101f6)) (q (w 0x7c281869f008e 0x400780030012 0x1f8467d80c2801f 0x20ec3c48ad50ff2) (w 0x157c6fe883d106e 0x159c4c789530862 0x31c2b48a330076 0x24342801f0b02)))) (q (q (q (w 0x62403c4009801e 0x8840818a00801f 0x150c0a2907d0e12 0xee0a384291446) (w 0x10e00483af003d 0x11e0048747003d 0x18607d80d70349 0x22dc07c80550391)) (q (w 0x1c24030813502e2 0x14cc4bc80470efe 0x7c281848d0d3e 0x3ec0048003134e) (w 0x33544ed404783be 0x5441a783ad0426 0x2a5c0ef80fb026a 0x413c4bc4055942a))) (q (q (w 0x10c4a080470a66 0x12344d68003134e 0x10e004801f0a06 0x136c2818bd50919) (w 0x2400f80431312 0x266429289b68013 0x21d200fc0010012 0x10e00080090a7a)) (q (w 0x262c26d8c451171 0x10c00486850a5e 0x7e000801f136e 0x22021c5270011) (w 0x6c021887d0a4a 0x11e29180088087 0x7c00485ad0051 0xa60218329126e))))) (q (q (q (q (w 0x12ec15582d518cd 0x3fa410f8b9d0c22 0x270c194893710ae 0xff4460813f039a) (w 0x1da032c9831326 0x2bc4384839b142a 0x1ae3428bc702e2 0xa2400981930351)) (q (w 0x196c31d863902be 0x96426882a7015a 0x40e282e709ae 0x27e450a81d480ef) (w 0x129c308870b0e12 0x1ee09f8685003e 0x3e403d806f00ed 0x26fc03280c500d6))) (q (q (w 0x2428d89930052 0x7c02389831386 0x230409f81cd0772 0xad41cc40658086) (w 0x321c2b985650c32 0xe7459b80670ef6 0x4fc0e68065113e 0x7c34280431182)) (q (w 0xee44e18329126e 0x24dc080899280cb 0x230419480871386 0x19e02180090a36) (w 0x192035c9c9160d 0x1494023898300ce 0x3dc01740658012 0x58c05381f917e6)))) (q (q (q (w 0xf7469c816e80cf 0x3547f4838902be 0x29c03381f10056 0x7e40b18047192e) (w 0x3282015c0090d3e 0x2b8423780678976 0x2e9c3c1813d1ed6 0x2bf442b8dd71726)) (q (w 0x1de4b685630ade 0x28545708067196d 0x1f243bf8783056a 0x7c16b854f1bae) (w 0x17d43844067877e 0x1ee4c184810e16 0x2c2003c1c5000d 0x2e9c033810b0b2e))) (q (q (w 0x10c00485ad1726 0xb3c0254067877e 0x25b4261834500f6 0x12e1df8983010e) (w 0x2b8435384a11941 0x33ec3bf8783142a 0x4f476080f116ee 0xefc3428a33010e)) (q (w 0x17342508ce080f7 0xff40ba821f0e12 0xb3c318408d803e 0x234760807b1dfe) (w 0x1ee1df8087003e 0x165c2e680b1043d 0x19c025810b00f6 0x242d685630ade))))))) (q (q (q (q (q (q (w 0xff4021808712da 0x7c3428a331306 0x146c4c9802b008e 0x252c82d80430012) (w 0x22015c8c100ca 0xd1c44f404386de 0xac021889e808f 0x261a015c0090a4a)) (q (w 0x14e429789770052 0xac4d08095133a 0xa6015893f0012 0x268401486c502c9) (w 0x22014c0090056 0x13ca015c87d0a62 0x30c479c8113005a 0x2b5402f88cd13be))) (q (q (w 0x20d441b853b1486 0x23042ca857118aa 0x136c43e801f0012 0xae01589930052) (w 0x252c016c4b10051 0x39444f404383f2 0x13b41c4839d0192 0x10c016894b01f6)) (q (w 0x136c7d6402d8052 0xac342802d1326 0x14b4004402d8052 0x3d6c38490010087) (w 0x264a025c8c10282 0x12e460804b0452 0x8600080210149 0xac016804b0051)))) (q (q (q (w 0xb64b281748057 0x12e004810f0055 0x196004852f0055 0x19e00485390055) (w 0x2b045f78d691591 0x1fac4fc88391bca 0x1fdc3fd87890ee2 0x400c10d83c50ffe)) (q (w 0xa4218898f0b7e 0x1ee1dc801f0d0a 0x22ec027860700b5 0xc014807b0e1a) (w 0xac004806700be 0x2403280530096 0x2332027c9370056 0x15c40f38a43033a))) (q (q (w 0x400c0e5859f0fee 0x86c10888b080a7 0x2241dc800312fa 0x30449d405b8006) (w 0xc014804300b6 0x10e027804b0056 0x2e4c2bb8afd1099 0xc4be80a10c1e)) (q (w 0x12c004802b0d8a 0x16e1dc8029028e 0x162c11d856f00c5 0x2a0c30783e51742) (w 0x7c02d900f00f6 0x19c02789370096 0x3dba02dc0290086 0x72c3de856f004e))))) (q (q (q (q (w 0x24ec4a28b6509b6 0x1a1402d893d128e 0xa400f804300ce 0x24dc025802b0006) (w 0x2332013c001009e 0x1540db87bb01f2 0x28bc2df81cb026a 0x7c00485ad10ee)) (q (w 0x10e01481df0006 0x3d426d853d1806 0x140c004852f0a72 0x401480270056) (w 0x410c02a879c809f 0xff401485bf0396 0x221402788bb003e 0x14f402580030086))) (q (q (w 0x14bc29c80f509b6 0x9c01585030012 0x762004c0010052 0x5c01f401f8d8a) (w 0x3ec00181890696 0xcc00c401783be 0x9e1668dac8033 0x38742a9877f1c35)) (q (w 0x602014c3b70b06 0x154c3848de30046 0x51c2c180291c3a 0x41f44d688c10053) (w 0x21f429081188057 0x149c4d6403f9342 0xfe43e89a1007e 0x2c52021c51d1341)))) (q (q (q (w 0x1eaa025c6190736 0x10c08c404f871e 0x10c29189ac8087 0x130408440439342) (w 0x352466640558106 0x15402dc75319ae 0x4fc4e68dad0736 0x252c4e188c1009e)) (q (w 0x10c01b89831342 0x88c0c04055807e 0x2f240b88023191a 0x2f04460813f076e) (w 0x1543bf878313e6 0xfc4a5893709ea 0x1566628119032e 0x3c2031c9a10272))) (q (q (w 0x1aa410f82230976 0x4fc4e180830b96 0x16c4e6839b076e 0x24dc6d689cd0736) (w 0x18c4c983fd1386 0x7340218983006e 0x16e4a5803f027e 0x317432a8ed301b9)) (q (w 0x2a5c4fc8ae11792 0x1dfc3c0878313e6 0x24dc09f81cd00b6 0x16844a589c30b7e) (w 0x264c1fe803f1342 0x10c4c1803700c6 0x1544d689cb0d86 0x21f2021c8c10012)))))) (q (q (q (q (q (w 0x14ec27880558a6a 0x884142405b90fa 0x51437487e90d36 0x387425a855f039a) (w 0x10a42df8153076e 0xdc49b88c100c7 0x16c4c1894b1386 0x357c0e540658086)) (q (w 0x1944d685311326 0x21f44a58043006e 0x412a02dc05b1306 0xa42c1822316fa) (w 0x24dc296802a80cb 0x13d4021894b00b6 0x32246a184628057 0x15bc3888b0b0046))) (q (q (w 0x2cc5c08b570ede 0xedc0a381cd0096 0x264c4e1893700cf 0xdc4a580430056) (w 0x112015c8c100b6 0x41f40a381cb0076 0xedc21485430442 0x10c02d89c3126e)) (q (w 0x252c01b802b1306 0xde004817e8057 0x1b8a015c02b1181 0x1201dc02f02f2) (w 0x160fc80fb079e 0x52201dc0790075 0x1741f781f50692 0xec118834f0696)))) (q (q (q (w 0x7e407d8099030e 0x2fcc1ef403b800a 0x272c0fc81f503e2 0x57c06a40438012) (w 0x16e7828045814e 0x7e44d081630086 0x272c01d8993000a 0x242f385c50056)) (q (w 0x69c78240438002 0x7e441381f303ea 0x171401d8993000a 0x400489cb0bce) (w 0x1ec069812880f7 0x264c00281f910fa 0x171401589cb0076 0x1ee00080090bce))) (q (q (w 0xd3c0fa82310089 0x140fc80fb03e6 0x7d41f982628107 0x2441a583cd07de) (w 0x260c0fc80fb0462 0x264c4db80430396 0x171401589cb0076 0x22600080090bce)) (q (w 0x7d41f781eb0511 0xbc022814f01de 0x57c04180892126 0x5040b58503000a) (w 0xac0fc89cb1182 0x3c14004804300f6 0xac4e5803b1326 0x400485e70b8a))))) (q (q (q (q (w 0x340f8805a8087 0x264c0fc80050086 0x171401589cb0076 0x1600080090bce) (w 0x172c0278d651a5d 0x15f42c387110f0e 0x3609f85a91bee 0x1d466180e30301)) (q (w 0x342c59f872300fa 0x1d4c66682ab0ede 0xf740278dad0736 0x230400683b7027e) (w 0xae49b89c31296 0x35fc22380df1a05 0x17ec689803d0302 0x8c109819100de))) (q (q (w 0x2f0419b8171094e 0xac3bf878313e6 0xedc006885705ce 0x270c49b88c1027e) (w 0x65c27a86371296 0x26b428e898301ca 0x26fc4e589a10932 0x3314004803f000a)) (q (w 0x272c4d08499135a 0xdd40048005137e 0x144df8499135a 0x3600489cb1342) (w 0x344c460842316d1 0x215c08f84c104b6 0x25c047809b005e 0x644a589cb009a)))) (q (q (q (w 0x26fc02a898310fa 0x3314004800d000a 0x129a015c0050286 0xa470e87090092) (w 0xee46080298b06 0x252c006802b09ea 0xae0028143126e 0x26b401ec53110f9)) (q (w 0x3fa418b403f8056 0x197c29682cd05ce 0x1b0c77880151182 0x144df894b0c6e) (w 0xac4d6800d1396 0x227a01fc009007e 0x41340cc81ef024a 0x15dc1fc853b1306))) (q (q (w 0x54c1db8dbb1e12 0x5437988c10896 0x26dc31b86c31de2 0x26b44a589cb137e) (w 0xfc00284310056 0x21f400c800d0a06 0x3eba00cc0090002 0x112c35a84910aee)) (q (w 0x3bc400a8c950aaa 0x272c4df86370d86 0x252c00c802b135a 0x24000800d000a) (w 0x15bc6a185f0801b 0x1dfc46889ef1446 0xd2200cc14709b6 0x47c03f802f00ba))))))))) (q (q (q (q (q (q (q (w 0x26fa015c1f901f6 0x1400689cb0416 0x2ce44d740058012 0x2443f80050a7a) (w 0x3600280331b0e 0xbe00480350009 0x10a42a180370015 0x147c4d18147005e)) (q (w 0xc4e089370066 0x344a689b9000a 0x4004899500a2 0x2e00280331b0e) (w 0x2a017c0331b0d 0xcc7c840358ace 0x269201bc0090002 0x2400089b91c32))) (q (q (w 0x268c03388c2807f 0x24dc00189c71382 0xfc294800d0016 0x240028033006a) (w 0x265c03388b68087 0x10c70c89a71352 0xcc0018529007e 0x1401a800b126e)) (q (w 0x19c458403f801a 0x25f44bf852512ee 0xc01f897912f6 0xd4006800b126e) (w 0x145168001000a 0x16d44d1403f806a 0xc4e089af0a4a 0xdc0198d870012)))) (q (q (q (w 0xfc00480331af2 0x14006800b006a 0x584015800e8017 0x265402880610132) (w 0x1400580fb0066 0x140198d870012 0x3427a8b18801b 0x36002802f0012)) (q (w 0x26bc005801f0009 0x140178009001a 0x242ec887e800b 0x3629989ac8017) (w 0x6e46c184a30989 0x27bc2b487250fb2 0x5042af85090f9e 0x400281830b06))) (q (q (w 0x8c0c084e301c6 0x270c7648b551e8e 0x60c0a0853312da 0x3e00080051452) (w 0x157c6e7849d06e5 0x1f944f481591b06 0x1c4438989ef0f0e 0x60c2c1800f0e12)) (q (w 0x14cc4b689c31452 0x65c4608001000a 0x3e2998cc50a66 0x3940108bed036d) (w 0x36007800c803f 0x60c4a780651161 0x28a449d8001000a 0x344c1802512f2))))) (q (q (q (q (w 0x77c07d801e801f 0x3c559801f800a 0x25e44c181830a06 0x14514816b001a) (w 0x3e296800d8002 0x3c006852f1305 0x262403288b2801b 0x59429c809d127a)) (q (w 0x10c44a989750d7e 0x28a40068993132a 0xc4e5400d8012 0x11340058183062a) (w 0x14004894d135e 0x164261400b8002 0x5841c480f900f2 0x21fc04389cb0296))) (q (q (w 0x2c00280090386 0x2e004800d00a2 0x24c04580710041 0x38c2007c005030a) (w 0x270c4a588c1024e 0x21da010c0050a6e 0x147c001801b00c6 0x21cc433885d10fa)) (q (w 0x217c010887510f2 0x227a010c00d0002 0x26fc2b686db02be 0x7dc00d85831fe2) (w 0x23044d689b707de 0x7740ff8537053e 0x8e00080fb0386 0x21f428f801f157d)))) (q (q (q (w 0x34010802310e6 0xec4a5400b8016 0x40028183126e 0xa480788ba8043) (w 0x8e00080050306 0x8c4a185511289 0x60c22780210006 0x2449b800d010e)) (q (w 0x404a010c0050002 0x25044d680e70006 0x1400680870042 0xb3c72440218016) (w 0x27240ac855f088a 0x12fc5d587870fca 0x172438787110e26 0x25b44608db50d1a))) (q (q (w 0x60c04389c3136e 0x2882011c001000a 0x22b445c855f05ee 0xb3c3d084290f22) (w 0x27bc26183e118b2 0x1c443c38709152e 0x5dc38787a30c6a 0x400480870306)) (q (w 0xeb40b680f9000a 0xc0ef801f002e 0x140c07d816b0046 0x5e00080050306) (w 0x147c4cb81410aa1 0x26b445b8003134e 0x21c00b89a512b6 0x8400280010012)))))) (q (q (q (q (q (w 0xcc2005c00d0016 0x93c33681e11ab2 0x1b5407982d1139e 0x1e9458580311d26) (w 0x1ff454b87710e82 0x10a40a681550ffe 0x264c72980fd2006 0x86c4c58953131e)) (q (w 0x5e00080050862 0x4002900f0305 0x60a00bc431002e 0x24f40ae80f50a06) (w 0x2c4c98989002e 0x14000800d089a 0x5e03489928017 0x2c00b852f0079))) (q (q (w 0x19c41d68114802f 0x7e31b8dbb0d76 0x2c4ca852f1395 0x21c35440218012) (w 0x25445a80050436 0x7a011c51b127e 0x2544384857713e6 0x21c4df88c102ea)) (q (w 0x7e002900f028e 0x20cc335900500d5 0x1c3c3f589f31756 0x1aa46da870b0e12) (w 0x7c00188bb1362 0x403c1f286c3010e 0x452012c001000a 0x10ec2a8402993e6)))) (q (q (q (w 0x250c4a58003128a 0x21c28d8023004a 0x40048005126e 0x24f429280da8047) (w 0x113401189930862 0x2c0108017001a 0xb342384023800a 0x26fc0f68550804b)) (q (w 0x14bc4db896d010e 0xae0048001000a 0x8e439e8025091d 0x19c43398ea70426) (w 0x1aec78480130aee 0x18dc07d86c30196 0x215a012c0051de2 0x1cc27280cf2046))) (q (q (w 0x33a017c00501ca 0xa8c1528a8d00f2 0xb34238865d0026 0xbc44f839d07b2) (w 0x3ec3618dbb0ce2 0x3bc400a86370a5e 0xd040368078805f 0x28c0a480cf0426)) (q (w 0x124c1c182750e7a 0x11c421180b5059a 0x15dc12f801d037e 0xeb41e683ef005e) (w 0x27bc5d58787004a 0x1c2438787110e3e 0x18dc46081411b6a 0x14bc28d89a10056))))) (q (q (q (q (w 0x5c043816b089a 0x2c01086c3001a 0x5e002802301f6 0x5c4c9852501e9) (w 0x2c006844d0046 0x3627a800b8002 0x2a00bc0091395 0x864d6801d8ace)) (q (w 0x3992011c9830a46 0x19c4df8019004e 0x260c4b689b71386 0x325446080010016) (w 0x26844c1853b10fa 0x33b438340199296 0xeec2c9858d03c2 0xb412a870b0762))) (q (q (w 0x20416b8b551726 0x96002800b0282 0x8dc0d782df02bd 0x284c057806f01f2) (w 0x13942bb825f005a 0x270c0128857038a 0x23040a0896d136e 0x2c29d887d1342)) (q (w 0x18dc04240258002 0x4636184d30022 0x444df80251e09 0x8c01089830032) (w 0x1da008c00b002e 0x2c4db89c3076e 0x21f44608001000a 0x1b0c2d080110a4e)))) (q (q (q (w 0x3c1400b894b0042 0x270c03b40198016 0x4002800b136e 0x80420f8f408047) (w 0x168423286b9099e 0x96000800d0d86 0x230401283ad0045 0x149c20e887d008e)) (q (w 0x4422686c30032 0x3400b80210b42 0x89c2de90048033 0x1e044f980290fd6) (w 0x8da011c0050efe 0xb3432e82a7001e 0x8c6eb83e110ae 0x1b0c4db89c30096))) (q (q (w 0x3bc400a8637024a 0xedc0a98c2b137e 0x44a589a109b6 0x64008800b000a) (w 0x3e4608021002e 0x1b0c007801f10f9 0x4400c89a10042 0x167a007c0171296)) (q (w 0x76c0d089bf0426 0x53c0d388271b76 0x26dc2218277016e 0x4005812503ba) (w 0x209c7a085d2802b 0x97c2678123083e 0x3ec22681dd002a 0x1514000800d0d86))))))) (q (q (q (q (q (w 0x3c00689a1089a 0x4400c80170042 0x2a007c00b1e0a 0x16e2008c0051f9a) (w 0x290c3d188cd0ac6 0x87c385870f090e 0x340048b18802b 0x5e0078009098e)) (q (w 0x144bc818310d9 0x3461940198002 0x250410d80e6803f 0x7c0c18087134e) (w 0x14a429580190006 0x6600080050a06 0x6200fc0730081 0x149400b800f02fa))) (q (q (w 0x22240054017801e 0x14fc61940198012 0x42010c00d001e 0x265c4d488b7076e) (w 0x24dc00b8021003a 0x3c00c86bf02ca 0x340078003026e 0x8400e89408043)) (q (w 0x3c00c86bf02ca 0x2c00b80bc8033 0x3400c801715de 0x266429c80568033) (w 0x6400780170036 0x5e000800b000a 0x21d4807853912f5 0x3c00189b10a7a)))) (q (q (q (w 0x1400080170032 0x6429c800e8037 0x6429e800e803b 0xca449b80528043) (w 0x8e002800b0436 0x25fc458896b0021 0x24dc00c801d00be 0x5c00d80230652)) (q (w 0xf9404f801a8023 0x4400c853d10ee 0x1400b800f0006 0x744be401b8016) (w 0x3c00180110036 0x22e40a080388023 0x14f400e887512f6 0x5c26d8019001e))) (q (q (w 0x6e0058001000a 0x217407c8ff30199 0x4d42b18169036e 0x56c43388790396) (w 0x6400786c500be 0x6c008801d0042 0x34002800b002e 0x72c21481d2801b)) (q (w 0x26144aa80fb03be 0x240058005129a 0x91c79e40098002 0x1a6c3c487eb07c6) (w 0x2f445fe87a70f3e 0x10a41fe808716b6 0x5c006801b0b7e 0x84104800b000a))))) (q (q (q (w 0x1a011c017003a 0x15dc0098a1301f2 0x71426b8afd06ae 0x1e00580050912) (w 0x15dc12a801f07e9 0x23c4426802d05ae 0x24ec0ef80fb000e 0x3c3628011003a)) (q (w 0x2c00280170032 0x2401181cb1f2a 0x6c00e8021001a 0x2c00b8011001e) (w 0x50400a8ffe800f 0x25f41fe80871176 0x26c429e88770a72 0x5c003896307ca))) (w 0x2c00c800f0006 0x1000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h46 h52 h56 h58 h59 h62 h64 h79 h108 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,Z1728,(R Z2646 u123 123)⟩,⟨⟨Z158,(R Z3940 u79 79),Z158,Z158⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,(R u121 Z1280 121),(R (R Z2168 u110 110) u122 122),Z3417⟩,⟨⟨(R u108 Z607 108),Z4109,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u85 Z1488 85),Z2388,Z3615⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z954,Z1763,(R u120 Z2792 120)⟩,⟨⟨Z191,Z3960,Z191,Z191⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z495,Z4037,Z495,Z495⟩,(R Z1337 u122 122),(R u108 Z2253 108),Z3463⟩,⟨⟨Z700,(R Z4130 u60 60),Z700,Z700⟩,Z1532,Z2414,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3897 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,Z985,Z1808,Z2849⟩,⟨⟨Z332,(R (R Z3978 u60 60) u79 79),Z332,Z332⟩,(R u85 Z1159 85),Z2029,Z3296⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,Z1373,(R u108 Z2271 108),Z3515⟩,⟨⟨Z814,Z4153,Z814,Z814⟩,Z1565,Z2511,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3921,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R u108 Z1849 108),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R u57 Z2076 57),Z3336⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,Z1434,(R u46 Z2333 46),Z3568⟩,⟨Z896,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2591 u116 116) u122 122),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,Z930,Z1735,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z164,Z3944,Z164,Z164⟩,(R u85 (R Z1075 u69 69) 85),(R u46 (R u37 Z1910 37) 46),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z473,Z4022,Z473,Z473⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨⟨(R Z640 u5 5),Z4115,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1500,Z2392,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,Z962,Z1773,Z2806⟩,⟨⟨(R Z272 u5 5),(R Z3964 u79 79),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1129,(R u37 Z1972 37),(R Z3237 u59 59)⟩,⟨⟨Z499,Z4041,Z499,Z499⟩,Z1341,(R u108 Z2257 108),Z3491⟩,⟨⟨(R Z720 u110 110),Z4135,(R Z720 u110 110),(R Z720 u110 110)⟩,(R (R Z1550 u96 96) u126 126),(R Z2430 u79 79),Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3901,(R u1 Z89 1),(R u1 Z89 1)⟩,Z992,Z1813,(R u120 Z2889 120)⟩,⟨⟨(R Z374 u16 16),Z3983,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1170 85),(R u120 Z2043 120),Z3317⟩,⟨⟨Z524,Z4060,Z524,Z524⟩,Z1384,(R u108 Z2275 108),Z3522⟩,⟨⟨Z830,Z4161,Z830,Z830⟩,Z1573,Z2548,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u116 116),(R Z1867 u116 116),(R u57 Z2926 57)⟩,⟨⟨Z429,Z4001,Z429,Z429⟩,(R Z1229 u96 96),(R u121 Z2096 121),Z3341⟩,⟨⟨(R Z563 u79 79),Z4093,(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1441 u96 96),(R u62 (R u46 Z2343 46) 62),Z3574⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),Z2613,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,Z934,Z1754,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z177,Z3949,Z177,Z177⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u121 Z3143 121)⟩,⟨⟨Z479,Z4026,Z479,Z479⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2201 108),Z3437⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,(R u62 Z1507 62),Z2399,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z1783,Z2826⟩,⟨⟨Z291,(R Z3969 u79 79),Z291,Z291⟩,(R u21 Z1133 21),(R u101 Z1995 101),Z3251⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,(R (R Z1363 u28 28) u59 59),(R u108 Z2262 108),Z3501⟩,⟨⟨Z740,Z4141,Z740,Z740⟩,(R u32 Z1556 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3908,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1013 u28 28) u52 52),Z1825,(R u120 Z2900 120)⟩,⟨⟨Z393,Z3989,Z393,Z393⟩,(R u32 Z1190 32),(R u120 Z2053 120),Z3322⟩,⟨⟨Z530,Z4080,Z530,Z530⟩,(R Z1392 u123 123),(R u37 Z2287 37),Z3540⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1600 u79 79) u96 96),(R (R Z2563 u52 52) u58 58),Z3742⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,(R u21 Z1050 21),(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),Z4005,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1245 57),(R u121 Z2109 121),Z3378⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4101,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u21 Z1455 21),(R u62 (R u46 Z2348 46) 62),Z3579⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u52 52) u59 59),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,Z944,Z1758,(R u62 Z2771 62)⟩,⟨⟨Z183,Z3953,Z183,Z183⟩,(R u85 Z1103 85),(R Z1957 u110 110),(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z486,(R Z4031 u60 60),Z486,Z486⟩,Z1325,(R Z2222 u123 123),Z3446⟩,⟨⟨(R u46 Z678 46),Z4125,(R u46 Z678 46),(R u46 Z678 46)⟩,(R u32 Z1514 32),Z2404,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,Z1797,(R u120 Z2838 120)⟩,⟨⟨Z309,(R Z3973 u79 79),Z309,Z309⟩,Z1154,Z2016,(R Z3260 u123 123)⟩,⟨⟨Z515,Z4052,Z515,Z515⟩,(R Z1367 u59 59),(R u108 Z2266 108),Z3509⟩,⟨⟨(R Z746 u16 16),Z4147,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u32 Z1560 32),(R u108 Z2479 108),Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1017,(R (R Z1842 u44 44) u52 52),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z403,Z3993,Z403,Z403⟩,(R Z1205 u56 56),Z2064,Z3327⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,Z1424,(R u101 Z2322 101),Z3551⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2577,Z3758⟩⟩,⟨⟨⟨Z152,Z3934,Z152,Z152⟩,(R u85 Z1061 85),(R u101 Z1894 101),(R u121 Z2943 121)⟩,⟨⟨Z459,(R Z4011 u60 60),Z459,Z459⟩,(R u121 Z1268 121),(R (R Z2141 u44 44) u58 58),Z3395⟩,⟨⟨(R u108 Z595 108),Z4105,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u85 Z1481 85),Z2383,Z3596⟩,⟨Z922,Z1723,(R (R Z2641 u116 116) u123 123),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,Z927,Z1729,Z2700⟩,⟨⟨Z159,Z3941,Z159,Z159⟩,(R u85 Z1068 85),Z1905,Z3105⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,Z1282,Z2170,Z3420⟩,⟨⟨(R u108 Z609 108),(R Z4111 u60 60),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u85 Z1490 85),Z2389,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,Z1765,(R u120 Z2795 120)⟩,⟨⟨Z192,(R Z3961 u79 79),Z192,Z192⟩,(R u85 Z1109 85),(R u37 Z1962 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,(R Z1338 u122 122),(R u108 Z2254 108),Z3465⟩,⟨⟨Z705,Z4132,Z705,Z705⟩,Z1543,Z2416,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,Z988,Z1809,Z2858⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3980 u79 79),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1166 85),(R Z2032 u56 56),(R u120 Z3298 120)⟩,⟨⟨Z520,Z4057,Z520,Z520⟩,Z1375,(R u108 Z2272 108),Z3517⟩,⟨⟨Z816,(R Z4156 u60 60),Z816,Z816⟩,Z1566,(R u121 Z2516 121),Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3922,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1036,(R u108 Z1853 108),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z411 1),Z3998,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1221 120),(R u57 Z2080 57),Z3337⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,Z1435,(R u62 (R u46 Z2335 46) 62),Z3569⟩,⟨Z897,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2592 u122 122),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,Z1737,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z172,Z3945,Z172,Z172⟩,Z1076,(R u37 Z1911 37),(R u57 Z3117 57)⟩,⟨⟨Z474,Z4023,Z474,Z474⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨⟨(R Z642 u5 5),Z4116,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1501 32),Z2394,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,Z967,Z1774,Z2823⟩,⟨⟨Z284,(R Z3965 u79 79),Z284,Z284⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z3240⟩,⟨⟨Z501,Z4042,Z501,Z501⟩,Z1352,(R u108 Z2259 108),Z3495⟩,⟨⟨(R Z721 u110 110),Z4136,(R Z721 u110 110),(R Z721 u110 110)⟩,(R (R Z1552 u96 96) u126 126),(R Z2432 u79 79),Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3905,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,Z1814,(R u120 Z2893 120)⟩,⟨⟨(R Z375 u16 16),Z3984,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1180,(R u120 Z2045 120),Z3318⟩,⟨⟨Z525,(R Z4062 u60 60),Z525,Z525⟩,(R Z1389 u123 123),Z2276,Z3524⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1579,Z2551,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3927,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u116 116),(R u37 Z1878 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u121 Z2100 121),Z3351⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,(R Z1445 u96 96),(R u46 Z2344 46),Z3575⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,Z1755,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z178,Z3950,Z178,Z178⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R u121 Z3144 121)⟩,⟨⟨Z480,Z4027,Z480,Z480⟩,Z1315,(R u108 Z2203 108),Z3439⟩,⟨⟨Z654,(R Z4121 u60 60),Z654,Z654⟩,(R u32 Z1511 32),Z2400,Z3641⟩⟩,⟨⟨⟨Z61,Z3881,Z61,Z61⟩,Z971,Z1785,(R Z2829 u56 56)⟩,⟨⟨Z293,(R Z3970 u79 79),Z293,Z293⟩,(R u21 Z1140 21),(R u101 Z1996 101),Z3257⟩,⟨⟨Z505,(R Z4047 u60 60),Z505,Z505⟩,(R (R Z1364 u28 28) u59 59),(R u108 Z2263 108),Z3505⟩,⟨⟨Z742,Z4142,Z742,Z742⟩,(R u32 Z1557 32),(R u108 Z2466 108),Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3909,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1014 u28 28) u52 52),Z1831,(R u120 Z2901 120)⟩,⟨⟨Z400,Z3990,Z400,Z400⟩,(R u32 Z1193 32),(R u120 Z2054 120),Z3323⟩,⟨⟨Z531,Z4081,Z531,Z531⟩,(R Z1393 u123 123),(R u37 Z2291 37),Z3545⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1602 u79 79) u96 96),(R (R Z2565 u52 52) u58 58),Z3749⟩⟩,⟨⟨⟨Z149,Z3931,Z149,Z149⟩,(R u21 Z1052 21),(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),Z2112,Z3384⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4102,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1470,(R u62 (R u46 Z2349 46) 62),Z3589⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),(R Z2620 u59 59),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,Z1760,(R u62 Z2773 62)⟩,⟨⟨Z184,Z3954,Z184,Z184⟩,(R u85 Z1104 85),Z1958,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z488,Z4033,Z488,Z488⟩,Z1328,(R u108 Z2250 108),Z3447⟩,⟨⟨(R u46 Z690 46),Z4126,(R u46 Z690 46),(R u46 Z690 46)⟩,(R u62 (R u32 Z1515 32) 62),Z2406,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,Z1798,(R u120 Z2839 120)⟩,⟨⟨Z319,(R Z3974 u79 79),Z319,Z319⟩,(R u85 Z1156 85),Z2018,(R Z3262 u123 123)⟩,⟨⟨Z516,Z4053,Z516,Z516⟩,Z1369,(R u108 Z2267 108),Z3510⟩,⟨⟨(R Z747 u16 16),Z4148,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u32 Z1561 32),(R Z2485 u110 110),Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1018,(R (R Z1843 u44 44) u52 52),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z404,Z3994,Z404,Z404⟩,Z1214,(R u57 Z2067 57),Z3328⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,Z1428,(R Z2325 u110 110),Z3563⟩,⟨Z883,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2586,Z3759⟩⟩,⟨⟨⟨Z155,Z3935,Z155,Z155⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u121 Z2944 121)⟩,⟨⟨Z460,(R Z4012 u60 60),Z460,Z460⟩,(R u121 Z1271 121),(R u108 Z2145 108),Z3401⟩,⟨⟨(R u108 Z598 108),Z4106,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u85 Z1482 85),Z2385,Z3610⟩,⟨Z923,Z1724,(R (R Z2642 u116 116) u123 123),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,Z928,Z1732,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z160,Z3942,Z160,Z160⟩,(R u85 Z1069 85),(R u37 Z1906 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z471,Z4020,Z471,Z471⟩,Z1288,Z2188,Z3424⟩,⟨⟨(R u108 Z611 108),Z4113,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u85 Z1493 85),Z2390,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z957,Z1770,Z2798⟩,⟨⟨Z193,(R Z3962 u79 79),Z193,Z193⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,(R Z1339 u122 122),(R u108 Z2255 108),Z3467⟩,⟨⟨Z708,Z4133,Z708,Z708⟩,(R (R Z1548 u96 96) u126 126),Z2420,Z3658⟩⟩,⟨⟨⟨Z87,Z3899,Z87,Z87⟩,Z989,Z1810,(R u120 Z2887 120)⟩,⟨⟨Z353,Z3981,Z353,Z353⟩,(R u85 Z1167 85),(R Z2034 u56 56),(R u120 Z3307 120)⟩,⟨⟨Z521,Z4058,Z521,Z521⟩,Z1378,(R u108 Z2273 108),Z3519⟩,⟨⟨Z818,(R Z4157 u60 60),Z818,Z818⟩,Z1571,Z2537,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u116 116),(R u108 Z1855 108),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z417 1),Z3999,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1224 120),(R u57 Z2083 57),Z3338⟩,⟨⟨(R Z560 u79 79),Z4090,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1436,(R u62 (R u46 Z2339 46) 62),Z3570⟩,⟨Z898,Z1659,(R (R Z2593 u116 116) u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z1750,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z173,Z3947,Z173,Z173⟩,(R u21 Z1077 21),(R u46 (R u37 Z1913 37) 46),(R u57 Z3118 57)⟩,⟨⟨Z475,Z4024,Z475,Z475⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3434⟩,⟨⟨(R Z643 u5 5),Z4117,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1503 32),Z2395,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,Z1775,Z2824⟩,⟨⟨Z287,(R Z3967 u79 79),Z287,Z287⟩,(R u21 Z1131 21),Z1983,Z3241⟩,⟨⟨Z502,Z4043,Z502,Z502⟩,Z1355,(R u108 Z2260 108),Z3496⟩,⟨⟨(R Z722 u110 110),(R Z4138 u60 60),(R Z722 u110 110),(R Z722 u110 110)⟩,Z1553,Z2435,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),Z1818,(R u120 Z2894 120)⟩,⟨⟨(R Z379 u16 16),Z3985,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1182,(R u120 Z2049 120),Z3319⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,(R Z1390 u123 123),(R u46 (R u37 Z2278 37) 46),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),Z1592,Z2560,Z3722⟩⟩,⟨⟨⟨Z139,Z3928,Z139,Z139⟩,(R Z1041 u116 116),(R u37 Z1879 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z3372⟩,⟨⟨Z567,(R Z4097 u60 60),Z567,Z567⟩,(R Z1446 u96 96),(R u62 (R u46 Z2345 46) 62),Z3577⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,Z1756,Z2753⟩,⟨⟨Z179,Z3951,Z179,Z179⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨⟨Z481,Z4028,Z481,Z481⟩,Z1319,(R u108 Z2205 108),Z3441⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4123,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u32 Z1512 32),Z2401,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1788,(R Z2830 u56 56)⟩,⟨⟨Z300,(R Z3971 u79 79),Z300,Z300⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R Z3258 u123 123)⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,(R (R Z1365 u28 28) u59 59),(R u108 Z2264 108),Z3506⟩,⟨⟨Z743,Z4143,Z743,Z743⟩,(R u32 Z1558 32),(R u108 Z2468 108),Z3683⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3912,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1015 u28 28) u52 52),(R (R Z1839 u44 44) u52 52),(R u120 Z2905 120)⟩,⟨⟨Z401,Z3991,Z401,Z401⟩,(R u32 Z1196 32),(R u120 Z2056 120),Z3325⟩,⟨⟨Z532,Z4082,Z532,Z532⟩,Z1422,(R u101 Z2313 101),Z3546⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1603 u79 79) u96 96),(R Z2566 u58 58),Z3752⟩⟩,⟨⟨⟨Z150,Z3932,Z150,Z150⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4007,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1251 57),Z2117,Z3388⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4103,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1475 85),(R u46 Z2351 46),Z3591⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z2636,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z946,Z1761,(R Z2776 u56 56)⟩,⟨⟨Z187,Z3955,Z187,Z187⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,Z1331,(R u108 Z2251 108),Z3449⟩,⟨⟨(R u46 Z691 46),Z4127,(R u46 Z691 46),(R u46 Z691 46)⟩,(R u62 (R u32 Z1516 32) 62),Z2408,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z983,Z1799,(R u120 Z2840 120)⟩,⟨⟨Z320,(R Z3975 u79 79),Z320,Z320⟩,(R u85 Z1157 85),Z2020,(R Z3263 u123 123)⟩,⟨⟨Z517,Z4054,Z517,Z517⟩,Z1370,(R u108 Z2268 108),Z3512⟩,⟨⟨(R Z748 u16 16),Z4149,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u32 Z1562 32),Z2488,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3919 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1020,(R (R Z1844 u44 44) u52 52),(R u120 Z2909 120)⟩,⟨⟨Z405,Z3995,Z405,Z405⟩,(R u120 Z1215 120),(R u57 Z2070 57),Z3331⟩,⟨⟨Z546,Z4086,Z546,Z546⟩,Z1429,(R u46 Z2330 46),Z3564⟩,⟨Z894,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2588 u116 116) u122 122),Z3760⟩⟩,⟨⟨⟨Z156,(R Z3937 u60 60),Z156,Z156⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z462,Z4015,Z462,Z462⟩,(R u121 Z1274 121),(R u108 Z2147 108),Z3412⟩,⟨⟨(R u108 Z601 108),Z4107,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u85 Z1484 85),Z2386,Z3613⟩,⟨Z924,Z1726,(R (R Z2644 u116 116) u123 123),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,Z929,Z1734,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z161,Z3943,Z161,Z161⟩,(R u85 Z1073 85),(R u46 (R u37 Z1907 37) 46),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,Z1296,(R (R Z2191 u44 44) u59 59),Z3428⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,Z1496,Z2391,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,Z1771,(R Z2804 u126 126)⟩,⟨⟨(R Z271 u5 5),(R Z3963 u79 79),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z498,Z4040,Z498,Z498⟩,(R Z1340 u122 122),(R u108 Z2256 108),Z3488⟩,⟨⟨(R Z719 u110 110),Z4134,(R Z719 u110 110),(R Z719 u110 110)⟩,(R (R Z1549 u96 96) u126 126),Z2425,Z3660⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z990,Z1811,(R u120 Z2888 120)⟩,⟨⟨Z372,Z3982,Z372,Z372⟩,(R u85 Z1168 85),(R Z2035 u56 56),(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z522,Z4059,Z522,Z522⟩,Z1381,(R u108 Z2274 108),Z3521⟩,⟨⟨(R (R Z828 u79 79) u96 96),Z4160,(R (R Z828 u79 79) u96 96),(R (R Z828 u79 79) u96 96)⟩,Z1572,Z2541,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3924,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1038 u116 116),(R u108 Z1862 108),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1227 120),(R u121 Z2093 121),Z3339⟩,⟨⟨(R Z561 u79 79),Z4092,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1440,(R u62 (R u46 Z2341 46) 62),Z3572⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),Z2594,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z933,Z1752,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z175,Z3948,Z175,Z175⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u57 Z3124 57)⟩,⟨⟨Z478,Z4025,Z478,Z478⟩,(R Z1313 u58 58),(R u108 Z2198 108),Z3436⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,(R u62 (R u32 Z1504 32) 62),Z2398,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,Z1782,Z2825⟩,⟨⟨Z288,(R Z3968 u79 79),Z288,Z288⟩,(R u21 Z1132 21),(R u101 Z1985 101),Z3247⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,Z1358,(R u108 Z2261 108),Z3500⟩,⟨⟨(R Z723 u110 110),Z4140,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u32 Z1554 32),(R u46 Z2437 46),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3907,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1011 u28 28) u52 52),Z1822,(R u120 Z2899 120)⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,(R u32 Z1187 32),(R u120 Z2051 120),Z3321⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,(R Z1391 u123 123),(R u46 (R u37 Z2281 37) 46),Z3539⟩,⟨(R u21 (R u1 Z847 1) 21),Z1597,(R (R Z2562 u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z3373⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4098 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u21 Z1449 21),(R u62 (R u46 Z2346 46) 62),Z3578⟩,⟨Z905,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u52 52) u59 59),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z943,Z1757,(R u62 Z2770 62)⟩,⟨⟨Z181,Z3952,Z181,Z181⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R Z3155 u126 126)⟩,⟨⟨Z484,Z4029,Z484,Z484⟩,Z1320,Z2214,Z3445⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u62 (R u32 Z1513 32) 62),Z2402,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,Z1791,(R u120 Z2837 120)⟩,⟨⟨Z308,(R Z3972 u79 79),Z308,Z308⟩,(R u21 Z1144 21),Z2011,(R Z3259 u123 123)⟩,⟨⟨Z513,Z4051,Z513,Z513⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2265 108),Z3508⟩,⟨⟨(R Z745 u16 16),(R Z4145 u60 60),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u32 Z1559 32),(R u108 Z2478 108),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3915 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R Z1840 u44 44),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z402,Z3992,Z402,Z402⟩,(R u32 Z1199 32),(R u120 Z2057 120),Z3326⟩,⟨⟨Z533,Z4083,Z533,Z533⟩,Z1423,(R u101 Z2320 101),Z3550⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1604 u79 79) u96 96),(R (R Z2567 u52 52) u58 58),Z3756⟩⟩,⟨⟨⟨Z151,Z3933,Z151,Z151⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,(R u121 Z1265 121),(R u46 Z2135 46),Z3390⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4104,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1478 85),Z2382,Z3593⟩,⟨Z921,Z1712,Z2639,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z953,Z1762,(R u120 Z2791 120)⟩,⟨⟨Z189,(R Z3958 u60 60),Z189,Z189⟩,(R u85 Z1107 85),(R u37 Z1960 37),Z3211⟩,⟨⟨Z492,Z4036,Z492,Z492⟩,(R Z1336 u122 122),(R u108 Z2252 108),Z3460⟩,⟨⟨Z698,Z4128,Z698,Z698⟩,(R u62 Z1518 62),Z2411,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,Z984,Z1801,(R u120 Z2841 120)⟩,⟨⟨(R Z323 u5 5),(R Z3976 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),Z2022,(R u120 Z3295 120)⟩,⟨⟨Z518,Z4055,Z518,Z518⟩,Z1372,(R u108 Z2269 108),Z3514⟩,⟨⟨(R Z749 u16 16),(R Z4151 u60 60),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u32 Z1563 32),(R u57 Z2490 57),Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3920,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1026,(R u108 Z1846 108),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,(R u120 Z1218 120),(R u57 Z2074 57),Z3333⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,Z1430,(R u62 (R u46 Z2332 46) 62),Z3566⟩,⟨Z895,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2589 u116 116) u122 122),Z3761⟩⟩,⟨⟨⟨Z157,Z3939,Z157,Z157⟩,(R u85 Z1065 85),(R u101 Z1898 101),(R u108 Z3097 108)⟩,⟨⟨Z463,Z4016,Z463,Z463⟩,(R u121 Z1277 121),(R u108 Z2158 108),Z3415⟩,⟨⟨(R u108 Z606 108),Z4108,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u85 Z1487 85),Z2387,Z3614⟩,⟨Z925,Z1727,(R (R Z2645 u116 116) u123 123),Z3792⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
