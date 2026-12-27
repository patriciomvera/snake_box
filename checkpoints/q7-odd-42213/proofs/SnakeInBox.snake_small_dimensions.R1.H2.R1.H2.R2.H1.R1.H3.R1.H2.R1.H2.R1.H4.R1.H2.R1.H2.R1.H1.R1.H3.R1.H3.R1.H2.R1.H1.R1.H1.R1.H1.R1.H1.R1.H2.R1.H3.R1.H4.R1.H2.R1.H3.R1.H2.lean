import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2612479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 8707854109071898083468) (lf 2039929)) (node (lf 92919001325703) (lf 12819226791) (lf 122059885166742) (lf 3293443)) (node (lf 14295408787) (lf 855784546461073558) (lf 1843423) (lf 3244363)) (node (lf 14832607387) (lf 811075) (lf 16712016041) (lf 138548666662936))) (node (node (node (lf 1089541) (lf 136353669906516) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 14966972559) (lf 17114816699)) (node (lf 13892722831) (lf 11879686313) (lf 6241869851) (lf 3244315)) (node (lf 1252013892092182534) (lf 1423205656064114732) (lf 53332488618016) (lf 3162467)) (node (lf 122058542629006) (lf 5302181895) (lf 16980484269) (lf 15435874339))) (node (node (node (lf 1105927) (lf 16912449643) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 6107603027) (lf 69827243532351)) (node (lf 936845489248239752) (lf 12550840499) (lf 53332555767885) (lf 3309863)) (node (lf 1237127) (lf 1564735) (lf 129757943185604) (lf 3252619)) (node (lf 29139809902597) (lf 647245) (lf 9372022478413690945710) (lf 116559507521576))) (node (node (lf 13356032135) (lf 15906349229) (lf 50583239688212) (lf 2105599)) (node (lf 7748434236364146507923) (lf 103366241173668) (lf 15101305037) (lf 3162431)) (node (lf 118757524684936) (lf 12819292335) (lf 131407143297191) (lf 136349106503696)) (node (lf 56628003282983) (lf 1679437) (lf 1153052362061512880) (lf 136351522422836)))) (node (node (node (node (lf 286739) (lf 1597547) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 7449747535) (lf 16712007896)) (node (lf 92919001391241) (lf 16040583343) (lf 16711950553) (lf 3326221)) (node (lf 14295441557) (lf 4094124059) (lf 17114587355) (lf 3178833)) (node (lf 120958896783508) (lf 1859779) (lf 876643) (lf 12080021539))) (node (node (node (lf 2483200005) (lf 15033262176) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 6510223439) (lf 68726792364093)) (node (lf 1187857) (lf 11879686289) (lf 4501428942933745877018) (lf 3244321)) (node (lf 100615582834835) (lf 139100906021045) (lf 1013431976714764496) (lf 3178861)) (node (lf 158336117121040) (lf 13893165191) (lf 1957999) (lf 1335403))) (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 14698586323) (lf 69827176415294)) (node (lf 1812127763) (lf 12550824083) (lf 12839366271999406669900) (lf 3260715)) (node (lf 18143619768341) (lf 1432213954964701230) (lf 129757942939812) (lf 9663963152)) (node (lf 99517413531813) (lf 876635) (lf 17248936169) (lf 15771959336))) (node (node (lf 22541666164743) (lf 3288719399) (lf 121510330671253) (lf 17249050849)) (node (lf 46732801122323) (lf 103366241058964) (lf 16980353237) (lf 3326271)) (node (lf 155037179535378) (lf 17248542909) (lf 1071983720075411622) (lf 10939990040)) (node (lf 30239724199943) (lf 6241755205) (lf 1007667) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 468400752277372936) (lf 14027448519) (lf 8389615707)) (node (lf 1207006484530044932) (lf 26941189333009) (lf 123709622493337) (lf 3162391)) (node (lf 12147925125) (lf 16845873339) (lf 1843297) (lf 3342675)) (node (lf 12819062927) (lf 11953868503918561476612) (lf 1925347) (lf 548899))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 12396644407632502292496) (lf 68726725247036)) (node (lf 79724190736521) (lf 1450129) (lf 14832853147) (lf 3178789)) (node (lf 1253527) (lf 16980091061) (lf 1153045214430691536) (lf 3342701)) (node (lf 417827) (lf 4765294601) (lf 13503516619794991923246) (lf 16912449571))) (node (node (lf 9597689991) (lf 7315365933) (lf 14698569875) (lf 1153061709118554302)) (node (lf 10134659219) (lf 29140480991253) (lf 15101305051) (lf 3211569)) (node (lf 17593863946260) (lf 12819292335) (lf 56631493189671) (lf 100065222246416)) (node (lf 12148088997) (lf 1794253) (lf 15906709713) (lf 100067638165556))) (node (node (lf 1677795333) (lf 3154436111) (lf 990909030104334484) (lf 17249018081)) (node (lf 46732801122309) (lf 34088551858214) (lf 69825498701915) (lf 3293509)) (node (lf 1794203) (lf 17181425852) (lf 7047274537) (lf 10201096216)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 67076786634802) (lf 12214689846)))) (node (node (node (node (lf 1597575) (lf 123159530176596) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 14966972615) (lf 17114833147)) (node (lf 13758734477) (lf 97318524493969) (lf 1794139) (lf 3293463)) (node (lf 7822230218758660702340) (lf 1548349) (lf 53332555735073) (lf 3244383)) (node (lf 14966841487) (lf 14295801989) (lf 2072813) (lf 14227767331))) (node (node (node (lf 11074183301) (lf 138553901154406) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 14027432081) (lf 1139548160517701820)) (node (lf 792713258540826760) (lf 3557187603) (lf 1810525) (lf 3326245)) (node (lf 12282159251) (lf 12685058221) (lf 15638225061) (lf 3260783)) (node (lf 1466531) (lf 43985163288584) (lf 17114718383) (lf 98967321215016))) (node (node (lf 11208351879) (lf 12684992677) (lf 51132995510293) (lf 17249067261)) (node (lf 10403111059) (lf 29140413874196) (lf 123709890928845) (lf 3178813)) (node (lf 119307280490633) (lf 17114325167) (lf 468430992672604198) (lf 123154966773776)) (node (lf 12148056197) (lf 1925327) (lf 1153052362330144976) (lf 123157382692916))) (node (node (lf 2751602697) (lf 4058562945784431820814) (lf 122060287918278) (lf 3195139)) (node (lf 10268876947) (lf 104465887019174) (lf 15101321435) (lf 3260743)) (node (lf 12684845205) (lf 1597507) (lf 15638257833) (lf 126454038577176)) (node (lf 100616656707719) (lf 15906480325) (lf 1859795) (lf 139650191573046))))) (node (node (node (node (node (lf 155653) (lf 15435874371) (lf 155653) (lf 155653)) (lf 127005338427527) (lf 1695823) (lf 140754200363224)) (node (lf 84122371432581) (lf 11745419407) (lf 15101272277) (lf 3318163)) (node (lf 117110136283283) (lf 1531963) (lf 15101321423) (lf 3260747)) (node (lf 12684796045) (lf 1614019) (lf 1925227) (lf 139648178307096))) (node (node (node (lf 1409359877) (lf 138552693194836) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 16040714383) (lf 16846119099)) (node (lf 11745222791) (lf 97318390276241) (lf 6376087635) (lf 3326235)) (node (lf 1252030384833748998) (lf 12685107381) (lf 123709890961617) (lf 3195235)) (node (lf 122058542596238) (lf 6912794631) (lf 15906480301) (lf 15436374118))) (node (node (node (lf 1543577607) (lf 16913358972) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 5704933395) (lf 69826438225983)) (node (lf 1204243) (lf 12148170899) (lf 68725987057749) (lf 3162411)) (node (lf 1499287) (lf 69823216705591) (lf 129757943185572) (lf 3187075)) (node (lf 29140078338053) (lf 745549) (lf 17248936173) (lf 123156577386536))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 121510599237829) (lf 17249067233)) (node (lf 1220629) (lf 103366241173652) (lf 16980386013) (lf 3211583)) (node (lf 118757524668552) (lf 17114325175) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 30239321546759) (lf 5436448837) (lf 1153051262549885104) (lf 138550545711156)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 6375989319) (lf 140754200363224)) (node (lf 684626317392527492) (lf 16040452239) (lf 15101272217) (lf 3178773)) (node (lf 99516071190661) (lf 8254890043) (lf 17114587343) (lf 3162451)) (node (lf 120958896783500) (lf 1613893) (lf 1007723) (lf 12080930868))) (node (node (node (lf 4630683653) (lf 15772418144) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 6510223437) (lf 68727664902236)) (node (lf 44533509529617) (lf 11879653521) (lf 14967087323) (lf 3277089)) (node (lf 10268893331) (lf 16980091067) (lf 1153045214564942040) (lf 3195245)) (node (lf 1335331) (lf 15503777927) (lf 69826438291535) (lf 1925283))) (node (node (node (lf 2617434119) (lf 139654620758136) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 14295916691) (lf 69826371108926)) (node (lf 3422740499) (lf 6863008549520194945170) (lf 12839492372788973043788) (lf 3309867)) (node (lf 13745439023113) (lf 12819325111) (lf 1892455) (lf 10939924496)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 17248936145) (lf 136350717116456))) (node (node (lf 1677795335) (lf 4228259887) (lf 990910679573217476) (lf 2105597)) (node (lf 29138736029701) (lf 1499191) (lf 16980353229) (lf 3350935)) (node (lf 155037179789339) (lf 17248542897) (lf 1908841) (lf 92369177608216)) (node (lf 56628540203047) (lf 7315497029) (lf 811091) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 468400752277356552) (lf 14966989007) (lf 8389615675)) (node (lf 9731940485) (lf 26941055115281) (lf 136903762026649) (lf 3211543)) (node (lf 14295408773) (lf 16845889723) (lf 53332690051153) (lf 3178845)) (node (lf 14966546575) (lf 14295867589) (lf 2056427) (lf 1597475))) (node (node (node (lf 13221568645) (lf 15435915366) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 15101206735) (lf 1153060609606910172)) (node (lf 114908697059469) (lf 1466419) (lf 16846151899) (lf 3195173)) (node (lf 100615582834823) (lf 1548461) (lf 1859683) (lf 3162479)) (node (lf 811043) (lf 5436399625) (lf 17114718439) (lf 16912769148))) (node (node (lf 10134560903) (lf 11879686309) (lf 1744981) (lf 1153061709118423230)) (node (lf 10403094675) (lf 33538661720085) (lf 139103053766869) (lf 3260721)) (node (lf 13745371906056) (lf 1564855) (lf 61029808136231) (lf 9664225296)) (node (lf 11342749829) (lf 1925325) (lf 17248919761) (lf 12080144436))) (node (node (lf 2751537157) (lf 7449468967) (lf 990910679573102740) (lf 2105569)) (node (lf 10182836929063844724740) (lf 34088551858198) (lf 69825498701903) (lf 3342661)) (node (lf 12550627475) (lf 140750240579760) (lf 8121032745) (lf 13087473688)) (node (lf 100617059377319) (lf 15906513101) (lf 2056419) (lf 15772074038)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 16040714439) (lf 16980599003)) (node (lf 918828891648401540) (lf 11879702673) (lf 6376104027) (lf 3326231)) (node (lf 1237015) (lf 68723570860085) (lf 53332622934096) (lf 3293535)) (node (lf 104463940632718) (lf 954875284410613892) (lf 1941709) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 139653412798566) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 15101206673) (lf 1153060608667254972)) (node (lf 936828446616682632) (lf 3959873587) (lf 53332555817045) (lf 3162407)) (node (lf 1237139) (lf 139100905971885) (lf 15235326117) (lf 3285391)) (node (lf 1859747) (lf 57179302821896) (lf 16040714415) (lf 100066832859176))) (node (node (lf 13355835527) (lf 11611185293) (lf 50583239802948) (lf 17249067261)) (node (lf 12013723795) (lf 270245118056103956) (lf 139103322218709) (lf 3244349)) (node (lf 84122707067016) (lf 2089151) (lf 495453140528185382) (lf 126453501706256)) (node (lf 6641602578041397330052) (lf 1794243) (lf 1153052362330144944) (lf 126455917625396))) (node (node (lf 2751668233) (lf 11879702695) (lf 122060287918230) (lf 3227907)) (node (lf 99516071190675) (lf 104465887019158) (lf 15101321435) (lf 3293511)) (node (lf 14832328853) (lf 565315) (lf 15638257833) (lf 10201423896)) (node (lf 127005875314855) (lf 13758931085) (lf 1859763) (lf 14227767363))))) (node (node (node (node (node (lf 286727) (lf 15436636262) (lf 286727) (lf 286727)) (lf 127005875298439) (lf 5436465223) (lf 17181909224)) (node (lf 92918464454789) (lf 16040452263) (lf 16711885013) (lf 3326211)) (node (lf 10268876933) (lf 4228358203) (lf 17114587355) (lf 3293515)) (node (lf 103364428988556) (lf 1630403) (lf 893035) (lf 11274616867))) (node (node (node (lf 2483101701) (lf 139652204838996) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 8781650092566125265038) (lf 9372081034554964132026)) (node (lf 13892968591) (lf 11879686289) (lf 8255168603) (lf 3178785)) (node (lf 1252030384766599174) (lf 1548475) (lf 141302345474257) (lf 3228003)) (node (lf 53328528744465) (lf 12027736546106338197510) (lf 16980484301) (lf 876579))) (node (node (node (lf 2617319431) (lf 17046683755) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 12470404363979179180050) (lf 69827176546398)) (node (lf 1543675923) (lf 12550856883) (lf 68725987057741) (lf 3195179)) (node (lf 12282159239) (lf 69823216672815) (lf 127558517031076) (lf 3219847)) (node (lf 10773096719422698307588) (lf 745551) (lf 16040960209) (lf 126455112319016))) (node (node (lf 1122313) (lf 8707709976289488437388) (lf 121510599237781) (lf 17249050873)) (node (lf 29138736029715) (lf 99517749035156) (lf 139103053717709) (lf 3277119)) (node (lf 1269787) (lf 17114325167) (lf 1071984270166999206) (lf 139647641436176)) (node (lf 56628540153895) (lf 6241787981) (lf 1007715) (lf 139650057355316)))) (node (node (node (node (lf 1106053) (lf 16643981379) (lf 1106053) (lf 1106053)) (lf 468400752277372964) (lf 7449731143) (lf 2056315)) (node (lf 756683911430455428) (lf 8781505959783715618958) (lf 16711884953) (lf 3227925)) (node (lf 117108257235077) (lf 4501284810151336230938) (lf 1827023) (lf 3227987)) (node (lf 120958896734348) (lf 5704884293) (lf 1941739) (lf 12214255651))) (node (node (node (lf 4630814725) (lf 136354475212896) (lf 4630814725) (lf 4630814725)) (lf 876591) (lf 5436448785) (lf 68727664902204)) (node (lf 2951623176328392572936) (lf 1450153) (lf 14832853203) (lf 3293473)) (node (lf 10268893319) (lf 12685058221) (lf 1153045214564942032) (lf 3244397)) (node (lf 303139) (lf 1035941177349128326) (lf 69826438291503) (lf 16643981347))) (node (node (node (lf 4764917767) (lf 139654889193596) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 1794259) (lf 141304358756543)) (node (lf 5570224147) (lf 1482805) (lf 123709890978005) (lf 3326251)) (node (lf 18143619768329) (lf 1564859) (lf 61029808365639) (lf 92368640737296)) (node (lf 11611218085) (lf 1695949) (lf 16040730801) (lf 138549740404776))) (node (node (lf 2751537159) (lf 7449485359) (lf 990910679573217428) (lf 17249050849)) (node (lf 46730922074117) (lf 30239992635415) (lf 9298167940976811344076) (lf 3178821)) (node (lf 1269907) (lf 12752224432) (lf 8121032807) (lf 98966247473176)) (node (lf 56628540137479) (lf 7315628109) (lf 811059) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 16040730831) (lf 8523833435)) (node (lf 11611021453) (lf 1369121227842879504) (lf 136904298930329) (lf 3227927)) (node (lf 14295670933) (lf 12550824091) (lf 53332690051105) (lf 3277149)) (node (lf 14966841499) (lf 117111747289221) (lf 1941613) (lf 1335363))) (node (node (node (lf 11074117765) (lf 15772467302) (lf 11074117765) (lf 11074117765)) (lf 1417379) (lf 14027448465) (lf 1153060609606910140)) (node (lf 114908697059465) (lf 3691421747) (lf 16846119067) (lf 3227941)) (node (lf 10268893319) (lf 16980091053) (lf 13060772241828601151522) (lf 3211631)) (node (lf 1351843) (lf 5436383241) (lf 16040911055) (lf 17046683683))) (node (node (lf 11208302727) (lf 12685025453) (lf 51132995625029) (lf 1153061708313116862)) (node (lf 12013707411) (lf 32988906012708) (lf 14832853205) (lf 3309873)) (node (lf 17593863946248) (lf 17114325175) (lf 495453140528414790) (lf 13087408144)) (node (lf 12148121765) (lf 1695939) (lf 17248886961) (lf 13087703092))) (node (node (lf 22541666230281) (lf 4228243471) (lf 14967054535) (lf 3162371)) (node (lf 10182981044251920580612) (lf 30239925518358) (lf 1576312652513886286) (lf 3211591)) (node (lf 14698111123) (lf 17181425840) (lf 1908967) (lf 116558433779736)) (node (lf 96218610196615) (lf 14027432077) (lf 2056403) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 13893165199) (lf 16980598971)) (node (lf 9731956871) (lf 1450159) (lf 6241869907) (lf 3162395)) (node (lf 30238247673875) (lf 68723570810925) (lf 53332622934048) (lf 3318163)) (node (lf 122056126677134) (lf 1630279) (lf 1941677) (lf 15033172003))) (node (node (node (lf 13221798021) (lf 16643981419) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 1008921229322190992) (lf 2089087)) (node (lf 936845489248256140) (lf 3691405331) (lf 68725987057755) (lf 3211559)) (node (lf 12282159251) (lf 16980091061) (lf 15637979301) (lf 3309935)) (node (lf 1351717) (lf 57179973926920) (lf 140203773452463) (lf 11274838056))) (node (node (lf 11208417415) (lf 15906218149) (lf 50583239802900) (lf 17249067257)) (node (lf 14161207443) (lf 32988905898004) (lf 15101305045) (lf 3309885)) (node (lf 972861642219094152) (lf 12819325111) (lf 495452590436827174) (lf 9664552976)) (node (lf 1368103) (lf 1925339) (lf 1071986469257216176) (lf 12080472116))) (node (node (lf 84122371432583) (lf 12819243183) (lf 118761350283414) (lf 3252619)) (node (lf 117108257235091) (lf 100617260679318) (lf 15101321423) (lf 3162443)) (node (lf 12684845197) (lf 581699) (lf 2040041) (lf 15771828248)) (node (lf 127004935774343) (lf 14832738445) (lf 1728691) (lf 14228676692))))) (node (node (node (node (node (lf 548871) (lf 1925187) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 6376005711) (lf 17181909208)) (node (lf 92919001325701) (lf 12819226767) (lf 14564368537) (lf 3350935)) (node (lf 12147957909) (lf 4094124083) (lf 1827035) (lf 3342667)) (node (lf 120956615032972) (lf 1728707) (lf 909419) (lf 11275624488))) (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 368675) (lf 1712209) (lf 2072701)) (node (lf 927837190414786694) (lf 1450157) (lf 6376087579) (lf 3211553)) (node (lf 10268893331) (lf 16980091067) (lf 9445746397716005191888) (lf 3342691)) (node (lf 158331889188880) (lf 15503843527) (lf 16980484269) (lf 1925155))) (node (node (node (lf 4764803079) (lf 17047576702) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 1745107) (lf 69827176546366)) (node (lf 5570207763) (lf 12282388627) (lf 68725718556749) (lf 3244331)) (node (lf 1253401) (lf 1432179320012849198) (lf 129757540286628) (lf 83572547584016)) (node (lf 10773132750418740527108) (lf 876623) (lf 16040960177) (lf 11275165736))) (node (node (lf 1140924423) (lf 1433647) (lf 119311307415701) (lf 17249050873)) (node (lf 46730922074131) (lf 846776247694688404) (lf 14832804045) (lf 3309887)) (node (lf 155035032051730) (lf 12819341489) (lf 1044962122311188646) (lf 10200834072)) (node (lf 56627600613383) (lf 7315529805) (lf 1007699) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 16644595832) (lf 1204357) (lf 1204357)) (lf 468396903785332744) (lf 7449862223) (lf 8523849851)) (node (lf 756688309476966532) (lf 1450033) (lf 136904298930389) (lf 3277077)) (node (lf 117110136316053) (lf 12819341499) (lf 2089183) (lf 3277139)) (node (lf 10403111055) (lf 5704818693) (lf 1958123) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 876603) (lf 6510223377) (lf 68727664771132)) (node (lf 2951695242168969035784) (lf 11879653521) (lf 16846135515) (lf 3326241)) (node (lf 12282175639) (lf 1548469) (lf 1153045214564909264) (lf 3309933)) (node (lf 319523) (lf 5436399685) (lf 69826438094895) (lf 16644333688))) (node (node (lf 4765048839) (lf 7315234853) (lf 1728659) (lf 1153061709118554334)) (node (lf 3025491222364862709779) (lf 33538661834773) (lf 139103322218715) (lf 3178801)) (node (lf 18143619751945) (lf 17114325179) (lf 61029808365607) (lf 98965710602256)) (node (lf 99517145063557) (lf 1679555) (lf 17248919785) (lf 139649252048936))) (node (node (lf 22541666164741) (lf 4228243495) (lf 972894631594852500) (lf 2105593)) (node (lf 46732801155093) (lf 34638307581975) (lf 1826911) (lf 3227973)) (node (lf 1532059) (lf 140750240579760) (lf 66527500754985) (lf 100065759117336)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 679987) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 14027448463) (lf 8523833403)) (node (lf 13758505101) (lf 11879702697) (lf 1117015867454554264) (lf 3277079)) (node (lf 117110136283269) (lf 16845856923) (lf 53332689952801) (lf 3211615)) (node (lf 12819030159) (lf 13758931077) (lf 1639370194860736556) (lf 1597603))) (node (node (node (lf 13221601413) (lf 136354877866086) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 15101206733) (lf 1153060609606779068)) (node (lf 114910844559503) (lf 3959857203) (lf 9224371956933029675162) (lf 3309861)) (node (lf 12282175639) (lf 2072765) (lf 1892579) (lf 3244399)) (node (lf 1368227) (lf 57179973926980) (lf 16040911023) (lf 17046986878))) (node (node (lf 13355786375) (lf 15906250925) (lf 46734814781461) (lf 1148555359906676926)) (node (lf 14161191059) (lf 32988906012692) (lf 16980353243) (lf 3326257)) (node (lf 17593863929864) (lf 1564847) (lf 495453140528414758) (lf 116557896908816)) (node (lf 11611185285) (lf 1794255) (lf 17248690353) (lf 116560312827956))) (node (node (lf 1677860873) (lf 7449600047) (lf 14564253847) (lf 3187075)) (node (lf 10182981059645083369476) (lf 34088551759894) (lf 1576329145188302926) (lf 3227975)) (node (lf 14698373275) (lf 17181409456) (lf 16712016103) (lf 123155503644696)) (node (lf 127005338443943) (lf 14832738501) (lf 2056371) (lf 138550679928886)))) (node (node (node (node (lf 873787397950718084) (lf 15772319828) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 16040845519) (lf 17114816731)) (node (lf 11745239183) (lf 11879702673) (lf 8255152219) (lf 3195163)) (node (lf 30238247673863) (lf 1423171021246464044) (lf 53332622835744) (lf 3342687)) (node (lf 122058542629014) (lf 6912860231) (lf 16980484301) (lf 15033720928))) (node (node (node (lf 7231862348606289805445) (lf 16644923512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 1728595) (lf 69827243663455)) (node (lf 936845489248256136) (lf 12282405043) (lf 68725718605909) (lf 3227943)) (node (lf 12282159239) (lf 16980091053) (lf 15906414757) (lf 3342703)) (node (lf 29140078370853) (lf 57179973910536) (lf 131407143362735) (lf 13087604776))) (node (node (lf 13355901063) (lf 12684992653) (lf 46734747664404) (lf 17249067233)) (node (lf 12013756563) (lf 103915996995749) (lf 139103322218701) (lf 3326269)) (node (lf 118757524684948) (lf 17114325179) (lf 128108608413863) (lf 15771762704)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 1153052362329948336) (lf 15772057652))) (node (node (lf 92918464454791) (lf 16040468655) (lf 122060287819926) (lf 3260675)) (node (lf 12147925139) (lf 104465886920854) (lf 17114603743) (lf 3195211)) (node (lf 14832328845) (lf 680003) (lf 1908905) (lf 136349643374616)) (node (lf 100617059360903) (lf 15906480269) (lf 137454121795762) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbea427c0ef02a1 0x183c3244851857e 0x18ac2f3845a90a7 0xd3c1ac824090ab) (w 0xd662f38648869f 0xad442bc0ef05ad 0x216e19782e290b3 0x21762ac85ed05e9)) (q (w 0x8c41a281df05e1 0x19f435886c7038a 0x2c33a867b0cee 0x218603b815490bf) (w 0x218e28184fb07bd 0x11ea432c2b505e5 0x4b400f48678262 0x16643f14869824e))) (q (q (w 0x21b62cc882290d7 0x21be1a683570481 0x21c630c865b0c6d 0x1bfa439c10f08d9) (w 0xd6c32948758e8a 0x21e62cc854090ef 0x1a7a43dc50108f5 0x1a4c090469f8e8a)) (q (w 0x21fe150824090fb 0x9c613a827105e1 0xb6213ac2ad06ed 0x166431d4881856a) (w 0x1a0e34186989107 0x1c1234cc5f70c69 0x8c41e586cb0e3a 0x221e0fc82fc910b)))) (q (q (q (w 0xdd2444c3310c6d 0x1a1c366488b86b6 0x111c23646cd8462 0xd4c0fc82fe911b) (w 0x224616382fa911f 0x219a449c61d0481 0x1d0434a48678a1e 0x41c08487d68d2b)) (q (w 0x225e274846c912b 0x90234dc6870d35 0x203c00f489984a6 0x167c31d480f8f5e) (w 0x7cc17f489b89d6 0x227e2618780913b 0x22860e882ad0445 0x1922451c50108fd))) (q (q (w 0x17f417e48a58c2a 0x22a62f7845e914f 0x672365c6cb0461 0x106c2e048ab82e2) (w 0x12ac1fb83de915b 0x22be29785310832 0x11462288175096d 0x21a2458c10702c5)) (q (w 0x1e3a434c7fd0f36 0x22ce0db81b905fa 0x18ba45ac33706ed 0xfcc2a048b78c1e) (w 0x9ec1b648b987de 0x4140b148bb8502 0x22fe31185fe917b 0x1cd2460c5ef05ad))))) (q (q (q (q (w 0x230e2d883cb10ea 0x68a462c2b505e1 0x232617a88c78236 0x19ea465c0790e8d) (w 0x2c36388cd8e82 0x19dc3768390919f 0x902468c3cb0dfa 0x12e4238433b8676)) (q (w 0xcee194833a91a7 0xf2c00588cd0e01 0x23560ee82f4919b 0x12da46bc2b505a9) (w 0x135c25b48d982e2 0x25c05d48db82e2 0xcac19f824091bb 0x237e0e885428657))) (q (q (w 0x1182342c6870d09 0xb142ff468781c6 0x238e22688e18c46 0x902472c35305f5) (w 0x183c31548e7858a 0x23ae0de854491d3 0xbc2476c38b0a89 0x130c45b48ef8bd2)) (q (w 0x19bc2af860491e3 0x23d61a5837091e7 0x176c20885a307bd 0x9022f0c3850bc2) (w 0xad417a48f78c42 0xdd4199886e91f3 0x19ec00548fb86ee 0x9ec1b7467b8cfa)))) (q (q (q (w 0x10f42ec467d8502 0xb642f7845c91fb 0x24060d2852091ff 0x18ba481c16f033d) (w 0x113445f49058632 0x241e2ca85dc917f 0x165a484c3eb0c55 0xf2c37e86770e52)) (q (w 0x80447382fa9217 0xafc170490d836e 0x244618985fe921f 0x191a489c1f70481) (w 0x5bc0c549158682 0x24660778880922f 0x8c248dc0ef08c1 0x1ec1de48cf919e))) (q (q (w 0x247e0ea890e923b 0x23b2490c0ef11fd 0xad416b48ed837a 0x188416485fe9247) (w 0x1b1e3638230924b 0x18aa493c5ed05e1 0xf2a494c45d0bce 0xc8c12047018e02)) (q (w 0x179c31743398672 0xb62496c45b1257 0xb8a497c0ef1152 0x3bc16c49318072) (w 0x24d633386049267 0x63206fc0df0595 0x169c31c42cb8126 0x1ec03b874c926f)))))) (q (q (q (q (q (w 0x24ee2d385429273 0x116a49ec5e90c91 0x19d4005493f8982 0x5b40cf46758cee) (w 0x25061a9836c8cef 0x14724a1c31906d9 0x164c47b494589de 0x251e261851c91ef)) (q (w 0x25260d681b11265 0xd1a4a5c11f02a9 0x5c41ef494d8dc6 0x25460758156929f) (w 0x15124a9c4850c11 0xd8c32b49558732 0x25660b6818892af 0x18ba4adc0950179))) (q (q (w 0x1a724aec2d70bd2 0xaa405e469d8e86 0x2586217851e92bf 0x258e16b80e308e1) (w 0x259622582c70bfd 0x4044b3c16d01c1 0x25ae1af865692d3 0x56a4b6c0830175)) (q (w 0x124c304496f8236 0x25c60b881888927 0x57a4b9c16d0335 0x111c23d497581c6) (w 0xc5c18a85fe92ef 0x25e6032815a862f 0x21d438b497b8236 0x25b243ac4f70796)))) (q (q (q (w 0x18844b5496d8126 0x25f614180a692d7 0x14824bfc16d0339 0x76417249818986) (w 0x26162ca86309307 0x253a4c3c1bd05b9 0x218c0d1819f083a 0xfe42a1494f870a)) (q (w 0x104429449898a8a 0x263603d81529317 0xbea4c7c44708dd 0x247c1204991825e) (w 0xa6c19c49938672 0x181a4cac37506e2 0x14dc2b349978912 0x265e33889969333))) (q (q (w 0x243a4cdc4fd08f1 0x11f2487c2bf1262 0xce2498c13d089e 0x9024cec3311086) (w 0x151a4cfc3250666 0xd444c949a18716 0x6324c9c2f90696 0x16b444249a384b6)) (q (w 0x14dc2b249a58b56 0x26a60f2855a934f 0x5824d5c1dd0aad 0xc417249ad80aa) (w 0xdd24d7c10b02c6 0xd444cf49b1853a 0x23d24d9c37506ee 0xa9c14e8241133e))))) (q (q (q (q (w 0xebc22d48f59366 0x26ce3078644875f 0x218e3ea87df10c5 0xdc41bb82a710dd) (w 0x26de280852e936b 0x14ba4dcc1371165 0x14aa4ddc43309fa 0x11ba4dec4f909a2)) (q (w 0xd0442949bf8a7a 0x584017815e9383 0x21bc13d83749387 0x21ba4e2c32d0672) (w 0x271e1b88377054a 0x21bc14d809f0519 0x271c1968339138a 0xd441538240851b))) (q (q (w 0x27161b883770696 0xbe24e4c34b0481 0x120c4bb49cb86aa 0xbc01882e8939b) (w 0x27462ca8546939f 0x176a4e9c5990c69 0x9f444c49d58aea 0x275e02b85669133)) (q (w 0xb8c17482c11131 0x43c23749d986ee 0x27762fd82e093b7 0x2a4edc44713b5) (w 0x15d42b346858d0a 0x1e41df49df8a6e 0x278e2be860a93c3 0x68a4f2c1d905d1)))) (q (q (q (w 0x27405f49e7813e 0x214414082fc93d3 0xa0c0d149eb857e 0x6324f6c36105fe) (w 0x23dc32849ef806a 0x15402c80b893e3 0x27d6437837493e7 0x26e24fbc57d0c09)) (q (w 0x136c23649b985d6 0x9fe13f88f689b7 0x11ba4fcc5370ac5 0xd4c17f49fb8066) (w 0x27fe097815e93fb 0x23da500c60f0c8d 0x16e632a86530b72 0x280e19682a706ed))) (q (q (w 0x18cc502c5f30a8d 0x9041af8652940f 0x163431a435f91ee 0xdc417189d90bee) (w 0x1644be49d98662 0x18962c9862492fb 0xeb22e0c58f0b81 0xe0c1cd43ad870a)) (q (w 0x81e0db82068737 0x76a104c1b70411 0x163c45641db836a 0x37e18a80de915b) (w 0x226218ac48713b5 0x41c42d4899836a 0x165e2c2859690b7 0x7c20f7c1af03dd))))))) (q (q (q (q (q (q (w 0xdfc22241f1835e 0xe461bd8390888b 0x16c21d2c37d0749 0x162429a45b18b0e) (w 0x7160d681c48a6b 0x223a0e3c1ad038d 0xe0c457488f827e 0x178611c85e0915f)) (q (w 0x217a4d2c5871349 0x1a04005485f835a 0x19e633c800a8d03 0x8c2005c67f0015) (w 0x1b14118467f8d86 0x8c636482308d87 0xf2a362c6fd0795 0x1c0c1e546c98dfe))) (q (q (w 0x1bfe38283ca8dfb 0x11121e5c7070795 0x1c3c22247038e1a 0x1c1e38884448e0b) (w 0x14d2222c70b0889 0x1c9c29a470b8e4a 0x1c3e39185348e1b 0x1b8229ac7210a69)) (q (w 0x1d0c34846e18e86 0x1aee3a186ba8d23 0x19fa388c7430e65 0x1d0c362467f8e86) (w 0x11163a184448d8b 0x1aca29ac7430a69 0x1d1439546b38e8a 0x19e63a286788e43)))) (q (q (q (w 0x1b22361c7450d85 0x1d1438746c98e8a 0x1a363a0868c8e1f 0x1afa35ac7410d69) (w 0x1d0437746bf8e82 0x1bde3a086f68ddf 0x1c2a381c7410e05 0x1cec39c470b8e82)) (q (w 0x1b4e39d86d28e47 0x2a37cc73b0df1 0x1cec118400b8e76 0x1bf639d86fc8463) (w 0x1bc2356c71d0d59 0x1c7437d46f18e3a 0x1c6e38e871a8df7 0x1bfa340c71d0d01))) (q (q (w 0x1bac37446ff8e3a 0x1ae637586b88dd3 0x1b7a351c6eb0d45 0x1bac34446df8dd6) (w 0x1abe37586ae8d13 0x7a36bc6eb0dad 0xf5400f46eb9016 0xe1e1c3801e87ab)) (q (w 0x7a1c1c383003d 0x202400f471d8f26 0xde61bc801e8e4b 0x7a1c2c385003d) (w 0xf3c00f43898712 0xf6e1ed801e879f 0x7a393c7bf003d 0x204c00f472b8ffa))))) (q (q (q (q (w 0x1ce640b801e8e67 0x7a39dc7e9003d 0x1dcc00f4741900a 0x1d16400801e8e87) (w 0x7a3b9c7d5003d 0x741ef401f8eaa 0x1d563cb83de803b 0xf7a009c01307bd)) (q (w 0x1eac3aa40198032 0x1bae3d586ea87bf 0x1c7206fc1b901bd 0x1ea4392471d8356) (w 0xde63ca83788e4b 0x1c321c4c1bb0711 0x6cc29a470d8366 0x1c3e0d9870e8a6b))) (q (q (w 0x1c9a385c1b30e15 0x1e6c39547278f0e 0x1cce3d987328e57 0x1cea39cc7b70e71) (w 0x1e8c3a0473b8f1e 0x1d0e3b487428e83 0x1dca3a2c79f0e89 0x1d2c00f47558f16)) (q (w 0x1d2e48682fe803f 0x1dce15c82b7119d 0x1e4e16e82d70382 0x4c00c801d101d) (w 0x4a41c14797907e 0x7ec2b347ab8266 0x15ec2d985da8f7f 0x73e0e782e48fab)))) (q (q (q (w 0x11cc439844b0705 0x16740fb88f68fd3 0x16cc3ea86510aca 0x15923fec57f0a6e) (w 0x95413f480183f6 0xdd41b886530caa 0xd441ba427f86b6 0x20262d48646900b)) (q (w 0x202e22184411199 0xb5a409c4ef0901 0x95c44948179152 0x181a12bc63b0c6e) (w 0x79c4674873890a 0xa6c120489383c2 0x47433d48a9854a 0x233e1a0836c919b))) (q (q (w 0x229247bc4270179 0x3fc39548a589e2 0x3260648168921b 0x276e0d781ad0419) (w 0x186c283844d11b5 0x282609d80e091b7 0x5b41618a0b889e 0x22a43b04a0d81fe)) (q (w 0x1a5a507c7af107e 0xbca508c1250016 0xaf41794a138292 0x50c4724a15823a) (w 0x117a50bc2bf11cb 0x13c428e4a1981c6 0xd6c3fc4a1b8976 0x17bc1794a1d86a6)))))) (q (q (q (q (q (w 0x187431b4a1f88ba 0x288e04e81a29443 0x11e2512c00b0d1d 0x7942ac4a278a1e) (w 0x40c08b83789453 0x143428387969457 0x4c00c8738945b 0xd6c1b94a2f908e)) (q (w 0x28ce04a80b89463 0x47c4664a35813a 0x28de03d8154919b 0xc7a469c0e311a5) (w 0x8c43724a398db2 0xdca51dc3050692 0x162c3154a3d8682 0x290615d85f0947f))) (q (q (w 0x18ba521c50d08fd 0x139c3cb4a458c26 0x4ec0a0880e948f 0x9ac13686469493) (w 0xdfc1bd845a9497 0x9ac136864a949b 0xdca528c295149f 0xe741de4a5390de)) (q (w 0x9a44778a4a94ab 0x198451848ef84d6 0xa5433f86ce9463 0x1c26362870894af) (w 0x296615d834305e1 0x156252dc2bf05c5 0x4f43994a5d8bda 0x9ac1784a5f828a)))) (q (q (q (w 0x28fe2c28a3e94c3 0x298e0d781ad041d 0x1b52532c2470c61 0x289407b4a678de2) (w 0x29a60268558944b 0x29a2535c40f0aa9 0x211c5294a698096 0x1ec1074a538f6e)) (q (w 0x29be33587f694db 0x2042538c3470c8d 0x17dc31b4a738cd6 0x162c2c3864494eb) (w 0x29e630b864894ef 0x29ee33586611099 0x11c232ac5b30ca9 0x10243224a7d888e))) (q (q (w 0x289253fc4f30a3e 0xf41c14a81818a 0x2a1603d81569507 0x252a543c42f077d) (w 0xa41074a8980d2 0x2a362cb862a9517 0x2672532c24914c9 0x214a4cec3310f66)) (q (w 0x4542384a8f89de 0xd043244a91888e 0x2a0e0da8a829527 0x11fa54ac1430601) (w 0x192254bc39d09de 0xac43b24a9989e6 0x2a7630b86469537 0x2a7e05084350179))))) (q (q (q (q (w 0x10d42da83a70849 0x2152550c50d0142 0xdca551c3e307ce 0x19841ad85b9054e) (w 0x2a9e128890a954b 0x159239fc73f0b61 0x22da554c5b70402 0x111c2404aab8632)) (q (w 0x2abe0ee820e955b 0x1e5a558c44108b5 0x18e2559c4eb09ae 0x28b423f4ab58c3a) (w 0xd3c2dc4ab79492 0xd3c4f84ab98cc2 0x27c633082a7053a 0x2aee197811514b5))) (q (q (w 0xdca55ec1e5041d 0x10fc22d4abf8562 0x2b0e1ce847e9583 0x18d2562c0930179) (w 0x645414ac78c3a 0x16e61b285b89593 0x2b2e27984f10dfd 0x2b3627984f10e01)) (q (w 0x28be423801d145d 0x2b3e223848508d9 0xce2568c50f1029 0x271c14689950512) (w 0xa9c14e8240851b 0x2b4e1ce8480932b 0x130c3fb4ad58236 0x2b661d5847c95af)))) (q (q (q (w 0xdda56dc32f05d1 0x18443154add8562 0x2b860b8818495bf 0x159c2b18285040d) (w 0x2b96257862495c7 0x632573c44f070d 0x27c05e4ae9812e 0x27405c429f853e)) (q (w 0x11a623482e695d7 0x147a576c077150d 0x2bbe21483b70816 0x1fea535c39f14d5) (w 0x143c32b4af1949a 0x2bd60f682f495e7 0x1b2c3638681119a 0x1024202855495ef))) (q (q (w 0xdf41bd83b695f3 0x2bf6282847895f7 0x2bfe2b188f30ac9 0x29a580c1a512c1) (w 0x2c0e0cf819d050e 0xc9c19589951009 0x16741a74805938a 0x27c62d989f0938b)) (q (w 0x21ea582c0570759 0x152243dc48b0262 0x1544eb4b078b2a 0x2c261cc846e93af) (w 0x66a402c66b1009 0x199c3034b0b813e 0x4dc453847c8c0f 0x2c36277851a914f)))))))) (q (q (q (q (q (q (q (w 0x2742587c4c30f99 0x10641d64b118716 0x2c5623e847b1627 0x2c5e501834f06e1) (w 0xba42a183191309 0x26164c181d90bf6 0x261258cc56d0f89 0x14c0b149858216)) (q (w 0x19844454b1b82be 0x2c7e199836c963b 0x150a590c1d505d1 0x11c2591c59d03aa) (w 0x17dc2fe86390a7e 0x4143934b2585c6 0x14dc2a14b2781f2 0x197632e89f69653))) (q (q (w 0x2cae082808302b5 0x81c04f827b0171 0x45e08b8982965b 0x1c9a597c44708f9) (w 0x19944fb4b3181fe 0x2cce02e82088ccb 0xc9619288a911f5 0x21c619b84e910e1)) (q (w 0x2cd62bb853715fd 0x1c02439c66710e5 0xc944e34b378d6a 0x2ce6454836c864b) (w 0x2cba59dc4831119 0x4445984b2f828a 0x126c251845c9663 0x6bc0d882f0967b)))) (q (q (q (w 0xee403b8752967f 0xdec1be84270876 0xdfc077845e9683 0x19ac4414b4386f6) (w 0x14045a0852c968b 0x204426187ff0ce6 0x2bc425c832f168a 0x2d1e5a187d308a6)) (q (w 0x19b440a860f1021 0x17fa5a4c52b0cc6 0x183c2f84b4b8a6e 0x2d3e338852a969b) (w 0x2d46235803b08d9 0x1dc11082ab0ea5 0x130c5264b5380ca 0xb8c1618a8296ab))) (q (q (w 0xcdc31b4b5785d2 0x2d6e069837896b3 0xdfc5aec2b50be1 0x4345ad4b5f8702) (w 0xb0c0ec837896b7 0x17c25b0c2e305d2 0x2d261c0837f1692 0x15cc03288a10f79)) (q (w 0xdf41db83b90ad6 0x29cc5ac48a186f6 0x21dc40a4b639022 0x44c1bc4b658c1e) (w 0x10ec2964b6781a6 0x2dae2b68afa96d3 0x193a5b6c1d105d1 0xc2c520464f8b66))))) (q (q (q (q (w 0x111c243886696df 0x262a5b8c7fb10cf 0x15cc3de498b89fa 0xdf403280870776) (w 0x4c1bc4b7386f6 0x2dde2198b75803a 0x1fec5bcc4b91499 0x2de426e87fa96f7)) (q (w 0x1ef4044875296f3 0xeec1dc8573085e 0x57c03284910ffe 0x3641bd837d02b6) (w 0x121c09889c281b3 0x2dec5ad80d906f2 0xde45b9815c81b3 0x2df62b983ba96e7))) (q (q (w 0x76a5bfc37b06fa 0xcdc31d4b8184ba 0x29cc5c2c5991707 0x122c3ff8b551022) (w 0x14b25c3c4870ff6 0xab44454b898ce6 0x2e1c5ad888c9117 0x2dce0b68b7296b7)) (q (w 0x2e2e1c0837d1451 0x3645c3813116e5 0xdfc5ad87fb1432 0x2dda06cc0d906f6) (w 0x1ec5bf4b5b886e 0x2d825bbc7bd16e7 0x4441bc4b61865e 0x18d2069cb6101a6)))) (q (q (q (w 0x1ad40e24b61866a 0x17c43068b62971b 0xe041bf862709d2 0x2e3e5a187fb056a) (w 0x19845c8cad116c9 0x17c430788150c1a 0x2e3c408838106fe 0x1dc406987d3056a)) (q (w 0x17c2069c7e701b2 0x3661c0837f0c1a 0x2e3e25c84e915e1 0x23ec1b8827d04ad) (w 0x199c4038795171e 0x2e3e069880d066e 0x2e4e23d841908f9 0x11ba5cac48508f5))) (q (q (w 0x2c225cbc46d07ee 0x1214223837916ce 0x2c260b680d3101a 0x1ffa5b3c5711715) (w 0x2e6e3fd8b9996aa 0x2c265c788111612 0x2d6a5c7cb550ff5 0x265c5844b5b900e)) (q (w 0x1ef2069c0d3101a 0x1f9c2b585811716 0x11ea584c5771006 0x11fa5c5c47900be) (w 0x2e7e0a08b9d8752 0x180a5b3cb670f79 0x12145cd46038cde 0x872301c6030912)))))) (q (q (q (q (q (w 0x20425cdc065055e 0x180e5848603126a 0x204249ac1410901 0x16642a14b0996aa) (w 0x2e8e1cd85449743 0x1fec1bd837f1431 0x1d4c03f89e8974b 0x1f4c4508427085e)) (q (w 0x205430785f1056a 0x1ef453982ad0cc2 0x27a61c0837f16e6 0x2e9e5aa86591021) (w 0x1dc25d4c3a90901 0x180c40680d313d2 0x42444b4bab8fce 0x57244bc447090e))) (q (q (w 0xdec1bf8a199432 0x2ebe3138a72975b 0x2ec6243810f02bd 0x2e3a5d9c86f06d9) (w 0x183c5af87d31762 0x205409a8baf1022 0x219c5d387fa971f 0x1f9c0698bab171e)) (q (w 0x293425c8b58971f 0x2dc45aa88110c32 0x183c44b881096e3 0x4d45d887d316be) (w 0x204244bcb71102a 0x29345aa84b9170a 0x1f9c06988970ff6 0x10bc4504897971e)))) (q (q (q (w 0x201c3ca828d0ea6 0x22865b98770851b 0x146c213817f0181 0x183c5c84a4d8972) (w 0xab403f8a4d16c6 0x22843de8b010ea6 0xa343e98b5f0c1a 0x13a45b147538ee2)) (q (w 0x2d7c3068b651022 0xa343e94a4d89de 0x1fea146c753149a 0x1dc41468753968e) (w 0x20345c7889701a6 0x2e2a146c7e70c06 0x120c5c548978bea 0x200a526c501088e))) (q (q (w 0x14a41d5842716d6 0x4243fd4b6388fe 0x1ef25b2c15d175a 0x2dae032808116fe) (w 0x2e1a5b8c13516ca 0x2d945bfc49116f6 0x4b40ad4b65826a 0x2d965b58b64970f)) (q (w 0x14045268b7b16c5 0x17341b94a4d8282 0xa3452687fe8b9b 0x2936301880d01a6) (w 0x38c5b1c32f16d9 0x1fec5a1845f0fa6 0xdfc5b984830f7a 0x2934406877106f6))))) (q (q (q (q (w 0x203414687ff16ca 0x622069c0d30c06 0x12e407187d3065e 0xdfc578845f1686) (w 0x178a146c7fb06f6 0x120c1464a4d855a 0x2dfc3b8428d81a6 0x19cc298428d851a)) (q (w 0x2d6e00c8b5a95e3 0x2d6a5a0cb4115e1 0x14ac21b843309f6 0x1fa25b2c8070a62) (w 0x764541839b0206 0x174c2a1854116e2 0x2d943ca8af1086e 0x40e1468b410ee2))) (q (q (w 0x15b4578842715f5 0x40c29b8803051a 0x15fc5b388028207 0x40e3f381030aea) (w 0x3ec161844f01c1 0x2de408147e98256 0x2bc600c8b748207 0x2d6a563c599158d)) (q (w 0x2bc257dc433100e 0x4d45ce4af1900e 0x2d6e19e81889683 0x22225b2c4dd08d9) (w 0x2dc41bc48898cda 0xdec1be83ba96cf 0x2dc627c8af096d7 0x14c41fa8b758826)))) (q (q (q (w 0x183c40a86630a56 0x61c19b881116be 0x2e943e980d30312 0x2de43f3828d0206) (w 0xad42808b4896f3 0x1f4c3f3828d09ba 0x2dc2081cb790206 0xdfc5a6428d8a06)) (q (w 0x19c429845038702 0x2d26081880d09c2 0x19c45a4828d0a5d 0x12da146c103101a) (w 0x11345c5467189a2 0x40c5a7880c9693 0x2dd41468afb09a2 0x12241468437051a))) (q (q (w 0x57a081c103101a 0x19bc4f1428d820e 0x3024f1c48d0913 0x2d3621c8afb812e) (w 0x2dda5a7c1031731 0x10542ed4b718afe 0x26545788b710bc6 0x220c563861b09ca)) (q (w 0x201c3ca859913a6 0x2d1c3fd8603101a 0x2dc64088a73066e 0x1e541198ad11571) (w 0x1e544cf8815100e 0x2b445524ab9900e 0x2a9655c88150f2a 0x1f4c197827516ed))))))) (q (q (q (q (q (q (w 0x2dc4552860f16be 0x2a963f38603101a 0x40c3ff89e90fcd 0x1ef24f4c603101a) (w 0x28241bc8b73039e 0x1f4c15989e91456 0x20543078b5f0be2 0x2dc42238aa50cc2)) (q (w 0x1f9c069838106fe 0x2d1c3fd8603101a 0x27a60718922839f 0x219e0e788670ee1) (w 0x1f9c5af860f102a 0x2d9a504c4e91022 0x121c301880d0732 0x1dc418a80d30fd2))) (q (q (w 0x28243e98603839e 0x20404383788fd3 0x1fa422d87fa9413 0x1fa61bd837f0972) (w 0x1fea515c2070ac9 0x180e4088b4f0c06 0x20545aa88670ff5 0x40c3ff82b50a06)) (q (w 0x20443f386030fa6 0x43c243888c8207 0x117c0718b5a8a07 0xdec1bf85030ff6) (w 0x1fa40e7877101a6 0x29cc31940d38206 0x34c3e982b501b2 0x166431387e90fce)))) (q (q (q (w 0x141c23d40d38206 0x77410840d9889a 0x73e226847a8207 0x2262301c5991611) (w 0x88417e82ff058a 0x200c3de81fb043e 0x34c403856d0ae6 0x1f9e084846e8c67)) (q (w 0x2eb43fd47e9888e 0x219e06981370fd2 0x2824446c2c705f9 0x15cc40187bd03f6) (w 0x2dac504c0d30ada 0x20344338065026e 0x1502433c0d30c12 0x17e4539c5451702))) (q (q (w 0xdfc4ba845e954b 0x1fec069812f06f6 0x2dac0328a1892eb 0x1fa43fd837b06fe) (w 0x34c09b88670ad6 0x2dac03281608fd3 0x286624687e890cf 0x1fa424386030ff5)) (q (w 0x2ae6071815a8c07 0xdfc5b5806508be 0x28243194ad186f6 0x12443fd8ad10c67) (w 0x4c43f486030ffe 0x14dc2a08a19101a 0x180e56887fa8923 0x1fa4248856b090e))))) (q (q (q (q (w 0x19a444144918262 0x28662b68ad09413 0x1fa450c84870ff5 0x124624888030262) (w 0x1fa4248848d1019 0x1fa60fd82fc8923 0x229a50cc10f05c9 0x1eaa453c05500ae)) (q (w 0x4240af47ab8732 0x124e2be849295a3 0x219a319c56b0c65 0x124c4068633090e) (w 0x124406987950f56 0x2042249c9750923 0x12543ff8b550cca 0x124e24887fb0926))) (q (q (w 0x203431984910c05 0x12e431c44918926 0x34c09b84908927 0x74407d82e48923) (w 0x180e12d81da892b 0x7ec401856d0ab1 0x34c1c0837d03ba 0x19962b685548c67)) (q (w 0x904578862312c9 0x15040e683931506 0x34c40387950a86 0x9044708af08f57) (w 0x16dc3d5859d0b36 0x277c2b283a70756 0x111c40387950a6e 0x1eae06981fb0af6)))) (q (q (q (w 0x2daa3ffc4911141 0x15fc4018b530ada 0x1ffc3de86330f56 0x1dc43a984910ee2) (w 0x42c39546338922 0xeac573475381f6 0x1caa3d5c47f08f6 0xb82433c0f9020a)) (q (w 0x21fa450c1d10582 0xd14442487f852e 0xf40ed48e18686 0x25d629b87be92cb) (w 0x2b9e19b866b0c75 0x2ad6120832b1569 0x2bc607480f10d09 0x1d0a584c4c31259))) (q (q (w 0x1df40098019003a 0x2d3e1878240968f 0x25f45a9c12f05fd 0xe4017821896ab) (w 0x1dce3b982d696b7 0x18ba57ec44d15f9 0x10842404b67863a 0x11fa5b5c0a7074e)) (q (w 0x25d25b8c1370916 0x93c31849758af2 0x1c725b9c31d05aa 0x2dd60af89c301f2) (w 0x6bc09782f50f19 0x1c725bbc11b0362 0x243e48782e301a2 0x298a4e4c1d51391)))))) (q (q (q (q (q (w 0xcbc4874b7980f6 0x6ac4c982bf00ba 0x1522487c2bf0f4e 0x6ac19c49938716) (w 0x2dee48789eb0f4e 0xb843d381ab1391 0x21444f582bf16f6 0x12e445b490f921e)) (q (w 0x221e0a288869393 0x216a4f5c33d05c1 0x8044d34b7b857e 0x2dfe0a18480934f) (w 0x41c0ad4b8189de 0x2e4603a8156971f 0xbd25ccc8a702c1 0x1c725cec1b1035e))) (q (q (w 0x2e960098019003a 0xdc249dc1d51275 0x1e3459f83410662 0xa3c1b94ba7921e) (w 0x2eb61a08b3e9757 0x1c125d7c3eb076d 0xa3c1b64bb18dfa 0x19ac5d34bb593b6)) (q (w 0x18262c08608974f 0x12025dbc3f90735 0x1e125dcc6570bea 0x2eee2b5858116f2) (w 0x2eec5dec66f0c09 0x2eee244848d0ece 0x1e9c283850d1749 0x2f062b78556977f)))) (q (q (q (w 0x6bc17a897b14c5 0x41c487878d0362 0x2eec3d6857312f7 0x150c5db85449787) (w 0x15e429b81d1130a 0x2e9c3d887990986 0x2d8e0878b62930b 0x1e745e18785130a)) (q (w 0x17f442d498590f6 0x22841204985930a 0x7dc2ce8ba78672 0x14dc0e8821b0a86) (w 0x15ac2b98785055a 0x2eec3d687a70356 0x86c0fb8ba69787 0x1e9c0d582ad0b3a))) (q (q (w 0x15e429b81d10a86 0x26143b38b790f0a 0xc8c45049859786 0x2e9e197836c9143) (w 0x21fc487878d175a 0x2f0e3d381ab1142 0x26143d0856f1769 0x2efa5dacbbb0f5a)) (q (w 0x68c05c80bf07ea 0x19403a8749013e 0xce44ed8a63051e 0x6ac5ce8bb50236) (w 0x15bc487878d0f4e 0x2eec3d689850f42 0x25ea1facbc30f0a 0x1e845e187850ade))))) (q (q (q (q (w 0x1d265dd87ad130a 0x1d243b38bad07e9 0x26c21fac90f0f1a 0x2c5c5018339069e) (w 0x4cc040815a8e93 0x21c163871c921f 0x7ec487815b05fa 0x25ee2b9820e921f)) (q (w 0x56c48780650f0a 0x2e924c2c1ad035e 0x26c63d384e709aa 0x1f52501c57316f1) (w 0x27c433087fd138a 0x15b42b987a10f0a 0x15223eac7a70356 0x25243c447fd83a6))) (q (q (w 0x19a45ac49c587ea 0x196632c89d2962f 0x1e240d681b105b1 0x13a44414b7987ea) (w 0x2ed6261895c974b 0x2eaa5e1c03d0735 0x1e625d5c3410632 0xfd43c484e91292)) (q (w 0x167c21b85e2978b 0x2f2621d852e978f 0x136e223848309b5 0x23d244dc3371135) (w 0x276a0d5c7a70356 0x1e3459f8bab0ae6 0xc6413a87850356 0x1eb40d681b105aa)))) (q (q (q (w 0x6ae1fa87891776 0x1eb23d3c31906ed 0x6aa3eacbbb0faa 0xc438e49db8cd6) (w 0xbf4110821b058e 0x25d40fd83ab08ee 0x5c431285fe9757 0x2efa06fc31701be)) (q (w 0x67c0c2818907fa 0xc5e1a0811b01be 0x2eac3c68b3f05ea 0x14dc3ea89db055a) (w 0x6bc2b5856d0f42 0x111c07182d50632 0x1e1416c89490f32 0x6c45dd87ad1406))) (q (q (w 0x18961fa8789035a 0x1e345ce8317167d 0x111c1fa8bab0a6e 0x13c43818acc862f) (w 0x1f563d287910012 0xb5418c8579062d 0xab40d682d901c6 0x1e140d889490f32)) (q (w 0x1eb41fa87891406 0xfac1df43179776 0x146c29087d5029e 0x18ac2ca85dd084e) (w 0x12f45d84bab8c1e 0x16a42bf8bab098a 0x1e842ac8557081a 0x183c15685f1062e))))))))) (q (q (q (q (q (q (q (q (w 0x6cc00481af0f62 0x6c416c87a50f22 0x1e64241879d035a 0x1e2450187851292) (w 0x1eb43da862507ea 0x6ac33089db1776 0x140908b9c862f 0x2eb41b640098012)) (q (w 0x1e1448782ad0f1a 0x1eb42b685730f42 0x155c1d246259776 0x2a8c28d83b70c86) (w 0x1c8437c85970782 0x2cfc00486930d2e 0x18ac1138005035e 0x6cc2f884570986))) (q (q (w 0x165bc81b10c1e 0x109c2bf82ad0bb9 0x83c1df85a90f0a 0x56c3d080650aae) (w 0x1894002878d130a 0x18ac22b83190b2a 0x2de407185f105aa 0x6b40d881af0c1e)) (q (w 0x1e245dd87ad0366 0x130c3b38b7707ea 0x6aa002c79d0f62 0x14004c7b50cc2) (w 0x121c245879913b6 0x2dd2002c3170ece 0x4dc0028161114e 0x11b41d389b0844f)))) (q (q (q (w 0xc5e223800512ea 0x2eac38e84b916a1 0xe742d48931165e 0x1e842b685590aae) (w 0x1e642f88447062e 0x1e745bc80e301de 0x6cc0d881af0ce6 0x89c3b380050356)) (q (w 0xfd43c48bbb0f5a 0x11b218bc7b10c1e 0x2de40718317178a 0x1d9c4e28799088e) (w 0x15fc1568005044e 0xc5e33981aa844f 0x89c3c681ad1101 0x1f521e0c3f50f12))) (q (q (w 0x12e428e85210856 0x1ec430785f108da 0x5243cc866b088e 0x46c0af8767138a) (w 0x6cc0d881af05ea 0x89c3c680050356 0xf0407183170f3a 0x2ddc0ae40098012)) (q (w 0x1940028a030ece 0x1e1416c80e314c6 0x6c45dd87ad0012 0x15cc0d683f50f12) (w 0x2eec3d680090f0a 0x262488770800b 0x1c320d5c3810e15 0xe0429a41ad8702))))) (q (q (q (q (w 0x6c61c0870e835f 0x220d9c4471729 0x43c3a942279686 0xf06335889a862f) (w 0x1d221fac2b11461 0xb0c24a44918cc2 0x14d62638aa2892b 0x189625d84c10795)) (q (w 0x2c6237cc01d1591 0x1ec465470b8ae6 0x79c034820e8e1b 0x1c3e1fb8bc280d3) (w 0xbcc0f5830515ed 0x86a38ec00505ea 0xc1c17847218b02 0x249c2ab4749860a))) (q (q (w 0x2e0a3a9c26d04d6 0x17ac22e47678cb6 0x1e1602281ee8ee3 0x1e2609a812b0e71) (w 0x116a3c6c44d0901 0x3ca3c8c4c71212 0x3ce00286750d16 0x57a3ccc245038d)) (q (w 0x195a3cec12b01f6 0x7400f47a18b7a 0x1e963af80190026 0x14b23d6c4c30a35) (w 0x146a3d8c43709c2 0x1c123dac49d0946 0x97c5a747058946 0x6740c38189050e)))) (q (q (q (w 0x12c090425f833e 0x11fa3eac2f305e2 0x11fa44dc05d00c2 0x1eaa465c05300ae) (w 0x6c00785010276 0x215e15b8856921f 0x249e28f83e50a39 0x1e4a4a4c0051349)) (q (w 0x144494793800a 0x19d600286749127 0x19e2005c0050015 0x144054679800a) (w 0x1a1600286849017 0x1a0233dc0050cf5 0x143654681800a 0x1b3600286cc8d97))) (q (q (w 0x19fa363c0050d8d 0x14361467f800a 0x8c600282308d87 0x22124c2c0051421) (w 0x1452b4885800a 0x26c60028a24934b 0x28ea4e2c0051501 0x1446649db800a)) (q (w 0x280e0028af6919b 0x1dca470c00511c1 0x145784773800a 0x1214243877e800b) (w 0x3e4082880e9423 0x1a0436081f0944b 0x1bf637e87149477 0x159238ac6810d95)))))) (q (q (q (q (q (w 0x295e29b81fb0af2 0x1d8a531c0890431 0x17042ee4a81885e 0x71434086b69547) (w 0x2bc604481609593 0x7be36386bf03dd 0x7400980190e89 0x1a141e54af79056)) (q (w 0x273c16187429633 0x17b42ab4b3f85c2 0x176a5a1c1e505ea 0xd144624b4f8afe) (w 0x4f423d4b5183d6 0x122c2984b75889e 0x98c130818c96ef 0x244e0db891284c7))) (q (q (w 0x25da4c8c5fd1321 0x1c4c2644977826e 0x2b22250c4a10d8a 0x132616a82d70052) (w 0x2312389c1d70a91 0x23844428a0104e6 0xc7418d84c7097e 0x7f41d5856696f3)) (q (w 0x2e7613685b0972b 0xbfc17d81f311cd 0x2eae1c68b1891cf 0x2cd25d6c3530fe5) (w 0xab43e44b358b1e 0x16342c986349777 0x40e0818564977f 0x150a5e2c5910b1e)))) (q (q (q (w 0x2f125e5c5411786 0xab43e4857300f2 0xf4c14787a50aea 0x2cd441f83dd07b2) (w 0x16341e98bca966b 0xac459a4bc58b22 0x2f361aa8846966b 0x1d7a5e7c5731775)) (q (w 0x15d42b24bd18562 0x1594030856297a7 0x164c22385fe97ab 0x6ac3804bd78b22) (w 0x24d61d5893497b3 0x84a5edc10b13c9 0x1f2415887a500f2 0xa3c2a381d1037a))) (q (q (w 0x16341ee83d907a6 0x20d441f856d0b22 0x1234243839b166a 0x2f761b38bdb07a6) (w 0x1baa5efc1e505e1 0x2c6c0af82e301b6 0xd9c5ee8bdb020e 0x2f6e15a8bde86cf)) (q (w 0x21943f94bad975a 0xab45d687c897bb 0x1f7c59a88350682 0x4cc375436786ce) (w 0xac447e4bad8252 0x16341ec83d30b1e 0x2eee2b78bba91fb 0x794108807517a1))))) (q (q (q (q (w 0x2d1c14783530fe6 0xf4c1ec83dd06ce 0xab43e48b35106a 0x1d659a88351776) (w 0x10f41b3c48f1789 0xac42be85d90c16 0x163c1b58075107e 0x1d62c683d907a6)) (q (w 0x15f4305836711f9 0x6f44d043678cde 0x16442c68213077e 0x1fcc0a182fe891f) (w 0x1e410881dd03ca 0x1e943e48075051e 0xf4c1ee83d90562 0x1d61b3883f1776))) (q (q (w 0x2f121b3c0ef02a5 0xcdc5df460b92a6 0x163c2c9865091fb 0x2eee0f288f8966b) (w 0x1b2a5e2c1e50421 0x2ccc17d4bd18636 0x2ccc17c4bdf85f2 0x2efa599c2bf10a2)) (q (w 0x8f4421899d0cb6 0x2efe18d89228cb7 0x2bce2c7859315e5 0x158a03ac2ad00e9) (w 0x264a5f0c5910b1e 0x15d441a4993837a 0xe6a5f2c07517c7 0x1e40814be78076)))) (q (q (q (w 0xac43d2828f179e 0x2bfc41f82ad0f92 0xf742c88075106a 0x1d62c783d307b2) (w 0x40e2a189650a81 0x1e962c8858d0472 0x1d24b2c13102b5 0x4140ad407597ca)) (q (w 0x22425e7c12f15ff 0x1baa448c6eb175a 0x68a5f2c0fb0216 0x111c43d4be980b6) (w 0x26b602e89ac97d7 0x237a515c3ab1455 0x200246fc5910b1a 0xbc2400c5910b1e))) (q (q (w 0x19e443e4bed927a 0x2fbe07c86ea90fb 0x2fc630884bf0c55 0x29760f28a5d05e1) (w 0x5725f9c07b0425 0xeb25fac47d160a 0x6f416a4bf780c2 0x2fee307862c97f3)) (q (w 0x182a5fec4bd1291 0x3bc40b460b8afa 0x4c44e187aa97ff 0x300e18c895c9803) (w 0x2d3a602c05b0759 0x2d3e03a858d0b1e 0x2cd6330835b1669 0x1d42c6858f13a9))))))) (q (q (q (q (q (q (w 0x3ac0728a0293ab 0xd0c50a8678980f 0xa5401689a50da2 0xefc1d182450ea6) (w 0x1ec48e8211041e 0x2a45a787c903ca 0x160c1ec83d3087a 0x20d42ef8427100e)) (q (w 0x163c03a85db0ad6 0x302659a88470b1a 0x1ca424782490b2d 0x18b425e83e90d8a) (w 0xd4c1b98319116e 0xe7c47e88430c1e 0x1f2403d891d077e 0x20ac60487f3169e))) (q (q (w 0x2cd442388070b06 0x177c21385db0ad6 0x20d403a858d0b1e 0x83c0de8546891f) (w 0x16445a787c903ca 0x109c1df838b106a 0x15ac21d875f00ee 0x16342c785df0bb6)) (q (w 0x233436348fd80ea 0x11bc01c81da9813 0x8e424184470a8e 0xb5a605c5910b1a) (w 0xae4606c3730632 0xe3c0a9898506a6 0x2d3c605881f01de 0xef41df83a30716)))) (q (q (q (w 0x23f43f98a170fbe 0x123c21d875f00ee 0x15ac21389d5106a 0x16342c785db0bbe) (w 0x123e3be8075100e 0x23f62c8858d0a81 0x220416b824b0d8d 0x160c038814b119a)) (q (w 0x23f24eac2b5100e 0xd0c4ea83b90716 0x77446282f5068a 0x237c3ef82b50aca) (w 0xe7421385910b1e 0x164411e8be11456 0x16342c780750bba 0xee659a884705d6))) (q (q (w 0x2752515c11d02a1 0x1c724eac14b177e 0x220416a80e5063a 0xbd40ee821d037a) (w 0xefc032807113aa 0x2d442b688fd0716 0x160c46f87df056a 0x1d42ee8427100e)) (q (w 0x2cd4423858d0b1e 0x182c41f83b9106a 0xefc4c9820e8e3b 0x1f242b781e500f6) (w 0x20fc1dc88350e3a 0x1d42ee84270c16 0x1f221dcc58d0b1e 0x1ec52a471d91be))))) (q (q (q (q (w 0x20043e485630ae6 0x182c41f85910b1e 0x150c1598bf89003 0x22dc261881f17ae) (w 0x237c3ef836d0632 0xd4c03a85910b1a 0x2cd442387a511bf 0x19ac42183b90fe6)) (q (w 0x237c59986731056 0xee43f9880106a6 0x8f42c785dd084e 0x2cd442380750b1a) (w 0x19ac42186731056 0xc6c18e88928773 0xb6416a802101ca 0x8e40de81db041e))) (q (q (w 0x1f7c3e488070b06 0x1e960728b188473 0xb5416b84bd0382 0xe8c1b68319116e) (w 0xefc1dd842b0852 0xacc11c85470716 0x16342c1823d17be 0x1ec03a88070b22)) (q (w 0xd4c2a587df0f92 0x12f44a486448473 0x210a400c60f0a26 0x2cd4423866b0472) (w 0x217a11cc6731056 0x6fc0e0811f023a 0x7941a1820f05ea 0x8e43f982b517b6)))) (q (q (q (w 0x211c2b588070b06 0x15fc3e4807b166a 0xadc16a42398fbe 0xee411c8be291bf) (w 0x8f41a98b328473 0x29644d248fd8a96 0x151c1c58aed13ab 0x1d4c10781bd048a)) (q (w 0x23f43f981e5178a 0x211c2c8858d0b06 0x1f2403d856b166a 0xee42bf823917c6) (w 0x191211cc6731056 0x123a1dcc4f30b56 0x271211cc77d0472 0x1bcc1c8448f8056))) (q (q (w 0x120c294477d8d0a 0x271626e850111fb 0x1ca252ac4bf1561 0xae44c24a598cfe) (w 0x10c638484309563 0x112c163813912d1 0xefc1f485208897 0x1c5c27a47098856)) (q (w 0xaf42f849698d92 0x2cd60f28a6c9667 0x8425a7c07b077d 0x78c33d4bbf84de) (w 0x185c4424bd78d8e 0x2f8651e8a0097bf 0x2f8e308849b0c55 0x2fe6309831b0c59)))))) (q (q (q (q (q (w 0x151a605c33706dd 0xd4c1ba4c0f83a2 0x304e26085209823 0x151a60ac8cd05e5) (w 0x303a60bc5910b1a 0x1b0c35e4c0f8716 0x306e0a189cc9833 0x11b260ccc1903e1)) (q (w 0x24141b64c1d81c6 0x30864be81a2983f 0x260a611c1070471 0x1baa4c1c6eb0566) (w 0x8e40b089c31196 0x1bac07c8238984b 0x27a618c89e8984f 0x2e0a613c081184d))) (q (q (w 0x8e2614c66d09c6 0x3e46124c2b8262 0x122c2808c2b02be 0x156a415c82b0472) (w 0x12543754c2583ba 0x30b611c8081010e 0x182c41f85730e39 0x15cc41f471d8ad6)) (q (w 0x216c11c4c2f8c16 0x17942ab4c31857e 0x16459588909867 0x4bc0d182ff16aa) (w 0x2d5611c83d906a6 0x30d633f86d90641 0x1b1a57fc08715fd 0x9dc2ab4c37971a)))) (q (q (q (w 0x2c34b4c3984de 0x3140148c3b8faa 0x219446282d50096 0xe6a61ec2b51246) (w 0x56c2438c3f8066 0x310611c83d302be 0xb5407181bd0a8e 0x310e2c8858d05ae)) (q (w 0x214417d87df0566 0x2e9a622c239026e 0x25cc3754ba780ea 0xd143614973814e) (w 0x69c42386a70686 0x8e40a3858315e6 0x26841df4af38682 0x1634579842f00f2))) (q (q (w 0x26863e4882b0b22 0x210c42383431001 0x177c41a866b0cc2 0x16342c785dd0aea) (w 0x109c4158075100e 0x268428e851f124e 0xb540de81bf1056 0x1fcc5d387df056a)) (q (w 0x20063e48341188a 0xdb44ce8c0f1611 0x163411e8b63103e 0xd0441580750b22) (w 0xb5a493c2391002 0xacc44880871572 0x4dc17f82fb03f2 0x1f7c11c88010682))))) (q (q (q (q (w 0x2044b9499d924e 0x8f40ad80870112 0x8f6071823907b2 0x1bac0ee80870431) (w 0x46c09a812b05ea 0x6f411e823900ea 0x1fcc15a892305aa 0x1f7c4008341133a)) (q (w 0x2f4c41a4801924e 0x163c0ee81e5106b 0x130c31749278b22 0x17a4423865b12e7) (w 0x249c41582f117da 0x196e61887f31002 0x8e418a810f1881 0x267432d881e933b))) (q (q (w 0xbcc5f289828cb7 0x196c08d81350256 0x30c43f982391002 0x30b45c7465b8f92) (w 0x196c09889838472 0x77441a465b8472 0x16442c788c517b6 0x211c49e8c42906b)) (q (w 0x20d43f98c4506aa 0x196c3ef87c91002 0x4dc41a87f2933b 0x200411c87c9133a) (w 0xbea4cec65b0fbe 0x24f6159893d179a 0x151a11ec3530479 0xbfc0fc88910076)))) (q (q (q (w 0xd4c11c85910b1a 0x2244043815a8b23 0xd4c11c82ff03f2 0x8f416d81bd0b22) (w 0x30f43f942db927a 0x20040a3880705b6 0x8e44ce865b0fbe 0x46c09b8bdc85b7)) (q (w 0x1f7c400823905b6 0xb1c4b342db8cb6 0x3c41c784608b23 0x1a4c0c486790972) (w 0x51c403812102da 0x1fca32dc0c30472 0x194107892714b6 0xba40de87c902b6))) (q (q (w 0x308c16d83190472 0x279437548019306 0x200409a812b17ca 0x200616d83190472) (w 0xb6c18c80751281 0xf4c1cd8c169123 0x38c16c8105037a 0x20043ef8453056a)) (q (w 0x19ac42149278472 0xc6403a834106e6 0x1104254493d85b6 0x1984423860f11c2) (w 0x624215842902ca 0x130c18e84ed0a36 0xd041b9893d0c4e 0x201c2c183dd07a6)))))))) (q (q (q (q (q (q (q (w 0xb6c18c851100ea 0x1f7c415892708a6 0x22443f988351002 0x8e21eec8010fbe) (w 0x207c243815f0212 0x8e43e483dd0b07 0x124c22e43dd9856 0x211c42983591086)) (q (w 0x8f41b6834106aa 0xc6403a858d0b26 0x86211ec3dd05b6 0x2d6c44081bd184e) (w 0x201e11c807501c6 0x21c040865b0dd5 0x774025880702b6 0xdb41a088c505e6))) (q (q (w 0x1fcc15a823900ea 0x1f7c16d8319047a 0x2b4211ec3dd1002 0x8f42c143dd890e) (w 0x233c179423d8472 0x46c16d831900ea 0x8f409b87f3056a 0x8f640087df0472)) (q (w 0xb6e11c810517dd 0x17f437580570901 0x56c4e782e3141a 0x8f4277832f020e) (w 0x164c32b45838472 0x164e11e84ef0b1e 0xdb232dc4ef16a9 0xd0441a480180ea)))) (q (q (q (w 0xcdc4788842900f 0x164c40088470632 0x1f7c41587c9100e 0x8f432d87f30b06) (w 0x8e4243847a8b27 0x13bc2c9881f088e 0x7744624593847a 0xdb410c83410cb7)) (q (w 0xb5c4408319037a 0x20444787f3056a 0x8e403a80e305b6 0x113c56983bc85b7) (w 0x1d7c375842f1003 0x19404380890102 0x160c3ef82db02b6 0x8e4415823d09de))) (q (q (w 0x8f611c81310b26 0x20fc11e85730f91 0x1c7411e45838c16 0x182e078867a8b27) (w 0x1772375c1bd1101 0x8f238ec089087a 0x1c740ad475f985e 0x163c2c987df05b6)) (q (w 0x1d42c683d907a6 0x8f42b5882b0a22 0xb6e11c875f0f92 0x1d7e11c81d31759) (w 0x1f7c3af88f90fe5 0x88411181dd0b26 0x46c11e856b00ea 0x160c38e858305b6))))) (q (q (q (q (w 0x16341ec83d30b1e 0x20ac288823900ea 0x84a03ac23d0ad6 0x127c2f84239805a) (w 0xb6e20689b2847b 0x83a1e9ca4f177d 0xf660f28bc50f32 0x127e10787990421)) (q (w 0x1b7418f82250691 0x160e33c86810dc6 0xd1a2c6c62905b9 0x26cc429830504ee) (w 0x95c33e83008b1f 0x164e03a866d06e6 0x8e233ec30b0be1 0x8142b34239804e))) (q (q (w 0x183454982fa8e3b 0xd440db82408ebf 0x1d417d82fd0696 0x1f7e0118a8a8f93) (w 0x1fce01180290425 0x201e2c585890be1 0x207e2c288e91081 0x192420686150795)) (q (w 0x924109482b8c96 0x164e53a8592906b 0x217a41fc34314f1 0x18a421c2b5037e) (w 0xc143244847813a 0x1b7c190485f8c2e 0x16cc4fc48918c4a 0x6405348f18aea)))) (q (q (q (w 0x68c219843b086e 0x1c02493c0750a5a 0x237a49ec4c7097e 0x70444048df8636) (w 0x17a4315494181e2 0x1edc47a87f892cf 0x261c503498380ea 0x261e2cc88830632)) (q (w 0x180a4cec59915cd 0x16cc5e94603806a 0x1bc435b49a18a6e 0x27962f985408d6f) (w 0x1502503c6690fd9 0x26843ed4a4f8aea 0x14dc5274a758fca 0x29e63ed886b149f))) (q (q (w 0x9021a7c075069d 0x1d4457424180ea 0x21be03a886e915f 0x23ea3a5c0750e95) (w 0x1d419548fb80ea 0xce603a83388657 0x253a4cfc075133d 0x1d44da494f80ea)) (q (w 0x226603a8898936b 0x27d24e3c075138d 0x1d419d49f580ea 0xd7e03a835e8677) (w 0x95a009c0750025 0x1d4454425780ea 0x6603a80189153 0x265200ec0750039)))))) (q (q (q (q (q (w 0x1d4248499580ea 0x27c603a89f08923 0x23d2402c0751009 0x1d459c48f580ea) (w 0xc9603a83249517 0x2ad243fc07510fd 0x1d412f4ab580ea 0x2bce03a8bb284bf)) (q (w 0x239a37cc0750df1 0x1d448948e780ea 0x3ce00480f280eb 0x1e8a489ca3f1081) (w 0x2ce60db87b71342 0x1cca5aac2510b2d 0x184c5204b5b824e 0x19cc19789b49483))) (q (q (w 0x2e9e009875496c7 0x1cea09fc13f05fd 0x9bc50049cb9396 0x19fc51c4bad84e6) (w 0x7400c87409473 0xab46084bb38026 0x2e9e00c8ba6977f 0x16742a14bcd803a)) (q (w 0x2f762bf8bd3839a 0x15fc0e6859d0a91 0x5c0db89ca97cb 0x272e00d81b90022) (w 0x2fb61cd80870445 0x2fbe437887f06d9 0x303e009801d0e4d 0xb52608c8a110fd)))) (q (q (q (w 0x17ec2a24c178bd2 0x1ddc07787d89847 0x305e60b862e984f 0x2e21b2c3650f41) (w 0x4143a247a1813e 0x5bc1204c2b81f2 0xd841ae8240985b 0x30c64ba883a985f)) (q (w 0x30f60fa80a300c5 0x1fa212fc16d04bd 0x6460747e9858e 0x310613781f0981f) (w 0x6245f7c16f17dd 0xff4155809a9887 0x21bc621818506da 0x2045c34bef97de))) (q (q (w 0x97e093825e970f 0xdc41bb82a110dd 0xc9c43f89f4988b 0x1cca193cc45066a) (w 0x12560408087092a 0x27d60fa80810431 0x2eaa623c57f0441 0x3b43424bab871e)) (q (w 0x6c12f4c4981ce 0x312e12782d484bf 0x313633484330a59 0x23d24bcc979077d) (w 0x240c12048f58ce6 0x16644f24903985e 0x2efa4f2cb590afe 0x1b0c4a64bbf8ce6))))) (q (q (q (q (w 0x313e12581c4929b 0xdca1f2c3e5076d 0x155c4194c51932a 0x16242c381dd03f6) (w 0x315615a880698a7 0x9dc62bc2511471 0x316e261845c98b3 0x3176093812d101d)) (q (w 0x28d262fc5b70ac9 0x49c39d4a3580fe 0x41c19c82e898c3 0x150c01d8bb698c7) (w 0xa8c51a403b8a8a 0x49e0938754946b 0x2ede26884e10039 0xefa632c1710f2d))) (q (q (w 0x74c1cd4c67829e 0xd7e2dc835e98d3 0x16e65b689dd0075 0x2e9e2688bb7174d) (w 0x31ae120807518bd 0x137e26784df1799 0x2d6a636c06b02a5 0xb440b4b5b825a)) (q (w 0x239e61788e6902f 0xdb2630c12d18c1 0x239c44e82a1133e 0x12fc442489d86a6) (w 0xc6446748e7898e 0x276e13789da98df 0x29642cb4c7185ea 0x31ce18c885894b3)))) (q (q (q (w 0x61a5ffc38b17fd 0x267c1bb4c7582e2 0x6d40db821a98ef 0x31ee0f6871498f3) (w 0x90263ec0a1017d 0x67a14cc2a30532 0x317c12042a398ca 0x30bc18085fb058a)) (q (w 0x31fe1258c3498cb 0x10bc1de4c81860a 0x210e0e088429907 0x23ec1b8827d04ad) (w 0x3216147821284af 0x2e424f0c42f13c1 0x3bc4c64b91834a 0xdee1bd8baa931b))) (q (q (w 0x21ba5d5c4ab1799 0x9640ed4c878b42 0x322e05182409913 0x16642ba83c11795) (w 0x1742b34bcb8a6e 0x323e5638994991b 0x303a2dec5bd0ac9 0x26d2648c18902e2)) (q (w 0xab463c4c938f5e 0x2464627885898f3 0x176c2db832a992b 0x16e60e885b8992f) (w 0x16f612080750b79 0x32662d985b5145d 0x12da64dc5a10481 0x94c2a14c9d82ee))))))) (q (q (q (q (q (q (w 0x30bc0d14c9f8206 0x328e30d8c0e9943 0x1d2a594c5751651 0x4bc0b04ca5985e) (w 0x100604b8400994f 0xb2a654c1bf05a9 0x17dc3af42cb820a 0x32ae03682108ebf)) (q (w 0x1e32433c10910cd 0x121c4bb45058a0a 0x25de0978c608f1b 0x202a5e3c669178d) (w 0x15bc5e2437f86fe 0x29e63138a789017 0x1d4a5e2c5011801 0xd0c54e475383d6))) (q (q (w 0x20ae1be882a9803 0x2c922c1c3050b05 0xcf408a82e909d2 0x2c962458bc4867b) (w 0x9fa12fc0f904bd 0x29dc415427f8cc2 0x18ec30e8c9a9057 0x55a5e2c32b0c6e)) (q (w 0x279c4814c6180ee 0xc240b549e7985e 0x326e0b8819e8613 0x66a656c1c105b1) (w 0x20c0ae4caf82f2 0x32ce0b681849963 0xbea65ac3ef0735 0x9640814cb78bf6)))) (q (q (q (w 0x1f6a65cc5371652 0x15b43f74cbb8ada 0xcec5108240997b 0x49e09681268677) (w 0x303a510c2b905b1 0x2e0a65fc4d309ca 0xcdc4e34cc189d2 0x32941958936938f)) (q (w 0x6e40db82fc9987 0x632663cca5198b 0x68a664c0930226 0xcdc12b4ccb8142) (w 0x902667c66d199b 0x14245e64cd184fa 0x14dc0e989548a13 0xe241c287be99a7))) (q (q (w 0x12a630a84a88f7f 0xb5a66ac2c50601 0x4043aa4cd7856e 0x2566080895899b3) (w 0xf7c00c801d0705 0x109266dc3990726 0xcdc5d24cdd873a 0x24c0b6872a974b)) (q (w 0x26c266fc189031a 0x186c58b4ce183c6 0x333e2718cce99c7 0x3d246ac2b511a9) (w 0x31400486750d16 0xd140ef88c48d17 0x4a609487e899cb 0x2c5a3f4c09d0175))))) (q (q (q (q (w 0x1b3439f4ce78c1a 0x95e27482568e7f 0x32e2674c4130bbd 0x95a65cc5990aea) (w 0x7241704257866e 0x11a6234854699d7 0x336a676c0770ec1 0x27965ac89e50c36)) (q (w 0x27aa677c0771905 0x1d624f5c1b50372 0xa741954cf180f2 0x33d61a186ca99e7) (w 0x17cc19a83310205 0xcd62cc8b591106 0x132a67bc12f13f9 0x8dc54544cb8dfa))) (q (q (w 0x33e603e815a8dfb 0x2112037c06f12a1 0x9dc2d84cfb94ee 0x179c1ac8cfd8c8a) (w 0xd4c37e874a86b3 0x1d2e21583ca8dfb 0xc9a526c66b1499 0x30c43fc43278cd6)) (q (w 0x6dc531801e9863 0x6c0088017036a 0xedc013839094c7 0xa40e24cff877a) (w 0x3ac07286849a03 0x95e33582569a07 0x33062cc866b1981 0x1de2682c56d1075)))) (q (q (q (w 0x4345524d078ada 0x27ae4f5878a954b 0x34260ec83990a8d 0x148c685c4b109d9) (w 0x3040c6818507e2 0x158c2f082409a1b 0x17cc30f86211552 0x19842d989f10ca2)) (q (w 0xdba2f0c57506aa 0x1ea42f04621933e 0x17863f888451066 0xbfa328c1430fe1) (w 0x161c1aa856d1356 0x1fc432888450b12 0x197442243558bc2 0x15521aac355107a))) (q (q (w 0xf7440e45e18ade 0x210409b881f0986 0x3e445387248ca3 0x4dc0af89c302c2) (w 0x194632888290916 0x236c66184eb0025 0x17dc3d48201074e 0xb1c17f80610e4a)) (q (w 0x68a453c13705f6 0x229c5fb89ab883a 0xbfc32884ef0902 0x33ec09b82fb0bfa) (w 0x161c2c589150c7a 0x161c5e046518fe2 0x166461448a78b12 0x27c62da89f8922b)))))) (q (q (q (q (q (w 0x13d41a386e90e3d 0xf24116822f078e 0x161c2c5864719f6 0x8b61aa85110c7a) (w 0xd04117c14305f5 0xafc2c3858b0c8e 0x314c2b68832878f 0x161c33246e983f6)) (q (w 0x1ba44fe46658b12 0x13a453e46e98286 0x207c07180ef103a 0x145c289838b150a) (w 0x18f467d891d0776 0x125a40fc07b0ae6 0x11fc24089f9888e 0x1ba43e3881f073a))) (q (q (w 0x180467d84ef0286 0x1f74414877b0c7a 0xd54328822d078e 0x50c23e463d8fe2) (w 0x207e22384850dd3 0x1f1c5e0c0ef1509 0xc645da4bf78fba 0xb143338a8b1082)) (q (w 0x1d741a982fb064a 0x1ea40a18bf7034a 0x20743ee80ef107a 0x2272333c83d103e) (w 0x199e33387a90286 0x774479855d1065 0x16242c3835305fe 0x230422e455d873a)))) (q (q (q (w 0x199c0a1855c8ebb 0x20a41e3863d107a 0xd54328877b045a 0x77c5eb422d8fe2) (w 0x11cc552846a86ab 0x15761f58596878f 0x11f231ec2a90481 0x18410346519626)) (q (w 0xef2333c5650ac6 0x22760aa881f95aa 0x10c03882b51561 0x23060a8815705ae) (w 0x2d62479c0770ead 0x133e336861b099e 0x842545c41b0bbd 0x50c2c94aa59496))) (q (q (w 0x169426783df185e 0x19b419b8c290b4e 0x14b42088b7e899f 0x18dc2fa84cf09fa) (w 0x133e271866d066e 0x164e20880190759 0x122c27185010a55 0x172c3294ab18cda)) (q (w 0x4f41c145cb8cae 0x8c0a84657828a 0x1844d04b1382aa 0x13642354bd791e2) (w 0xc746544bf799b6 0x32a625e83ca98a7 0x1174021802706fd 0x330e0a8815708c2))))) (q (q (q (q (w 0x11e259dc1151675 0xe1c23c4d0f8bfa 0x2a443954d11870a 0x632689c4b90986) (w 0x270417d4d15933e 0xf341f78aa29383 0x304660882189547 0x345e0db81bb0acd)) (q (w 0x29ca284c50b0a11 0x1664594450b8afa 0xf961f483e494e7 0x14bc29583f107bd) (w 0x6ec0da85429a33 0x4dc328878c9a37 0xeda328c487088e 0x2be657c878d873e))) (q (q (w 0x151a30cc6190cb1 0x19660dd81b50b32 0xad407480f11875 0x10742118bb89877) (w 0x3a430544238346 0x3c41d1867a8c17 0xe3423083b701d2 0x1b34312851b1596)) (q (w 0x1ea43ca86c70d96 0x10bc4bc87689773 0x7b41d1855a92f3 0x118407189789a3b) (w 0x3486221845c9a3f 0x347c1bd8d2381d2 0x146c32184f11a3a 0xb6268fc42f0f52)))) (q (q (q (w 0x63407189230496 0x12e426187b3066e 0x15b42178bb91a3e 0xd0c1a2801f0136) (w 0x108c0d187b70142 0x4400d82350a1a 0x26e1a082b5002e 0x26c1ef85071935)) (q (w 0x30e4442409b8682 0x1ea43ca85eb0882 0x11742618890846b 0xb64182824b046a) (w 0xad43d487951246 0xcdc574801e846b 0x130c22c87b312f2 0x5c008801b0972))) (q (q (w 0x347c3db442381c6 0x25c1ff801f0ece 0x6c19b84eb031a 0xffe2b680170022) (w 0x29c2178b0d0345 0x5c008801b003e 0x22dc3db47678476 0xdb41ba83190cc2)) (q (w 0xffc3d987670562 0x38c1e683410846 0x26c1f0856d046a 0xeb204dc7690262) (w 0x68c11ac47f083a 0xffe00b848b0a02 0x1941b6828f0421 0x1c9c2b88c0303ca)))))))))) (q (q (q (q (q (q (w 0x38c0b0801715e2 0x4400d876902be 0x67c28680a68847 0x29e11d80170336) (w 0x29c0bc866f06e1 0x57c3d984c30846 0x26c3d7848d0c0e 0x152c1a083ff0f3e)) (q (w 0xdb204dc7690262 0x15b41de43ff855a 0x108c30487ae8847 0xeb44c5879f085e) (w 0xffc0ca847f073a 0x5c2a5817b02f2 0x5e63b4816100ca 0x1b0c3498d210241))) (q (q (w 0x130c4ae831d0636 0x1e7a0bdc1eb03da 0x181c3d9817b132e 0x10740ce417b8f52) (w 0x2ee20cac47f1606 0x14043cf842f107e 0xb64125819509de 0x5ec407856d1246)) (q (w 0x5e4053835b0f6e 0x1da409881eb056a 0x4400d8017003e 0x5e61568218814f) (w 0x6dc0da80a702b2 0x2dbc33f40a78ed2 0xe340e2837f0d62 0xb644bc824b071e)))) (q (q (q (w 0x10bc21185511246 0x194407879f0ada 0x57c0ad848d0916 0xad43d4801f014e) (w 0x4c43c381eb03da 0x6c00b80110ed2 0x2a41558a62814f 0x1e1c0f68c3b014e)) (q (w 0x26c5ed82f3118a 0x26e15a87690f2a 0x26c39583dd0ed1 0x5c008801b0262) (w 0x10441d6409b8ed2 0x5ee33789f6814f 0x4439d89b90ed1 0xbfa0cac01b002e))) (q (q (w 0x26c39d835312ee 0x6dc00b80110036 0x216c3b4409b8ed2 0x26c1eec78b0372) (w 0x6dc0da81788137 0x1984158837482f3 0x1e45ed801f0682 0x108c03281790e4e)) (q (w 0x4400d865d101e 0x26c1cf8429002e 0xee20bcc3dd1396 0xe7c2b685550bca) (w 0x26c0bc87b70b56 0x1e1c2c08c7887bb 0xab439044239352 0x6dc0da85710f0e))))) (q (q (q (q (w 0x181c21181948c0f 0x1edc2d583dd0f5e 0x5e604d839f02f2 0x656277813108fd) (w 0x122c27f8afd1a31 0x1da40bc879f0cc6 0x5c04d8403075a 0x26cc3d943dd8a96)) (q (w 0x16ac2458ab1032a 0x1e7c1d683dd0f6e 0x152c3b4801702f2 0x262204dc09b0806) (w 0x2a520bcc1bb036a 0x1cec1a981b70372 0x6ee0728714832b 0xf7623c80a7136d))) (q (q (w 0x2862211c4dd0a55 0x2cea303c1b50372 0xd4c17c460989ba 0x198c27f83dc85f3) (w 0x19760a189e687bb 0x1c5624581311145 0x1202390c50f0901 0xe1451347678262)) (q (w 0xe143b34795870e 0x3b43404767870e 0x120c237479f81ce 0x2246242846e8f53) (w 0x267a451cb811365 0x114c24b4977813e 0x26261bd845a92f3 0x98c2a382591345)))) (q (q (q (w 0x554247815684b3 0x19cc21d853084c7 0x262e0728678891f 0x21324d1c9bf05d1) (w 0x131429049b78986 0xe9c4f849b98856 0x1226244884a9397 0x27c606084170171)) (q (w 0x122642584850911 0x21ba4fbc4d5145d 0x111c4484a19839a 0x4ec0a087389123) (w 0x12262448824944f 0x902531c1d30e71 0x1f3a578c7c9058a 0x34142b98537172a))) (q (q (w 0x298c3e74b0d8ad6 0x2092531c573161a 0xea45974b0d822a 0x139c26a8739145e) (w 0x28ba59dc4650202 0xe4c1d485ff0966 0x11ac5c58b2f0a76 0x28741804b2f888e)) (q (w 0x1fe40a2806116df 0x96c4f98b6e9703 0x51401c81db04a6 0x38c0de88810ff2) (w 0x2c043b288870fca 0x5145c0848109de 0x38c0de88810ff2 0x2cbc24188310fca)))))) (q (w 0x1fe459d84470e72 0xb6415980391102 0x1e0c0de80e30fca 0x4244128b0d0202) (w 0x145904a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(29,1044959372592316565),(52,3837386660635610390535),(55,238713322386694149),(58,1040433780048076967),(77,10939588632),(83,126457864577158),(100,155037179535383),(105,1491011),(108,14698610838),(111,76776087722471078929793179),(121,1918569481602930360324),(129,8707908162161353261224),(139,117110136520837),(147,810732055700734004),(148,1040432130579177619),(159,104465886920839),(162,1144005025061650516),(188,15570935971),(189,249),(202,734167012603887670),(213,26643054691),(214,27381252195),(215,26106183779),(216,26374619235),(217,136904097570966),(221,17613609726801040847736056702350442500),(226,1315075283132653572),(227,1315079681447600132),(231,122060489293974),(237,810742502202318980),(247,262460819745340580137078677510),(248,10847144907794660253702),(259,819750800968704134),(260,1035923583082487942),(275,5704802357),(278,876598),(279,12752183474),(280,1806001728584532012),(282,8486502191780993294470),(284,468412297619251205),(286,441403896880578610),(288,102266259734690),(299,16980287650),(300,1017934475219542164),(303,122060555886739),(305,207994783005536661040464461830),(312,30239925592079),(314,17181409449),(319,17114579106),(326,118759403757718),(332,837766848812695697),(335,114360954527884),(337,74961592098329422048968824),(357,990895282383364229),(365,572025878461669447),(380,12282380454),(388,155037179813915),(394,117111143178393),(395,815235655193903188),(402,17181196433),(403,16979927202),(405,139100905914530),(410,1153060608398819496),(412,103915996954786),(413,77380587498728999716487330),(414,16980287669),(423,140200551743650),(426,2150098843603716459575852614696964),(428,13503588675189469765710),(431,1153061707238965410),(434,1148555359436914863),(435,382835107062530056),(444,80273342496835),(445,32039855016569794759639046),(447,32039670540121858879045636),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(456,1459212463857246212),(461,116561924366468),(466,1468229558850871302),(470,126457663250566),(471,414377900465856583),(476,572024229798355023),(480,2072781),(483,574470677118448066485179187353),(485,15053020595190753755202),(487,923326993851793540),(489,38387232118904810627211272),(490,932334193106534532),(492,722988418814249066653357768708),(493,986377388634980484),(494,9408875429215721898118),(495,119860593524899),(498,57180846399558),(506,17114300561),(511,12752224425),(512,8707854109071898083473),(529,1153045214564909269),(536,262472305868950137102397882384),(546,1751949738708197394),(549,14295687315),(552,1126021967399051411),(564,584376011005927966967250436260),(580,139646433427540),(583,123709823844497),(584,17114243234),(585,1139548160517439581),(586,9297974257601169399932),(591,88255421988844984502124548),(592,262472305979644112343537303579),(596,4685896383670841393178),(612,163426221028544491710826299398),(613,307041169708493863709275947074),(615,16980385975),(621,139103322153108),(623,9335065932723052249140),(641,120960574726297),(642,140202431004822),(644,1148540514217656372),(645,9187496469987362930820),(666,68725181653069),(686,200118431686700),(705,311980839500503972109145391108),(710,4612176961917619044372),(711,11732701256757736349750),(712,945856537129287827),(713,1035947775090065607),(715,200118431744044),(728,1648378493358686254),(732,1044951674400448681),(734,631419546256495266526410383522),(736,1144045712428351662),(741,1148555358832828606),(742,1153052910273675452),(752,4464607518428148318249),(769,98967322140813),(771,117110136397977),(772,15101239477),(773,14647097636781151133702),(780,17114833084),(784,1153025970024071330),(786,123314344747336099095494722),(793,991299),(798,837766849148240017),(807,1153061709118496990),(808,1035945024565747846),(810,1153061707843354814),(811,887309742778802308),(812,16980148387),(813,91813382119477),(814,999899734134243473),(818,66527634972742),(819,71939646596776408078729384),(824,9224385468831423414426),(826,1751936540138848260),(827,122058542596243),(828,1769950938648330244),(829,1787965337157812228),(830,441397847553171506),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,81919790981188),(836,3350797),(837,3099161103420054618116),(838,3252501),(840,3186967),(842,3252503),(844,1153060608666992819),(845,3350807),(846,3186971),(847,3219739),(849,3350811),(854,3318049),(855,3350817),(857,3219749),(858,3252517),(859,2662693),(860,3350821),(861,3186983),(863,3252519),(865,1769972931565568044),(866,14352044320389790793794),(867,1783483730447679532),(868,14499618272979467206722),(869,1819512527466643500),(870,1842030525603495980),(873,3285297),(875,3350833),(879,3350845),(880,3187007),(884,118761350283447),(885,90713400713236),(887,3252549),(888,3318085),(891,3252551),(892,981897982156251301),(893,3318087),(894,8523242539399945306257),(895,14942340130748496445506),(896,14610298737421724516418),(897,1787978535727161362),(898,1801492083388342290),(899,1837518131628236818),(900,468427692728123400),(901,126455112474729),(902,83572547723273),(903,121510263562405),(904,3187055),(905,1062977068563013765),(906,15101116569),(909,3318111),(910,8560329705973257527431),(912,140201827025046),(913,3285359),(914,80273342496875),(915,756685010740740136),(917,954843394345042004),(921,1134987379439861884),(924,1143994578694602878),(925,819735405523927094),(927,33551602663459632861003820),(928,1035908187637710950),(929,684627416702812184),(930,1008886589873487968),(932,33539064520742),(933,123314344747334449559617602),(937,468430989786751023),(938,810728206269186100),(942,414377898989232148),(943,1130504121851306078),(947,8191084035989113454724),(952,54432000286740),(953,2150098844208105591415719610859524),(958,25390246427791075900964868),(962,10846928735012546469897),(964,1143998428126150782),(966,468430991464718404),(968,563017029335531597),(969,2150098844208105591415721020260358),(970,9408812344181624193156),(971,1117012568181407864),(972,1315079681783144452),(974,118759403757715),(975,14942245541958624911366),(976,792729751416569992),(978,17614096554156082120614521895129235460),(979,17181311037),(980,1013427028241186964),(981,8523395679929217761412),(982,563003286044188752),(984,140752589668557),(986,53332421533776),(991,574474000446768720772995268740),(996,100617260728470),(1002,10256668958399333072914),(1007,468396903785209861),(1011,972894631594852505),(1012,936828446482432135),(1017,468400752277233669),(1022,1062977068562980997),(1023,8120721449),(1024,8191029989492231110664),(1026,16980041890),(1027,7181320242),(1028,131400163344446),(1029,4464575966839121977352),(1031,1116972980930379896),(1033,115462009700447),(1035,3136216737647807332357),(1039,8191300181828762263560),(1045,15053115172981817532478),(1050,4021858607171692167176),(1055,69825297080375),(1057,21103644531929143198848045331077283846),(1059,7305658333200229924999),(1063,382835107532316694),(1064,104465887043734),(1065,69827377741886),(1066,563009333223923780),(1067,382838957635182617),(1068,382838957366747161),(1069,12148162713),(1070,3837386676579804168214),(1071,69825297096763),(1072,17593863946257),(1073,1013432525396541492),(1074,34088551882774),(1075,84122639843412),(1076,954847243776589908),(1077,130304208502836),(1078,130306355986516),(1079,12819202210),(1080,17114833109),(1081,16980582613),(1082,38085074455495893286748226),(1083,140754603163870),(1084,139103792021700),(1085,15101214873),(1086,2435078316766309433348),(1087,102266461036706),(1088,30240126828564),(1089,140754468700348),(1090,262470492037476332793191841836),(1092,1139548159779504309),(1093,17181958313),(1094,100616455241875),(1095,12282306695),(1096,136903493451924),(1097,2150190453584585897409895756611588),(1098,84122639433780),(1099,138003609223303),(1100,105015844151461),(1101,122060287565959),(1102,67103131089541221067202568),(1103,9297843613625530097688),(1104,12550840489),(1105,7748524324298068828270),(1106,69825498669118),(1107,544994385696464934),(1108,102266460979345),(1109,122060488753294),(1110,1144045712428294318),(1111,9445746394416664862917),(1112,118759403757704),(1113,10939973686),(1114,17181941936),(1115,69827377725500),(1116,127558517137613),(1117,12617900199),(1118,118757524570245),(1119,124259512311986),(1120,2435240462846508867604),(1121,274854729019115366590001463342),(1122,34088551882790),(1123,122058542530583),(1124,8191210130725258280998),(1125,122060287320199),(1126,14647012062339038109700),(1127,12617908287),(1128,262470492258846274375257702404),(1129,959382182504931349),(1130,91812912341014),(1131,32989040255012),(1132,1126021967399051474),(1133,2072795),(1134,936861432166858888),(1135,68723436593188),(1136,2576128490155799620174094440783916),(1137,124259512311991),(1138,1499314),(1139,2535563671855448907461402672087084),(1140,69827377856604),(1141,127558517030949),(1142,127558515990565),(1143,69822679752751),(1144,17114652870),(1145,954842291477094409),(1146,15100993698),(1147,792713258540826705),(1148,30240126844950),(1149,17181311138),(1150,1013431976714739920),(1151,414377898519330836),(1152,436899746758729745),(1153,8191178623127905386646),(1154,103912238432348),(1155,1071984268623085677),(1156,563017029805252677),(1157,32947139699609123953328172),(1158,7822234720708013883476),(1159,127008694272147),(1160,1017928977325973682),(1161,16912310364),(1162,2072801),(1163,120958897053836),(1164,382836208453320729),(1165,414377899526103065),(1166,468418346409599001),(1167,103366375415981),(1168,414377898519330841),(1169,32989040254996),(1170,1148542163887808659),(1171,633893310382813304144010789014),(1172,563009333223923732),(1173,68725651431484),(1174,563000536661000252),(1175,382843355278901273),(1176,118760544854163),(1177,382835108740366361),(1178,127008492896391),(1179,1139548159443697837),(1180,92368640614409),(1181,1139538264241643693),(1182,119688268305299409180672066),(1183,436895898602676292),(1184,382836208453361669),(1185,12752126013),(1186,122602056810528),(1187,563003286044188704),(1188,314470321470415540720478142508),(1189,247715573369208839),(1190,3910993502292410744876),(1191,1013422079700615318),(1192,238708374114467845),(1193,16712007893),(1194,1044959372659425413),(1195,1148555359906676919),(1196,120960574783635),(1197,936845491127328910),(1198,563000534983155732),(1199,936843839980814476),(1200,53332622442513),(1201,66498779337643682792120370),(1202,10268868744),(1203,68726725247027),(1204,32040076422541273222185026),(1205,140203706269883),(1206,936832844864536709),(1207,84122572750871),(1208,120960977436820),(1209,563017030140862524),(1210,127006882062505),(1211,103914721648783),(1212,1117015867454062677),(1213,544958097450631176),(1214,113260906021007),(1215,122055858217102),(1216,563003285440167968),(1217,140754535039030),(1218,2435213424755130548228),(1219,9445872497404447989780),(1220,262471096943148539070889738246),(1221,118779396986059571631013892),(1222,382835108136296470),(1223,118761551593620),(1224,116011228913817),(1225,129757941899301),(1226,12483698850),(1227,2040033),(1228,127558852591782),(1229,1013428677508718790),(1230,2072796),(1231,12685000866),(1232,17114652838),(1233,70427898945374173921714324),(1234,3910970979345934680080),(1235,1071984270166646959),(1236,4058752127206894788649),(1237,999912930085945494),(1238,118758464233607),(1239,972877037260972165),(1240,25389877416323669033009156),(1241,69827377872990),(1242,17181409442),(1243,9372080965826292457557),(1244,68725986926624),(1245,140752589619407),(1246,140752589643992),(1247,8597155632980245651604),(1248,6752310054183263772766),(1249,118757524684933),(1250,15101239504),(1251,140754468225169),(1252,121504558719036),(1253,15571149007),(1254,123709958037654),(1255,103366240837765),(1256,124257968619629),(1257,140754468946108),(1258,314468808542068927279019638800),(1259,1044962122310688903),(1260,1153060604975792276),(1261,4649056922774018555943),(1262,124807187701924),(1263,15503769766),(1264,468427692124217361),(1265,2039961),(1266,9445872497405590093993),(1267,8191178622027722571921),(1268,103913848496181),(1269,16979877940),(1270,122058073038998),(1271,990895283188695173),(1272,932341889620869256),(1273,792725353370058887),(1274,6494042136800291659911),(1275,9371941402073915555966),(1276,1117015867454546072),(1277,7969952822021810364549),(1278,12282282134),(1279,118759537975444),(1280,69827377872958),(1281,144296838723706290810476723457673614475268),(1282,138004548583588),(1283,1157564204669730870),(1284,139103322210492),(1285,97866870849683),(1286,1482899),(1287,1116994974048518160),(1288,119311306784792),(1289,2287643990609495269397),(1290,34088551653395),(1291,1499317),(1292,105014703202466),(1293,572010485097603104),(1294,12818825270),(1295,3394583749619435618324),(1296,29139474219027),(1297,999903580948406407),(1298,1116976830227726456),(1299,139648111247486),(1300,3837386691973973729321),(1301,247715573369307155),(1302,136354408792184),(1303,1144034165945630846),(1304,17114300592),(1305,792728651904958600),(1306,95119098388615),(1307,22542136057878),(1308,3910984495093021786156),(1309,252559716987521837668862312452),(1310,140750106263615),(1311,8389484636),(1312,563003834994483255),(1313,118761148956822),(1314,68725651243067),(1315,9150580475938649784440),(1316,136349576364152),(1317,69827176046639),(1318,1139540463667773609),(1319,15839584452),(1320,11216192405648418635792),(1321,9445876983410548113534),(1322,68725584339012),(1323,130857387352233),(1324,4021867631414518071340),(1325,103366375415956),(1326,3837386676580274069545),(1327,1135007721545826428),(1328,247725470584791078),(1329,9371689163655773888617),(1330,68725651152941),(1331,2662705),(1332,468430992672219143),(1333,468430992672809039),(1334,468396903785332761),(1335,141299458998326),(1336,96114288681857373186736174),(1337,16980435108),(1338,810739200848347188),(1339,8523702366),(1340,1139518469944688692),(1341,17248010364),(1342,120960574849172),(1343,572024229395554336),(1344,1134986279256858705),(1345,108312969494662),(1346,22542136057876),(1347,468427692124020744),(1348,247720521641435143),(1349,9445795929614452318384),(1350,13429792702690358820908),(1351,122604070346814),(1352,120960574849205),(1353,105011884277854),(1354,104465887019174),(1355,118757322907719),(1356,572024229395554366),(1357,139649856028688),(1358,69826370846779),(1359,113811265822860),(1360,15503843473),(1361,628944875140655633598753669294),(1362,38387896246718663949074440),(1363,32947139699609123953328189),(1364,1044962122311065775),(1365,103912372674652),(1366,122060086493334),(1367,752158315127275528),(1368,16980385945),(1369,1139547059999326328),(1370,9335115471767049961634),(1371,9150557950242924298360),(1372,84122706968597),(1373,14295687349),(1374,3837386668332527419400),(1375,140750240579729),(1376,116004651442244),(1377,122060287426631),(1378,936845489248256133),(1379,140754468438203),(1380,19948899517284195091136516),(1381,122408425186410819356295234),(1382,119688342092277903713206338),(1383,136903963353236),(1384,118761551241366),(1385,122059884773447),(1386,122059884126231),(1387,9297978721614351212598),(1388,1040450275272474759),(1389,12148048020),(1390,17181409425),(1391,68726725247067),(1392,120409140920460),(1393,70126220951332925597876358),(1394,1144052860663341242),(1395,16980476124),(1396,990904630581035153),(1397,792713258406576263),(1398,468427692124086289),(1399,468427692862636064),(1400,824254400864469142),(1401,103365905580194),(1402,463901001544548359),(1403,1008926177124515936),(1404,468430992672677956),(1405,936861434247258248),(1406,140202431152326),(1407,92919001432197),(1408,53332622385169),(1409,8191282194922742087814),(1410,126457663250569),(1411,127556503502957),(1412,563003285440069692),(1413,855780146803818641),(1415,9297915671219568025640),(1416,124255820685381),(1417,17593863946245),(1418,1035946675645104262),(1419,139104999973084),(1420,262470492037476332790507159556),(1421,118757524668551),(1422,2089136),(1423,12752126125),(1424,103366241132692),(1425,127558516908205),(1426,127008693829785),(1427,756688860038086696),(1428,15839584420),(1429,84122707042437),(1430,55012323650655255618715782),(1432,815243901531111464),(1433,549493036112338963),(1434,3837386668332527419417),(1435,10810269458237556883522),(1436,10939777126),(1438,52232909922324),(1439,56826191981916165036359704),(1440,999917878424838279),(1441,4058752127205888040982),(1442,16980345020),(1443,981897982155882520),(1444,122060489293959),(1445,137454457340082),(1446,112711754195080),(1447,468418346275381273),(1448,572013781216305199),(1449,104465886920857),(1450,200118431744061),(1451,887312492832915590),(1452,140754468946140),(1453,1134991228871409788),(1454,549493036112338997),(1455,67074706038837),(1456,1153060609606910125),(1457,15100977314),(1458,1013428677710069908),(1459,563017029805056045),(1460,1153045214564941969),(1461,69823214498964601050357894),(1462,103366241099924),(1464,1013431975238099097),(1465,563000534513369133),(1466,122060287697043),(1467,1153045214430625945),(1468,21104029996757394931255398484823957557),(1469,12282405017),(1470,544974042382540808),(1471,122059885166775),(1473,140754468831452),(1474,17181941980),(1475,92919001415815),(1476,123709958095056),(1477,122060287918215),(1478,1787953244006555652),(1479,99516071198856),(1480,436871705521192977),(1481,118761350357142),(1482,1044962122310951047),(1483,972894631594926228),(1484,972878135094853767),(1485,8560050449808729710601),(1486,1648378493358686257),(1487,122060287893639),(1488,139103792021668),(1489,8560307180278941778052),(1490,17181941973),(1491,8302030241950336450612),(1492,999914579889930375),(1493,8228243265655498244148),(1494,69827377356839),(1495,490949539357368390),(1496,262470492258868793473375944722),(1497,1035947774888738918),(1498,4612122914324513988628),(1499,123709890871443),(1501,463901001746030614),(1502,2040040),(1503,15100993705),(1504,382835108136353817),(1505,116561924366501),(1506,1153060607593136290),(1507,1139538264174731440),(1508,1153045214564909201),(1509,16980435156),(1510,981897982156111924),(1511,100615582711941),(1512,122106119944511073196294188),(1513,127558516842665),(1514,1071984270166999175),(1515,17114652807),(1516,32040297801484556246286402),(1517,463904850171043881),(1518,15168020649),(1519,2576170584953281332432423753203756),(1520,9445579739234783174766),(1521,68726725271643),(1522,13154754729),(1523,116561924366485),(1524,999908531435126919),(1525,15101239449),(1526,574468258824014910867908100249),(1527,6936750483770304528516),(1528,68726725238869),(1529,468400752277356569),(1530,69521204567150201786253460),(1531,68010121106633660036661453),(1532,68726724976693),(1533,69827377856572),(1534,21104030009139818081447655068085469228),(1535,887255859863134233),(1536,69826370822199),(1538,126457663250575),(1539,144296838723706290810587421937615168020501),(1540,2150098843603716468584700197396484),(1541,140754468454576),(1542,9445588746429071245332),(1543,981897982156013608),(1544,6678482554290355585160),(1545,436895898468458528),(1546,119988322846223092072783876),(1547,563000534983155748),(1548,262474118076930293647676858374),(1549,123709958037687),(1550,990910679573217301),(1551,855780694613246044),(1552,8191282214715092287632),(1553,127556503625892),(1554,752161617890566214),(1555,8264952076524132671509),(1556,16980476129),(1557,1008890439170834528),(1558,95669055668379),(1559,105015642783906),(1560,9371837795087860678710),(1561,554003234286264358),(1562,4575269945379467411500),(1563,32038674249289998237212676),(1564,468430992672546863),(1565,210469756242182280372392468486),(1566,7305698876042572267655),(1567,116561924366473),(1568,10847144917140509089798),(1569,8117414163731491078292),(1570,140750106206370),(1571,96768366002312),(1572,15089819494548301324294),(1573,490925348289396781),(1574,1139534415682830543),(1575,1315084628981489668),(1576,1153025970829476002),(1577,562979093835259945),(1578,58829375463477),(1579,4021867623168180912174),(1580,33551713361930227492012084),(1581,563003285440184340),(1582,1116976830361927800),(1583,1044962122311000230),(1584,17593863929873),(1585,815247201072857241),(1586,70126220757663846895992982),(1587,3837283092687386517525),(1588,954875284410409125),(1589,70126220951326327857029282),(1590,13745371906055),(1591,11811676221),(1592,311992928758700120052307689494),(1593,851227062508625945),(1594,120960977109132),(1595,140749300940962),(1596,15570641059),(1597,17614360195764928077432756408097587204),(1598,936862533758886024),(1599,4575269945379467411493),(1600,4575269946479180365861),(1601,468427692258238472),(1602,797194311400980488),(1603,139104127279266),(1604,851279296895164548),(1605,837764099563708551),(1606,8560329705973257265287),(1607,1153060605445677218),(1608,66498521056200662296199208),(1609,140754132893816),(1610,88254721026087579625398276),(1611,633901773380113490954388111522),(1612,1076487319165960318),(1613,122060489080982),(1614,9224371956933029675195),(1615,8707908162161353302184),(1616,8191178622027722571918),(1617,9335183018066892357672),(1618,1040432130780577942),(1619,118759537975432),(1620,1010196854899879905402200621122),(1621,468400752277372935),(1622,238718270792957957),(1623,855787843116769422),(1624,7969682573058819367045),(1625,103364026327180),(1626,116562259910788),(1627,124807321936022),(1628,1139537712002793640),(1629,1035926878462746676),(1630,1035927977974374454),(1631,9335047913926496157736),(1632,2072789),(1633,262471096758649569834780794900),(1634,12282257558),(1635,127005875339414),(1636,990909028627521669),(1637,999912929481638033),(1638,140754468700322),(1639,16980385954),(1640,860289795288826018),(1641,1044962121438535813),(1642,855786745819873430),(1643,32989308690452),(1644,7859123705255805616180),(1645,119861063303365),(1646,8781650092566124806215),(1647,66498742345049960996716628),(1648,1703885831416574651561699346366468),(1649,139103322210523),(1650,571987392802971689),(1651,139103322210427),(1652,9445804952207943655600),(1653,846776247694762153),(1654,1116971880478351369),(1655,468427692258304017),(1656,1008885487810977801),(1657,139100905939106),(1658,122106193731488467680346156),(1659,12282282137),(1660,689133216293068935),(1661,17046528094),(1662,110621398517228527652814911),(1663,11953958580309893677126),(1664,1315075283132653589),(1665,15089733919008555704326),(1666,1144040757646008425),(1667,1035911485299957784),(1668,1062973771169046661),(1669,9298167940976408625307),(1670,5111704550177276009935982604419208),(1671,122060287819955),(1672,8191327235316793786500),(1673,485327204680259454180025704541),(1674,990887586405974156),(1675,127558852591779),(1677,15839592611),(1678,495453140528062471),(1680,50583239294995),(1681,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612479,get4 s2612479 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612479 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c0a2848716c9 0x1e240ae4253904a 0x111c243846f007a 0x1be212dc825028a) (w 0x177423f841f0956 0xeec1478427073a 0x6f43e78213077e 0xe2c4df8b9708da)) (q (w 0x11bc01e87890a7e 0x20940a28447090e 0x1d92443c25b00ca 0xe2c4438089150e) (w 0x514223848708de 0x1941298831104a 0x106466d425384b6 0x96e3d5847d0956))) (q (q (w 0xf43c482531a0a 0x1edc243846f08da 0x51441284470912 0x96e223825a84a7) (w 0x17fc25789cb19b5 0x3414531825b01b6 0x14ec01e84470f6e 0x11bc01e8a268833)) (q (w 0x221e4128145088e 0x11fa543ca9b0bb9 0x2a1a20dc41b083e 0x146a586c765086a) (w 0x1be254bc3b7152e 0x109c543841b09aa 0x94c3c18aed152e 0x12e429f838b172e)))) (q (q (q (w 0x221c24489bf0832 0x514223846f08da 0x13744184419904a 0x2094223846d0832) (w 0x30c58c4419828a 0x1c4214842b0932 0xedc37c873900d6 0xe741d383ab0776)) (q (w 0xe2c40a88450902 0xa2c05f4887807a 0x1f3c1578a87115a 0xedc032807b084e) (w 0x2bb43b2839d0776 0x14fc1c584811062 0x120c4188393110e 0x111c12987830832))) (q (q (w 0x2b4c1dd428b904a 0x22b620f8b0c910f 0x14fc45685070df1 0xa2c418838b15da) (w 0xe4c24182530f06 0x22fa145c419104a 0x158c03a8c990592 0x17dc070407593be)) (q (w 0x1be429fc45102ea 0x73403a8475074e 0x341453185730f9e 0x14ec1c984630516) (w 0x10642448145088e 0xe9c4fb428b904a 0x1f3c12e859b00ea 0x298c2b98537149e))))) (q (q (q (q (w 0x13dc28d40759a0a 0x1b34442871f0856 0x83c5f98269048e 0x170c66e447580f6) (w 0x1d941de80a10ba6 0x53c0d2851714a6 0x10ac43a44f789de 0x205442284f70a42)) (q (w 0x21bc0d144f78806 0x2c043b2850d0142 0x1f9416c82ad09ee 0x100c23a87cf03a2) (w 0x184c18c84d5145e 0x18ac4b386310c22 0x165412e8599109a 0x6f440a88450f6e))) (q (q (w 0x51453e80750972 0x106424188310516 0x209424482530f06 0x13de3db8bee88eb) (w 0x21bc51780a50335 0x13dc26a899f0302 0x2960e981cd0f6e 0x7740f282fd0ff1)) (q (w 0x2943e7807b041e 0x150452785fb1076 0x29f403a81bd08ea 0x94c3c1828b028a) (w 0x29f427388250912 0x1d6412828b028a 0x21bc1a981d501bd 0x143405081a3033a)))) (q (q (q (w 0x13a427384d5145e 0x111c3db81a50eca 0x120c41882530f06 0x14f453e85390832) (w 0x2960a2882500ea 0x55401580c50ef9 0x1ec54280690776 0x15fc24087cf073a)) (q (w 0x148428e842b09de 0x1e0c22381bd102a 0x1064241883104a6 0x14f453e84b90ad6) (w 0x2940a2882500ea 0x37e03d889c814b 0x1d42ba80a51075 0x1f945dd87ce80eb))) (q (q (w 0x50c0ec81d30ff2 0x29603a811b144e 0x30c43f288d50acd 0x11dc08d81d10af2) (w 0x20ec29b841900ea 0x32345714145814a 0x50c29b857504a7 0x11dc052883b028a)) (q (w 0x4a03ac41900ea 0x266a052c4e709aa 0x1ac4a54145874e 0x106618d83548517) (w 0xe4223acc7105e5 0x31a4527448987c6 0x141c66d44f794e6 0x14ee156821a8a73)))))) (q (q (q (q (q (w 0x14f6123824505b9 0x1be626185350a41 0x10dc2cd857f0bc5 0x104c1f88bcc8e3f) (w 0x10cc5d3477d8956 0x135c5e648ad886e 0x252e21c829e91ab 0x1eac0a0813b1a21)) (q (w 0x266e03683a492cf 0x26fe21984371799 0x26ec3d88ba70a55 0x27264e4852c8f63) (w 0xeea4fbc41d1809 0xfbc2964a2f8746 0x143c13f4a6389c2 0x28e254bc78b150f))) (q (q (w 0x14e2569c343068a 0x5c40d045398a1a 0x2c360b88bcc95c7 0x2c664da829d133d) (w 0x5ec3f04b2f91f6 0x2d962d489b29677 0x33525b7ca970fc9 0xcac647434b8696)) (q (w 0x166c5d5429d853a 0x1d542a48b8b1726 0x43407e812703b6 0x111c243846f078e) (w 0x2e0616480e0878f 0x17fa5d3cbf71799 0x34406a847b0966 0x96c06d85fe81ab)))) (q (q (q (w 0x354236846f095e 0x293a06ac537088e 0x96e66d80db8b36 0x1d5406a89cb179a) (w 0x14dc3dc8b9519a6 0x15ac3c58cbb0ae6 0x2eae26a8bcc8967 0x118c66d85070a7d)) (q (w 0x11c2233c44708ce 0x183c31584b90202 0x29e42a087e30b2a 0x15b422384670a7f) (w 0x334c3aa813b1396 0x15cc3dc856b172a 0x12ce2598cbb0a6e 0x1f922dec9250b79))) (q (q (w 0x1d545e985bd0966 0x14dc3dc8b9519a6 0x111c3c58cbb0ae6 0x3c06a44b38ad6) (w 0x119e09d8466924b 0x1f944e5854b0a7e 0x334c3aa84470b7a 0x14dc2ba8bd3172a)) (q (w 0x336c29f4bb98f16 0x272c2a58bb901aa 0x1d5422385bd0fca 0x15d45e98b9519a6) (w 0x11ba29fc78b0a6e 0x121c07e80d519b6 0x119c49240d5888e 0x166c2a28bcd08cf))))) (q (q (q (q (w 0x14dc3c5810303b6 0x3c29f85751396 0x15042338cda801f 0x14dc3c5800f0b3a) (w 0xeea007c5751396 0xe7403d820f11da 0x1f9453a88f103ba 0x119e2ba85370a96)) (q (w 0x76c25c803908e1 0x1f8c2ca859d11d2 0x152c53c8a4f0a8a 0x1b1a2dec5750a6e) (w 0x300437b824511de 0xe94108820f0fa2 0x10140ee82050b52 0xeec5a789df0ac6))) (q (q (w 0x1d5402083ab00f6 0x1f742de838b0732 0x15d429b854b088e 0x14fc3dc8467001e) (w 0x2b641ed400f8966 0xe6466d812701aa 0xf1a06ac4470f16 0xf1e2ba8a4f0b3a)) (q (w 0x1db41e3848701a9 0x15d44e5853f001e 0xf1e284847a81ab 0x26c2233c13b0ea9) (w 0x79417a87df057a 0x46c32b81530fa2 0xe8c23f878b0fa6 0x12cc22983bb073a)))) (q (q (q (w 0x19ea284c07b0716 0x25fa29fc07100d6 0x20c03e8755024e 0x1d3a05ac77d016a) (w 0x1e2c3b681a5138e 0x321c31a45bd8fb2 0x68c24081810bea 0x1df43c58131033a)) (q (w 0x105e2de84170822 0x16f6223848708f1 0x109c290866b082d 0x1f6220bc5110972) (w 0x1ee220bc41709c6 0x32ec2b9859909ee 0xfc420b88d489ef 0x195e24b81ce882f))) (q (q (w 0x12e446ac4270a41 0x25dc0d048ed8fb2 0x74c4b3492586da 0x174c24b8cbb04ca) (w 0x24944378369012a 0xaac300878b064a 0x23b43b681a50e9e 0x1df41f884ed0962)) (q (w 0x1ee2192c7d9082e 0x1efa192c3250ae6 0x15cc3dc8aff0252 0x4dc2408cbb0756) (w 0x4a62b5877d0f16 0x3e407082c90481 0x1e2c1cd875517ca 0x4144828d0c81c3))))))) (q (q (q (q (q (q (w 0x2743dc81cf01c2 0x2d42b980b3016e 0x674143860f087a 0x4c43be84b1033e) (w 0xf5c25684b90fc6 0x105c19283f109da 0x24c18c8d0c816f 0xf1c070862f020a)) (q (w 0xbdc178811b0bd2 0x1ee42eb81dd03ee 0x193c4d08bd70682 0x32ec05a85cb0ae6) (w 0x1f8c3be84b9087a 0xc9409487d10962 0x13b41eb84af095a 0x2dc3f2841707e2))) (q (q (w 0x13b205bc4b3115a 0x198432740e18b7a 0x1ee42ba87fc8253 0x24744b385950716) (w 0x4a43f288e9076e 0x11e41ce81310eda 0xf6a094c78b039e 0x2cc0c280f9020a)) (q (w 0x4c4240819d0756 0x12c43c588b70632 0x12bc2568129092e 0x12e43be87e3016e) (w 0xf5c21e8601084e 0x22b420b83f109da 0x29d45f28b2c8593 0xeac05983b70716)))) (q (q (q (w 0x14140ce8241073a 0x4c44b5895706ca 0x2d4258854b0f16 0x2dc2568129092e) (w 0x180421384b90fc6 0x1f942d983d7087a 0x22b427684af0592 0x2de3be841707e2)) (q (w 0x16f43a789010ed9 0x12e42138411086a 0x2dc45687d90efa 0x2de1f880b71756) (w 0x29c02f809d0339 0x2b4c0718a1e8253 0x24c18c8251030a 0x1f441ed88b711d2))) (q (q (w 0x46c09d81410fca 0x4a423f8afd16fe 0x12b426a87d7092e 0x1d3c21a8bcd0962) (w 0x1e2c3ee8147034a 0x144430083f10efa 0x105c3f180b70a42 0x1182164c4b9084e)) (q (w 0x343436480e3071a 0xa1c05984f3133e 0x6740cf847f0fca 0x4c409486a70a0a) (w 0x1e2c3ee87d3034e 0x2a405b877d0972 0x12643b68417016a 0x2f3426a87d70962))))) (q (q (q (q (w 0x146c15883f1086a 0xb2425c84270a42 0xf5c20880e08167 0xb243b680b3087a) (w 0x105c1f8877d0a22 0x2d61cf837a8167 0x1f6429285230f61 0x2ce59d877d0166)) (q (w 0x2bd205bc59d149d 0x14345e640e194d2 0x19ac14e41298a0e 0xb263358bc4853b) (w 0x71c1c7802908bd 0xd961c6893e864b 0x19221b4c5751395 0x10341db43c799fa))) (q (q (w 0x105e27984290c8a 0xe9221ec07d0fd1 0x12b61db83bf008e 0x12be27984290a35) (w 0xc143158c591365 0x12c63078853116e 0x14163ec848b1359 0x148e3c5899f1889)) (q (w 0x156422184410169 0x2d63b8845d08c2 0x2d4261866b0fc5 0x56c07188951976) (w 0x77404080410fba 0x2cec0fe87db00ba 0x2d60fa85230a0a 0x1e2c291829711f5)))) (q (q (q (w 0x28c6578af28a0b 0xa5c0938b8706ae 0x28e006878b0466 0x28c3c5899f07fd) (w 0xdac50c82188147 0x141405a80810146 0x15e45ca40a38f16 0xab411040b58a6e)) (q (w 0x277c65d41278ad6 0xdfc22d43ff80ae 0xffc093450581da 0x31c5d841279676) (w 0x19842e043ff8946 0x311a291c5dd0bc6 0x2bb2292c2ad00fe 0x1dc02087d304c6))) (q (q (w 0x1d3c24b85b388a6 0x1db459d86010a4a 0x28e09385110146 0x143c0a0835b1445) (w 0x194a093c1a50e9e 0x14961ad88970cc2 0x18040a3851112f1 0x2fa424045bd9676)) (q (w 0x16f43eb85cb888e 0x2622292c52506b6 0x2640c684b9095e 0x21bc4528a15133e) (w 0x1f440d1834106ae 0x111c17c87d70232 0x11ec5e685fd087e 0x10400a87dd1692)))))) (q (q (q (q (q (w 0x226c29287e5028e 0x16c1d4800d0f16 0x2d43dc400d88fe 0x22aa292ccbb0ae6) (w 0x2fc21c8bcd0252 0x21ba2decb010e9e 0x1e2c05c81a3012a 0x175c677874e8baf)) (q (w 0x15c02d839d09de 0x149415685bd00be 0x17c02b805b0752 0x1d3c15880be8b7b) (w 0x1ec1de8427085e 0xe7429285bd0f72 0xbf2292c05700b6 0x27ea2dec2c7027a))) (q (q (w 0x4a423d45d7821a 0x4c42738487088e 0x11f41ce83ba8c9f 0x225422384730716) (w 0x121c22984b30c9e 0x12ac66d464f80ca 0x1d5407e8acf1122 0x175c23e8b9300ae)) (q (w 0x111c32787e10366 0x1ec20d9c131090e 0x302327c4ff0cc6 0x22540ae46538562) (w 0x121c09881b308a6 0x198e3008b3a8367 0x4a23bec11319b1 0x50423347bf89ce)))) (q (q (q (w 0x111c3df846c88cf 0x1ff627487e28f7f 0x106c23f85250759 0xabc2bf85dd08ce) (w 0x23a42ca87d90fc2 0x2bb43dc874f0ffa 0x3541cc87db0a12 0x1f840d9876d0966)) (q (w 0x2cc25c838b0cc6 0x111c23687bf0fb2 0x11b426e844708de 0x1b9c2c740d5888e) (w 0x14943be441b8dfe 0x1db406a844708fa 0x198c3f087d90366 0xf441e68447174e))) (q (q (w 0xf440a0877c87a3 0x135446c43d181aa 0x225c1d48bcd08df 0x1df4094814108fe) (w 0x3561e880d5088e 0x28d461e8c2d0339 0x2e21e8c141013a 0x24c0c382ab031e)) (q (w 0xf443be8aad08ce 0xaac63e418f8f16 0x63c05984d5179a 0xefc0328aed0e9e) (w 0x2d3c3dc83b7073a 0x1f8425984830fb2 0x3540d9876d090a 0xfe0e5803e87a3))))) (q (q (q (q (w 0x63a0e5c4d518e9 0x28405d80b30822 0x1d3c03281cb179a 0x14260d9876d00ee) (w 0x5fc3aa83a9031d 0x194050819d02da 0x1dc3a7809308ce 0x29f2292c1b30eda)) (q (w 0x14242928bcd09aa 0x6721e8c3d10716 0x50404e83a9161a 0xf44232877d031e) (w 0x1db403280770e9e 0x54a0c7c0d50366 0x12cc223818f103e 0x12143f081b30eda))) (q (q (w 0x2b540a9418f81aa 0x63c3dc807b123a 0x12cc0d9876d088e 0x63e06a84850fc2) (w 0x54c04980650175 0x18f21e8c11b08ce 0x24c5628465853e 0x5bc1d487550a13)) (q (w 0xf440ce848102da 0x1db4223878b0142 0xf440ce45258366 0x90404a81ca87a3) (w 0xf4404e809f0efa 0x2f340b8846f0c46 0x1db4223878b0a4a 0x10bc3a784270366)))) (q (q (q (w 0x35424187d9031e 0x7ec4d583ac831f 0xf464fe8353111e 0x24c0e589f11799) (w 0x119c04280e30556 0x694430446f831e 0xbdc50a8ce08a4b 0x5bc4548a9e8b1f)) (q (w 0x2842c783410342 0x1ee404981cb179a 0x84292874f08de 0x11dc5bf84670fa2) (w 0x114c3c587d30236 0x38c0d9876d088e 0x35424187d9031e 0x67c0508b0c88df))) (q (q (w 0x2cc05e458f8346 0xccc0c2818d0322 0xd3443788a9012a 0x1d3c1a6c78b0b1e) (w 0x1f64071846f0a4a 0x6cc3b680d50906 0x12241dd463d831e 0x13413147bf877a)) (q (w 0x1ff62178aed077a 0x10a41a088a50e01 0x3dc1de868d0b1e 0x1f743e98001009a) (w 0x221a07bc0c50296 0x1ff43a780f704c6 0x18f40a581490e12 0x114c3e9818f08de)))))))) (q (q (q (q (q (q (q (w 0x12cc0d9876d088e 0x12143f084830fb2 0x10e405e40f781aa 0x5bc4cf88a9013e) (w 0x25c3c58187031a 0x1d5401f8240831f 0x2e41f7809d013e 0x61c0b782990182)) (q (w 0xfe06180970f16 0x5bc21c84650179 0x1e2c0a0809d033a 0x1df40c74263812e) (w 0x3de07b84e704c6 0x69403b842f1139 0x1db422380f70e9e 0x120c3ec84b30366))) (q (q (w 0x3de06a84850fc2 0x25c0c6829f133d 0x2f20c7c78b0efa 0x63e0c78263813a) (w 0x1d3c25c82b1012e 0x6cc277876d1602 0x1f6421380f70252 0x1f8a14cc0d50906)) (q (w 0x11be25884658782 0x4a427787dd0532 0xac40c7429981ee 0x245a0c7c0970872) (w 0xa6e14d88a9133e 0xa6428d84b9031d 0x13bc580874f0252 0x35424187d901ee)))) (q (q (q (w 0x29f206ac1b30eda 0x27c3aa80b90066 0x6340c3899f02da 0x193a07bc77d0f16) (w 0x63e06a87e50906 0x49c3c5829b01ed 0x63c3ec80d50fca 0xd3207bc1b30eda)) (q (w 0x3dc04b809308ce 0x1f64093877d0a1e 0x1f940d9876d031e 0x1f640d2874f01aa) (w 0x3de0d9876d031e 0x1d54093c39914f9 0x1f9433088768533 0x1df414c434d81aa))) (q (q (w 0x30c29f81548733 0x2f3420187010732 0x1f4c08d834d0c3e 0x6cc3b680f70fba) (w 0x29f21a6c0d50fca 0x1c0429f83bb0716 0x12cc3ee87d30806 0xe7459d81b30eda)) (q (w 0x2f3430f84508733 0x12043be80c30732 0x111c06a87e5069a 0x1ee21a6c77d0532) (w 0x46c02e80a3146e 0x2fa02ec1b30eda 0x22743a784271152 0x12dc03d85b302ee))))) (q (q (q (q (w 0x28c5e687b90c3e 0x18402d83a900ae 0xd345c5805d0902 0x3dc25984470f16) (w 0x3543f281b30eda 0x5de0c787d91676 0x22743a7842711b9 0x28c3dc807b0b66)) (q (w 0x1204030805b00ae 0x12cc2238b8b00ba 0x17659d81b30eda 0xeb2051c6610ca9) (w 0x2cec0d9876d001e 0xfc3a7400f879a 0x149403287b91362 0x5440aa8a371626))) (q (q (w 0x46c3e987d10516 0x4f414c403f8eda 0x1df40078481007e 0x111c229817700ba) (w 0x63c3ec80f70366 0x1f8c26284bd0a1e 0x1f940c787d910e2 0x2ea2007c4b901aa)) (q (w 0xfec1cd403f8282 0x3ac4c5405d806e 0xc3c12a8cd082ef 0x2e4c582847c831f) (w 0x3ac012888084ab 0x25f40cd429992a2 0xb140b78301069b 0xeb649c81528733)))) (q (q (q (w 0x17f41ce8c251529 0x11460a1847b08fe 0x8044d382890601 0xafc18782e28967) (w 0xc3c06e8850861f 0x34442840dd81ae 0x17fc188831314b6 0x37615f853701ba)) (q (w 0x150c13080ff05cd 0x14dc100824103aa 0x3fe06e801b057e 0x3fc15f80d105f9) (w 0x150c13082e681a3 0x4e425940ff83aa 0x37406880ff0482 0x34615f85370036))) (q (q (w 0x3fa06ec1b514e5 0xafc29b81d50076 0x170c2e285268077 0xc3e536874281ff) (w 0xc4e2a289550705 0x1ec302897b101d 0x158c3a185c303ba 0xe1418a854113be)) (q (w 0x7440ec8a830e4e 0x14dc0688313037a 0x12ce03d8b7c8627 0x1ebc259821b0e4d) (w 0xe2c28186050ed2 0x2b942e185c7073a 0x3742a285651342 0x6dc11f8d1b1a2e)))))) (q (q (q (q (q (w 0x3441898011036a 0x14dc15f84470bfe 0x8fe1d5871c81bb 0xe0c1cb85b50025) (w 0x13bc3b3830e8627 0x203c39385730c8a 0x32642e1860d0c0a 0x7641e783870bfe)) (q (w 0xc4c2a28541037a 0x16a401d8241117e 0x158c68b81dd0402 0x34415f856712ea) (w 0x80629b823f01ba 0x4c45f8aa90481 0xe140ec8545072e 0x37406882bf0076))) (q (q (w 0x8041d38537047e 0x6d40bc8ba28077 0x8fc06e803b0022 0xe5c2a3403b8a6e) (w 0x30bc19c891e81a3 0xee2ba803a81bb 0x1d62100c05d0a8d 0x336c2a0430f908e)) (q (w 0x133426c8c0e8627 0x12de1628898872f 0x29ca26cc30518ad 0x140e2cc8a4f0e1e) (w 0xbd2096c12d19f1 0x11822d9c2f31882 0x102467f45058a0a 0x23a41f38bae8b6b)))) (q (q (q (w 0x9dc4d945c387ca 0x187e0b781a08c0b 0x33aa31ec5011835 0x111c3d4432d865a) (w 0x3761a880dc8c9f 0x1362099c1331731 0x161c39f43518b0a 0xcd6335833489b3)) (q (w 0x2a8a32ac12f0df9 0x15c459a43f987f2 0x1bf60728a208d1b 0x2fd2387c4ef0ecd) (w 0x2461d471d9726 0x106e53b841a8e7f 0x2f923b3c56d1071 0x1f8a3bec1cd17da))) (q (q (w 0x199a3d4c78101de 0x9ee2ee856504f6 0x2fea3fec56f1071 0x15b45d9481f8b2a) (w 0x201c5ec85f090c3 0x21de2b987cc90e3 0x15cc3dd803b0f71 0x2fec12788d6910f)) (q (w 0x47c624488f863a 0x304a448c15702aa 0x312451548958856 0x2244038806b0d0a) (w 0x225e530820c9123 0x226609581350e89 0xc1e183830505e5 0x166444dca0513a5))))) (q (q (q (q (w 0x2540c548ab8cd6 0x22b61ab886f133e 0x7640e88cb504f5 0x15d45278b290a6e) (w 0x237659e896891b3 0x30a41f98c4d1765 0x138c29688db09c6 0xb6a1f9c5010cda)) (q (w 0x101c4d942db8816 0x2f7412044098812 0x2182476c5fb058a 0x10544f284e509a6) (w 0x1664526866b0bb6 0x218638582ad0ad6 0x240613782770ab5 0x2172482c63d0fed))) (q (q (w 0x19c242ec56f03ca 0x6943b1467182e2 0x42c07d8732922f 0x175c2fe89ae923f) (w 0x58e0af816316b6 0x20e041807d0e65 0x141c2408b7f04a5 0x43c0b14253889a)) (q (w 0x175e24d84ca82c7 0x25920b1c48702c5 0x110c1bd4495892a 0x41c24a493f8882) (w 0x118449f845c892b 0xba40ea886e927f 0x146c277832f0346 0x56c04180511502)))) (q (q (q (w 0x2104257893f01c6 0x10400a884d0f66 0x1460b18823026a 0x122c0b085011195) (w 0x4d4028882f12af 0xe7c4ef883880a3 0x25d615f82fc92d7 0x1ae437b83d90749)) (q (w 0xe3c4b586250e02 0x130454089e1077a 0x1d8c40888410976 0xf6438a882e87b3) (w 0x15c02a89750fee 0x1445c780650106 0x125443b87cd059a 0x208c09a8041002a))) (q (q (w 0xc4399401582c6 0xba40988a0d02b6 0x5600a891f065e 0x1242028c4410951) (w 0xa3200ac0150f66 0x4c400a8849091a 0x12fc2638430802b 0x13bc3c5827e82c7)) (q (w 0x187c284428d8a3a 0x2f342c780a108ce 0x13543a7850f06b6 0x3dc0d280b309ce) (w 0x1f940d9876d0f16 0x3c14640f781aa 0x3e06a87e501ee 0x11ca07bc4b911d1))))))) (q (q (q (q (q (q (w 0x130c4a2428d872a 0xf341eb84ec872b 0xf2c2cb8bf087af 0xd4431743d98e62) (w 0x24721a8c60f11d2 0x2544af44678ae6 0xb1c488830088e7 0x1d54120844f027a)) (q (w 0xc063c581d3039a 0x28041a088ed1529 0x16a41808a730fc6 0x14dc52b80b518be) (w 0x1f943c581fb0af6 0x50c05b8c64816b 0xe7403d83bb0716 0xbac3c58999110e))) (q (q (w 0x15d433187b90fc2 0x40c0eb8b28816f 0x2f34227859b0eaa 0x8fc1b4825316fe) (w 0x26cc27785370aea 0x282424b89308207 0x29cc65c85031506 0x8fc2a5866314f2)) (q (w 0x1f8a129c5370aea 0x2dc2b082530206 0x1f942d4814701aa 0x116425840b7816a) (w 0x1ae420483d88207 0xe3c53981c70fc6 0xeec0de8245071a 0xe74107821108ce)))) (q (q (q (w 0x15d42b2856303ba 0x14dc05b888700f6 0x1f5c17587d30fba 0x1ee43f087e501aa) (w 0x2dc205bc663016a 0x2822129c3a709fa 0x1db412984df1972 0x2702129c20b016e)) (q (w 0x1d543d582c709de 0x1f943c581331386 0x2dc3b6848b026e 0x1f6412987e30fb2) (w 0xc0621d852884a7 0x130c3f18337126d 0x12363af851b0972 0x19540eb82610a85))) (q (q (w 0x8145b5870f0abe 0xbfc0d182c716fe 0x13bc1a988e51322 0x4dc65282330a6e) (w 0x98605b876d0f16 0x20142ee8b650fc5 0x109c2ba859d054e 0x4dc6528261091a)) (q (w 0x2dc3b6878b0fae 0x1db2129c7e504a6 0x2de12980b70366 0x2d605b80b50f71) (w 0xd8c05a850f0146 0x41465840b5816a 0x146c1f3862a816f 0x19ac62841b3898a))))) (q (q (q (q (w 0x2dfc4c8849684a7 0x1641e8820884c3 0x264417f89ed0902 0xd8e0a183530346) (w 0x1db424b800d0469 0x2d433181a306c6 0x50c00783530a22 0x1f943ee846e801b)) (q (w 0x34277850f0252 0x4a42618464846b 0x8d4007800d0fae 0x15bc5df87b8801b) (w 0x198c3f080b50fb6 0x1d5406b82548253 0x4cc0af81611386 0x1f6405a848b026e))) (q (q (w 0x35e1c68b4e816b 0x265410881dd0695 0x12d43384235851e 0xc644e489bf089a) (w 0x67c03d823506e6 0x2efc28081430f72 0x4a4339878b06a6 0x1db43ec84cf0fc6)) (q (w 0x365b7800d016a 0x1e2c05ac3371369 0x3cc23041298cd6 0x110c1df804700e6) (w 0xd94215838d0b86 0x22943e985731216 0x9443ee8ad31532 0x1f5c261862f0c56)))) (q (q (q (w 0x1f8400687d10c1e 0x2a5c3f287e30cc6 0x10ac06b42358fb2 0x12c4278890b01af) (w 0x1f4c3ee8573095e 0x183c317862b04a2 0x1f5c26186630fc2 0x11845698a1284ab)) (q (w 0x1be43c883eb0bde 0x130c00687d10fba 0x26ca1a5c2510c1e 0x9543dc43639596) (w 0x1f9409487e3046a 0x4a63ec87b9152e 0x8d62f784430fa9 0x4a212ac38d13c1))) (q (q (w 0xd42007c7d9001e 0x343e884c3068a 0xf462bf800e8253 0x12bc3e987dd1215) (w 0x183c31788e904a2 0xf843be8c4288cb 0xd2c230876d01c6 0x17740598465071a)) (q (w 0x3c3c582ad07a2 0x23a42ca83190fae 0x1f6406a860f0c5e 0x1f644528a010b52) (w 0x314534837a8167 0x7b415e837a8697 0x14cc1a582f705e6 0x15fc53c85410ada)))))) (q (q (q (q (q (w 0x117422d886b0716 0x3c00687d10fba 0x1f8c33187e10fae 0x10ac011837e83db) (w 0x1f6a1a5c3b70776 0x7741ce855313be 0x15b41f088c287a3 0x1f843e987dd09ee)) (q (w 0xf441a544658cc6 0x12c1bd893f08ca 0xbc4179864704e6 0x7b42f785e70886) (w 0x229425787d70fba 0x343e887d901aa 0xc9a059c0b30fc6 0x4a400787e30f16))) (q (q (w 0x3543eb80b30fb2 0x130c57387e28167 0x12e406a87d70fb2 0x130c43541298166) (w 0x1f6405987d70252 0x198444540b381aa 0x3e00780b30fca 0x2e2400740b38916)) (q (w 0x3a094c00f0a02 0x13d408141ed99c6 0x1b24466871702a6 0x1f741c6838f0e02) (w 0x1dc00785110fa6 0x1f5a006c00d0fa2 0x1f8c16d800d01aa 0x1dc1df83bd03da)))) (q (q (q (w 0x10ec4df874f0932 0x2dbc0078129084e 0xab438f8862801b 0x3c33985730f72) (w 0x35600686630fc2 0x14dc3118bdd18d5 0x113406a86708207 0x1c7c1b48bcd0206)) (q (w 0x1ee40078673055a 0x198c3f08cbb0ae6 0x363c5800d0ad6 0x24fc06ac11f18d9) (w 0x34271800e8207 0x18bc18c89b48253 0x1e2c09487e30c1e 0x12e45b7800f0ce6))) (q (q (w 0x14043d8400d801a 0x1db400786730166 0xdfc22f400d801a 0x2ce0ef8896801f) (w 0x32094c4910019 0x228400641ed8672 0xcc6198800c864f 0x2c821a5c3e91211)) (q (w 0xce61ab886f0672 0xf4629b85751645 0x185c15d83430619 0x267c14d87a087d3) (w 0x119626a89708537 0x11be0be8b0b133d 0x214c323840f1215 0x12461ab899e891b))))) (q (q (q (q (w 0x3224ac6331019 0x4d456c403b8076 0x12fe33788fa8953 0x12fa26fc0ef1769) (w 0x327a25fc66f1632 0x52c10744f78b8e 0x47408f88431102 0x7944628bbb0686)) (q (w 0x13ee27d86708a53 0x223c42981b311c1 0x1d4c13c455f8c1e 0xd1413885ad03d6) (w 0x9e614c88cc84e3 0x31fa2b0c31b1489 0xbd4179830704de 0xbd41378c7a8b1f))) (q (q (w 0x68a2e3c2b510ca 0x2d5c4c745dd8a0e 0x67c210819a8c3f 0x18ce473845c8843) (w 0x14be29784ab0a61 0xbfa298c5951325 0xf7a331c05500a6 0x1104485452f8a5e)) (q (w 0x94422e84610696 0x19be30789290c5e 0xdb2338ca170019 0xd4c0978cc7054e) (w 0x329238fc3330e2f 0x3238fc71f025e 0xcdc55f474f9576 0x166414e85e28eab)))) (q (q (q (w 0x26723afc66b0aea 0x16bc4d9476d8972 0x93c16e45af89e6 0x1e023bec31d17f6) (w 0x216c006478b802a 0x214c63788b68f43 0x1ee62628bfc8f63 0x1e923e8c94d10a5)) (q (w 0x15dc5de47a581d6 0xb5c07284c88aef 0x138426880128fa7 0x1f66088890c8faf) (w 0x1e0a3edcd0b0309 0x45456d47dd8212 0x29414647e1801a 0x12c39f428d8026))) (q (q (w 0x1f8e15a82f305e2 0x6ac002893d127d 0xbac0698b5d035a 0x187e30f800c835b) (w 0xbac069831d0831 0x290a3f2c2d50833 0xb7c31c48118262 0x186c26984491696)) (q (w 0x11262eb851e85bf 0xbd20a2c43f0289 0x337a2ebc2b50fca 0x312c31647e581c6) (w 0x13e4607485b863a 0x1d3449c8c8290c7 0x11342838c9c90d7 0x221e197800c90ef))))))))) (q (q (q (q (q (q (q (q (w 0x2e0a25fc787097d 0x2c6c393488b8972 0x225e4588107139e 0x2b42450c13102bd) (w 0x1e1c13f48ed8262 0x24261588afa91f7 0x19da47dc50f11f5 0x19de1ad850f0276)) (q (w 0x32486c113024d 0xcbe18c832f10b2 0x1f3a488c9f908fd 0x3ac0a9491f91f6) (w 0x4ec393493180e2 0x167c46d8c0e926f 0xdc2445c66b1116 0x1b721bac37519e6))) (q (q (w 0x2b4c18f88531596 0x9441a5890a927b 0x238420d491b9236 0x112c393441b90a6) (w 0x195c08981ca928b 0x10e404e8c0f0e4e 0xaa454f80c10172 0x30c3dd865d012a)) (q (w 0x14fc49c811b119a 0x55c0a8806500e2 0x13bc0a385110f0e 0x1f1c3de8acd0c02) (w 0x72e1b4870a8187 0x197439382370a11 0x107443587870896 0x2dfc1ce83a90822)))) (q (q (q (w 0x23a284c4470a1a 0x29a32bc0bf158a 0x2544ad80b900ae 0x29c32b495f93ee) (w 0x21bc2ee40a793ee 0x17c05f84390b26 0xac44af80a700ae 0x51c3c389f710d6)) (q (w 0x2a9c47440a7873a 0x183c26185c312e6 0xcd22c9c4f309e2 0x15d42c987cd0a06) (w 0x114c48f87c70f7a 0x222e4458b0e8caf 0x26cc47485a9120d 0x146c213875f0f9a))) (q (q (w 0xac432b85751116 0x29c4358787074e 0xc4a32bc39d123e 0x242c2ba85370932) (w 0x9442ca87c70f7a 0x12bc2e188e9116e 0xe7448f86570f82 0x1d7e05383a7014e)) (q (w 0x32fc445c66b1999 0x1e1c3af87cd074e 0x1d7e32b87c1014e 0x12e4445c7871115) (w 0xf1a483c75f0f9a 0x10a428986c90e6a 0x33244ac872692d7 0x24c49b846e92e3))))) (q (q (q (q (w 0x1e1c4b8829b0922 0xeac4b583bd00ca 0xf94483860f097a 0x195c3e0875f0972) (w 0x247c053854b10d6 0x29e1ce87c70f7a 0x330a052c0a5024d 0x182400643e581de)) (q (w 0x45608a800c8c13 0x13f421984e31711 0xd7e287835e8caf 0x303a083c1070019) (w 0x1434607475f8a0e 0xb0e161800c90d7 0x3452483c4bd0a39 0x66a49bc0970f0e))) (q (q (w 0x22a40b7818b031e 0x2743f480bd00a6 0x44c080872700a7 0x25c3c3829f126e) (w 0x1f5c5db8118831f 0x5ac067411989ba 0xdd6335837482d7 0xa944ad81911159)) (q (w 0x15e42dc419190de 0x4c41c2847e854b 0x137600c8013003a 0x320e4c1c90019) (w 0xb9400642e185c2 0xb8e171800c85cb 0x32191c3230019 0xb9c006410f821e)))) (q (q (q (w 0xba6174800c85cf 0x32088c1110019 0x42c00640fb81f6 0xafe15f800c8217) (w 0x32160c2c10019 0x74400643298652 0x7560ea800c83a3 0x76a0ecc1d90019)) (q (w 0x22c400641db859a 0x1fa64e7800c8faf 0x3218ac3150019 0x283400648b193ba) (w 0x256e4ec800c926f 0x32428c8510019 0x296c00649779522 0x25ee598800c92f3))) (q (q (w 0x324becb6d0019 0xc5c00648899112 0x1e763ce800c862f 0x324c4cb3f0019) (w 0xb34613498b96f6 0x26ae631800c9327 0x3219ec33d0019 0x16e4006493b9276)) (q (w 0x11a6234800c8b73 0x324d6c2cd1971 0xcb4006433b8676 0x26be684800c865b) (w 0x324d8cc110019 0x344c00649bf96c6 0x142e166850a9383 0x32303c6070019)))))) (q (q (q (q (q (w 0xb3464449a39346 0x180e1668602938f 0x1ea206ec0dd0019 0x2c8c00647a9859a) (w 0x45e08b800c9393 0x3246cc8d90019 0x54006497592ea 0x1e2e3c5800c802b)) (q (w 0x3219cc3390019 0xb3427b47d98fb2 0xf461e8800c89ef 0x3216fc2df0019) (w 0xb3408c4897912e 0x36152800c8233 0xa9622f85ef1265 0x25f2013c027004a))) (q (q (w 0x2cba166c107110e 0x103c4b4497d8ce6 0x272e307864710a6 0x305243fc32710fd) (w 0x11842f7871901da 0xf0c1a5879109ea 0x102416d83bc8e33 0x273e46681528813)) (q (w 0xb7234bc6970241 0xb7240bc0f1102e 0x339460449d9837e 0x210a4eec2b505ea) (w 0x3ac50148438686 0x3394421834305b2 0x4740f282b5118a 0x3ac65649e5823e)))) (q (q (q (w 0x23141a189dc93f3 0xb9a4eec1c1037e 0x1e5a191c2c10646 0x2802255c4ab07e2) (w 0x12f448549fb91c2 0x18bc31683b9098a 0x9245fd49fd8c1e 0x9260df831d041a)) (q (w 0xfdc2fb8be705cd 0x19ac44189d31156 0x241441748ab8662 0x283c51949059046) (w 0x20d2506c2370ec2 0x3e41e74835837e 0xfb42cb4a0f820a 0x286633580b4942f))) (q (q (w 0x9ce13982771189 0x1b9611886e50691 0x2fe250fc2c305c5 0x18b250bc229142e) (w 0x22043fb4a218bd2 0x245e48b87809457 0x19ea101c20318bd 0x279c3a64a3381ca)) (q (w 0x72c12d8c0e946b 0xc041d64a438e16 0x23f621b88fc8603 0x303a522c4331389) (w 0x1404522839711fa 0x13e460e8300872f 0x111c08d8397099a 0x27345f5876b0906))))) (q (q (q (q (w 0x11c34243018a02 0x139c21c818e872f 0x27dc04a8b6a831f 0x38c0d1818d00b6) (w 0x13bc06184811206 0x9dc3dd89b30286 0x1ef43e3834111c2 0x267c25e84c50972)) (q (w 0x123402dc78704ce 0x29fc26283cb0d9a 0x1f1c25e87bd0c1e 0x49c0208944891b) (w 0x38c07580e50d0a 0x1234447877d0f76 0x12e426284bd0796 0x1ef42238bfb0c5e))) (q (q (w 0x1f0c3078a7f0f8e 0x21c2246c91f0602 0x30c1ff85ad059e 0x1f1c02d88530c8e) (w 0xc743078a7f0f7a 0x16c2cb88e880b7 0x1f1c36288850e52 0x29fc22384530f7a)) (q (w 0xc7418087c30c1e 0x30e278890680b7 0x123406189b900b5 0x16e18087c3123e) (w 0x13540b886030315 0x30e3858a431652 0x5343dd88cf10c9 0x30c05383bf16fe)))) (q (q (q (w 0x13bc47485950562 0x6cc262842b0696 0x1d3448f860f088e 0x30e18087c3034a) (w 0x19fc56586051149 0x12bc394872f1216 0x68a0c5c6290b2e 0x2741a084030ebe)) (q (w 0x25c4429841b0282 0x1f1c25c84bd0a2a 0xc6418087c30f7a 0x106e139864687ff) (w 0x63c0c583ff11d1 0x247c18c831d0186 0x6943a687c70f7a 0x30e18087c300b6))) (q (q (w 0x10921ffc50710d5 0x290c0508435014e 0xffc18087c3181e 0x12340b88924891b) (w 0xd040c782b107fe 0x14544d988530b52 0x6943a680c30c5e 0x247c307878700b6)) (q (w 0x249202dc3010f86 0x14243dd40c3915a 0x5c41f48c0f1486 0x63c1ff80c302ca) (w 0xc0c4ca83010f86 0xc6c580874d0f0e 0x30e18087c3123e 0x3ac0618b8d1599))))))) (q (q (q (q (q (q (w 0x18bc16b84b9098a 0x8a418d82b711be 0x1f0c3de87c700b6 0x16e48f860f0602) (w 0x135460781311725 0x121c084846d09ce 0x16e223805b0ed6 0x30e243810f1141)) (q (w 0x9440c5416580b6 0x29042a785b0831f 0x1c0c39e822b0e92 0xf9c5668acb127a) (w 0x285425787bd0a42 0x2b4c42988a51402 0x183c31787c704a2 0x14262738ae8899b))) (q (q (w 0x13340d2874d091a 0x9445698a010b52 0x114c3e388e90c5e 0x1d3c3dd84650c1e) (w 0x1dac08a8887123e 0x16c18087c302ca 0x1c9c1ff803e82cb 0x25dc01b83fb19b6)) (q (w 0x11940b284b9031a 0x111c08a8887126e 0x33043e6403780b6 0x12fc3e54037806e) (w 0x31cc3dd4037806e 0x133c444876b0c6e 0xdc3e08ab10cda 0xf0432b8ca280b7)))) (q (q (q (w 0x10cc5c44165962e 0x10dc431430189fa 0x122c5bb852b1376 0x32c1d643fb8ce6) (w 0xf2c1bd85f11892 0xe341d1854d06fe 0x12641df83bd071e 0x10dc21d8c0f1272)) (q (w 0x1f043de87c7084e 0x14045c440cb806e 0xfec3b583010196 0x1f3430789b30b56) (w 0x1f2c2a5870b02ca 0xc140c740cb897e 0x25cc26188e90366 0x1f320b2c60f10a6))) (q (q (w 0x32c3e18165133a 0xdc3e087bd0f8e 0x169460740cb923e 0x6ce245852a831f) (w 0xeb604981110319 0x32c3e285750669 0x1f1c0b2891e87f7 0xffe01b87c10f7a)) (q (w 0x158c2b284771841 0x214c4d983410b52 0x19cc295852d0876 0xda42808537123e) (w 0xfec3e683ff0f86 0x32e06587c50aea 0x22141b285ef1191 0xd5c14187bb0e92))))) (q (q (q (q (w 0x1ef43e38267134e 0x23a4307897304a2 0xdc3e0891f0986 0x1c5c3b543fb83ba) (w 0x1ef43e3803b1236 0x25cc18c84c311d2 0xdc3e0891f0c1e 0x15941fd866687ff)) (q (w 0x32421fdc3ff0a6e 0xe34230836901c6 0x16a450088e107c2 0x9441ff87bb07f6) (w 0x13cc47489730632 0x130c48f860f09e2 0x13bc3de87c70f9a 0xcd401b87c10196))) (q (q (w 0x269c4718240866b 0x17dc27d43fb8a6e 0x17fc25a81a087ff 0x81c140828307fe) (w 0x166c607844d07f6 0x32c27787870b3a 0xe9c5ea83350f86 0xa0e29b85650ac6)) (q (w 0x2dd4245892f0ed5 0x2a0c65a827b0076 0x150c1c581bd007a 0x32c27782830a82) (w 0xcd43e180370f82 0x248201dc53717aa 0x188213dc0ef0b1a 0xd042db867309ee)))) (q (q (q (w 0x14dc3c3891f1402 0xec2d483350f86 0xfee4d68a088507 0x150c1c581bd0549) (w 0x1f32152c0ef0a82 0xcd43e1828307f6 0x186c2df818e8507 0x19b402d833b0c76)) (q (w 0x14dc3c3893b0662 0xa0c01d83350f86 0x7b42e6852c80b7 0x28041a085b70ce6) (w 0x1f0c06584ef0f0e 0xa0c01d85a9066a 0xee48f805b0f9a 0x1f8a02dcb1108c1))) (q (q (w 0x110c599418f81de 0xee2ba803a83db 0x28043238ce70f99 0x50c64d89268507) (w 0xd041a287bb0ce6 0x99c06584ef0506 0xa0e01d87c50b5a 0x1eec1ce826108a1)) (q (w 0xdc1a083451202 0xb243e642618b5a 0x13bc3c382611402 0xa0c06585ad04ce) (w 0x98625f803b0f8a 0xa0e1c6842b076d 0x25a219ac7e30f75 0xef41df840b071a)))))) (q (q (q (q (q (w 0x10ec60789390932 0xc045c48427086e 0x13bc3de87c70ed6 0x12fc3e5856d0196) (w 0xdc3e0803b0f8a 0x32c27781b30a22 0x1a045e880f28367 0xefc2218023029e)) (q (w 0xe342158791112a 0xe8c128893f1216 0x130c4b9859311d2 0x183c2b684f109e6) (w 0x1f0c33981b28603 0x98444587cd0602 0x1f1c25f87cb0ada 0x32c01b87c10f7a))) (q (q (w 0x23e201dc03b0f8a 0x9a461940cb809a 0xec48f41b39496 0x986020893e8077) (w 0x1f043e380e312f6 0x4f42404269806e 0x9a44bc433b889e 0x2cda1fdc03b0972)) (q (w 0xb40e28441071a 0x3bc490845d08c2 0xbdc0f48a3887ff 0xf620f4c11f060e) (w 0x40c0f48c490e32 0xfec3dd8ad30c92 0xc643de87c707fe 0x23a4307862f04a2)))) (q (q (q (w 0x1f0448f803b0972 0xb0c44b4307806e 0x6b21fdc76b0f42 0x1b1c5a887c5028a) (w 0x1ef43e3893f0c16 0xdc3e0803b0972 0x21920a2c60f0806 0x253a0d6c8c50096)) (q (w 0x6b41a087150262 0x1eec1fd831b028a 0x122c5a08b2713fe 0x94427e83070ed6) (w 0x183c31788e90632 0x1f346078403123e 0x144427184e109a2 0xcd20a2c03b0972))) (q (q (w 0x118464d834106a6 0xf841c6813109da 0xc6c0b2818b09de 0x247c45b88e904a2) (w 0x1f0425c87bd0f8e 0x1f0c31380370076 0x1f6a183c76b028a 0x2bca19ac05d07ee)) (q (w 0xba416081d5132a 0xc1c08388870f42 0x1be2183c7870ed6 0x116c28285ef1426) (w 0x39c0f488a506f6 0x25e43dd810315a6 0x22dc12883190f8e 0xdc3e084af11d2))))) (q (q (q (q (w 0x94425783ff04d2 0x1ef43e388b711d2 0xdc01d87c10972 0x247c18381450f86) (w 0x75c0338a348207 0xe8c3dd8387077a 0x182c3f185470082 0x51c22d845d0716)) (q (w 0x120424b843f089e 0x16643de878708fe 0x303c0e583690f8a 0x40c3e684d709d6) (w 0xec25c851b09de 0x1f0c01b87c10f96 0x19c30541d7828a 0x2ec0de874d11fe))) (q (q (w 0xe2c032817f0a8e 0x10741db83bd033a 0x1ef40eb839d0822 0x13ac60781cb0b32) (w 0x13bc08187cd09ae 0x1f2c01d84b90a36 0x5143e180370f82 0x1e1411a8b5c80cf)) (q (w 0xe7405383bd0ab2 0x19c2fc85330902 0x303c0e583690f8a 0x40c3e684d709d6) (w 0x1a5456586c109de 0x12e428d87c7159a 0xdc3e087cb0076 0x1f0c47d87cf0f7a)))) (q (q (q (w 0x182c49f4067828a 0x1eec0a180668177 0x1f1c56680bb035a 0x13ac60784030f7a) (w 0x146c08187cd09ae 0xdc3e0803b0972 0x23ec3e781450f86 0x2dfc46287ba80cf)) (q (w 0xa0c21f839d0aa6 0x190c31f806706ca 0x72c25c851b09de 0x16b40a287c30f96) (w 0xda43e288fb0f9e 0xec26b84eb181e 0xdc3e081030f9a 0x4c44bf872680cf))) (q (q (w 0x1dac020817f92da 0x2b341f280bb0142 0x1ef43e384ef0a2e 0x109c20180370f82) (w 0x75e217874d0856 0x29c1d4817f0ed5 0x1d3428680a1084a 0x16a40338427085e)) (q (w 0x135c2758c0f0396 0x1f2c08187cd0076 0x1552033c1450f86 0x19142f285e7075e) (w 0x29e01b87c103ae 0x11741d1860b1599 0x17942f3855506ca 0x6040b7825282ff)))))))) (q (q (q (q (q (q (w 0x3bc3b581310842 0x1e1c3e383a3127e 0x135c2758c0f0806 0x75e01b87c10972) (w 0x156c56680450175 0xd040eb8283077a 0x29c28d817f0c8e 0x1f1c3e581cb00ce)) (q (w 0x5143e184b90f7a 0x303c1b487c50806 0x1f3401d84d709d6 0x1f3c01b87c10206) (w 0x256a01bc4bf11f6 0x9a43c380678cd6 0x5143e184af006e 0xec25c88fb0f9e))) (q (q (w 0x330a01bc1030f9a 0xb9a01dc46107c6 0x38c17340a78d0e 0x5162b98caa8207) (w 0x21bc2d381d51135 0xa741b983310cb2 0x1e6c667417f8662 0x441cd86588397)) (q (w 0xdc2b585b883af 0x7641cd41e98ae6 0x106a0bfc8ab02fe 0x44c0524235868a) (w 0xedc0118396814b 0x11c0794269877e 0x3ce1df83b70046 0x19d2183c4c31251)))) (q (q (q (w 0x16ca08fc11d023e 0x47c47c8367008a 0x11664a86b10d76 0xd9e1a2888f19e9) (w 0x6321cbcad70fd5 0xad40224335866a 0xd36210834c808b 0xda1d4c04d1309)) (q (w 0x20242ef41d183a2 0x121c09a8ad0875f 0x88e111803687cb 0x42c44381d905d1) (w 0x12e4555827487f7 0x13bc5e4852b011a 0xd043eb867310a6 0x54339888706e2))) (q (q (w 0x1d0213ac48b1562 0x4a41ad80a30136 0x122c3ce814709fe 0x28c13a87388147) (w 0xba2051c48b0f3a 0x3ec50f4275910e 0x221c1fd80a30e8a 0xfee2b68a5c8147)) (q (w 0x209c20dc00d006d 0x1fb220ec56d0ae6 0x17ec171443b81ba 0xdb40de8c8488a3) (w 0xdc2b9888705d2 0x20b40ad80650102 0x17f40de82e088ef 0x56401b8ad90426))))) (q (q (q (q (w 0x123609a80650102 0x22c41d585d50acd 0x8444548cf0896b 0x12d417081dd0582) (w 0x12d601b828f002e 0x84c0ee8079061d 0xdc25a81bd041a 0x1234006828f0756)) (q (w 0x10741b8836d051e 0x4d44f18477105a 0xb04170400d910e 0x1e40de87591152) (w 0xa3c0f2880b041a 0x21fc01b430f8ada 0x209c443836d061e 0x5c42887ed001a))) (q (q (w 0x364f1882d026a 0x20c44298a190029 0x18424084ef0c9a 0x72419689b10bfa) (w 0x21fc1bb83270482 0xd0409a80170102 0xbc415987a080c3 0xd04030803703ca)) (q (w 0xa3c2e48c7680c3 0x1544eb82130ad2 0x56c22881bd00ca 0x4d400b81071356) (w 0x107403088270756 0x106c00689e3105a 0x1860068061104e 0x17e4228815908f9)))) (q (q (q (w 0x4d41d5856900c6 0x20455e8036861f 0xfec0e8432780ca 0x6f41938063073a) (w 0xbc415982e080c7 0x18c4fa803703ca 0xa1c13e830f104e 0x4d403088bb0512)) (q (w 0x20b420e800d0682 0x3400b843b13c6 0x255c44380c30146 0x2c6a006c0a3026a) (w 0x59439c4061820e 0x51c004810b062e 0x1e7403088a119f6 0x164c0988ac280c3))) (q (q (w 0x2439c872b0e4a 0x2282031c4ef028e 0x232c06180630216 0x1863ce806109de) (w 0x1e82031c8870fd1 0x16c2051c7390586 0xa540f286cf0e22 0xd040de8647041e)) (q (w 0x12bc18c836d05d2 0x183c1478a65116e 0x24dc395410b91de 0x2a4051810b0986) (w 0x18c0ac8065011a 0x28e01b8061090e 0x5c443833906d9 0xa3c03081590146)))))) (q (q (q (q (w 0x1844438a3080c3 0x26c3d14061851e 0x186030800c8147 0x84c0de810704e9) (w 0x18601b806500c2 0x42e07d82c305c9 0x18601b857300c1 0x1fe445b831905c5)) (q (w 0xe5c09480fb0586 0x1e3c31380c30e76 0x374428406380c6 0x18e4c580628187) (w 0x1e8428d85fd1025 0x25d41cb8751085e 0xf9403e805500ae 0x1843138063026a))) (q (q (w 0x41c4b2400d801a 0x41c033400d801a 0x36006801513d6 0x43c24383e50c3d) (w 0x36166800c802b 0x1674458820104c9 0x324c1b5886f03aa 0xdb200ac0150f5e)) (q (w 0x41c17182c1132a 0x221c00687af002a 0x147200ac9e3001b 0xda030c89510ea) (w 0x10dc5bb40638102 0x160401b406789c2 0x37610f80368103 0x2bda07dc3051539)))) (q (q (q (w 0x992087c50d0a0e 0xd3c1b94129854e 0x16845b042018cc2 0x9d620784d8843f) (w 0x6b413ec0290d15 0xa265028638850f 0x1f8c153c1ad127d 0xb362bf88788587)) (q (w 0xb8e27c84fd07bd 0xf2c21880ab1121 0x1cac1cd8a5507c2 0x277c3a0880b138a) (w 0xeec2138405073a 0x265c4078573169e 0xdc1bc872500f6 0x14441c181b70716))) (q (q (w 0x109c03b83be861f 0x19cc2478527003e 0x346c2ca862b0972 0xe2c171839b0906) (w 0x176218bc60f0706 0x166c1f785c10ce6 0x8ec39c8317079a 0x203c3a0856d0706)) (q (w 0x197c531423b932e 0x120c1ee431789fe 0xc5e18b839b088e 0x23a42b284b901fd) (w 0x1ccc0db87390476 0xe242a185951742 0xe6c24182e31506 0x7fc38302f2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(5,1805979735667294212),(6,16644251700),(7,262468980880201815603684622340),(9,119860593524869),(10,1253428),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(19,3136185197056112009221),(27,1376296),(29,262471096758663081733174534164),(31,122059885240455),(34,252565460123102331798292733956),(40,4685896383670841417754),(41,8117504230224869556359),(45,8338666971585164517396),(46,14228693133),(48,2555846082668284705970653263052832),(49,84121834545192),(51,140752589529241),(52,3837386660635610390535),(55,238713322386694149),(58,139649050722388),(64,16712015912),(65,9297848144166682435708),(77,10939588632),(81,15436374040),(82,14295875717),(83,56826081301418733940015156),(89,3837170492802037260324),(90,17181941922),(91,972861642219069573),(93,982956431121395484359301439494),(97,100616186806324),(100,155037179535383),(101,319785813670150151),(104,1062973770632036485),(105,1491011),(106,30238247649287),(107,3837359663229853573145),(108,14698610838),(109,15503827140),(110,1044926384022028328),(111,67103131089541221671239705),(112,3837386691972967055367),(121,31435023095305515644919826),(123,121504558719084),(125,69826370838587),(127,628943665956432950710120775705),(129,846774597486805013),(131,10268876852),(133,90170222338100),(135,123160269258848),(136,10000310324),(138,14295408692),(139,117109934825524),(140,8302030241946846535733),(143,14351864157159685283844),(147,120960574455941),(148,1062952877763625100),(150,84122572824711),(153,118759537975431),(159,104465886920839),(162,544961945942671367),(177,2535563672762438451610998977085456),(178,38388006936217796808974402),(181,698225386013423068555558158355),(187,14499438108649850052614),(188,15570935971),(189,249),(191,9445872493006939242548),(197,21104030004188964618594278248811020332),(199,382840056878374933),(200,990906280049918097),(202,734167012603887670),(213,26643054691),(214,34088551882759),(215,26106183779),(216,26374619235),(217,4685968447862754123823),(221,17613609726801040847736056702350442500),(226,1315075283132653572),(227,1315079681447600132),(228,95119098552372),(229,139103322144852),(231,122060489293974),(232,11073388584),(234,11611185204),(235,139102449664163),(236,11074052148),(237,774711505958502453),(244,954866483216588852),(246,549493036313665555),(247,262460819745340580137078677510),(248,10847144907794660253702),(256,1148521270885056674),(257,1044962122311000199),(259,819750800968704134),(260,1035923583082487942),(271,140754468946093),(273,1044931881580167208),(275,5704802357),(278,876598),(279,12752183474),(280,1806001728584532012),(282,572024226576769071),(284,468412297619251205),(286,441403896880578610),(287,1044962122311065735),(288,102266259734690),(292,38388006927186405009727526),(297,1139515171947364514),(298,3837359663229853573137),(299,16980287650),(300,1017934475219542164),(301,1040451374985887949),(303,122060555886739),(304,4981098332045319979028),(305,936845489248239751),(308,123616502338688522714783762),(312,4685941425712012869679),(313,61026586763311),(314,4095636603756207259692),(316,119988322814696793961603095),(317,4612176957519572533273),(318,3099219650765100589062),(319,17114579106),(321,468427693265363014),(323,207992666979528472166138044437),(324,9335115471768526487716),(325,30238717452295),(326,8043753310768690528389),(332,247727118711201797),(333,8117418661831949516936),(334,16979992738),(335,114360954527884),(337,74961592098329422048968824),(338,8707908162154976944153),(339,262471096758649562139743133716),(351,12282388532),(352,12550823988),(353,262471096758649562139743133720),(356,139102986289314),(357,990895282383364229),(358,139103389122729),(365,69827377619015),(367,76473265994280010949894196),(368,103366039732276),(369,123710025072803),(370,97867541938228),(371,846774597487591476),(372,103365100077108),(380,12282380454),(384,21104030033899525782898925267608682542),(387,563009333559468052),(388,155037179813915),(391,4564029959977375761855316545167385),(393,8707908162163903733966),(394,117111142948916),(395,9408875429214446207108),(401,102815344263220),(402,10773281390098171396133),(404,139100906020916),(405,139100905914530),(407,103909553528857),(408,16980090932),(410,76170591731938095401173132),(413,122059079737491),(414,16980287540),(421,68727664648261),(422,855775748757307536),(424,4686035995257410584622),(426,2150098843603716459575852614696964),(428,13503588675189469765710),(431,140754602524834),(433,1002769819828112259811612655682),(434,53332018872397),(435,122106193817080500637327413),(436,1892559),(442,16980099234),(444,80273342496835),(445,32039855016569794759639046),(447,32039670540121858879045636),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(456,1459212463857246212),(458,1004371442890612768),(459,9298113876332685008950),(460,7600914345114155008144),(461,116561924366468),(466,1468229558850871302),(468,2619734925730520383492),(470,990895281846394932),(471,77379960255384546129690686),(476,572024229798355023),(480,2072781),(483,13503588686185123004494),(485,15053020595190753755202),(487,923326993851793540),(488,15503564852),(489,38387232118904810627211272),(490,932334193106534532),(491,1135030266232471759),(492,1010196854899825853960200667180),(493,986377388634980484),(495,119860593524899),(500,571990141984759834),(505,139103657795686),(506,17114300561),(508,76775349870719781284741294),(511,2150163224646857231062074145439769),(512,8707854109071898083473),(516,572025879132758024),(523,4686022491057880162372),(524,2535563662182935433296210846433284),(528,113812205420694),(529,1153045214564909269),(542,936832844864520327),(546,1751949738708197394),(548,20605184110272661353157096541172285472),(549,14295687315),(562,120410818969748),(563,544979540074897433),(564,584376011005927966967048994868),(567,7010614017409712005261),(569,114360820310158),(570,38085074302354262623354902),(580,1459212464192790532),(584,12819341474),(585,1139548160517439581),(586,2031683),(591,88255421988844984502124548),(592,262472305979644112343537303579),(596,1040450275272499335),(597,9150589484786903531640),(598,12027745566500336549956),(599,69825498677327),(600,4686036002956072681524),(601,544974042382540825),(603,860288146155643045),(612,163426221028544491710826299398),(613,307041169708493863709275947074),(615,16980385975),(621,139103322153108),(622,67103426741918839461920921),(623,4612122914324513988633),(641,139103724871892),(644,959379433189441681),(645,9187496469986557329461),(657,71335183682455599869984942),(658,53327991848977),(660,2576128494387962280986937770975257),(663,77379554463061319026835619),(664,127550664253477),(666,68725181653069),(668,14967021765),(669,127554691580068),(670,29140346839060),(671,1787965337627672585),(686,200118431686700),(687,21104029996758604189170456233704349749),(688,68725651234869),(699,2040039),(705,311980839500503972109145391108),(711,37480611392546948035944470),(712,945856537129287827),(713,2576175536713955068366426772914242),(715,200118431744044),(727,572025878662996015),(728,1648378493358686254),(729,88859811125191751070040070),(730,97927087034389872708780102),(734,12282282131),(736,1144045712428351662),(737,572025879132741702),(739,17614360195764928077464281604348329988),(741,999916228016521351),(747,2535563660369472862852026797801476),(750,120409275154574),(752,4464607518428148318249),(771,117108928356404),(772,15101239348),(773,14647097636781151133702),(780,17114833084),(784,1153025970024071330),(786,123314344747336099095494722),(793,20771337580031890126993015319470374932),(798,15101239479),(807,123709353918612),(808,1035945024565747846),(809,114358941221000),(810,8523242539399945330833),(812,16980148387),(813,91813382119477),(814,999899734134243473),(817,104465886683271),(818,66527634972742),(823,314474552821473668512709361684),(824,1499188),(826,1751936540138848260),(827,2089107),(828,1769950938648330244),(829,1787965337157812228),(830,441397847553171506),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(836,3350797),(838,463901000940683289),(840,3186967),(842,3252503),(843,1801453046631383046),(844,1153060608666992819),(845,3350807),(846,3186971),(847,3219739),(849,3350811),(854,3318049),(855,3350817),(857,3219749),(858,3252517),(859,2662693),(860,3350821),(863,3252519),(865,1769972931565568044),(866,14352044320389790793794),(867,1783483730447679532),(868,14499618272979467206722),(869,1819512527466643500),(870,1842030525603495980),(873,3285297),(875,3350833),(879,3350845),(880,3187007),(882,4649056922773817245740),(884,118761350283447),(885,90713400713236),(887,3252549),(888,3318085),(891,3252551),(892,563003285440143392),(893,3318087),(894,29139474259987),(895,14942340130748496445506),(896,14610298737421724516418),(897,1787978535727161362),(898,1801492083388342290),(899,1837518131628236818),(900,468427692728123400),(902,83572547723273),(903,5977434210898224906335),(905,1062977068563013765),(906,15101116569),(907,127006210973849),(909,3318111),(910,8486475166884895572116),(911,127005875257497),(912,140201827025046),(913,3285359),(914,80273342496875),(917,954843394345042004),(921,1134987379439861884),(924,1143994578694602878),(925,819735405523927094),(927,25691961310803128121204742),(928,1035908187637710950),(929,684627416702812184),(930,1008886589873487968),(932,33539064520742),(933,123314344747334449559617602),(935,14295687220),(937,468430989786751023),(938,140754468454545),(942,414377898989232148),(947,1135033558257049705),(950,2072669),(952,54432000286740),(953,2150098844208105591415719610859524),(958,572025875709927444),(964,1143998428126150782),(965,138546787024920),(966,468430991464718404),(968,563017029335531597),(969,2150098844208105591415721020260358),(970,9408812344181624193156),(971,1117012568181407864),(972,1315079681783144452),(975,14942245541958624911366),(978,2150158270771006118239077379776518),(979,17181311037),(980,9297843628468399939605),(981,8523395679929217761412),(982,563003286044188752),(984,792703361794949212),(986,53332421533776),(988,2576175538225075449395465035399212),(991,11953958580309222031364),(996,100617260728470),(1000,314474552821482660866946351148),(1001,163426221028544491710826356742),(1002,10256668958399333072914),(1004,954845043612090420),(1006,1144031413340717080),(1007,468396903785209861),(1008,14295531572),(1010,66498742345048310990667797),(1011,972894631594852505),(1017,468400752277233669),(1022,9298194909241751183401),(1023,8120721449),(1024,8191029989492231110664),(1026,16980041890),(1027,7181320242),(1029,4464575966839121977352),(1031,1116972980930379896),(1032,118761148956825),(1035,46733271146501),(1039,130300651741244),(1045,15053115172981817532478),(1050,4021858611570007154696),(1055,69825297080375),(1057,21103644531930654356122563617545666566),(1059,7305658333200229924999),(1063,382835107532316694),(1065,69827377741886),(1066,563009333223923780),(1067,382838957635182617),(1068,382838957366747161),(1069,563017027187785773),(1070,4464575975085928947734),(1071,69825297096763),(1072,1139537163857109097),(1074,34088551882774),(1075,84122639843412),(1076,954847243776589908),(1078,130306355986516),(1079,12819202210),(1080,302088200514816231442559287346),(1081,16980582613),(1082,38085074455495893286748226),(1083,137453719216315),(1085,15101214873),(1086,2435078316766309433348),(1088,30240126828564),(1089,140754468700348),(1090,262470492037476332793191841836),(1091,1548340),(1094,100616455241875),(1095,572025875844210733),(1096,15089819494550314680345),(1097,2150190453584585897409895756611588),(1098,53332018831392),(1100,1008890439305035872),(1102,67103131089541221067202568),(1103,9297843613625530097688),(1105,7748524324298068828270),(1106,69825498669118),(1107,544994385696464934),(1108,102266460979345),(1109,139102449336372),(1111,9445746394416664862917),(1112,124807187562548),(1113,10939973686),(1114,17181941936),(1115,69827377725500),(1116,127558517137613),(1118,118757524570245),(1119,124259512311986),(1120,2435240462846508867604),(1121,274854729019115366590001463342),(1122,34088551882790),(1123,122058542530583),(1125,122060287320199),(1126,14647012062339038109700),(1128,262470492258846274375257702404),(1129,959382182504931349),(1130,114905475416096),(1131,32989040255012),(1132,8781713155605627584564),(1133,2072795),(1134,262472306053435592238002880532),(1135,68723436593188),(1136,2576128490155799620174094440783916),(1138,1499314),(1139,2535563671855448907461402672087084),(1140,69827377856604),(1141,127558517030949),(1142,14497259673),(1144,17114652870),(1145,954842291477094409),(1146,15100993698),(1147,792713258540826705),(1148,30240126844950),(1151,414377898519330836),(1152,468430990793498671),(1154,1134975282261426230),(1156,114362967793800),(1157,32947139699609123953328172),(1158,14765695109),(1159,127008694272147),(1160,74961665957367159752687766),(1161,16912310364),(1162,2072801),(1163,9297843639466133823521),(1164,382836208453320729),(1166,468418346409599001),(1168,414377898519330841),(1169,32989040254996),(1170,8191210149424137453713),(1172,563009333223923732),(1173,68725651431484),(1174,563000536661000252),(1176,29138736037893),(1177,382835108740366361),(1178,127008492896391),(1179,1204276),(1183,3911124121526621863942),(1184,382836208453361669),(1185,12752126013),(1187,563003286044188704),(1188,314470321470415540720478142508),(1189,112711687086220),(1190,3910993502292410744876),(1192,238708374114467845),(1193,16712007893),(1194,1044959372659425413),(1196,120960574783635),(1198,563000534983155732),(1199,1035937327514755217),(1200,53332622442513),(1201,66498779337643682792120370),(1202,10268868744),(1203,1040453574210109572),(1204,32040076422541273222185026),(1205,21103969149531304502127684517634867266),(1207,84122572750871),(1209,563017030140862524),(1211,120960574849076),(1214,1843362),(1216,563003285440167968),(1217,140754535039030),(1218,2435213424755130548228),(1219,9445872497404447989780),(1220,56825564738566216843952152),(1221,12282175540),(1222,382835108136296470),(1223,118761551593620),(1224,116011228913817),(1225,8264825944947502260245),(1226,12483698850),(1228,127558852591782),(1229,12027736546106337992713),(1230,2072796),(1231,12685000866),(1232,17114652838),(1233,70427898945374173921443892),(1234,3910970979345934680080),(1236,4058752127206894788649),(1237,783716505988833332),(1239,1062973771168653364),(1241,69827377872990),(1242,17181409442),(1243,9372080965826292457557),(1244,68725986926624),(1245,140752589619407),(1246,140752589643992),(1247,15100821556),(1248,485316626136606957356293267508),(1249,118757524684933),(1251,851272699623800885),(1252,127558516842548),(1253,314474552821491685659863695422),(1255,119988322814681399993368580),(1256,124257968619629),(1257,140754468946108),(1258,314468808542068927279019638800),(1260,270245117720600596),(1261,4649056922774018555943),(1262,2576128482901396048662391750434841),(1263,15503769766),(1264,468427692124217361),(1265,2039961),(1266,21103644623539123957605416581497823255),(1267,8191178622027722571921),(1268,103913848496181),(1270,122058073038998),(1271,990895283188695173),(1272,932341889620869256),(1273,792725353370058887),(1275,15436669071),(1276,238718270792998917),(1277,21104030006664844438919634463823945772),(1278,314474552821523214704874848300),(1279,118759537975444),(1280,69827377872958),(1281,144296838723706290810476723457673614475268),(1283,1157564204669730870),(1285,97866870849683),(1286,9150364261369926058000),(1287,923326994321678470),(1288,119311306784792),(1289,2287643990609495269397),(1291,1639378990081204277),(1292,2072738),(1293,572010485097603104),(1294,12818825270),(1296,68726724984883),(1297,999903580948406407),(1298,1116976830227726456),(1299,139648111247486),(1300,3837386691973973729321),(1301,9297978736455073431572),(1302,136354408792184),(1303,468430990658830343),(1305,119988322805674200805720068),(1307,22542136057878),(1308,3910984495093021786156),(1309,252559716987521837668862312452),(1310,140750106263615),(1311,8389484636),(1315,9150580475938649784440),(1316,136349576364152),(1317,69827176046639),(1319,15839584452),(1320,11216192405648418635792),(1321,9445876983410548113534),(1324,4021867631414518071340),(1326,3837386676580274069545),(1327,1135007721545826428),(1330,68725651152941),(1331,2662705),(1332,468430992672219143),(1333,468430992672809039),(1335,141299458998326),(1336,96114288681857373186736174),(1337,16980435108),(1339,8523702366),(1341,17248010364),(1342,120960574849172),(1343,572024229395554336),(1344,1134986279256858705),(1345,108312969494662),(1346,22542136057876),(1347,2089122),(1348,247720521641435143),(1349,9445795929614452318384),(1350,13429792702690358820908),(1351,122604070346814),(1353,105011884277854),(1356,572024229395554366),(1357,139649856028688),(1359,113811265822860),(1360,15503843473),(1362,38387896246718663949074440),(1364,1044962122311065775),(1366,122060086493334),(1367,752158315127275528),(1368,16980385945),(1369,1139547059999326328),(1370,9335115471767049961634),(1371,9150557950242924298360),(1372,84122706968597),(1376,116004651442244),(1378,936845489248256133),(1379,140754468438203),(1380,19948899517284195091136516),(1381,122408425186410819356295234),(1382,119688342092277903713206338),(1384,118761551241366),(1385,38387305766268418042265644),(1386,122059884126231),(1390,17181409425),(1391,68726725247067),(1392,120409140920460),(1393,122060489080974),(1395,16980476124),(1396,990904630581035153),(1397,792713258406576263),(1398,468427692124086289),(1399,468427692862636064),(1400,824254400864469142),(1401,103365905580194),(1403,1008926177124515936),(1404,468430992672677956),(1408,53332622385169),(1409,8191282194922742087814),(1411,127556503502957),(1412,563003285440069692),(1418,1035946675645104262),(1422,2089136),(1423,12752126125),(1426,127008693829785),(1428,15839584420),(1429,84122707042437),(1431,2097314),(1436,10939777126),(1441,4058752127205888040982),(1442,16980345020),(1443,981897982155882520),(1446,112711754195080),(1447,468418346275381273),(1448,572013781216305199),(1449,104465886920857),(1450,200118431744061),(1452,140754468946140),(1453,1134991228871409788),(1455,67074706038837),(1459,563017029805056045),(1460,1153045214564941969),(1461,69823214498964601050357894),(1465,563000534513369133),(1468,21104029996757394931255398484823957557),(1471,122059885166775),(1472,7748474768760792842387),(1474,17181941980),(1480,436871705521192977),(1481,118761350357142),(1483,972894631594926228),(1485,8560050449808729710601),(1486,1648378493358686257),(1487,122060287893639),(1488,139103792021668),(1490,17181941973),(1494,69827377356839),(1501,463901001746030614),(1502,2040040),(1504,382835108136353817),(1505,116561924366501),(1507,1139538264174731440),(1509,16980435156),(1511,100615582711941),(1514,1071984270166999175),(1517,463904850171043881),(1519,2576170584953281332432423753203756),(1520,9445579739234783174766),(1521,68726725271643),(1523,116561924366485),(1524,999908531435126919),(1529,468400752277356569),(1532,68726724976693),(1533,69827377856572),(1535,887255859863134233),(1536,69826370822199),(1539,144296838723706290810587421937615168020501),(1541,140754468454576),(1542,9445588746429071245332),(1547,563000534983155748),(1548,262474118076930293647676858374),(1551,855780694613246044),(1553,127556503625892),(1557,1008890439170834528),(1559,105015642783906),(1561,554003234286264358),(1562,4575269945379467411500),(1563,32038674249289998237212676),(1564,468430992672546863),(1567,116561924366473),(1572,15089819494548301324294),(1575,1315084628981489668),(1577,562979093835259945),(1578,58829375463477),(1581,563003285440184340),(1582,1116976830361927800),(1583,1044962122311000230),(1584,17593863929873),(1586,70126220757663846895992982),(1587,3837283092687386517525),(1591,11811676221),(1596,15570641059),(1599,4575269945379467411493),(1600,4575269946479180365861),(1601,468427692258238472),(1605,837764099563708551),(1610,88254721026087579625398276),(1611,633901773380113490954388111522),(1613,122060489080982),(1616,8191178622027722571918),(1618,1040432130780577942),(1619,118759537975432),(1620,1010196854899879905402200621122),(1625,103364026327180),(1627,124807321936022),(1630,1035927977974374454),(1632,2072789),(1633,262471096758649569834780794900),(1634,12282257558),(1636,990909028627521669),(1637,999912929481638033),(1643,32989308690452),(1645,119861063303365),(1650,571987392802971689),(1652,9445804952207943655600),(1654,1116971880478351369),(1659,12282282137),(1661,17046528094),(1663,11953958580309893677126),(1664,1315075283132653589),(1665,15089733919008555704326),(1666,1144040757646008425),(1667,1035911485299957784),(1671,122060287819955),(1675,127558852591779),(1677,15839592611),(1678,495453140528062471),(1680,50583239294995),(1681,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612479 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c0db89a1062d 0x171459440ff81fe 0x19cc4ef8565115e 0x3fc3b480a30916) (w 0xe0c0db8a830712 0xc3c17c878e81ff 0x15d405189150e66 0x6dc0dc80ff0afe)) (q (w 0x2e6c1dd40ff8706 0xe7400f84b3006e 0xe2c1c4856715da 0x1d141c181b71506) (w 0x15ec63c423b81fe 0x14ec01b430f8146 0xe0c54181b70ae6 0x31e401b43178ad6))) (q (q (w 0x1ebc2bb87410ae2 0xc5e2b58383062e 0xe6c193c57d12a5 0x5e61c1857d02f2) (w 0xcb64968319014d 0x16640eb83f715cd 0xcd219cc3830f66 0x118418c80e300ba)) (q (w 0x189c26183359612 0x1d141c5872b0672 0x31c134433981fe 0x25ac16783cb10e2) (w 0x23a45fd84c5097a 0x2ca430784170b2a 0x26c05186071672 0x15d411d42cf8ed2)))) (q (q (q (w 0x8ee0bc880f062e 0x3ac29f8a2f0d09 0xf2c38082e701ca 0x2fec26284bd0632) (w 0x38c30783b911d2 0xdae18c83f4869f 0x14fc28c8a6902a9 0xf2c38082690d0a)) (q (w 0x18c457c84c5097a 0x3ac1b5862d0bca 0x1edc576801f01ca 0x8ec3a08595069e) (w 0x1d1418b8339059e 0xe2c54181b901fe 0xb941c1872506f2 0x2a0c1c180e30372))) (q (q (w 0x6e454182e4869f 0x2d9c54642e58706 0x1cc41e584bd0c22 0xb9407280eb0d0a) (w 0x2d3c1cf83a30856 0x346c2bf80370966 0xb3c11d8741069e 0xe2c1bc872501c6)) (q (w 0x3fc3a283391506 0xc5c1c18179101e 0x15fc5a7803682f3 0x16540c58d1b07ce) (w 0xdac18d873911d2 0xde4392895d063a 0xc5c1c18aed003e 0x62e07f87450716))))) (q (q (q (q (w 0x8ee5a785191509 0x1940ab8519077d 0xdc2bf82af043a 0x6dc541818b0476) (w 0xc5c1c18aed003e 0x62e07f87450716 0xce40c5811505c9 0xedc37b899a8317)) (q (w 0x12f44b58701077e 0x105c2ca88e9098a 0x2ce459480370c1e 0x62c04d80a3061e) (w 0xe2c1bc872502f2 0x1d141c183171506 0x33043d940ff81fe 0x3fe1c1833901fe))) (q (q (w 0x95c0bcc7330cb2 0xb34285418b8e66 0x95e1da851e8477 0xad4440858f10b1) (w 0x3bc08d81430e76 0x11f40c5872b0e4a 0x125c0bc8387070a 0x1804288818b028e)) (q (w 0x94c3878a92855f 0x1ccc335821f0c1a 0x186439c823702f2 0x16642a389c703b6) (w 0x1ccc07f8389059a 0xf3c1ed82af168e 0x1c8210fc17907aa 0x24543a242378262)))) (q (q (q (w 0x1e5a10fc733043e 0x3fc1c4821f0476 0xf541e7873307b6 0x6c0bc421f82f2) (w 0x8ee08a87d882f3 0x2e7a157c62310ed 0x104c25542cd8a1a 0x43e280810e859f)) (q (w 0xa3209cc1390b21 0xf3412d41138226 0xa3621c890884b7 0x2962172ccc515e1) (w 0x3fc4e0430f8b0a 0xce62c388c2862f 0x11ba1a7c5851215 0xf7c26e436b8922))) (q (q (w 0x6ce13681b28707 0x58a136c35d0731 0x3b401341638986 0x3b6004887c804f) (w 0xda1aec0ef0e7d 0x72401b42a18542 0xa5e14b80368393 0xda155c2ab006d)) (q (w 0x15fc01b42ad855a 0xe6e2bc80368733 0xda044c089006d 0x21401b4087810e) (w 0x1fe03f8036810b 0xda10ac215006d 0x7d401b41f383e6 0x7de0fb803683eb)))))) (q (q (q (q (q (w 0xda0fec1fd006d 0x73401b41fb83f6 0x74e0e98036839b 0xda10bc217006d) (w 0x86c01b41f983f2 0x86610c80368437 0xda110c221006d 0x82c1034037843a)) (q (w 0x8261058208840f 0x2320edc20b03b5 0x82c047408d8416 0x5fe0eb817e811f) (w 0x5fa0ebc21f1315 0x5e41e7818b0cd6 0x43a0bfc21f0e66 0x40a0c5c4ef02ca))) (q (q (w 0x1a344438153037a 0x1d0c08d852900f6 0x62c1c1847f1a1e 0xde439287950e72) (w 0xf541ed83cf070a 0x1cea081c74102fe 0xe1c1c281030dd2 0x12e447487388207)) (q (w 0x82e2ce852d06be 0x1ce40b28ce50601 0x1c9438a823715ee 0xe1c1c2817f06f2) (w 0x8761ea83db079e 0x203c10e897d092d 0x82a10fc73b0e56 0x6f42a385950ba2)))) (q (q (q (w 0x125c34685010ce6 0x1cec10f80150e86 0xe6408180ff0712 0x15ac0bf85750e82) (w 0x1ce2081c57d0e56 0x40c5bf850f0316 0xe1c1c283790e4a 0x40e395817f079e)) (q (w 0x193c241811908d5 0x27f4182894c8233 0xc7441a8bfa8417 0x26cc13b820b043f) (w 0x143c277873910a6 0xe141bc872516fe 0x2bdc0bf82eb070e 0x1d0c03d86710232))) (q (q (w 0xf3c1c380ff0ca2 0xe642b583d507b6 0x82e08185750e82 0x1f9a1c1c50f1559) (w 0x1ce44f28743090e 0x23e4629811b0706 0xe1407f83790e4a 0xad40f2817f070e)) (q (w 0x82c39d81030707 0xf361cc85750e82 0xc5c23584830e89 0xd7c39c88e90972) (w 0x151c2ca85cf0b3a 0xc543a1868d037a 0x40c105873b079a 0xe241cc85750e82))))) (q (q (q (q (w 0x40e1c3817f01fe 0x3fc1c488eb0d19 0x76c25c89768417 0x15142ca825d0c56) (w 0x125c39c83130c1e 0x2dfc23e85010a1e 0x1d0c105873b0286 0xe1c1c280ff0712)) (q (w 0x180408183d507b6 0x62c395420b82fe 0xde4392865116fe 0x8dc39c83cf02fe) (w 0x320c5c387070a 0x62c39d8601043a 0xe0c18a400d8a96 0x62c39d800d0e56))) (q (q (w 0x3607f854b0416 0x16a414288a3040d 0x23c42b385630e72 0xe1c1c2817f0712) (w 0x343a0418b8206 0x7442a2400d8316 0xc6410087388317 0x165460b820191d2)) (q (w 0x15142a081bd039a 0xe2407f818b02fe 0xc64579420b855a 0x6f40e68c17043b) (w 0x18c211bc2ad02fe 0x15242ca859d0402 0x62c26182ad046e 0x8060bf838901fe)))) (q (q (q (w 0xb6439d82b3045d 0x12e423880e31102 0x9741c3886f0416 0x3fc0c58545037a) (w 0xe24100872b0626 0x80608183db07aa 0x1cac07788eb1101 0x2dfc3a181190e76)) (q (w 0x8043a2810f0e2a 0x3fc1c4800d0316 0xf541e78387070a 0x2ef4407400d8206) (w 0x76a006c103001a 0x40e2a0854504ba 0x191a08cc2ad0441 0x15120c5c5ad1872))) (q (q (w 0x6d400642018732 0x305c46982dc8417 0x874318817e845f 0xab408484710972) (w 0x6d40e68595070e 0x3fc1cc82010a82 0x15d4051421d8712 0xe2407f800d0206)) (q (w 0x258a10ec21d028e 0x18c431684b90bd2 0x8bc0de85470b2a 0x87610e8014845f) (w 0x2ce42ba8b0711d1 0x340da809b0146 0x5fc0a380ff0986 0x14ba04dc21d0e56))))))) (q (q (q (q (q (q (w 0x15242b2859b0b8a 0x28c2ba83690ce6 0x3424581b5036e 0xe2407f809b0e8a) (w 0x19841b8409b828e 0x14a45ed87390682 0xde4407856f032a 0x3404d87430e4a)) (q (w 0x15f408140a38632 0xb5c15a8194843b 0x3fc006821d0146 0x26c3a180ef0712) (w 0x8de40f85488147 0x342ba81b51672 0x9763a080ff02fe 0x6545bc840708cd))) (q (q (w 0x16542d488e91366 0x345c2a48565073a 0x9740da81b71672 0x15dc407800d0aea) (w 0x1c941bc80a30e82 0x26c3a1838901fe 0x2da404540a382fe 0x1d1401b867305c6)) (q (w 0x24a425c84c3055a 0x16542cd81b701de 0x3fc00681b50a92 0x26c3a180a30732) (w 0x2044a9408b82fe 0x3fc10e808b0e56 0x224c3a040818712 0xc6c1698575041e)))) (q (q (q (w 0x3941178103063a 0x1c941bc807b150a 0x1bc223838901fe 0x5fc045872b0ae6) (w 0x26c3a18081101e 0x1bc105820080df 0x8ba037c38901fe 0x151c2e78add0632)) (q (w 0x3fc00681b50a8a 0x22c39584470712 0x1bc0d2801f02fe 0x267a037c09b0e86) (w 0x22cc17f836d03e6 0x206175814306a6 0x19cc051c5010845 0x1bc3a281958906))) (q (q (w 0x2162037c08b0e56 0x6d42a2408b8f4e 0xe2407f800d0afa 0x1bc17041b7901e) (w 0x26fc0dc81b5110e 0x221c56e41b580de 0x82c2a341b980de 0xfd439c88e90b2a)) (q (w 0x3fc0d2801f110e 0x1d140bf83170712 0x26c3a1806f036a 0x1ce44e888e8843b) (w 0xe2407f820b0cc2 0x6d43a2806f062e 0x10bc00f40ff82fe 0x87429080ff0372))))) (q (q (q (q (w 0x6d43a2817f062e 0x26643b3401f80de 0x7e410287fc81ff 0xa840e6803682ff) (w 0x17c02b803798ca 0x5fc3b380ff0ae6 0x1ecc01b405f8f66 0x16f400f40378286)) (q (w 0x167459440ff8062 0x50c07f8c6502ff 0x1ecc3b38573006e 0x6d61558080806f) (w 0xda0dcc11f0b1d 0x1a0201bc1fb00be 0x68202fc79f1a42 0xa5c12041a1813e))) (q (q (w 0x223400f42058542 0x82e0438063042a 0x8562cd83930a91 0x23a01ac03503b5) (w 0x7443f0402f805e 0x329c331801e83b7 0x8be25e855e843b 0xadc46f8d0105ad)) (q (w 0x97635986c30636 0x270c09980f9003d 0x4fa099c13713fe 0x1340a9413f83f2) (w 0x5cc5c04047808e 0x14dc0e98954809b 0x143466541738736 0x11fc4fb81a2850b)))) (q (q (q (w 0xb8e20f8ce885c3 0x239a18aca73105d 0xa0410443178b56 0xb1c09e85bd05f6) (w 0xbf425b82208503 0x322c0db42fd85fe 0x67c0d1816d02de 0x7ec1cd822086bf)) (q (w 0xb4015888086e3 0xde618d8cd68057 0x3721c1c07f15d5 0xb7c18940dd85fa) (w 0x220c281857506d2 0xcc42cc8a730a6e 0xbf62088a8a85bf 0x5e21c2c2ad1169))) (q (q (w 0x2b220bcc011002e 0x7241114387871e 0x7260fa80550482 0x7d666d84e714f9) (w 0x220a1c4c6eb0431 0xe4e2cc8c970a06 0xe4a1e6c07514e5 0x317a1c9c29d0aea)) (q (w 0x18d20fbc39b03ee 0x2f1c5e143cf8662 0x17cc10285411742 0x5e44418b590622) (w 0x5e61cc85990c4e 0x220c4c3831917fd 0x1ba102c76f01de 0xc46009801d0032)))))) (q (q (q (q (q (w 0x7a0e4c1c90435 0x4e00e80190026 0x120c05140198866 0x28e08b8a5e803b) (w 0x26ec4de80670025 0x45e29b81f680cf 0x18820bfc1cd02fd 0x150a08bc2ad022e)) (q (w 0x1ba1eac5a7039a 0x9a21edc063010e 0x1ac21eec0e908b2 0xcd20dccc950372) (w 0x8f219ac4c30716 0x21c00f423d893a 0xc8c14b81c90446 0x42c1cc81071356))) (q (q (w 0x14c4230408783a2 0x20e2083c921060e 0x284009410b87e6 0x8ee11d82e88393) (w 0x146a191c1dd0435 0xf7e3b8842914d6 0xad417580d30371 0x1ba0dcc91910b2)) (q (w 0x5f41c1829b010a 0xaac1b689250302 0x34c13c81508303 0x17ec053427985d6) (w 0x29e2a485430716 0x6c0088017003d 0x1fdc1cb81068023 0x6e155836c802f)))) (q (q (q (w 0x22041bc831d186d 0x3bc18341079246 0x1fc0a0884687cb 0x25ba1d5c3ab03fa) (w 0x7740fe88f910ce 0x5160f3814487df 0x25ca1fdc60b0ee5 0x1b1a208c31b0c26)) (q (w 0x89c691867b0ac2 0x130c02d83068827 0x4444f782e680b7 0x106e036820e8223) (w 0x1ba20ec2c1117d 0x25c59588a913e6 0x1ac424f441f802a 0x52e3ef811f0296))) (q (q (w 0x1b9210ec9c30439 0x108e17b82f50576 0x10c64348a230135 0x1dba104c0590411) (w 0x445434433802a 0x2c242ae86308877 0x1ec07644518986 0x10e69189410086)) (q (w 0x23e402185730421 0x10446918c5306aa 0xbac0698941056a 0x10e31384c31226) (w 0x19fc35c83250165 0x17a430987290e62 0x244c31784511256 0xc7a059c6270986))))) (q (q (q (q (w 0x8340e386b50db6 0x189c261891313b6 0x1182059c0b3060a 0xbd2076c2390fe6) (w 0x2ca0e3c2bd018a 0x2ce26180ed0086 0xed403c81a70a41 0x1b9c356805f0473)) (q (w 0x83410981e30692 0x34c5848631049e 0x8a426180ed05d6 0x1ab411c405f844a) (w 0xd242c186e701ce 0x84c183885503c6 0x17c1258251041a 0x130c07682eb01a6))) (q (q (w 0x10c05982250452 0x131c18740438ae6 0xd5202fc62f0c5a 0x34c46284111a46) (w 0x189c261891305d6 0x39e04a81288167 0x314a076c06d06f5 0x9443154213856a)) (q (w 0x9ac37242258c5e 0x244c4a084110166 0x8e62618a650c4e 0x612127c9cf0d8d) (w 0x4447a41938326 0x9ae269801284a3 0x2140c3816d00dd 0x2d34273809700fe)))) (q (q (q (w 0x694630406f8556 0xbd629f83ba857b 0x23e2182c4490a41 0xd3c5fc431f919a) (w 0x257c5bf43258452 0x26e086809a8693 0x4a086ccdb14f9 0x2d9c1a741f583ea)) (q (w 0x236c426435591d2 0x3e408287388893 0xef41ce833a88a3 0x1bf219dc06507b6) (w 0x2b3435a853f189e 0xed40074027804e 0x4fa007c51f0852 0x153c0f643b586a6))) (q (q (w 0x11be53d838483db 0x150441d853314d5 0xe2c2cf839901b6 0x236c2018aef0026) (w 0x126c261884d10ea 0x225421d88450a42 0x28424c801281b7 0xaac5a680bf00c2)) (q (w 0x10a428987650112 0x211406d8427085e 0x11bc42640618876 0x28446d801281b7) (w 0x2241558b4d017e 0x10a40b18765109a 0x147c28e8427085e 0x2114412878300c2)))))))) (q (q (q (q (q (q (q (w 0x7c2030c0090876 0x30043ea81ad03da 0x238411586170e92 0x2204491824b0642) (w 0xe120f6c009056a 0x2043fb43858cd6 0x7b4237c2ad070a 0x1afc36e83dd08e3)) (q (w 0x2b3456583cb0d2a 0x13cc44a8a1b0012 0x210223bc5210986 0x14842618477070a) (w 0x11f609b815a88ef 0x1afc34a84f308e1 0x2456586dd159a 0x2422e85e706aa))) (q (q (w 0xf5c581447189e6 0xf6c098825f02da 0x11c407189650112 0x2b3405d8041070a) (w 0x225450d80090a22 0x11dc28984f309de 0x11c61c2891287af 0xf5e23b851307ae)) (q (w 0x14841ee84c303d9 0x225450d80090796 0x1e043358c0a83db 0x144c161834106ce) (w 0xab4040876f03da 0x2b2c34a86bf0dba 0x13cc1eb877b159a 0x7b603088950012)))) (q (q (q (w 0xf5e4408c7f1245 0x164617838914dd 0x60c006801b06ee 0x2d6c0ad80e301f2) (w 0x194c05f8093012a 0xab41c287630112 0x147c21380598022 0x11de4ce87808713)) (q (w 0x10a425c81630712 0x33ec28f851d085e 0x58e004843b03da 0xfa20e4c1c9017d) (w 0x221443280c90636 0xf2c11a88e10d46 0x1fac4dc860f111e 0xab41c280811046))) (q (q (w 0x207400484f309e2 0x6c0c1815a8193 0x208c42983410262 0x22415580c1070a) (w 0x147c213842f0eae 0x1840b187750192 0x4c4c084488037 0x95a030c4030852)) (q (w 0xdfc25d845f10ea 0xaac5a680611986 0x89c21d88450eca 0x1c4032889501de) (w 0x8b2030c06b00ee 0xe740138665008a 0x89c277847f1182 0x1c4427811b112a))))) (q (q (q (q (w 0x3a013c0ef02ae 0x1ac030802719f6 0x3bc44a815700e2 0xaac05f400f8876) (w 0x19447980a1086a 0x236c1f087090026 0x1fec40e88230996 0xa645198278804f)) (q (w 0xab404087eb0516 0x1fec40e89b9159a 0x186007843b104a 0x1faa05fcb4d0391) (w 0x38c466844f0272 0x55c0aa8951003e 0x2fc032807f010a 0x10ac3ab8acd0556))) (q (q (w 0x236c2908427085e 0x13c40308823004e 0x20943fd881d09e6 0x18040a38497001e) (w 0x9e21d801b0a22 0x208a030c66b0ea9 0x6443f58061045e 0x1d5c25c82ab0102)) (q (w 0x2c0428e84270852 0x20743fd80270a3e 0x51c24b800f104a 0x144421d86010036) (w 0x183c1aa400f8022 0x114200dc4f109e6 0x9e19d847d076a 0x326071826108a1)))) (q (q (q (w 0x67c0b683db12ca 0x9c3fc82c30682 0x1e0c27788450262 0x211406440278876) (w 0x6f407188fe8193 0xe64032822312ca 0xab4013840b077a 0x10ec3c185150a2e)) (q (w 0x2fc21a8012804f 0x30d209cc2ab169a 0x24c3c441638606 0x324044865302b6) (w 0x109c21784290eca 0x9c06d84c30a36 0x7a013c43b0f06 0xbec16383db179e))) (q (q (w 0x1040064183827e 0x38c07c8105127e 0x5b41ed400d8022 0x6464b28189020b) (w 0xc820e4c3530305 0xf7449188810496 0x9cc32541ed8dbe 0x95e1eb822f868a)) (q (w 0x23e217dc4c308dd 0xe8451d800b0d2e 0x3c422c83b7073e 0x189411783d701d2) (w 0x33ec17d883f03da 0x10ec28c85150986 0x3c600780270012 0x4c4032880107b5)))))) (q (q (q (q (q (w 0xbee277851712ca 0x10bc15687b100b1 0x3417d851b084e 0xbee01384af045a) (w 0x4c44b28105033d 0x3427782c30682 0x115c438400d895e 0x141348d1d071a)) (q (w 0x1bec2564105856a 0x6c1b38301071a 0x162134c345095e 0xb0c0d386ad06ce) (w 0x3428d8427085e 0x11c417d8027095e 0xb92006c00f01e2 0xdb415082970286))) (q (q (w 0x4a02cc76f06a6 0x100c0c481710782 0x7b41eb862501c6 0xcdc02c883f045e) (w 0x146428a84c30f02 0x3c63bd80090972 0xc6419b88b70f01 0xdcc335878083db)) (q (w 0x145c161834104d2 0x9a6257877b0012 0x1a7c364816700a1 0x10bc21581a70d4e) (w 0xab4134851b107e 0x348c25781ed00b2 0x9c006877b01e2 0x722006c009001e)))) (q (q (q (w 0x38c0c84027826e 0x19e2028c3d7066e 0x63c34984610056 0xad400481ad0faa) (w 0x6d43fc40599a46 0x217c42b40f18eca 0x1d7412583fe82cf 0x8120c8c4af1242)) (q (w 0xab404087f714de 0x340a384b90986 0x10ec11680f10322 0x89c077800f034a) (w 0xe3c0dc40f1801a 0x130c2c7814d077e 0x246442c82b50a32 0x348c1c384608323))) (q (q (w 0x33ec0c841b5844e 0x35412581b50a2a 0x10ec07888591232 0x3600680ef001e) (w 0x1454261883f04ad 0x2074028882281e3 0xe6c1f7811880a3 0x25241de881b00ca)) (q (w 0x157c16d888f1366 0x8bc02884c5097a 0x12e428c8515107e 0x10ec41287fb103a) (w 0x6461c2882280a3 0xe6457981cd0445 0xd2c1df82ad00ca 0x223c11a8319110a))))) (q (q (q (q (w 0x64430788b70ac2 0x1fec40e851709e2 0x1b220c8c011095e 0x22409c86a70932) (w 0x10bc2158757034e 0x14425781910a36 0x3c3ba80270fd6 0x3441287fb103a)) (q (w 0xcdc3f240518876 0x64640e882307ae 0x64446d807f0271 0xaac04087eb1046) (w 0x233403585b280ff 0x103435e802b077a 0x157c36186c7082e 0x12f444789b30f72))) (q (q (w 0x20fc117807f0c1e 0x207425c85190a2a 0xad421d88250ff6 0x1d5c15580810fd6) (w 0x4450c407f834a 0x1c40a781068323 0x8d4442834b077e 0x208c3078561111e)) (q (w 0x207428b84f10322 0xaac04087eb0ff6 0x1fc25781a50eae 0x208a0a7c43b104a) (w 0x1fc0a781910f62 0x1440d287570556 0x3c21d800d104a 0x3e0f9832a801b)))) (q (q (q (w 0x734094805d0a91 0x267c57980518b3a 0xab403fc53703ee 0x442b58cbd029f) (w 0x86a013c00d004e 0x7ec1b880ff81fe 0xd4c683813f055a 0x342b580270ede)) (q (w 0xf540fb8ab4804f 0x1fdc29b85030b32 0x6e6008856b197a 0x15ac0dc8627002d) (w 0x5e01380ef001a 0xab408c823f01fd 0xab404040278a6e 0xe4a00bc01701ff))) (q (q (w 0x46600887f714de 0x267c1b6834100b1 0xab429b84c303ee 0x4421d8d0501b6) (w 0x6e60b7834c81b7 0x130c45b8c6f00b1 0x16615683850ece 0x44156856b00fd)) (q (w 0x5c00680db00b2 0x29cc4db81b480b3 0x6f40778d0501aa 0x216415a89330496) (w 0x20fc11a8c3480ff 0x145426185e719f6 0xac14c846108be 0xad4499824b01de))))))) (q (q (q (q (q (q (w 0x15b402240db90b2 0x1fc06d82eb01a6 0x5c006843b00b2 0x440a7881a802f) (w 0x342b580170ada 0x5e07d8c34801b 0x14340be894b0025 0xd8404f865d0336)) (q (w 0x236c0a1832b067e 0x143465040598022 0x50c21a80a108e6 0x28744c8407f8022) (w 0x146c1ce84ef0902 0x4dc03c842f1906 0x1ce206dc43b0ff2 0xf7c06440fb8502))) (q (q (w 0x2cac07d812d01c6 0x4dc41d80db0eca 0x326261843b0ff2 0x56c2de8065155d) (w 0x8fc0de84510e72 0x15d42ce87130a92 0xcd40648ca50a6e 0x4dc4c1880514f6)) (q (w 0x10ec00687f90a22 0x15d458a40c98022 0x98c0de843f0a92 0xcd41f2827b18b6) (w 0x21342cd80970872 0x1fc06c80610026 0x28740a187651536 0x1e0c24b80ef1722)))) (q (q (q (w 0x10ec30087f90192 0x2d2064c00d0a22 0x2d600887f714de 0xc041b285eb0315) (w 0x183c26181650036 0x1ffc11687ef016a 0xcd42ca8a4e816b 0x46431384c311d2)) (q (w 0x3240068511016a 0x96401a8288816b 0x18e40c685f300ba 0xedc07683bc806b) (w 0x36e1bd8ac080bb 0x2ba4076c43d141d 0x4c27580970872 0x1d6c03f805911b6))) (q (q (w 0x1d8a07dc0111072 0xc8208cc011100a 0x17942f0414f837e 0x5f61dc85ab073e) (w 0x72603681e7041d 0xae4067830905ad 0x11541d186850246 0x1e44f083bd071e)) (q (w 0xf7434d86a30976 0xd4c58f865c819f 0x144c06781190562 0x51c116862509de) (w 0x33a0f3c0110986 0x5141fd40cf885e 0x8ac42f8295102e 0x25c07641ed8452))))) (q (q (q (q (w 0x16446d8013006a 0xd6008859900fe 0xb1c1b580830535 0xac41a988e506da) (w 0x69c28f8427006a 0x1abc0f380cf0232 0x1ffc25c84c30c4a 0x2d409b8147045a)) (q (w 0x4400680c902fa 0xe8c06d8480806b 0x6cc14a4059873a 0x2ec0a281c9048a) (w 0x2b2c566842f0daa 0x13c402c828300ba 0x166691817d09de 0x7b41d18901068d))) (q (q (w 0x1b8436980bb114a 0x1a9435586a90d92 0x10bc21581a70d4e 0xd402c851b0a3a) (w 0x8b400687ff02fa 0x2d409b81470192 0x2b40df8090806b 0xe940278049041e)) (q (w 0x1c5a024c079077a 0x1c7c07d4059933e 0x12b41c780490123 0x1a2426185130a2a) (w 0x130436486f50c4a 0x126008822d0976 0x2b616b814f05b1 0x83c10881bf14a1)))) (q (q (q (w 0x1b41dd804f13c2 0x185c0568459000a 0x1cf402483c70bd2 0x189437f86df0dae) (w 0x130425d84c3045a 0x1260088804800b 0x2540eb80f90319 0x329411f83331656)) (q (w 0x12441c85370aea 0x5aa067c011026e 0x1a4434e86750246 0x17a430b80ad0db2) (w 0x115420683a10c8a 0x27841de838f08b2 0x10a4067811900f2 0x130c25d800509e6))) (q (q (w 0x32400687ff0972 0x1601a8147016a 0xb441488bdf10e1 0x69c1078211037e) (w 0xdec1d886a5009e 0xd9422d845d0d8a 0x1741ce8481087e 0x13c427784af0a42)) (q (w 0x10ac00d8090809f 0x8b43ff804f085e 0x2d409b81470192 0x340028d23006a) (w 0xccc32a401b8022 0x4640248839194a 0x6c0b2851b085e 0x1ffc09b8035000a)))))) (q (q (q (q (q (w 0x2d4064822d001a 0xf4c41540058022 0x2b416b86df18fe 0xe3c4c282b90dfa) (w 0x24745a78167008e 0x263454285190a2a 0x130423b80ef00f6 0x6e11684b90986)) (q (w 0x1e043a3835300c1 0x174077842f006b 0x10fc1ce845d0b26 0x13c40a1847b08fe) (w 0x11e2578d2309de 0x12c2f38aa518fd 0x59c22e875d127e 0x3bc03d898d1242))) (q (q (w 0x59428d842f006a 0x125c00d84af008e 0x180406480b5000a 0x8b400687ff0a22) (w 0x6b41bf8870800b 0x185c1a18a7f17b6 0x250415a83d701e2 0x339426084bb0986)) (q (w 0x213453d8b848037 0x1a140f1841a806b 0x12ec4708625037e 0x182c35440478982) (w 0x2bbc1df81a700da 0x11644f080470852 0x6c07780e9031e 0x2674420401b9282)))) (q (q (q (w 0x12e426180350036 0x1400687ff0876 0x4450c884c8037 0x8e402180b2806b) (w 0x250421d80350426 0x24fc0f18748806b 0xf2a021c92307ae 0x13c43218641020a)) (q (w 0x32a023c4af0a36 0x5942c984130832 0xdd2025c8b7111e 0xe34023404f8022) (w 0x2fa023c9e1085e 0x1760b8816d0106 0x267c0c280b1017d 0x66c0cf809f0a0e))) (q (q (w 0x44158813100ba 0x4c2778c9a80bb 0x109c21a84390a36 0x1ea43b1813100ba) (w 0x63c1a08047009e 0x12bc691804301c6 0x2504025803519ca 0x10e01a8ce51a46)) (q (w 0xa7419b866b1479 0x162c2c389130c8e 0x1ffc00d80350086 0x160088005001a) (w 0x94c009816f0841 0x4419b88db0782 0xb5c64082d88037 0x189c4368ae6806b))))) (q (q (q (q (w 0x10a416d8cfe8087 0x1df436588850de2 0xb2c218404786f2 0x13bc3ab877504be) (w 0x844322807900f6 0x9bc5258277133e 0x20741a0804704ce 0x1dd2023c0110c1e)) (q (w 0x2a1440d826700b2 0x2a6428a8949110a 0xde402388531402 0x12e43f5881d0efa) (w 0x4425e84c50c1e 0x1bc41c88416808f 0x237c39781c1069e 0x183c1148bf9142e))) (q (q (w 0xbe2025c4bd098a 0x924027c2b303ba 0xb4c316405998a6 0x9bc525820d069e) (w 0x1ffc02c894d0b5e 0x183c3f5881d001a 0x17621d8005104a 0x2e7425687f30721)) (q (w 0x1cf437786f71292 0x144c5658acd00b2 0x1744298a011532 0x131425e80470096) (w 0x1ffc02188230c1e 0x10ec412881d001a 0x10e25c80050fd6 0x4a023ca690249)))) (q (q (q (w 0x176c2f985bb1172 0x25843b040598bc6 0x18612d879680bb 0x1b6508810908d9) (w 0x182041c4470efe 0x4243bc406186d2 0x15d42cc82a48123 0xd2432e40ad8a6e)) (q (w 0x2c6008844d0a0e 0x162059c6690039 0xb6202ccb590b32 0x2d60f282b513ba) (w 0xbfc4f682090345 0x1dd2065c1430193 0xc7444240cf913e 0x340c06dc92306f2))) (q (q (w 0x3b618e89d881d3 0x1e92078c9b71049 0x120207dc39f0746 0xd5c1b9410585fa) (w 0x1760d2805c8233 0xe4202cc61b00b1 0x12440cf4123805a 0x4409d816d12b2)) (q (w 0x24d40b9801e8277 0x2d44074414f888e 0xf2c0a788370516 0x4ec3fa883d101a) (w 0x13bc28a84f30102 0x208425e84c50972 0x3a41e540818986 0x183c1458b510772))))))))) (q (q (q (q (q (q (q (q (w 0x141c524835e81d3 0x5fc030817310de 0x4459741678022 0x214c1a0818082d7) (w 0x10020c0c0110276 0x28b429c859b0872 0x3a40d287610302 0x203441e8167106e)) (q (w 0x24c042829a81d3 0x61a0b3c0111992 0x4040b6895906d6 0x3fc3fa41818022) (w 0x20b441080e9030f 0x12e415680811092 0x212426184bd098a 0x340c0ab4081905a))) (q (q (w 0x243400f807b0082 0x4ec41e880d0796 0x12e4277851509e6 0x130c41084bd098a) (w 0x27e41a181ba81d3 0x2d443248213016a 0x24d205ac2b50c1e 0x63622380610a0e)) (q (w 0x14a0cdcbe916fd 0x14e0088439012e 0x28b4029805d0ec1 0x2d43fa83530336) (w 0x20f4020818d106e 0x24345248447101a 0x4ec29c8a7c80bb 0x243402e81b70202)))) (q (q (q (w 0x130c410808101d2 0x20b43bf876d1092 0x208202ec17b0972 0x1db442484c3121a) (w 0x20625c817b105a 0x19dc52485cb003d 0xb6205ac50f06b6 0x3a61c8812301d6)) (q (w 0x17442580810169 0x1db442484c31042 0x33b202ec17b105a 0x1202040c065051a) (w 0x5aa05ac19d13ee 0x17602e81018ce6 0x1b2091c76d1091 0x48c2618821088e))) (q (q (w 0x1740a384b9105a 0x122c339806680db 0x1b602e806d00cf 0x1b2091c0111649) (w 0x27c202ec05d13c6 0x68c5248093010a 0x7a036c2ab0142 0x59c0b5ca490302)) (q (w 0xbfc007836e833f 0x3e008814306a6 0x68e27384d50025 0x1b2c28e89b91595) (w 0x6ee491831b063a 0x11fc04281971419 0x1d844378a2d156e 0x33b40ab41d78022))))) (q (q (q (q (w 0x135404e819e83cf 0x28b4036801315c6 0x139c029819e80db 0x1524231819e83db) (w 0x11fc1cc859d039a 0x257c04a811b0706 0x28b4036886f02a2 0x4415681e703da)) (q (w 0x4c26a819e83e7 0x25454f8383033f 0x1d840f6806d10de 0x4415681f3034a) (w 0x206040815683e7 0x20dc5a8880d0375 0x2a1c425883d00ba 0xab41b641bb8022))) (q (q (w 0x148c10b82648413 0x75c14684390b46 0x21bc4af8095153e 0x6943b0820906ae) (w 0xab40f984970376 0x1dfc41689230632 0x6ee00881911092 0x302036c1ed00d9)) (q (w 0x259c049808511aa 0x125c0408011145a 0x1dfc41681e7055a 0x67a040c1bb00ba) (w 0xeac040819f83da 0x6ec3bf81e71542 0xdcc2e985488103 0x3045f38039032e)))) (q (q (q (w 0x24c04281850172 0x4c4b38171039e 0x67c1cd82ad145a 0xe60088aa10756) (w 0x2144b3819906d9 0x10e41468097017a 0xeac0cf84970072 0x2040d287611542)) (q (w 0x20b44918319055a 0xe600881bb0efe 0x20618d831d0d8d 0x1474290842b1599) (w 0x20f402e828b0cf6 0x2a1c4258085901a 0x2a7c3cb40938022 0x12444378465012a))) (q (q (w 0x6943b081ed00da 0x3ac07288210126 0x1dfc01c80e301de 0x61c00882ad105a) (w 0x28b427380528073 0xd4c05281b70336 0x111c225807f0286 0x248c049c7f500db)) (q (w 0x21bc0de80e68173 0x1fd415a836d05b2 0x165403680110562 0x212c307805d0c56) (w 0x4405c8319150e 0x212454281a50ec2 0x1dfc41680391982 0x29426a816a8173)))))) (q (q (q (q (q (w 0x20dc5508061031a 0x394075808480c3 0x2160088a871096 0x1d82060c05d0a41) (w 0x1fd4060842f00da 0x2694108406d810a 0x1d845dd8060810b 0x6940a487610126)) (q (w 0x1dfc05c882d00da 0xcdc56e40618072 0xe341a7406d8cd6 0x1174230862b0882) (w 0x5bc09482408127 0xbc04781850062 0x25c2cd8263053e 0x44158828d0872))) (q (q (w 0xc606c8012805f 0xdb44378095153e 0xc644c6811b005e 0xac4036884909be) (w 0x125c5e081a50ec2 0x184410882d0072 0x11e201cc0110efe 0x2acc2fa82fd05c6)) (q (w 0x166414e888313a6 0x902030c011066e 0x4443740b98022 0x39e008899e8183) (w 0x2652094c0111369 0x443d5416b8022 0x6360088af2830f 0x30ba0cbc01104fd)))) (q (q (q (w 0x444f341998022 0x67e00882c88337 0xa720dbc01112cd 0x441b541bb8022) (w 0x75e0088490839f 0xd7a061c0110185 0x4404341e78022 0x45e0088116810f)) (q (w 0xe4a0f6c0110c41 0x4420f41f38022 0x82621d884a8023 0x1e3201cc1010071) (w 0x5b405a420d8852 0x289205ac131089e 0x85e41e80e304c2 0x5840af80f907b5))) (q (q (w 0x31741ed88bc81f3 0x2d20afc0f90256 0x85c4b283db151e 0x183c1dc84871042) (w 0x20dc01c83851092 0x10bc3d6416180ba 0x5841a08c1e842f 0xe14424860f055a)) (q (w 0x57c01c416180ba 0x58458e884a82bf 0x4120b0c2ad02be 0x274c51687970bea) (w 0xf0446d81bb0b32 0x2b2a082c66b066e 0x10bc28d857104aa 0x8e651682a2845f))))) (q (q (q (q (w 0xccc28e84ef03cd 0x69c1588b2b06da 0x1b2c353822f0ec2 0x2f6c1a083430d86) (w 0x203415a8c5316a2 0x6444248147107a 0x4410b8760847f 0xb1416384ef145a)) (q (w 0xd4c4728b530192 0x644424823f0fea 0x58441b805d0262 0x4601c84871042) (w 0x8bc0d3839505c1 0xd0c36186cb0d4e 0x314c5a88bdb0682 0x17409881051092))) (q (q (w 0x20840a3883d101a 0x58441b82b511da 0xe400881330fea 0x2cac40740118412) (w 0x4441640c9825a 0x44245815e8023 0x1404170412d8072 0x1fd45ed83410262)) (q (w 0xe4008848b0266 0x882008c837025a 0x4b60ac8a2503fa 0x6140ce80991459) (w 0x7dc07380b916d6 0x1340b68a0b0bf6 0xf6c0318089089e 0x57c156812d02b6)))) (q (q (q (w 0x4c401c80110736 0x4c4082404d8072 0x63c16c40638072 0x18ac2ca8549037a) (w 0x15d430782b5066a 0x26609882388113 0x2641f08acb0a35 0xd041a283430d96)) (q (w 0x203421783690112 0xe44168011107a 0x13415a8c531042 0x2b82026c05d1092) (w 0x30449a8095144a 0x1e5c04c844d03ae 0x39c659405d945a 0x25c0ac829f0192))) (q (q (w 0xac402e8b4d0872 0x39a044c1311542 0x14dc2ba87171552 0x26402687f48133) (w 0x121c03180890ec2 0x10ec42580110072 0x20c5c98a468113 0x64a041c0d9088e)) (q (w 0xa7c05e8a2501ce 0x2d3421c809700fa 0xac405b805d030e 0x1d8202ec1311542) (w 0x18c041805d009a 0x212c04481330fea 0x4c400881470876 0x48c008404d8072))))))) (q (q (q (q (q (q (w 0x1fba008c039009a 0x3fc3f6403981fe 0x7840d98210809b 0x14041a082e080bb) (w 0x15241fc8c3e80c7 0xa842ce81cd0446 0x5ec008407d8466 0x20e2d6894c8023)) (q (w 0x141c05882a90335 0x25e0d080b88113 0x9b204cc0e706d9 0xac40b5816f0842) (w 0x79a05bc1ed06a6 0x6e40b540bd8182 0x4bc17f836d0562 0x13bc0cb40c986a6))) (q (q (w 0x26e07e809a820b 0x3760fc839901b9 0x3f622583b5003d 0x19403b81390ec5) (w 0x16602c8b58825b 0x1af411581f10e91 0x47436c86790642 0xbac069858f023e)) (q (w 0x306418f412f8496 0x4ce17580d30d8e 0x1dd209cc00d0021 0x23343504159800a) (w 0xc34278886502d2 0x34c30b883f0686 0x39446b802905d6 0x2b2a014c2b505ae)))) (q (q (q (w 0x1ed4222415b8b86 0x71435881af0be2 0x586277889c82bf 0x1ac1de41699602) (w 0x24445bf406b8746 0x217c61a416d8286 0x44002882482df 0x5660ac8010830b)) (q (w 0x61e00181251261 0x53e4878501029d 0x4ca0c9c9151081 0x4ce49180d5063a) (w 0x93a0cbc2270ff5 0x78c421419b86f2 0x52447c82f30bae 0xad44fc819b01ca))) (q (q (w 0x6760e588228337 0x1a040d0c3a30f7d 0x61e0c381c4835f 0x66a0dcc4db0339) (w 0x9d4500419b99ca 0x1e020e5c94d10a6 0x4842d941cd922a 0x20e20f0c0030002)) (q (w 0x69418a41e39982 0x22040de807702ae 0x79e660876282af 0x68c0108959003d) (w 0x79c55083ab025e 0x220406a831902ae 0x5a2097c2b51246 0x5820abc1a5085e))))) (q (q (q (q (w 0x2a0448b8b01088e 0x330403b80a9105e 0x7c283813a8153 0x68c03781670026) (w 0x2a40f38aa10756 0x2a60f1812f01c6 0x1be46d806f0025 0x4be008800d104d)) (q (w 0x586008800d1031 0x6f409781390629 0x2a605481611232 0x1b615e806d0ea1) (w 0x2bb43a88aa100dd 0x38c2748a7d0716 0x1fdc3f7800d00da 0x1b600880a90fda))) (q (q (w 0x144060406f832a 0x216418c80a986e6 0xe6c33982ad033a 0x1be036806f0216) (w 0x2cc3f585030409 0x1bc3fb87ef140e 0x20ea036c06d0a22 0x14418406f8876)) (q (w 0x4e6008843b104a 0x3a0b3c43b0ff1 0x5a641c82ad0cd6 0x9e0fd839b004d) (w 0x78e0aa83a90775 0x1b6036802702d1 0x5a64148cc10019 0x4403688410326)))) (q (q (q (w 0x44430812e80db 0x79e008876707e6 0xabc0f6c25b0025 0x5fc0fb81a30172) (w 0x79c0f8c3690a6e 0x2b441741f980da 0x440fc8161001a 0x53a0fcc06d03ce)) (q (w 0xdc3fb414f8906 0x19a42818178806f 0x2e411a816282f3 0xc6422f80510bce) (w 0x216448c802b0386 0x3bc0cb856b008a 0x208c29b81f7006e 0x79c0fc814f02f2))) (q (q (w 0xde036856b0022 0x2132022c43b0799 0x34418406d8876 0x1b402284530876) (w 0x2cc0bc40458022 0x116037804500da 0x5840cf8463036d 0x13bc0fb8a4f007a)) (q (w 0x166453980ad0326 0x20cc42086450a6e 0x11401b858b0b0e 0x44002881a806f) (w 0xdc2b98cc1008b 0x42c41340ad8022 0xe744ef40ad815a 0xe2c10784b303ba)))))) (q (q (q (q (q (w 0x16645398a4f037a 0x4401b807b0ae6 0x1441140ad815a 0x5b4103410b8022) (w 0x16dc1d285390082 0x1c044ef85630dee 0x12641ce84050856 0xe2c66d84b3169e)) (q (w 0x15d40d1890d0206 0x1ffc30083690a6e 0x20bc08588391082 0x4401b8573015a) (w 0xc6442c8822829f 0x1fdc3398129003a 0x19cc1a980b68253 0x18f4411898d0236))) (q (q (w 0x4a429b85751552 0xdc0568839029e 0x2b653d8ba4806f 0xf1c2d884f113f5) (w 0x2de30789b914fe 0x3ac072851902bd 0x183c49188d7116e 0xd62094c88f056a)) (q (w 0x53e3818705078a 0x53c00180e50265 0x20411881ab0be2 0x1cd405b81290636) (w 0x8d444782b504ba 0x5dc13c41298c1e 0x2dc14587350e6e 0x57e3078235111e)))) (q (q (q (w 0x4bc3f784530251 0x4be0698833104e 0x4ee49a813b003d 0x111c25c817309de) (w 0x114c0948a3f14ee 0x130c06a81b48253 0x4a40b080ef1232 0x356447812f01a6)) (q (w 0xa92094c1f1025d 0x6dc29b810f0b36 0x3bc1bc81330042 0x20a4094849702c2) (w 0x183c300823501aa 0xdc097839b0022 0x440f8800c8043 0x4bc01087ed01ab))) (q (q (w 0x5cc07e4021806e 0x1df4257809281fb 0x3f40b080ef0986 0xe6175860f0072) (w 0xe601c80271005 0x8401c8027104d 0x66c0af4021806e 0x1ffc41987ef0073)) (q (w 0x442b9807b043e 0x87c3ff803881fb 0xe6008857300f6 0x1454289843f01bd) (w 0x28fc53b880709de 0x442b982b50072 0x40c29c813a8073 0x14dc2ba81a3121a))))) (q (q (q (q (w 0x1faa06fc44706d2 0xe406f8103800a 0x842b9803701fa 0x37c40c40398022) (w 0x1fb40cd8a8501de 0x1ffc01c8829104e 0x15cc01b807b043e 0x84201cc0110042)) (q (w 0x3f63078a4b175a 0x72c2b084110095 0x1ec07e821f0ffe 0x2ca2094c0110ae6) (w 0x237c5fc81bd0b2a 0x1ec07e821f0396 0x4a441380110ae6 0xbac116803705d6))) (q (q (w 0x8608080210072 0x2a201bc07702ad 0x19cc00e8825065e 0x9c0b380d51062) (w 0xe621d839b055a 0x15cc21d80df0309 0x20c201cc0110072 0x1bc21d80390202)) (q (w 0x10ec41840218042 0x14e029801e8073 0x105427480590b81 0xe642cc85db0bc6) (w 0x6f419182f080b3 0x9c41758a2b006a 0x4401082b50ada 0xd61cc8cc1055a)))) (q (q (q (w 0x1de03b842f015d 0x2b340e788f70a3d 0x27c0aa87090236 0x141c57140a981ce) (w 0x1d8c04f80a9025a 0x34c145867b00ee 0x27e07382ad05d6 0x554050850d118d)) (q (w 0x11943b1812d0026 0x854060809f00ee 0x6f41218245049a 0x34c2b688d70fa6) (w 0xe640068cc105d6 0x1de00882b50516 0x185411e854d0c89 0x1efc56680fb0a3a))) (q (q (w 0xc64232812d0e12 0x340c33d86f300ee 0x34c15a856d0516 0x34660845305d6) (w 0x39407580e30022 0x6f44a188d680ef 0x23e41a081dd0436 0xd403b814910ca)) (q (w 0x3415680210732 0x3bc15340358022 0x12e40b084030682 0x2e14660801306e6) (w 0xab446d83c1066e 0xd601a882f0cd6 0x3466080ff0fed 0x3a03bc0350022)))))))) (q (q (q (q (q (q (w 0x20bc33587ed055a 0x2102007c03500ee 0x3e008800f02d2 0x24540ca808b1045) (w 0x81201ac2ad0ce6 0x133c059819d09c6 0x9443fb40778ce6 0x3e007803500ee)) (q (w 0xd648a8cc10271 0x842b6800f00da 0xc6c014400f8022 0x1de15a8c068053) (w 0x2d7c03b8931020d 0x15b4138888f0c1e 0x23a2045c011056a 0xefc2158519061e))) (q (q (w 0x22c466814d0056 0x9c4363807704f2 0x2d7c44782b50ada 0xa600880290c1e) (w 0x39468183e50e0d 0x155c28a82ef02a2 0x29dc62a8a011a3a 0xf242c38589147e)) (q (w 0x2d7c2b680290b0a 0x8f2014c0110c1e 0x2f8c47489b30a9a 0xe7c21686ff061e) (w 0x6a401583bb077e 0x1ab413c88cd029a 0xde436586c70116 0x223c15a856d04e2)))) (q (q (q (w 0x22e008860f16be 0xfa41f685ab0941 0xc6c5fc85611802 0x20a404580ef00ee) (w 0x9c44478b5f0052 0x183c008856d056a 0x10ac03581868053 0x1a0c35a88531596)) (q (w 0x15b436586c7129a 0x443be8379045a 0x14fc023815280ef 0x62c36586c70d06) (w 0x15b437e82d90bda 0xb5a023c22d0022 0x28042f683411286 0x11c03b85ad0316))) (q (q (w 0xa4156860f0ada 0x3c010877d06f2 0x62c0f740478022 0xdf400383810ab2) (w 0x15b41bc877d008e 0xa4116860f0022 0x56a003c021001e 0x253434088530746)) (q (w 0x319a023c56d0d96 0x1de21589b90696 0x26cc48084f101f5 0x183c03b85ad1402) (w 0xc9204fc0110ada 0xbd2054c561097a 0x12f407d870111a2 0x3ac07783b916ce))))) (q (q (q (q (w 0x15b4307807701ca 0x27c05480470022 0x39407583b9045a 0x442b6860f00ee) (w 0x18040038495008f 0x8400780290022 0x3c0108029009a 0xc642c38be0800f)) (q (w 0x272a014c9230116 0xfa441f83ed094e 0xc6c5fc85610686 0x3ac072881d1406) (w 0x2d7c00e802901de 0x15b415a8271111e 0x1444156860f0022 0x10dc00c40298ce6))) (q (q (w 0x12645f18595075e 0x214c38d85ab09ea 0x183c4a686cb1402 0x303200cc22d0a22) (w 0x28041a08c390bda 0xde433980190b5a 0xab4008856d0efa 0x9443f540198052)) (q (w 0xa400c80ef003a 0x3c01080070ce6 0x36c2cb8ade800f 0x8341df842b0a32) (w 0xa6401580710e62 0xde42b68a030d9a 0x248c440824b056a 0x14e424040198022)))) (q (q (q (w 0x155c1ce85330402 0x640f582730ab6 0x111c23a811b023a 0x211440a856d001a) (w 0x92c0de843b056a 0x6600889231102 0x64418867306ed 0x10ec15689230632)) (q (w 0x7607f81668033 0x12f431540198032 0x26e439680fb0b2e 0x5244668c330ab6) (w 0x280c2e381eb04e6 0x39407580110ada 0x1ac2644029856a 0x15841f680a90852))) (q (q (w 0x15b4014831b17f2 0xa615a80e50022 0x155437985b50795 0x131407080fb1a06) (w 0x216c5b985e50c22 0x3bc008856d0052 0x654418801d056a 0x211400c80ef104a)) (q (w 0x3c003843b102a 0x14fc0d040078042 0x3e36386f10d02 0x1b2a00cc6f1035d) (w 0x2112007c56d001e 0x229c294401d8876 0x30d2014c01103ca 0xb7415b81b30a7a)))))) (q (q (w 0x15b40e089f917e6 0x153433e404d8022 0xb5c0df8017186a 0x261415c86fd019a) (w 0xa41168153009a 0x15b403d805d0ffe 0x2802026c3a30022 0x26944a682110aa6)) (w 0x8b4026837901da 0x1ec02e87ff0052 0x1ae00882bd0ada 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,7821964479988876615733),(3,83566440808473),(4,548888),(5,1805979735667294212),(6,954829647966019624),(7,164714279949974549503727336136979947601924),(8,983093),(9,14631420108),(10,1253428),(11,38387970060748993486766124),(12,1002762867692875620864791478276),(13,16980099222),(14,1032299),(15,9798992004),(16,83569729249305),(19,15503646760),(20,314468205850123117182620868633),(21,37936842579973),(23,923341287905697833),(24,118761081897110),(26,139096677482549),(27,945813102862213137),(28,15033417824),(29,262471096758663081733174534164),(31,122059885240455),(33,64077533020068877772963893),(34,8486457094208846831669),(35,2576175535807002309604292373454869),(36,2072759),(37,21104029991806843995108418791384981545),(38,314474250479243707226314186772),(39,12281339943),(40,1044951674400383016),(41,990904627762438276),(44,77380624540862875490975784),(45,8338666980381593083924),(46,4685941425711475925000),(47,37783433251350104408178732),(48,1153060609472528504),(49,1035951623850082367),(51,1843353),(52,3837386660635610390535),(53,314467903397329801538632359956),(54,16912466044),(55,15436071014),(58,139649050722388),(62,9371990951016067866664),(63,13893034129),(64,14610384314609596538926),(65,314470321581154544810528784428),(66,2150192927046370107083418109083656),(67,10268082216),(68,1035948323100606609),(70,648593671881523241),(71,684622468900487209),(72,1035945022283628568),(73,309521885453427073330876612628),(75,8191210154922366681233),(76,12752126126),(77,117108257235078),(81,76170185772953636753604660),(82,14295875717),(83,71335183493280218613456948),(86,139102516134012),(88,1035948323100819601),(90,126458736615571),(91,498194489202250670625837442620034308735008),(92,12483674284),(93,982956431121395484359301439494),(94,999893685343649912),(95,981899079788404872),(96,1564844),(97,12282150964),(100,12617965721),(101,1035949972838080553),(103,9298113859840010592280),(104,1062973770632036485),(105,1491011),(107,3837359663229853573145),(108,14698610838),(110,824241204308795432),(111,127007887630377),(115,1548462),(116,97926090784100854744367129),(120,9372081013107238641757),(121,31435023095305515644919826),(123,121504558719084),(124,972861642218315816),(127,1499176),(128,225),(129,64079783599410912562692149),(130,2089055),(131,309517048384945420577664040964),(133,9298113844447317598261),(134,990911779084812436),(135,14966947936),(136,990895284060987444),(137,981903480318443653),(138,14295408692),(139,140752992059432),(140,140750106263727),(143,14351864157159685283844),(145,15503990937),(147,120960574455941),(156,1008922873220104245),(159,104465886666792),(162,544992182982221831),(165,2109534023489608060040094884749333),(167,990472030819489647053687644178),(172,7822104091577324838936),(173,8214690364031748049416943219294274),(178,38388006936217796808974402),(179,12214845494),(181,1523889),(183,38387970042727997907517484),(185,127007888285736),(187,14499438108649850052614),(189,249),(190,4686017986908496977961),(191,15503564840),(192,990909026077401233),(193,7010586990864144703528),(194,9371900821841667432501),(198,12617908396),(199,382840056878374933),(200,253),(202,1843413),(204,12819292332),(207,16980345006),(208,97926828775469236382392324),(209,14832804046),(213,26643054691),(214,34088551882759),(216,26374619235),(219,127008492945540),(220,1139534410715988052),(221,2072753),(226,1315075283132653572),(227,30239120072723),(228,468430988847120391),(230,123705259687960),(232,11073388584),(233,11074052136),(234,11611185204),(235,1564861),(236,11074052148),(237,14294614056),(240,727992767207650334875056275461),(241,2109538978574384951938175608094724),(244,954866483216588852),(246,127008224485582),(248,15503892520),(249,140754468790484),(250,119861063303316),(251,127008761045032),(257,1044962122311000199),(259,819750800901324841),(261,8597006981203166830632),(265,562980193548214313),(268,792724804889280552),(269,1044931881714614312),(270,7969849224387309518994),(273,1044931881580167208),(274,68727664771117),(278,876598),(280,1806001728584532012),(282,572024226576769071),(283,8560172045896673894460),(285,846766898892406836),(292,38388006927186405009727526),(302,118781573940566444449562664),(309,1139532216055480524),(312,4685941425712012869679),(314,4095636603756207259692),(318,3099219650765100589062),(322,113812205387921),(323,207992666979528472166138044437),(326,13758505096),(342,1450024),(350,53327991832593),(351,12282388532),(352,12550823988),(358,14497210503),(359,1117015317967151224),(365,69827377619015),(367,140754468790324),(368,1035949974582968470),(371,846774597487591476),(372,103365100077108),(382,1153051260872089776),(386,2515281263460686172177734709035040),(387,563009333559468052),(391,490934144717930540),(392,119860593524789),(393,8707908162163903733966),(395,172884213834880819176843672553745967071276),(403,2040021),(404,139100906020916),(406,53803250067907711668355124),(408,16980090932),(410,76170591731938091172896853),(412,33551455035463848864268334),(414,16980287540),(421,68727664648261),(423,4021795574921199894572),(424,4686035995257410584622),(430,3136225745947647451142),(433,1002769819828112259811612655682),(435,122106193817080500637327413),(436,1892559),(444,68723436593172),(450,2072616),(456,1459212463857246212),(459,9298113876332685008950),(460,1908776),(461,15638257704),(470,990895281846394932),(476,572024229798355023),(485,15053020595190753755202),(487,1153060609606910004),(488,15503564852),(492,1010196854899825853960200667180),(493,689131016530862120),(506,17114300561),(516,572025879132758024),(526,124259512311860),(529,38085074275327716654104598),(537,100059182432280),(541,255),(542,936832844864520327),(549,14295687315),(562,120410818969748),(563,544979540074897433),(564,584376011005927966967048994868),(569,114360820310158),(574,100615582810248),(580,1459212464192790532),(585,1139548160517439581),(591,88255421988844984502124548),(596,1040450275272499335),(599,69825498677327),(600,4686036002956072681524),(601,544974042382540825),(644,959379433189441681),(658,53327991848977),(666,68725181653069),(668,14967021765),(670,29140346839060),(686,200118431686700),(688,68725651234869),(728,1648378493358686254),(737,572025879132741702),(750,120409275154574),(772,15101239348),(773,14647097636781151133702),(786,123314344747336099095494722),(793,20771337580031890126993015319470374932),(813,91813382119477),(823,314474552821473668512709361684),(824,1499188),(826,1751936540138848260),(828,1769950938648330244),(831,1751958533056086060),(833,3318039),(838,463901000940683289),(842,3252503),(844,1153060608666992819),(845,3350807),(854,3318049),(855,3350817),(858,3252517),(859,2662693),(860,3350821),(863,3252519),(865,1769972931565568044),(867,1783483730447679532),(869,1819512527466643500),(870,1842030525603495980),(875,3350833),(882,4649056922773817245740),(887,3252549),(888,3318085),(892,563003285440143392),(895,14942340130748496445506),(898,1801492083388342290),(900,468427692728123400),(902,83572547723273),(909,3318111),(910,8486475166884895572116),(913,3285359),(932,33539064520742),(933,123314344747334449559617602),(935,14295687220),(937,468430989786751023),(947,1135033558257049705),(965,138546787024920),(968,563017029335531597),(969,2150098844208105591415721020260358),(972,1315079681783144452),(984,792703361794949212),(991,11953958580309222031364),(996,100617260728470),(1000,314474552821482660866946351148),(1006,1144031413340717080),(1023,8120721449),(1029,4464575966839121977352),(1032,118761148956825),(1050,4021858611570007154696),(1055,69825297080375),(1065,69827377741886),(1070,4464575975085928947734),(1071,69825297096763),(1081,16980582613),(1085,15101214873),(1088,30240126828564),(1089,140754468700348),(1091,1548340),(1095,572025875844210733),(1096,15089819494550314680345),(1097,2150190453584585897409895756611588),(1100,1008890439305035872),(1106,69825498669118),(1107,544994385696464934),(1109,139102449336372),(1112,124807187562548),(1115,69827377725500),(1118,118757524570245),(1125,122060287320199),(1132,8781713155605627584564),(1134,262472306053435592238002880532),(1135,68723436593188),(1138,1499314),(1139,2535563671855448907461402672087084),(1140,69827377856604),(1148,30240126844950),(1154,1134975282261426230),(1158,14765695109),(1161,16912310364),(1163,9297843639466133823521),(1169,32989040254996),(1178,127008492896391),(1179,1204276),(1183,3911124121526621863942),(1187,563003286044188704),(1190,3910993502292410744876),(1193,16712007893),(1194,1044959372659425413),(1204,32040076422541273222185026),(1209,563017030140862524),(1211,120960574849076),(1218,2435213424755130548228),(1220,56825564738566216843952152),(1223,118761551593620),(1224,116011228913817),(1225,8264825944947502260245),(1230,2072796),(1233,70427898945374173921443892),(1234,3910970979345934680080),(1236,4058752127206894788649),(1239,1062973771168653364),(1241,69827377872990),(1244,68725986926624),(1252,127558516842548),(1258,314468808542068927279019638800),(1264,468427692124217361),(1268,103913848496181),(1270,122058073038998),(1276,238718270792998917),(1280,69827377872958),(1289,2287643990609495269397),(1291,1639378990081204277),(1293,572010485097603104),(1294,12818825270),(1296,68726724984883),(1299,139648111247486),(1300,3837386691973973729321),(1302,136354408792184),(1307,22542136057878),(1308,3910984495093021786156),(1316,136349576364152),(1319,15839584452),(1321,9445876983410548113534),(1326,3837386676580274069545),(1331,2662705),(1332,468430992672219143),(1336,96114288681857373186736174),(1337,16980435108),(1342,120960574849172),(1343,572024229395554336),(1344,1134986279256858705),(1346,22542136057876),(1348,247720521641435143),(1356,572024229395554366),(1357,139649856028688),(1368,16980385945),(1372,84122706968597),(1378,936845489248256133),(1379,140754468438203),(1381,122408425186410819356295234),(1384,118761551241366),(1385,38387305766268418042265644),(1386,122059884126231),(1392,120409140920460),(1398,468427692124086289),(1399,468427692862636064),(1409,8191282194922742087814),(1428,15839584420),(1441,4058752127205888040982),(1442,16980345020),(1447,468418346275381273),(1448,572013781216305199),(1450,200118431744061),(1481,118761350357142),(1483,972894631594926228),(1488,139103792021668),(1501,463901001746030614),(1509,16980435156),(1514,1071984270166999175),(1517,463904850171043881),(1521,68726725271643),(1529,468400752277356569),(1533,69827377856572),(1553,127556503625892),(1557,1008890439170834528),(1562,4575269945379467411500),(1572,15089819494548301324294),(1577,562979093835259945),(1613,122060489080982),(1620,1010196854899879905402200621122),(1627,124807321936022),(1632,2072789),(1645,119861063303365),(1650,571987392802971689),(1659,12282282137),(1665,15089733919008555704326),(1678,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612479 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x26942f6885f05ad 0x442b6814514d2 0x1c40b7879280e3 0x6fc29e8bf280e3) (w 0x1c41bc87d080ef 0xaf403584670a2e 0x8b403b8153150a 0x1ec02e87ff0052)) (q (w 0x29a2035c0110ada 0x1c63c982d70bda 0x153c0d480ab0421 0x128c37985f10d5e) (w 0x27e446e89690912 0x16ac15b830b10be 0x1ac5428017186a 0xa4116805d00e2))) (q (q (w 0x1ffc03d815300ee 0x12cc23383e30ada 0x2f8a00bc011009a 0x16ac27a83c3061e) (w 0x253432486470e36 0x5c18d860f0d96 0x8b402e806b00e2 0x1ec0a987ff0052)) (q (w 0x5e008856d00ee 0x2f6c40587530dc9 0x294029404d8022 0x2c422581a30026) (w 0x2a6c026816700fe 0x152c15e81850eca 0x10ec00e807700f6 0x15b401a806d06f2)))) (q (q (q (w 0x32a029c011002e 0x1340b38a1d0a02 0x1b41bc80531062 0x1ec2a5843b006a) (w 0x5c00e856d00ee 0x5e00380210022 0x5140748a670529 0xc144c281e3085e)) (q (w 0x28dc0078709056e 0xa4116807b00ba 0x440be856d0ffe 0xd64498084801f) (w 0x1914026c7050be1 0xa5410885530aa2 0xe8c0bb800b0da2 0xd430b82b701de))) (q (q (w 0x39402e8029045a 0x15b43ff807b01d6 0xa540a2400b8022 0x1bb437986750dae) (w 0x3c0d2800b0f7e 0x39407580ef008e 0x1ffc014807b00ba 0x1b2a005c0110ada)) (q (w 0x443ff856d0032 0x39407580ef00f6 0x6e46608818801f 0x2c07780e3120a) (w 0x442b687ff0052 0x19d437881a08017 0x158450b87290e5e 0x3ac077800f0016))))) (q (q (q (q (w 0x8b403d805d01ca 0x442b687ff0052 0x1efc2a98a708017 0xb5437986e30bd2) (w 0x83c1238d0302ee 0x8a40df8bf300d2 0xa407580ef0016 0x15b403d805d0ffe)) (q (w 0xe44576400b8022 0x1b3c3768709052a 0x202c08f81490ea6 0x443ff856d1776) (w 0x3e07580ef00f6 0x10ec41280ad00d9 0x2240fa401981de 0xdc3b2814300fe))) (q (q (w 0x111c418800f02ce 0x152c21d8825032a 0x2c07780e30ada 0x288416a400f8022) (w 0x20d45f982470032 0x5c005800f037e 0x1ec00880210ada 0x7840e24007800e)) (q (w 0x20434a86b50d7e 0x248c3c0860f046a 0x1dec44081bd14e6 0xad421d87830ef2) (w 0x1de401380070ede 0x29cc3c0400b800e 0x1c440888f037a 0x1de4013876f0016)))) (q (q (q (w 0x2e003843b0f06 0x7dc18984d3033d 0xe6c1b485370b32 0x53a007c66b03e6) (w 0x8c40d585f1018e 0x5fc05c83030d8e 0xc0c13a401788a6 0xd0405c8a0110a6)) (q (w 0x39c339811700a2 0x5c3ba800d1326 0x1dec11a825d0e6a 0x1dbc15a800b0736) (w 0x183c29b81f7004e 0x1e0c3bc800f0f02 0x2e00380110876 0x2c007888f0f01))) (q (q (w 0x1e0c3bc80270ede 0x162005c0070876 0x19ac156800b0a96 0x15b43bb81590f02) (w 0x4421d81cd0016 0x10ac1b1400f800e 0xeec1df88f90aa6 0xac01280178242)) (q (w 0x15b400480030002 0x1b2c34981070022 0x2d4444083790d86 0xac01180168033) (w 0x442b680090006 0x15440ad89b2802f 0x71c06385f10a9e 0x442b682b50c1e)))))) (q (q (q (q (q (w 0x3d400080168043 0x8c4365868f0042 0xbca000cb510012 0xad41a188df050e) (w 0x1b0c3498000802f 0x5642298019002e 0x10ec3c18b510ef6 0x44005856d000e)) (q (w 0x16ac47380ba802f 0x1dd41a08a01035a 0x1b1c18c819506e6 0x1dec00483791246) (w 0x1c21d878316a2 0x16ac1ec40198ce6 0xe8c68e85c30043 0x1b340ca87750c16))) (q (q (w 0x2d443bd80090d8e 0x15b4003843b0f06 0xd7413e40238022 0xd0c46f82f3035a) (w 0x5c3bb80190046 0x1c156843b0f06 0x2e00582b5001e 0x2c00380ff0edd)) (q (w 0x4f416387c88017 0x88c0198236802f 0x5c00f839903a6 0x223c3b78353027e) (w 0x1e0c156800f063a 0x2c12180070876 0x1de406f81588017 0x1c008800b0ae6)))) (q (q (q (w 0x5e0808776801f 0x9aa007c007001e 0x33040ac401989ca 0x440058573000e) (w 0x1c3c081cd0eee 0xac4386880a8047 0x248c18c836d051e 0xd0c1b386830002)) (q (w 0x3c3bd8bdb0682 0x10ec3c1800b0046 0x1582000c0070022 0x9600885730096) (w 0x13bc4d9808310a5 0x10ec3c1877b0196 0x943b783530a96 0x3c00580090002))) (q (q (w 0x1c21d87830046 0x40ca87768003 0x5a000c00708a6 0x2c2b9800102b2) (w 0x1dba000c0070022 0x84c6298249009e 0x10ec3c180010046 0x440058573000e)) (q (w 0x14e401f801e8003 0x1e2238cdb024e 0x2b42005c4c51951 0x40b984871132) (w 0xf6c45e801e801f 0x8e07c812b026a 0x2013c1310001 0x122c01140298046))))) (q (q (q (q (w 0x632015c0010047 0xab400780e700a2 0x209c29b839b03ee 0x121c014400f8056) (w 0x3c015c00d0002 0x862019c0110a96 0x32201ac3410cb6 0x4201fc8b70632)) (q (w 0xe14417402b8056 0x11e00080290916 0xc640de803506d9 0xad455c892305b2) (w 0xc5c3d840358002 0x2d427789b3107e 0x2064156803507b6 0x122c2438829004e))) (q (q (w 0x9c4023888f0052 0x401981470012 0x3c2b6800f056a 0x8c01c400f8022) (w 0x3e000802b001e 0x3c01580230fd9 0x374615400f8002 0x1f2011c13708fa)) (q (w 0x60c01181990416 0x122c006800f026e 0x10ec0148001090e 0x2a02006c0110066) (w 0xfc404d851b087a 0x11ac4c784b907fa 0x141c29c882f0622 0xb8427785010a1a)))) (q (q (q (w 0x3441c8bdb0682 0x3e22380010262 0x19ac23689e91105 0x8c5c980188047) (w 0x40988447001e 0x20bc0318bda801f 0x4c4006810b1072 0xd0400d40238002)) (q (w 0x4098801b97b6 0x9e006800f0046 0x2ac40138045104d 0x3e000800f0046) (w 0x121c245810b105d 0x6c02240238002 0x9e0008131001a 0x8c013801b104d))) (q (q (w 0x4c4007848b090e 0xc3a007c00d0002 0x2c18888e907c2 0xb84366850d0a0e) (w 0xee445383410686 0x51c00481e517b6 0x3467280110426 0x6e00081310c1e)) (q (w 0x1c72013c9e1034d 0x4c40a3801b0122 0x3da014c4470002 0x336c1f0846b061e) (w 0xb842868507021e 0x84c5ed83410686 0x4098800d19ca 0x209a015c029088e))))))) (q (q (q (q (q (q (w 0xa6014802b032a 0x8200dc01b0089 0x43c4d9881907c2 0xb8436684ef0a02) (w 0x2f6c45383410686 0x84c0a3800903ca 0x4c40068ce50022 0x19c41340218002)) (q (w 0x4014801b0042 0x157401389b88037 0x1ca400588e9061e 0x1b2c33f86cd0d5a) (w 0x140be8025103a 0x40a38009008a 0x3467280110426 0xb6c2d589a88043))) (q (q (w 0xb4c0e44027801a 0x9c473866f0176 0x2f6c1a186c700be 0x8440c8829104e) (w 0x183c00d848b090e 0x40a3800919ca 0x3e006800f0426 0x4e466d87dd131d)) (q (w 0xb84280850d0a0e 0x6e000843b028e 0x6c24584870271 0x2eec5ed811b0682) (w 0x10ec000800f1076 0x40c008400f801a 0x6c03387ec8037 0x42438e40218002)))) (q (q (q (w 0x8422380010262 0x6c3f64021801e 0x3c010848b090e 0x2e5c188400f8002) (w 0x8609880d91726 0x68c00f81810119 0x26c01040278226 0x424384470952)) (q (w 0xe9c4084021801e 0x845e5800e8053 0x8400288230057 0xd2c1c840338022) (w 0x53c0d3800313c2 0x1ab439a85f1016e 0x1b0c11886ef0356 0x2401286c70d96))) (q (q (w 0x3c2a58001028e 0x1440e8ce5056a 0x614019860f0426 0x44006843b0042) (w 0xac033882e8007 0x2062002c0030002 0x103c46e402580ce 0x244298a01031e)) (q (w 0x1d62015c001028e 0xce0328079051a 0x1b34019840907b1 0x241f0802b0686) (w 0x20a41098001028e 0x3421d883119ca 0x2c0c04a8ae08013 0x24d406081d71856))))) (q (q (q (q (w 0x4c22681711936 0x241b4810f0262 0x3c0108003004a 0x3c09180050002) (w 0x9c0ae40038002 0x36401484a90212 0x3400d8487088e 0x40988003001e)) (q (w 0x1409187ec800b 0xe000800f0006 0xb1c10e80490045 0xd4c000813711ca) (w 0x10c01f40058006 0x121c09c801105d6 0x4dc47282c7043a 0x41a9899110f6))) (q (q (w 0x342004c0050006 0x43c00f8595037a 0x27b40ff8bfb05aa 0x5ac06480990632) (w 0x87424381390012 0xacc16382c510f6 0xd4c4728991196e 0xc09b800519ee)) (q (w 0x4400685730002 0x119428480128003 0x1600080148007 0x7c2004c0010839) (w 0x76a006c7670ae6 0xd0c4d2400f8002 0xb9c159803705e2 0x111c4208887022a)))) (q (q (q (w 0x9140de805d03ca 0x403d880b0d1a 0x6e0ca882e8023 0x45400140118022) (w 0x111c01b88870ec6 0x20e41b4801b0002 0x1b43c0800d0022 0x30a006c00f000a)) (q (w 0x343fb82bf0146 0x36000833d0002 0x1ffc542814b146d 0x268a008c0010ae6) (w 0x111c4a98887022a 0x40068849090a 0xb3c52484808037 0x75405c85bb0bbe))) (q (q (w 0x17cc17e89af08d2 0x2b1c1e786990032 0x166433581bb168a 0x340008331088e) (w 0x3600d88730036 0x660008329158d 0x2b5200dc001010d 0x214c52e82f709de)) (q (w 0x860f2800d088e 0xd4425c800712ed 0x119449b800d068a 0x7b2003c001022a) (w 0x1c010877906d2 0x15cc08a888708ca 0xa011c001002a 0x1dfa001c001110e)))))) (q (q (q (q (q (w 0x400780150046 0x40ec89548047 0x1421d8782804b 0x1c01040238046) (w 0xd3a010c001110e 0x6c4026402787ce 0x214c2d887350e46 0xa630784091402)) (q (w 0xbb40f281df00de 0x554062814b05de 0x15cc17580d3150a 0x2752015c00100f6) (w 0x202c02e88a7048a 0x1ec2b981e50d1a 0x7c02b84248067 0x1c2868a010b52))) (q (q (w 0x2fc000800d126e 0x11940508435158a 0x45444382b10006 0xac0d280330eb6) (w 0x1e0008453001a 0x862b98021104d 0xd2c24f86b70721 0xcc0558b4f005a)) (q (w 0x15cc0f2868d1016 0xd6000860f00f6 0x400386090041 0xc1a08284800f) (w 0x108c3b282f10236 0x9143a981a50566 0x202c03a803905ce 0x45444381e50d1a)))) (q (q (q (w 0x74037843b032a 0xac03d8573000e 0x1e0008453001a 0x5d405c8203003d) (w 0x68c08681890012 0x941e88115110e 0x41b485370aea 0xa2003c007003b)) (q (w 0x52c0ef82ef05da 0x34c5428155018a 0x403d857305d6 0x8c003800e8043) (w 0xf9c1a58b4e800f 0x183c4748225069e 0x34c0a540258ae6 0x42b881e505d6))) (q (q (w 0xa1423980c08053 0x1d8400180a1086a 0x46c0148a85034a 0x4304882d022a) (w 0x2b1452480bc8053 0x28b4050843508e6 0x1d8415885090006 0x20b408a80290a4a)) (q (w 0xe00088870c12 0x3c001801d106d 0x10cc001c0070046 0x43a740078002) (w 0x1040924007800e 0x2c486869b003e 0x1fc4069800d0972 0x92005c001126e))))) (q (q (q (q (w 0x1ec20484b109e2 0x2a00ec0010ae6 0x10245428a37018a 0x59c00e857300f6) (w 0x2e00680d30fe2 0xe2c0058519169d 0x34c00e84b914fa 0x15cc00681670fe2)) (q (w 0x1fb40078001022a 0x43048003000e 0x1fd2003c0010e9e 0x400180070e9e) (w 0x124c0534003864e 0x2e842f983310002 0x110c07940078b32 0xd3c29a8791071a))) (q (q (w 0x2622005c4f10126 0x88c10d831900aa 0x6c06782ad116e 0xc1cc81d10f16) (w 0x74400188ab0002 0x543c1400d8002 0x10ec006800f8002 0x23a4112800a801b)) (q (w 0x33c2b98165095e 0x183c00a87750ef6 0x2e00080030f16 0x217432183b30a35) (w 0x1a4c0908b4305ee 0x24fc03981c70cf2 0x15cc0f281c9041e 0x220c3bc84b9095e)))) (q (q (q (w 0x22ac33582df037a 0x143ba877b0662 0x10ec00780d30016 0x4219800d0006) (w 0x2c00a877e8017 0x744003400b8002 0x8ea003c0010732 0x88c02a8001110e)) (q (w 0x7441cc82ad0436 0x794010400d8002 0x10ec412800d0022 0x102419c400f8006) (w 0xd140f4807b006a 0x3c28a88531366 0x208c26284bd110e 0xc006843b104a))) (q (q (w 0x3e25c899d0002 0x147429084f1004d 0x207400e401194fe 0x34001843b104a) (w 0x75408c80b8801b 0x22ac0dd866b0032 0x3c00640158662 0x3600181911046)) (q (w 0xdb445889c90181 0xe640e882ad110e 0x1164577400f8002 0x15cc4488a850c4a) (w 0xc200cc4c31082 0x125c0178141059a 0x6448b83ad003e 0x51c2888887126e)))))))) (q (q (q (q (q (w 0x426184b90006 0x34c00684b9133a 0x1d2a00cc00f0016 0x2a24279803b1892) (w 0x6e50d851d0a42 0x141c0b88009012d 0xda41e880130182 0xbc01988390a6e)) (q (w 0x221c00d81a5122e 0x640068913028e 0x4069800b001e 0x11842f78a128037) (w 0x2a641a783eb0f22 0x23a45698011114a 0x6c3078973044a 0x2c069800d1226))) (q (q (w 0xc00a80010032 0x267407840118002 0x16a00cc0030972 0x74417488b101c6) (w 0x1294112401b8002 0xec62483cb07b2 0x148454486f9080e 0x308c1734021928e)) (q (w 0xc1c52980e30b9e 0x10ec54d85950b3a 0x1ae41ec40238002 0x9143cc839f071a) (w 0x202c514832d005a 0x1bc2fd85330d1a 0x15cc0118a4f0a8e 0x64288833500f6)))) (q (q (q (w 0x2114443884d0036 0x8e00080030876 0xbc04e85dd0025 0x24dc513801f050a) (w 0x7640608001110e 0x6943b2802303aa 0x51c426801b0042 0x10ec4228019110e)) (q (w 0x1a3403740198002 0x22ac33581bd03e6 0x340088019000e 0x4001800b01a6) (w 0xe5c00e800e800f 0x1fc400580d30fee 0xc003843b0ff2 0x1e0008003002a))) (q (q (w 0x3650d88910795 0x12e42618b451091 0x18ba008c0031042 0x3200ac62b16aa) (w 0x52006c4af1372 0x183c37f80158e5e 0x232c1d6808e8033 0x6424c80bf09da)) (q (w 0xc28d84270856 0x425781470a22 0x2ca401e81b68033 0x15c406b401b949e) (w 0x18ac2ca801b106e 0x6e30780031042 0x6400d8acb0029 0x1d84158802f145a))))) (q (q (q (q (w 0x183c24b800d034a 0x3c41e81470a22 0x208442488870022 0x1472006c0010006) (w 0xfd43b04015820a 0x344258015034a 0x1fd400088870022 0x36069800b000e)) (q (w 0xc335849700c1 0x2c0a38511001a 0x221a003c17b000e 0x4160400b8002) (w 0x460008328801b 0x236200ac0011471 0x41a840198002 0x7600083d08037))) (q (q (w 0x22aa00fc0010ce1 0x40e840218002 0x9600081108047 0x5a000c0010295) (w 0x2e2002c007000a 0xc00e80190b6e 0x6f43468022802f 0x18ca010c0030042)) (q (w 0xbdc2f782bb0002 0x239c00d400185e2 0x17414980010686 0x1ec20480331016) (w 0x20bc00781e50ade 0x1441480d30042 0x1c40c843b1062 0xfdc00940018006)))) (q (q (q (w 0x4430e80090c72 0x16641b48a4f002e 0x2629b8007105e 0x99c3a4824b0029) (w 0x7741038bfb041e 0x645ea85650b2a 0x462ba85370006 0x3425c8025036d)) (q (w 0x2e41a2801b09de 0x16a42db8a011366 0x125c00e800b0022 0x15cc03d81470c02) (w 0x20c40048829001e 0x1400380030876 0x60038001104e 0x1c000817b1059))) (q (w 0x4043f640018202 0xf8001000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h107 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4086,(R u1 Z3 1),(R u1 Z3 1)⟩,Z980,Z1957,Z3052⟩,⟨Z175,(R u85 Z1166 85),(R (R u107 Z2222 107) u123 123),Z3325⟩,⟨(R u78 Z492 78),(R Z1393 u123 123),(R u107 (R u79 Z2415 79) 107),Z3665⟩,⟨(R u78 Z707 78),(R u37 (R u1 Z1678 1) 37),(R u114 Z2688 114),Z3938⟩⟩,⟨⟨⟨Z35,Z4121,Z35,Z35⟩,(R Z1040 u92 92),(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨(R u79 Z335 79),(R u96 Z1219 96),(R u37 Z2285 37),Z3445⟩,⟨(R (R Z534 u15 15) u43 43),(R (R Z1524 u14 14) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3765⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1772 36),(R u120 Z2794 120),Z4003⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),Z3227⟩,⟨(R Z405 u80 80),(R u121 Z1268 121),Z2340,Z3505⟩,⟨(R u107 (R u79 Z556 79) 107),Z1553,(R (R u114 Z2588 114) u122 122),Z3854⟩,⟨Z897,(R u37 Z1873 37),Z2858,Z4023⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1111 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 (R u96 Z3299 96) 120)⟩,⟨Z455,(R (R Z1336 u92 92) u122 122),(R u78 Z2370 78),Z3606⟩,⟨(R (R Z616 u80 80) u92 92),(R u79 Z1596 79),Z2639,Z3915⟩,⟨Z943,Z1905,(R u120 Z2910 120),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4093,(R u1 Z15 1),(R u1 Z15 1)⟩,Z985,(R u37 Z1961 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z184,(R u85 Z1170 85),(R u107 Z2255 107),Z3380⟩,⟨(R u78 Z498 78),(R u21 Z1455 21),(R u79 Z2424 79),Z3689⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3983⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4135,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),(R u36 Z2016 36),Z3178⟩,⟨Z353,(R u120 Z1224 120),(R Z2299 u173 173),Z3471⟩,⟨Z541,Z1533,(R Z2483 u80 80),Z3810⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u107 Z1809 107),Z2806,Z4007⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4165,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1080 21),(R u121 Z2096 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R u121 Z1280 121),(R Z2351 u14 14),Z3522⟩,⟨Z566,(R (R Z1577 u15 15) u32 32),(R (R u114 Z2593 114) u122 122),Z3898⟩,⟨Z920,(R u37 Z1885 37),(R u120 Z2890 120),Z4029⟩⟩,⟨⟨Z149,(R u21 Z1130 21),Z2161,(R u120 Z3304 120)⟩,⟨Z469,(R (R Z1340 u92 92) u122 122),(R u78 Z2374 78),Z3612⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1636 96),(R Z2646 u123 123),Z3921⟩,⟨Z953,(R u37 Z1910 37),(R u57 Z2925 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),(R u57 Z3111 57)⟩,⟨(R (R Z272 u5 5) u14 14),Z1188,Z2262,Z3422⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),Z2435,Z3706⟩,⟨(R u79 Z764 79),(R Z1737 u50 50),(R u101 (R u85 Z2745 85) 101),Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2035 u56 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z380,(R u120 (R u96 Z1228 96) 120),(R u101 Z2311 101),Z3488⟩,⟨(R u107 (R u79 Z545 79) 107),(R u96 Z1539 96),(R Z2487 u80 80),Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R Z2829 u56 56),Z4013⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1085 21),(R u121 Z2109 121),(R Z3259 u123 123)⟩,⟨(R u65 Z434 65),Z1296,(R u78 Z2359 78),Z3546⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 Z1584 96),Z2610,Z3902⟩,⟨(R u114 Z924 114),(R u101 Z1891 101),(R u120 Z2897 120),Z4034⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1141 21),(R Z2168 u122 122),(R u96 Z3309 96)⟩,⟨Z479,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2385,Z3639⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u36 Z2657 36),Z3926⟩,⟨Z959,(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨(R u78 Z293 78),Z1214,Z2276,Z3428⟩,⟨Z509,Z1500,Z2450,Z3753⟩,⟨(R u79 Z770 79),(R u114 Z1758 114),(R u120 (R u114 Z2790 114) 120),Z3995⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4152,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),(R u120 Z2053 120),(R Z3209 u122 122)⟩,⟨(R Z400 u80 80),(R u57 Z1245 57),Z2329,Z3496⟩,⟨(R u79 Z550 79),(R u78 Z1543 78),(R u114 Z2571 114),Z3822⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2841 120),Z4017⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1107 85),Z2135,(R u120 Z3292 120)⟩,⟨(R u65 Z443 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2366,Z3598⟩,⟨Z606,(R u96 Z1588 96),(R (R Z2618 u59 59) u179 179),Z3909⟩,⟨(R u114 Z929 114),(R u101 Z1896 101),(R u120 Z2906 120),Z4041⟩⟩,⟨⟨(R u36 Z160 36),(R Z1154 u151 151),(R (R u107 Z2217 107) u123 123),Z3319⟩,⟨(R u78 Z486 78),(R (R Z1389 u92 92) u123 123),(R u107 Z2409 107),Z3647⟩,⟨(R u78 Z703 78),Z1659,(R u114 Z2677 114),Z3933⟩,⟨Z970,(R u101 Z1937 101),(R u121 Z2942 121),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4089,(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,Z1958,(R (R Z3099 u122 122) u123 123)⟩,⟨Z178,(R u85 Z1167 85),(R u107 Z2250 107),Z3326⟩,⟨Z495,Z1447,(R u79 Z2417 79),Z3666⟩,⟨(R u78 Z714 78),(R u101 (R u65 Z1692 65) 101),Z2700,Z3939⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4122,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨(R u79 Z343 79),Z1220,(R u37 Z2287 37),Z3449⟩,⟨(R (R Z537 u15 15) u43 43),(R u96 Z1527 96),Z2472,Z3767⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1775 36),(R u120 Z2795 120),Z4004⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4159,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u57 Z2074 57),Z3231⟩,⟨Z406,(R u121 Z1271 121),Z2341,Z3517⟩,⟨(R u107 (R u79 Z557 79) 107),Z1566,(R (R u114 Z2589 114) u122 122),Z3866⟩,⟨Z900,(R u37 Z1875 37),(R u120 Z2887 120),Z4025⟩⟩,⟨⟨Z139,(R u85 Z1112 85),Z2154,(R u96 Z3300 96)⟩,⟨Z459,(R (R Z1337 u92 92) u122 122),(R u78 Z2371 78),Z3608⟩,⟨(R (R Z617 u80 80) u92 92),(R u79 Z1598 79),(R Z2641 u123 123),Z3916⟩,⟨Z944,(R u37 Z1906 37),(R u120 Z2911 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u37 Z1969 37),(R (R Z3103 u92 92) u123 123)⟩,⟨(R Z189 u100 100),(R u85 Z1171 85),(R u107 Z2256 107),Z3412⟩,⟨Z499,(R u21 Z1456 21),(R u107 Z2425 107),Z3697⟩,⟨(R (R u78 Z721 78) u80 80),Z1712,(R u37 (R u21 Z2720 21) 37),Z3984⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),(R u36 Z2022 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z373,(R u96 Z1225 96),(R u101 Z2304 101),Z3472⟩,⟨(R u107 Z542 107),(R u78 Z1536 78),(R Z2484 u80 80),Z3811⟩,⟨Z830,(R u107 Z1811 107),Z2823,Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4166,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u121 Z2100 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z420 1),Z1282,(R Z2354 u14 14),Z3524⟩,⟨Z567,(R u96 Z1580 96),Z2594,Z3899⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R u120 Z2893 120),Z4031⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1131 21),(R Z2164 u122 122),(R u120 (R u96 Z3305 96) 120)⟩,⟨Z473,Z1341,(R u78 Z2375 78),Z3613⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 Z1641 96),Z2647,Z3922⟩,⟨Z954,(R u37 Z1911 37),(R u57 Z2926 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),(R u57 Z3112 57)⟩,⟨(R u78 Z284 78),Z1194,Z2265,Z3424⟩,⟨(R u78 Z503 78),(R u85 Z1488 85),Z2437,Z3742⟩,⟨(R u79 Z765 79),(R u114 Z1755 114),(R u101 (R u85 Z2746 85) 101),Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),(R u120 Z2045 120),(R Z3205 u122 122)⟩,⟨Z383,Z1235,(R u101 Z2316 101),Z3489⟩,⟨Z546,(R u96 (R u78 Z1540 78) 96),Z2488,Z3818⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1825 36),(R u120 Z2837 120),Z4014⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),Z2117,(R Z3260 u123 123)⟩,⟨(R u65 Z437 65),Z1305,Z2361,Z3548⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 (R u79 Z1585 79) 96),Z2613,Z3904⟩,⟨(R u114 Z925 114),(R u101 Z1892 101),(R u120 Z2899 120),Z4036⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1142 21),(R Z2169 u122 122),(R u120 (R u96 Z3310 96) 120)⟩,⟨(R Z480 u14 14),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3641⟩,⟨(R u78 Z650 78),(R u96 (R Z1656 u80 80) 96),(R u36 Z2667 36),Z3927⟩,⟨Z967,(R u101 Z1934 101),(R u121 Z2939 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨(R Z296 u69 69),(R u96 Z1216 96),(R u37 Z2278 37),Z3430⟩,⟨Z512,Z1507,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3755⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1760 u100 100),(R u120 (R u114 Z2791 114) 120),Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u120 Z2057 120),(R Z3210 u122 122)⟩,⟨(R Z401 u80 80),(R u57 Z1248 57),Z2330,Z3498⟩,⟨(R u107 (R u79 Z551 79) 107),Z1544,(R u114 Z2577 114),Z3823⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2842 120),Z4018⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u96 Z3294 96)⟩,⟨(R u65 Z446 65),(R (R Z1313 u58 58) u154 154),Z2367,Z3601⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 (R u79 Z1589 79) 96),(R (R Z2619 u59 59) u179 179),Z3911⟩,⟨Z930,(R u101 Z1898 101),(R u120 Z2907 120),Z4043⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1156 85),(R (R u107 Z2219 107) u123 123),Z3321⟩,⟨Z488,(R (R Z1390 u92 92) u123 123),(R u79 Z2412 79),Z3649⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120),Z3934⟩,⟨Z971,(R u101 Z1938 101),(R u121 Z2943 121),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4090,(R u1 Z10 1),(R u1 Z10 1)⟩,Z982,(R u37 Z1959 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z179,(R u85 Z1168 85),(R u107 Z2252 107),Z3327⟩,⟨(R u78 Z496 78),(R u21 Z1449 21),(R u107 Z2420 107),Z3668⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3981⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),Z2009,Z3155⟩,⟨(R u79 Z346 79),(R u96 Z1222 96),(R u37 Z2290 37),Z3469⟩,⟨(R (R Z538 u15 15) u43 43),(R u96 (R u78 Z1529 78) 96),Z2475,Z3769⟩,⟨Z795,(R Z1791 u43 43),(R u114 Z2796 114),Z4005⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R Z2086 u43 43),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R u121 Z1274 121),Z2343,Z3519⟩,⟨(R u107 Z558 107),Z1571,(R (R u114 Z2591 114) u122 122),Z3868⟩,⟨(R Z906 u50 50),(R u37 Z1879 37),(R u120 Z2888 120),Z4027⟩⟩,⟨⟨Z141,Z1128,Z2156,(R u120 Z3301 120)⟩,⟨Z462,(R (R Z1338 u92 92) u122 122),Z2372,Z3610⟩,⟨Z618,(R u79 Z1599 79),(R Z2642 u123 123),Z3917⟩,⟨Z945,(R u37 Z1907 37),(R u57 Z2923 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4097,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1970 37),Z3105⟩,⟨(R Z190 u100 100),Z1180,(R u107 Z2259 107),Z3415⟩,⟨Z500,(R Z1470 u157 157),(R u107 (R u79 Z2426 79) 107),Z3701⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z3985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4138,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1052 21),(R u36 Z2024 36),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u120 (R u96 Z1226 96) 120),(R u101 Z2307 101),Z3473⟩,⟨(R u79 Z543 79),(R u96 Z1537 96),(R Z2485 u80 80),Z3813⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),Z2824,Z4011⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),(R u121 (R u107 Z2102 107) 121),Z3247⟩,⟨(R u1 Z421 1),Z1288,Z2356,Z3525⟩,⟨Z570,(R u96 (R u79 Z1582 79) 96),Z2606,Z3900⟩,⟨(R u114 Z922 114),(R u101 Z1889 101),(R u120 Z2895 120),Z4032⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1133 21),(R Z2166 u122 122),(R u96 Z3306 96)⟩,⟨Z474,Z1355,Z2376,Z3632⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u36 Z2655 36),Z3923⟩,⟨Z956,(R u37 Z1913 37),(R u57 Z2927 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u101 Z1987 101),(R u57 Z3117 57)⟩,⟨(R u78 Z287 78),(R (R Z1206 u32 32) u56 56),Z2268,Z3425⟩,⟨(R u78 Z504 78),(R u85 Z1490 85),Z2439,Z3746⟩,⟨(R u79 Z766 79),Z1756,Z2753,Z3991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4149,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1061 85),(R u120 Z2047 120),(R Z3206 u122 122)⟩,⟨Z386,(R u57 Z1239 57),(R u101 Z2322 101),Z3491⟩,⟨(R u107 Z547 107),(R u96 Z1541 96),(R Z2511 u50 50),Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1831 36),(R u120 Z2838 120),Z4015⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1104 85),Z2122,(R Z3262 u123 123)⟩,⟨(R u65 Z440 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3550⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1586 96),(R (R Z2615 u59 59) u179 179),Z3905⟩,⟨(R u114 Z927 114),(R u101 Z1894 101),(R u120 Z2903 120),Z4037⟩⟩,⟨⟨Z158,(R u21 Z1143 21),(R u107 Z2201 107),Z3317⟩,⟨(R Z481 u14 14),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2404 u15 15) u43 43),Z3644⟩,⟨(R u78 Z651 78),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u120 (R u114 Z2674 114) 120),Z3929⟩,⟨Z968,(R u101 Z1935 101),(R u121 Z2940 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨(R u79 Z331 79),(R u120 (R u96 Z1217 96) 120),(R u37 Z2281 37),Z3441⟩,⟨Z515,Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R (R u79 Z772 79) u80 80),Z1765,(R u120 (R u114 Z2792 114) 120),Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R Z2059 u100 100),Z3211⟩,⟨(R Z403 u80 80),(R u57 Z1251 57),Z2332,Z3500⟩,⟨(R u107 Z554 107),(R u78 Z1545 78),(R u114 Z2583 114),Z3824⟩,⟨Z883,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2850,Z4020⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3295 120)⟩,⟨(R u65 Z447 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3603⟩,⟨(R Z613 u80 80),(R u79 Z1591 79),(R (R Z2620 u59 59) u179 179),Z3912⟩,⟨Z936,(R u101 Z1901 101),(R u120 Z2908 120),Z4044⟩⟩,⟨⟨Z172,(R u85 Z1157 85),(R (R u107 Z2220 107) u123 123),Z3322⟩,⟨Z489,(R (R Z1391 u92 92) u123 123),(R u107 Z2413 107),Z3661⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1672 1) 37),(R u120 (R u114 Z2684 114) 120),Z3935⟩,⟨Z972,(R u101 Z1940 101),(R u121 Z2944 121),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4092,(R u1 Z11 1),(R u1 Z11 1)⟩,Z983,(R u37 Z1960 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z181,(R u85 Z1169 85),(R u107 Z2253 107),Z3328⟩,⟨(R u78 Z497 78),(R u21 Z1452 21),(R u107 (R u79 Z2421 79) 107),Z3670⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3982⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1045 21),Z2011,Z3158⟩,⟨(R Z349 u69 69),(R u120 (R u96 Z1223 96) 120),(R u37 Z2291 37),Z3470⟩,⟨(R u79 Z539 79),(R u96 Z1530 96),Z2482,Z3774⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u107 Z1808 107),(R u114 Z2797 114),Z4006⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4161,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u121 (R u107 Z2093 107) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z415 1),(R u121 Z1277 121),Z2346,Z3521⟩,⟨Z565,(R (R Z1574 u15 15) u32 32),(R (R u114 Z2592 114) u122 122),Z3895⟩,⟨(R Z908 u50 50),(R u37 Z1880 37),(R u120 Z2889 120),Z4028⟩⟩,⟨⟨(R u36 Z148 36),Z1129,Z2158,(R u96 Z3303 96)⟩,⟨Z463,(R Z1339 u122 122),(R u78 Z2373 78),Z3611⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 Z1634 96),(R Z2644 u123 123),Z3920⟩,⟨Z946,(R u37 Z1908 37),(R u57 Z2924 57),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨(R Z191 u100 100),Z1182,Z2261,Z3417⟩,⟨Z501,(R u85 Z1475 85),(R u107 (R u79 Z2427 79) 107),Z3703⟩,⟨(R u79 Z761 79),(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101),Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1057 21),(R u36 Z2029 36),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z379 u136 136),(R u120 Z1227 120),(R u101 Z2310 101),Z3475⟩,⟨(R u79 Z544 79),(R u96 (R u78 Z1538 78) 96),(R Z2486 u80 80),Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),Z2826,Z4012⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1083 21),(R u121 (R u107 Z2106 107) 121),(R Z3258 u123 123)⟩,⟨(R Z429 u137 137),Z1294,Z2358,Z3545⟩,⟨Z576,(R u96 Z1583 96),Z2607,Z3901⟩,⟨Z923,(R u101 Z1890 101),(R u120 Z2896 120),Z4033⟩⟩,⟨⟨Z155,(R u21 Z1140 21),(R Z2167 u122 122),(R u120 (R u96 Z3308 96) 120)⟩,⟨Z475,Z1358,Z2382,Z3635⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 (R Z1654 u92 92) 96),Z2656,Z3924⟩,⟨Z957,(R u101 Z1932 101),(R u57 Z2928 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u101 Z1988 101),(R u57 Z3118 57)⟩,⟨(R u78 Z288 78),(R u96 Z1213 96),(R Z2275 u100 100),Z3427⟩,⟨Z505,(R u85 Z1493 85),Z2444,Z3752⟩,⟨(R u79 Z767 79),(R u114 Z1757 114),(R (R Z2776 u50 50) u56 56),Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4151,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u120 Z2051 120),(R Z3207 u122 122)⟩,⟨Z389,(R u57 Z1242 57),Z2325,Z3495⟩,⟨(R u107 Z548 107),(R u96 (R u78 Z1542 78) 96),(R u121 (R u114 Z2516 114) 121),Z3821⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2839 120),Z4016⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1106 85),Z2126,(R Z3263 u123 123)⟩,⟨(R u65 Z441 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3551⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 (R u79 Z1587 79) 96),(R (R Z2616 u59 59) u179 179),Z3907⟩,⟨(R u114 Z928 114),(R u101 Z1895 101),(R u120 Z2905 120),Z4039⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1144 21),(R u107 Z2205 107),Z3318⟩,⟨(R Z484 u14 14),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2408 u15 15) u43 43),Z3645⟩,⟨(R u78 Z654 78),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u114 Z2675 114),Z3931⟩,⟨Z969,(R u101 Z1936 101),(R u121 Z2941 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨(R u79 Z334 79),(R u120 Z1218 120),(R u37 Z2284 37),Z3443⟩,⟨Z520,(R (R Z1521 u14 14) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1771 36),(R u120 Z2793 120),Z4000⟩⟩,⟨⟨⟨Z87,Z4157,Z87,Z87⟩,(R u85 Z1069 85),Z2064,Z3225⟩,⟨(R Z404 u80 80),(R u121 Z1265 121),Z2335,Z3501⟩,⟨(R u79 Z555 79),(R u78 Z1546 78),(R u114 Z2586 114),Z3825⟩,⟨Z894,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2851,Z4021⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1110 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3298 120)⟩,⟨(R u65 Z449 65),Z1319,Z2369,Z3604⟩,⟨(R (R Z614 u80 80) u92 92),(R u79 Z1595 79),Z2630,Z3913⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),(R u120 Z2909 120),Z4045⟩⟩,⟨⟨Z173,(R u85 Z1159 85),(R (R u107 Z2221 107) u123 123),Z3323⟩,⟨(R u78 Z491 78),(R (R Z1392 u92 92) u123 123),(R u107 Z2414 107),Z3663⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1677 1) 37),(R u120 (R u114 Z2686 114) 120),Z3937⟩,⟨Z979,(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
