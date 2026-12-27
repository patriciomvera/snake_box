import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2507005 : Store4 := (node (node (node (node (node (lf 57349) (lf 141300197728433) (lf 508967238281003088) (lf 16643981396)) (node (lf 1548443) (lf 1695823) (lf 9445872513900345000124) (lf 1548443)) (node (lf 1532079) (lf 14967070875) (lf 3326251) (lf 1532079)) (node (lf 4161159190) (lf 1892579) (lf 16644333688) (lf 4161159190))) (node (node (lf 13355786375) (lf 1679557) (lf 2056439) (lf 138553498501216)) (node (lf 1351843) (lf 16040714383) (lf 9445881521099733975230) (lf 1351843)) (node (lf 4228259887) (lf 139103322218701) (lf 3244363) (lf 4228259887)) (node (lf 9224227824150620029082) (lf 495453140528185382) (lf 139649252048936) (lf 9224227824150620029082))) (node (node (lf 1187977) (lf 114362498449544) (lf 17114783959) (lf 16912449648)) (node (lf 6912548903) (lf 5839167571) (lf 1157564759124213952) (lf 6912548903)) (node (lf 62125695688745) (lf 140202833862875) (lf 3309933) (lf 62125695688745)) (node (lf 16980123837) (lf 1941739) (lf 117660629778496) (lf 16980123837))) (node (node (lf 1237015) (lf 1925339) (lf 17114833147) (lf 1237015)) (node (lf 97318121824421) (lf 47834259308566) (lf 3326231) (lf 97318121824421)) (node (lf 864788446912544912) (lf 1843297) (lf 15771762704) (lf 864788446912544912)) (node (lf 17114325179) (lf 62129856897103) (lf 1925187) (lf 17114325179)))) (node (node (node (lf 1597575) (lf 1153027620231119024) (lf 508966138500743216) (lf 126458199326806)) (node (lf 122056126677134) (lf 6375989319) (lf 2089087) (lf 122056126677134)) (node (lf 1053944579064430754) (lf 53332555817045) (lf 3277119) (lf 1053944579064430754)) (node (lf 136902151184553) (lf 134155586797732) (lf 105564391079976) (lf 136902151184553))) (node (node (lf 11208417415) (lf 12027664488512300269574) (lf 2056419) (lf 136354877866086)) (node (lf 1351717) (lf 62127843434513) (lf 141304359002361) (lf 1351717)) (node (lf 7449468967) (lf 1135030266232520908) (lf 3211601) (lf 7449468967)) (node (lf 68723570860085) (lf 1108012517094375590) (lf 688180) (lf 68723570860085))) (node (node (lf 112161729937549) (lf 13960249480) (lf 140754200477940) (lf 139654889193596)) (node (lf 96218610196615) (lf 5839151123) (lf 3187075) (lf 96218610196615)) (node (lf 35737416572945) (lf 15101321431) (lf 3309935) (lf 35737416572945)) (node (lf 69823350956091) (lf 1941613) (lf 15772155968) (lf 69823350956091))) (node (node (lf 1237127) (lf 7315529805) (lf 17114816699) (lf 1237127)) (node (lf 828759099802173604) (lf 1108007568553951382) (lf 3211553) (lf 828759099802173604)) (node (lf 483379) (lf 53332622934048) (lf 426019) (lf 483379)) (node (lf 35738356260913) (lf 69826438291535) (lf 16643981379) (lf 35738356260913)))) (node (node (node (lf 4630814725) (lf 680003) (lf 811091) (lf 136353804124246)) (node (lf 999903581216882830) (lf 14966989007) (lf 69827176546366) (lf 999903581216882830)) (node (lf 4094009381) (lf 68725987057749) (lf 3260741) (lf 4094009381)) (node (lf 1531963) (lf 61029942616135) (lf 117659019165736) (lf 1531963))) (node (node (lf 22541129293829) (lf 15503909063) (lf 9224480056518695862450) (lf 1925232)) (node (lf 10773096719422698307588) (lf 12396644407632502292496) (lf 141304358969537) (lf 10773096719422698307588)) (node (lf 11879702695) (lf 53332690001999) (lf 3342685) (lf 11879702695)) (node (lf 11658630518499585720364) (lf 62129454243881) (lf 876596) (lf 11658630518499585720364))) (node (node (lf 13892706439) (lf 1695949) (lf 140754200477880) (lf 13892706439)) (node (lf 783718705347707014) (lf 6174711890) (lf 3293443) (lf 783718705347707014)) (node (lf 91880723694654925561987088) (lf 140202699612375) (lf 3219847) (lf 91880723694654925561987088)) (node (lf 8523341883) (lf 13429734148749316948012) (lf 139650862661696) (lf 8523341883))) (node (node (lf 1515671) (lf 14027432133) (lf 68727664902236) (lf 1515671)) (node (lf 828759099802157192) (lf 6376104027) (lf 3309861) (lf 828759099802157192)) (node (lf 4026966066) (lf 141302345474257) (lf 1597603) (lf 4026966066)) (node (lf 35738289143840) (lf 140203773452495) (lf 17046683715) (lf 35738289143840)))) (node (node (node (lf 4764917767) (lf 1728707) (lf 2023669) (lf 15033262176)) (node (lf 303139) (lf 16040714439) (lf 141304358887647) (lf 303139)) (node (lf 15906218149) (lf 12839492374438441861196) (lf 3227975) (lf 15906218149)) (node (lf 4228341787) (lf 61029808136231) (lf 15771959336) (lf 4228341787))) (node (node (lf 9731907719) (lf 127008023044231) (lf 17114800375) (lf 16913358972)) (node (lf 1368103) (lf 14027432081) (lf 141304224555201) (lf 1368103)) (node (lf 16040583343) (lf 69825364418639) (lf 3228003) (lf 16040583343)) (node (lf 139101174472891) (lf 893035) (lf 16912449588) (lf 139101174472891))) (node (node (lf 936828446616682632) (lf 1695939) (lf 8389615675) (lf 936828446616682632)) (node (lf 468400752277372964) (lf 52232641470487) (lf 3178761) (lf 468400752277372964)) (node (lf 97318390276241) (lf 14967038159) (lf 13087408144) (lf 97318390276241)) (node (lf 140200686117051) (lf 15906480301) (lf 14362894422) (lf 140200686117051))) (node (node (lf 155037179789339) (lf 15906480325) (lf 141304224653533) (lf 155037179789339)) (node (lf 1417379) (lf 4501428942933745877018) (lf 3195179) (lf 1417379)) (node (lf 4228276247) (lf 140752589668560) (lf 15436374118) (lf 4228276247)) (node (lf 106115691389105) (lf 1144045712696983758) (lf 15435874388) (lf 106115691389105))))) (node (node (node (node (lf 155653) (lf 869299194305118384) (lf 508967238281003056) (lf 16912449620)) (node (lf 1810587) (lf 5436465223) (lf 9445872513899808129212) (lf 1810587)) (node (lf 1925295) (lf 14698569883) (lf 3211569) (lf 1925295)) (node (lf 3355754518) (lf 134156258132164) (lf 16912769148) (lf 3355754518))) (node (node (lf 10134610055) (lf 1630279) (lf 2023651) (lf 139653010145376)) (node (lf 1368227) (lf 8781650092566125265038) (lf 9445881521099197104318) (lf 1368227)) (node (lf 7449485359) (lf 15101305037) (lf 3260747) (lf 7449485359)) (node (lf 1548349) (lf 1108016365720846534) (lf 12885426228) (lf 1548349))) (node (node (lf 1384585) (lf 114362498449544) (lf 16577781975) (lf 17046683760)) (node (lf 6912598055) (lf 6107603027) (lf 1157564758855778496) (lf 6912598055)) (node (lf 62126769446959) (lf 15101321435) (lf 3342701) (lf 62126769446959)) (node (lf 16980091053) (lf 1958123) (lf 123158187999296) (lf 16980091053))) (node (node (lf 5838659603) (lf 1053962173398220994) (lf 16980599003) (lf 5838659603)) (node (lf 101716168335497) (lf 51682885550102) (lf 3162395) (lf 101716168335497)) (node (lf 434227) (lf 53332690051153) (lf 9664593936) (lf 434227)) (node (lf 17114325167) (lf 62129856897071) (lf 1925315) (lf 17114325167)))) (node (node (node (lf 13020446854) (lf 1153027620096901296) (lf 1007715) (lf 14362173526)) (node (lf 122058542629014) (lf 7449731143) (lf 69827243663455) (lf 122058542629014)) (node (lf 3288703013) (lf 68725987057755) (lf 3350935) (lf 3288703013)) (node (lf 16711688377) (lf 1099008066618687652) (lf 11274838056) (lf 16711688377))) (node (node (lf 13355901063) (lf 12027736546106338197510) (lf 2056403) (lf 138553901154406)) (node (lf 29140078370853) (lf 62128917192781) (lf 141304359002337) (lf 29140078370853)) (node (lf 4228243471) (lf 1826911) (lf 3178845) (lf 4228243471)) (node (lf 35738221977645) (lf 1108016365720617126) (lf 14362001460) (lf 35738221977645))) (node (node (lf 9731956871) (lf 647245) (lf 1153058410315284664) (lf 9731956871)) (node (lf 127005338443943) (lf 14698602707) (lf 3195139) (lf 127005338443943)) (node (lf 62126769446953) (lf 140202833862863) (lf 3342703) (lf 62126769446953)) (node (lf 4362592303) (lf 68727060930637) (lf 12885819456) (lf 4362592303))) (node (node (lf 1761431) (lf 6241755205) (lf 2072701) (lf 1761431)) (node (lf 792726454291169416) (lf 1108003719927611542) (lf 3293473) (lf 792726454291169416)) (node (lf 417811) (lf 53332622835744) (lf 1335348) (lf 417811)) (node (lf 35738356260897) (lf 69826438291503) (lf 16644595832) (lf 35738356260897)))) (node (node (node (lf 1105927) (lf 811075) (lf 811059) (lf 138552827412566)) (node (lf 53330676293649) (lf 16040730831) (lf 69827176415294) (lf 53330676293649)) (node (lf 7315234853) (lf 68725987057741) (lf 3293509) (lf 7315234853)) (node (lf 4228358203) (lf 61029942616103) (lf 123156577386536) (lf 4228358203))) (node (node (lf 1188959098322862084) (lf 14430036103) (lf 16980582645) (lf 16643981419)) (node (lf 10773132750418740527108) (lf 15101206735) (lf 141304358772929) (lf 10773132750418740527108)) (node (lf 16040468655) (lf 69825498701911) (lf 3211615) (lf 16040468655)) (node (lf 11658900736126696767532) (lf 66527500754985) (lf 1925172) (lf 11658900736126696767532))) (node (node (lf 927837190414786694) (lf 1679555) (lf 140754200461496) (lf 927837190414786694)) (node (lf 1035923583015338118) (lf 5704925252) (lf 3318163) (lf 1035923583015338118)) (node (lf 106114751783081) (lf 14967070935) (lf 3309947) (lf 106114751783081)) (node (lf 8523341871) (lf 13429788191944845393964) (lf 688195) (lf 8523341871))) (node (node (lf 1515657) (lf 14832771277) (lf 68727664902204) (lf 1515657)) (node (lf 483373) (lf 8255152219) (lf 3211559) (lf 483373)) (node (lf 3557179428) (lf 123709958095056) (lf 1335380) (lf 3557179428)) (node (lf 35738289045536) (lf 140203773452463) (lf 17047249022) (lf 35738289045536)))) (node (node (node (lf 4765048839) (lf 1859779) (lf 2056437) (lf 15772418144)) (node (lf 319523) (lf 13893165199) (lf 141304358887615) (lf 319523)) (node (lf 15906349229) (lf 139103322218715) (lf 3293511) (lf 15906349229)) (node (lf 12819341499) (lf 495453140528414790) (lf 11275206696) (lf 12819341499))) (node (node (lf 11342520455) (lf 8486466157489704943750) (lf 16712130791) (lf 17046683755)) (node (lf 3154452519) (lf 15101206673) (lf 141303956119745) (lf 3154452519)) (node (lf 16040452239) (lf 12913153249393756520526) (lf 3309923) (lf 16040452239)) (node (lf 16980091067) (lf 909419) (lf 17046683700) (lf 16980091067))) (node (node (lf 3422740499) (lf 1794255) (lf 8523833435) (lf 3422740499)) (node (lf 468396903785332744) (lf 52232641372183) (lf 3293449) (lf 468396903785332744)) (node (lf 106114751766673) (lf 17114587351) (lf 9664364560) (lf 106114751766673)) (node (lf 12953575599) (lf 1135037413930401964) (lf 15033172035) (lf 12953575599))) (node (node (lf 1532059) (lf 13758931085) (lf 141304224653501) (lf 1532059)) (node (lf 1532077) (lf 14967087323) (lf 3244331) (lf 1532077)) (node (lf 3422871575) (lf 140752589652176) (lf 1335403) (lf 3422871575)) (node (lf 141300197744825) (lf 1076488969238724782) (lf 876628) (lf 141300197744825))))) (node (node (node (node (lf 9518817198302440767492) (lf 1153027620231151800) (lf 508967238280806448) (lf 17046683732)) (node (lf 120958896783500) (lf 6376005711) (lf 9335178535360133824700) (lf 120958896783500)) (node (lf 1532067) (lf 9224371956933029675162) (lf 3178813) (lf 1532067)) (node (lf 4161060886) (lf 134156258132132) (lf 17046986878) (lf 4161060886))) (node (node (lf 11208351879) (lf 56630687948871) (lf 2023635) (lf 15772467302)) (node (lf 1466531) (lf 1712209) (lf 9445881518900173848766) (lf 1466531)) (node (lf 4228243495) (lf 16980386013) (lf 3293515) (lf 4228243495)) (node (lf 35738222026805) (lf 1108016365720846502) (lf 548916) (lf 35738222026805))) (node (node (lf 11611021453) (lf 13289160840) (lf 2039929) (lf 138555109113976)) (node (lf 6912532487) (lf 5704933395) (lf 1157563659344150720) (lf 6912532487)) (node (lf 35737416605737) (lf 123710025162959) (lf 3211631) (lf 35737416605737)) (node (lf 1564735) (lf 1925347) (lf 126456722931776) (lf 1564735))) (node (node (lf 5838659591) (lf 1679437) (lf 16980598971) (lf 5838659591)) (node (lf 101716705222821) (lf 1108007568553951430) (lf 3293467) (lf 101716705222821)) (node (lf 3959857203) (lf 53332690051105) (lf 136349106503696) (lf 3959857203)) (node (lf 1144019871287689390) (lf 69826572574799) (lf 917571) (lf 1144019871287689390)))) (node (node (node (lf 2483101701) (lf 565315) (lf 1007699) (lf 15772336214)) (node (lf 122058542629006) (lf 7449862223) (lf 69827243532351) (lf 122058542629006)) (node (lf 4094042157) (lf 68725718605909) (lf 3178821) (lf 4094042157)) (node (lf 16711622825) (lf 134156257886372) (lf 13087604776) (lf 16711622825))) (node (node (lf 13356032135) (lf 14430101703) (lf 1859795) (lf 139653412798566)) (node (lf 29139809902597) (lf 62127843418129) (lf 141304359002305) (lf 29139809902597)) (node (lf 7449600047) (lf 53332690034775) (lf 3244381) (lf 7449600047)) (node (lf 68723839311925) (lf 9076870067985174806694) (lf 15033172020) (lf 68723839311925))) (node (node (lf 13892722831) (lf 745551) (lf 1153058410315284664) (lf 13892722831)) (node (lf 127004935774343) (lf 119861130453186) (lf 3227907) (lf 127004935774343)) (node (lf 62125695639569) (lf 15101321423) (lf 3252619) (lf 62125695639569)) (node (lf 8523358271) (lf 68727060930605) (lf 136352327729216) (lf 8523358271))) (node (node (lf 14429642887) (lf 7315497029) (lf 68727731888189) (lf 14429642887)) (node (lf 828755251310133384) (lf 1108007568553853078) (lf 3178789) (lf 828755251310133384)) (node (lf 12483715234) (lf 53332488618016) (lf 12886237248) (lf 12483715234)) (node (lf 35738221944865) (lf 110620845065368920025317422) (lf 16912449603) (lf 35738221944865)))) (node (node (node (lf 1543577607) (lf 1614019) (lf 679987) (lf 139652339056726)) (node (lf 158333969637392) (lf 14027448463) (lf 69826371108926) (lf 158333969637392)) (node (lf 7315365933) (lf 68725718556749) (lf 3162439) (lf 7315365933)) (node (lf 4094124083) (lf 61029808365639) (lf 126455112319016) (lf 4094124083))) (node (node (lf 9731907719) (lf 15503777927) (lf 2040053) (lf 16644923512)) (node (lf 11611218085) (lf 14027448465) (lf 141304224751841) (lf 11611218085)) (node (lf 16040452263) (lf 69825498701903) (lf 3318163) (lf 16040452263)) (node (lf 11658900734477227950124) (lf 66528037642281) (lf 917556) (lf 11658900734477227950124))) (node (node (lf 1187857) (lf 1794253) (lf 2056315) (lf 1187857)) (node (lf 1384489) (lf 6174711876) (lf 3326211) (lf 1384489)) (node (lf 106114751783057) (lf 17114587355) (lf 10939924496) (lf 106114751783057)) (node (lf 11732696719620923932718) (lf 16980484301) (lf 1597524) (lf 11732696719620923932718))) (node (node (lf 12349259912) (lf 15906513101) (lf 68727664771132) (lf 12349259912)) (node (lf 10994736881380318609442) (lf 6376087635) (lf 3309863) (lf 10994736881380318609442)) (node (lf 4026966052) (lf 140752589668572) (lf 14362632278) (lf 4026966052)) (node (lf 35738154827808) (lf 131407143362735) (lf 14362001492) (lf 35738154827808)))) (node (node (node (lf 10134560903) (lf 1613893) (lf 2007267) (lf 15033303136)) (node (lf 417827) (lf 16040845519) (lf 9445881521099734106334) (lf 417827)) (node (lf 8707709976289488437388) (lf 15101305051) (lf 3162443) (lf 8707709976289488437388)) (node (lf 12819325083) (lf 495453140528414758) (lf 136350717116456) (lf 12819325083))) (node (node (lf 1122439) (lf 14027382981) (lf 16712130775) (lf 17047576702)) (node (lf 56628003282983) (lf 1008921229322190992) (lf 1157564759124410592) (lf 56628003282983)) (node (lf 1450033) (lf 12913288357932669026382) (lf 3342691) (lf 1450033)) (node (lf 12953559213) (lf 876643) (lf 13087801408) (lf 12953559213))) (node (node (lf 5570224147) (lf 1925327) (lf 8523833403) (lf 5570224147)) (node (lf 468400752277372936) (lf 51682885648454) (lf 3211543) (lf 468400752277372936)) (node (lf 106114751733905) (lf 17114587343) (lf 117657408552976) (lf 106114751733905)) (node (lf 140200686117039) (lf 1957999) (lf 15033983072) (lf 140200686117039))) (node (node (lf 1794203) (lf 15906611405) (lf 9445872513900345131228) (lf 1794203)) (node (lf 1925293) (lf 16846135515) (lf 3260715) (lf 1925293)) (node (lf 4228177943) (lf 1859683) (lf 1925283) (lf 4228177943)) (node (lf 141300197744817) (lf 1144045712696787118) (lf 1925204) (lf 141300197744817))))) (node (node (node (node (lf 1335431) (lf 1153027620231151792) (lf 508967238012370992) (lf 123159664394326)) (node (lf 104463940632718) (lf 7449747535) (lf 9445872510601273245884) (lf 104463940632718)) (node (lf 1925307) (lf 1810525) (lf 3326269) (lf 1925307)) (node (lf 12953526441) (lf 129757540286628) (lf 11274715176) (lf 12953526441))) (node (node (lf 13355835527) (lf 56630687883271) (lf 2023603) (lf 15435956326)) (node (lf 1859747) (lf 62128917192783) (lf 9408965512754617893054) (lf 1859747)) (node (lf 3154436111) (lf 16980353229) (lf 3342667) (lf 3154436111)) (node (lf 68723839311931) (lf 1071983720075411622) (lf 1597492) (lf 68723839311931))) (node (node (lf 13758505101) (lf 13960265864) (lf 141303956283577) (lf 139654620758136)) (node (lf 88859811084653856798556166) (lf 6107619411) (lf 3162371) (lf 88859811084653856798556166)) (node (lf 62125695672361) (lf 140202833862871) (lf 3285391) (lf 62125695672361)) (node (lf 4362592315) (lf 2056427) (lf 12885778496) (lf 4362592315))) (node (node (lf 1252047976952643590) (lf 6241787981) (lf 17114816731) (lf 1252047976952643590)) (node (lf 101716168319113) (lf 999917328870719638) (lf 3326235) (lf 101716168319113)) (node (lf 3557187603) (lf 53332622934096) (lf 11275624488) (lf 3557187603)) (node (lf 1581121) (lf 69826572574767) (lf 1597552) (lf 1581121)))) (node (node (node (lf 4630585349) (lf 581699) (lf 1007667) (lf 14362214486)) (node (lf 122058542596238) (lf 14027448519) (lf 69827176546398) (lf 122058542596238)) (node (lf 7315267629) (lf 53332555767885) (lf 3227973) (lf 7315267629)) (node (lf 136352328261800) (lf 1892455) (lf 11274977320) (lf 136352328261800))) (node (node (lf 7305658333200028598407) (lf 15503843527) (lf 1728691) (lf 917611)) (node (lf 29140078338053) (lf 62128917192721) (lf 141304358969569) (lf 29140078338053)) (node (lf 4058562945784431820814) (lf 69825498701915) (lf 3277149) (lf 4058562945784431820814)) (node (lf 68723570810925) (lf 66528037642343) (lf 15435874356) (lf 68723570810925))) (node (node (lf 11745222791) (lf 12175328519692063703106) (lf 136905708437688) (lf 11745222791)) (node (lf 127005338427527) (lf 50583239802948) (lf 3252619) (lf 127005338427527)) (node (lf 62126769446929) (lf 17114603743) (lf 3187075) (lf 62126769446929)) (node (lf 69823350956079) (lf 62129722466349) (lf 138551351017536) (lf 69823350956079))) (node (node (lf 14429642887) (lf 7315628109) (lf 68726792364093) (lf 14429642887)) (node (lf 828759099802173576) (lf 9076798001593970114710) (lf 3227941) (lf 828759099802173576)) (node (lf 32988906012708) (lf 141302345490641) (lf 1335363) (lf 32988906012708)) (node (lf 35738289143856) (lf 110621361574202983892762670) (lf 16913031292) (lf 35738289143856)))) (node (node (node (lf 2617434119) (lf 1630403) (lf 67076786634802) (lf 126458870415456)) (node (lf 158336117121040) (lf 14966972615) (lf 141304358985967) (lf 158336117121040)) (node (lf 12685025453) (lf 12839366271999406669900) (lf 3211591) (lf 12685025453)) (node (lf 8254890043) (lf 61029808365607) (lf 11275165736) (lf 8254890043))) (node (node (lf 92918464454791) (lf 127008023109831) (lf 2072821) (lf 16912449643)) (node (lf 94569275629730) (lf 15101206733) (lf 141304224751809) (lf 94569275629730)) (node (lf 12819226767) (lf 69825364451415) (lf 3162467) (lf 12819226767)) (node (lf 12953559227) (lf 1925227) (lf 16643981364) (lf 12953559227))) (node (node (lf 792713258540826760) (lf 1925325) (lf 8523849851) (lf 792713258540826760)) (node (lf 26940786663461) (lf 1761367) (lf 3350935) (lf 26940786663461)) (node (lf 106114751766697) (lf 140202699579599) (lf 9664102416) (lf 106114751766697)) (node (lf 12953575611) (lf 16980484269) (lf 14362001475) (lf 12953575611))) (node (node (lf 155035032051730) (lf 14832738501) (lf 68726725247036) (lf 155035032051730)) (node (lf 1433773) (lf 8255168603) (lf 3162411) (lf 1433773)) (node (lf 4228276263) (lf 1153045214564942032) (lf 15033720928) (lf 4228276263)) (node (lf 106115691421873) (lf 140203773255855) (lf 15033172052) (lf 106115691421873)))) (node (node (node (lf 11208302727) (lf 1459208065340948484) (lf 2007251) (lf 136354475212896)) (node (lf 811043) (lf 14966972559) (lf 9445881521099734106302) (lf 811043)) (node (lf 3288719399) (lf 16980353243) (lf 3195211) (lf 3288719399)) (node (lf 12550824091) (lf 468430992672604198) (lf 138549740404776) (lf 12550824091))) (node (node (lf 11342585993) (lf 13356277897) (lf 17114783975) (lf 16643981424)) (node (lf 2751782919) (lf 1728595) (lf 1157564759124410560) (lf 2751782919)) (node (lf 35737416622121) (lf 123710025195735) (lf 3244397) (lf 35737416622121)) (node (lf 139101174472877) (lf 1007723) (lf 12885590080) (lf 139101174472877))) (node (node (lf 369322658980085779) (lf 1794243) (lf 114248139091603012690067514) (lf 369322658980085779)) (node (lf 468400752277356552) (lf 51682885648406) (lf 3293463) (lf 468400752277356552)) (node (lf 797232803100295312) (lf 9371954918371161194702) (lf 126453501706256) (lf 797232803100295312)) (node (lf 17114341567) (lf 69826572574823) (lf 15436636262) (lf 17114341567))) (node (node (lf 1269901) (lf 8707854109071898083468) (lf 9445872513900345131196) (lf 1269901)) (node (lf 1433763) (lf 14832853147) (lf 3309867) (lf 1433763)) (node (lf 4161159206) (lf 13060772241828601151522) (lf 1335408) (lf 4161159206)) (node (lf 106115557171377) (lf 62129856946225) (lf 917588) (lf 106115557171377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7222fc3bf08bd 0x124a325c2250662 0xb0416f464d88ae 0x7640ee81088c9f) (w 0x1946206849283b3 0x120e243841b0905 0x121e220835705c9 0xe1e1c3841d0719)) (q (w 0x74c1c6c0bb02fd 0x13b427d80b101ea 0x131c26684c9099e 0x4ec0294653800a) (w 0x195e1ef84908cab 0x1966212842b0939 0x98a32dc40f0301 0xb7a32ec34d0686))) (q (q (w 0x58c0c0465f882a 0x198e230847c8cc3 0xba2332c2c105a1 0x19a603586678882) (w 0xbb2335c0690015 0x8b4173c2e7084a 0x6342c442ed868a 0x12a4331466d8b9a)) (q (w 0x12d42e146638866 0x12ec2e7466f896e 0x11f2338c66f0c42 0x76c08446738842) (w 0x12b424041d783ae 0x62c33641db88c2 0x12c425485ce8ceb 0x192425b85d08cef)))) (q (q (q (w 0x106422846798cee 0x154428f445188a6 0x19d40c3859c88a7 0x1184240466d8cda) (w 0x19ee16082dc8ceb 0xdd233ec4330891 0x1a061a7867f8966 0xba341c3af080d)) (q (w 0x12b42e646858466 0x1a1e33c86450c8e 0xbaa344c2310751 0xd24174468b8462) (w 0x161c0c685b68d1b 0x1a46230847e8d1f 0x124a349c23305cd 0x12ac33a4695839a))) (q (q (w 0x1a6626e80668d2f 0x5fa34dc1570211 0x5ca093c12b024e 0x10f430a412b82c6) (w 0x10cc2dc469d8872 0x134e26984de8d3f 0x137e2d181870b0d 0x93c27f85350a49)) (q (w 0x8cc00546a181ea 0x1a960ef82088d47 0x1a9e18381a30901 0x140607a84d70a01) (w 0x23a354c41f05d5 0xd6c33446ab83be 0x91413882468cd3 0x138626b84e08d5b))))) (q (q (q (q (w 0x17ae2c085eb0015 0x112a357c2c105a5 0x85c35146b18952 0x28405180ec8d47) (w 0x1ad61a482e68d67 0xb4a35bc45b0925 0x13fc07a46b9882a 0x1aee21c844c89ff)) (q (w 0xdd235ec34f06f1 0xd3c35542ff85fe 0x15d42ec866a8d57 0x15cc33546bf80d6) (w 0x10403a466b8baa 0x1b0e22b84748d83 0x113a362c1cd02fd 0x1fc02b46c7886a))) (q (q (w 0x1b2e0b1816e8d93 0x21c14b830106bd 0x10bc0d04297811e 0x93c22985448d9b) (w 0x2a41c243ed87da 0x103c34a454581b2 0x1b46230849c8d9f 0x13ec369c54d0999)) (q (w 0x4641ed46d5800a 0x148236bc3830712 0x1b4e12780050da6 0xb7236cc01101b5) (w 0x1f418246db8666 0x1f418f83048dbb 0x1b861ea83828dbf 0x5fa371c3d50709)))) (q (q (q (w 0x70c08446e582c6 0x6740f246e78376 0x13520cec08f0112 0x143410f44d589ae) (w 0x93c28e84d78992 0x1bae22b84708dd3 0x5fa376c1cd0dc9 0x10d422446ef838a)) (q (w 0x1bce23481088de3 0x82c10481bd03ad 0x133c26680048deb 0x133e21a8382899b) (w 0x1b6a37bc07b0115 0x9b423846f98582 0x1bf606581088df7 0x3d236ac6d501e9))) (q (q (w 0x104c0bf44fb89f6 0xb4420684708dff 0x1486290824e881b 0x1b7623383550db9) (w 0x1212380c3d90709 0xf5c1c2470387ae 0x1c1e10e82d28e0b 0x12384c40f0925)) (q (w 0x131a264c4c9098e 0x80a263c00509ae 0x87416744d78346 0x1bce1e386f28e17) (w 0x60a386c461093d 0x52c0fa470f82c6 0x5c420784748e23 0x138e2a784e28e27)))))) (q (q (q (q (q (w 0x28c10b802d0015 0x1c5e0c684508e2b 0x1c661e681af08e5 0x114e12784530a65) (w 0xdb238dc31105a1 0x1bc238ec2af0126 0xd241b9471f8876 0x1c8e1e484028e43)) (q (w 0xea2392c3df091d 0x422393c43b0702 0xcfc172472987e6 0x6f4084472b8596) (w 0xd3c25041b7836e 0x1cb614c83fc837b 0x1cbe1f483eb0d41 0x16da398c411073d))) (q (q (w 0x3041d04733886a 0x1d239bc3df0e6b 0x102c1cd4739803e 0xc8415b837a8e77) (w 0x1cfe22b848e8e7b 0x19762d385b30cb9 0x1b1a3a0c31d06e9 0x1cc417047438876)) (q (w 0x1d1603d81a08e63 0x1d1e2ff83df0bf1 0xea23a4c0210751 0x1354002474b887e) (w 0x1d3621f83a489ab 0x91a3a7c34705cd 0xf7c2014751846a 0x1d561ee84a68ea7)))) (q (q (q (w 0x158e0a581490ac5 0x17fa151c04d0545 0x8223abc55b029a 0x4cc379475983ae) (w 0x6fc0dc81088eb7 0x1d7e21b847e8ebb 0x1d861e482a50811 0x1ba23b1c4570921)) (q (w 0x78425047658796 0x12923b3c6f30212 0x1952251c4a30842 0x2940b644a58542) (w 0xfe61e183f88cab 0xfea11dc2170475 0x86416643fb8786 0x34605180d0859b))) (q (q (w 0xff2069c0a301a5 0xf041ed43fd8786 0x2de05080b687b7 0x1cb20b6c19f02d9) (w 0xee41e9419f8786 0xf461dc83d087a7 0x87a04dc09b018d 0x83c11440c7841a)) (q (w 0x8a6107822a843f 0xdfa115c3bb07dd 0x264058437f877a 0x2ce04c80b28163) (w 0x1d921f7c4370e09 0xeec39747058772 0x1cbe1d887368e5b 0x12329c0990ca5))))) (q (q (q (q (w 0x132c00244d189a2 0x132e27b80f4800b 0x3d227bc4f901e9 0x147412740f589fa) (w 0x13f628f824e89f3 0x93a28ec523049d 0x149c127451f8a4a 0x148e29c837e849f)) (q (w 0xdfa292c53d06fd 0x14dc1bf45278a76 0x117e2a9845e86ff 0x132a28ac54f0a29) (w 0x153c27c44cb8a9e 0xdfe2a7837e89f3 0x13da002c5510009 0x154427e44f78aa2))) (q (q (w 0x13be2a684ee89fb 0x1462287c54d0a1d 0x153429145198a9a 0x14462a385108a47) (w 0x147207ac54701e9 0x14d426d451d8a8e 0x139629a84e489b7 0x144a275c53509d5)) (q (w 0x14d428d45138a6a 0x134629a84d08a37 0x139a28fc5350a3d 0x142c28344e78a16) (w 0x142e2f1800a8a0f 0x2a12cc2590015 0x85400542198432 0x85e10b800a842b)))) (q (q (q (w 0x2a10dc21b0015 0x97c005425384a6 0x14d62c6800a84bf 0x2a29bc5d50015) (w 0x17bc00545398b7a 0x14f62f9800a8a77 0x2a2a3c5e70015 0x177c005454d8bb2)) (q (w 0x15462ee800a8a9f 0x2a2a9c5a70015 0x15c4131400b8ab2 0x2600482628ab3) (w 0x142a131c57d0ab1 0x2940b6450b8afa 0x5b6053821a814b 0x149a10dc09f0a49))) (q (q (w 0x27c1bf4525813e 0x27e04f852286ff 0x14da291c5670a69 0x15b429c45278ae6) (w 0x14de2c1853a8a6b 0x151a29cc5850a79 0x15d42a6453b8afe 0x151e2bc854e8a7b)) (q (w 0x154a2a6c5770aa1 0x1554005454f8ad6 0x154610687048017 0x154e0b381650da9) (w 0x155631a80090bd5 0x16ba2acc16302e1 0x7ca2b6c5b507be 0x45c3ad4571829e))))))) (q (q (q (q (q (q (w 0x77410441178946 0xb1416186d283bb 0x169e35c81708b1b 0x4222dec4610941) (w 0x80a0aac15b02aa 0xcbc35b415b838a 0xa9c155824e8bab 0x177621582ea8bb3)) (q (w 0x177e1dc83bb0805 0x118c1a982cb0dbd 0x179e11883ac8bc7 0x17be28f854107a5) (w 0xb3a2f9c16b0301 0x3041cf46b78612 0x1b4e00485348d73 0x1a8236ac40f02fd))) (q (q (w 0xd9c1f2845d061e 0x1b7e2ea84950926 0x16f2382c0bf0305 0xc1c1684737895a) (w 0x81a3b2c4850eb7 0xaac1b6476983be 0x1db61ef84008ed7 0x18da3b7c06f0d25)) (q (w 0x1dc61dc83bf08e6 0x14220d8c5050361 0x1dce0c981d501ea 0xb9a0b4c169082d) (w 0x1104253477586b2 0xf8c05e839c8eef 0x1be03785ea817b 0x1de609081230921)))) (q (q (q (w 0x1b56090811f0daa 0xe7a3bdc413073d 0x123a3bec0170032 0x124a3bfc3bf0776) (w 0x7260e4878188ba 0x190432184ad0b95 0x1e1611883a28f07 0xb9a3c3c0a10429)) (q (w 0x172436947898656 0x18411187888da7 0x1e2e22e84908f13 0x1e3609f814509fd) (w 0x1e3e30680090a79 0x1e46193831f0aa9 0x128a367c6cf0301 0x243c3479383be))) (q (q (w 0xcd4197851e8f0f 0xcd419785208f2b 0x1ade16186b68f2f 0x12523ccc35b0c09) (w 0x2429d479b87ba 0xad4123479d8c62 0x1b3e0e686ce8f3f 0xea41d1813501a1)) (q (w 0x1e8e09c83fa8f43 0xff23d2c04b00ad 0xd6c25347a78526 0x1eae05480ea8f53) (w 0x15023d6c01b043d 0xf442a0c0c70a26 0x72c061817e8f5f 0x1ece06281828f63))))) (q (q (q (q (w 0xe923dac35105c9 0x10e438ac3a30e2a 0x1ee60d684728f6f 0x1eee1a682b306f1) (w 0x22c044813700a5 0x1cfa09bc25b0686 0x12bc35d47bd87be 0x1a36035868c8f7f)) (q (w 0x1d223e0c3c9070d 0x12c435d4749803e 0x1f0e256870c8d77 0x113621984b70899) (w 0x8623e2c2af0811 0x1a403a47c7807a 0x125201ac0350f93 0xcac3b747cb87be))) (q (q (w 0x1f3e14582288f9b 0x1f4620c84230711 0xa2c1f3845d0d41 0x1f4e16e84950926) (w 0x1c523eac381099d 0xb423ebc43b0702 0x10c217ac2f105ea 0xdd23ecc4350702)) (q (w 0x1ac17447db8976 0x1f7e0e084808fbb 0x23a3f0c163082d 0xe8a3f1c4a30276) (w 0x1f9621f83f1045e 0x1e120b4c19702d1 0x1f9e1c087858886 0x2da3f4c0e10749)))) (q (q (q (w 0x70424147eb8232 0x1a2e221868a8fdb 0x1f7e25684370fbd 0x83410882d30ba5) (w 0x1fc61a784a28fdf 0x10dc23081bf08fd 0xf5424247f387ae 0x1fde0c6844e8feb)) (q (w 0x11223fcc1cd03dd 0x5240f947fb8876 0x1a5622b86948ffb 0x62c3ffc4bb08a1) (w 0x33c14e83fc9003 0x22401c3a90746 0xbac17382910596 0xa421e82470d5a))) (q (q (w 0xf6405b4805803e 0xc0c16643d98712 0x91a052c0a50862 0x1e8c25042cd8f4e) (w 0x73432b4303893a 0x10e4378443188ae 0x201e19986948f47 0x202621c84350fed)) (q (w 0x912405c1d70405 0x12e41ba480d846a 0x1b41a48692901f 0xbfe18082fe8d27) (w 0x1d8a180c2b706e5 0xe041c4481187be 0xa4414984a29027 0x58c0e68180902b)))))) (q (q (q (q (q (w 0xc1618e8304902f 0x1f6240cc4b50cf9 0x52c20347d98876 0x20760c584509037) (w 0x1e8240fc43d0d8d 0x8c421e8727100a 0xd4c17448058702 0xb2c17448218596)) (q (w 0x209604985709047 0x209e24283c90811 0x20a619582a506ed 0x67a358c4330d61) (w 0x10c03a482b8962 0x197e32f8182905b 0x20be2fe80090a4d 0xb9c17482390431))) (q (q (w 0x4cc1fe48318886 0x1a6e0a9869a9067 0x10ec41ac433089d 0x20e621f83a2906f) (w 0x20ee13782f1049d 0x20f60e881d30d41 0x22151c2b50545 0x42241fc2b3056e)) (q (w 0x120423e811b0336 0x66e2a981708237 0x154e22082cb0f69 0x2c23dac1c108fd) (w 0x134427780650e0a 0x11da420c4ff09f6 0xa841fd44778226 0x11dc0b748438276)))) (q (q (q (w 0x6c1704477835e 0x193a422c0650306 0x88c17148478666 0x129c19582de85c7) (w 0xf240d184849093 0xdb420481f5060e 0x212e0a782af0126 0xd9a426c1350751)) (q (w 0x10ac177484f860e 0xba2429c4a710a3 0xccc39248558856 0xccc247485788ae) (w 0xc44332485988ae 0x217621f84a090b7 0x217e06682350751 0x15a404c809d02e5))) (q (q (w 0xe0c13a82488133 0x15a621a86ba813b 0x1daa35dc3070e15 0x12dc40e476b861e) (w 0x218e0c3820490c3 0xdea432c34f06e9 0x62c22642918522 0x219e193847c889b)) (q (w 0x27a292c2130a49 0x84c10d409f8426 0x84e109837e8437 0x1ac21bfc4ad0fe5) (w 0x10ec38a46b18872 0x21a621d844e8fe7 0x17ba41dc3b91075 0x108c1d545ef8772))))) (q (q (q (q (w 0x9ec04243a7874e 0xc3c127427784ee 0x86c20b427b8612 0x131e04c84c68757) (w 0x11f2435c4ab0da1 0x6540bf486d8eb6 0x1bfc1ce486f8326 0x2172090c1230242)) (q (w 0xcf237fc461095a 0x60a19ec4fd0a66 0xb3a299c06302d6 0x8aa42ec3150df6) (w 0x42c05948718252 0x21ce1f984a68167 0x1ca243ac0690a99 0xeb621f83ad0786))) (q (q (w 0x2e2b080090015 0x1212148c29106e9 0x4a42034729864a 0x77c0de4877823e) (w 0x101c08785ee837b 0x5c03348798802 0xb9a43dc18102fe 0xb9a43ec029005a)) (q (w 0x1caa010c01d0042 0x123a395c4430462 0x124243fc45b066e 0xce4350465b8cb6) (w 0xda2440c099066e 0x1cb2441c36b04ce 0x26436f472d8132 0x132604c84c88dbf)))) (q (q (q (w 0x1632002c0990009 0x26426a458d8132 0x133604c84cc89ab 0x13fa268c09909a1) (w 0x26428044ff8132 0x13ee04c84fa8a03 0x13da265c0990995 0x26407a44f78132)) (q (w 0x1a8604c86a081eb 0x1dca3c6c0990f19 0x2643e947738132 0x20f604c883c8fa7) (w 0x21020cdc0990335 0x6b436140998132 0x132626484d89083 0xda226cc3390929))) (q (q (w 0x18b2442c32d0612 0x1532443c4390876 0x1e32444c61b0012 0x222e0f881f5038e) (w 0x1b92446c31105a9 0x11f2447c0c303a6 0x2246230870d0832 0x1a1237ec0a30df9)) (q (w 0x1a16036887d0042 0xc5e27c852b062d 0x1a843b181290dc9 0x6a418a830d107a) (w 0xa1420044f9835e 0xea2295c3e5091e 0x8e622180cd0472 0x21f6198832d0a41)))))))) (q (q (q (q (q (q (q (w 0x7f415d875b06f5 0x38420c83a49127 0xb4c10e83870706 0x1834160889302be) (w 0x40c1e180fd0f0a 0x1d7a070c3c50782 0x18e23afc3c1078e 0xf0418383110906)) (q (w 0x2256332860c9127 0x38444488930f0a 0x98412e82570786 0x17f40fb81fd078a) (w 0xf141e187e881c3 0xe9401683a283ef 0x8a23f4c3c50786 0x148244bc5210a32))) (q (q (w 0x3040bf4899813e 0x22760e2889b82c6 0xec03a80610cc1 0x7e40e2889d0b32) (w 0x142c2d980e10c4a 0x7e6219847e81c3 0x7e223fc3af0c61 0x15120fcc3c1078e)) (q (w 0xb422a2c3c50782 0xa9c44686e90586 0x129c19583670556 0x227644484bd0622) (w 0xac429482f509f9 0x101c24783cb050a 0x18f41ef875308ae 0xf1c44e83610966)))) (q (q (q (w 0x98412e82570786 0x18e431885e1076e 0x16cc2fe80d9015a 0x106421a84370182) (w 0x18c41d880e1027a 0x3f40af80550b32 0xec42a242b18206 0x1662294c5990c62)) (q (w 0x4f415885290182 0x1b0c0d182048563 0x127c22088948a53 0xc4429485458c7a) (w 0x14a62fe83c3078e 0x18e444ac1c10ebd 0xf0c3f845298a52 0x11d422b8544913b))) (q (q (w 0x17f41e183c7060e 0x227e31c82050346 0x115c2038829091d 0x227c44e863d07be) (w 0x186c10281c10c72 0xde2294c3b10a52 0x101c24782a50656 0x227431e83df08ae)) (q (w 0x20a62cc86310762 0xf34153832f1079 0x1d4c203848f0796 0xedc1ef84571022) (w 0x224c2a283b10bc2 0x1d7c31c88291112 0x4f42fe852903fe 0x97412b83c3078e))))) (q (q (q (q (w 0x166431880e104c2 0x30438741ff8562 0x12c421c849e8563 0x151606080dc8a53) (w 0x7fa0fcc4b703f1 0x68c0b8475f830e 0x16cc0b188631053 0xd9c18885fc9127)) (q (w 0x98412b825d1112 0x228e0d485589143 0x228419686a10b66 0xf2c1e683e307c2) (w 0x17841db84090d06 0xf1c1e185290c6a 0x224c2598889055e 0x95c130825d0016))) (q (q (w 0xf1c22087a89127 0x224c30648a18786 0x18c40ae813d1142 0x14a431a847f03fe) (w 0x11fe1e383c301c2 0x11fc31c84ad1129 0xf041e387b488ff 0xabc34145298c72)) (q (w 0x2c09e84b91112 0x95c130825d02ba 0x18f40ff863107be 0x10dc29447b588fe) (w 0x7e2294c6390f6a 0x18e429486350382 0x186c44f837683f3 0x1a0c19582a5055e)))) (q (q (q (w 0x115c23583df0e4a 0x11fc31e84510c6a 0x57400586310ebe 0x7fc12b826104ba) (w 0x2e0fc813d01c2 0x1cfc03a83330d7d 0x97425d88890086 0x18c41ef825704c2)) (q (w 0x1d4015850a81c3 0x1a0c1528043048e 0x18c41ef80e10c6a 0x1d7c0ff813d0c7a) (w 0x2e00581f908fe 0x179a070c223074d 0x1fa406841f98886 0xe0c20c81f683ff))) (q (q (w 0x1c1c1e283c1070e 0x7de00586250bfa 0x3f412bc0b70709 0x106423fc3c50782) (w 0xb043064529874a 0x7de2fe878503ee 0x1fcc31a83b50b32 0xf0c1e2800b0c4a)) (q (w 0xf141e181f68bcf 0x7fa0fbc00b0c4a 0x36405483850832 0x16641e081030172) (w 0x179c0fb8529078a 0xf141e1813d0c62 0x105a005c00b0c4a 0x27c20b41038592)))))) (q (q (q (q (q (w 0x7fe246841683ef 0x1f0a294c06305bd 0x9c04745e7887e 0xa439c40278056) (w 0x1c26384817e8e73 0xb041c186bb0909 0x6b431c85fd086e 0xf141e083c70346)) (q (w 0x1d7e05486ca8d77 0x1e1610e86af0bf9 0xf0435d875f070e 0x8742d385fc8d77) (w 0x1d7e1e0875f070e 0x121410e830705a9 0x18e42fe84370706 0xf1c3af81a3035a))) (q (q (w 0x2c2e483c50782 0x1d7e3d4863c8017 0x1d7a0c2c2db0309 0xf0c1e381c5039a) (w 0x2e00585b28ebf 0x1d7c0e684410c79 0x1ca621b87288ebf 0x1ed60d281ab0a01)) (q (w 0x1b123e1c1ad0ff1 0x1a623bdc0c10ef6 0x13240194699800a 0x89c03287308993) (w 0x1fa603582e68e63 0x1c22449c13d03e5 0x3040e6877b030a 0x152e280854a830b)))) (q (q (q (w 0x1c4a3bdc0a902dd 0xf8c350489f835a 0x62421a847e87c7 0x22960c6847e9143) (w 0x2292453c45708e5 0x1892454c451086a 0xf141e187f310ae 0x186c258863d0c62)) (q (w 0x22a425b86390976 0x22ae21e844e90af 0x228442b881f0c19 0x22860e6849490af) (w 0x18941ef88570b92 0x18c41e283c30fe6 0x10cc455860d0666 0x12d430d84a90c7a))) (q (q (w 0x1fce21988a51152 0x1b0a455c4390d8d 0x18e40d685fd0622 0x18f442b85c90fe6) (w 0x2292455c5b31156 0x111e45488ab088e 0x172421d84310c49 0x12bc31e863110ae)) (q (w 0x18e445484470c36 0x1fdc23f44478fe6 0x1cb2223c447086a 0x1ac418447f8616) (w 0xcd41f4848e8fe7 0x22961cc80da90af 0xdca44ac4b91129 0x70424248a98576))))) (q (q (q (q (w 0x13ec05f84cc9157 0x22be0e8878a915b 0x2272458c14b03dd 0x1a8244ec4b303be) (w 0x68c39448b38626 0xc1c0d184828e53 0x22de0878400916b 0x87435748b9880e)) (q (w 0x147429783189177 0x22f245fc339117b 0x10dc1c548c184d6 0x1e21c5c3c50782) (w 0x13dc27941998332 0x11c413384009187 0x230c04d48c58796 0x231e39d86569187))) (q (q (w 0x142a42ec2c110b9 0x1562464c0750042 0x18e41e083c70e52 0x1892394c61b0b66) (w 0x6b42ac41f983f2 0x16cc2e487291197 0x12e419287ec8e53 0x23362ac85b28fdb)) (q (w 0x194c19c80630c9d 0x1994357801109f2 0x6bc2f083b70256 0x58c16088450352) (w 0x225431c88cd0bfa 0x71401348958b66 0x20c428586251136 0x16cc03582e70afa)))) (q (q (q (w 0x16640c388c8919f 0x18341a4806b119e 0x225630d8729112a 0x2326255832510c9) (w 0x18f430d889d0e51 0x232c2d9461b912a 0xed431847298c72 0x1aee35d85b2912b)) (q (w 0x24c2b0804b0a15 0x22d40fa45618c36 0x227630d83c106d2 0x1b7a2b0c561011d) (w 0x6ac2fe87d30556 0x12542ea81ef07ce 0xccc2f083b70ca2 0x158444e46df8c36))) (q (q (w 0x1c641f288b28ac3 0x6b442c86c30616 0x73c2b0863908ae 0x52c26186df038a) (w 0xd841af85e1076e 0x16cc16b826104ba 0xccc22381c903ce 0x18c42cc861b0c7a)) (q (w 0x18f419986cf00c2 0x102c1ce41cf8c36 0x9861ef872504bb 0x140d580af02dd) (w 0xe6404d84f309ee 0x194424a86db0252 0x1bb40e6806300ca 0x17841db81630d9e))))))) (q (q (q (q (q (q (w 0x35430d83330392 0x2be2d9863d039e 0x73e26585050365 0x51c06c817d0c9d) (w 0x11ac0e780ab0bfa 0xedc0d18207097a 0x186c19983610016 0x2bc2e485b3088e)) (q (w 0x18f40e981d1038a 0x51e2d985590c62 0x2e436d80e10c49 0x51c37286511136) (w 0x186c31e83330786 0x12f2070c5990b66 0x2c10182090382 0x61c223861b06c2))) (q (q (w 0x1b9405c80ee828f 0x61c0058147038a 0x172407085b30086 0x1e141c540af815e) (w 0xeb2070c0fd016e 0x3f405c817d05c6 0x18941e281070afa 0x1ca42e440fd8182)) (q (w 0x70410340e181c2 0x1332083c00b095a 0xabc264414780ca 0x2b430d85e1080e) (w 0x4b403280dd01b2 0x1dcc299865f0282 0x16cc24483b701fa 0xc406f40fd815e)))) (q (q (q (w 0x134404a80ad029a 0x2ec27b84ff09d2 0x6040bf806500c6 0x23340d481af01fa) (w 0x16cc0b185e1076e 0x2563b981708063 0x60c16d83a1025a 0x10fc312889b0182)) (q (w 0xcac1b284a708ee 0xedc1e183c70062 0x2bc2d981630912 0xe3428040318c36) (w 0x93c0d481af01fa 0x220c466830b054e 0x17841db836906d6 0x3f630d85b302c6))) (q (q (w 0x102c09687190129 0x60c16d839f0742 0x10fc312889b0182 0xc407e832b094e) (w 0x79c0ef81070c72 0xf0c1e3863101c2 0x16640b18489076e 0xb42018c0af0b66)) (q (w 0x1ec4325850104f6 0x58c30d85e1076e 0x20e431240958582 0x17f433d8223012a) (w 0xf0c46681ab034a 0x3862d980af078a 0x77c0c384d71199 0x2bc00580e10b92))))) (q (q (q (q (w 0x1dac35040e18062 0x17841db81cb03d6 0x1d3431240fd8c36 0x3f437280b9012a) (w 0xcb419883c50786 0x17f40d281ab0c36 0x2bc2e488cd0c62 0xe7204ac0e10b66)) (q (w 0x80a070c125025a 0x2540ef81871052 0x2bc2d981630062 0x35c0b740318016) (w 0x2560b181ef0dca 0x7e2057c31108e9 0xf141e180b90182 0x107c15f876481af))) (q (q (w 0x226a07ec3c1078e 0x3f434586250ebe 0xc430685990bfa 0x23340d686390346) (w 0xc4306806b0b66 0x2e43d540fd8b92 0x2c3af86e50256 0x1834285803b0b92)) (q (w 0x3f607e85b30062 0x141431e81d30995 0xedc31c81b3095a 0xa94120410783ce) (w 0xc444468367043a 0x18342858233020e 0x80c03982070062 0x23340d1800b038a)))) (q (q (q (w 0x1b9443780fd0c36 0x2ac018860d01ae 0x23342d9816302e6 0x41e08a840881af) (w 0x35e2cc80d70bf9 0x35c0a6c1871059 0x56c0c041f981fa 0x61c46681a30016)) (q (w 0x58c03080fd01ae 0x142a06bc5b303f2 0xcac018860d0ede 0x24c3fe403181ae) (w 0xc444a859881af 0x183207ec4470c6a 0xec3d5415b8d76 0x2e4005850b0256))) (q (q (w 0x56c2d9875f0dca 0x225401840fd81fa 0x4aa018c4470c6a 0x142c01d80f10152) (w 0x16642d981870016 0x2e07e85c90062 0xc61468285080d 0x16f207ec01101bd)) (q (w 0x89c170415b8956 0xb74145873e83f3 0x93418c42098672 0xaec41f84a4844f) (w 0x22c1bb84a300fa 0x2c1a784b30d56 0xe2e0ef86fe85c7 0x105a1c6c20d098d)))))) (q (q (q (q (q (w 0x7342484397872e 0x36c05980dc875b 0xede13584c68167 0x171a1e0c00f098d) (w 0xf0e1dc83bf0f72 0xce422b885d049d 0x78c38643c5866e 0x21921e3c43f07e6)) (q (w 0xb8a223c5d10956 0xe5420b42e383be 0x934179887f0452 0x143c28a852d0632) (w 0x131c063805b0a1a 0xb7400c826b0fde 0xe5603184c680b7 0x16e32782c100b5))) (q (q (w 0x225a23bc7ef0729 0x1ba40078011114a 0x13a6186873f0516 0x3042e2879b074d) (w 0xb0416e822302fa 0x1f3c24a44f38172 0x1e3428d81cd030a 0x37c06d84f30392)) (q (w 0x6402d800f0022 0x13a432782c105ba 0xb7400c826b0fde 0x11da02dc64f0582) (w 0x173a0c2c01904d6 0x14920e4c5c3088e 0x111e11484170a36 0x1af2126c24d05e6)))) (q (q (q (w 0x190425585630576 0x52c30e814b0c86 0x3c00880df0392 0xb74183864f030a) (w 0x131a02dc05b0582 0x6161e080c10db2 0xa2c2d1881b0b69 0x18c0c288970506)) (q (w 0x9ac3f7805b061a 0xb7400c82d105a6 0x136202dc64f0582 0x5ec12688970516) (w 0x131c00880db02fa 0x6403181850782 0x193c16082dd04d6 0x93628980c68393))) (q (q (w 0xd3c40742f389e2 0x7242d685b90b76 0x8a20e4c3070fde 0x1ba428c8011114a) (w 0x6439f828b0a42 0x11de32782c105ba 0x16ea274c3810e95 0x1fbc23b85ad05c6)) (q (w 0x193c135830700c2 0xf020e4c1c9061a 0x1fbc02d81c900c6 0x6416882d304d6) (w 0x16e32782c105ba 0x18bc0e4c14b0bbd 0x16e2d8805a88ef 0xa2c06d817d09b1))))) (q (q (q (q (w 0xf0426388970022 0x13c600c8063030a 0x13c207ec00f01f9 0xb0416e830904d6) (w 0x189a279c7ef0c9e 0x206c05c864309d2 0x44141828b01b6 0x6141e084c7112e)) (q (w 0x88c13587ef00c6 0x13cc2d183090032 0xf0632782c105ba 0x13a616e87ef09e1) (w 0x16e42dd84610fbd 0xb0432783c109d2 0xc44184826b060e 0xb44169805b0b62))) (q (q (w 0xef420b405b8582 0xa2c20043c1877e 0x116c12742838506 0x13a624a84930516) (w 0x193c16e80190729 0xb0416882d304d6 0x2b409544f18fde 0x16e02d84f109e7)) (q (w 0x194a278c1d10f01 0x124a282c1630156 0xb4a285c45d0326 0x31a1dbc2d1076e) (w 0x9ac18c852f0a22 0x143411282128a1f 0x11b420b80c70dd2 0x105a109c26b0a1e)))) (q (q (q (w 0xc3429045118a4a 0x10dc33a4515862a 0x89e12582268a43 0x1586259843f0379) (w 0xdd22b1c40f08e1 0x18c02f457d864a 0x143c19886e88b33 0xb4416982f504d6)) (q (w 0xb040b183c109e6 0x30424683aa8a1f 0x143a1d5c1830302 0x14fa246c05b0fde) (w 0x105c23983d1013e 0x84c1ca82e087a3 0xbd40b88311062a 0xf0427982d105a6))) (q (q (w 0x1fbc1608163108a 0x1442109c48d00b6 0x2ca1cac48b07be 0xb8400a801705e6) (w 0x437480010512 0xbce3f786e88167 0x11f2239c4290705 0x12ac0a583770ec2)) (q (w 0x16b42dd85b508c2 0xc1c19588bf086e 0xb4c13582f50b62 0x168a1bbc2c105a2) (w 0x1fbc2d68377101e 0xb0416883070656 0x122e03185f286ef 0xb820ffc16b03fe))))))))) (q (q (q (q (q (q (q (q (w 0x3c06d822902f6 0x7fc20b84d50022 0x7fe19c82c10a4a 0x1354008800f01b5) (w 0xddc2dc448d8a66 0x143e1eb80b686ef 0xdda288c3dd074d 0x128a29fc05b0426)) (q (w 0xe7c1ee84130dde 0x7621cfc0c10e6a 0x2c08441d98016 0x75e00581d68213) (w 0x1b9a2d9c00b0de9 0x2c36b45c98016 0x6de00581b68bbf 0x1d722f0c00b0eb1))) (q (q (w 0x2c3b345f38016 0x55600581548bfb 0x46a004c00b0011 0x2c34d411b8016) (w 0x186e00588048c1b 0x202a312c00b107d 0x2c3c346318016 0x2e00586fc8c6b)) (q (w 0x14fa114c51b0451 0xe2c2d7451b88d6 0x123406085a30b76 0xc3c2d880b304f6) (w 0x84c16082d105a6 0xccc198832b0fde 0xe2e02d851b065a 0x117c0f98177082d)))) (q (q (q (w 0x222c24681690f1a 0x9ec28f80b30a4a 0xb441698365061e 0x1fbc10982c108ee) (w 0xcb4199833108d6 0x5a628d838b00b6 0xb44169830f0309 0x5a406085330e62)) (q (w 0x5a63f782c10a36 0x5de320887110f1 0x7fa0c2c2130b45 0x7fe24685190182) (w 0xc1c2d6867f0b75 0x84c160885b05a2 0x16e40c2805b0656 0x7fa0c2c1690426))) (q (q (w 0xf1428a851f0166 0xcdc3f782130582 0xc5422b805b0672 0x199416985b103ff) (w 0xddc0c282130582 0x84c02d81850666 0xb84144833c830b 0x11b40fb84fa86ef)) (q (w 0x13ac3c641a7834e 0xf440f88459012e 0x5ee0bd817d034e 0xeda0bec1cb09fd) (w 0xb8403182130166 0xb4c0ff833d0512 0xb4418a885b05ea 0x69e160805b0fde))))) (q (q (q (q (w 0x4fc0a2814902f5 0x4400780df01b6 0xb8439a881b034e 0xcf41448285051a) (w 0x216c17a82d303fe 0x61416082d1062a 0x84c2d887ef00b6 0x15240608176801f)) (q (w 0x123206dc6370a3e 0x9ec06d82d30166 0xcb43328363061e 0x18dc29f83310666) (w 0x16c1608169001e 0x372007c7ef0426 0x132c0d8405b802a 0x36e08a81b48167))) (q (q (w 0x151a06fc6250a6d 0x58c422413f8012 0x526004854e828b 0x4f407287c10805) (w 0x82c0ab81d881cb 0x12944244169840a 0x6840308069084e 0x1bcc03d808b011a)) (q (w 0x54c0ae81570c1a 0x5de0ef81870406 0x80a0bdc1df0409 0x18320c2c1d70c1a) (w 0x15ac35281690372 0x3c20b4c187095a 0x6860c38631016a 0x1a420d3c1e30211)))) (q (q (q (w 0x2429b41b187ae 0x6940d584fe836b 0x128c421808e83e3 0x17f4084843f03c2) (w 0x7fe0f187e283ef 0x84e21f81e310e5 0x14820fbc1ff03ed 0x1a42a7438b8b92)) (q (w 0xf162a7803b00ea 0xdda1e8c00f0b0e 0x169417882c100c2 0xdde3328311062a) (w 0x155c02586c90111 0xa3401880e5029e 0x16d42d2832b067a 0x1cc169854f043a))) (q (q (w 0xc541e884df06ee 0x199417882c10622 0x36a072c00f0b0e 0x15c40fa8409038e) (w 0x224c02b40db829e 0x224047807f038a 0x16d406d85570096 0xcac2a7803b00d2)) (q (w 0x9ec283836506c6 0x5a42d185a50662 0x3942dc800f0b0e 0xe2a02bc5ad0cca) (w 0x12ac1ba407f8956 0xcac07285b900ae 0xcf202bc665060e 0xc4417883150bb6)))))) (q (q (q (q (q (w 0x20404540db8cca 0xb840bb806103be 0xcac16080db0512 0xc442bb800f0b26) (w 0x232c2e140db8cca 0x15c332831101b6 0x122c0cc859881b7 0x5cc1698011099a)) (q (w 0x139c160814502c6 0x1fbc43e827b01cb 0x19941788331061e 0x9ac169416980ae) (w 0x14b20bbc2f1067a 0x5dc113853101ca 0x1fbc0bbc2c105e2 0x15c33280db02d2))) (q (q (w 0xb4c00884c681b7 0xb8403187ef0256 0xd84178833d0512 0x1fbc18a82c1028a) (w 0x5dc06d866500ae 0x1fbc06d83610cca 0x184416405780ae 0xcf414482e101b7)) (q (w 0xbc416085d1030e 0xc4418a800f0b42 0x5a602b85f10cca 0x15c0b488cb0b75) (w 0x21f407285ba82d3 0xbc4198830f04f6 0x39602b85f10cca 0x5a407281770b75)))) (q (q (q (w 0x15e33280570be2 0xb4c072c011076d 0x5de3f781698256 0x193c0b4c06302d1) (w 0xba0ccc2c1028a 0x912064c0c9009e 0xb4c10e82278086 0x161c16082dd0446)) (q (w 0x15c0cc800f00ae 0x18432740578fde 0x90e13a82428333 0x39616980e502e5) (w 0x39213ac0090a45 0xdde0a2833d80c6 0x50e0e5814303e5 0xb7400c85f102d1))) (q (q (w 0x22a0b4c64f0582 0x612011c08d0046 0x75c011418580f6 0x55c0eb4023830a) (w 0x17821c5c8630416 0xe2c0df81b90c1a 0x3c26f83d08373 0x26c11484f4837f)) (q (w 0x1c2414583990252 0x6400781cd092a 0x15c32782c105ba 0x1c9422d88bc801f) (w 0x11ac18c409b844a 0xdd428e84bf0a5e 0x1994169830704d6 0xccc19b83390b5a))))) (q (q (q (q (w 0x79c2d2800f0656 0x122422282c1037e 0xcdc460400f80ae 0x15c199820d0672) (w 0x8361f38402837f 0xb4c0df84f90ab1 0x3c02b83390fde 0x74c27441bf8582)) (q (w 0x44426a84cd09f6 0x15640b9850b0022 0x18c114c2d304d6 0x58c0df867b0c9e) (w 0x15c3f782c1028a 0x58c114400f801e 0x3c16840578fde 0x6fe2d8800f8582))) (q (q (w 0xef41df82c10fc1 0xe92007c1bf001e 0x10d43df41bf833e 0xc6608a80b28453) (w 0x2321c5c32b0ea9 0x2d41f7408d9086 0xede03485ea8733 0x15521dec34d0aa9)) (q (w 0xf7c39d43d186aa 0x117e1eb810887df 0xf6a23bc03b0a6d 0xe24246c38504f2) (w 0x131e41983a2897f 0x1552266c1cd0f95 0x1a542dd44d58dba 0x10e4257844889bf)))) (q (q (q (w 0xc9409c807e89cf 0x3c34783c480ff 0x10fc43543c581aa 0xd741e844e987e2) (w 0xc6c190814887a3 0x10c1db807489eb 0x11de23b807489f3 0x129a28ac0690a6d)) (q (w 0x5c228dc08f1086 0x14760b18645035a 0xf1228fc00f078a 0x14e2290c061102e) (w 0x232c1e2452580d2 0x148629086488a5b 0x14b4290818d08ed 0x1c4a23bc51f095e))) (q (q (w 0x187c28fc1ad0622 0x11dc1e2800f0c8a 0x14b618888408a43 0x18440b88090c45) (w 0x14be23b8521078a 0x20b2298c4390fed 0x1484297853f831a 0x3b409880d28a5f)) (q (w 0x147c29740d381e2 0x2e40c1452f878a 0x211c29886488a93 0x634416843500c2) (w 0x14bc23b86210a42 0x148600783b688ef 0x8e0ab82010045 0x19b4290c5211059))))))) (q (q (q (q (q (q (w 0x14d2297c00f01aa 0x21d425d853180d2 0x19b441684770a5e 0x14be23b80d5001e) (w 0x55c10081850109 0xc5418686a08403 0x14bc42d86448ae3 0x36c4234599801e)) (q (w 0x174406a800f0cda 0x1664404852f08ee 0x193c199852488ef 0x166423b84b100c2) (w 0x624416452f8a5e 0x11de297859908ee 0x3c1e2851d0b99 0x14be0f086f68a3b))) (q (q (w 0x2322ccc3c90f71 0x19b427c408d887e 0x147400781e701aa 0xbfc04681bc89f3) (w 0x9cc40a855508ce 0xd3c251837506f2 0x11dc38b408d83be 0x19b422842ff89f2)) (q (w 0x82e0db820a88ef 0x1442236c46d05a1 0xc3c39644f98446 0xc7c02482008a23) (w 0x21c14f835f04aa 0x5740fe8023030a 0x8e0e081a102ae 0xc0c2c30f0dd1)))) (q (q (q (w 0x68607282d305a2 0xc2403c84e309d9 0x17c0d581a50162 0x5cc168800300c6) (w 0xb040b180e502e2 0x8062f480d503fb 0x5c40b981ab0161 0xb041bb866084ab)) (q (w 0x7341e281630bd2 0xddc327429f801e 0x12ac14f864686bf 0x35433682ff0c3e) (w 0x61214fc00f0a42 0x7f416880018002 0x19b42f482d30582 0xb041e280d50a42))) (q (q (w 0xa7c0c2c32d0662 0x1940fe4377801e 0xddc2f480d50c9e 0x354290866d053e) (w 0x187a14fc00f078a 0x173434384b90666 0x2304168437788d6 0x15f430f451d85a6)) (q (w 0x15f639e861e8a43 0x16963dd83430aa9 0x16920bec1c702f9 0x148630f85210afa) (w 0x15f600782ff053e 0x128c21283f709a9 0xf542e481e30942 0x10dc2c0847d0902))))) (q (q (q (q (w 0x6c408443f788c2 0x10dc0ff852f0b92 0x15f400781848363 0x17a416080e4830b) (w 0x18c032800f02c6 0x13562be83c5108e 0xfdc23e83d507a1 0x6c21fbc461086e)) (q (w 0xfdc19383d10332 0xbfc0c284d50c8e 0x616007829f0b02 0xf54110847308f9) (w 0x4440e74199886e 0x14fa14fc1930363 0x12a4311881700c2 0x11ac0c284b50ce2))) (q (q (w 0x20b21e2c3c505fe 0xf14199818d0a4a 0x193c0c282ff0952 0x36e0c2818d01b6) (w 0x3920c2c21d1025 0x2a40c242ff8fde 0x58c16082fe830b 0xbfe423806300ca)) (q (w 0x11da1e2c6a702e1 0x36e06d844501aa 0x7e2239c0ad0a09 0x8bc1d441f980ca) (w 0x1356299817688ef 0xfd414e82a10339 0x4ec14b8726833b 0xa5e1fe81350272)))) (q (q (q (w 0xfd621987fb0b89 0xfd40fc80c109a9 0x36c160881d0b12 0xfd61bf81d881b7) (w 0x16f226ac4390cf9 0x127e230849f053a 0x36e06d881d0b45 0x1c40cec19d052d)) (q (w 0x12d416b82978fae 0x36c25b846b0cee 0xb7c03181768a0b 0x1714292c1f902ef) (w 0x19bc19982c10a0a 0x36c25b846b0cf2 0x36c25b85a3106a 0xb0419985248a0b))) (q (q (w 0x141421d85c50b46 0x36c25b866f0cf2 0x55410340db88d6 0x143427180788a0b) (w 0x36c43085c680f3 0xcf619e82de81b7 0xd8416b8297106d 0x1fdc2c442978912)) (q (w 0x172c14b85c50762 0xa5e22680db0866 0x11ac14b86790891 0x1d1408442978866) (w 0xa5c3378448889b 0xec42e542978866 0x1714222866d09c7 0x14c441645258876)))))) (q (q (q (q (q (w 0x36c29284e30b12 0xa5c430843b0b8a 0xa5e160875a81b7 0x1554103813108ed) (w 0x118c23281d70212 0x664241848107ae 0x10dc2c081c1052e 0x36c00786290702)) (q (w 0x9f417d85548263 0xfcc2f9869103b6 0x7642de85e7093e 0x66621b858106fe) (w 0x58c3f782c106bd 0x36c007837703b3 0x3c2db813106bf 0xa442aa413181b6))) (q (q (w 0x1fb424083d508c6 0x12e421b81c1064a 0xa5c24044778c3e 0x4c421084190382) (w 0x138e03282de8263 0x3c2db835f0261 0x10fc0cc413181b6 0xe0c28783888333)) (q (w 0xe04169821d06bf 0x10dc1af450f886e 0xe04160870706bf 0x36c17f84768a4b) (w 0x1a1c0cc864688ef 0x36c314846b08ee 0x11de01483a88333 0x66606d81990b6d)))) (q (q (q (w 0x81c20c841d098d 0x123c0e284550902 0x225c140828b09b2 0x1994183830f0612) (w 0x1b6c32782230032 0xa2e24482c10666 0x1076231831b0901 0x187439e87bb0f3a)) (q (w 0x1eec20e8274898f 0x131c1da85930e7a 0x6643f7828b086e 0x6e2145c1c10262) (w 0x10760c380430d66 0x1834077428b8516 0xed431344c78d66 0x61c0dc44d98b2a))) (q (q (w 0x14c62bc84d90373 0xa2e0cc81310516 0x15f618f832704e9 0x16962d083b50c85) (w 0x16c62b383b50afd 0xbec004821506bd 0x16c41fa85bd093e 0x10fc0ed869104fa)) (q (w 0x9f621b83810b4a 0xfd42f983f30bcd 0x9f613e85a50b62 0xe9217dc0430d65) (w 0x107413e45b187e6 0x664098828b0a62 0x16d41da858684fb 0xbee0c382fa8517))))) (q (q (q (q (w 0x58c0a283330679 0x161e160861d0a63 0x161c1da85310b25 0x12b42d284b90582) (w 0x66409887ef0516 0x18c02b413184fa 0x211436d864f0cca 0x15e19982c102c6)) (q (w 0x1534011c0690045 0x12b425c82d700ae 0x153a02bc043030e 0x61c25682d70046) (w 0x15e02b84b90086 0x12b425c80230a71 0x15c02182d7030e 0x66600584c680af))) (q (q (w 0x4c417d805704f9 0x4c61da862e80af 0x15ec09881b90b2d 0x15c06d8633001e) (w 0x18ec199877e8263 0x4c425c84ad0c32 0x10c0cc405780ae 0xccc0bb4131830e)) (q (w 0xb042db81f90a42 0xf441db81f682ef 0xdfc34883d50b02 0x15c0bb8647086e) (w 0x7642db417781b6 0x5de06d817706ee 0x14ea0ccc41d0b35 0x15fc25682d70046)))) (q (q (q (w 0x166c02181870972 0x3c1d983af0332 0x8e0e0805702ee 0x15e35781850255) (w 0x10fc084800b0b61 0x5de11086e08017 0x172c1d780570b89 0x168c21b85cd001e)) (q (w 0x13e2011c0db0046 0x7840d340db8172 0x6661928696830b 0x11220d3c3d510d9) (w 0x119422f41d98872 0x19940b183c483c3 0x7de21984490842 0x18c02f8079018d))) (q (q (w 0x69407282d30006 0xda4187888502c6 0xb4a02fc1f50582 0x60d082d10002) (w 0x58c0b48331065a 0x12a431185f10c76 0x1e616081f7096a 0x5ba0b4c3d510cd)) (q (w 0x3ec0f2416f8156 0x12a40ec40498092 0x6860e6889a81f7 0x76619c83370a39) (w 0x185a0cec19d0fad 0xb040e6889b0a1e 0x12d417f85930046 0x16ea03cc07903ee)))))))) (q (q (q (q (q (q (q (w 0x16ba0fbc07909aa 0x10cc3fd827d899a 0xcb619980230b6a 0x13d41ba873d0cb9) (w 0x7dc19685ad0f76 0x1840ce41f780f2 0x8c0f382d7108e 0x8c13e85bb0b5a)) (q (w 0x12d42d683330b6a 0x1e40fb84a90b76 0x12040f0848280f3 0xc7c08d419d8b92) (w 0xf1c2aa83d10b7a 0x10dc2308581034e 0x69e1c087e5087e 0xc9c1c286350705))) (q (q (w 0x78621b8479063e 0x17c04986c10ac9 0x17a432784e300c2 0xb040f3818f0296) (w 0x16dc31f859d0046 0x14bc084405f80f2 0x12141db83d703ef 0x17c19582130b92)) (q (w 0x10dc230858103c2 0x18a40d383810fca 0x1e431f859d0762 0x84c0fb405f8582) (w 0xf5c1ea83b707a2 0x10dc2308581090a 0x7861c087e503c2 0x78423d81c304ad)))) (q (q (q (w 0xb0421b8381034e 0xf841f141a780f2 0x69424287230387 0x7d421b81a30356) (w 0x18cc1b48307061e 0x78601188850bd2 0x78419881630001 0x52c2f48633110a)) (q (w 0xb042db859d0c7e 0x118402f81a70c52 0x9fa000c02300f2 0x88419382b9008e) (w 0xd9419e405f87aa 0x40b1866503f2 0x18a416085b70bd2 0x1482000c079034e))) (q (q (w 0x191c000861f0956 0xb040ec400180f2 0x26c16e41a788d6 0x69c16982d104d6) (w 0x1494314846b0582 0x16dc2f4863305fe 0x603c863f0002 0x6f204dc4370331)) (q (w 0xed40e441998966 0x5a621b8168834f 0x1d4a0dec2110b19 0xecc2a241c9875e) (w 0x7863f784c883b3 0x1fca0cec4370339 0x83c44b41f78692 0x236259808c841f))))) (q (q (q (q (w 0x4820e1c3bb0385 0x12d43fd41218186 0xd415e42138866 0x133c14783d50476) (w 0xb4c10e82450492 0x113c25a84230086 0xb5c0c6886908a2 0x1e603c84330582)) (q (w 0x7f211dc3430779 0x7f642380650bd2 0x7f2124c4290909 0x7f603c802301aa) (w 0x10dc1ea82770705 0xf441db852e84ef 0x29400581bb04ee 0x16041c0843f0732))) (q (q (w 0x802005c461086e 0x191c005862903f2 0xb5c000861f03fa 0xb0403c85b70046) (w 0xe9c14a83fc8017 0x33401780c9048e 0xedc2f580c9846a 0x7e407241bb8086)) (q (w 0x205c03181bb0c52 0x191c00082c102c6 0x1e42f485b70046 0x425583f68003) (w 0x603c800b064a 0xa8a005c03d048d 0x8aa03cc35d07e2 0x1f404541bb8a96)))) (q (q (q (w 0x8d4067872683fb 0xe041f887b6819f 0x8ae21980fa8403 0x9de1d783b30b35) (w 0x1b6c38480db0929 0xd0c1ba40db8666 0x149426c427d8636 0x9fe000800f04ee)) (q (w 0x16ba14ac39105b9 0x1872151c5b5075e 0x10dc02b42bd875e 0x89c11a854e80af) (w 0x9fc02b86af043a 0x31c289817c80af 0x440d5826b0916 0x4ac2ac82d101ca))) (q (q (w 0x58c1e081450d5e 0x3c02b82a30582 0x600080230fde 0x20ba011c04d011d) (w 0xbe2026c31b0642 0x15e19b82c708b6 0x3960d181ed104d 0x36a0a2c16502e1)) (q (w 0x26206dc3330ca2 0x5963f781630156 0x1b920f6c2c90a51 0x16213fc1d30176) (w 0xa4c004404b8096 0x494280405984e2 0x14cc24581ed0756 0x58c23982c900c6)))))) (q (q (q (q (q (w 0x9c609585590222 0x9c4163c0650e09 0x13441ca427182c6 0x60424580bf05b2) (w 0x744437878b0a16 0x58c09580ad04e2 0xbe60c6886885b3 0x163c293803b0191)) (q (w 0x4302881700c2 0x6942fd87ef04e2 0x16a400086050ab2 0xb642c740c98002) (w 0x15cc2fd87ef0372 0x42ff84b90b52 0x42d485f70ab2 0x430280c90b7e))) (q (q (w 0x6e60c585d08193 0x159a138c3f5093d 0x15241d442d985f6 0xcb61a584e885ff) (w 0x98219ec1d109fd 0x69c31743698182 0xb7c00c820e834f 0x18c0a3401985ba)) (q (w 0x83e2568792828f 0xb7611182db05fd 0xbfe2e583af0b89 0xdde216842510bd) (w 0xb921bfc1cd0b41 0x12bc38f4383868e 0xe5605d88ac8723 0x1d401d853f0bd5)))) (q (q (q (w 0xee0e680d50cda 0xe941d1802d01a1 0x10842138744805b 0xeae18d83748733) (w 0xef62d480010b55 0x20ba1e2c0010a4d 0xb921e3c78f0002 0x110443543d1885a)) (q (w 0xc941a4837487c7 0x106433943f58972 0x1076035807487ef 0x17721c1c4410705) (w 0x1aa423e44238842 0x12521fbc42307ee 0x20e2212c33507ca 0x56a11bc3f1046e))) (q (q (w 0x5ba0adc441068e 0x864172416f835e 0xce418b43f1842e 0x150c1e94317866e) (w 0x6b40f743378a02 0x109e0db82048673 0x2a42078599070d 0x117e0d6817502e2)) (q (w 0xea2232c0010bed 0x110c11880a3014e 0x10d425f44798aea 0x28407c822b08f7) (w 0xfc0b04481814e 0x1c07c80e901a6 0x34e07f80a30142 0x28407c846b08f5))))) (q (q (q (q (w 0x63406940e9814e 0x148a069c581071e 0x14d40e680d31136 0x14e2069c0070a9e) (w 0x1c2c080d30902 0x1c9c11581be81a7 0x15e421d80e90b06 0x29c051858101a6)) (q (w 0x114c19d40d381fe 0x5861a383e281d3 0x149a0dfc1cd0cb5 0x1c23c833b801e) (w 0x114e003852687c7 0x1c29a88cb0a9d 0x160c1e2847888f7 0x11ee2bc800708f6))) (q (q (w 0x3c240c3af0a75 0x34c003847b0ae6 0x29c05086e2890b 0xd5c131448b886e) (w 0xc8c18044bf86a2 0x7c4008824c8603 0x4ac3d8855905a6 0x58c2bd8667057e)) (q (w 0x1ac229847b04ca 0x15ac08281e506b6 0x14d4242853d01fe 0x1c24041e5800e) (w 0xe6c14486a0849b 0xf7c3e5840b08b6 0x15ec2b781cd0cae 0x110423087a885a7)))) (q (q (q (w 0x15fc1fd82d30a72 0x6b40d281ab0b06 0x9441c780ff0ab2 0x58c12687b104ca) (w 0x14f42b581e5000e 0x14d4069847b090a 0xa8442940d3800e 0x98a0f2c4410536)) (q (w 0xb4e25f84411046 0x12fc16981e5011d 0x1c0e281cd0a72 0x12062ac856a83cb) (w 0x226c43d800304a9 0x13ec27781f109a6 0x11ec0b187b10af6 0x15ac24081a50356))) (q (q (w 0x11ee0038535090a 0x34c23d86bf03c9 0x1c29a84850a7a 0x79616282d081a7) (w 0xd64047829b05cd 0xd4c0fe447b838a 0x11ee0e2847b04c6 0x104416180e10d41)) (q (w 0x6ca070c57b0ade 0xb44188827b0a0e 0x5cc0c9811101c2 0x58c2bd856f0ab2) (w 0x79c23d8265049a 0x1afc003853d01a6 0x14c04188a881c3 0x23c04582e70536))))))) (q (q (q (q (q (q (w 0x6ce07f80070692 0xa6e069818b0d81 0x21c045835900a5 0x57a029c0ff000e) (w 0x81425885850076 0xa6c02980810406 0x15dc07085810316 0x3fc07c81c50366)) (q (w 0x1afc003853d01a6 0x34c0a685668077 0x149c01d889b0d7e 0xbec069403b800e) (w 0x113c24687d080a7 0x29c05080f9086a 0x20601d85730002 0x34c00783b305b1))) (q (q (w 0x16040c58080810f 0x34c01d8573010e 0x98c17e849c8077 0x15aa040c27307f6) (w 0xec41b4403b8076 0x14c291857f0143 0x14e01d8335000e 0x14ea070c82d0acd)) (q (w 0x114c1888367054e 0x3820afc03b000e 0xcc414487350d7e 0x93401d815f051a) (w 0x226c03080e08367 0x3860b181c50302 0x38439b848b097d 0x160c1e2853d0882)))) (q (q (q (w 0x14c29c856b0366 0x1602070c0d3000e 0x14c29c80e10ad2 0x34a029c0d3000e) (w 0x38602985770ffe 0xe74144840b091d 0x6ce1f480c10e6a 0x934069803b05b2)) (q (w 0x80e00380e10bd6 0xd1c1ba808106f1 0x15cc043853d0882 0x3fc10185390966) (w 0x15dc01d8281071e 0x3842f580d300a6 0x6cc01d4053800e 0x17ac0c385230766))) (q (q (w 0x1c06980530316 0x122c0af85828103 0x14f43a782d30aee 0xa0411182250512) (w 0x60c03080810a72 0x148c060854f02c6 0x1c0698053030e 0xf8429d40818076)) (q (w 0x30401d80810742 0x17ac0c385230766 0x1c06980530316 0x12cc1a383788077) (w 0xe94415845080a7 0x62c2bc843b0752 0x29c05180d30076 0x1eb41cd408181fe))))) (q (q (q (q (w 0xed41f14087873a 0xec2bc81310a46 0x17ac08280f901a6 0x1142003c081000e) (w 0x67a01dc4bb0312 0x10d439383a509ce 0x1ac35a40818876 0x11040e685388147)) (q (w 0x1afc1ad82ee814f 0x110416b8219042e 0x1ac17540e1800e 0x3e60038219042e) (w 0x3e422187cb0a8d 0x3e607085390656 0x60407fc06105cd 0x1c10b8657081e))) (q (q (w 0x151c070853901f2 0x1c07c83f10886 0x29c35f82ea81f3 0x1c10c821701f2) (w 0x53429140a785ae 0x17ac2a383af06d2 0x85c175843d0886 0x96405386d30432)) (q (w 0x1ac003825304be 0x85c03582e70656 0x104416740f9800e 0x912082c26d010e) (w 0xff2098c217042a 0x5361d483a3026a 0x38607c80e10a71 0x5b423584350bbd)))) (q (q (q (w 0x57e003821504a6 0x5b40af835f0a6d 0x57e00380d5042a 0x964070833b0f1d) (w 0xed4003825f04a6 0x89a070c15f0bd6 0x148c0038217042a 0x10ec3d040e181c2)) (q (w 0x5b625583aa82bf 0x18940c4c0e10f39 0xe402541b3856e 0xec40a580d88097) (w 0x52c19c42038182 0xa6414e82e6842f 0x89e23b87a0844b 0x208a09dc13b07f9))) (q (q (w 0x87422f424d867e 0x10d440942598d5e 0xe04443871484bf 0xe0411c854e84c7) (w 0x86211cc28b0546 0xef42dc429b8ede 0x16bc40885b4859f 0x139c2dd81cd0e3e)) (q (w 0xb3c40085a3086a 0xb3e21a8449087a 0x12bc2dd84310b69 0x12d42dc84bb0b46) (w 0x8fc3d042d3859e 0xa4c0a642d98e92 0x33c11a802d048e 0x12bc2ef82d90a9e)))))) (q (q (q (q (q (w 0x10d41c082f90876 0xb3c25a82d30b5e 0x8841ec87d4819f 0xe0421a82f9019e) (w 0x153a067c2d30b5e 0x1a7c224414d80da 0xb3e2dc84a90872 0x1c92169c4b70891)) (q (w 0x146427e879708b6 0xcac3e542d98a2e 0x7342d780f90ede 0x16ec34f87f70c36) (w 0xef416785b5087a 0xb4c2d140f98b72 0xef421e869f01f2 0xd940f940f98b72))) (q (q (w 0x1ccc22542cf892a 0x62c2db84b10872 0x77410542d38b6e 0x82e0c585b683bb) (w 0x2ce0e881d30165 0x15b421e88590b55 0x3e421a8743089e 0x82c16985bb0b6e)) (q (w 0xb4e16c80868417 0x16dc10580cf0b59 0xbe61ee873e8417 0x105416283950305) (w 0xbf6035882285f7 0x121a19cc56b0d45 0x734059433b8cb2 0xa4c147833a8167)))) (q (q (q (w 0xbf621e82fc851f 0x231a194c25b0651 0xcac3f4433b87be 0xd963be87b286bf) (w 0x52207fc0ff037d 0xef20dfc35306b2 0x11ac07c85b70472 0xf743f3856c8473)) (q (w 0x9c6220827086b3 0x1a8c1de81bf0fd1 0xda61de856b037f 0xf540bb84291155) (w 0xda62d18369086e 0xe6123803901c1 0x15ac1de8327037d 0x1a8c17341bf86d2))) (q (q (w 0xe861ad836980d6 0xef41ac85bb0ad6 0xce619c83bc8747 0x154c0a482b50071) (w 0x212c2ab83bd0672 0x16d40df8461086e 0x212c2ab805f0472 0x16d40df8461086e)) (q (w 0x1fc0ad40398472 0x15ac01c85ad02c2 0xe044264039877a 0xfe41fe84430462) (w 0x16bc0e6833a80ff 0xcac07f82230462 0xe8c01c85bb1142 0x8e41de85b5037e))))) (q (q (q (q (w 0x3fe23383028073 0x128408d81390da1 0x73406b411b88c2 0x5260c6859e8273) (w 0x39c1d4823f04bd 0x38e21d838101c6 0x14ea025c2b90095 0x1c2bf40e781c2)) (q (w 0x163c0008590800f 0x1804000861082b7 0x88412187d482c3 0xe0421d8749046a) (w 0xa3417883ec837f 0x124c248812307fe 0x9bc235877103de 0x6b436184570f72))) (q (q (w 0x7be0c983188247 0x98a11cc27709b1 0xd040b6423f871e 0x98e1a982fc82db) (w 0xa3a0bbc43702ed 0xee419b427786ae 0x7be1dc81ee851f 0xbea040c3810101)) (q (w 0x22ec12242118422 0x1d4073802b056b 0x190215cc043030e 0x39a17dc59f076a) (w 0xae40078239046a 0x39c01e82b48573 0xebc31542b58572 0x172c1da85888573)))) (q (w 0x964145800e85fb 0xad400782fb05fa 0xae4320428b8002 0x8d417f82a304b2) (w 0x1abc073821d048a 0x10c00082b5001e 0x2598516 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,1769950938648330244),(3,163),(4,119860593524871),(5,13960265863),(7,66527433515093),(12,262474119405294048980687765580),(16,122060220211335),(17,999912929481638033),(19,122059146903687),(22,9076870067985174610088),(24,508963938873499696),(26,12349218951),(28,2072628),(29,136904298733737),(36,76774316681907169584611469),(37,112709673779335),(38,1139534415615606868),(41,1148541614467711169),(43,572007736318550042),(44,1076480171736342663),(45,3837138962656239214599),(47,16980222097),(55,136353871487096),(60,1148544912465641617),(63,139654017507534),(64,1121523315909181606),(67,98531513050719486512644174),(70,1148554259522396280),(74,292768064666509353),(76,17614035677211269466238532514847277060),(77,140204712927420),(78,1099002567651262600),(79,26643054691),(80,572019281996005417),(81,15101255878),(82,9224480056518695895195),(83,118206493499457),(87,563017030140862524),(88,1315075283132653572),(89,4685950410921437724716),(91,11544101029),(94,4169432591651031081001),(99,178125984538628),(100,1144053409075953751),(103,16711950388),(104,95668787273862),(105,1573027),(107,436884902143926289),(109,1040401339421220926),(111,1135030815786934396),(112,1097841),(113,1121523313224786057),(114,42041906573280111658965842854001745953),(115,134),(116,262472306053458114634320543810),(122,1806001728584532012),(124,16711122996),(125,140204713124084),(126,468412297619251205),(127,77380661402825826122817742),(129,549493036447842323),(130,54168272163194087940543309825207550029),(131,4169432579004164341805),(132,102266259734690),(139,633902378396380561943999946914),(141,633902378470275654318923940002),(144,57181517258799),(145,38388006918186353922916405),(147,3355828239),(149,434212),(152,10872750214),(155,8302021206160155213958),(156,572010483352412177),(157,139654017433743),(159,1035947774888738918),(161,62126769430560),(162,4027015221),(163,1787976885251268612),(164,1135044007711178792),(166,14429642804),(170,869296994543485073),(173,139102583586856),(175,9187519004479382159494),(176,139104865665144),(178,2150150837085292667578302660231172),(180,140754468946125),(182,140204712927451),(183,562979093835259945),(187,16980394189),(189,1153061705292939448),(190,1819512527936544812),(194,140200551743650),(196,119860593524870),(204,1148555360443572417),(205,262463237818372264577114095620),(206,1153060607593136290),(207,139654017376430),(208,572013781887393833),(211,66527634661417),(216,37480611406061045989883941),(217,123709689569486),(218,1135026966690889852),(219,106115557081250),(220,1144051206965936192),(221,311994441502579288907440308268),(222,32039670540121858879045636),(223,136904701485191),(225,279808000370424893023302664236),(228,4686017992406793510960),(231,37480611406061045989883948),(235,106115691282594),(236,544992182982221832),(237,9408979022452780179644),(238,9445881489759491457186),(240,81073589989720068),(242,6174711827),(246,6308945939),(247,4021678473083544305710),(248,14905446628856040955950),(251,127008694263970),(252,56630687973383),(254,122060489080982),(255,1153061707238989974),(256,140204444541135),(257,508963387104108580),(260,572025877991931983),(261,12952993844),(262,4685981960860726591535),(263,1148557009174118593),(264,262468981064588178354757353476),(265,139104932913377),(266,13221773446),(267,4612194960923569856553),(268,14161297542),(269,27381252195),(271,1468220762757849094),(274,131406069620886),(275,9076838540037124849815),(276,140204444491960),(277,17114833145),(283,1148544913740849359),(284,126455112474729),(285,1117016417612955768),(287,136905171460222),(289,1067465824917815432),(292,9335151509363719110844),(294,1108009218089869462),(295,15053020595190753755202),(297,13758644358),(298,10773191302162571132932),(299,1099008066618491048),(300,8120885333),(302,554003234286264358),(303,136904701411492),(304,4685981958661636603942),(305,16711901399),(312,77380661434342776170356898),(314,981897982156013608),(315,1153061706769506511),(317,123314344747336099095494722),(318,140754468741339),(319,69822545518633),(321,508966138500735047),(327,4575283464424686731308),(328,140752589652175),(330,4095650118955552137298),(331,14831771733),(333,122060220817570),(335,37480611406062145702838309),(344,56628405936150),(350,1008872844031746144),(355,47832111587335),(358,1144045710280605832),(359,38387453493360987906490416),(361,1416251146015577968656245512340924377781076034),(364,6632662411320140293001569326694466),(366,74357461319927496484380722),(369,1148541614803132566),(371,122060220711062),(374,123709488226454),(377,3911115110478942609412),(378,6376087637),(380,131400163369054),(383,1035933475532513344),(384,15101313229),(386,9224385468831423414426),(395,2576128491969815615467284274446402),(404,1135030266232430796),(406,1148557008704381135),(413,4685981958661636407358),(414,14905541226988338266156),(428,118206023721012),(431,14430027871),(434,468430992672440327),(436,14899929250),(443,127007754363015),(447,1144006668691431464),(449,1148541614467727558),(451,15839297700),(453,9408965512751395758175),(454,342311506039324676),(456,140204444541153),(458,262463237744544753136515039236),(459,4501505510174120886311),(460,135802438254779),(463,77380661294670157846200361),(464,17114521762),(467,130857387475110),(470,69827176546369),(475,16644235384),(478,16980295732),(480,7181320242),(481,105561505751093),(483,1139530566855147724),(488,1108010317802823878),(489,1639378441399271468),(493,138554371571884),(503,4686026999605779816518),(506,139103322169537),(507,77380587570808036982833302),(510,139654017433774),(518,68726725247061),(526,14429913224),(529,138003139313814),(530,572019281593229374),(531,9445602264933327028386),(536,572025879736934465),(547,36876001003375281740070918),(550,75564874335436931207626914),(552,17181909176),(562,139103254085719),(566,563017579091345469),(569,2576128482901506729126833940480006),(572,15503482966),(575,21104030009139818081447655068085469228),(577,1153060608667254972),(591,9445881522749001294014),(593,1153061708313116862),(594,131401304367238),(613,1751958533056086060),(614,572019281996005441),(615,136905037201604),(616,1823994134176776196),(617,3318039),(619,869299194036617277),(621,3318025),(623,1143983031137607732),(624,3350807),(626,3318043),(629,3318049),(631,3252517),(632,8523595835),(633,3557105669),(635,1769972931565568044),(637,1783483730447679532),(639,1819512527466643500),(640,1842030525603495980),(642,77378373754336014845100177),(645,69825297096763),(648,21103746035596512793178755023663218732),(650,16912670844),(653,77078245480481431733387414),(655,563003285440045109),(657,11275386920),(659,1097812),(661,4686022496006420889679),(662,4686035998007666155573),(663,140202632241302),(665,5838782483),(667,16912531580),(668,17046749310),(671,16711491734),(672,200665972908036),(678,15033483360),(680,37783101318059662709923844),(681,140202431144134),(682,1117012568181407864),(684,491573),(688,1148555359436939457),(689,68726725247027),(696,2535563671855448907461402672087084),(702,1139532215585407016),(723,46733808074805),(729,1153027619828400290),(734,9445881522749001416894),(740,139100905914530),(746,69825498669118),(748,123314603042287727034376258),(753,16980336855),(757,16644096120),(759,37480722203628425615786028),(781,136904701567144),(806,69827377741886),(810,1523891),(816,4161183766),(817,1148557009912430812),(818,6174728277),(819,1148539965200285846),(820,17114521810),(821,1237076),(822,101712879157288),(823,1157564209166024768),(824,1157562001754161216),(831,1148541614937571521),(832,140202833838273),(833,4464621033075656753200),(834,122060220252295),(835,1157494381789249600),(836,1108012517094514854),(837,127008023134358),(838,135255031472338),(839,101712879058984),(841,15101255815),(842,69827377741889),(844,3173137230899041058820),(846,136905774579798),(848,262470492037476332793191841836),(849,14430036130),(850,1153061705292906672),(853,1148541612990840974),(854,13758939272),(856,140204713124024),(859,53332421550148),(860,468430992672604201),(862,140754602959056),(863,1237078),(865,69827377725500),(866,69823350849574),(867,16712122552),(869,4026966052),(870,9224322400842373619866),(873,981897982156210240),(874,8523227183),(878,140202498285778),(882,4161183782),(885,69827377856604),(886,69823350874150),(887,12818202662),(888,17181909238),(889,1148555905367113890),(892,572010484829167686),(893,563017029805252677),(896,1099002567651074212),(897,9335178535359059820717),(901,108308070047826),(902,9445881522749001547966),(903,3557081110),(904,508942496047636512),(909,68725986992210),(910,508960090381361169),(911,17181909223),(912,123709823836368),(914,572024230469492830),(915,136904701427878),(917,127008694296791),(918,314470321470415540720478142508),(919,572019281995808809),(922,495453140528185385),(924,12349399175),(926,140754468741325),(927,69827377872990),(928,140752589668571),(929,16711999672),(931,126452360929364),(932,1108012517093875847),(935,1148541614467629206),(936,127007552766087),(939,79170474745897),(945,69827377872958),(948,1153061705292939440),(949,508960089911697440),(950,4685981960860727042128),(951,14899929223),(953,38085074315869460290191404),(954,118211393142934),(955,9408965508355497582782),(956,69827176046639),(957,90713736257586),(959,8523702366),(961,1157494381789184064),(964,118203875909655),(965,69826370846779),(967,981902380337037398),(968,1139547059999326328),(970,122408425186410819356295234),(972,122609975935060),(974,119860593524848),(975,113812742217864),(976,9076838540037124849798),(977,17181958393),(978,792713258406576263),(979,139654017458350),(983,4132561606656395673604),(984,56629211316271),(986,15089914069593136472110),(989,17181712591),(990,572025879736934494),(993,572025876515299376),(994,4169450606599229276177),(995,14161297545),(996,12349145223),(997,572019281996005438),(998,14429511775),(1000,16577495204),(1002,136905037242564),(1003,16712057063),(1004,1126036811544150194),(1005,1121520017173348545),(1006,135254830145746),(1008,67076786634805),(1010,140203236540623),(1011,15973802199),(1012,14899929286),(1013,15906177189),(1015,67),(1016,1153061708313141438),(1017,127008492937378),(1018,9335178535359059959996),(1020,69823350931504),(1021,140754200461543),(1024,16711950529),(1025,76775866384068991396659335),(1027,572025878663061569),(1030,127006747459719),(1032,572025879736934462),(1034,1153061706366836926),(1035,69823350874134),(1036,139104933036257),(1038,17181909185),(1039,16711868600),(1040,135254628819094),(1041,1108007568822427798),(1042,508960088569397265),(1046,12349415574),(1047,119860593524820),(1048,1040453574143000726),(1053,15053034108739421585474),(1054,314468809833471633322033012780),(1061,626473226744648405331644784657),(1063,121502545199184),(1064,9261373532570748764310),(1066,1130538761300140182),(1067,572024229798355023),(1068,572025879535558743),(1069,68725987008597),(1070,563017029469773901),(1077,9408979023553500029150),(1079,4094124070),(1083,508963937866604583),(1085,1252047979570151442),(1088,2576128491667288936085707345477676),(1092,1008926177124515936),(1095,69825901010991),(1096,77380661434355422500454590),(1100,32040297801484556246286402),(1101,56629010014249),(1103,68725651284021),(1105,8389091381),(1107,69827377856572),(1108,123709958094993),(1109,9335178535360133824705),(1111,8523726907),(1112,508942496182009897),(1115,4169459613797343174701),(1116,508967238012370989),(1121,262474118076930293647676858374),(1122,4612235519711716900941),(1124,17114833121),(1125,8389140533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507005,get4 s2507005 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507005 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2e160830d05a1 0x62214ac2950e7d 0x1dc02b418980fa 0xf0444c841680af) (w 0x229c08986ca80ef 0x9642e04113835e 0x1532151c5cd0b7e 0x64c0c0406d80da)) (q (w 0xe043444195832a 0x42fc42b58886 0xacc09f42b98c12 0xae419285e306e6) (w 0xd1419f813e85f7 0xae217dc2b905f6 0xbee17d83010692 0xa1e14382850e7d))) (q (q (w 0x6d217ec35503f9 0xb7417043038646 0xb86416859e85bb 0x173c32488170b71) (w 0x1842cf803b0452 0x1e8a01dc14905c2 0xd0c3a04149895e 0xd3418142e181be)) (q (w 0xb841bd83790686 0x214027804885c3 0x1f40fe81a30112 0xadc15d85370ab2) (w 0xdc425d84af01be 0x3e428a82e106de 0x91c11a85368093 0x12421d86c700e6)))) (q (q (q (w 0x12444d862a8093 0xd84338803b039a 0x3e417084af0c92 0x126338871e8077) (w 0x1912027c07d0609 0x1f601d807384b2 0x943fd849b011d 0x14dc11a82270752)) (q (w 0x1f5c1c084350872 0x12643fd408580e6 0x1cc3eb8435010a 0x18ac1d88640810b) (w 0x1fea047c59f010a 0x37e039807d0982 0x37c15dc18b0e85 0xec431580df886a))) (q (q (w 0x167c039808f0c82 0x122406f8072811f 0x21432440df8c56 0x16e2042c0df0c56) (w 0x5f40bf40df8256 0x2ac0b186370b9e 0xb862f680ad09a2 0x1144343833304c1)) (q (w 0x18c17081e70316 0x7e4060808f088a 0x1cc160807d0c42 0x58c06081830b3e) (w 0x16e404280df0b3e 0x145429f407d8c82 0xbba039c07300fa 0xb2c2218353044e))))) (q (q (q (q (w 0x21ea042c38100fb 0xb14127883d09c2 0x101a047c4150586 0x39a06fc3670716) (w 0x137a015c0750056 0x168c07c832b06b6 0x168a0fcc4450416 0x3e4222820b0d2a)) (q (w 0x5360a682e68417 0x8cc03582190ccd 0x5360fc856b029a 0x16ec10586a306bd) (w 0xca20a6c56b029a 0x216c2d541f984a2 0x3e406785ad029a 0x1fac3ea40cf8b52))) (q (q (w 0x7bc23a40f984be 0x1c0a0a6c4570dd6 0x118426241ef886e 0xd9c13484708417) (w 0xb1443d424f8626 0x10541684251882a 0x5e422342c382fe 0xb7c104864d00ca)) (q (w 0xb0419986f9052a 0x115c06785b7001e 0xe42dc85ad0b52 0x7340e9814c80cb) (w 0xd643b1414d8622 0x16a403285ab029a 0x1962d680390b72 0x16a20a6c08f072d)))) (q (q (q (w 0xef42dc85ad0622 0x19942d4417985ae 0xafc168417982f2 0xc4403285bb0cd2) (w 0x16a42d680390b72 0x16a201cc1790b56 0x33c2db85ab04b2 0x33e12d80fe80cb)) (q (w 0xe42b586a30145 0x9f43c7403980ca 0xa241cd40658e7a 0x5e613586fa81ff) (w 0x96e1a0834b0f1d 0x9ae21f84670941 0x62144c3ef0e49 0x1f2200cc3330412))) (q (q (w 0xa560738209807a 0x1cc301418b8316 0xd4406742df8c26 0x442d8072819f) (w 0xc0e34980e685c3 0x4ba027c343009d 0x49c1f580c30242 0x1b54097412183a6)) (q (w 0x74c09383eb0186 0x49e00085fe8187 0x6040ca81250361 0x4c1c6412f8306) (w 0x39c162826d0022 0x4ac38d840d05aa 0x443d741958622 0xc16095840d05aa)))))) (q (q (q (q (q (w 0xc6632081950bfd 0x21bc45788570299 0x44406181b1032e 0x1e0c23081688223) (w 0x18bc0f381110c86 0x994093846b0bca 0x108c20f87f4829b 0x53431382310d16)) (q (w 0x79c193812f00c2 0x49c307846b0c5e 0x58c09585590346 0xcac3e882e8829b) (w 0xb5428582bf043a 0x30c18781b105a2 0x2a430785e50222 0x18bc0b1812f00c2))) (q (q (w 0x166c13f81b08223 0x39c19583770a16 0x444313868b1062 0x18bc003812f00c2) (w 0x4ac2ac860f02c6 0x1e72088c12708d6 0x39c11982710aa6 0x1e0c00381270c1e)) (q (w 0x79c0a681110c86 0x208a088c5ff08d6 0xc62097c44106a2 0x8cc07341118222) (w 0x183c12c85fe829b 0x28c3074169829a 0x17fc30e816904b2 0xe40c5863f0222)))) (q (q (q (w 0x44611c800e8147 0x1812081c1670205 0x20ba0b3c61504b2 0x17e20b4c78f04b2) (w 0x181a0cbc60904b2 0xc4c23f421d88ca 0x1e9c00580d084e3 0x10ec0168081033e)) (q (w 0x2e38f84af0702 0x1882040c3db04ad 0xc94241403b8076 0xafe0c6874281a3) (w 0x57c09a801f0599 0x1d0a00fc3810e4e 0x58c0b881ad0372 0xe430a800100e6))) (q (q (w 0x38c06582cc826b 0x8fc363861b056a 0x181421d81350462 0xe9c02c82468197) (w 0xd6c3f940e3848a 0x2460528090826b 0x7a0dcc8010c0d 0xe0421d802d033e)) (q (w 0x67e337871e805b 0x20411080b704bd 0xe04005c00b01ee 0x7342e1819f086a) (w 0xbf444440818196 0x8042a681bf00d2 0x714040839100d3 0x1a2040c2bb057e))))) (q (q (q (q (w 0x122438f823f0936 0x20404a803880d3 0xaec2e182bf0b26 0x67c0d68038833f) (w 0x20c20cfc2bb0b86 0xe941ee84950656 0xe437680b90702 0x10ec232860700da)) (q (w 0x67c01d85c30196 0x20415d80d300d2 0x2405383c680d3 0x6b404a406d8642) (w 0xec46580388103 0x2a053c0690426 0xafc1c0843508d6 0x2e053804900d2))) (q (q (w 0x1262e080010b7d 0x1b4c07b83d504ad 0x98c035822507fa 0x1f5c024822b0866) (w 0x1a615f85cf0702 0xd8424484c10e3d 0x29e005806908d6 0xc44160870b01f1)) (q (w 0xafc2e0800b0b7e 0x12643f9406980d2 0x32c06987d70e3e 0x1dd2034c069014e) (w 0xaec03440a780d6 0x1e6117807880d3 0x1d42040c1cd0101 0x85412f40cb8e92)))) (q (q (q (w 0x1dec03481e701a6 0xe40b181ad0196 0x3de1c080690876 0x125c24d80250121) (w 0x1c9c0af82270932 0x3e43fd823d0982 0x3dc21a83810fae 0x2c1b082bf0876)) (q (w 0x186c235806903ce 0xafc30d4025857e 0x9411582de8123 0xe040bb40918122) (w 0x3e61e381b481ef 0xa6407c81770981 0x1f5c30d871f003e 0x2c1b082bf0702))) (q (q (w 0x244012806903ce 0x118c32a87d88017 0x2c16f802d0202 0x86415f8091004a) (w 0x79c069801f046a 0x1f5c0348091057e 0x46a005c2bf0c36 0x24070401f8952)) (q (w 0x1d2412240098f3a 0xa40714025846a 0xc74004401d803a 0x89c17340298646) (w 0xf2c3ca402d87a2 0xc7c193800880d3 0x102413381c28123 0x4d428d40d38806))))))) (q (q (q (q (q (q (w 0x77c03584410ace 0x148a070c5a106b6 0x38421582ef004e 0x11040ef835b00d6) (w 0xb842c740278b42 0x9e01380e18b22 0x8a071c6610071 0x2054014402386ba)) (q (w 0xd3c25983790d02 0x1684013859303be 0x29e11680a6804f 0xd9a07cc83d0c99) (w 0xb2080c287066a 0x1fc14e84430462 0x62c2ce82390fce 0x1652016c0270912))) (q (q (w 0x62c2c4800b0862 0x1d208dc59f0b36 0xd6c03585230042 0x8444f868e8043) (w 0x1624222811b0b42 0x167c2c783110316 0x1a8c3ba402181c2 0x3862b3882104ea)) (q (w 0x46e1f38779080d 0x9da026c7bb0099 0x19209ac0530966 0x19625c83250522) (w 0x57e0c386bf1059 0x1244326828d01d1 0x11bc2ac419f88ae 0x15c430783b50a56)))) (q (q (q (w 0x74c0e880390226 0x57c2c885d70c16 0x17d403282df08ae 0xd841868315033e) (w 0x19416f85d70c16 0x182c05941b58bea 0x6d423a86eb022a 0x2ce03282df08ae)) (q (w 0x4ac05680c705a9 0x744265850d0166 0x11d408a860b03a6 0xf2c0af859108ae) (w 0x17d40da86eb0c1e 0x1542059c06505be 0xf9416a82f501fa 0x2cc248864d07fe))) (q (q (w 0x6d4375860f076a 0x17d403282df08ae 0xe2059c15f0b22 0x31e03282df0352) (w 0x134c2fa825105a1 0x57c2c880bb09fe 0xb0c06381150c16 0x158430440c78bea)) (q (w 0x158c22a817f0182 0x19416f80c708e2 0x2cc0b3815f0b22 0x59c03082e2818f) (w 0x38c06383070166 0x38e2ac8038818f 0x11b43f040c7818e 0x4ac04f80ad0422))))) (q (q (q (q (w 0xe406081af09f6 0x19416f860b024a 0x64c0af85910bea 0xe2032c0c701c6) (w 0x196032818302c6 0x14bc25281b70a09 0xd3c35584a303fe 0x18425985750026)) (q (w 0xb4418386808027 0x2cc0b3806500ba 0x13cc34c405d8bea 0x19401c801300ba) (w 0x2cc0b380c7038a 0x4e2eb815f0b22 0x10fc253820b0945 0x19615981b280bb))) (q (q (w 0x1f92059c35b0fd1 0x8c422182e5085a 0x38e05185ca818f 0xc12039c00100e5) (w 0x115c18882d502f2 0x60c1b2869881fb 0x19fa092c415058a 0x14e1a3805304e6)) (q (w 0xb4416a826d011d 0x6b4068861282bf 0x1a7437840d18346 0x18441b081b882f3) (w 0x58c36281788307 0x2c30480c10072 0x183a0bcc5c10b22 0x12bc30986150862)))) (q (q (q (w 0x60c2e08179096a 0x5e6308800b0c12 0x170425a84310c25 0x183c30a81b908a2) (w 0xd840bc818d0452 0x5e6308800b0c12 0x60e30886bf0a7d 0x12a434e86f10c21)) (q (w 0x30437686110c2a 0x1644308800b0c12 0x147c30941b38306 0x17d40bc86070366) (w 0x104409241b38072 0x6cc40e85c0824b 0x1a437541b58c22 0xc440b784ff0e7e))) (q (q (w 0x226c44781d10bea 0x12dc30a861307be 0x182c0b181b50962 0x17040bc86070bae) (w 0x60c2c8860f0366 0xe4308800b0c12 0x4a409686e480d3 0x4c0ca8606825b)) (q (w 0x14240ea418380d2 0x68c2ac40f581ea 0x50409684068367 0x60c2fa41b5876a) (w 0x12b40d982048307 0x18540ef81830c26 0x88c39741838072 0x6fe05482028373)))))) (q (q (q (q (q (w 0x87a00fc439003d 0x100414182ab05b2 0x22aa0eac3af07be 0xfd42c981d50792) (w 0x1c9414484550036 0x62c2ce83af04c2 0x6e2c8858b0b2e 0x16220a2c1a50289)) (q (w 0x167c21b801b099a 0x166c2c787bd00e6 0x7562b383a08037 0x163c1c781110b22) (w 0x3820ffc01b0b42 0xf5413a40e180d6 0x56c331835706a2 0x167421a8021003e))) (q (q (w 0x6c2d0856703fe 0x164c1a38300803f 0x38400d85a1003e 0x38600d85a10882) (w 0x164412c81490b39 0x168400f859301c2 0x1b2a00dc58f0036 0x200c342401f8216)) (q (w 0x8c403f82a10f42 0xe040ad84430fce 0x1f9a070c0270912 0x3842cf802705f2) (w 0x42e12c859081c3 0x163c005859d01c2 0x2c085859c81c3 0x16406541ff8b1e)))) (q (q (q (w 0x110c1c08523004a 0x16540ff80258fce 0x7fc118807d0036 0x6e00d85950702) (w 0x9601282310109 0xf7c08d887704b9 0x624035813680b3 0xa04349830104ea)) (q (w 0x3a400d832b1152 0xc4418a82f10b26 0xb5c00d858b0b2e 0x1ac0fe407d8b1e) (w 0x714195872100ca 0x74c27f87950b26 0xf7c46288110326 0x11d408a858b0b2e))) (q (q (w 0x1f42cd86eb08ae 0x1f601285950036 0x13dc2058517010d 0x972042c78b0922) (w 0x412043c779023e 0x140414785171076 0x1c842c940e989ee 0x54415282af020b)) (q (w 0x3a428181c90802 0xf7c2c588af09ee 0xdfc2cb82d70b1e 0x122416b8597010a) (w 0x22bc14740e987be 0x3a412582850802 0x22dc01840e987be 0x10441684031850a))))) (q (q (q (q (w 0x46e1ef836305a6 0x43c34182a5020a 0xb5c2c58597079e 0x4162c783df0062) (w 0x1c842c982ab0235 0xc40828401054a 0x163c16b858b0b2e 0x74c248403187be)) (q (w 0x72413485ef05ee 0x3a402c8087050a 0x166c2c583df0062 0x1f401285950036) (w 0x1f72012c0250472 0x167421e801b0656 0x1f3410c4025804a 0x9600d8567004a))) (q (q (w 0x6c19585670535 0x6e01285a10cd2 0x164a012c58f0216 0x942ce80210292) (w 0x166a010c01b02b6 0x16542c780730862 0x16740c585890016 0x164401085a1004a)) (q (w 0x5c330401b8036 0x201c03940178dca 0x14b42be859e8043 0x164400d80a70072) (w 0x1ca010c58f0042 0x163c2c880258a3e 0x842d081d50072 0x6c05380908043)))) (q (q (q (w 0x104438d40318b22 0x16541ef885705a6 0x1bac03f83cb0fce 0xc42cf81f908ae) (w 0x162c2cb8591005a 0x166c1b0801b060e 0x842c480270912 0x384088402d8b1e)) (q (w 0x9c2ce802d0666 0x163c01085890316 0x163c14b801a8043 0x9e21e88188037) (w 0x6c2c886930a45 0x1b200dc0210b26 0x400940218636 0x192016c00102f2))) (q (q (w 0x13425c837b04fa 0xb61fa802d0972 0x48a018c1870035 0x44c19e404d839a) (w 0x430a406d83a6 0x147c2e8407d8c0a 0x8c41c140878c0a 0x156c000855c81c3)) (q (w 0x416222806881d3 0x42e23084ab08f9 0x2f4060886f039d 0x127c208843f0572) (w 0x76c183809105a2 0x4ac0ef80ab086e 0x12b4235860b0ab2 0x183c1da85f50382)))))))) (q (q (q (q (q (q (q (w 0x3c400d40bd83ce 0x43e13c824281e3 0x23a088c4790261 0x213a047c7ef0202) (w 0xed400741018656 0x47e1d7800e8237 0x442076c0ed0035 0x64c3c5411185ae)) (q (w 0x4de1e5876c8263 0x5461868315033d 0x96a0adc0730bf5 0x11040674179868e) (w 0x31e1ab80c6819f 0x6ea0c3c85d00e5 0xa2c03941898776 0x176005805c8327))) (q (q (w 0x1a620b2c0ad02c9 0x65401c419f8fde 0x6360c6801a832b 0x6a0abc1570035) (w 0x54c00d415982b2 0x5760ae801a82a7 0x6a01fc03f0035 0xdc00d40438086)) (q (w 0x336066801a806f 0x6a05ac0b50035 0x3ac00d40ef81de 0x2de06a80b68037) (w 0x3e206ac0d5031d 0x46405b40eb8efe 0x2de21a84cf0712 0x10d421e818d089d)))) (q (q (q (w 0x17205bc0b701f3 0x171202ec1e307e6 0x2c208cc00b0316 0x132c03384ed0006) (w 0x7c40d281ab09a6 0x604062817102e6 0x39a001c16302fe 0xe0403f82930196)) (q (w 0x672033c4430fce 0x127c10380910266 0x1dda03fc1c10e1a 0x1ae41ee84130dde) (w 0x1b1a058c0c10e6a 0xe9a062c439031a 0x1d2065c235019a 0x1ce407340758086))) (q (q (w 0x1cc3e1813d01de 0x31401c86230bee 0x10c0c6818b0b86 0x62c36285c2818b) (w 0x314060803902c6 0x1882062c00b0c2e 0x170c11580ef9196 0x31431180390316)) (q (w 0x4ce00785f6818b 0x17da015c02b0751 0x2a4076417f8236 0x4409540ed8256) (w 0xc407680388303 0x3342a640ed8086 0x6a40b240ed81da 0x187a0c7c12b0ab2))))) (q (q (q (q (w 0x187407680c502fe 0x31415e861e81db 0x187c09980ed0c2e 0x87407740c5818a) (w 0xe406285c305ae 0xde01b87a4818b 0x22076c02d0b7d 0x422029c0cf00a6)) (q (w 0x81c23483f302ae 0x1c02067c4a10946 0x241f98109016a 0x9ac251841b08d2) (w 0x4ce1c080070942 0x4720bfc13500a5 0xe1208ec04502b2 0x2d621b83d7016a))) (q (q (w 0xa062c0c50c0d 0x434083419d83d6 0x128422a80ae820f 0xa3a086c1c503d6) (w 0xf7420088b904de 0x7140e381cb094e 0xbec31541bb8656 0xc40e0817a8393)) (q (w 0x77c213417b895a 0xc425981dd02a6 0x75600383a08397 0x29c035812f0011) (w 0x76e0b18254825f 0xb520eec0610a35 0x60414786b701a6 0x13ec27787ef03b6)))) (q (q (q (w 0x34e3b581630f62 0x3c06981e90005 0x6ac0b187b1035a 0x58c3d8819d034a) (w 0x18242ac800f0c16 0x34e00786070c1e 0x9630e80250c1d 0x185c15c851f0c55)) (q (w 0x7540698025075e 0x6b404d82de804b 0x942ac809b8346 0xb842e1402583aa) (w 0x9415140d38b82 0x22012c1d5088a 0x472011c2fd0046 0x19ac011818507ae))) (q (q (w 0x68c003812b0152 0x212c2ad805f0ab2 0x180c21b84610bfe 0x942df88cb0bee) (w 0x17e46586028047 0x8c01285bf1192 0x4761d785fe8047 0xe401285f90046)) (q (w 0xc4021841c8047 0x47c0c18023004b 0x8c01880a30912 0x941708608833b) (w 0x676011819d0c2e 0x12cc12c817f0025 0x135a0bfc023033a 0x3c405486cb03be)))))) (q (q (q (q (q (w 0x185c08f860681e3 0x68e12c8012833b 0xfe0ae803f01e1 0x37a0aec17b0045) (w 0x6441cc81c30616 0x42420383cd0796 0x1f140ef86f3036e 0x4f40ab8153055e)) (q (w 0xc401f80f10ab6 0x180c2e980070086 0x28c2fc83af02ba 0x5fc2fb817f0046) (w 0x8c00381ca807f 0x442011c039007e 0xfe15a80cd0086 0x154c06386ad0011))) (q (q (w 0x31e01182310086 0x61421785c90899 0x2436e835500ba 0x118405a81770122) (w 0xe0428f87e505be 0x31c0628023000e 0x86205ac0c701a6 0x8c4070874f003a)) (q (w 0x5dc0b4401d8e56 0x232c16f40d382da 0xe043f280d301bf 0x1c01180b5003a) (w 0x111405a801d0546 0x60a00ec023000e 0x31c01880c505c2 0x4ca05ac01d0912)))) (q (q (q (w 0xd1c1c0823703be 0x2d40d1843f0966 0x7601c8023003a 0x149a045c66b0115) (w 0x1ec0454035806a 0x17400381850212 0x11401b852680f7 0x149a01bc07b02b2)) (q (w 0xd5400480470096 0x8c00e8079006e 0x62441d8404806f 0x71c0d587b50662) (w 0x50c0fa836b06da 0x24c0a782af104a 0xe3c24480370ab6 0x17fc2e985fb0046))) (q (q (w 0x16fc2fb80c70bea 0x3342934037803a 0xc402183810056 0xdc00e8023087e) (w 0x33a01bc8c90057 0x77c0cc86a5022e 0xc4259843f069e 0x8c003805f0b7e)) (q (w 0xe400e80370056 0x212c26d8032803b 0x2b400a843702fa 0xac410181d90156) (w 0xed40ea82b91136 0x7423081a70296 0xd6c0e281dc8057 0xce44d82b10882))))) (q (q (q (q (w 0x7401586270c1e 0x872015c00108c2 0x118401586170066 0x2144250402b803a) (w 0xe7c0e280610446 0xce220889b0562 0x6b410b810d0e21 0x11041ad80330c56)) (q (w 0x79c222802b098a 0xb7a019c01d076a 0xce01580330a3e 0xac019851f0c81) (w 0x1702015c02b01de 0x40ea8033817a 0x2c2000c01d0056 0xba4173842b0446))) (q (q (w 0x1841ad80378882 0x11600e83b50562 0x110403588550a35 0x1714023c35b03be) (w 0x492022c02b008a 0x1fbc095871b015a 0x18241da811b0182 0x7408d804505be)) (q (w 0x601580e30002 0x18742e180470339 0x14a000c02b0002 0xda015c1350966) (w 0x41a382b100c2 0x18aa01bc01d0766 0xac2e282fb1196 0x342015c001006e)))) (q (q (q (w 0x71420188b10792 0x52c43585bd07ba 0x26c0cd40378956 0x80c00a800d0156) (w 0x58c15887b103b2 0x175c30585c10296 0xac0d181970c1e 0x600e800104b2)) (q (w 0x3600082310165 0x2ba00ac1070ee5 0x22015c1a908b2 0x1b34084404581ee) (w 0x240f786dd030a 0x172403c80f70122 0x3a405e800700ba 0xcc1da84371096))) (q (q (w 0xce2308607003a 0xcc1ae83550089 0x11841c08437014a 0x46c0068001087e) (w 0x50402d4033803a 0x1b9438780f5033e 0x58c279816f072a 0xc440f2851f0056)) (q (w 0x175c244803305be 0x46c00686070c16 0x42a019c01d076a 0xdc0bc843707aa) (w 0x1704010811b076a 0xcb400e811b0346 0x170400080df087e 0x3408d80330346))))))) (q (q (q (q (q (q (w 0x9643074001803a 0x601c800d0002 0x17bc1e985410d6d 0x1a0c20182a7022a) (w 0x5ac1628416801b 0x12243cc83688043 0x6ea019c001000e 0x35c38e836b0832)) (q (w 0xed404982af1096 0xd42ad403788c2 0x11140f380d5006e 0x180c00e85f70bfe) (w 0x40410740358002 0xf241ee81df1122 0x1d5c15787c5080e 0x17dc2ff83b50ab6))) (q (q (w 0xde2568001003a 0x1da40aa839900fd 0xdc0ef84ad0382 0x1c30180350b7e) (w 0x542ac40358002 0x63a00ac3b51136 0xe041d280b90a66 0x122400a85f9087e)) (q (w 0x101c1ee81b50bf6 0x17d400e85ff076a 0x1d5c15780010066 0x17dc01a88cb0ab6) (w 0x5600e80010bfe 0x18c06c80ad03c1 0xb1c15880c103b2 0xb2416e403782c6)))) (q (q (q (w 0x63c1c0806303da 0x372022c1630bf6 0x11405d853303c2 0x17e421f812b015a) (w 0xb1c2ff83b5006e 0xcc2fa801d02c6 0x18c0c740378002 0x10fc02240478562)) (q (w 0xdc0a080470bf2 0x17d401a801500aa 0x742fd85ff0066 0x5600085a90002) (w 0xce00086031192 0xf7420382a50d79 0x16fc25981df0fe2 0x5401983b51196))) (q (q (w 0xce00e80010bfe 0x12cc09e81b30ed1 0x17fc019814b0b7e 0x16a400a8001003a) (w 0x58c0b740018002 0x4ac0d88558802b 0xefc1dd83ac803b 0x74c09684948067)) (q (w 0xb540c08004806b 0x1fbc00b887b09ba 0x73a002c1e502c6 0x6f403b40378262) (w 0x5c414f8172808b 0x5d400882f2808f 0xc2413d87b50b4e 0x9240bb4011861e))))) (q (q (q (q (w 0x1e7c004404b87aa 0xdca029c0070d46 0x1561a485e300ca 0xb2c1268421009d) (w 0x18143a3873e809f 0x176410800880b7 0x13e176804f0aa9 0x16ca02fc00703ad)) (q (w 0x1c0db4063800e 0x1e600381f680ef 0x94a03dc0070f8d 0xc9402a4007800e) (w 0x17e02f820480ab 0x1be336806f00e9 0x1bc050814d06bd 0xfda037c63f0c8e))) (q (q (w 0x1e442aa814d021e 0x191403580a70bc6 0x130c0d080430862 0x18fc323806f03ce) (w 0x13a037c62903aa 0x1bc03583490602 0x8c40598067009f 0x55c02f404f809e)) (q (w 0x2040e4405f80c6 0x4da033c00b0c5a 0x1be19787950bb2 0xec40bb837d0739) (w 0x10b405b407f87be 0x88403f84c10d1a 0x30405382630012 0x62c2e8843d0de2)))) (q (q (q (w 0x1fe07c811901c6 0x10b403d82210139 0xbaa045c669025e 0x1c621e8071029a) (w 0xb2c0298221016d 0x10440f8071085a 0x1fc21a808a8083 0x10409c855e80a7)) (q (w 0x2c31680670c2e 0xe1a020c0f900a6 0x2411083d5037e 0xd8426080a704c6) (w 0x19e0c5843d0de2 0xec01381a10c45 0x684321402780ce 0xc0c2604027804e))) (q (q (w 0x1bc4013846b0316 0x14c07c8041087a 0x9e02784350116 0xee01381610c89) (w 0x18c02f815300ed 0x216c3004041897a 0xee01d80270c22 0x13e33683b700e9)) (q (w 0x13c30088cb00e5 0x222027c0270c22 0x1462f5808300a2 0xedc10481fb03f9) (w 0xdd41b980650bd6 0xa41db805080a7 0x14601d861f00a6 0x14e06a82090bd5)))))) (q (q (q (q (q (w 0x18a2028c04f00a2 0x88440682410372 0xadc02785eb007a 0x14411d803b0c3e) (w 0xec30f863f0c8e 0x234029804e80a3 0xee01d861f00a2 0x1742027c18b0b8d)) (q (w 0x50410640518316 0x62c2df40538bde 0x18e0c585ca80bf 0xec01388010b81) (w 0x414039805e80cb 0x1f2033c0270076 0x1cc30188170d62 0xec0c68027020a))) (q (q (w 0x1c4030807480e3 0x1f2038c03b031a 0x10cc03881a101f6 0x1cc00586030572) (w 0x19c013803b020a 0xc54440872480cf 0x6a40d782d108ae 0x1c61608559111e)) (q (w 0x31403482e100bd 0x19a013c03b004e 0x16a013c0271196 0x2e00587db0656) (w 0x52400587bb0051 0x19c01d85bf0976 0x194013400b804e 0x52403880508053)))) (q (q (q (w 0xa408c804f0fde 0x9c033803b0016 0xa60c682948017 0x2e03388cb0015) (w 0x2c03180810051 0x190a014c03b00ce 0x9c00580290292 0x5c461400b8076)) (q (w 0xa603787bc804f 0xee222846b0081 0x1702027c2b90c55 0x14c3504051805a) (w 0x16e076860280a7 0x1922028c0510c25 0x72430b405f8002 0xeec42c861880c7))) (q (q (w 0x19e000862280cb 0x7e0d5801f0ff1 0x1bb2028c0510c0d 0x190a013c1cd004e) (w 0xaac00640698002 0xecc01b814100b2 0x56c305400d87be 0x14412c805a806f)) (q (w 0x102c07f4051843a 0xcc1d68085092a 0xebc0144059839a 0x4c2e040298016) (w 0x16600f80588027 0x28415887890e69 0x8bc159824680b7 0x32c09d802e80df))))) (q (q (q (q (w 0x2e403080e7046a 0xbe02186ed102e 0xba030c8cb00c5 0x4c005402f80de) (w 0x1224021802e80c7 0x430a402f8c12 0xbe0058063005e 0x942e2406380f2)) (q (w 0xbe017806300c2 0xbc062803f0c2d 0x1860188294805f 0x734064812305bd) (w 0x96400086050fde 0x18e01782d70016 0x111403180610545 0x65c005802f05ae))) (q (q (w 0x18e005802f05ae 0x1be0058001010d 0xb040c981870031 0x115c02685bf0b82) (w 0x661e187ef00de 0x9c09e8129059d 0x1405481450036 0x36c05c85f50256)) (q (w 0x1f40e6801f0d8a 0x6416f80370092 0x41c780630086 0x6601f800b02c6) (w 0xea00dc6bf00e9 0x185201dc0310002 0x18c000860505c2 0xea037c00b071e)))) (q (q (q (w 0x18c00c800b06c2 0x74c023403b871e 0x1bc0f3816301b6 0xdc00c838f00c6) (w 0xc400d403b8076 0x6601f80190076 0x6e03580a700b9 0x6431588cb0b89)) (q (w 0xee413783168077 0x1fbc45386c30c9a 0x15a01fc1cd035a 0x215c13880eb09ca) (w 0x44c0f684f100da 0x124c42c87ef0076 0x190a01dc33308ae 0x8c302862d023e))) (q (q (w 0x1712023c00b0032 0xea026c7ef009a 0x11ac19983c3049e 0xa8a01dc04708ae) (w 0x111401d8259007e 0xcea01dc00b008e 0x205c2ff87cb05b6 0x1cc08e8049039a)) (q (w 0x6401d82df009e 0xee03080470016 0x115c3f7815108e9 0x182c0e681ad0a5a) (w 0x2c00c80230c2a 0x10201fc03b0bea 0xfc00985c10062 0x8c01d846b088a))))))))) (q (q (q (q (q (q (w 0xa018c00b0032 0x18240b180c30c16 0x8c01d8615039a 0x7201fc00b0032) (w 0x58c06180418c16 0xc430783df115e 0x6401186150c12 0x8e005803b007e)) (q (w 0x30c02c81450a21 0x1fbc301862b000a 0x175400f816305ae 0xc600c8023039a) (w 0x29c41782650e59 0x1fbc0b885e3034a 0xec00880048077 0x1fbc061805907d2))) (q (q (w 0x7c16b81630066 0x4601181cd0baa 0x9c00387cd0069 0x29c2f18145027e) (w 0xcc00f80310022 0x1ab2008c0230032 0x178c00485390466 0x4008805f014e)) (q (w 0x232c00580230086 0x1dbc195850a8023 0x240038559003a 0x58c09085c70bc6) (w 0x6400085c50ba2 0x8c00880a70b9e 0x215c0af40078016 0xc4422b81130dd6)))) (q (q (q (w 0x17142e385d1000e 0xb5c3f780110b7e 0x2c00c80230002 0x7340908002800f) (w 0xcc003802f02c6 0x170a008c02305ae 0x1c00880278606 0x15403340118046)) (q (w 0x1c005801100be 0x232c01340118046 0x1e0118011000e 0x58c06180330005) (w 0xe01182d7039a 0x29c09f814d0d59 0xc31585e30086 0xbfa001c0230032))) (q (q (w 0x1c001800b0032 0x7341c987628007 0x1c00c86ed009a 0x6400582ff0006) (w 0xebc0344003800e 0x6400380030c5a 0x8a001c00b0002 0x1072001c003004a)) (q (w 0xc005844501aa 0x1c01e80e6800f 0xf7c02d8002800f 0x24402580088023) (w 0x29c00381c10bc6 0x6543154009886e 0x4430b85f90012 0x17a008c0070146))))) (q (q (q (q (w 0x188c3028009032a 0x2600580010022 0x1ac345807b0d59 0x24221801b0462) (w 0xed405140098606 0x24003800b0006 0x7b40b2812a800f 0x1c01b833309e2)) (q (w 0x63a004c00304fe 0x9fc199806503da 0x183a008c00306c2 0x1f40048019800e) (w 0x1c062800105be 0x3f430a401b8016 0x6c00a80010bea 0x2c0018007018a))) (q (q (w 0x3c00886048047 0x4062801b0046 0x6200dc00b000e 0x1440d082b90192) (w 0x59c1b0800305be 0x1c00580010036 0x6c46580128033 0x6600c80070016)) (q (w 0x2c00c800f0bfd 0x6941878052801f 0x2542ea8425000a 0xc3f7801f039a) (w 0x17d430580c5001e 0x1c00580010c2a 0x182c278801c8033 0xc000861504fe)))) (q (q (q (w 0x6e00380190016 0x430a827f0081 0x640058003000e 0x141878044803b) (w 0x74422e800d002e 0x58c3f7801d01e6 0x17d4279860b001e 0xcbc19a80190006)) (q (w 0x2c00086150036 0x162ac8007018a 0x86c1e5808f0fc1 0x13fc28086eb0052) (w 0x5422b83110056 0x17d430a827f000a 0x400187ef0c16 0x2c00380c5001e))) (q (q (w 0x18140088008800b 0xc06280050236 0x3c00580070002 0xab41548052800b) (w 0x25c22a845b01ca 0x11cc10d84370042 0x7c419284eb0256 0x2540f981a50f6a)) (q (w 0x7340a582df017e 0x232c00f81a10dda 0x1fbc30580130bea 0x59c13f8361001e) (w 0xc0038001000a 0x35414a40098016 0x111400182df005a 0x27a006c00b000e)))))) (q (q (w 0x2640a381030562 0x58c00187ef015a 0x228c22b812b09f6 0x46c2fd800d002a) (w 0x59c13f800f0012 0xc0038001000a 0xed430740058016 0x2c0018007000a)) (q (w 0xc00283b5024e 0x26005800705be 0x240b3808101c5 0xc00283b5000e) (w 0x1c800b0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h74 h76 h78 h79 h91 h100 h108 h114 h116 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507005 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1647,(R (R Z2880 u64 64) u184 184),(R Z4121 u106 106)⟩,⟨(R u78 (R u74 Z703 74) 78),Z1958,Z3207,(R u78 (R u74 Z703 74) 78)⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),Z3525,(R u85 Z1066 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u121 (R u114 Z2516 114) 121),Z4012,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z118 65),(R u114 (R u100 Z1750 100) 114),(R u121 Z2935 121),Z4139⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2000 101),Z3260,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1131 21),Z2369,Z3665,(R u21 Z1131 21)⟩,⟨Z1496,(R (R Z2619 u59 59) u179 179),Z4033,Z1496⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R u100 Z1866 100) u108 108),(R u121 Z3037 121),(R Z4163 u120 120)⟩,⟨(R u27 Z945 27),(R u57 Z2067 57),(R Z3314 u120 120),(R u27 Z945 27)⟩,⟨Z1189,Z2411,Z3816,Z1189⟩,⟨(R u78 Z1542 78),(R u101 (R u85 Z2736 85) 101),Z4069,(R u78 Z1542 78)⟩⟩,⟨⟨Z512,(R u101 Z1901 101),(R u121 Z3132 121),Z512⟩,⟨Z1016,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3430,Z1016⟩,⟨(R Z1232 u120 120),Z2435,Z3913,(R Z1232 u120 120)⟩,⟨(R u79 Z1595 79),Z2812,Z4092,(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1657 u80 80),(R (R Z2885 u64 64) u184 184),Z4126⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1969 37),Z3211,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2330,Z3610,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1438,(R (R u114 Z2591 114) u116 116),Z4019,Z1438⟩⟩,⟨⟨(R u65 Z128 65),(R Z1787 u36 36),(R u121 Z2939 121),Z4151⟩,⟨Z883,Z2021,Z3291,Z883⟩,⟨(R u21 Z1142 21),(R Z2376 u106 106),Z3690,(R u21 Z1142 21)⟩,⟨Z1507,(R Z2644 u116 116),(R (R Z4039 u90 90) u106 106),Z1507⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z3099 u108 108) u116 116),Z4167⟩,⟨Z968,(R u57 Z2080 57),Z3318,Z968⟩,⟨Z1199,(R u79 Z2415 79),Z3824,Z1199⟩,⟨Z1557,Z2753,Z4074,Z1557⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1908 37),(R u121 Z3144 121),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1037 u116 116),(R Z2219 u108 108),Z3470,(R Z1037 u116 116)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3983 u90 90),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1608,Z2823,Z4097,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z4130⟩,⟨(R u79 Z776 79),(R u101 Z1986 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z776 79)⟩,⟨(R u21 Z1081 21),Z2341,Z3637,(R u21 Z1081 21)⟩,⟨Z1447,Z2600,Z4024,Z1447⟩⟩,⟨⟨Z153,(R u100 Z1799 100),(R u121 Z2945 121),(R Z4155 u120 120)⟩,⟨(R Z906 u50 50),(R Z2033 u36 36),Z3297,(R Z906 u50 50)⟩,⟨(R u85 Z1156 85),Z2387,Z3749,(R u85 Z1156 85)⟩,⟨(R Z1521 u14 14),Z2654,(R Z4044 u90 90),(R Z1521 u14 14)⟩⟩,⟨⟨(R u79 Z344 79),(R u101 Z1889 101),(R (R Z3103 u108 108) u116 116),(R u79 Z344 79)⟩,⟨(R Z983 u91 91),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3325,(R Z983 u91 91)⟩,⟨Z1203,Z2420,Z3868,Z1203⟩,⟨(R u27 Z1566 27),(R Z2776 u50 50),Z4078,(R u27 Z1566 27)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R u101 Z1932 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u76 (R u74 Z594 74) 76)⟩,⟨(R Z1041 u116 116),(R u37 Z2278 37),Z3495,(R Z1041 u116 116)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2475,Z3992,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z2849,Z4101,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z2930 121),Z4135⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1996 101),Z3245,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),(R Z2353 u14 14),Z3645,(R u85 Z1109 85)⟩,⟨(R u21 Z1461 21),Z2613,Z4029,(R u21 Z1461 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1811,(R u121 Z3026 121),Z4159⟩,⟨Z936,(R u100 Z2050 100),Z3306,Z936⟩,⟨(R u85 Z1170 85),Z2399,Z3769,(R u85 Z1170 85)⟩,⟨Z1530,(R u37 (R u21 Z2710 21) 37),(R Z4048 u90 90),Z1530⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1894 101),(R u57 Z3112 57),(R Z401 u80 80)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2183,Z3351,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1220,(R u79 Z2426 79),Z3905,Z1220⟩,⟨Z1583,(R u114 Z2798 114),Z4084,Z1583⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1937 101),Z3198,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1061 85),(R Z2299 u173 173),Z3519,(R u85 Z1061 85)⟩,⟨(R u27 Z1353 27),(R (R Z2486 u80 80) u108 108),Z4004,(R u27 Z1353 27)⟩,⟨Z1637,(R Z2853 u120 120),(R Z4117 u106 106),Z1637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1653 u80 80),(R (R Z2881 u64 64) u184 184),(R Z4122 u106 106)⟩,⟨(R u78 (R u74 Z704 74) 78),(R u37 Z1959 37),Z3208,(R u78 (R u74 Z704 74) 78)⟩,⟨(R u85 Z1068 85),(R u101 Z2320 101),Z3546,(R u85 Z1068 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R u114 Z2588 114) u116 116),Z4014,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z125 65),Z1765,(R u121 Z2936 121),Z4140⟩,⟨(R u85 (R u65 Z868 65) 85),Z2009,Z3261,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),(R u78 Z2370 78),Z3666,(R u21 Z1133 21)⟩,⟨Z1500,(R Z2641 u116 116),(R Z4035 u90 90),Z1500⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R u100 Z1867 100) u116 116),(R u121 Z3039 121),(R Z4164 u120 120)⟩,⟨(R u27 Z954 27),(R u57 Z2070 57),(R Z3315 u120 120),(R u27 Z954 27)⟩,⟨Z1191,(R u79 Z2412 79),Z3817,Z1191⟩,⟨(R u78 Z1546 78),(R u101 (R u85 Z2742 85) 101),Z4070,(R u78 Z1546 78)⟩⟩,⟨⟨(R u27 Z528 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),(R u27 Z528 27)⟩,⟨Z1023,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3441,Z1023⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2437,(R Z3914 u120 120),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u79 Z1599 79),Z2813,Z4094,(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z1658 u80 80),(R u57 Z2923 57),Z4127⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1970 37),Z3225,(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1077 21),Z2332,Z3613,(R u21 Z1077 21)⟩,⟨(R u76 Z1439 76),(R u114 Z2592 114),Z4020,(R u76 Z1439 76)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1788 u36 36),(R u121 Z2940 121),Z4152⟩,⟨Z894,Z2025,Z3293,Z894⟩,⟨(R u21 Z1143 21),Z2382,Z3742,(R u21 Z1143 21)⟩,⟨Z1511,(R Z2645 u116 116),(R Z4040 u90 90),Z1511⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1873 37),(R Z3100 u116 116),(R u79 Z331 79)⟩,⟨Z969,(R u121 Z2102 121),Z3319,Z969⟩,⟨Z1200,Z2416,Z3825,Z1200⟩,⟨(R u27 Z1558 27),Z2767,(R Z4075 u120 120),(R u27 Z1558 27)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1910 37),Z3158,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1038 u116 116),(R Z2220 u108 108),Z3473,(R Z1038 u116 116)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3984 u90 90),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1609,Z2824,Z4098,Z1609⟩⟩⟩,⟨⟨⟨Z88,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z4131⟩,⟨Z797,(R u101 Z1987 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z797⟩,⟨(R u21 Z1083 21),Z2343,Z3639,(R u21 Z1083 21)⟩,⟨(R u21 Z1449 21),Z2601,Z4025,(R u21 Z1449 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u100 Z1800 100),(R u121 Z2973 121),Z4156⟩,⟨(R Z908 u50 50),(R u100 Z2042 100),Z3300,(R Z908 u50 50)⟩,⟨(R u85 Z1159 85),Z2388,Z3752,(R u85 Z1159 85)⟩,⟨(R Z1524 u14 14),Z2656,(R Z4045 u90 90),(R Z1524 u14 14)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1890 101),(R (R Z3104 u108 108) u116 116),(R Z349 u69 69)⟩,⟨(R Z988 u91 91),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3326,(R Z988 u91 91)⟩,⟨Z1213,(R u79 Z2421 79),Z3871,Z1213⟩,⟨(R u27 Z1571 27),(R Z2778 u50 50),(R Z4081 u106 106),(R u27 Z1571 27)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R u101 Z1933 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u21 Z1046 21),(R u37 Z2284 37),Z3500,(R u21 Z1046 21)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z2483 u80 80) u108 108),(R Z3996 u106 106),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z2850,Z4102,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z2931 121),Z4136⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1997 101),Z3246,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),Z2358,Z3649,(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R (R Z2615 u59 59) u179 179),(R Z4030 u120 120),(R u85 Z1475 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1817,(R u121 Z3027 121),Z4160⟩,⟨(R u27 Z941 27),(R u100 Z2055 100),Z3309,(R u27 Z941 27)⟩,⟨(R u85 Z1171 85),(R Z2404 u15 15),Z3773,(R u85 Z1171 85)⟩,⟨(R u78 Z1536 78),(R u37 (R u21 Z2716 21) 37),(R Z4049 u90 90),(R u78 Z1536 78)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1895 101),(R u57 Z3117 57),(R u1 Z420 1)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2188,Z3357,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1222,(R u79 Z2427 79),(R Z3907 u106 106),Z1222⟩,⟨(R u79 Z1587 79),(R Z2803 u120 120),Z4085,(R u79 Z1587 79)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1938 101),Z3199,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3521,(R u85 Z1062 85)⟩,⟨(R u27 Z1355 27),(R (R Z2487 u80 80) u108 108),Z4007,(R u27 Z1355 27)⟩,⟨Z1639,(R Z2855 u120 120),(R Z4118 u106 106),Z1639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1655 u80 80),(R (R Z2883 u64 64) u184 184),(R Z4123 u106 106)⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1960 37),Z3209,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1069 85),Z2325,Z3598,(R u85 Z1069 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R u114 Z2589 114) u116 116),Z4016,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z126 65),Z1782,(R u121 Z2937 121),Z4149⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,Z3262,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1140 21),(R u78 Z2371 78),Z3668,(R u21 Z1140 21)⟩,⟨Z1501,(R Z2642 u116 116),(R Z4036 u90 90),Z1501⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R u100 Z1868 100) u108 108) u116 116),Z3052,Z4165⟩,⟨(R u27 Z956 27),(R u57 Z2074 57),(R Z3316 u120 120),(R u27 Z956 27)⟩,⟨Z1193,Z2413,Z3820,Z1193⟩,⟨Z1553,(R u101 (R u85 Z2745 85) 101),Z4072,Z1553⟩⟩,⟨⟨(R u27 Z532 27),Z1905,(R u121 Z3138 121),(R u27 Z532 27)⟩,⟨Z1026,(R Z2217 u108 108),Z3447,Z1026⟩,⟨(R u57 Z1242 57),Z2439,Z3915,(R u57 Z1242 57)⟩,⟨(R Z1601 u91 91),Z2814,(R Z4095 u120 120),(R Z1601 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),Z4128⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1972 37),Z3227,(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1078 21),Z2335,Z3632,(R u21 Z1078 21)⟩,⟨(R u76 Z1440 76),(R (R u114 Z2593 114) u116 116),Z4021,(R u76 Z1440 76)⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1796 100),(R u121 Z2942 121),Z4153⟩,⟨Z897,Z2027,Z3294,Z897⟩,⟨(R u21 Z1144 21),Z2383,Z3745,(R u21 Z1144 21)⟩,⟨Z1513,Z2646,(R Z4041 u90 90),Z1513⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1879 37),(R Z3101 u108 108),(R u79 Z335 79)⟩,⟨Z972,(R (R Z2112 u73 73) u106 106),Z3321,Z972⟩,⟨Z1201,(R u79 Z2417 79),Z3854,Z1201⟩,⟨(R u27 Z1560 27),Z2768,Z4076,(R u27 Z1560 27)⟩⟩,⟨⟨(R u76 Z547 76),(R u37 Z1911 37),Z3168,(R u76 Z547 76)⟩,⟨(R Z1039 u116 116),(R Z2221 u108 108),Z3488,(R Z1039 u116 116)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3988,(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z1620,Z2829,Z4099,Z1620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z4132⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u101 Z1988 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1085 21),Z2346,Z3642,(R u21 Z1085 21)⟩,⟨(R u21 Z1452 21),Z2606,Z4027,(R u21 Z1452 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u100 Z1801 100),(R u121 (R u114 Z2974 114) 121),Z4157⟩,⟨(R u114 Z922 114),(R u100 Z2044 100),Z3302,(R u114 Z922 114)⟩,⟨(R u85 Z1168 85),Z2390,Z3756,(R u85 Z1168 85)⟩,⟨(R Z1525 u14 14),Z2665,(R (R Z4046 u90 90) u120 120),(R Z1525 u14 14)⟩⟩,⟨⟨Z353,(R u101 Z1891 101),Z3105,Z353⟩,⟨Z989,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3327,Z989⟩,⟨Z1216,(R u79 Z2424 79),Z3899,Z1216⟩,⟨(R Z1577 u15 15),(R u114 Z2796 114),(R Z4082 u106 106),(R Z1577 u15 15)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R u101 Z1934 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2287 37),Z3505,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R Z2484 u80 80) u108 108),Z3998,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z2851,(R Z4114 u106 106),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1712,(R u121 Z2932 121),(R Z4137 u120 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1998 101),Z3258,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1128,(R u78 Z2359 78),Z3661,Z1128⟩,⟨(R u85 Z1487 85),(R (R Z2616 u59 59) u179 179),Z4031,(R u85 Z1487 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u100 Z1845 100),(R u121 Z3028 121),Z4161⟩,⟨Z943,(R Z2061 u120 120),(R Z3311 u120 120),Z943⟩,⟨Z1182,(R Z2406 u15 15),Z3774,Z1182⟩,⟨(R u78 Z1540 78),(R u37 (R u21 Z2719 21) 37),Z4066,(R u78 Z1540 78)⟩⟩,⟨⟨(R u1 Z421 1),(R u101 Z1896 101),(R u57 Z3118 57),(R u1 Z421 1)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1225,(R u79 Z2428 79),Z3908,Z1225⟩,⟨Z1588,Z2806,Z4086,Z1588⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1939 101),Z3205,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1064 85),(R u101 Z2310 101),Z3522,(R u85 Z1064 85)⟩,⟨(R u27 Z1358 27),Z2488,Z4008,(R u27 Z1358 27)⟩,⟨Z1641,(R Z2856 u120 120),(R Z4119 u106 106),Z1641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1656 u80 80),(R (R Z2884 u64 64) u184 184),Z4124⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1961 37),Z3210,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1073 85),Z2329,Z3604,(R u85 Z1073 85)⟩,⟨(R u76 Z1437 76),(R (R u114 Z2590 114) u116 116),(R Z4017 u90 90),(R u76 Z1437 76)⟩⟩,⟨⟨(R u65 Z127 65),Z1785,(R u121 Z2938 121),(R Z4150 u120 120)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2019,Z3263,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1141 21),(R u78 Z2375 78),Z3670,(R u21 Z1141 21)⟩,⟨Z1504,(R Z2643 u116 116),(R Z4037 u90 90),Z1504⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3091,Z4166⟩,⟨Z959,(R u57 Z2076 57),Z3317,Z959⟩,⟨Z1195,Z2414,Z3823,Z1195⟩,⟨(R u27 Z1554 27),(R u101 (R u85 Z2746 85) 101),Z4073,(R u27 Z1554 27)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u37 Z1907 37),(R u121 Z3143 121),(R (R Z534 u12 12) u15 15)⟩,⟨Z1029,(R Z2218 u108 108),Z3449,Z1029⟩,⟨(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3982,(R u57 Z1245 57)⟩,⟨Z1606,Z2815,(R Z4096 u120 120),Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),(R Z4129 u120 120)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1080 21),Z2340,Z3635,(R u21 Z1080 21)⟩,⟨(R (R Z1442 u90 90) u91 91),Z2594,(R Z4023 u106 106),(R (R Z1442 u90 90) u91 91)⟩⟩,⟨⟨Z139,(R u100 Z1797 100),(R u121 Z2944 121),(R Z4154 u120 120)⟩,⟨Z900,Z2031,Z3296,Z900⟩,⟨(R Z1154 u151 151),Z2385,Z3746,(R Z1154 u151 151)⟩,⟨Z1518,Z2652,(R Z4043 u90 90),Z1518⟩⟩,⟨⟨(R u79 Z343 79),(R u37 (R Z1888 u5 5) 37),(R (R Z3102 u108 108) u116 116),(R u79 Z343 79)⟩,⟨Z981,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322,Z981⟩,⟨Z1202,(R u79 Z2418 79),Z3866,Z1202⟩,⟨Z1562,Z2769,Z4077,Z1562⟩⟩,⟨⟨(R u79 Z556 79),(R u37 Z1913 37),Z3178,(R u79 Z556 79)⟩,⟨(R Z1040 u116 116),Z2222,Z3491,(R Z1040 u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2469,Z3991,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z2832,Z4100,(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1698 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4134⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1995 101),Z3239,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u85 Z1104 85),(R Z2351 u14 14),Z3644,(R u85 Z1104 85)⟩,⟨(R u21 Z1456 21),Z2607,Z4028,(R u21 Z1456 21)⟩⟩,⟨⟨Z173,Z1808,(R u121 (R u114 Z2977 114) 121),Z4158⟩,⟨(R (R Z930 u66 66) u90 90),(R u100 Z2048 100),Z3303,(R (R Z930 u66 66) u90 90)⟩,⟨(R u85 Z1169 85),Z2394,Z3765,(R u85 Z1169 85)⟩,⟨(R u78 Z1529 78),Z2700,(R Z4047 u90 90),(R u78 Z1529 78)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1892 101),(R u57 Z3106 57),(R Z400 u80 80)⟩,⟨Z990,Z2170,Z3328,Z990⟩,⟨Z1219,Z2425,(R Z3901 u90 90),Z1219⟩,⟨(R u79 Z1582 79),(R u114 Z2797 114),Z4083,(R u79 Z1582 79)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1936 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1060 85),(R u37 Z2290 37),Z3517,(R u85 Z1060 85)⟩,⟨(R u27 Z1352 27),(R Z2485 u80 80),Z4000,(R u27 Z1352 27)⟩,⟨Z1634,Z2852,(R Z4115 u106 106),Z1634⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1735 u36 36) u50 50),(R u121 Z2933 121),Z4138⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1999 101),Z3259,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),(R u78 Z2365 78),Z3663,(R u21 Z1130 21)⟩,⟨(R u85 Z1490 85),(R (R Z2618 u59 59) u179 179),Z4032,(R u85 Z1490 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u100 Z1848 100),(R u121 Z3036 121),(R Z4162 u120 120)⟩,⟨(R u27 Z944 27),Z2064,(R Z3312 u120 120),(R u27 Z944 27)⟩,⟨Z1187,Z2409,Z3813,Z1187⟩,⟨Z1541,(R u37 (R u21 Z2720 21) 37),(R Z4068 u106 106),Z1541⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u101 Z1898 101),Z3129,(R (R Z429 u10 10) u137 137)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428,(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1231 u120 120),Z2429,Z3911,(R Z1231 u120 120)⟩,⟨(R u79 Z1589 79),Z2811,Z4090,(R u79 Z1589 79)⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),Z1957,Z3206,(R u78 (R u74 Z702 74) 78)⟩,⟨(R u85 Z1065 85),(R u101 Z2311 101),Z3524,(R u85 Z1065 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2511 u50 50),(R Z4010 u120 120),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨Z1643,Z2863,(R (R Z4120 u106 106) u120 120),Z1643⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
