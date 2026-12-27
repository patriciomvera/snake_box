import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 57349) (lf 16845873339) (lf 123710025212121) (lf 3424567)) (node (lf 221203) (lf 6778691653) (lf 1080992019110461608) (lf 3539301)) (node (lf 1351717) (lf 16040714439) (lf 13577312605488510992464) (lf 15436374118)) (node (lf 4228243495) (lf 104576584825608357357961242) (lf 139104060407996) (lf 15772336214))) (node (node (lf 9463472261) (lf 68723839311917) (lf 59930162274341) (lf 3522881)) (node (lf 10182981059645553131524) (lf 118211393151111) (lf 68726792429613) (lf 3441009)) (node (lf 3154436103) (lf 7583965201) (lf 1666398938913718322) (lf 2031784)) (node (lf 62126769446959) (lf 68725987057741) (lf 3252619) (lf 16107044971))) (node (node (lf 13355901063) (lf 69823350956091) (lf 61029808365607) (lf 3457357)) (node (lf 10537361555) (lf 1794253) (lf 9298240007368015970476) (lf 3359103)) (node (lf 8560081976655523119240) (lf 5704933395) (lf 17114783959) (lf 139650057355316)) (node (lf 483379) (lf 1826911) (lf 3424537) (lf 483379))) (node (node (lf 1216014783430647814) (lf 175926223028284) (lf 9076870068535266164902) (lf 3342685)) (node (lf 999903581619568790) (lf 15906480325) (lf 140203907735759) (lf 10469670940)) (node (lf 4094009381) (lf 119311441748167) (lf 16846119099) (lf 16107044931)) (node (lf 170428463464486) (lf 15101321431) (lf 3195179) (lf 170428463464486)))) (node (node (node (lf 1204357) (lf 12550824091) (lf 1013431976714764496) (lf 3359035)) (node (lf 14161240211) (lf 125907840311429) (lf 1007723) (lf 3457383)) (node (lf 10773348923200854310916) (lf 8781650092566125265038) (lf 13577312604388730732592) (lf 12080971828)) (node (lf 11879702695) (lf 14967070875) (lf 1720444884831944766) (lf 139652339056726))) (node (node (lf 13221601413) (lf 95509714816837451367415836) (lf 13134568224772871192612) (lf 3408201)) (node (lf 188423) (lf 1035941177349128326) (lf 110016824868412175078228012) (lf 3359091)) (node (lf 127005338443943) (lf 123709085573265) (lf 2023603) (lf 12080144436)) (node (lf 11216124826914795126800) (lf 68725718491165) (lf 3350935) (lf 17046683755))) (node (node (lf 1140924423) (lf 8523341883) (lf 13208337187768711561254) (lf 3424597)) (node (lf 1286173) (lf 1679437) (lf 62129856897103) (lf 3473791)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 136905708339416) (lf 123158187999296)) (node (lf 12550824083) (lf 69825498701911) (lf 3162395) (lf 12550824083))) (node (node (lf 13892722831) (lf 869299194305052832) (lf 7584161895) (lf 3375457)) (node (lf 10805813393) (lf 1695823) (lf 140203773452463) (lf 16644276252)) (node (lf 12685025453) (lf 9076798002144061571270) (lf 68726792364093) (lf 15033172052)) (node (lf 1396149972701069334) (lf 140202699612375) (lf 3326251) (lf 1396149972701069334)))) (node (node (node (lf 1335431) (lf 35738222026805) (lf 1013431976446263456) (lf 3277117)) (node (lf 696339) (lf 6912860231) (lf 2056427) (lf 3309933)) (node (lf 125905424130181) (lf 5436465169) (lf 1085498367650955440) (lf 1376340)) (node (lf 12819226791) (lf 1810525) (lf 1148555360443547838) (lf 16644833376))) (node (node (lf 4764803079) (lf 139101174472861) (lf 1044961022799544484) (lf 3539273)) (node (lf 5838659591) (lf 5436383241) (lf 139104396091597) (lf 3187075)) (node (lf 1035923583015338118) (lf 132505178579089) (lf 1859795) (lf 123157382692916)) (node (lf 132503030849681) (lf 123709890977949) (lf 3547567) (lf 132503030849681))) (node (node (lf 92918464454791) (lf 17114341567) (lf 128108608413863) (lf 3359063)) (node (lf 8117414157133615939724) (lf 7315497029) (lf 69826438291535) (lf 98965710602256)) (node (lf 1532079) (lf 1531274456545771588) (lf 8389615675) (lf 131954281152576)) (node (lf 4094074917) (lf 12913153249393756520526) (lf 3178789) (lf 4094074917))) (node (node (lf 10035389090457605750792) (lf 811075) (lf 128108608659625) (lf 3490145)) (node (lf 123705863938193) (lf 6375989319) (lf 9372026984762365821102) (lf 12080930868)) (node (lf 15906218149) (lf 9076798002144061472918) (lf 14020088513050138345532) (lf 1925204)) (node (lf 16711688361) (lf 14967038159) (lf 3309873) (lf 16711688361)))) (node (node (node (lf 873787397950718084) (lf 35738221977645) (lf 15504023779) (lf 3408193)) (node (lf 434181) (lf 56630687948871) (lf 62129722662957) (lf 3309935)) (node (lf 6641602578041397330052) (lf 62128917192781) (lf 1007667) (lf 15436415078)) (node (lf 16040452239) (lf 68725718605853) (lf 3162371) (lf 16644866148))) (node (node (lf 13355786375) (lf 139100905906333) (lf 57731273482279) (lf 3260747)) (node (lf 188425) (lf 1477237857751449608) (lf 139104127590573) (lf 3416479)) (node (lf 11879653541) (lf 1080978823360118928) (lf 17114800375) (lf 15772057652)) (node (lf 132503030833297) (lf 139103322218653) (lf 3457297) (lf 132503030833297))) (node (node (lf 95118293082253) (lf 1581121) (lf 9076870068535266394310) (lf 3490135)) (node (lf 12819112087) (lf 14832771277) (lf 110621361578709332567638062) (lf 16644177936)) (node (lf 3288703013) (lf 1540282755446358038) (lf 16980599003) (lf 14362894422)) (node (lf 103366241173668) (lf 140202833862875) (lf 3227943) (lf 103366241173668))) (node (node (lf 7674638256168252850316) (lf 1859779) (lf 136905372803301) (lf 3391845)) (node (lf 1351843) (lf 14966989007) (lf 62129856913457) (lf 688163)) (node (lf 1433647) (lf 16644776150) (lf 139105000063196) (lf 17046683732)) (node (lf 4094124083) (lf 1585320401457348688) (lf 3473717) (lf 4094124083))))) (node (node (node (node (lf 155655) (lf 12819325107) (lf 123710025179345) (lf 3473719)) (node (lf 1812127763) (lf 5704818693) (lf 893035) (lf 3359079)) (node (lf 55528894341157) (lf 13893165199) (lf 13577312605488510992432) (lf 1925283)) (node (lf 7449468967) (lf 14967087323) (lf 2089087) (lf 131955757547606))) (node (node (lf 11074084997) (lf 68723839311901) (lf 13134568226422340206660) (lf 3547567)) (node (lf 1237015) (lf 127007486173319) (lf 68726792233005) (lf 3457393)) (node (lf 6912598055) (lf 62128917192721) (lf 2056439) (lf 16912810108)) (node (lf 35737416605713) (lf 68725987057693) (lf 3260675) (lf 2031723))) (node (node (lf 13356032135) (lf 4362592303) (lf 61029808136231) (lf 3342673)) (node (lf 12550643867) (lf 1794255) (lf 9298226494919463764140) (lf 3383707)) (node (lf 385069) (lf 6107619411) (lf 16577781975) (lf 13087801408)) (node (lf 417811) (lf 53332690034775) (lf 3473689) (lf 417811))) (node (node (lf 9731956871) (lf 175926223028272) (lf 1908841) (lf 3211615)) (node (lf 999903581619568782) (lf 13758931085) (lf 140203907735727) (lf 117658213859356)) (node (lf 7315234853) (lf 122610110881991) (lf 9372081034554964132026) (lf 2031683)) (node (lf 170428463464470) (lf 140202833862863) (lf 3244331) (lf 170428463464470)))) (node (node (node (lf 1335429) (lf 16845856923) (lf 8302034753247350751392) (lf 3391803)) (node (lf 945853788618670227) (lf 112163408068740) (lf 1941739) (lf 3506535)) (node (lf 125905692598437) (lf 1712209) (lf 1085498367919587536) (lf 12886278208)) (node (lf 12819243183) (lf 14698569883) (lf 1720444884026638398) (lf 126458870415456))) (node (node (lf 13221798021) (lf 103916399665309) (lf 13134568226422339960868) (lf 3424585)) (node (lf 5838659591) (lf 5436399685) (lf 139104396091621) (lf 3391859)) (node (lf 127004935774343) (lf 132505178595473) (lf 2056419) (lf 13087703092)) (node (lf 97318524493969) (lf 105181121531399715726917660) (lf 3416479) (lf 16644964464))) (node (node (lf 73735) (lf 8523341871) (lf 13208364209916567142438) (lf 3473749)) (node (lf 846764701413228684) (lf 6241787981) (lf 62129856897071) (lf 3506559)) (node (lf 1433773) (lf 14698569875) (lf 2056315) (lf 125357211287616)) (node (lf 837768498751226002) (lf 69825498701903) (lf 3244315) (lf 837768498751226002))) (node (node (lf 11745222791) (lf 565315) (lf 7584161893) (lf 3408225)) (node (lf 15100813469) (lf 5436465223) (lf 131407143362735) (lf 1376291)) (node (lf 15906250925) (lf 8191327264458147414166) (lf 1711436586065690716) (lf 15301640276)) (node (lf 12953493673) (lf 14967070935) (lf 3178801) (lf 12953493673)))) (node (node (node (lf 1597575) (lf 35738222026781) (lf 1013430876934635680) (lf 3309885)) (node (lf 237573) (lf 6912925767) (lf 1941613) (lf 3342701)) (node (lf 99517413499013) (lf 62128917192783) (lf 1085497268139327664) (lf 14362673238)) (node (lf 11745419407) (lf 53332555817045) (lf 1148555359906676926) (lf 139653010145376))) (node (node (lf 2617434119) (lf 103915996946589) (lf 1062975421309026468) (lf 3162443)) (node (lf 14429642899) (lf 1477237857751449668) (lf 139104396091565) (lf 3219847)) (node (lf 11342766245) (lf 132506252353681) (lf 1859763) (lf 125356405981236)) (node (lf 97318390276241) (lf 139103053766813) (lf 3383707) (lf 97318390276241))) (node (node (lf 92918464454789) (lf 17114325179) (lf 131407143526567) (lf 3408215)) (node (lf 990895282651873420) (lf 7315628109) (lf 69826438291503) (lf 105562780467216)) (node (lf 1925295) (lf 1761367) (lf 8523833435) (lf 16644571200)) (node (lf 1387141674136125476) (lf 12913288357932669026382) (lf 3227941) (lf 1387141674136125476))) (node (node (lf 6493974569610265067656) (lf 1614019) (lf 136905372803303) (lf 3514795)) (node (lf 123708011454621) (lf 7449731143) (lf 9372022478413690945710) (lf 12886237248)) (node (lf 15906349229) (lf 9076798001593970114710) (lf 1711436585126035516) (lf 16107044948)) (node (lf 12886376616) (lf 17114587351) (lf 3326257) (lf 12886376616)))) (node (node (node (lf 1089541) (lf 35738221977629) (lf 8634112179769926238370) (lf 3440961)) (node (lf 696325) (lf 56630687883271) (lf 68727060930637) (lf 3342703)) (node (lf 8412526040113757855906) (lf 53331750395921) (lf 811091) (lf 1376363)) (node (lf 8781505959783715618958) (lf 53332555767885) (lf 3187075) (lf 15435915366))) (node (node (lf 10134610055) (lf 9298023808194401697964) (lf 61029942616135) (lf 3293515)) (node (lf 18790662152) (lf 1477237857751433224) (lf 130307497500845) (lf 3441021)) (node (lf 11342749833) (lf 1728595) (lf 16712130791) (lf 131953475846196)) (node (lf 132503030800529) (lf 139103053652125) (lf 3277077) (lf 132503030800529))) (node (node (lf 112710479126669) (lf 35738356260913) (lf 9076870068535266394278) (lf 3539287)) (node (lf 10403111055) (lf 15906513101) (lf 140203907735783) (lf 11275567132)) (node (lf 4094042157) (lf 1540278906820018198) (lf 16980598971) (lf 15033983072)) (node (lf 4228276263) (lf 15101321435) (lf 3309863) (lf 4228276263))) (node (node (lf 7674638256168252850312) (lf 1613893) (lf 132506789388457) (lf 3424613)) (node (lf 1368227) (lf 16040730831) (lf 62129856716849) (lf 1335380)) (node (lf 3288719399) (lf 16644833497) (lf 139105000063164) (lf 123159664394326)) (node (lf 94905178124558541550665754) (lf 193520556818524) (lf 3522869) (lf 94905178124558541550665754))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819325083) (lf 123709890961617) (lf 3506487)) (node (lf 12013723795) (lf 6778560517) (lf 909419) (lf 3408231)) (node (lf 55528894275589) (lf 16040845519) (lf 13577312605488510795824) (lf 2031651)) (node (lf 7449600047) (lf 16846135515) (lf 1720444884832075870) (lf 16644751446))) (node (node (lf 13221568645) (lf 68723570810925) (lf 13134568226422340206628) (lf 3342663)) (node (lf 188435) (lf 127008023044231) (lf 110016382146554406048989228) (lf 3482023)) (node (lf 6912532487) (lf 101553901350691461298487312) (lf 2023651) (lf 17047027838)) (node (lf 62126769446957) (lf 68725718556749) (lf 3293443) (lf 2031851))) (node (node (lf 7305658333200028598407) (lf 8523358271) (lf 13208364209916567371846) (lf 3375445)) (node (lf 14698127515) (lf 1925327) (lf 1957999) (lf 3408255)) (node (lf 483375) (lf 5839151123) (lf 16712130777) (lf 12885590080)) (node (lf 12550840499) (lf 69825498701915) (lf 3490073) (lf 12550840499))) (node (node (lf 113809185431687) (lf 175926223011888) (lf 62129454243941) (lf 3318163)) (node (lf 999903581619536014) (lf 15906611405) (lf 132507191861423) (lf 123155772080156)) (node (lf 7315365933) (lf 119311441649815) (lf 2072701) (lf 2031811)) (node (lf 170427658059798) (lf 15101321423) (lf 3260715) (lf 170427658059798)))) (node (node (node (lf 1597573) (lf 9224227824150620029082) (lf 1013431976714764448) (lf 3440955)) (node (lf 237587) (lf 1630279) (lf 1958123) (lf 3539303)) (node (lf 99517145063557) (lf 6510223439) (lf 1085498367919587504) (lf 1376323)) (node (lf 11879702671) (lf 16846119067) (lf 1148555360443678942) (lf 15772418144))) (node (node (lf 1105927) (lf 139100906021045) (lf 1062977070778040516) (lf 3457353)) (node (lf 712727) (lf 5436399625) (lf 132507057823949) (lf 3252619)) (node (lf 127005338427527) (lf 132506252353741) (lf 2056403) (lf 12080283700)) (node (lf 132503030849705) (lf 105181121517887267174711324) (lf 3449251) (lf 16913465468))) (node (node (lf 73733) (lf 140200686117051) (lf 13208364209366475784230) (lf 3490133)) (node (lf 990879889489084556) (lf 7315529805) (lf 69826572574799) (lf 3539327)) (node (lf 1532077) (lf 981902380672499858) (lf 8523849851) (lf 12885778496)) (node (lf 1482805) (lf 69825364451415) (lf 3293467) (lf 1482805))) (node (node (lf 1187857) (lf 581699) (lf 132506789404901) (lf 3440993)) (node (lf 15100813457) (lf 6376005711) (lf 140203773255855) (lf 1376419)) (node (lf 12684992677) (lf 9076798002144061571222) (lf 1711436586065690684) (lf 15435874388)) (node (lf 16711688373) (lf 17114587355) (lf 3211569) (lf 16711688373)))) (node (node (node (lf 1335443) (lf 68723839311931) (lf 1859683) (lf 3350935)) (node (lf 434205) (lf 5839052807) (lf 68727060930661) (lf 3211631)) (node (lf 125906229502117) (lf 6510223437) (lf 1007715) (lf 15033761888)) (node (lf 16040452263) (lf 68725987057755) (lf 1148553160883421374) (lf 126459138850916))) (node (node (lf 4765048839) (lf 139100905971885) (lf 1062977070777794724) (lf 3195211)) (node (lf 14429642887) (lf 1477224662940811272) (lf 132507057627309) (lf 3375485)) (node (lf 11879653543) (lf 1080987069898670284) (lf 1728691) (lf 126455917625396)) (node (lf 132503030833321) (lf 139103322218701) (lf 3293453) (lf 132503030833321))) (node (node (lf 9887652997286160605188) (lf 17114325167) (lf 127008828350631) (lf 3424599)) (node (lf 990895282853224588) (lf 100344827939109294114897932) (lf 69826438094895) (lf 9664364560)) (node (lf 1053944579064430754) (lf 52232641470535) (lf 8523833403) (lf 688195)) (node (lf 12148170917) (lf 12913288357382577635406) (lf 3309861) (lf 12148170917))) (node (node (lf 7674566190327676371080) (lf 1630403) (lf 132506789404841) (lf 3539297)) (node (lf 303139) (lf 7449862223) (lf 1974385) (lf 548899)) (node (lf 15906218125) (lf 136904298930391) (lf 139105067180253) (lf 2031700)) (node (lf 16644571316) (lf 17114587343) (lf 3375413) (lf 16644571316)))) (node (node (node (lf 73733) (lf 68723839311925) (lf 1876069) (lf 3473729)) (node (lf 696373) (lf 98531217821735768159698950) (lf 68727060930605) (lf 3375473)) (node (lf 8412490009117514285188) (lf 7584096337) (lf 811059) (lf 1925288)) (node (lf 1450033) (lf 68725987057749) (lf 3195139) (lf 131956831289446))) (node (node (lf 11208351879) (lf 1564735) (lf 61029942616103) (lf 3342667)) (node (lf 1270046982634954770) (lf 12175328519692063703106) (lf 139104127393965) (lf 3506557)) (node (lf 15637815465) (lf 5839167571) (lf 16712130775) (lf 16644472884)) (node (lf 1466419) (lf 1135030266232520908) (lf 3375385) (lf 1466419))) (node (node (lf 112711552868493) (lf 1441187619047702576) (lf 8781695141208057757862) (lf 3391835)) (node (lf 12819062935) (lf 14027432077) (lf 132507192058063) (lf 98966515908636)) (node (lf 3288702989) (lf 1540282755446259734) (lf 17114816731) (lf 15436636262)) (node (lf 3422871575) (lf 123710025162959) (lf 3326247) (lf 3422871575))) (node (node (lf 7674638256168252833928) (lf 5704884293) (lf 136904835899561) (lf 3457381)) (node (lf 1466531) (lf 14027448463) (lf 62129722695729) (lf 14362632278)) (node (lf 4228259887) (lf 1794139) (lf 139104999932092) (lf 125358687682646)) (node (lf 12819341499) (lf 193520556818512) (lf 3359031) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 16845889723) (lf 123709622460577) (lf 3522871)) (node (lf 12013756563) (lf 55531042086981) (lf 876643) (lf 3424615)) (node (lf 10773132750418740527108) (lf 16040714383) (lf 13577312605488242360368) (lf 2031779)) (node (lf 7449468943) (lf 14832853147) (lf 1720444884832075838) (lf 138552827412566))) (node (node (lf 11074117765) (lf 95507501207548606221221916) (lf 13134550210374361710628) (lf 3375433)) (node (lf 5838659603) (lf 963883583311200390) (lf 110016824881924623630434348) (lf 3539313)) (node (lf 10847144907794593103878) (lf 132506252353743) (lf 2023635) (lf 105565196386356)) (node (lf 62126769446929) (lf 68725718556701) (lf 3326211) (lf 16912449643))) (node (node (lf 1122313) (lf 69823350956079) (lf 13208364209916567371814) (lf 3391829)) (node (lf 120407060603027) (lf 1053962173398220994) (lf 69826572574823) (lf 3441023)) (node (lf 876591) (lf 14698602707) (lf 16712016089) (lf 117660629778496)) (node (lf 12148170899) (lf 53332690001999) (lf 3522841) (lf 12148170899))) (node (node (lf 11745239183) (lf 12953575585) (lf 7047274597) (lf 3342687)) (node (lf 999903581216882830) (lf 15906480269) (lf 140203773452495) (lf 10469859356)) (node (lf 11879686309) (lf 118211661586583) (lf 68727732019293) (lf 14362001492)) (node (lf 170428463366166) (lf 17114603743) (lf 3309867) (lf 170428463366166)))) (node (node (node (lf 1204359) (lf 1548349) (lf 1013431976714698912) (lf 3178813)) (node (lf 434195) (lf 5839118407) (lf 1925347) (lf 3178861)) (node (lf 125906229469349) (lf 7583965263) (lf 1085498367919390896) (lf 1597608)) (node (lf 16040468655) (lf 9224371956933029675162) (lf 1148555360443678910) (lf 131956428636256))) (node (node (lf 2617319431) (lf 139100906021021) (lf 1062977070778040484) (lf 3490121)) (node (lf 5838659603) (lf 7047012361) (lf 132507057823917) (lf 3449251)) (node (lf 783718705347707014) (lf 123709085556881) (lf 2056371) (lf 117659824472116)) (node (lf 132504104607919) (lf 139103322218715) (lf 3514795) (lf 17047683198))) (node (node (lf 139273) (lf 140200686117039) (lf 131407277777095) (lf 3539285)) (node (lf 990895282853224602) (lf 6241755205) (lf 69826572574767) (lf 11275468816)) (node (lf 1925293) (lf 6241820741) (lf 8389615707) (lf 15772155968)) (node (lf 3557187621) (lf 69825364418639) (lf 3326235) (lf 3557187621))) (node (node (lf 44533509398537) (lf 680003) (lf 136904835916005) (lf 3473761)) (node (lf 15101075617) (lf 7449747535) (lf 8855513644349823500462) (lf 12080021539)) (node (lf 11611185293) (lf 9076770979996205891734) (lf 1711436586065559612) (lf 876628)) (node (lf 16711590057) (lf 140202699579599) (lf 3244337) (lf 16711590057)))) (node (node (node (lf 1597587) (lf 68723570860085) (lf 6913040483) (lf 3375425)) (node (lf 696349) (lf 6912794631) (lf 62129722662989) (lf 3285391)) (node (lf 125906229436549) (lf 7583965261) (lf 1007699) (lf 15302197348)) (node (lf 16040583343) (lf 68725718605909) (lf 9408965512754617893054) (lf 15301697636))) (node (node (lf 11208302727) (lf 139100905971869) (lf 1892455) (lf 3244363)) (node (lf 117657878806662) (lf 1477237857080344584) (lf 139104127590605) (lf 3391869)) (node (lf 11342766217) (lf 1008921229322190992) (lf 1126035161941164210) (lf 12080472116)) (node (lf 132504104607917) (lf 123709890863261) (lf 3244303) (lf 132504104607917))) (node (node (lf 86321394720901) (lf 1144019871287689390) (lf 131407143297191) (lf 3473751)) (node (lf 10805797015) (lf 14027432133) (lf 110620845065368920025317422) (lf 9664552976)) (node (lf 1417261) (lf 1540282755446358086) (lf 17114833147) (lf 1597524)) (node (lf 12685058213) (lf 123710025195735) (lf 3211559) (lf 12685058213))) (node (node (lf 7674638247921714299016) (lf 1728707) (lf 136904835915945) (lf 3375461)) (node (lf 319523) (lf 14027448519) (lf 62129856946225) (lf 1597603)) (node (lf 8707709976289488437388) (lf 15034163414) (lf 139104127525053) (lf 16912449620)) (node (lf 4228358203) (lf 1843297) (lf 3391797) (lf 4228358203)))) (node (node (node (lf 303109) (lf 35738221912093) (lf 59930430971941) (lf 3506497)) (node (lf 5704687645) (lf 127008023109831) (lf 68726792429645) (lf 3408241)) (node (lf 1368103) (lf 6510223377) (lf 679987) (lf 16107503728)) (node (lf 35737416622097) (lf 53332555767837) (lf 3227907) (lf 16644882534))) (node (node (lf 13355835527) (lf 4362592315) (lf 57731273252903) (lf 3391821)) (node (lf 1270064574820999186) (lf 1695949) (lf 8855504637150434525356) (lf 3539325)) (node (lf 15637749897) (lf 6107603027) (lf 17114783975) (lf 138550545711156)) (node (lf 434227) (lf 1008927827197264028) (lf 3408153) (lf 434227))) (node (node (lf 95118293049477) (lf 1441187619047702576) (lf 9076843046387410583718) (lf 3277149)) (node (lf 999887088542466190) (lf 14832738501) (lf 132507192058031) (lf 105563585773596)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 17114816699) (lf 876611)) (node (lf 4228177943) (lf 140202833862871) (lf 3162411) (lf 4228177943))) (node (node (lf 188435) (lf 6778626117) (lf 136905372803241) (lf 3506533)) (node (lf 1859747) (lf 14966972615) (lf 62129722499121) (lf 15033720928)) (node (lf 7449485359) (lf 6376104027) (lf 1139548160517701820) (lf 126458199326806)) (node (lf 12685107355) (lf 193520556802128) (lf 3408183) (lf 12685107355))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19b23d8c29306ad 0x16223d9c5c10d5e 0xcf41ac47b58a9a 0x15ac28b83508f6f) (w 0x93412781548f73 0x93e28b8588849b 0xf9407280410611 0x19e23ddc18b031e)) (q (w 0x1efe34f87bd8d72 0xda23e0c5090856 0x19423e1c54107de 0x1f1e31387c58d86) (w 0x16f43e4c6c30bf9 0x1f3635c86b68f97 0xb7c06947cf8cd6 0x174408447d185c6))) (q (q (w 0x42600285990b36 0x16322ccc4c70b0d 0x16f22cdc5270a5a 0x2ec1ac85d18f8a) (w 0x14640f147d3809e 0x1b1c30287d58b12 0x195432c85ad0b5e 0x16be28f83588b5b)) (q (w 0xdb23ebc5570af1 0x150c15447d98a82 0x1b023edc36b06da 0x149c1b847dd8d86) (w 0x1f3434f436b86d6 0x1cfc3eb874086e3 0x1cfc25587328fbf 0x12ac3b547e18e76)))) (q (q (q (w 0x11123f1c7730eee 0x155c2be47e5882e 0x194436186448fcf 0x16cc35485208fd3) (w 0x1fae35c86188d53 0x19a23f6c6b30c69 0x1fc636087ef8d86 0x9540aa47f387fa)) (q (w 0x1a2435286568feb 0x1fe628d84268fef 0x19423fdc6b90c8d 0x19ac1ff47ef8fde) (w 0x1ffe33986708ffb 0x1fac2fb48018c3e 0x20162a685849007 0x1612324c6af0c91))) (q (q (w 0x1ae433548078a2e 0x202e2a685869013 0x1622406c5570af5 0x20462a6880f848a) (w 0x98a409c6c30c2d 0x1b042d988158c2e 0x20663e48616902f 0x160240dc6c30d39)) (q (w 0x2064131481d8956 0x179c332863a903f 0x15f2410c149057a 0x16a42f44823841e) (w 0x8dc2be45e98292 0x209e263858a904b 0x62414c6b90bed 0x16023b2c7070eca))))) (q (q (q (q (w 0x192a415c3bb0962 0x1b02416c67d0d4a 0x205c2c548139026 0x1936339864c902f) (w 0x1a0a417c4930b01 0x154c2c446838d86 0x20ce2ac838e9063 0x52241ac3b3058d)) (q (w 0x206c36045e78bce 0xe1e1c3840c9037 0x209241bc81b0b0d 0x31c1c748398772) (w 0x93c1ac40c78696 0x4bc0a881ca849f 0x20ee07d81f103da 0x79241ec81904c1))) (q (q (w 0x1aea41fc5b30bfa 0x10bc3be48418d5e 0x2116217876a9087 0x203a423c7c90d69) (w 0x28c28c87db0782 0x17f436081e703c2 0x91413186170b66 0x212612281e08fb7)) (q (w 0x212e122883d03c1 0x9843f5c7eb0d6d 0x15862b08536909b 0x135c15e87ed0d29) (w 0x195635786548d2b 0x21461ab884f8d8e 0x19b4429c6af0c55 0x215e2ab858c90ab)))) (q (q (q (w 0x1b1c300c6af0c01 0x216e2c481e110b3 0x178c42ec6ad0b3d 0x5c4260485f800a) (w 0x552430c42d0862 0x18da431c22d046a 0x217615e800510ba 0xffc432c7cf0add)) (q (w 0x21a60df81d290cf 0x18a2435c5150849 0xe3a436c6470d72 0x98a437c0c50766) (w 0x12dc2174871848a 0x21d628e81e090e7 0x55243bc1bf03c1 0x20d243cc22f0472))) (q (q (w 0x1fc42c448358776 0x37c102825690f7 0x16a42d3487d81ca 0xd4428d84228b4f) (w 0x16a62d586470cf2 0x181433cc6730cb1 0x22060ea81f290ff 0x19442d9866907f5)) (q (w 0xcf4441c3570ca3 0x20405e4885873a 0x2f612288768103 0x552443c5590a6d) (w 0x15642ad82c7097a 0x20d443c85810afa 0x222e1bb85489113 0x17da446c54d0add)))))) (q (q (q (q (q (w 0xffa2fbc3ff1012 0x223e2b588098f9e 0xfec448c80104c1 0x2256140874a9127) (w 0xbfc44bc275054d 0x15ba44cc04307e6 0x1cec10e889b909a 0x98244ec39d0ea2)) (q (w 0x27439948039006 0x228618e83fe913f 0x1adc2d588a38cd6 0x1254217889e914b) (w 0xe74452856b0926 0xbdc25a82c6914b 0x229e13a85110a1a 0x4d445388a51139))) (q (q (w 0x5540f781f10266 0x157c11e8191025e 0x1654248854b0aba 0x3ec29d88990b1a) (w 0x115422b84510086 0x219643283fa9133 0x2276288816b0a15 0x1522454c3630b19)) (q (w 0x2112455c59506c6 0x1adc2b68493092a 0x18642c685ab0a96 0x1d1410e826107e6) (w 0x7bc0f881330e5a 0x22ac11e8191025e 0x210a422c04301f6 0x1adc2b68493092a)))) (q (q (q (w 0x87413086190b56 0x1d1c0f781330e5e 0x8f40c88251025e 0xbfc2c685950a96) (w 0x3ec13a8845054e 0x17f443b48438086 0x87413086170b66 0x22b602c8076908b)) (q (w 0x13c11186d10dba 0x16f430b80bb04c2 0x2b40f385fd0b66 0x22b436948af908a) (w 0x16cc2de80bb009e 0x79c04a85fd0dbe 0x4dc4578727015a 0x55409781ef026a))) (q (q (w 0x157c11e819104a2 0xbdc17f858d0b2a 0x9d415382c50606 0xd4c021811f01f6) (w 0x7bc38842c59086 0x115c22a82c48da7 0x130a162c53b08a2 0x1cea421c50b113a)) (q (w 0x4d44538751108a 0x12442ae815503de 0x10c07d812f023e 0x22c64538154915b) (w 0x1634459c2ff054d 0x6441288253115a 0xd4c0218275047a 0x62409a812e915b))))) (q (q (q (q (w 0x22ce4598594916b 0xd4c0218275115a 0xb1422b84510a76 0x4d445848ad9132) (w 0x1634097855d0abe 0xd8c0c887710ee6 0x22c602180fb1156 0x62445bc55f02a9)) (q (w 0xbfc288889d0b1a 0x1e043c182a705ee 0xb1445685491162 0x3ec29d82751132) (w 0xb1622b84510086 0x212a44cc7eb0ad9 0x792456c1bf043a 0x6fc1ae88b190fe))) (q (q (w 0x12742b648b9815a 0x22f6339862e9177 0x1d1245fc4f70ad9 0x7bc0f8872d115a) (w 0x16c42e348ad823e 0x1de445687108b8f 0x143439d48ad858a 0xd42460c493092a)) (q (w 0x25c36e48c38502 0x19ac18583fe918b 0x1adc39d85ab0a22 0x1534452c56b114a) (w 0x4cc09a87411182 0x115422b845103de 0x124c45248c1873a 0x15340998135085e)))) (q (q (q (w 0x115c22887410e66 0x2296460839d08aa 0x12324c6490d75 0x22922cfc5a10b3e) (w 0x9a22d0c1ef013a 0x22b2134c1910312 0xe3404548a5813a 0x45c29b80190ac6)) (q (w 0x23060a9815103aa 0x14dc2b1838d01cd 0x7cc08c80091076 0x54c0c981911182) (w 0x3ec097814b02a2 0xb6c261438d8aca 0x223a463c50d0a22 0x231c38f831d092a))) (q (q (w 0x1534097814b0312 0x159407d871d0e4a 0x10ba447c39d0e2e 0x15342b58493071a) (w 0x232613d87b8918f 0x230421784310926 0x1adc4638741025e 0xe742b280fb0c8e)) (q (w 0x130418585109183 0x10c413d82e1056a 0x52c0a98189085e 0xa3413a812f071a) (w 0xe362b2804301f6 0x1c2c12280b903cd 0x1c2439281ed071a 0x23042d585ff0c52))))))) (q (q (q (q (q (q (w 0xddc1b0836306ca 0xfdc29d82750a92 0x22944478455023e 0x115c16288ad0b42) (w 0x15ba162c04308a2 0xfdc1bb438d841e 0x223e1a385608b43 0x15aa452c2810e65)) (q (w 0x16c430348ad85a2 0x552463c1e11183 0x16c42fd48cb8252 0x217e42f81488bf7) (w 0x15aa466c1f10e11 0x21541ff48cf8926 0x234e04e870891a3 0x108a2f1c5e30291))) (q (q (w 0x7bc38548d58a2a 0x18de31b82bc91af 0x2366119822b02a9 0x15ba3f5c7eb0ae5) (w 0x191c35b83510a2e 0x1a9435145ab8b56 0xaca351c66f0c8f 0x11ac35bc3ff10aa)) (q (w 0x1c7c38b831d0502 0x237604e873e91b7 0x237e140846b0565 0x22a62ab88a90a91) (w 0x64409781ef11ba 0x238602180fb1156 0x238e07d88b50a21 0x23963a081ef0e49)))) (q (q (q (w 0x238647088e7813a 0x15741f680c5071d 0x1cfc0f7872291d3 0x114429d88e091d7) (w 0x12ec21748e188ae 0x75c0b681188977 0xac14582df0b02 0x4cc44048ed885a)) (q (w 0x23be25b88ec9103 0x69c191846b0f81 0xa0403b86cf0e3e 0x1c5c0c981890046) (w 0xb9c16d8155023a 0x3ec24984bd0962 0x8e2ad84910202 0xe4416c850b11b5))) (q (q (w 0x5b408d47c1851a 0x8c3e0858103ae 0x156424882c711de 0x9d412c88810a6e) (w 0x4ba011c13301f6 0x3ec0f6811b0296 0x23b408dc70b0266 0x46a3e0c13301f6)) (q (w 0x2441d411b8266 0x14dc0ea88810232 0x46c25b82c70ab2 0x8c3e0848b02e2) (w 0x4cc02180fb04ea 0x114429d854906c2 0x8e14f845508ae 0x1a9a08dc0e900f9))))) (q (q (q (q (w 0x1f0631085090b62 0x14bc1ff83910af9 0x91440f88489077 0x18b6352862c9103) (w 0x27446248db8b86 0x21e04381ca91db 0x2124477c519101d 0x16ce2d985fd0d82)) (q (w 0x212a2fec3fd0cd2 0x1ce42bd81bf041e 0x222424584910e9e 0x4a40f881ef11da) (w 0xa7c08f80fb04ea 0x2202360c2c511c2 0x1b3c0ec81a7037a 0x352478c0e501d2))) (q (q (w 0x1b3c07488f380ae 0x2cc3ed8019034e 0x8dc478836506ce 0x1c2c13a809d0e12) (w 0x1b6a1b3c275106a 0x186c13147db812e 0x836061820c906b 0x6442fe83c106cd)) (q (w 0x1f6c38e812f0326 0xa7c021811f01f6 0xb14470870b063a 0x1b3a011c6c10046) (w 0x7b44694367809e 0x8e36080230bfb 0x19d2478c4b9085d 0x83c303883b0b62)))) (q (q (q (w 0x16c60de884b1092 0x39a303c3610a91 0x64c0a881ed010e 0x10c07d812f0322) (w 0x64c2d8870a8327 0x12c416385590a6e 0x1c7c471850d0616 0x14ec13a836306ca)) (q (w 0x54c14f8457023e 0x10c07d812f0312 0xb1447086c10046 0x14ec2a4845108aa) (w 0x114429d860708a2 0x54e1cd83508047 0x62639181ef11b9 0xd6a011c2c50046))) (q (q (w 0x2b40df81939162 0x16c61e4888488ab 0x22da303c33d08a9 0x1abc2e046c18922) (w 0x1c4a41dc61b0b83 0x155c2c7488583de 0x22d607d88b4916f 0xfdc29d80231115)) (q (w 0x4a4388802388a2 0x237607d812e9117 0x86c37048e18086 0x6fc44487791096) (w 0xddc396829f1152 0xfdc13a87710e8a 0x222c22b811f01f6 0x14ec0f780230a92)))))) (q (q (q (q (q (w 0x86e011871108a2 0x86c444c1f10e21 0x174405d421b8046 0x13ee27d83fc8ba3) (w 0x222e1ad851f03c9 0x2ea454c51f06b5 0x226a41dc2651076 0x1dda471c54d048a)) (q (w 0x8e10d8023058a 0xff210dc6b10b91 0x2ea162c35d0fde 0xf2439245c991b6) (w 0x94c2cb47ef8e26 0x200640083fe91b7 0x74a47ac31d0589 0x12542b548039006))) (q (q (w 0x82c104853691ef 0x1274112856c8417 0xc7c33883fe91f3 0x1fb433146718ce6) (w 0xf561ea87ed857a 0x236a0ffc1ff0475 0x21fc1ad423b8abe 0x22ca0f4c1e911b7)) (q (w 0x3ec09781911156 0x1cba097c04304ea 0x1c9a455c8af108a 0x22ac3a387450c0e) (w 0xbdc1818595047a 0x9d414682a705fe 0x115419e8776854f 0x1b04153873f0f0e)))) (q (q (q (w 0xa3407d811f0aae 0x20640f342a78086 0xf9c2c6445584c6 0x4a40f88137054e) (w 0x114445a812f03de 0x206602184570a76 0x20643bd88b90e61 0x47c153858d0782)) (q (w 0x7bc02188b5051a 0x4bc09b81f10252 0x14ec22884570046 0x1dee04e8768854f) (w 0xa9c2a483750e62 0x114429d812f03de 0x1de2097c02308ae 0x14ec2a442a7813a))) (q (q (w 0x1e24303877888af 0x2394146845706ea 0x8c097811f0f26 0xb84217412f88a2) (w 0xd42303c43108a3 0xa042b987938c92 0x22ae0f787149033 0x22be28882db0a19)) (q (w 0x140a459c29f06ed 0xda43974837906e 0xd6c28d844491cb 0x23f619082b891f7) (w 0x161247fc06700f5 0x1abc3634901898e 0x11bc20c845e9207 0x16406a49058a76))))) (q (q (q (q (w 0x21b643682ba920f 0xda2420c8410cf5 0x1a2a484c34707ae 0x136c39d490b8ce6) (w 0x243e1f38590921b 0x18ba219c27b0865 0xc04278462f9216 0x134426988209217)) (q (w 0x244e3e382b69223 0x140c350c6af0d41 0x112248ac4470d0e 0x196428e86730d16) (w 0x245e28a84448cb3 0x19661ad865903d1 0x108a33dc6af0cf5 0x240c343482d905a))) (q (q (w 0x1a2635286889207 0x246619383dd0821 0x103248dc3b70825 0x15b248ec3d70762) (w 0xac4215491f892a 0x19f6352867c9243 0x15ea315c6a10c55 0x131c3b646a18956)) (q (w 0xcf43bf49238ee6 0xa4c3c149258eda 0xe601c845e924f 0xdc62b583710a11) (w 0xaea494c52b0b1d 0x169c002492b8642 0x141c31582b88b4f 0x111a496c321098e)))) (q (q (q (w 0x188c310492f882e 0x188e19085088c43 0x1122498c33300f9 0x163a499c293082e) (w 0xf403949358d82 0x240c2c5403d806e 0x1a1e3578686926f 0xae2357c41908b1)) (q (w 0x138c36049398f8e 0x164249dc5950b22 0x14642a581e3047a 0x8ec3fa893a927b) (w 0x16423fac53f09b6 0x24fe360815504a6 0x164e2c985230b29 0x3e4013816f0239))) (q (q (w 0x47607e81ca804f 0x13ca0e5c4910ac5 0x12342774491891a 0xaa613a82a889df) (w 0xd3213cc2790835 0x9cc145434d84ee 0x4c607d81308517 0x12fa20dc48d09e1)) (q (w 0x122c26044bf8916 0x122e24584c28983 0x21a08cc0f90231 0x123448540878412) (w 0x12a624184a88413 0x1292253c483094d 0x3dc09344a58906 0x49e136829c81ef)))))))) (q (q (q (q (q (q (q (w 0x1362083c0f5020d 0x121426b429d890a 0x135e23389328987 0x24420a7c14f114d) (w 0x6343dd44d9890a 0x13c6234892c831b 0x1207ac0f50211 0x167400241098b4a)) (q (w 0x162d1800489e7 0x5222b1c5df0291 0x17940a445958bc2 0x167630481fa8293) (w 0x7ea2d1c60b03f5 0x18cc15e41fb8c1a 0x177e31a82bc8b4b 0xaf22f0c6390579))) (q (q (w 0x18f415e45e58c76 0x182631f82d4857b 0xe0216ac64105a9 0x1aac29043818cba) (w 0x1676361859c8a43 0x18222d1c6b90b45 0x1ae41c046098d72 0x148635c85208703)) (q (w 0xb522dcc6a50b71 0x19cc2e242d58d4a 0x158e35885628b8b 0x13ca2d2c6b10b49) (w 0x1acc2ca44f38d66 0x177e35985de8b2b 0x17622e9c6ad0ba5 0x1a5c00245d98d5a)))) (q (q (q (w 0x52634b8148800b 0x16d22f0c6970bc1 0x19942e645b58cca 0x42633281088b9b) (w 0x173a2f2c6650bc9 0x18542ee45cf8c2a 0x17ce30a85f28bbb 0x6213bc2770031)) (q (w 0x9d400c427384e6 0x182e387801884eb 0x62306c7570031 0x1d6400c46158e86) (w 0x18d63ae80188c67 0x6231cc75b0031 0x5c16340198e56 0x18ee37b82c6802f))) (q (q (w 0xb1a006c00d058d 0x1c0c31d40138026 0x9e607f8278858f 0x182a043c0fd010d) (w 0x1bec30640fd8dda 0x183637986148c17 0x18d230ac6fd0c65 0x1bfc31c46338e02)) (q (w 0x6637880188c6b 0x3400980170ec9 0x23040f146398f4a 0x15f231ec6cd0c77) (w 0x188a31fc4bf02e6 0x1cd2311c1a7092a 0xa542cf46418526 0x19761ac835d068a))))) (q (q (q (q (w 0x199610e82230db9 0x102231fc63f0af1 0x16b43db4673864e 0x109428a856a8d2f) (w 0x2172212c7bd0f9a 0xaea352c341067e 0x155c2c846ab91a2 0x1ac6052859e8d5b)) (q (w 0xaf2359c3c51061 0x2fa35cc3130632 0x71410640838106 0x13141e0858c8d87) (w 0x1bde0e0885e8de7 0x15641f5834710dd 0xd24059808a8dfb 0x12a20e3c0c1038e))) (q (q (w 0xaf2254c5e50d22 0x1fc41fd46ff8796 0xe4c1e286b30e03 0x1c3e0e181e28e07) (w 0xe4c1a8472b814a 0xe4c1e283fa8e87 0x15041f986ac8eaf 0x1d6e2a086ac8eb3)) (q (w 0x15f23aec51f03c5 0x52430847bb8ab6 0x142dd46118452 0xb96172857c800b) (w 0x18e2315c62b0575 0x20c61b683f107d6 0x111242ec08d0211 0x183242fc417098e)))) (q (q (q (w 0x18360068013002e 0x782437c05700f9 0x124c28048a78a32 0xffa485c80d11a3) (w 0xbd428043198632 0x1ac605486b09223 0x1f52496c7dd0b79 0x19d433488c10fba)) (q (w 0x24ce1ce83fe8fab 0x120c244856d0f4d 0x25062a6891e8f4f 0x15aa113c60f044d) (w 0x15442b7460f8912 0x25162a085969287 0x251e05980b50ec9 0x25260be817f0b0d))) (q (q (w 0x229e0be817b114e 0x129a4a5c5630bd5 0x65443144a782be 0xaf2246c0fb091a) (w 0x5ec0f345f38be6 0x120c307494d82fa 0x253e0ad85728c1f 0x2824a8c2151285)) (q (w 0x5ec4974005800a 0xbd4222495382fe 0xfcc2c8495585e2 0x17be2cf85ee92af) (w 0x108a4acc4db0a21 0x2341d6495b882e 0x17842cf865f0122 0x14bc2be495d8c6e)))))) (q (q (q (q (q (w 0x1474211495f83b2 0x258e169842292c3 0x9824b2c20f04c1 0x23542b649678482) (w 0x25ae2b4842a92d3 0x15aa4b6c31f0575 0x57c4a7496f894a 0x25c61e0836a929f)) (q (w 0x25c2306c74f0c19 0x121c211474f851a 0x15542c349718906 0x25d6259880c92e7) (w 0xcac03c4235846a 0xa7c184497780d2 0xfc4034832b09ba 0x179434884a48613))) (q (q (w 0x25ee34d84c292f3 0x18524b3c21512cd 0x1e0400b800d0026 0xff442a82ba8c2b) (w 0x2156107888c8f03 0xd424bec8c103cd 0xecc31c497f867e 0x23bc0f149818776)) (q (w 0xaea477c7c90fba 0x24d24c1c5c30c5a 0x6be0db81af049a 0x16220dbc285056d) (w 0x2104211424d8fba 0x11640ca8154850b 0x12cc295855b08be 0x18e249ac5810afa)))) (q (q (q (w 0x213444649859056 0x261e2ad857a909b 0x24fa380c7010f69 0x8d43ad8857032e) (w 0x262e26f84609313 0x116a4c6c54d10c9 0x11cc26d858d0a56 0x16342958458931f)) (q (w 0x263c26d80231323 0x2304346498f88e6 0x265612a893a9327 0x226a4cbc23311b2) (w 0x98244dc3a30446 0xf142f248999132 0x1f2c0f349998796 0xf1431b47cb8176))) (q (q (w 0xcfc3a1499b8796 0x267611b895e8e87 0x20aa4cfc3f30ef1 0xe442d449a1846e) (w 0x155c406857d0926 0x26961ce83fa9347 0xa724d3c31b07fd 0x14c422f429d8d36)) (q (w 0x12542d449a986e6 0x1f240f149ab873a 0x153c2b549ad8c2e 0x12743f58264935f) (w 0x91447747eb8442 0x11640ca88dc91df 0x170441a49b188be 0x9e62478278906b))))) (q (q (q (q (w 0x123e12288ef1029 0x161a40ac7c903cd 0x65c27749b38fba 0x1d6e3ad8857136b) (w 0x9da172c2e51019 0x1fc42c249b78692 0x94c2c749b987f6 0x6e40d886c102aa)) (q (w 0x6c403380789377 0x138c12a858e937b 0x26ee4dd8510937f 0x106a4e0c5390a91) (w 0x13c4b649c385f6 0xacc17883fc92db 0x12c05d49c5861a 0xab615680ba938f))) (q (q (w 0x108a4a9c95304c5 0x49a4e4c27f093e 0xad2093c2b30096 0x49c15d49cb851a) (w 0x127c14387b8824f 0x6a24e6c7cd0ff6 0x48c0f0494b9296 0x4940f249cf8486)) (q (w 0x178c08486b113a3 0xbac22249d38bce 0x68c13249d585de 0x27661f4836893af) (w 0x116a4edc163020d 0x14e42c18459025e 0x277610e856c825f 0x113e22783010551)))) (q (q (q (w 0x1b124efc31f07f9 0x153441b49e18a42 0x12ac2bc4837892a 0x195c323850093c7) (w 0xc84315862293cb 0x19e436585868c47 0x14fc26d81ae8c57 0x279e227858c835f)) (q (w 0x13c22b8c49f0ae1 0xdc01c44f18526 0x19a43e28358806f 0x27a628b83588073) (w 0xaa201cc03907f5 0xd241b7836d05fe 0xa4422249eb8a7a 0x1a8c1ff49ed8992))) (q (q (w 0x145c01c49ef8a0e 0x20242b949f190ca 0x27ce02c807c9013 0x27d62578115085d) (w 0x27de22c802308b5 0x16c24fcc419085d 0x10b22d8c7250526 0xfea4fdc46f0832)) (q (w 0x10644fb487b90f6 0x11124fec53b08de 0x174c31b49ff8fee 0x1122500c1070ba7) (w 0x206c2804a038fee 0x281629c86ac9037 0x24aa278c04f09e1 0x1a0c47d492b809e))))))) (q (q (q (q (q (q (w 0x214c36348fb8f8a 0x240c2c34a078576 0xf0c1a180389207 0x1f3c2b94a09872a) (w 0x1f3e1d0849b1142 0x8844a7c94f04c9 0x1cac09186f69417 0xd6a37bc1e703c6)) (q (w 0x106429b4a0d815a 0x283e1d388e28a6f 0x16b2508c1ef0e51 0x161a509c3c9048a) (w 0x1b1435a825f117e 0x87429086a90c32 0x1534138826f037e 0x13144fe4271848a))) (q (q (w 0x28562718592917f 0x102a1c6c38d03b1 0xccc2074a1781da 0x14fc26d858c9433) (w 0x28761f385929437 0x287e27083f50b25 0x243a4dfc557137d 0x288629c855704aa)) (q (w 0xdba511c3290821 0x9821b7c36d05fe 0x289e10e8a25935a 0x1522514c4c50889) (w 0x115a515c53b08e6 0xe442054a2d88de 0x2b41af4a2f8616 0xdb21afc26f04da)))) (q (q (q (w 0xdaa518c3690082 0x2842519c0b50542 0x14f42a44a11813a 0x28de1ba8548946b) (w 0x12ac2174a398a7a 0x108c3df85009477 0x28f6075840c8f7f 0x2ea51fc1d7085d)) (q (w 0x26d42c84a41809e 0x290e29c89b58b1a 0x2916291852d1461 0x261a1c3c389070d) (w 0x5d426043898956 0x291e20c8430930f 0x292617c82fb0b25 0x22ea068c05b01a1))) (q (q (w 0x3ac20548bb8442 0x9140f14a4b876e 0x2b4527c1bf149b 0x69c190850694a3) (w 0x29560b984c094a7 0x162a52bc3471461 0x16c03e4a598fe6 0x8dc40e4a5b8662)) (q (w 0x155c11b86a094bb 0x1c34508875494bf 0x144c17d850c9423 0x298e2a089be94c3) (w 0x1bd63af86f51295 0x14423afc4e50a19 0xaa41b4494b89c2 0x2846508876294cb))))) (q (q (q (q (w 0xfae1a383eb06d9 0x1482533c34706d9 0x87413041cf839e 0x29ae2d781e494d3) (w 0x4c00680170c15 0x94c3614a6d8ee2 0x55436088d90d87 0x26da537c1b90362)) (q (w 0x150c1b5836d054a 0x29c60c7841a936f 0x21e426f81ad0a19 0x14fc22c4a738b02) (w 0x11742a1889694eb 0xdfc15e4a7788b6 0x14fc2304a7985a6 0x92c4104a7b89b6))) (q (q (w 0xac08c4a7d8492 0x10bc216816d14ff 0x12ac40e85790a56 0xe742a689b882db) (w 0x27b623489ec9373 0x255e2ab825512ad 0x243a540c39d0b55 0x78a293c52d0a4e)) (q (w 0x1f143e480ad0b5e 0x5cc0fe81549507 0x2762542c57d0af2 0x13ba4ecc541068e) (w 0x93a277c199060e 0x1baa543c2450792 0x88c43246eb83de 0xa042134a898746)))) (q (q (q (w 0x201e40383589517 0x23c2458c8b106b1 0x24dc2234a8d822a 0x91442c8586926f) (w 0x15341e48584951f 0x2a4e252856c9523 0xa2a375c6eb0e09 0xc7c1ff4705895a)) (q (w 0x262e094898a952b 0x225a54bc0a306e5 0x2a6e22d8a998602 0x1bba54ec4db025d) (w 0xc62375c6eb013a 0x6ac47f43198736 0x2a7e17c84128ddf 0x2a72550c30b07f9))) (q (q (w 0x1bac37c4a9d88e6 0xae015828a8dd7 0x1be6258832d0a25 0x263a4c3c2e7130d) (w 0x14ec4fb498f8a7e 0x14de29d853693ef 0x29e24abc54112ad 0x11d44c54a798906)) (q (w 0x217e232885e9317 0x27aa4e6c3a51399 0x155c17249eb801e 0x12a624184a885cb) (w 0x1faa3adc5410eb5 0x11ac31147eb834a 0x2a8e29f85908c47 0x1182539c47514e5)))))) (q (q (q (q (q (w 0x5b222ec45d0a4a 0x15044c4416d88f2 0xe4c1cd82bc88c3 0x1bac049885c9313) (w 0x29761dc8a5c90bb 0x144a436c86d06a1 0x3ac06a4aa58372 0xecc4124027804e)) (q (w 0xb842c04aa78ab2 0x1f243e28a6a9553 0x2aae16f802a94d7 0xa4c1a280a706b5) (w 0x2abe1bc840c955b 0x1bac0d486f50bdd 0x7dc0fc81e08bdf 0x21d643a84468deb))) (q (q (w 0x2022558c17f02fa 0x1112559c31d092a 0x29c1ac4ab58526 0x2284212866a956f) (w 0x198c1e94425892a 0xa4c1ad43d38bbe 0x1f1e3e38a0c9573 0x146c13f84970845)) (q (w 0x15041a38372892f 0x2bc0e181e49577 0xe9445683508387 0x165a456c7cd0ff6) (w 0x2a7c2064abd89d2 0x2afe1dc857e953f 0x2b062a083df06e5 0x2b0e19683b7081d)))) (q (q (q (w 0x2b160bd81830a0d 0x12a2563c251121d 0x12a6280850702be 0x15ba3f9c7f31201) (w 0x26b412f4ac98442 0x37a4d6c245037e 0xf3c4104acb81da 0x97a566c6eb079a)) (q (w 0x2b4635f8acf8c42 0x2b4e19783290019 0x2b561fe82cb07f5 0x13ca26cc6eb09b1) (w 0x1bac35244f38dd6 0x169e37585a68d4b 0x4222cfc6eb0b3d 0x1bac2f341098dd6))) (q (q (w 0x17a637585e88bcf 0x158a2f1c6eb0bc5 0x1bac2ca45638dd6 0x52637581488b2b) (w 0x208232ec6eb0cb9 0x1bac30848218dd6 0x2576375895c8c23 0x1ac2002c6eb0009)) (q (w 0x1bac4e946b18dd6 0x1bde37586f693a7 0x3da375c6eb14f9 0x197a53ec1090bb6) (w 0x4242f34ad78bc2 0x2b6e28e844c95b3 0x2b76366862104c1 0x141a56fc53910ad))))) (q (q (q (q (w 0x4c31a4ae1863a 0x18d63c68017001a 0x2aa23c6c5a70579 0x2543704aa985be) (w 0x232a572c09d15c7 0x7c07a48cb81f6 0xa9422f40f583a6 0x18da573c5430256)) (q (w 0x1e32574c3c70786 0x2b40f14aeb84fa 0xac2174aed837e 0x2bc6236845a95df) (w 0x1662579c7fb1185 0x12744104af58a9a 0x2be628e8ab495ef 0x163a57dc2930565))) (q (q (w 0x2b41ae4afd8a7e 0x10bc53f842c95ff 0x2c0610781d894ff 0x123e1e480ad091d) (w 0x2c0e1e48a1306b9 0x2832582c28d11bd 0x2743b84b078eba 0x1ce63d281ef0e72)) (q (w 0x1dc610882190bd1 0x1c723d2c2211041 0xe5c2b5471d8e72 0x20f457647398a9e) (w 0x14543418ab4907b 0x11a41fe87f30cd2 0x1fce1e484c7063a 0x284c2d7863d0b15)))) (q (q (q (w 0x2c261e480ad048a 0x228a585c1a51041 0x1fc07a4b0d8ff6 0x247c09281bf03c6) (w 0x153410e80bd1176 0x1f3436685fb1182 0x1fe1228af50d8a 0x2c0c2d7844310b5)) (q (w 0x91458483c91426 0x2c0e2a6885b815a 0x247c281825b0b31 0x1a243e6869d0d92) (w 0x131c24a86850d06 0x6f40f0425b8a9a 0x16b42d7863c83c3 0x91405688110c7b))) (q (q (w 0x2c4632488c2961f 0x21444804b138ad6 0x146c3438ab490a3 0x131c48088510d8e) (w 0x2b4448f48518526 0xfe01f82a8956b 0x2bfa568c08f13a5 0x276c2114aff8792)) (q (w 0x23c3c649db884e 0x28062508a00962b 0xa044bfc39712fd 0xaec16783fe962f) (w 0x13cc2f64b19862a 0x2c6e0d4804d0096 0x17a258ec24112e5 0xe942b54b1f8306))))))))) (q (q (q (q (q (q (q (q (w 0x153c1bf856a9643 0xff41ca86b89647 0x2ac2d34b2587f6 0x85c2b640a7814e) (w 0x15344804b278aa2 0x8840d2825e9653 0x2cb61cd83fe9657 0x2b4018802f1115)) (q (w 0x2cbe1c888a09117 0x175a598c1070855 0xbc41594b338b2a 0x2ccc07b4b3585da) (w 0x91c12085e69667 0x245e48b8598966f 0x15e259cc33d1159 0xe844d34b3b8722))) (q (q (w 0x2cf61218262934f 0x111a59fc0b10b3d 0x1fe2223c181030a 0xa6c1ad47f98502) (w 0xd42053c0a70b4e 0x26724b1c28712c6 0x197c1d5499d8772 0xf9c50c43ab8bc2)) (q (w 0x197e250856c8bc3 0x18361d883b70c19 0x2a4e34785511525 0x161a5a0c5510ad9) (w 0xa542d34b43848a 0xf9c5574b45857a 0x2d2614782bc968f 0xf3c2a68b390579)))) (q (q (q (w 0x88432f4b4b879a 0x2d1e0758b468cbf 0x2d020eec1dd0d51 0xa3c3c646a9842a) (w 0xbcc2804b418506 0x154c15e42eb85d6 0x116031804485e7 0x11b426d841914e9)) (q (w 0xe941cb8636969b 0x2d4628c856a969f 0x2d0613e82951681 0x2bc25a9c0eb155d) (w 0x2bc629f841909b6 0x215a5aac52b0859 0x10b25abc53f09d2 0x2bc3874b5988da))) (q (q (w 0x1cd4578873a8e1f 0x4625adc7330e82 0x10645ac41198972 0x55638e815496b3) (w 0x236243cc71d10f1 0x1c7443048d98e3a 0x210e38e884290c3 0x218a3fac71d0fe9)) (q (w 0x1c7449f48638e3a 0x3638e800c927f 0x5a009c71d0025 0x1c7423040178e3a) (w 0x24d638e893488c3 0x26ea4cbc71d132d 0x1c740d749bb8e3a 0x2a1638e8a84835f))))) (q (q (q (q (w 0x29ba539c71d14e5 0x1c745694a6f8e3a 0x1c7638e88ca95a7 0x179a465c00d0031) (w 0x158c1134b5d8486 0x1bae37583d2844f 0x18ca5afc2370fcd 0x18ce00680170026)) (q (w 0x2ae25b0c47514f5 0x4c4654b638fd2 0x12bc21748cb802e 0x10d25b2c47b0216) (w 0x2d9e23d810b095e 0x2da6006801701f9 0x55250ac2551429 0x8742b94b6b84aa))) (q (q (w 0x2dbe28c81d296db 0x291a5b8c27d06a1 0x8642f34b7388e2 0x88c36d4b758422) (w 0x2de604e873096ef 0x2c6058829506b5 0x164a5bdc417084d 0x27439d4b7d84aa)) (q (w 0x2e06075840e96ff 0x2af629f82551579 0x1ca5c1c4950855 0x21e43f34b8580ce) (w 0x12602480ba970f 0x2e260d681b502a9 0x33c02c80c302a9 0x143a5c5c87901aa)))) (q (q (q (w 0x8b44318b8909c6 0x12c42bc857b05b2 0x4c00c422d8aae 0xe062a78380971b) (w 0x18d61f683f50c69 0x74a5c7c4bd0afd 0x2e1a5c8c2190206 0x2da25abc3b916ae)) (q (w 0x132c2834b698026 0x2e4e0c080f68997 0x169a0e1c1c30e1e 0x2e56048809b0162) (w 0x169a575c28315d5 0x2baa5cbc0910136 0x43c523426b84d6 0x58e0b181d2948f))) (q (q (w 0x1b7a5ccc327081d 0x167c5a74b9b81d6 0x11ec2558b54973b 0x2a6c22f4b5593c6) (w 0x116a5cfc4771537 0x25c3744ba18412 0x1f943fb8ab89747 0x188a3fbc7350c82)) (q (w 0x38a311c281009e 0x17c0654ba589de 0x161445f8734974f 0x42c47848bf9202) (w 0x240602786d891e3 0x18145a586791729 0x116a5cac33d0bfe 0xec431c4ba989be)))))) (q (q (q (q (q (w 0x10442068ac3064e 0xca419786389757 0x38c20580c5175b 0x206412a80670722) (w 0x1254383820f11b2 0x3ac1f38bab0f56 0x55436086c29033 0xf641db86388d87)) (q (w 0xccc5d5841307c6 0x191c32b4baf81e2 0xbd44f28a0c9763 0x27961e982f105da) (w 0x2b450682ad07fd 0x2ece5018a0c855b 0x26125dac1231041 0x20e4557855907ca))) (q (q (w 0x261607587ad046e 0x230a557c3e51731 0x2ede3d58b0d961a 0x1eda5dcc3ed0c71) (w 0x1ba25ddc3c91426 0x2ef61c8839f104a 0x8dc36183c11429 0x8d45de8ba30072)) (q (w 0x2ef62ab8707067a 0x230a5dfc2371745 0x5525b1c33d16c6 0x62c0724bc18972) (w 0x2c46588856e9787 0x4ba46ac8d511ed 0x1b0a5e2c47709d2 0x1af446a46c391b2)))) (q (q (q (w 0x1254325864d0cfa 0x2b455c4bc79186 0xa4c15986270f8a 0x18843534bc9867a) (w 0x161c262845a9797 0x25864b081e2979b 0x2f3e0f1823d121d 0x18ea5e8cb970579)) (q (w 0x166231dc64f0a3a 0x2f42427cab9109e 0xe941cb830f0096 0x2f4e1a882b3056e) (w 0x196614d81250cb1 0x15540e089e112e5 0x2f564c9892e93c3 0x280a5ebc88b0175))) (q (q (w 0x2574053829b024a 0x26c048833d1312 0xb12053c3930736 0xc4e1e383130532) (w 0x2eea501c28d1419 0x126c57b4bd9815a 0x2c3c5ca81e695ef 0x2ae25edc0ad048a)) (q (w 0x2f7639a86411226 0x2f7e1d883b7002d 0x13432985a71695 0x1cd45ee8ab90cb2) (w 0x2e5438780ad067a 0x1caa5a5c245161e 0x196432d8aeb1182 0x1966056833d1572))))) (q (q (q (q (w 0x225c094841b08b1 0xd425cac53b173e 0x2f2c131482d905a 0x2b45dd872697bb) (w 0x2d8c5178bc897c3 0x2b41a983790502 0x2f8e0758baa945f 0xd4c1bc80970dd2)) (q (w 0x91434b8be58782 0x15a45984be7815a 0x48440a4b318442 0x60c24f8acc902b) (w 0x161c2b589511592 0x23043ee86bd03ce 0x91432786450c9a 0xee44c24be98a9a))) (q (q (w 0x7ac5f38752930b 0x2d4c5d14be783de 0xf041c88b5386a6 0x1e443a982450d2e) (w 0x2fae0f780ad03d6 0x1a5c19e8be91185 0x29f25f4c0ad048a 0x79c0588ac5958a)) (q (w 0x26c46087c50c8e 0x1914325830b0122 0x28bc461840b0c9e 0x1a5c1e0835306f2) (w 0xcf40568ba301d6 0x2fa43d683b9048a 0x2f9c3d58beb1746 0x1e640f587531422)))) (q (q (q (w 0x2f8a517c1ef0f22 0x1e441a9837907ce 0x2f8e0f78ba30f5e 0x1eb42ab88391745) (w 0xca4062863897cf 0x102c06780d505ba 0x1b6407883e71032 0xcf41a983790c46)) (q (w 0xe445d187af0f22 0xcf41408bc69033 0x7bc0f587531032 0x1ebc5f187ab17ce) (w 0x7bc3cc8791145e 0x230c3f480b09033 0x18ec21347e9867a 0x1fa42cf463b86a2))) (q (q (w 0xe404d809115d2 0x28be056833d073a 0x193428a86bd0ad5 0x127c1438351105a) (w 0x2f8c5088a2e97c7 0x7bc3cc8819073a 0x12c2e84a2f867a 0xe445af45d18162)) (q (w 0x28bc3d68bbb0f5e 0x7ac3a988191746 0x2eda5afc1ef015a 0x28bc3d68b5f177a) (w 0x1e6440c8bbb0f5e 0x2b40f58753067a 0x1f1c59a481983de 0x2d4c3c847c7851e))))))) (q (q (q (q (q (q (w 0x28be0f783c10722 0xde45d787d30db1 0xd4c5a347d386a6 0xe445178b0f0f5e) (w 0x1e440f587531746 0x2b140f34a2f83de 0x12c46086470dee 0xd44436864f0c96)) (q (w 0x2ea37bc09b0122 0x20d602781a7106a 0x2cd61e08a3d0f21 0x9ec26081570ded) (w 0x1044523842f0616 0x1e7c07584710832 0x2b419e854d109e 0x291e3d58565021e))) (q (q (w 0x4f609f813d00f5 0x14cc260823303b1 0x2c8a09fc431086a 0x1af41e9826309fe) (w 0x193c32683170c42 0xf4e3f583510dee 0x4f41e9827b027d 0x20d436c832900d2)) (q (w 0x43c0f5875301d6 0x7bc3d587910aca 0xedc31c8a4705d2 0x2b419e8b350762) (w 0x2f940f783c10f22 0xd4c1bc87911746 0x1744084413d83de 0x4fe05687eb0bce)))) (q (q (q (w 0x284419e80910136 0xf040758bab0f56 0x2e8c1a983790f22 0x284409e823f0486) (w 0x28bc0f781eb0ea6 0x6f428c838c827b 0x78c121813e871b 0x1f4c4a887ab071a)) (q (w 0x24404d88c10f9a 0x2c3c32d86530f5e 0x284419e813d0f6e 0x1d4c5d1810f015a) (w 0x28bc0f7879103d6 0x1f1433582ac827b 0x193c32287fb0b8e 0xd442e88aea855b))) (q (q (w 0xcf401c83c7055a 0x28241c6c091015a 0x2b4508813d073a 0x43c4ce8ba2827b) (w 0x98a1e9c7910f5a 0xe443f344ff8342 0x2b45dd87af0f5a 0xe41e1838c8ba3)) (q (w 0x2efc2e880ad067a 0x206409e87ad07a6 0x28440f581ef0ea6 0x2c414a8912827b) (w 0xf4e4898a0c871b 0xe345cb82bd051e 0x2cc4130438d867a 0x1f1c54186170cee))))) (q (q (q (q (w 0x2e5c08482bd0baa 0xe9419e838d0096 0xd3c04d8091072e 0x1cf40f887271422) (w 0x174609e8733027a 0x18ec07b8143020d 0x19f42ea85db03ce 0x193c32581091182)) (q (w 0xa045b188c30fd2 0x2844048809b067a 0x1ccc2e8863b815a 0x4c5ca45d1827a) (w 0xca431f852b0ab2 0x1f4e4c180ba8def 0x28642078b570ded 0x1f4c02786d101e2))) (q (q (w 0xb2c5e4873508ee 0xdfc3e383ab0592 0x1bc4508833d0782 0x1cc439f80ad06a6) (w 0x25c47683910e7a 0x258237bc34f027a 0x1f7c33b88c10926 0x1edc34b8a830cb6)) (q (w 0x1ccc1a786f7015a 0x18ec1c8813d0ba2 0x1eda2e8c13d0e66 0x12544f285011762) (w 0xc2c3fb84db0e76 0xe5c36e80eb081e 0xcf41c883a5074e 0x1d0439883e7015a)))) (q (q (q (w 0x2f1c486463b898a 0x131419e82810fee 0x28142c9873f0c76 0x8f4122874107ce) (w 0x2b450887330ba2 0x1cc439e81f10e4e 0x56c0d445d1827a 0x98c1308bd3129a)) (q (w 0x185c31386451182 0x1f1c5068a830cb6 0x42415e85f1051e 0xe34027804b172e) (w 0xcf4048809b069e 0xe361cb83a5015a 0x189e48287c51405 0x2b4c31dc28b10c1))) (q (q (w 0x1f4a2f0c5e1065e 0x1784368804f069e 0x103c295855d0616 0x14e448783e701d6) (w 0xe3411e82450e82 0x2b42b283a70dba 0xe361c8873d0e62 0x106448281791741)) (q (w 0x1464427873501ee 0x160c0f381e3023e 0x131435746f78e76 0xacc280828d0c82) (w 0x1bdc301862d0c8e 0x42450c85db0e76 0x1f4c027804b0da2 0xcf4075840d0a8a)))))) (q (q (q (q (q (w 0x23b439e847d015a 0x21e237bc09b0122 0x1f9c5028857032e 0xb2c37b87410a72) (w 0xdfc3e383ab05a6 0x1cc4378833d0782 0x11f41c6873f0722 0x1cf40f887270ba2)) (q (w 0x4f404b88ed1422 0x288443c42cb869e 0xb2c34b87410fce 0x1cc405686f111da) (w 0x11f41c6873f0722 0x1cf40f887270ba2 0x2a12165c13d1422 0x28141a7c857032e))) (q (q (w 0x243a1d5c5390aae 0x1d043e3c5390aae 0x1cfc165823d048a 0x7c43938a11071a) (w 0x1cf42e8847d0e62 0x47c31342cb827a 0xd445ed8b4b0c8a 0x2e5a1c6c73d067a)) (q (w 0x4cc29d8b9f005a 0xaf439a84190862 0xe3413d827d0cb2 0x11f40f887271422) (w 0xf3c165873d0ba2 0x4f40568697079a 0x444145438d86a6 0x14ac216842f05ae)))) (q (q (q (w 0x24e2313c47d0af2 0x2d045758a0d0096 0xc2c31384930dee 0x2441dc80eb081e) (w 0x1744508833d11da 0x1a5c1e083cd079e 0x1cc41c6873f015a 0x19021c6c13d0e7a)) (q (w 0x283408f828d120a 0x191446087c503ce 0x2d6a32cc0ad0c9e 0x16f408f87c51572) (w 0x1b4402780bb0f96 0x1bde056873b0666 0x218429584191485 0x1b423f4c32f0652))) (q (q (w 0x1bdc27a87e9106a 0x1bde3a0841d015a 0x27fc55c47e9881e 0x163439a8641098a) (w 0x1fde29584150832 0x14442708bdf1719 0x218421881390222 0x1bdc3f483b1076e)) (q (w 0x19642b2835104f6 0x11f419e80eb07ce 0x4e60f887270e82 0x215c1dc8197170d) (w 0x1fdc09c873f0d5a 0x1bc419e88ed07ce 0x1cf43a08539015a 0x174409e8731071a))))) (q (q (q (q (w 0xee451e41398596 0x19665b3893a871b 0x21b409f827b0e76 0xc2c2f086d1009e) (w 0x1bc4508833d081e 0xf9c121823f0596 0x174423e855d0a56 0x8f448785570e7e)) (q (w 0x24412287410a72 0x4e447680eb0136 0x1cc439e81f10e4e 0x2b2456c413f827a) (w 0x19343e286bd0162 0x196443045e18c8a 0xedc2f0835104f6 0x23b4048809b027e))) (q (q (w 0xb2c3788a11067a 0x14ac1f38243047e 0x1cfc2e8847d0a96 0x1cc411e890f0aae) (w 0x4e412287410a72 0x4f439e81f10e4e 0x4fe5e2893e8273 0x1ccc20b8313014d)) (q (w 0x11dc23e873b0e6a 0x28441ce854908fe 0x4e45dd87410a72 0x1cf405681f10e4e) (w 0x11f42a440a7827a 0xab446187330597 0x2eec3a08539067a 0xfdc1bb80a7015a)))) (q (q (q (w 0xd4c0f887270272 0x24fa053c13d0e7a 0xfd45dc4139932a 0xab6140882c827b) (w 0xc4e0aa871d1751 0x78a2e8c52b0ab6 0x195c460868915f2 0x7d22f0cab90cb6)) (q (w 0x29a0fac259039a 0x131422e4659813a 0x1fa6149885e8def 0x165a3fbc4e7112d) (w 0x10c2277c0e509de 0x18a446f45258a4a 0x20b6481892e9033 0x2082427c34d0a6d))) (q (q (w 0x27fa436c3a5072e 0x214414987b10a2a 0x240e09a851091bf 0xe1c563853f1749) (w 0xb6452486390aba 0x164c077840d0822 0x28f2077c25107ce 0x1764574438787ce)) (q (w 0x243e29d8b9e921b 0xa6614d82990f19 0x98a37bc28d0ded 0x1f0412f4913834e) (w 0x24e611f8b5c8f83 0x14fc2748255116d 0x260e25c880c92c3 0x8bc43c8b890ebd)))))))) (q (q (q (q (q (q (q (w 0xe245c48a608ebf 0xe2623d84ab0ebe 0x1d7e4c588791269 0xa2a46fc4c711bd) (w 0xbdc2074995800e 0xc1435642ff85fe 0x26c22c7c5570b1e 0x47c482499d9532)) (q (w 0x9a45d449e5851a 0x218c4c1893e84d3 0x17f24c1c6ad04aa 0x35c06945fd83e2) (w 0x280e46b872693ff 0x5522fec5fd013a 0x464218406b80d6 0x13a422d4119885a))) (q (q (w 0x28be33583f89433 0x1d251ecba108bd 0x27439e4a4780d2 0x1c840f585fd14c3) (w 0x6ec2894a998bfa 0x1c7450c4ac78616 0x144a50cc53f02aa 0x2a643a94aeb8962)) (q (w 0xecc2be45fd8bfa 0x2be625981549533 0x142a47fc1b111fd 0x47c37b450b89ca) (w 0x94e1298b6a8def 0xaa598c3b90fcd 0x14ac216842f1552 0x2aa623c84ab0d42)))) (q (q (q (w 0x291a4fcc46d13f1 0x270c0aa841b00b2 0x156c5e04a4781d2 0x12dc1dd8578966b) (w 0x2d1e1f68b689683 0x18fa5a5c0071339 0x2cd42c0463f85b6 0x15e259ac8790afa)) (q (w 0x152c41145798c7e 0x46614581188c7f 0x2f2c12f4b53800e 0x2d6e0d08b7496af) (w 0xd3259ac3b91669 0x2aea044c0890716 0x11ac24b438b87d2 0x9be13786a4892f))) (q (q (w 0x96a230c3f308c1 0x150c4d4425b88ca 0x26a62418af68d4b 0x2ac2136c26d0531) (w 0x11a442842998246 0x70e00181c290a3 0x278246fc46911bd 0x11ac21249e18492)) (q (w 0x1d7e23a875e884b 0x231a4c1c3c11305 0x209c49b86cd0a3a 0xca45b448c7898e) (w 0x2a9c2c0840f096e 0x2be249bc2370772 0x21e42be85810ab6 0x2aee14584349563))))) (q (q (q (q (w 0x189e31381ad0a25 0x65c377840301c9 0x241422d80370082 0x14ec0948067121e) (w 0xb5201bc0ed0832 0x14ac2bf404180aa 0xb562b2898480ab 0x16f2377c9930891)) (q (w 0x71450c4985907e 0x2be62a9882095ef 0x64a5aecbbb0e49 0x2d7e0568bb30a3a) (w 0x1c542fe80ad16b9 0x138c163893e96bb 0x2dae29c885709c2 0x2dac36183f5058d))) (q (q (w 0x2a9c11a8539137e 0x2c3438f49bf9342 0xe4419e8717137e 0xe24dfc557104a) (w 0x20941c889bf1306 0xcf404b80ad0db6 0x2d7429c88d30aae 0x4f45be49838dda)) (q (w 0x244a4dfc7070d86 0x1c82191c3231002 0x139c09748019306 0x1c52097c41908de) (w 0x9c4af48019002 0x1f6c013c3b9046e 0x103a4c1c8d31002 0x3b449b4b0d8652)))) (q (q (q (w 0x20d434b86cf0782 0x2b4392871f048a 0x20043ed85fd14ba 0x1f6a49bc98311a6) (w 0x234c49b85571072 0x2f0c43e48019002 0x260e1948638926f 0x29761318a830c2d)) (q (w 0x1f243e285c117ad 0x2dae30b861b16bb 0x1cd25bec09d17c1 0x11ac2338b7f1456) (w 0x2e1e4008737014e 0xd4c44f8377013a 0x2745be8740971b 0x2e3423e83771382))) (q (q (w 0x17f412c880106a6 0x171c5204b7996f2 0x2834199865b0da2 0x262c26f828d0a22) (w 0x1cd455881ad0a8a 0x2e1c235846716fe 0x23b41dc833d113e 0x29c23180ad0de2)) (q (w 0x2745bc88010e6e 0x227e51087408a8b 0x15945bf87e10c4d 0x1bc459a841d0772) (w 0xdc368462791da 0x11a439a8835145a 0x2cd444f82450c4e 0x29c23180ad0a8a)))))) (q (q (q (q (q (w 0xd4c04e87370de2 0x23b45bc85fd1002 0x26fa2a2c80103de 0x8d4116898109c2) (w 0x2f6411b87af0fce 0x20042fe87071746 0x6842f4422d8f22 0x8b439e4235834a)) (q (w 0x2982116c545013a 0x2bdc0ec46278a8a 0x2e8c5ec82370f5e 0x10644788627021e) (w 0x11ac23487990f3e 0x1c1c3c8822d0f56 0x200432c84630bfa 0x260a116c5450f46))) (q (q (w 0x20d420586d905ba 0x33c06a80c506f2 0xf0416a80eb0f56 0x2cc43d782450d2e) (w 0x2e8c11b83b9015a 0x8b42fe854506a6 0xf645b4422d8c4e 0xb762708b6885ab)) (q (w 0x15165c4814f1431 0x17f643187bb02a9 0x293a313c52b0af9 0x2cdc13046598146) (w 0x9a631382688d2f 0x98a383c4df0a21 0x1eee59b826116b6 0x31406d8ad300e9)))) (q (q (q (w 0xf9403480e480eb 0xebc1da8a6c81b7 0x62e0c581549003 0x2cda44fc89708b9) (w 0xee43704983834a 0x6ec19987069317 0x3ac03a47079562 0x87c2f3407580ae)) (q (w 0x260c13242138426 0x125c31b421f84c2 0x260e1ac865d0686 0x1eec10f814316e9) (w 0x29ac37b8806843f 0x2b43e287dd15fe 0x152c5e647bb8792 0x2d12403c5230a56))) (q (q (w 0x26fe15d82b904fe 0x35402b80c10c15 0x2b45434a21819e 0x29ae116877494c3) (w 0x293c5098859049d 0x15e242cc3c9048a 0x103c0948037100e 0x3c412783c11716)) (q (w 0x230436a86790d9a 0x91452788350c0a 0x11dc0f8874508ae 0x1dcc37d80ad06a6) (w 0x1da44c58711045a 0x8b404a86e114d6 0x93e4448744806f 0x2b4535803710b2))))) (q (q (q (q (w 0x17145204037845a 0x293c38386050daa 0x15e637d874503e6 0x15e411880f304d1) (w 0x1bec3b4898b1562 0x2a6453640f38dc2 0x11cc2d080f28463 0x8b41a980371456)) (q (w 0x2b404a8a6b0a76 0xdc116872c806f 0x31e0638016806f 0x3ce27383f515bd) (w 0x3cc43c82e50461 0x1b842ab86fb12c2 0x25401b822d0ef2 0x11ac280403794d6))) (q (q (w 0x8b401b872c81e7 0xf341a183588463 0xd161a28ab684d3 0x10ca2bcc5e912f5) (w 0x138456f44338926 0x155c12a8a848e0f 0x258629586a090b3 0x1bba2e4c5c90571)) (q (w 0x147c0c981e50a36 0xf6450d46ef96be 0x2a1e0e08ad892f7 0x28fa377c0ad0ddd) (w 0x278c40e816d0a56 0x9da51fc4790956 0x11a438c42c7858e 0x4cc4824a998e3e)))) (q (q (q (w 0x2b4e1fa8b46956f 0x237a0d8c1b102a9 0x24e2428c8510a2e 0x237e1328261034a) (w 0x165256bcad70759 0x6142614ad98432 0xc5415e41858b0a 0x2bde12184fe8b0b)) (q (w 0x2bfe2f288df0426 0x2cfa4c1c28f1305 0xbc2cf40af815e 0x2cfe10988de966b) (w 0x2d1604c808f0b4d 0xd5628d83550889 0x10b2222caa10a21 0x161a550c2db05ae))) (q (q (w 0x21741094b4789a6 0x149e42c852696b7 0x178c08480af13a1 0x6da057c23f1272) (w 0xa6c1ae41b7809a 0x217459f48598156 0x2cfe13688fa93a3 0x1a0c47d81df0895)) (q (w 0x260e4c1835c83bf 0x158e0d485630bd5 0x147c1aa899303c5 0x216c50989e886ab) (w 0x203a2f5c3c9015a 0x18843ee82610c7e 0x18fe12286750cd2 0x1622407c2450e49))))))) (q (q (q (q (q (q (w 0x26aa42dc5550492 0x103a4c9c46b0502 0xdd44e049ab81e2 0x25c6140897093d3) (w 0x1292357c4dd0d5d 0x48c41642d185a2 0x238422c482d8496 0x2f2c28248e188b6)) (q (w 0x95e0cb825696bf 0x2de6396822d0e5d 0x256a5bec04f0da9 0xa044ad4b7f8f7a) (w 0x1c441168712970f 0x18541168a6c9713 0x2e2e2a088568c2b 0x2e3617b80130551))) (q (q (w 0x29b25cac32f16d1 0xf745114b9f865e 0xf2c266858a9447 0x2bee2348afa9743) (w 0x2e96273829f14e9 0x1bba00ec01d0175 0x2b325d5c1250536 0x169a5d7c221042a)) (q (w 0x1f242e0872b003a 0xff25d8c6170c36 0x16f433480bb00de 0x2ea5d9c0ad1506) (w 0x1cac0f3801d166a 0x269c33a88c10b8e 0x17a45d983c7057a 0x88410a819f0bc6)))) (q (q (q (w 0x2b4504826104c6 0x269c017878c966b 0x79c1e3801d0176 0x2a0c2e087ff0e56) (w 0x185c30d861f0f92 0x1e360568a09166a 0x269e50589510bc5 0x1ab62a083df0d59)) (q (w 0x44421880250281 0x10642378458966b 0x10c5784bb38a76 0x11d42e84bb7969a) (w 0x16ac4a887a48ba3 0x14d41b445ab8f9a 0x9dc1b447a58a52 0x153455a4bb984ea))) (q (q (w 0x96c3f44ab5848a 0x93612686168fd3 0x23d25ddc46f0861 0x1bcc1ae48f58526) (w 0x117a379c7c511f6 0x232a47dc0fb01fe 0x27e25dec3ef07d2 0xcbc5254bbf8956)) (q (w 0x3ec0088a9a9497 0x1fb41e840fb81fe 0x2a6e1ef8b8a8fdb 0xaca5e0c32f0815) (w 0x27564ea8bc38522 0x112a5e3c2a90715 0xaa2225c125052e 0x3e43034bc985ee))))) (q (q (q (q (w 0x2644e940ff81fe 0x2f365ee8ae08c0f 0x3f2488c9111041 0x264c5174bd383de) (w 0x25ca517c31d073a 0x126c3dc4bd78492 0xe544d74bdb84fa 0x207e40f81e2935f)) (q (w 0x4400c809d0df5 0x545e980150016 0x225a5e9c0110016 0x2f4c3b242ff85fe) (w 0x4600a800b0022 0x2f4e46f82211271 0x2a1a513c1bf144d 0x7439581e30096))) (q (q (w 0x2a1e2e086010176 0x182c04e81ef0031 0x2f6a07ec76501fa 0x26c0844bdb874a) (w 0x65420d4bdd8122 0x32a5f0c45f08b2 0x40c5b74be380b2 0x20625b7c8f9044a)) (q (w 0x25a240cc31d1326 0x1ef43e6842b03a2 0xf5c518442b8502 0x157c2a28a7497cb) (w 0x136c23a852b0aba 0x145c1ad45459436 0x29d631089d08abf 0xab628b85150559)))) (q (q (q (w 0x13ca5f3c53113ed 0x2bb400244f3811e 0x254a5f4ca110e1e 0xd12223c417088e) (w 0xd420e1c1c3121a 0x1fe63fd87bd0ff2 0xffa486c54b1135 0xa7c35749538742)) (q (w 0x1f417e807297d7 0x11e4256842c80e7 0x2fb610e880285fb 0x2fbe1e3830d0589) (w 0x12c09289850175 0x1a240bf844c930b 0x7a4301881f0a36 0x2b409189cf0486))) (q (q (w 0x207e0a5841a83d3 0xc06180830506d5 0xce02580330175 0x17b405580490351) (w 0x5f42f385950212 0x352024c26504c2 0x2eea055c0cd03fe 0xf244c6417d8832)) (q (w 0xbe416c88ca83ff 0x11f438443838706 0xcbc19488ca931b 0x28762628a1c9777) (w 0x1cb2156c2ad1625 0x13344364bf1814e 0x96e12d885e90db 0x2b7a42fc0970e59)))))) (q (q (q (q (q (w 0xecc46583ef09da 0x217c36e8b4110f2 0x160c37887df101a 0x1f7e39f8b790aae) (w 0x281456f8197127d 0x1bc425b84b9177a 0x217e39f8b790a72 0x1f7a5f9c19702a9)) (q (w 0x36420847df90be 0x11fc3ad82fb0602 0x2a6c4f481f308ee 0x1cfc5bc837507be) (w 0xe444d188a290bf 0x2fd62ab8a8510f2 0x255e39f895716f1 0x1cec2358bf51189))) (q (q (w 0x1cb445287330de2 0x217c398873f0fbe 0x2ef438388ca8fbf 0x1f7c46283bb0766) (w 0x155c3788957150a 0x233439f8b790e5a 0x1c1e39f8b790eb2 0x6940d08aff0c21)) (q (w 0x98418c89731742 0x18843ff86c904c6 0x1ca4346868b0d12 0x1a2e12287030e6e) (w 0x1cd40f885eb0e4d 0x1d0439f87090462 0x23440bb47598e0e 0x27bc337819d0c8e)))) (q (q (q (w 0x1d023efc31d1142 0x2346383885f848a 0x11a4345844b172d 0x131c52c83cb1312) (w 0x234439b8729063a 0x1a2e39687070e82 0x25cc28b8b711041 0x19a43fd87dd0b32)) (q (w 0xffc0d281a10cd6 0xf2c381846913de 0x255e18e84c714b2 0x1d0439b87290d16) (w 0x1a2e468872d0e0e 0x1444457832b1195 0x16c19889bc93df 0x2a1607484e51196))) (q (q (w 0x12441f8806910f9 0x6ec07489ef150a 0x229423386aa90fb 0xe445548aff8e66) (w 0x1cb43788ab110f2 0xe2457f4b718e7e 0x1bc41c883bb1196 0x124c21e85a895ff)) (q (w 0x25cc37a826b0e66 0x18440548aa90b02 0x1cac05d81a3041e 0x1f741e5826304c2) (w 0x18fc31088c10b8e 0xffc33a866b0cd2 0x1d0439687030e6e 0xc7c027873f0e0e))))) (q (q (q (q (w 0x2a45cb89888b53 0x13c3c087d30796 0x2d54452463f863e 0xb5c4654bf584f6) (w 0x1f841c48b550a26 0x2fd431f84670e66 0x5e40d68aff0b52 0x1b44027831f16e2)) (q (w 0x1ca437886fd10fa 0x96439684370e6e 0x11fc46887070e82 0x1cbc39f868b0e76) (w 0x1b421c4c0c90eb2 0xc2c18f8511150a 0x1cfc3ac872f0dfa 0x21f654289ee8fc3))) (q (q (w 0x10fc2e1862d0569 0x13c31f87cb0176 0x6b43f0887d0da2 0x1bc41c88ab117ea) (w 0xe2405186fd08fe 0x1cb439f868b0e76 0x1d0446887590e5e 0x1f8639487370e0e)) (q (w 0x1f2c57f81230b51 0x1bf4064804f063e 0x1a2c39d83890146 0x1d64397872d0e7e) (w 0x12422d4c7e111a2 0x15c4f7887d12ee 0x16a436881bb01d2 0xe2405980b50032)))) (q (q (q (w 0x1cec23f84370dfa 0x1d64397873f0d16 0xcc457543898e0e 0x1cb41c488ec8923) (w 0xe240f887268713 0x19a426289b28713 0x14ac2a588a113ee 0x16a62c0857b0722)) (q (w 0x1ffc4038b3b07fd 0x1c7430b861f0fba 0x83c11c822f04c2 0x8e623b831d0b52) (w 0x27f422e8b050e65 0x14122d4c72d063a 0x16a426289731616 0x191c3ff8ba10632))) (q (q (w 0x187430f87dd10a6 0x1c740bc86170c36 0x5cc43c822f04c2 0x1cdc39486f1041e) (w 0x124c3968703063a 0x1c9c23b82450472 0x1d041c4873503e2 0x206a117c73f0e0e)) (q (w 0x15f4399880708d6 0x13ac46583bb096e 0x189a18cc493098a 0x27f44fb84bf0776) (w 0x241415f84be8a0b 0x1cfc18c82090836 0xc6639d87070e82 0xa2c01480770da1)))))))))) (q (q (q (q (q (w 0x12fc1c88b730646 0x156c15f83070afa 0x4cc38e8be11386 0x8c0948137026a) (w 0x14f4282831908a6 0x91411c86fd063a 0x1c9c3ac872f08ee 0x1d041c4873503e2)) (q (w 0x1cec117873f0e0e 0x1f7c31f86d08047 0x1ca437884c5148e 0x52c39d87410e6e) (w 0x25f43404319829a 0x10541b984230146 0x4dc18c89f70a62 0x8bc249853d023e))) (q (q (w 0x11ac452817502e2 0xa7c1f884b90e66 0x8e401184bd1196 0x91439686fd0e76) (w 0x1d0423b81f10e4e 0xe2439a873f0e0e 0x1f4a09bc7590e5e 0x50435280470146)) (q (w 0x11ac1f8829f026e 0x5ac39988a51196 0x8c0b884b9097a 0x1cec18e86fd0472) (w 0x7c439382450e5a 0xe2439a84770e7e 0x1c1c3a087590e5e 0x2ee2011c72d11da)))) (q (q (q (w 0x4de4db80b50166 0x5ae18484911195 0xe445fa89cb0ebd 0x1bc4027831f07fe) (w 0x5aa0b8c6750c62 0x29f437a416b8376 0x184404d822f8152 0x1cac05d81a3033e)) (q (w 0x23042e3826304c2 0x1b4402781710c42 0x1ca406486fd02d6 0x231439a873f0e6e) (w 0x1c9c011872d048a 0xe2439a81f108ee 0x1cbc29e87070e82 0x1a1c43a40238eb2))) (q (q (w 0x8c384416b9182 0xc9c19688ca8047 0xf841c688ec82e3 0x1cc439f872d06ea) (w 0x8e39f8b790046 0x104a0d1c98d0a91 0xf84206423981e2 0x104c1eb8bba8633)) (q (w 0xedc4654323881a 0x3c419183b11446 0x1cb431186d111da 0x68c39380230e66) (w 0x11fc51c41a38a7a 0x68c39d81f30647 0x14440b98bf28347 0xada1c4c1fd0a26))))) (w 0x2fc4397438d852e 0x1ebc73706ea 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389877416327517323706372),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(14,18790662149),(17,136901278269492),(19,9335079445719279796381),(21,13691822245),(25,18790801415),(27,1139537711398051893),(28,3579091739247999860758),(30,6494006103054195196039),(31,126457663250575),(32,578524555094182224912445523076310490021892),(34,7305658333200229924999),(36,3568500366627193245553119710929085336419188740),(42,1139540463332327612),(53,837764099563708551),(57,7637744768020833730696),(58,68007870329103000978653317),(63,38388006967746290856239157),(64,155035032059931),(65,1270064574820999191),(67,12081062043),(68,14363025563),(83,6235476935654773530676),(85,623988277804270929959900651660),(87,3456759802611396243640586916811338986385719300),(88,188022327492615),(94,1396185707835727910),(99,75566055071188231870718099),(104,66498484090639526938230929),(109,8301967182756507205777),(119,9408956502255955804353),(121,13577312605488510967888),(122,6247229765882061438279230744051718),(123,1324114368627269638),(125,1108013067185864867),(126,9798992004),(127,127558718431395),(131,1315079681447600132),(132,1823994134176776196),(140,626467786025566779028117192836),(141,7674638254518985392264),(142,102266662445202),(147,812187197062890234389511913540),(151,1148554809681158351),(152,126455515504774),(155,74357461301979627019059332),(156,9408947495606255190178),(158,140204377366732),(159,5172631017428201397480770019598498),(164,1806001728584532012),(167,72846562326915467196104877),(169,12544222866021097775172),(170,102266259734690),(177,11363685274753373192237),(181,130881752627246812132524070),(182,76473745654667421699965096),(184,8892344073304956895284),(190,1121523316177797284),(194,7748786679091591283086777245089855),(196,138555176222805),(197,860289795288826018),(198,68009752131199995640807559),(201,3210102802481169088534),(209,75263934278739565322076212),(215,9408924972108614082722),(216,8892168410377017901201),(219,1477237859160735749),(225,6937351639313526013236104986640403),(227,118209647976595),(229,1144052860663316666),(231,15385134050509878370341),(238,15237560097920201842711),(239,124825649627337670324174911),(240,170436315299878),(244,3800421130839018324015),(250,16643530805),(253,126941712344346214680379418),(255,4686035998008136097852),(260,1144046262788087982),(261,1108009767241474203),(262,9224227824150620029085),(265,14905446628856040898589),(269,3186971),(271,122113314269304002955452469),(275,262462633392378466706752110620),(278,16979255381),(279,6287799536849558841155769593905156),(280,139103724535895),(282,15089945617330784911409),(284,8302025743848535466129),(285,1148553160883421371),(294,1445725307562344510),(295,16710795328),(297,140200551743650),(299,1144045709878091962),(301,38388006967746293205090369),(308,1540300897656692758),(309,32039855016569794759639046),(310,262474421489161483201370275844),(311,32039670540121858879045636),(312,4686036006802551218229),(313,887298196832829572),(314,896305396087570564),(315,950348591616016516),(316,15436906723),(322,14056905430107817787460),(325,13691822212),(332,13209264929842041069615),(334,15053110679280143679534),(339,17046683701),(340,126457663250566),(342,37782916828106975731163218),(350,15053020595190753755202),(354,3579091736498750930966),(355,65894242622850078675615876),(357,1121531562515169449),(360,13429734148748914237484),(362,9408852910117402280104),(366,9408924976508338536616),(370,140204712763580),(373,13577312604388730724423),(377,123315119627687931564097602),(382,9187564042126802657476),(383,8302025742748419883142),(384,1076479072627450006),(388,1085494518219399313),(393,4990069519723467428909853051265186),(396,1013430876934693024),(401,1121528813467656361),(418,188022797295635),(422,119861130453138),(423,631425893818114609917518667938),(426,272378244514550809819443871766),(431,188022797295683),(435,11275468809),(437,999917878962077846),(439,9076770979996205965462),(440,309521886228293921513503588400),(448,126035128804232467466305562),(449,1004424226965717044),(451,1148541614803320989),(452,72846340857885347546529954),(453,1148538315932745878),(454,12101532543344124690439),(469,9408979025201693687970),(489,3837314625583842885640),(490,311992929939422362203222278210),(491,75263934283223921951834164),(501,1108005919353659542),(525,1144046262788145326),(530,4612194980717128286244),(533,126035128867289459990372405),(537,1031448570488528965),(546,106394364528715161852977246),(547,108210667240147478123126831),(549,1612349146718330887),(551,131407277514886),(552,8560320698774472663204),(554,292768063861080086),(555,136904768807128),(558,1071984270166769830),(560,9408979020803177095330),(581,1135037413527748780),(582,1139542110049312935),(583,572010484829003824),(587,1603343596529541197),(594,13429734148748914294828),(595,13429788193594314162225),(596,500916249433740747871160036878566971506754),(605,8560320698774472466596),(608,1135039063399170220),(609,13503521126143398363182),(613,111225344837137533896097839),(619,1612345298226176038),(620,314470321470415540720478142508),(631,5172633493308612027649046307143830),(632,4685981958110806671377),(633,1769950940997140484),(637,12987016795678822875185),(639,1441214007528112175),(645,8892393620597372477615),(656,1878068121400131634),(658,1112516666678870180),(659,9408979012007419863202),(667,9224493560170953719986),(674,9408924972110560174242),(687,1540298698364862486),(688,9076816018191502762162),(689,33853833920188962826453008),(696,114852565098902885036040252),(700,277332120402588641210264829996),(706,123314344747334449559617602),(711,1148557009710866622),(713,140203706269886),(714,1769972931565568044),(716,14093884496544566927422),(717,140203706269907),(718,124826092160020613624643610),(719,1787965337157812228),(720,14564376673),(721,126035017979635242799349786),(722,14352044320389790793794),(723,1842008532686258180),(725,4649875532691232542930499839874992763935662126),(726,1544804497485185046),(727,1540282755446104086),(728,76772988214544303783600213),(729,1860056471401144358),(730,3318029),(732,3481873),(736,3449113),(738,3514649),(739,3547417),(740,468418346409443336),(742,3318043),(743,3350811),(744,626473529050466815860102471842),(745,10810269458237556883522),(748,3252519),(750,3350823),(751,14499618272979467206722),(752,33249297426088229769560086),(753,1783483730447679532),(754,14942340130748496445506),(755,1819512527466643500),(756,1842030525603495980),(757,572013784035156033),(759,2271773491464582780496249394085892),(761,11252991316006586122306),(763,169881056804944),(765,3547445),(766,9335043392732535292066),(768,3449143),(771,51509735027119074660960470826538598418),(772,126034501605920164077404172),(773,80273342496852),(774,8302030241949530955840),(775,208915598762076),(776,307041168527758110209454997532),(778,1139530566855147724),(784,3547457),(785,4612194980716322758673),(787,139103456428220),(789,1544804499364626494),(790,3481929),(791,2941257),(793,1035947774888738918),(794,1148541065248735328),(795,14610298737421724516418),(796,136354073264332),(797,76171182117838041390874756),(798,14130777969297078075414),(800,1035926876180766772),(803,3481969),(804,3121493),(806,3514709),(808,188572754493532),(810,3449175),(812,1396198906136109109),(814,119998505593084561080893444),(815,14020088513049668362285),(818,810733703222796349),(824,235851754471441),(825,8892344075504718643407),(828,3514711),(829,3449189),(830,3481957),(833,3383655),(835,3449191),(836,3481959),(842,2271904730338006202848682145497134),(843,122113314269300151913250860),(848,1139548160853319868),(849,3023201),(852,1711436585125814331),(853,3837359667078345818120),(854,1148557008301646014),(855,74357830281905344760897734),(856,218257487486980),(857,1720444883154198590),(859,3837359667078345834564),(860,123314603042287727034376258),(864,1148555905367113890),(865,9408654724793481052317),(873,16711589972),(885,2150173131189928839054456693186604),(887,468430991934406694),(889,8377266591295115421459993787416598),(890,170428396429350),(891,1044962114592628775),(892,9335137996365679403184),(894,139102919516317),(895,1010197459362789713817104908354),(896,4686035998008270356542),(897,572010485097603134),(898,1085497817693724804),(903,170430141284371),(910,1040433780048076967),(917,20804255763),(924,1711436585126027349),(929,1531277205727518788),(935,972895727079120967),(939,1585336894333083733),(941,77078356133924276226678990),(942,170429872848918),(946,136349240836228),(952,15089914069593136472110),(957,15033172021),(960,3837359668177857445896),(966,309517049934625056153391317009),(969,1715922041267961924),(978,999917878962077875),(979,208924121587772),(984,1540287703718486098),(985,2892057),(986,1720444885033271358),(987,1540282755446382614),(988,114860497212369227316109380),(989,15238055566999756218455),(990,3416421),(991,279807698323500494243930701892),(992,279807093712908628154984661040),(993,9408812373322977894598),(994,3383639),(995,1148557009912340670),(996,3383607),(997,34087410778120),(998,3416445),(999,563012082338471996),(1000,923346238124040346),(1001,468418346275225608),(1002,1589840493758890006),(1003,140204713017564),(1004,9408839395470833500310),(1005,11275567189),(1006,3383679),(1009,1067421288924741716),(1010,13208364209916567396422),(1011,140204712886460),(1012,38388006967746293205229633),(1013,563012082002829357),(1014,262472306053458114634320543810),(1015,1144031964371361887),(1016,3137889),(1017,572019281996030039),(1018,9408924972110560198818),(1019,9408915964910768808070),(1020,126034354072506568653963300),(1021,3416405),(1022,228704928890960),(1023,3514721),(1024,1139534415615606868),(1025,2398355985748044693540),(1026,1720444885033402462),(1028,4612172460519632535612),(1029,1720444885033402430),(1030,140204713017532),(1031,139649251549247),(1032,1720444885033271361),(1033,3137857),(1034,1860020734118772743),(1035,4685968442362645954608),(1036,4612194980717128228934),(1037,14130714927699797540944),(1038,1139543212245614780),(1039,1144046262788145325),(1040,262470492037476332793191841836),(1041,139104999931965),(1042,1139548159443640477),(1043,14093884491596093440062),(1044,3416373),(1045,1139543210634739869),(1046,38387896273771601955954735),(1047,139102986403949),(1048,74962477587087005037723798),(1049,9335052421375286984858),(1050,508942496181698577),(1051,314474553079809160784839688240),(1052,1139548159779184797),(1053,292766964349321224),(1054,391848905870377013),(1055,227052506890262),(1056,3121509),(1057,76171219038349435975893196),(1058,562985691710398502),(1059,3121463),(1060,1396185707835703334),(1061,571992890830897190),(1062,4686035995257544884284),(1063,619045283798388354345298444434),(1064,572019281996005463),(1065,3449161),(1066,1711471770773463132),(1067,1148557009711120606),(1068,1540287703718486023),(1069,210015244501051),(1070,222655534047238),(1071,1144013265761198132),(1072,76171182117838041390874820),(1073,1139514621721690274),(1074,4612235510914550038588),(1075,4612235510914415722556),(1076,169328817643556),(1077,13134635782615975370788),(1078,172884213875458018691234231915361341915180),(1079,62870636594536924620849285),(1080,175930383802416),(1081,9335097462319832735908),(1083,170428463489062),(1084,1139514621251829917),(1085,4686022487209388245054),(1087,2810167),(1088,571992890159792166),(1089,3579091739247999860806),(1090,136903560437846),(1091,9335160511064878760114),(1092,16711688276),(1093,1540401502701559815),(1094,1711437685778513980),(1095,9076816018191838306482),(1096,194068164886588),(1097,3579091739246523301948),(1098,1026926273861558336),(1099,117661570228358),(1100,4612235516959917588540),(1101,4612235510912603635741),(1102,1085498367650955437),(1103,71939646596769812619509894),(1104,193521630584924),(1105,228706002673756),(1106,1026919676791791668),(1107,1720545490481061935),(1108,1540278906014556182),(1109,136904231526496),(1110,15385147574503101579341),(1111,1085498367650930864),(1112,3468379744108309430294),(1113,1040454673789214919),(1114,11879637126),(1115,1148557009711120574),(1116,423386198426689574),(1117,14020088513050473668653),(1118,3514697),(1119,63475687685751986537701670216299954228),(1120,3547447),(1121,1531279404817883218),(1123,38387564205356127059689510),(1124,114860497536637747409420373),(1125,981897982156111924),(1126,136902151143476),(1127,1711498158918287452),(1129,12080971861),(1130,7708197100478707265419444872773700),(1131,136902084042816),(1132,851279847053607069),(1133,1400667318371532822),(1134,95668787273862),(1135,14906410425567597305916),(1136,74357719601440902301991080),(1137,572025878327337020),(1138,609133602681335011797570863156),(1139,139654687866965),(1140,1148538865957093533),(1141,138555176222772),(1142,12080873557),(1143,1860056471401144342),(1144,9335097462319832473769),(1145,8117414157133615865989),(1146,4169428084752600719382),(1147,14020088513050473963612),(1148,14020088513050473570349),(1149,1108013067185733795),(1150,12101573076290661130248),(1151,8892267488468502978696),(1152,16644177929),(1153,8892402627796626907303),(1154,1121523316177813670),(1155,8117414164280642871441),(1156,9076811514592278274246),(1157,911200947269939555092411514960),(1158,9260828528286292754461),(1159,75264155684703894810968198),(1160,33615797797734080989287648863071428972138501357612),(1161,1441214007528112145),(1162,279807698323500495343442067494),(1163,7748766872050630666602952947974206),(1164,8892344072205848141984),(1165,8302007725051778171037),(1166,8302021240249377882269),(1167,14020088513050473963580),(1168,107598382910851809831845897),(1169,1080990362929848404),(1170,126458199326803),(1171,1080981565830127687),(1172,1148553160883462334),(1173,1477242807164370961),(1174,3137817),(1175,13208364209916567396390),(1176,72846082459336082153635976),(1177,1585335794821406800),(1178,5132058769069541985837987443212450),(1179,76774980764686125607600270),(1180,1819512527936544812),(1181,77078097884006443725979810),(1182,11438129878859730870294),(1183,9408947485157673500834),(1184,14020097521898996146236),(1185,1711436584052031547),(1186,9408965508355497582782),(1187,136353871487108),(1188,1720444884831576111),(1189,9408924972659376775344),(1190,170427591024662),(1191,114859759342597481028878381),(1192,1711436584052072507),(1193,1585335794821365837),(1194,13208337187768711766095),(1195,21103786607845173868544266300253806654),(1196,9408924972660920287408),(1197,13134568226422474448964),(1198,2515281262251981704483690610999300),(1199,1139531664621740196),(1200,1139543212245672124),(1201,881516070503235683983752314957),(1202,175934544551998),(1203,1441221708136063035),(1204,940942028867007175288410374204),(1205,881451090740431394915691765796),(1206,1477237858892283921),(1207,7708216907519667890909368912805932),(1208,1603340298196131925),(1209,1720444884026376251),(1210,1148557009375166637),(1211,8892262985418631422092),(1212,2271899778577775274351287710793772),(1213,9408965510005369086171),(1215,1531292598890307652),(1216,1139547059999326365),(1217,59157582676319694354885823030234365956),(1218,56628204453895),(1219,138554573168781),(1220,123314344747336099095494722),(1221,1139534415614607388),(1223,9408961006405741690977),(1224,77078097870501145153880262),(1225,15385147569556373119061),(1226,13691822215),(1227,631423777865780786454074769565),(1228,122408425186410819356295234),(1229,119688342092277903713206338),(1230,609138741206458775317888958598),(1231,122609975935060),(1232,1139543210634682525),(1233,1032519071119906817084119228484),(1234,1585335794821480533),(1235,980563370873363782899528638510),(1236,309519165997544756919495245870),(1237,8302034753246813462673),(1238,4685765761686911189014),(1239,1711436585126076507),(1240,74357498236005667501834374),(1242,77078245480486929828659406),(1243,69823657410009289765077124),(1244,4686036005155297280085),(1245,631423777865852867689424634001),(1246,8892267488468502978700),(1247,3657466509564609364549745593785629328673931268),(1248,140204444549336),(1250,12987985065750416711748),(1251,18790662151),(1252,13134644787616005505101),(1254,1878069770868924493),(1255,1396172513696170031),(1256,792315781208054506148671496198),(1257,51509735027119074660946957828498800644),(1258,108210962388052657274740804),(1259,1441187618913361937),(1260,1148538315999994054),(1261,881501563393400308432514744324),(1262,14020088513050138124341),(1263,193520556818449),(1264,572017632392921147),(1265,1139548160853319900),(1266,1121523316176773159),(1267,77078245480483081000902790),(1268,1148554809748234455),(1269,9187514495383337353363),(1270,1612350795918622799),(1272,37782510954696409709248534),(1273,62870636653085369849487496),(1274,8892375604550803300525),(1275,9187550532977523703905),(1276,1085497268072390820),(1277,1121526065091354820),(1278,1121527164602982497),(1279,8117414157683371729036),(1280,170159296342097310289177305555532859613188),(1281,136902083084340),(1282,1148557009912316094),(1283,1724935837256810504),(1284,563003285842878486),(1285,14020966716625669070893),(1286,188022327492678),(1287,4686035991409254170653),(1288,67),(1289,12655038445049581412374),(1290,140203907596463),(1291,8302034753247350751377),(1292,631419546256495266526410383522),(1293,1148555360108077278),(1294,140202833592431),(1295,140203907473598),(1296,66497856775238581174190164),(1297,8302007728900203085969),(1298,292768064666484758),(1299,562985691710398486),(1300,13208945174268498165830),(1301,136905372786904),(1302,136904701681880),(1303,4612194980717128302677),(1304,9076798002144061571207),(1305,999917878962151559),(1306,136904768684247),(1307,1121531562716569815),(1308,136904768757975),(1309,9335137996365948010660),(1310,628947897750361596845895303334),(1311,9335174030110769250472),(1312,18790662161),(1313,77078245493997728710770894),(1314,1130525566757953671),(1316,140201759989950),(1317,8302034751047588880529),(1318,1396185707835703318),(1319,1396185707835727894),(1320,1396185709312221237),(1321,13577312605488242237457),(1322,1135039063399170237),(1323,9076798003793396162695),(1324,4685968444013859700798),(1325,72845344589573134576918664),(1326,423386198091218992),(1327,9408979020804116619421),(1328,14094852773212156780609),(1329,1148557009375387823),(1330,609136020754362200886062203014),(1331,9076798003793396162710),(1332,1441220604597878837),(1333,16980574295),(1334,119860593524820),(1335,77077913146324988097437841),(1336,1144046262788145329),(1337,626470506366937855769185632413),(1338,1072090230086550448275873570822),(1339,71939646596776409689276550),(1340,15053034108739421585474),(1341,9408924972660920205478),(1342,30830043577577798159613956),(1343,71335183677961894102401192),(1344,15385147560759206117436),(1345,227055460081726),(1347,127243353521455010417049622),(1348,4612235510914549817373),(1349,13134550210374361849892),(1350,9335097462319832539309),(1351,1400689311288770625),(1352,14093884498193632993367),(1353,7870515798429769397531877688434732),(1354,193520556802065),(1355,9076798001593970114583),(1356,131956831748201),(1357,1148557009174143191),(1358,1148554810352263394),(1359,1013430876934627488),(1360,1044961022799651021),(1361,1148555359436914878),(1362,8892393620597372199057),(1363,139102919237789),(1364,1139547611097505980),(1365,14832672933),(1366,188023401275411),(1367,1085491220020060320),(1368,9335137989765186732189),(1369,4612194980717128286268),(1370,38388006967745191277461552),(1371,9187519006128649609381),(1372,1540287703248683030),(1373,8707908163812231250052),(1374,1148555359436914863),(1375,9335178530961348853917),(1376,9408852905719624155286),(1377,8892344075503711551645),(1378,61146779975913701523868611845883478020),(1379,8892393620594754723921),(1380,14020088513049064382509),(1381,8302034716959037333646),(1382,2576128491667288936085707345477676),(1383,1950094376940568624),(1384,51509735027119074660960470826538598404),(1385,140202699489448),(1386,193520556818509),(1387,2515281262251981731506388558430236),(1388,118780872779648457616302126),(1389,13208364209364596580390),(1390,210560839303228),(1391,1148557009912447198),(1392,13577312605488242499632),(1393,10469670965),(1394,1278005),(1395,8560329705974398263431),(1396,119687567288493311217205314),(1398,170430141284405),(1399,8707908163813707972805),(1400,1148550411634647206),(1401,1878056576125411410),(1402,14093884498193834369086),(1403,175929444278319),(1404,2576170584952838601561957374214188),(1405,12101573075742046683204),(1406,1148555359906750654),(1408,99517749035069),(1409,4686036001307006525505),(1411,12618969110135272095766),(1412,572017632325853249),(1414,8302034753246746378385),(1415,572025878461734977),(1416,37783433323425292444385340),(1417,37783433354955438108090450),(1418,262470492037476332792855969796),(1419,1531292599561445461),(1420,12987985065750416695304),(1421,277318517883936931955645480969),(1422,1720444884026400827),(1423,15089936610131060293671),(1424,14020088513050138288205),(1425,1711436585126060123),(1426,1010265462141191375150966882370),(1427,1711436585125765173),(1428,14093884498193834369118),(1429,11806479219254303899693),(1430,1585320400853270605),(1431,193528878473313),(1432,1148557008301424797),(1433,32040297616812779986280454),(1434,70126147164344535259332741),(1435,14905541226988472623148),(1436,15385147574503235821645),(1438,175926222913583),(1439,562164749188525324883156363724867061825540),(1440,1139548160047816861),(1441,1720444884832075841),(1442,224854557499398),(1443,14093884496543895502895),(1444,123314344715807602564980802),(1445,609138741206458775317888958597),(1446,1148550411634647238),(1447,119688268305299409180672066),(1448,1711436585126035507),(1449,626467786025566779028117192839),(1451,1661864000788856880),(1452,1085497268072390852),(1453,32038969482772916761501702),(1454,1896242498112765959),(1455,11843318662559812943920),(1456,9408924972108949561510),(1457,3800484193329906098198),(1458,1085493419445690537),(1459,1085493417432424617),(1460,119860593524904),(1461,176477454909447),(1462,14020088505352482988085),(1463,114859316620751259287593005),(1466,14905446628856040955950),(1467,756690507694350397),(1469,13134550211474074664996),(1470,9664364553),(1471,15385071003415039746116),(1472,1013431976714698909),(1473,107599010140684363212816420),(1474,6494042131851214160008),(1475,13134568226422474448981),(1476,16980295848),(1477,1148557009174118615),(1478,1035947775090065607),(1479,9335178522163913654445),(1480,11363649248705133297709),(1481,1324114369768120326),(1482,8302016732800855900305),(1483,224855832674310),(1484,8892344075504718569632),(1485,1013415480079679516),(1486,2535563671855448907461399987404804),(1487,8302016732800855711828),(1488,14093884491595690663998),(1489,16644276309),(1490,9408884439714182652111),(1491,6936754982421794078853),(1492,74357830281905344559308966),(1493,57181517570055),(1494,1117016417277452433),(1495,21104029996757999467943174895263260718),(1496,15090882344062843797510),(1497,1121527164602982598),(1498,2150190460838878828989552433397799),(1499,1148550411634647175),(1501,8302016732799110881332),(1502,9408843898519966613556),(1503,1139543212379906212),(1504,68010268698602297154076817),(1505,12101532543344930578500),(1506,9408961000907847622825),(1507,77077507489113046001041542),(1508,126457864577158),(1509,3023169),(1510,34156213156237182209867824),(1511,93701159985646514783797270),(1512,32039855016569795229794310),(1513,122113314260296803700711487),(1514,11474370266987869544486),(1515,210015244632123),(1516,572010484829167681),(1517,14021056788619625930829),(1518,222656809418758),(1519,1013431426018943123),(1520,628947897750361596845895565510),(1521,6936754982421794078865),(1522,74357239927539943622721671),(1523,9187550532977523581025),(1524,93694961131939041940389892),(1525,74357830281905344760963279),(1526,4611978786491584626724),(1527,436896997912920086),(1528,6641589033153560502324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc33487dd117d 0x15341ce8a2f07f2 0x256a229c31d0046 0x1cf2248c49508ca) (w 0x24a44fb44bd919a 0x22410544bf8a72 0x14164c988a28113 0x89e124824b044d)) (q (w 0x161c366816b0d8d 0xf041e488e482d7 0x114e229872c8b53 0x38a31ec63d0f69) (w 0x2b431e463f818a 0x146c142463d8792 0x125423588c311ee 0x2012142c733114a))) (q (q (w 0x10c17f468b898a 0x11bc20c8bb308b6 0x10c45a42ff8a76 0x2faa021c45908b6) (w 0x295c15446a58a86 0x12c2cf470793b2 0x2edc44b4759809a 0x166c3e1475f969a)) (q (w 0x89e12282268b37 0x1ccc235849506e1 0x69c2788735145a 0x5c45dd873b0da2) (w 0x153420283910616 0x1cf401184bd0e4e 0xec4476872c86e3 0x1cba1b8c37109e3)))) (q (q (q (w 0x12f439e83710346 0x13c43984371880a 0x8f4056883489e3 0x2eec524873b0da2) (w 0xb6427888cb02e2 0xdc43a084bd0e4e 0xbdc2cd41718e62 0x113c4e042f785f6)) (q (w 0x295c4ec84f18b1a 0x1cbc17b88cb070a 0xdc43a0853902e2 0xb641c18731080a) (w 0x11e452141718e7a 0xdc629c8a2d0a92 0x253401a843f14f9 0x29c05681e7141a))) (q (q (w 0x1ca419e80910e12 0x19d4460872d0e6e 0x17ba3e1c6690f8a 0xe2c0518091129a) (w 0x2b6a1c5c28d052e 0x17ba3efc9cf02f6 0x1cac3ef8a870152 0x12f439387370e52)) (q (w 0x1b439a838b09ea 0xcd419b84f5131e 0x131404d87c30e5e 0xb641fb82c30b1a) (w 0x19b433486831182 0x1f34505895104c6 0x164411e872d0cd6 0x18841c183850a72))))) (q (q (q (q (w 0xc2c1c883ff0cea 0x1c9c39e802302e2 0x13145a1406d897a 0x153423f81bb0a1a) (w 0x124c38480230e82 0x19a43e687dd0ad6 0xffc19a83370cd6 0xfdc16c83910616)) (q (w 0x1b43a0854d0586 0x12f439381710046 0xf24587406d8e7a 0xfdc03683bc866b) (w 0x8c2b282d902e2 0x5fc131406d8e7a 0x28c1228b43150e 0x19b42a687370e52))) (q (q (w 0x19a43ee86750c42 0x22b20b8c02307fe 0x2d0c0f184d90a3e 0x245a1c1c54d048a) (w 0xe1626386830fba 0x2d0a1c5cbbd1435 0x2cc00c45ef8a2e 0xff41c983d48033)) (q (w 0x1f7e1ef875a8f87 0x2e2a3f0c3f30e81 0x54a402c4e107de 0x11b4352415384fa) (w 0x6160c285888d4b 0x2b9a403c05310dd 0xd42437c41908e2 0x28c243ac09b04de)))) (q (q (q (w 0x2ed243ec541177a 0x27244a884490942 0x1ef43e6868312b6 0x105c233866b0cd2) (w 0x12865bf869e8893 0x1e200cc0b50031 0x15744da407980c6 0x6dc4e28a009147)) (q (w 0x18b433a895b084e 0x16fc2e185c70f7a 0x16420dbc41708ce 0x24421a7c557069e) (w 0x3a440348bf8342 0x8140c548078376 0x1ef43e68968918b 0x23460cb841a919b))) (q (q (w 0x131c23284a10a05 0x23962358a528943 0x23c620c847111e1 0xa601482e30515) (w 0x62a171c09909e5 0x15820b4c1fd02d2 0x5cc0ec418b8696 0x221a0b9c115085e)) (q (w 0x11bc390434b868e 0xf6c565447188e2 0x8b43c244f3818a 0x5440e545618eea) (w 0xe5c1c041cb8412 0x2aac5df4381867e 0x26aa443c4ab16b2 0x5e42f149118666)))))) (q (q (q (q (q (w 0x2e4c0f249178d62 0x2f742ea492983c6 0x26c2cf49698096 0x132a4becb4f0122) (w 0x165a265c9a70342 0x26362a585151452 0x88412f815f0ad9 0x2b446d81e69327)) (q (w 0xf9c31a48db867a 0x36e07680da8c6b 0x2f92357c46d0d5d 0xfbc17b49ab868e) (w 0x1fe138807e85ef 0x1742138c329173d 0x150c09b45d18a46 0xe260b48388826f))) (q (q (w 0x15e22cdc3ef0b35 0xa3c5f74579890a 0x1fe614087f89367 0x288232ec35f0cb9) (w 0x23ec49a49c381d2 0x24d6054898491f7 0x260a307c60f134d 0x15744bd435f86be)) (q (w 0xec41ed8b8092f7 0x13645d78a929307 0x169626984850b4a 0x15124c2c22113ad) (w 0x3407e49a787ce 0x275e06280c11397 0x1a6c15e83cd0309 0xdfc2b7418585e6)))) (q (q (q (w 0x8b43b542f38a9e 0x264c4b7437f8efa 0x1b34310839d0a9a 0x2e5a34dc6c50f9a) (w 0x1d644b7c0bb0152 0x27be1e5899b057a 0x2572500c3151659 0xaf44b7804d0096)) (q (w 0x1361cd8393073a 0x25764b7804b172d 0xcf44b7c0ad0071 0x153447b4a21873a) (w 0x7e40fb81e29453 0x4c15186ae83ef 0x7e629d841905fa 0xa8e1228add1685))) (q (q (w 0x1baa357c4791471 0x2834576835905e2 0xd6605687c90f8a 0x10fc21e862b1419) (w 0x104c48e8270887f 0x102a315c0f10772 0x1db2375c32907ba 0xc62523c77f045a)) (q (w 0x291c1ba83b901d6 0xafc5228a648633 0x1e7a524c52d0a46 0x1c1421843198632) (w 0x1dda532cb35085e 0xbdc2084a85813a 0x103416c84109527 0x9bc3ac838c9557))))) (q (q (q (q (w 0xcfc1a089d50c6e 0x9141aa85e08683 0x7bc542873e86ab 0x69c438438d8e46) (w 0x1b0627486c08e7f 0x2b2e06283b1071d 0x26c415f80070c75 0x2ba56dc41917c2)) (q (w 0x136c25f40af939e 0x15741f68590897f 0x6260c487ac87db 0x105c14b89c917a1) (w 0x188411f82609393 0x1c9c10a89510d7e 0x1ae44a94add897a 0x2c941e383c3057a))) (q (q (w 0x5d4173848a8d73 0xb9e1ce872c82eb 0x122e24f83a51625 0x1d04262854d1685) (w 0xd6c1468b6108ba 0x1c9c01186530d8a 0x15a45674953897a 0x14741ad84290cb6)) (q (w 0x2534494828f020e 0x176c15e81430486 0x2e5c1d28a7d0baa 0x2c5c048809b17ba) (w 0x1ca439b88a506a2 0x1ccc05684bd0e4e 0x10dc0a1c72d0046 0x171c019865b1182)))) (q (q (q (w 0x254c3de87fb0cb6 0x50a2b4c0ad023e 0x15345a186cd1182 0x2d8422e8741098a) (w 0x15a41ad80b1051a 0x10dc25e87270046 0x47c4a987bd0ff6 0x7045124143815a)) (q (w 0x2ec435c4569842a 0x187c09089538ffe 0x2b40d0826308aa 0x2b44a9861e959f) (w 0x1ae4543866c92a7 0x2b42b48b2b0bd2 0x8c25e8727159e 0x254a573c7370e52))) (q (q (w 0x2b9c30b861b16ba 0x2b401187290e6e 0x2bae0568b6a95cf 0xbc01888db0141) (w 0x400180ad0176 0x78c01a88a88003 0x16f43e487c503ce 0x88c0a485bb0002)) (q (w 0x2cac13182610342 0x6056856915d6 0x3dc001c4370c81 0x6841ad85e30bb2) (w 0x78c59582630a3e 0x1f243e2861f03ce 0x15a439b85bd0b8a 0xbe01184bd0e4e))))))) (q (q (q (q (q (q (w 0x178c2ec829301ed 0xabc05340318342 0x98c30b87c917d2 0x2ec2b487090062) (w 0x1cdc000802f003a 0x1c9c1108223015a 0x2c1a018c023097a 0x1c3a050c7c90f8a)) (q (w 0x167c07b8aad10fe 0x98c0d085e30bb2 0x1ca401880a10c2e 0x4017801d0ad2) (w 0x1c9c11080ad0e6e 0x1cb2017c023097a 0x11540d085e717ba 0x15a43948221005e))) (q (q (w 0x2b401187370002 0xaf2017c4bd0e4e 0x1f3424d82f105e6 0x2ec444c8a830142) (w 0x98428c86170c32 0x1cdc000802f144a 0x12f439380230e52 0x270442f4001815a)) (q (w 0x11f4017c4bd0e4e 0x52623483d68063 0xc4399846517e1 0x1cdc39a80010292) (w 0x11dc01780008063 0x42c25d402f8062 0x4bc49f83ed1196 0x10643a08bc507ce)))) (q (q (q (w 0xf5c2358733048a 0xc429d8477005e 0x8f425e87270de2 0x2d0a000c7090002) (w 0x236c460843b0d9a 0x2b419e843f03ce 0xa545cb402f848a 0x230459c86cd030a)) (q (w 0x50a018c54d0bfe 0xc40f3811f120a 0x1cec23f8729051a 0xf3c12280ad067a) (w 0x15340178735161e 0x1c9c39b80a70046 0x70458f4031897a 0x264c0f181851686))) (q (q (w 0x1ad44608b390d96 0x196c32986790c2e 0xc41ad80a111b6 0x2c3c12283cf005e) (w 0x8c00087290a9a 0x1cdc39680a7067a 0xc605684bd0e4e 0x439d86f1134d)) (q (w 0x179a0a1c0310e82 0x76c4c9814997ba 0x48c21c85210382 0x11320edc7cd024a) (w 0x79411e851d143a 0x152c5e742af83ce 0x1cd415781db0a32 0x188446086890286))))) (q (q (q (q (w 0x283432d86530cae 0x29c19e80230e52 0x12f439387370e5a 0xc43a08539015a) (w 0x2d8420189028287 0x1cd42a28a2b09b6 0x11fc378828d0006 0x1d040a180010e76)) (q (w 0x6e40d840018062 0xc6075891a8007 0x68a000c0010e11 0x43978375097a) (w 0xa143248a288003 0x21ea0a1c7330a9a 0x1f741c141a38782 0x19d433586691182))) (q (q (w 0x28ac15489d88363 0x201c36841db8586 0x8840b8830b063e 0xdb444d884d0dba) (w 0x1cb41ce887b0782 0x76c3a0854d048a 0xd1c29e8023000e 0x439884bd0e4e)) (q (w 0x299c1ce81a282e3 0x153412280190e5a 0x12f4393853d0046 0x76a0d1c0010e62) (w 0x5c40d1874110fa 0x1cb20b8c3470582 0xa341b887331032 0x8c4ec83e90aba)))) (q (q (q (w 0x68e16180010e62 0x50c4ab8a2d0e69 0x1d04122872d073a 0x1cdc0b8873b0346) (w 0x12f439380230e52 0x50a0b8c0010e62 0x1cc4011839d0596 0x19c430f41438002)) (q (w 0x6740dd82630da2 0x12f439380010e62 0xdbc4ff80aa8347 0x29940a085310042) (w 0x245c0f340218222 0x1afc08f81311182 0x124c257856b0042 0x8600d80070aca))) (q (q (w 0x35406980d706dd 0x10d421780290a62 0x1cdc46583bd0042 0x4440b885650e52) (w 0x83c56e889b0dba 0x68c2a6884d0442 0x14f40a1873b08fe 0x1cc4011872d073a)) (q (w 0x12f439382450002 0x12b414484348043 0x1cec23f81110042 0x8629e872d0286) (w 0x88441084d91059 0x21ec4268add0796 0x153439487370e06 0xe7425e8727048a)))))) (q (q (q (q (q (w 0x1cb400087310046 0x27343fe40ab88ce 0x8439980ab062a 0x8c396839d0e6a) (w 0x16a2010c0010e62 0x1cc414f84dd17ce 0x2572055c53d0002 0x230c06ac64f0b8e)) (q (w 0x8c1ce87290676 0x16aa06bc0010e62 0x16fc2de8b97102a 0x35c1b680a312ba) (w 0x12f43938733114a 0x1cc4011839d0a7a 0x1ca439b82bd0002 0x12b414489fa81af))) (q (q (w 0x2ac00682c901ae 0x1c0c43d83c10796 0x50c39d847f02e2 0x914396839d0a7a) (w 0x439880230a9a 0x8601084bd0e4e 0x1f641b5852d09e1 0x13fa055c0070a7a)) (q (w 0x1d64084860f17a6 0x1f3405d80910096 0x19d433586210b8e 0x11fc4e040d79142) (w 0x28c06b873b0287 0x1cdc1f9872d0156 0x12f439380230e52 0x1d0400d80010e62)))) (q (q (q (w 0xb9c01140218042 0x84055c0010e62 0x1cd423484ca8043 0x35c05186b1136e) (w 0x26c31087cd0c8e 0x228433a866b0cde 0x1ca439b86f1063a 0x439880210156)) (q (w 0x8c39684bd0e4e 0x4c1648bd083b7 0xf2c13b82a1005a 0x26dc1b689eb06d6) (w 0x91400c887b0e06 0x1cec0a187410a9a 0x1cdc378872d03b6 0x2ac29e80230e52))) (q (q (w 0x439881710042 0x1f8200cc4bd0e4e 0xfec33487dd1022 0x1c9c01180190782) (w 0x439880ab097a 0x173404083808033 0x8541108b3709b2 0x2a2443d89b90cd6)) (q (w 0x862a683fb10ca 0x35a00cc0190e11 0x1cec396839d0506 0x2b419a87410286) (w 0x1c9c01187290e6e 0x1cbc0008731097a 0x102040c7090032 0x15cc2da85e50442))))) (q (q (q (q (w 0x188453a87cd17a6 0x228433a866b0cde 0x90c11f89a9063a 0x2ec025801d1482) (w 0xe740e180048083 0x12c02083a10746 0x170430080bb003a 0x26cc39487370caa)) (q (w 0x1cc401180ad1412 0x10625e87270002 0x2f4c45083a10bc9 0x1020a1c61b0cda) (w 0x28240a1885315f6 0xc7457380ad1366 0x1c9c01187290e6e 0x1cbc0008731097a))) (q (q (w 0x10639d80810032 0x8c4e083350e81 0x439884bd0e4e 0x10423f80190e5e) (w 0x4bc3af40198e12 0x1f7434589f68083 0x269439d866908e6 0x1cb4000873108a6)) (q (w 0x19ac50040818046 0x5c64ae82bc8287 0x1b3436285c7139a 0x1c9c39487371686) (w 0x1314011854d097a 0x1cec23989f703b7 0xf2c011872d0a0a 0x1cc40558081078a)))) (q (q (q (w 0x2b2459b42778002 0x1534362869b0f9a 0x28044f742858d22 0x23042e387ff0e56) (w 0x9145a186cd0d96 0x12f439387290e6e 0x1cc41e280230a9a 0x27f426282a18002)) (q (w 0x1d0404082770e66 0x20639680010e62 0x35c3588af70bc5 0x19d431087eb0136) (w 0x228433587cd12a2 0x20454e873b01af 0x1ca439b80ab0e5a 0x1c9c00087310046))) (q (q (w 0x14143964081897a 0x439880230156 0x20420c873304ef 0x6743348444855f) (w 0xf0411e8a5d1506 0x1d044c784db097e 0x1cc4011872f066a 0x11cc25e87270002)) (q (w 0x68c38442cb8e76 0x12fc1c5823d115e 0x11cc000873109b6 0x21ec39842e78156) (w 0x8c2a680ab0002 0x1f744a4826286db 0x19a431089cd0b56 0x1ca439b86750cd6)))))))) (q (q (q (q (q (q (q (w 0x1cb405584bd0e4e 0x7ca1b7c0230a9a 0x2ac25e85110346 0x24cc18581db047a) (w 0xdb41e583c506de 0x11cc0008731047a 0x1ccc17387410e5a 0x68e29580230832)) (q (w 0x1b4400181db0a21 0x834499830b063e 0x19941e583c506de 0x1bc4426836d041e) (w 0x12f439380010e62 0x1cb405584730a66 0x106439982e70e82 0x68c122852b0046))) (q (q (w 0xb9c3a084bd0e4e 0xb2c39688a50a56 0x20420c82af0e76 0x2064e681428007) (w 0x25b44998ac70da1 0x2c4c316866b0926 0x2c5c19f864b0ff6 0x8c00087310a9e)) (q (w 0x1ada0a1c0190a8e 0x1c220d1c30d0522 0x2e5a0a1c4670286 0x6dc4ae41db852e) (w 0x68c0a182bd03b6 0x1cb439d88a50102 0x1ca439b80ab04ee 0x119c01180010e62)))) (q (q (q (w 0x50e00187350e66 0x6de1e183431105 0x19ac02587fb10e9 0xdda0edc9330d56) (w 0x400c827786a6 0x6c450084d88033 0x6c612287030ad2 0x8542f380a917b9)) (q (w 0x88415084d30362 0x153412288e310f6 0x1cc439487370e82 0x1cd425e87270002) (w 0x8c39680ab0006 0x23b447488ca8007 0x144c270806d05ae 0x2d9c0da85310a1a))) (q (q (w 0x285449f84af16ca 0x2a1a036c6f107e6 0x98c4a6893d1592 0x19b431088c10f9a) (w 0x1cea0d8c6750cd6 0x1ca439b80d700da 0x12f439380010e62 0x64397872d0156)) (q (w 0xc0a1847d0046 0x2b244bc40038e12 0xf1432686bd0ad6 0xc54155802110ea) (w 0x662a68291052e 0x2f7459b8b470bcd 0x19a410a82210fba 0x1b62a6893310ce))))) (q (q (q (q (w 0xa5c036831d0031 0xaf425287388033 0x2c0c397406d8d26 0x14ec29e87410e6a) (w 0x1c9c01180030a72 0x60008731097a 0x99428481611241 0x5da001c1a50932)) (q (w 0xf342d240238052 0x13442a687b51326 0xfe4166856a8157 0x25a408341438742) (w 0xabe16188a28543 0x178a165cb970ccd 0x1cac3ac80b903ee 0x6000873c859b))) (q (q (w 0x2e6201fc303007d 0x7ac00042e787c6 0x106423689f483d7 0x70412485a28607) (w 0x16bc51243438aaa 0x5da1b6ca130792 0x6844bc436f8202 0x224445043819042)) (q (w 0xe2e0c487768707 0x266a1dec3e9055d 0x27438843c38d62 0xfe626c857887af) (w 0x299a21cc3db1595 0x1d7221fc54107d2 0x23b457144459182 0x2c9c41044538002)))) (q (q (q (w 0x126604e876c88db 0x278a25dc11d0695 0x12f647885d1110e 0x1442265c887147d) (w 0x101e20380438086 0xa2c217811714fd 0x225c15f88610982 0x116c22c814b025a)) (q (w 0x992096c41911c2 0x26458a44f196be 0x62e0c5801689ff 0x1dca2aac08f01e9) (w 0xdd438a4579813a 0xa26144800c8b47 0xab22d2c65106b9 0xcf4156c49508d6))) (q (q (w 0x266410f45a9873a 0xf0419d8368843f 0x206451782ad051a 0x153444c45ab873a) (w 0x139c14f859a8b5f 0x104e19784128b37 0x17a22dac81b1521 0x2e5c5a445bb8442)) (q (w 0x145c54480048b9b 0x171c01c801d0f6e 0x19a43e283450cea 0x26cc31b400587f6) (w 0x7604780b90eb2 0x203205cc5a70d71 0xe7428243458926 0x136c2958afc8a0b)))))) (q (q (q (q (q (w 0x4d445745d1953a 0xeec536460188ba 0xa7c22e46418766 0x204c3da464989ba) (w 0x2425d465194d2 0x26c415f8b528977 0x82620c82090836 0x189e31381291751)) (q (w 0x211cc3b90471 0x1f3446a466583de 0x2333c4950f7a 0x239c3bc467183da) (w 0x18b40e189be8d17 0x170c13f87c90f8a 0x282405d87d30b7a 0x70e0568a111366))) (q (q (w 0x168200eca110039 0x1a2c23b89c106a6 0x17a435c80488b43 0x74c3d3826502b2) (w 0x1f342e287ff0c2e 0x17fc30287c91052 0x12610e8099011e 0x1ae42f48243159d)) (q (w 0x187c4a7469b9422 0x8842df85c50f9a 0x1ffc11f869a8d6f 0x284430f8aeb12a6) (w 0x15a611f85688d73 0x284456782cd04c1 0x23042e380bb0d72 0x2b42b4869b0cea)))) (q (q (q (w 0x2fc2a8859c859b 0x4de1f98136817f 0x2d0a236c8f908d9 0x145434e85518fba) (w 0x28122cec7bf0a02 0x1ae61f4834b0406 0x1b462ad81c90a6d 0x1fec36685ef06a1)) (q (w 0x17be05e85ff1182 0x10ae23584950855 0x14ec021840505fd 0x10e516846f0832) (w 0x233217fc41b11c1 0xab2202c4950502 0x1aec33d84230a36 0x4bc27582088847))) (q (q (w 0x5f2104c46f0a76 0x21ac4ee445188a2 0xfa452b89e68a37 0x5b440f467b93b2) (w 0xa04388416d94fe 0x13ee3ea84fa8d77 0x1b76033825501c5 0x1b7436188d917c5)) (q (w 0x16436146f18182 0x39a065c6dd0196 0x88c15147098182 0x3600682c68e1f) (w 0x1632163cb770e45 0x1c3c3a343f587ea 0x2262371c54d0dc6 0xb1c385470f892a))))) (q (q (q (q (w 0x1c9e00989ca858f 0x1c5c39185ab0e3d 0x14ec38a85ab8e22 0x1672394c46f03de) (w 0x167611b8463105e 0x18b439587590575 0x18dc2de85c30f92 0x1b6c2ce84cd009a)) (q (w 0xe7c1cd8393063a 0x1c5c38f880f0502 0x1c5438d870b0e22 0x118c0f78a110722) (w 0xaee394858308de 0x1fe432380030541 0x26c35586210f7a 0xc7433a866b0cde))) (q (q (w 0x1c4438f86bb1142 0xaec50887150e16 0x7bc237871708c6 0x8dc17240038002) (w 0x166c33d86db16d2 0x1c442d58557012e 0x14ec001868b0e2a 0xe237800103de)) (q (w 0x1c7c5c485a90e45 0x1c4c38a87110e2e 0x11bc00081ef0006 0x2f7c1d887268007) (w 0x5c39342bb876e 0xe7e07884128727 0xe7c48e8a230725 0x108c514441381e2)))) (q (q (q (w 0x9c1c64423892a 0x1c4438580030c46 0x7bc23787170e3e 0xe44209459d8002) (w 0x118c013838d0cce 0x1c5c35d871f0006 0x7bc2ce86cf08de 0xbac15940278002)) (q (w 0xbae34f8629061e 0xaf41cb833f0559 0x12541758127062e 0x104a2d4c6250c52) (w 0x25742d4838d0772 0x167436780270b7e 0xc2318a11086e 0x1aec38f87110e36))) (q (q (w 0x40f7846f0e2e 0x7bc38887db06a6 0xf0420640278002 0xab41c8868b161e) (w 0x188c36780f1067a 0x11bc38b80970db6 0xe7c16a459d83de 0x3c42ce8a9f081a)) (q (w 0xab436d86cf0722 0x1c8c19e80970c46 0x1c7c01387131712 0xc38587110e2e) (w 0xe00081ef08de 0x10640968b4b0c75 0x35e1ce80d6804f 0x45e08b828902f9))))))) (q (q (q (q (q (q (w 0x275c06680570671 0x11ac38b40cd800e 0x133452c42d58e3e 0xaf41868a588673) (w 0x1c0c508895d13de 0x7b40018456873f 0x2832001ca2b0002 0x230432a81e713ca)) (q (w 0x9145a186cd0d8e 0x2e6c06744cd815a 0x1b32067c0c90c1a 0x9145a184cd088a) (w 0x1c4c05680cf088b 0x2b422240cf8a9a 0x22406786e30e16 0x131426e84df02aa))) (q (q (w 0x7bc181853b01f6 0xddc54e868b0a9a 0x420c846f0006 0x14ec20380428113) (w 0x5f2021c46f0832 0x1c0eb842f0e0a 0xe34021899d0112 0x429d81ef0996)) (q (w 0xc1bb846f0832 0x11bc20c84508087 0x1b040e58ada8113 0x22408a81d50a6e) (w 0x3ec01382c1069a 0x10640f7899d001e 0x1602013c53b08de 0x21cc25b83b503ae)))) (q (q (q (w 0x13ac2ac8614819f 0x213a0e5c5fd0afa 0x75c0e583af0aea 0xa2c0be89fb03aa) (w 0x1c0138a8d019e 0x3ec20c899d001e 0x9e0f7846f0a76 0x33e3a2822d0e8d)) (q (w 0x7bc0138b890259 0xddc23780010a76 0x22aa013c0430006 0xc000802706ea) (w 0x7bc2d18002804f 0x2a5c3e540438002 0x117422c811f0a62 0xa1c3c988f6825b))) (q (q (w 0xddc00141cb874a 0x13745b441d58086 0x103c56183b11086 0x3420ebc0f10666) (w 0x22744218389118a 0x1a2c26d85d112b2 0x75c1e08401161e 0x11cc2b2833301e2)) (q (w 0x283405885cc81a3 0x1fec4e687c5162e 0xcf450885bf0b7a 0xa1e0488b9c83af) (w 0xa3c19e897d1185 0x29ec16a434d852a 0x1a2c0f381ef023e 0x276c0c2893908c6))))) (q (q (q (q (w 0x146428e848b0cbe 0x176c5a782ad1252 0x2e5c5ee859f0baa 0x421b809b0122) (w 0xa34140833d015a 0x193c4608295051e 0x192c33e86450fba 0x28441a6864d0d7a)) (q (w 0xf4c0b082a0851f 0x28442358b83080a 0x194c04d82810f7a 0x58619e80ad06b6) (w 0xa8600081ef0e3d 0x7bc36d80d10d9d 0x584150847301f6 0x14ec0eb8a41051e))) (q (q (w 0x25c05680030002 0x6f40808b0081a3 0x1f3429084290f4e 0x120c140833d0f7a) (w 0x3ca07dc4870912 0x244420787a10616 0x1edc36b83c101e2 0x16fc329869f1482)) (q (w 0x1b9c589839101f6 0x3442418489090a 0x2b42b28001012e 0x44428a03067a) (w 0xe34116888481a3 0x1c5a068c00101a2 0x9c0ea80d10cca 0x174434540278086)))) (q (q (q (w 0x1b4a021c23d048a 0x215a013c001004e 0x9a068c4e707de 0x108a013c00103da) (w 0xe74079c28108d6 0x162404b822681f7 0xf1415e41618a9a 0x15ac24e81610796)) (q (w 0x1f343ee895d17b6 0x19ac33485c70ff6 0x284449988670cea 0x5861ce854d063a) (w 0x9c1fb82770005 0x236410587d083ab 0x223c352801303f2 0x41818155038a))) (q (q (w 0xc1bb89fd09be 0x106429d802707ee 0x75c296820c83af 0xc0c0aa81c511b2) (w 0x9c4fe84df0002 0x9d4105808a83af 0x75c4d8836106ca 0x5540e2888f022e)) (q (w 0xc0c20c84730a76 0xc1bb86a50002 0x9c4fe84df07ee 0x3fc145817c8117) (w 0x11cc045800b01f2 0x22e4a488708017 0x16f42e287dd0c3e 0xf2c41082bd12ba)))))) (q (q (q (q (q (w 0x213443d8221042a 0xe742a680810e06 0x1c6c3918711048a 0x284400587170e16) (w 0x2122005c671004e 0x1fec3e483510a3e 0x184207cc5bf0b7a 0x9840ae88a70dea)) (q (w 0x230430487dd10e2 0x19d433586690c42 0x257415e8a01062a 0x14ac2bd849301f2) (w 0x23ec22c811f0722 0xba445984dd0c92 0x2da438d87030d76 0x2a9c12287170e22))) (q (q (w 0x235c26582371342 0x11cc1bb800b0aca 0xc0008a110a76 0x19c4064802707ee) (w 0x13e45eb86108017 0x21c409381a1034a 0x19b413e862110a6 0xe0c31282bd0cea)) (q (w 0x2844026895d1142 0x9145d0831d0e06 0x1bd405480f6809b 0xaf441085dd03ee) (w 0x98450081a1034a 0x171c30f867510e2 0x1f745d0804d0b8a 0x9143818a110f92)))) (q (q (q (w 0x280437f83fc809b 0x1342de866912ba 0x1c4438f8703063a 0x10dc1228a110e36) (w 0x1594385804d804e 0x1c4207fc6710192 0x1c6c391871f02c2 0x754013800b01fe)) (q (w 0x35e50880d68017 0x8dc55382e516d1 0x1c4406b872301a2 0x14ec389871b0e3e) (w 0x75407fc0270002 0x19c4385800b0d16 0x45c23984be822f 0x1994013800b0d16))) (q (q (w 0x35c026868a8017 0x1c6c38f871101fe 0xc1bb83530e16 0x1994064802707ee) (w 0xfcc389404d8ce2 0x19941fb800304ee 0x3fe0268027131e 0xbf208bc6711405)) (q (w 0xd1c1bb415d8fa2 0x36009800c82c3 0x14dc0b0815d0316 0xfdc001853b0832) (w 0x40e2804d004e 0x2c102820703fa 0x1c44040839e8027 0x1cac00987170e36))))) (q (q (q (q (w 0x2d0c36688c10b8e 0x8f426284dd04ae 0x19c40058665009a 0x1a2c2a68027022e) (w 0x48443a401381fe 0x25742df80f90ff6 0x8841e58821057a 0x204471887b042a)) (q (w 0x1aec3888703073a 0x4c4fe87170e36 0x199411e8a110a9a 0x3fc34581170016) (w 0x4b2009c8eb004e 0x137418483f106ce 0x2a9c1bb8b691166 0x429d80131342))) (q (q (w 0x8f401383f70006 0x2c332804d08e6 0xe33287110fb6 0x2a1c10980a910b9) (w 0x274001400b9422 0x9e25d81188027 0x2b12026c19f0bc5 0x200c30e81050c8e)) (q (w 0x60c5e640f984c2 0x2743b340ff82f6 0xc0e68037020b 0x2ac431381f2822f) (w 0xc0e6853b08e6 0x49e1678126825b 0x11bc20c8aef13f5 0x12e438e890482bb)))) (q (q (q (w 0x20cc0ae811906c6 0x11bc20c81170582 0x47400480870a6a 0x39a004c003039a) (w 0x23445f0819906c6 0xe4c25b87d70836 0x21c08e80850012 0x45c00181cd0a76)) (q (w 0x264fe846f0832 0x1f7404e8b430e89 0x1dbc59940858b7a 0x2740ad82110066) (w 0x230443882611092 0x9145a186cd0c42 0x25c36f4087837e 0x39c04387450182))) (q (q (w 0x3f429b854b010a 0x6641b0836506c6 0x2f840f8886f02f2 0xa24345841b11a2) (w 0x12dc4fd87d702da 0x10dc004834b0726 0x131400181cd0a76 0x45c237841913fa)) (q (w 0xecc1dd83928013 0x7340048453010b 0x7340f940098006 0x4425e84ca810f) (w 0x3f438486e481cf 0x2cd41b28363012a 0x29c44688be10332 0x286438e815514ee))))))))) (q (q (q (q (q (q (q (q (w 0x106429d88f110de 0x39c004801108de 0x26001811706ea 0xbfa013c0270725) (w 0x29fc16f814b0fae 0x2401384b713f6 0x45c00181cd0a76 0x26073846f0832)) (q (w 0x12dc20d86b90725 0x73429d8a7f11c2 0x53423784190006 0x254372402782a2) (w 0xd8c4fe838f010a 0x1ae41058be10836 0xdd4001853b068e 0x156c0a8846f0832))) (q (q (w 0x46608b80e70012 0x44413983490da1 0xe4c25b808913f6 0x24013886f0232) (w 0x260738011022e 0x156c0df88231095 0x12e4008819502aa 0x241408f82bf02ba)) (q (w 0xdd445984590d16 0x45c23784190a76 0x9e004812f0006 0x1b7c43c80c301a5) (w 0x5540138745012e 0x57425c8011032a 0x4440be8029057e 0x2414437834901fa)))) (q (q (q (w 0x22cc22c820903e2 0x11bc20c853b06ea 0x2400181cd022e 0x2743a2402781ce) (w 0x1dcc0d386d481a7 0x1dc06985ef1102 0x940138391116a 0x4440be827b0052)) (q (w 0x1a2c0df834901fa 0x1314482811f025e 0x21bc0f8830705f6 0xdd445984590412) (w 0x39c23784190a76 0x45c0048003039a 0x114c0748b7c804f 0x18142e280bb013a))) (q (q (w 0x80c05181e501c6 0x9c105853706e6 0xc1418381550ab6 0x116425c811f032a) (w 0xafc459815d120a 0x106423780110012 0xc0df81cd0a76 0x49a004c11706ea)) (q (w 0xff410f8ba10c4a 0x185c36685e91142 0x8640d0862d0ffe 0x18143e488c10422) (w 0x2f442588810c06 0x91418e81bf1422 0x9841088b32804f 0x171430b8b910066))))) (q (q (q (q (w 0x17fc30287c91052 0x175c1088ad880ef 0x1cac05480f701f2 0x9c07f8077149e) (w 0x10dc0f88745048a 0x73401b81bf1422 0x11ac18e876f0006 0xdd43b480090ed6)) (q (w 0x263b98711022e 0x190454a83090da9 0x83c370812d0722 0x1bec0df884b012a) (w 0x18143ff83750ed2 0x1c440f88745017a 0x9e00181170012 0x29cc25886fd14d9))) (q (q (w 0x7cc04a86e10c82 0x192400186fb039a 0x242398027023e 0xc04e8889022e) (w 0x73432084528013 0x14ec004868b01a2 0x9e00181170026 0x4c013899f069d)) (q (w 0x45c004868b0022 0x11dc0f940098a76 0x2400181cd08ae 0x25400140099112) (w 0xc04e8008804f 0xc4c0e4818a8013 0x15345478a4e806f 0x3461d0857080ef)))) (q (q (q (w 0x39e0048a850005 0x1b5207bc0130e89 0x20240d383911386 0x1dcc52a831d09e2) (w 0x1a2a07cc493098a 0x3e454e80430b5e 0x444044842f0926 0x1064001821d0012)) (q (w 0xda021c9fd08de 0x10643528b65095a 0x4ec08d86d4806f 0x22416d819d034e) (w 0x18ec4c3831d09e2 0x14ec24980370ee6 0x131423784190012 0x21bc30586fb13fa))) (q (q (w 0xd8c09f868a806f 0x4cc4018905048a 0xdc21781010216 0x1bec3708a2d0086) (w 0x4c0df853b10de 0x39c00180f7043a 0x7340f9846f0832 0x146a013c0270006)) (q (w 0x17e42fd867d0d7e 0x24a201bc21d03a6 0x1a9c46085c7138e 0x152c2cb84c50a02) (w 0x2ec04787588087 0x10c48f86bf0b8e 0x40c2f185d90d62 0xc742358495006e)))))) (q (q (q (q (q (w 0x1a2c4cf84bf0ee6 0x8f411f82450486 0x874508853b086e 0xc3b781bf0132) (w 0x2c9c4d788be806f 0x12543e787c107fa 0x18643e6821d063a 0x187c3ff861d0c8e)) (q (w 0x267c4c7404394d2 0x79a07cc54d0d16 0x18dc2d386b10066 0x10841ca89c5057a) (w 0x3e444c80d10ade 0x1dbc50880430af2 0x23c5f681030132 0x185c3e481bf043a))) (q (q (w 0x170442986190f9a 0x29a430f87ff0c36 0x3e444c40438006 0x10c235841f0af2) (w 0xc10e81bf17da 0x10c23b80368087 0x3dc013876b0e22 0xa013c0e70026)) (q (w 0x10e0f8803787ae 0xdd45164027804e 0x1c52009c0130ed2 0x2b9400140d183e2) (w 0x3e61228a2681ef 0x5c207fc3751455 0xbac2df83a5072e 0x11ac24a842b01e6)))) (q (q (q (w 0x1d2c3a28751112a 0x1dca081ca110e9a 0x91404e876b0e1e 0x153407f8103043a) (w 0x10c0018009071a 0x166c15d83868087 0x3dc1ba80430d16 0x10c3bd80028087)) (q (w 0xa009c0270026 0x20fa009c013020a 0x2ec2e485bd006a 0x179a013c0a90096) (w 0x2c9c280850902fe 0x20a43e6864716de 0xd624a85ff0c06 0x70a021c7590175))) (q (q (w 0x2b45048099003a 0x1c6c2da85a0803b 0x19aa07bc013090a 0xe8413f88a10cce) (w 0x3dc00e40ff88d6 0x12540098003086e 0x7607f831d08d6 0xc10e81f10e99)) (q (w 0x7940198a7c81ef 0x1afc04788c10b8e 0x51c38d80f70f4e 0x240df8a11086e) (w 0xce0098003015a 0x17fc01a82b11199 0xb8c08485d71252 0x125450880bb0096))))) (q (q (q (q (w 0x3de0df809908d6 0x9fc28b854f06b1 0x1f344668b6f123e 0x28442df85bd1052) (w 0x3da07fc46b092a 0x3de05680ff011e 0x157c24b830f08d9 0x29f414a80b1004e)) (q (w 0x7941af81811646 0x1f343e487c515da 0x28442df85bd0f7a 0x2642358495015a) (w 0x1ef44904027837e 0x175c49485ff006a 0x12c0e882e30212 0x3dc04780270176))) (q (q (w 0x11ac04c801d0066 0x2b40df8a11086e 0x7624a80030026 0xb449482e30bad) (w 0x10dc0f2811f121e 0xd4c00181bf1422 0x9e20c8013015a 0xc10e81f10e89)) (q (w 0x224260842e8067 0x3d443481570202 0x2ec025808f0066 0x17fc30288290b8a) (w 0x6fc508809d004e 0x4c27a80ad0012 0xc00e803708ee 0x2743b540278832)))) (q (q (q (w 0xe3400e80270006 0x11dc38f401d8012 0x1c7a013c01d08e6 0x227a019c75103e2) (w 0x61408f84c505d2 0xa5436588b91522 0x19742cf8679005a 0x284421b85e90bc6)) (q (w 0x92c12480ad06a6 0x153435a81430c7a 0x23c3dd86690792 0x58c2b6402d8132) (w 0x1ad42fa802d044a 0xb60df854d0f76 0xb201ac3350e9a 0x9c01a81f10e36))) (q (q (w 0x39c00e80130006 0xd604e876e805b 0x2adc0be40378006 0xa40ba8063112e) (w 0x144c03e807b09ba 0x2df40dd83330a22 0x4c1a980090e22 0x114c075809d008e)) (q (w 0x2b405d8003039a 0x27412740298026 0x16f43e48a510097 0x4c34580030052) (w 0x2774169888c8053 0xf3c0bf87cd0d2a 0x2c3c03b85ff079a 0x1d2410e89ad14a2))))))) (q (q (q (q (q (q (w 0x3442a680ad1422 0x7400184370052 0x39c345802d006e 0x3e43a840298026) (w 0xc014871f03e2 0x1a2c073801d015a 0x1c7a014c0270026 0x4c01485830b42)) (q (w 0x9440f9402d803a 0x7342d0802d097e 0x4c01485830006 0x180431a402d804e) (w 0xd7414684db005a 0x8f457686050cf2 0x286c1e080030ba2 0x4c0568a9d0a56))) (q (q (w 0xf2016c029004e 0x100c17c833702ea 0x99c28888af0a1a 0xb40f988dd035e) (w 0xd741468a7b0322 0xf0457686050cf2 0x14ac2e88a1b047a 0x10454e8a2b09b6)) (q (w 0xd4c0048003039a 0x4c0148011015a 0xc00e8579004e 0x265ea80bc8007) (w 0x1c4a009c53d1211 0x1184000401d90a2 0xa63ed8710804f 0xb60f683d70001)))) (q (q (q (w 0xaba01bc91916d1 0xf6001853907b2 0x2da2020c8c110ed 0x1c8203bc3e907de) (w 0x48c0f34089805a 0x48c09281488163 0x3460f181c1017b 0x230437780e79656)) (q (w 0xa4c19e835b0cb6 0x22ec05e40f7815a 0x14e41f3898d01ff 0x3dc11e823f101e) (w 0x1bbc1ad86570d12 0x2a643888293067a 0x1ad439080030e32 0x1c7c38d870d0c2e))) (q (q (w 0xc3904103815a 0x17941d087ea822f 0x187c33a8bd30d36 0x46611f85c50b8e) (w 0x1c7c38d80d70e21 0x45c38c411b8e2a 0x4b61ee8672824f 0x2b0c02c897716d1)) (q (w 0x28543618a6f1306 0x1b6c19980f107ce 0x171c52080970d9e 0x2b450680010cb6) (w 0x1c6414986ed07ae 0x1c4c388833d0006 0xaf42a78b10825f 0x18a4342895d0682))))) (q (q (q (q (w 0x68c20b8a810b7e 0xa744974133873a 0x16fc342844712ba 0x147c49a413b8c32) (w 0x4ec3fd88c310ea 0x4cc1108215017a 0x1c5c35d809b0346 0x1c342a4846308f2)) (q (w 0x14f400187190e36 0x1c441ce858309ea 0x276a099c02d0e16 0x1ef458b809b0ba6) (w 0xdbc545413b8ff6 0x192c588867d041e 0xcfc02e81b9096a 0x285449f87430a9e))) (q (q (w 0x19ac4d283c107aa 0x76c18f86cf0276 0x1aec23384170346 0x1c64376871b0e1a) (w 0x160c29e83530006 0xb2438883d7073a 0x2854552893e80bb 0x2694367830b0782)) (q (w 0x1bb43358a951266 0x232421a413b873a 0x4fe0ab8115094a 0x4fc09cc3f30271) (w 0x1bb4386895d0d26 0x1fec38b839d09ea 0x17a209fc13b0f9a 0x144c036819d167a)))) (q (q (q (w 0x24cc4d2830b05da 0x171c35b861f0cea 0x1f344a8813f0b8a 0x1c5c23c84ad0276) (w 0xe741eb800100ba 0x1c2c38d870d0e22 0x13d429e82c9005a 0x16f426c855080bb)) (q (w 0x238c4ae8221042a 0x841e283cb057a 0x1c6c3868711073a 0x1c2c2a680030e32) (w 0x17439282c9005a 0x119c4e487e480bb 0x1b1c14287bd0d0e 0x85426c85870d8a))) (q (q (w 0xe742a6884d0442 0xf141e58999101e 0x17439140218042 0x1c2c38d80d680bb) (w 0x1c8c02e871f005a 0xe540db405d8e22 0x196c2e3804280db 0x2441368ae906b6)) (q (w 0x2b450480390136 0x1c64164871b0e1a 0x1c8c1ce833d0006 0xe602e87130e22) (w 0x1c343ac89cf0c1d 0xe7438580030e32 0x1dc3924043805a 0x28c146801906e6)))))) (q (q (q (q (q (w 0xcec02180bb056a 0x214c04881530a3e 0x23042e387fb0f9a 0x19d4335866d0c42) (w 0x20413e8a01062a 0xc38c871b0e1a 0xe7429e802d0e16 0xd4200cc7230072)) (q (w 0x147c5a8846705a2 0x1ac430789cf0532 0x26c06b81b104c6 0x1fec4608621073a) (w 0x19a4341866b0f9a 0x19d42e3895d0d26 0x287c1f68b688087 0x26ec1be82dc80bb))) (q (q (w 0xc2c18683d50d9e 0x10c49989a5152a 0x4e40ab805d047a 0x160c1f981330a8e) (w 0xc38c86ed0e1a 0x1c7c1ce853d06a6 0x1c2c388871b01ae 0x843924043805a)) (q (w 0xc38c839d0e1a 0xb4385871b01ae 0xe400c87230086 0xfa438340198e22) (w 0x7fc39240218586 0x153c1ca88648087 0x1c6456985b080bb 0xe439187110006)))) (q (q (q (w 0x1203bc0190e26 0x1c42002c5a50536 0x1122099c723073a 0xa4c54a87170d76) (w 0x1c941e3855d06e2 0x1c6c3868bd91442 0xc38c802d0e16 0x222a09dc71106fa)) (q (w 0x2ec5ee88c10f8a 0x46449c86750cd2 0x2b43f582cd0d36 0x265c07480ca8233) (w 0x46438f813b0d9e 0x1c444698a21078e 0x2b439285690a72 0x1bb438d870d0bd6))) (q (q (w 0xc38c802d0e16 0xddc38980c506fa 0x1c7a065c3f716d2 0x12405787eb143e) (w 0x8f41218099011e 0x2b40df883d0ad2 0xc38c871b0e1a 0x1c2c10e81ff0e4a)) (q (w 0x1dc01c80cb005a 0x1c8c09980190e26 0xb408d870a8093 0x2be39184f507ee) (w 0x59c0b780e912ed 0x14bc3c681d90d9e 0x16344cb823d04a6 0x1c3429c84e1143e))))) (q (q (q (q (w 0xb438586ed0e36 0x4643f780048233 0x405680af0e3e 0x1c2c38680cb0092) (w 0xc38c8039005a 0x1c8c00c871300ee 0x8f448640058266 0x14e42708a1f0b1a)) (q (w 0xb438589f10fde 0x28430b40498e26 0x164411e829304c2 0xc38c85390aba) (w 0x2da4021802d0e16 0x1c7c38980ad0092 0x13dc59f40438db6 0x9942b9849b09fa))) (q (q (w 0x19ac33486210f9a 0x24c04688a10cea 0xb1c02180ad1412 0x1dc09980050db6) (w 0x1c6c01c80190e26 0x1c2c00187190e46 0x292c5b44005805a 0x275a01cc3e107d6)) (q (w 0x3840728a4b00c6 0x26f443c404381b6 0x260c536882b00b6 0x3b437d8333155e) (w 0x103a024c0c91316 0x3b41f086fd04e2 0xde203bc0c91316 0xf04428876d0006)))) (q (q (q (w 0x103c046c7670ee6 0x3244c580ed04e2 0x8dc59887790092 0x4553800100ee) (w 0xf84046877880ef 0x262c076840f07ce 0x1782046c0490192 0x1de43b6892308d2)) (q (w 0xcec293823d0462 0x20cc07187670146 0x9c406286fd09e6 0x1bec031808d0806) (w 0x1dcc064898b01da 0x23603b81cd0092 0x156406380cd01f9 0xcbc194840304e2))) (q (q (w 0x124064898b01da 0x262c207408d811a 0x23604680ed0192 0x1d9c11888510ed9) (w 0xf041f383e10ef2 0x1dcc03b81cd011a 0x9c411c40498092 0x124206804907b6)) (q (w 0x12606480ed1316 0x203bc2330001 0x73408e408d8226 0x2be0ec80008127) (w 0x2063c10d0001 0x8ac00040cb838a 0x38e087800081b7 0x2086c1150001)))))))) (q (q (q (q (q (w 0x2094000410f846e 0x45646c80008227 0x208cc8630001 0x2684000411b838e) (w 0x4ce4af8000823b 0x209dc48d0001 0x297c000413f9072 0x51e53780008287)) (q (w 0x20a4caa70001 0x5cc00041518d86 0x586181800082bb 0x1db2000c6f10001) (w 0x1fb20b1c7750006 0x161c3da816785ea 0xb5c21a416d8a9a 0x22020b7c4ad0a26))) (q (q (w 0x181a0b9c1230342 0x1f243ee872b17ae 0x29e20bac4c7037e 0x98445085010ee2) (w 0x5d430b86690d3a 0x2f3452c81a50796 0x914263846902e6 0x5420b9c1bf063a)) (q (w 0x2ba0bac115120e 0x16ea06dc0cb01b6 0xec4488417d842a 0x2bdc4e8418187b2) (w 0x6160758ac28307 0x2a4a0c4c22d0311 0x25ac3fc418b87be 0x18420c8c2810f7a)))) (q (q (q (w 0x23041308a4f03ee 0x2be20cac2450c42 0xc5c3ee859912e6 0x19dc0d081a5061e) (w 0xa045c384a10f7e 0x6662638467082e 0x14320d1c24512ad 0x10d20b4c8b702d2)) (q (w 0x4620d7c4af021a 0x1439041b18a16 0x1b3c1858a16836f 0x1dc04680ae8373) (w 0x43608680ae811b 0x29620e1c31507fd 0x2f2400941c5863a 0xe42058b69016a))) (q (q (w 0x3c437583e11496 0x1c8436783750a7a 0x2a644288a530e26 0x191c26384f5086e) (w 0x1b6c1ce87150d92 0x1b143e6888d074e 0x231a01cc7111652 0x1c3438d880f017a)) (q (w 0x1b143e688bb0b06 0x1c2c01c82150a9a 0x7201cc7111652 0x2a6401c401d86ea) (w 0xe604484f5086e 0x160c263880f0b15 0x140c0b2825e838f 0x131c0e241c9834a))))) (q (q (q (q (w 0x1b6c0058260838b 0x1b1c38d801d0826 0x48c39f86cf0392 0x191c2c1880f118e) (w 0x131c38987210d92 0x1c2c0e386cd0c42 0xe438881890112 0x2c0e287148017)) (q (w 0x2243858583101e 0x2e21b84f51532 0x6635780190e29 0x64389833d0f61) (w 0x1c4432a8721147e 0x1ed200ec00b0e3e 0x1c443898189101e 0x6439040398b06))) (q (q (w 0x1c7c00e86c70072 0x28fc390401d8016 0x2e005871f003a 0x2c00ec0890e15) (w 0xfa425b8b688017 0xeac5c487d707de 0x1c943768721000a 0xf7c1a740398016)) (q (w 0x7163768b890a82 0xbdc4da8a4916d1 0x1abc1ba83bd0812 0x1c840e6c3df0a82) (w 0x1c540058725086e 0x4bc08141d38072 0x1c8414983570f8a 0x1c8c0e98713067a)))) (q (w 0x1c2c01c8715038a 0x1c4400587250112 0x15741a384388017 0x2e00581268073) (w 0x1402044c15910d1 0x26240d14159861e 0x1c44386871b0bd2 0xd1c02d0e16))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,631416521395998294261552521268),(1,2040039),(2,138555176583265),(4,314470019275912685749587583014),(5,125908846706782),(6,981900731069595794),(8,163),(9,9187491979034535583942),(11,119860593524883),(12,9298280541963350106280),(14,1376320),(16,9408947489558740271319),(17,8707750515283405938852),(19,9408979020803176939572),(20,1376412),(21,13691822245),(22,16711688360),(23,38387896251253052989415489),(24,1013428677374484637),(25,136905304703040),(26,876597),(27,596755109056659927260523200672),(28,1148541614736203933),(30,1148554810285105371),(31,15436669071),(32,238048428597286),(33,557140121031258947366996328593),(34,7305658333200229924999),(36,1139534411320139860),(37,16710631477),(38,119687567144357779625836561),(42,1139540463332327612),(46,563003286044237884),(53,837764099563708551),(54,563003285842878534),(57,7637744768020833730696),(58,68007870329103000978653317),(59,103915459944500),(60,7674638256168252833927),(63,4686036006804967137333),(64,563005485268770893),(65,1270064574820999191),(66,139103053660317),(67,12886278197),(68,1387141674136117293),(69,14094753694022032171055),(70,801735851964932148),(73,102266595065909),(80,1860034479557951510),(83,6235476935654773530676),(85,285881050467906041277011710090654579922050751333408830),(87,103366039732276),(88,1396172513494818838),(92,58488567395543243858346433611403673604),(94,32040334631909113400229927),(95,68627115231416724649671504049622712338),(99,92919806599220),(101,12550823988),(102,594277717488728213050944102533),(103,139102583783488),(104,6287809451553322430882821605482518),(105,12885426229),(106,224873012699202),(107,4612194983465907298369),(109,102815344336948),(113,125905424130100),(115,3568541202671361275239353965616305413996994582),(119,9408956502255955804353),(121,4686036006804833140821),(122,6247229765882061438279230744051718),(123,435582201138410132480472609141742165827646),(124,572025876515299350),(125,4686036006804833181781),(126,9798992004),(127,517249969381994381909560444854410290872359),(129,124528214870864469103927361),(130,14362001461),(131,1315079681447600132),(132,1823994134176776196),(134,1031427680707649588),(135,139100905775156),(137,1139548159443443764),(138,851275997957562420),(139,1892520),(140,1139514621251829812),(141,118208037281844),(142,1139543210634485812),(147,1376358),(150,8892344074404938571983),(151,9408961006405338972328),(152,126455515504774),(153,1139531664621600820),(155,9408879927867479441540),(156,9408947495605785428130),(157,1139542110049198132),(158,140204377366732),(159,1139548159778988084),(161,9408979020804116422708),(163,77077913128302342915104820),(164,139102919041076),(167,72846562326915467196104877),(168,9408623198495906701364),(169,1531277205324841037),(170,102266259734690),(172,13577312605488510992463),(174,8560320698772660527156),(176,1085494519158644788),(177,835668),(179,274854728797776962301364633666),(180,5172640920948884669455339540160674),(181,38387896273771601955635238),(182,63473212974266446591045718230008610878),(183,8892375604549393973412),(184,84628718488138369597014082),(185,314470926044064370817350770741),(186,631415917375819353565187678260),(190,15089999660526313381934),(192,9408924968811823866001),(193,96718235010748841082462214),(194,1085491220154261661),(196,8322211925),(197,9408852906269715587232),(198,68009752131199995640807559),(200,126035128849273411139510308),(201,3210102802481169088534),(202,8782597832631763190715382524772374),(204,21103786612797840941451959652892287038),(209,41375629128089845958119092220873523244),(215,8892375604548789968948),(216,5132046388157991753927013124292660),(219,16912810081),(220,68010268698602294670401552),(225,193520556802125),(227,115458614451225134589788225),(228,911220587149068666456068571181),(229,37783433377473435775156301),(230,631424684154348672795564236968),(231,15385134050509878370341),(238,15237560097920201842711),(239,124825649627337670324174911),(240,170436315299878),(244,3800421130839018324015),(245,12953395252),(250,16643530805),(253,126941712344346214680379418),(269,3186971),(278,16979255381),(279,6287799536849558841155769593905156),(282,15089945617330784911409),(285,1148553160883421371),(294,1445725307562344510),(297,140200551743650),(301,38388006967746293205090369),(308,1540300897656692758),(309,32039855016569794759639046),(311,32039670540121858879045636),(316,15436906723),(323,309517049787042102961596579844),(325,13691822212),(337,572024230267854908),(339,17046683701),(340,126457663250566),(342,4612194980716792684626),(349,123709890871453),(350,15053020595190753755202),(354,3579091736498750930966),(357,192969995468806),(360,13429734148748914237484),(369,216058464477190),(371,9408924968811891384480),(377,1711436584253612092),(379,1148536666665394383),(384,1076479072627450006),(396,1139537164662710374),(401,1121528813467656361),(412,38387564173825980926386238),(417,1878070867628875802),(418,140204712624237),(421,9335160511064878801074),(423,9408979023552426246306),(426,314470019275912682452529192982),(437,999917878962077846),(438,38386973832963681820311574),(447,139103523487844),(448,148380726276937133354443399985792811409452),(450,124826276857169123924820030),(453,2064508),(454,16913473660),(457,14631420108),(469,9408979025201693687970),(478,9408947495057036632279),(481,314468810091802611547631706116),(490,311992929939422362203222278210),(491,1376309),(502,140204243116222),(506,1148555360443678927),(508,21103766337811040899765554716277588012),(530,4612194980717128286244),(537,1031448570488528965),(543,1148538315999994006),(549,1612349146718330887),(551,131407277514886),(554,292768063861080086),(568,15638257893),(583,572010484829003824),(584,13134644792563942072388),(587,1603343596529541197),(588,15435874357),(594,13429734148748914294828),(595,13429788193594314162225),(596,500916249433740747871160036878566971506754),(608,1135039063399170220),(609,13503521126143398363182),(619,1612345298226176038),(631,5172633493308612027649046307143830),(637,314470926228504788307146055702),(639,32039854985043497655377926),(642,563012082607071317),(658,1112516666678870180),(674,9408924972110560174242),(682,762601289780525077914945159174),(688,16980574422),(689,33853833920188962826453008),(692,68723839295510),(700,16107044917),(706,123314344747334449559617602),(711,1148557009710866622),(713,140203706269886),(714,1769972931565568044),(716,14093884496544566927422),(719,1787965337157812228),(723,1842008532686258180),(726,1544804497485185046),(729,1860056471401144358),(732,3481873),(736,3449113),(739,3547417),(740,468418346409443336),(743,3350811),(751,14499618272979467206722),(753,1783483730447679532),(754,14942340130748496445506),(755,1819512527466643500),(761,11252991316006586122306),(763,169881056804944),(765,3547445),(776,307041168527758110209454997532),(784,3547457),(785,4612194980716322758673),(789,76472860098354192147685460),(790,3481929),(791,2941257),(793,1035947774888738918),(796,136354073264332),(799,8191340761509778399374),(800,1139532215585316948),(803,3481969),(806,3514709),(808,4686035996357056512053),(810,3449175),(812,1396198906136109109),(815,14020088513049668362285),(818,16711491636),(825,8892344075504718643407),(828,3514711),(833,3383655),(835,3449191),(836,3481959),(842,2271904730338006202848682145497134),(843,122113314269300151913250860),(848,1139548160853319868),(849,3023201),(850,1085494519158989007),(852,1711436585125814331),(853,3837359667078345818120),(854,1148557008301646014),(855,1121528813736173783),(856,218257487486980),(857,1720444883154198590),(861,11275116613),(878,9408839372927153684625),(885,68010194893611054184792209),(887,468430991934406694),(889,8377266591295115421459993787416598),(891,1044962114592628775),(892,9335137996365679403184),(894,139102919516317),(896,4686035998008270356542),(897,572010485097603134),(917,20804255763),(924,1711436585126027349),(927,1441221707330756625),(929,1531277205727518788),(935,972895727079120967),(939,1585336894333083733),(940,218257487446025),(941,77078356133924276226678990),(946,136349240836228),(952,15089914069593136472110),(957,15033172021),(960,3837359668177857445896),(978,999917878962077875),(985,2892057),(988,114860497212369227316109380),(990,3416421),(991,279807698323500494243930701892),(993,479138510115790575446826639807628505088066),(994,3383639),(995,1148557009912340670),(996,3383607),(998,3416445),(999,563012082338471996),(1002,1589840493758890006),(1003,140204713017564),(1004,9408839395470833500310),(1006,3383679),(1007,77078356133924276428005582),(1009,1067421288924741716),(1011,140204712886460),(1012,38388006967746293205229633),(1016,3137889),(1017,572019281996030039),(1018,9408924972110560198818),(1019,9408915964910768808070),(1021,3416405),(1022,228704928890960),(1023,3514721),(1024,1139534415615606868),(1026,1148557009375387855),(1028,4612172460519632535612),(1029,1720444885033402430),(1030,140204713017532),(1031,139649251549247),(1035,4685968442362645954608),(1037,14130714927699797540944),(1038,1139543212245614780),(1040,262470492037476332793191841836),(1043,14093884491596093440062),(1046,38387896273771601955954735),(1048,74962477587087005037723798),(1050,508942496181698577),(1051,314474553079809160784839688240),(1053,292766964349321224),(1054,391848905870377013),(1056,3121509),(1058,562985691710398502),(1059,3121463),(1060,1396185707835703334),(1064,572019281996005463),(1065,3449161),(1066,1711471770773463132),(1067,1148557009711120606),(1068,1540287703718486023),(1069,210015244501051),(1075,4612235510914415722556),(1076,169328817643556),(1078,172884213875458018691234231915361341915180),(1080,175930383802416),(1081,9335097462319832735908),(1084,1139514621251829917),(1085,4686022487209388245054),(1095,9076816018191838306482),(1096,194068164886588),(1097,3579091739246523301948),(1104,193521630584924),(1107,1720545490481061935),(1110,15385147574503101579341),(1112,3468379744108309430294),(1117,14020088513050473668653),(1118,3514697),(1120,3547447),(1121,1531279404817883218),(1127,1711498158918287452),(1133,391859901523542054),(1135,14906410425567597305916),(1137,572025878327337020),(1138,13577312605488040910865),(1143,1860056471401144342),(1145,8117414157133615865989),(1146,4169428084752600719382),(1150,12101573076290661130248),(1151,8892267488468502978696),(1152,16644177929),(1157,911200947269939555092411514960),(1161,1441214007528112145),(1162,279807698323500495343442067494),(1169,1080990362929848404),(1170,126458199326803),(1171,1080981565830127687),(1173,1477242807164370961),(1174,3137817),(1176,72846082459336082153635976),(1177,1585335794821406800),(1178,6912622599),(1179,76774980764686125607600270),(1180,1819512527936544812),(1181,77078097884006443725979810),(1184,14020097521898996146236),(1185,1711436584052031547),(1186,9408965508355497582782),(1187,136353871487108),(1188,1720444884831576111),(1189,9408924972659376775344),(1192,1711436584052072507),(1194,13208337187768711766095),(1197,13134568226422474448964),(1198,224868919058498),(1200,1139543212245672124),(1201,881516070503235683983752314957),(1202,175934544551998),(1203,1441221708136063035),(1207,436900847076171858),(1208,1603340298196131925),(1209,1720444884026376251),(1210,1148557009375166637),(1213,1148550411634614491),(1215,1531292598890307652),(1216,1139547059999326365),(1218,1441220604597739537),(1220,123314344747336099095494722),(1221,1139534415614607388),(1224,77078097870501145153880262),(1225,114859759342613973703311405),(1226,13691822215),(1228,122408425186410819356295234),(1229,119688342092277903713206338),(1231,122609975935060),(1233,1032519071119906817084119228484),(1237,9076811514592278274183),(1241,53332153065494),(1248,140204444549336),(1250,12987985065750416711748),(1254,1878069770868924493),(1255,1396172513696170031),(1257,51509735027119074660946957828498800644),(1258,108210962388052657274740804),(1263,193520556818449),(1264,572017632392921147),(1265,1139548160853319900),(1268,1148554809748234455),(1270,1612350795918622799),(1273,62870636653085369849487496),(1276,1085497268072390820),(1280,193520556744781),(1282,1148557009912316094),(1283,1724935837256810504),(1284,563003285842878486),(1285,14020966716625669070893),(1286,188022327492678),(1287,4686035991409254170653),(1288,67),(1290,140203907596463),(1294,140202833592431),(1295,140203907473598),(1298,292768064666484758),(1299,562985691710398486),(1300,14020097521898996146268),(1304,9076798002144061571207),(1305,999917878962151559),(1306,136904768684247),(1307,1121531562716569815),(1308,136904768757975),(1309,9335137996365948010660),(1310,628947897750361596845895303334),(1311,9335174030110769250472),(1312,18790662161),(1313,77078245493997728710770894),(1314,1130525566757953671),(1315,139103657705574),(1316,9261301474976778084557),(1317,8302034751047588880529),(1318,1396185707835703318),(1320,1396185709312221237),(1321,13577312605488242237457),(1322,1135039063399170237),(1325,72845344589573134576918664),(1328,14094852773212156780609),(1329,1148557009375387823),(1332,1441220604597878837),(1333,16980574295),(1342,30830043577577798159613956),(1344,15385147560759206117436),(1346,16912449589),(1354,193520556802065),(1356,131956831748201),(1357,1148557009174143191),(1360,1044961022799651021),(1361,1148555359436914878),(1364,1139547611097505980),(1365,1013431976446238880),(1368,9335137989765186732189),(1369,4612194980717128286268),(1370,38388006967745191277461552),(1372,1540287703248683030),(1373,8707908163812231250052),(1374,1148555359436914863),(1375,9335178530961348853917),(1376,9408852905719624155286),(1380,14020088513049064382509),(1382,2576128491667288936085707345477676),(1384,51509735027119074660960470826538598404),(1386,193520556818509),(1387,2515281262251981731506388558430236),(1391,1148557009912447198),(1392,13577312605488242499632),(1394,1278005),(1398,170430141284405),(1400,1148550411634647206),(1401,1878056576125411410),(1402,14093884498193834369086),(1412,572017632325853249),(1414,8302034753246746378385),(1415,572025878461734977),(1419,1531292599561445461),(1420,12987985065750416695304),(1421,277318517883936931955645480969),(1422,1720444884026400827),(1424,14020088513050138288205),(1429,11806479219254303899693),(1431,193528878473313),(1436,15385147574503235821645),(1440,1139548160047816861),(1441,1720444884832075841),(1442,224854557499398),(1447,119688268305299409180672066),(1451,1661864000788856880),(1453,32038969482772916761501702),(1457,3800484193329906098198),(1460,119860593524904),(1462,14020088505352482988085),(1466,14905446628856040955950),(1469,13134550211474074664996),(1470,9664364553),(1474,6494042131851214160008),(1475,13134568226422474448981),(1476,16980295848),(1478,1035947775090065607),(1479,9335178522163913654445),(1480,11363649248705133297709),(1482,8302016732800855900305),(1483,224855832674310),(1484,8892344075504718569632),(1489,16644276309),(1490,9408884439714182652111),(1491,6936754982421794078853),(1492,74357830281905344559308966),(1493,57181517570055),(1494,1117016417277452433),(1495,21104029996757999467943174895263260718),(1504,68010268698602297154076817),(1505,12101532543344930578500),(1507,77077507489113046001041542),(1509,3023169),(1510,34156213156237182209867824),(1512,32039855016569795229794310),(1515,210015244632123),(1517,14021056788619625930829),(1518,222656809418758),(1526,4611978786491584626724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6940b28b5715c1 0x1c2c26384690346 0x6941314165805a 0x2d0c28b81531042) (w 0x1a7431087fb0fba 0x59428086a70d3e 0x1c84016870b101e 0x160c388870d0e36)) (q (w 0xc7438c84c708d2 0x68e1e283cb02cb 0xdd400989ab0551 0x203c1c240138a7a) (w 0x3b45e041c58b06 0x71434e8a530d9e 0xba4178801316d2 0x1c6426384690782))) (q (q (w 0x716016870b06ea 0xdf420586eb1729 0xd4c1e083d101da 0x57c2ca86630e2a) (w 0x294c28385010d9e 0x1c2c38a83750e36 0x25942be41d3805a 0x2bd42c387230a96)) (q (w 0x1884016870b098e 0x203c34e87dd0d4e 0x756016870b0b06 0x75452981b903a5) (w 0xb41ba870b038a 0xf040d187150e42 0x1c6426384690016 0x4c5b441a3822e)))) (q (q (q (w 0x1b3c204832f0652 0xb41ba870b14a6 0x25cc36486470e42 0x71638c84c708d2) (w 0x7160e282410039 0x191c3ff8a010951 0x159458e86c90d96 0x1c8401680050e16)) (q (w 0x1c5418e83c50796 0xf04388870d038a 0x71638c84c708d2 0x1c2c12381a11799) (w 0x74e2638469005a 0x141a0ebc7190e42 0x7540d08a530372 0x1c8401683750e16))) (q (q (w 0x1c6426384690782 0x7140d181d70e2a 0x68e0058117083a 0x2e3200cca3f0031) (w 0x14b41b484091492 0x1c7c00c87208373 0xeac39040198346 0xf0400c8725036e)) (q (w 0x7320d1c6ed0016 0x1c5400c8725022e 0x2a6200cc7210346 0x1438a8003025e) (w 0x1f1408141179712 0x624149812f141a 0x1c643888713067a 0x1c54016870b0006))))) (q (q (q (q (w 0x645c48721000a 0x22b436580aa8207 0x194c33c86170d6a 0xd5455c80a1098e) (w 0xbc122833d0526 0x1c3405681890a9a 0x1c2c00187190e22 0x1c94390841d005a)) (q (w 0x2c00c87130206 0x2aac0c58b688017 0x14f41ba8003077a 0xc16180128033) (w 0x24e423480f68027 0x153c39c8ac9094a 0x1f341a8827d04d6 0x194c34886210ff6))) (q (q (w 0x28340488bdd0cb6 0x79a017c293067a 0x2eac0928117101e 0x2ae432d88c1005e) (w 0x1c6c389833d015a 0x2da4174841d0e1a 0xc38c83b70762 0xa41dc87230e42)) (q (w 0xbe388800b0722 0x2cac055c9510179 0x1b3436286210f9a 0x15342638af502d6) (w 0x1c3438d8725101e 0x3ac00c40f78e22 0x1c7c001871901ee 0xbc1ee86af1532)))) (q (q (q (w 0x1c8c1c887210006 0xedc1d88b690772 0x6600e800b0052 0x6438a8565036d) (w 0x140435188a0803b 0x2b7c54c8493098a 0xc743908003101a 0x43c5b4871f07de)) (q (w 0xe441d983bb0286 0x1c8c00c87150016 0x1c4400e81890e26 0xafc1f9875a805f) (w 0x150427a83bd077e 0x138c0b440f78006 0x11e435084ab0232 0x2c37680f70e3e))) (q (q (w 0x150439185570032 0x1c4400e81890e26 0x1c42017c721005e 0x21e41a2409f813e) (w 0x2a6426281970a02 0x1c840018a0515be 0xc74597866f0c8e 0x2da41f788050e3e)) (q (w 0x27c36d83b30776 0x1c5400586ed005e 0x62438987230032 0x592017c711003a) (w 0x131c1e28b1d03a6 0xb438c870b038e 0x19a43ee87210006 0x1f741e581c6813f)))))) (q (q (q (q (q (w 0x228404fc669013e 0x1c9400583910e3e 0x1c2c0018719005e 0x6438a8721005a) (w 0x25c08786da8017 0xf5c390800b1552 0x2e388801d0e46 0x1f9c4d183910ff9)) (q (w 0x22841c885808033 0x131c3df8493013e 0x1408780190e4a 0x1c2c23586bb063a) (w 0x1c5c38c8417005a 0x1c44390800b0006 0x6451b87148033 0x13d400184810a7a))) (q (q (w 0xb404387210016 0x21e44ba40198e42 0x762a08a630272 0x6438f86ed000a) (w 0x28040b840058e42 0x1ffc4ea8743005f 0x19fc2e386830c9a 0x1c6c21386810cee)) (q (w 0x105c38886bb0e1a 0x1c64005871708ce 0xba043c7210006 0x1a0433f85c70ffe) (w 0x15ec29780ae805f 0x1c0c0178b870926 0x5245b482e9101e 0x1c3438d811d021e)))) (q (q (q (w 0x6dc00c871f0e22 0x1c5c233802d0e16 0x1c8400187190016 0x27408080050e4a) (w 0xb63888087000b 0x18a43de800516f5 0xc38c8467005a 0x1c5c35d87110e42)) (q (w 0x119c09340058016 0xda016c00b0e2e 0x1c7c1f080eb030a 0x1c541ba80130032) (w 0x2d3a002c721000a 0xadc4ea80910eb2 0x1fec316868906a2 0xcf40c486530cae))) (q (q (w 0xa4c5068293082e 0x1c3438d86bb005a 0x1c840018719067a 0x1c5c00287130e22) (w 0x2c32002c0290016 0x7c4002400b87ca 0xa604e87748033 0xc319402d8032)) (q (w 0xc8c002402f8c72 0x21e4b88796806f 0xb404fc1eb0009 0x1b845ad826081ef) (w 0x16f452086d50092 0x2b450880a10c2e 0x1de2024c22d0ede 0x12411e82450f8e))))) (q (q (q (q (w 0xa4c3778bab0246 0x19942b04049845a 0x119c02481048203 0xdfc2b08003148e) (w 0x1408080f7019e 0x131c1aa88508093 0x150409c40cf815a 0x14c02887648203)) (q (w 0x42c0024103800a 0x45e23d80048217 0x4661ef85450009 0x1e2208ec467170d) (w 0x117a093c779045a 0x1ee2097c45b0fee 0x1209cc7fb0f9a 0x41433241438cca))) (q (q (w 0xddc4e04149800a 0x5a640d858682cb 0x120cbc1490f09 0x31c00241a388ea) (w 0x6de23e8004818f 0x12095c12b0009 0x4a400240e381c6 0x51c4f981508253)) (q (w 0x11a43cf414791fe 0x5060a08004838b 0x1202ec2f300b9 0x73651a81c788fe) (w 0x28ca006c0170019 0x1504010401787e2 0x2e076800a8043 0x6220e9c0031485)))) (q (q (q (w 0x134c41641d59672 0x766242869483af 0x20edc24506d9 0x14fc0974001802a) (w 0x4be0748174802b 0xe020bac5770361 0x148c0dc415f82be 0x4742b381ce8363)) (q (w 0x14053841716c6 0x1ef45bd841d010e 0x119c19e8ab90ca6 0x12043c2810312) (w 0x6d400240a78366 0x6d60dd80048367 0x120d6c1ad0009 0x4d400241ab8356))) (q (q (w 0x14e0298004826b 0x12028c0510009 0x38c21840058222 0x1a5a0dcc1170223) (w 0x128c40441bb930a 0x158a0e7c3150742 0x3c449841eb9292 0x5020f6c057036a)) (q (w 0x2320f7c1b30216 0x13a42c9408d8a5e 0x1dc5d341f184aa 0x37606c825301ba) (w 0x7ce3d180030f35 0x7de0d981ad02a9 0x23f2096c3750259 0x5620fcc6d91202))))))) (q (q (q (q (q (q (w 0x6dc2a441598992 0x209c3a7838483fb 0x88c50741ff8fba 0x8165e588e48407) (w 0x304061806b01f9 0x2ea2035c0e101ca 0xe4a060c1a30252 0xaa061c3b5075e)) (q (w 0x7dc2168a3b0df2 0x20744f182010a56 0xae08b84ab0022 0x143a070c0f70e89) (w 0x258451d420183ee 0x45c0718175040f 0x6cc28942098022 0x10d2105c117095e))) (q (q (w 0xe4a106c11701c6 0xf8c1c94213864e 0x12e4085842e843f 0x89e11a82bc844b) (w 0x3f40de80c7015d 0x46c05180b503c6 0x8c652280fc8457 0x6be08b81af0201)) (q (w 0x1ec02d80650725 0xca41c9406580f2 0x8ce0328079865e 0x394296803f1581) (w 0xfe2a083df09de 0x1bf4072c4b10725 0x1a60348392846b 0x5bc1c983271295)))) (q (q (q (w 0xd3a11bc11701c6 0x28740ef42398186 0x12bc55d41df847a 0x91e01c83928483) (w 0x10bc124c533015d 0x4fe2ab813e8497 0x1f2127c32d0725 0x29e0748059014e)) (q (w 0x444249827b0271 0x14fc4c84139885e 0x3042958abc84a3 0xf7c11c42578a7e) (w 0x14405a80448473 0x8da022c2a50256 0x4ae4bd8af1026a 0x1fd412881f7029d))) (q (q (w 0x136c29f83e70476 0x66a09ac97b0346 0x4a412a80670356 0x62c3ef406789d2) (w 0x66e25b87d6829f 0x94607e837b1461 0x223a03bc0770219 0xc0411c410d8196)) (q (w 0x15ca11cc5411536 0xe743e68a8105a2 0x85e10b894284ab 0x3f2027c04f1635) (w 0x502133c05100a6 0x462136c0e3022e 0x1a403d41198022 0xe4a034c0e914b6))))) (q (q (q (q (w 0x6d452d80690656 0x15602a8a3a80d3 0x1aa03dc3cb0671 0x4402b805904a6) (w 0x201411a87d680b3 0x1a6074806880d7 0x205c366817b0081 0x9141e584d50b16)) (q (w 0x5ee297857e8083 0x1cac5c8804f1631 0x22f43ff8263139e 0x19fc31088c10bf6) (w 0x13e0df895b0d02 0x19841fe87711121 0xeb41e5830d0082 0x158a020c24515ae))) (q (q (w 0x98c4ef82190422 0x1b2c31087ff04c2 0x8461e286b30d9a 0x14343f18467009d) (w 0xb4c37e839309ca 0x84402082c9059e 0x58c3bc876f048a 0x5e40d68a1100d6)) (q (w 0xe4427a81c71562 0x7d404e80c90aca 0x267c1d540418022 0x5ca027c0110ef2) (w 0x1dcc0b187550ede 0x1041c8804f00d7 0x392020c09d03ea 0x20143eb83ab07d2)))) (q (q (q (w 0x10457240e58022 0x194404c83c28083 0x2b420bcc24501f2 0x21a411f81a5003e) (w 0x17ec5348265139e 0x6fc10e86211182 0x1dac0db842c835b 0x105420b827b0926)) (q (w 0xf544aa89c502b2 0x19d434686a707fa 0xc743aa876f0c62 0xe841a981ad08d2) (w 0x1d543b78163072a 0x1fc0fa839d0ee6 0x2a141ce877302c6 0x26435842118082))) (q (q (w 0x144c1988b7d0b92 0xe4c1868291096a 0x287c1f688210bc6 0x1dbc11e8243047e) (w 0x2fa10cc1570eaa 0x1f2435889d30b96 0x185c052801f0246 0x29a45138bed108a)) (q (w 0x1daa00fc21d037e 0x86428984671542 0x16441c9852b096a 0x7c11e8a1f07da) (w 0x267c08081570366 0xe541d081c70a7a 0xe8c3bc87550ede 0x8440b18011073a)))))) (q (q (q (q (q (w 0x5e2052c39d03ea 0xe743aa876f0742 0x8c21a40a5814a 0x8e0d984af0216) (w 0x10602080a51509 0x1e2a052c3f303e1 0x28e43b440bf8632 0x81439f4179838e)) (q (w 0xeaa0f8c7731246 0x1dac0f8877907be 0x18ac2a486d5036e 0x14f4001876906ea) (w 0x1041c881790022 0x6de009824e82f3 0x4c1c9832d0061 0x4e3b48375025a))) (q (q (w 0x102417b81b103a5 0x1de4018c03d07be 0x1dcc3b4837500fe 0xe34009800302c6) (w 0x4e020839102f2 0x9143e4865903fd 0x1600281408083 0xc2096c24d04c1)) (q (w 0x4a018c3750006 0x19cc0db4013813a 0xdd41ef80310812 0x4e0098ae48063) (w 0x3ac0c28b990725 0x15c07e417987c2 0x3c4039823300af 0x16c1c941b184ce)))) (q (q (q (w 0x3c45d681b100fa 0x6141c9405b84ce 0x7d203ec0eb05ce 0x2e12009c04b0026) (w 0x131c0b441ab8356 0x4e009802882d3 0x6c63ac86b10175 0x10920dbc4cf10d9)) (q (w 0x70a0e8cab303a2 0x1ac430f899b0ffe 0x91451282611126 0x55600881548387) (w 0x24ea08ac0110229 0x4401341d38022 0x5460088150804f 0x4da0f8c01104a5))) (q (q (w 0x4408041378022 0x4be008812e8203 0x5d20fac0110755 0x4400e41758022) (w 0x51e0088146803b 0x6ba0fbc01103ed 0x4410041af8022 0x37600880dc83ff)) (q (w 0x8e209ac0110269 0xc345e140118022 0x1ae04e806a8403 0x1ac102c3750ef5) (w 0xa402582a70052 0x1314107890a80d7 0xfbc11e885704c2 0x190431086470b1e))))) (q (q (q (q (w 0x228402786750cde 0x160c29e80190e8a 0xc74001876d08d2 0x57c132404f8ee6) (w 0x219c02e851513da 0x1d1410e8b6d0f9e 0x1a0c10b81d10032 0x19ac33486210f9a)) (q (w 0xc3b688a10cea 0xc7404e876f0eaa 0x1dcc027805d8eee 0xa40098ae5013a) (w 0xa41ba877b00d6 0x57e001849880d7 0x28443bc81730e89 0x1d34122816882e7))) (q (q (w 0x5cc24184890f52 0xa40af831d08d2 0xb62bc809d005a 0x4c572809d009d) (w 0x172016c02d0052 0xb40148013013a 0x11a42358794805b 0xb60168578809f)) (q (w 0x2b9202ec53d03f9 0x57e001878b0632 0x274572862b0da9 0x10430b873f0ef6) (w 0x34c1538003009e 0xb402e815f0032 0x42020c02900d6 0x1dec0a786ad01b2)))) (q (q (q (w 0xa400185790082 0x34a008c02d00d6 0xc24c82a700fe 0xa4008838d0032) (w 0x3ac0c540118af2 0x1dec0188ae50576 0xb403580290022 0x6603f84988023)) (q (w 0x1de2016c04b0051 0x27404c876f0386 0x2a12018ca11037e 0xc41078aa9043a) (w 0x22020c6af0ef6 0x4245ba84d30246 0x1dac2338099011e 0xc404e81bf126a))) (q (q (w 0x284400180350932 0x732004c2a70082 0xa40098009040a 0x1552004c02d0022) (w 0x82c107830b0bee 0x6fc20e81570046 0x6fc24c89350202 0xc60e380031422)) (q (w 0x24c00780b3178d 0x144c16c83bf0696 0x740a681b30966 0x14f407288050202) (w 0xc13c81c707ee 0x18643e682f2801f 0x24e45348893003e 0x87404a808f0212)))))))) (q (q (q (q (q (q (q (w 0x24d43b787770132 0x55c080401d837e 0x1264508809d003a 0x240018031001e) (w 0x4c0148011005a 0x71c4f4877a801f 0xa40088009001e 0x1b41e384fe8013)) (q (w 0x16c36c400f8526 0x463d5819d034e 0x4e52087b313bd 0x7602380691201) (w 0x1200fc10300d1 0x211c5264005822e 0x265421a40319282 0x7bc08584af0262))) (q (q (w 0x5bc1204035822e 0x12e07b87528083 0x7d2027c469019d 0x1bcc1e08669165e) (w 0xa4c2ab853911ea 0x291c3f9812708d2 0x5240c487770006 0x1da405680090052)) (q (w 0x2401481490312 0x5240c4877280b7 0x16e014805b0012 0xf40fa819b043d) (w 0x11a40678049024e 0x2fc1dc877301c2 0xe34572800307ee 0xa40a4818900b6)))) (q (q (q (w 0x216405c403d8012 0x196c33a8099011e 0x2d142c2405b835a 0x2b449a89b3058a) (w 0x73c2f1405d837e 0x264047859f001e 0x2b449a81e90ad2 0xcc007c21d037e)) (q (w 0x1e743d0803d124e 0x243c180290006 0x249c036805d0ec2 0x1e743d08761007a) (w 0x243c180290006 0x2b407c40338f1e 0x1da4007805a80bb 0xa4c04e876f0eaa))) (q (q (w 0x41401480030932 0xcc004803d005a 0xce0048104801f 0x20f446f81df0c2d) (w 0x1de404c808f0212 0x1dbc10e80191756 0x1db414984690eaa 0xb400780290006)) (q (w 0x15e404e8033007a 0x1b345308768801f 0x294430288c10cf2 0x28ea00cc033005a) (w 0x1de201ec9e30a56 0x3c0e3800902ca 0x6a200cc0290032 0x290407a84d70246))))) (q (q (q (q (w 0x16f42fa868904ba 0x2bb405086030c2e 0x24d414980ad1272 0x2544c5405b837e) (w 0x3c00480490056 0x17d4044825c8013 0x74a015c0a10c2e 0x55c015823d07ce)) (q (w 0xb8c08485ed00b6 0x13d449a8099011e 0x1dbc10e80ad037e 0x1743bc85390526) (w 0x3c004838d0eda 0xa40018a11005a 0x2604e80330032 0x5e2007c8a714f9))) (q (q (w 0x45c10340198dfa 0xae19682128053 0xb61d2839702d9 0xa7c00640338d9a) (w 0x16e004810c801b 0x24057405d82aa 0x1b6004814280d7 0x2407181170079)) (q (w 0x1fe04f8752807b 0x11c48081b504d9 0x43c09940478012 0x1d5c0b840898012) (w 0x12ac0878054811f 0x1dd41c8839d0f5a 0x156004811701c6 0x243e688cf0495)))) (q (q (q (w 0x7ac18d83f88127 0x21c44998b43114e 0x18642ff866b0d8a 0x1c0438183cb0126) (w 0x91410782150442 0x242a680e311c6 0x45c3d1877500fe 0x25600487ab00aa)) (q (w 0x26600480e9028d 0x26407480010205 0xc2c1e08a950db2 0x1543ba893307f6) (w 0x2404a87af0f56 0x149427185968133 0x9ec09e815103e2 0x152c28b84ad06a2))) (q (q (w 0x83c04980230496 0x282c4ae869304aa 0x18842e387fb0f9a 0x107404c86750cd6) (w 0x1eac02a811701c6 0x2404a87af0eea 0x43c1248a3a8047 0x3dc3a980230f5a)) (q (w 0x243d580e3022e 0x2e8c3ba40239422 0x1eb2011c02300ab 0x1dd41c8839d0112) (w 0x25600482488113 0x5441c984ed1289 0x242ab86fd03e2 0xfcc04a8873044a)))))) (q (q (q (q (q (w 0x6243d68785021e 0x25600480e30eea 0x20c204cc0090271 0x1ebc1228b410456) (w 0x1d4c3ba81890f0a 0x27600487ad021e 0x28c422780dd1289 0x2543ec87a504a2)) (q (w 0x14bc29a809d07e6 0x19d446080af0a52 0x43c08d80891142 0x1eb41fb802306f6) (w 0x38c3ba81890f0a 0x27c3ba8ba30012 0x35c03f40898012 0x22400487750f46))) (q (q (w 0x782011c06d0046 0x2404c80af0bfe 0x22627083f480ff 0x17043ff8a01011d) (w 0x522047c61b0c3e 0x2411440958312 0x27e0048106813b 0x43a057c0090195)) (q (w 0x2408940b38012 0x2fe00481148173 0x9a065c0090235 0x2430840278012) (w 0x34e004813a819f 0x57206cc00902a1 0x240b040e18012 0x6004800081cb)))) (q (q (q (w 0x36a07ac009025d 0x240ba40db8012 0x416004811081f3 0x31a071c00901c5) (w 0x2411b40c78012 0x426004822a820f 0x6e2085c009035d 0x24106410d8012)) (q (w 0x4460048208821f 0x23206ec00901b9 0x2403b408d8012 0x44e004812a80ef) (w 0x1e42004c009027d 0x46e011811580da 0xf440083270221 0xc9c07c41118eee))) (q (q (w 0x38c01e80290186 0x46c35787ad022e 0x1b143e689928053 0x6ec12f816d0352) (w 0x179415e85ed02fa 0x91426984d10bbe 0x86c347403d8a9a 0xd0c061c4a50106)) (q (w 0x2f43e682150d52 0x1e8c122841d01a2 0xa445e840bd8eea 0x2124054851d089a) (w 0x1a1c4c980bd03ce 0x1b1436388c10f9a 0xe5c01e880b0d9a 0x15340118a11074a))))) (q (q (q (q (w 0x9143ba80c90f46 0x46c35783530052 0x1f3442a8092807b 0x77452040938a9a) (w 0x190c39c83250d6a 0x43c2d3826f0926 0x9ec141827d04d6 0x110402382b70572)) (q (w 0x47c092843d0886 0x1dd43d180231422 0x6f44b2806a808f 0x202c26880471092) (w 0x1cac31485bf0a9a 0x46c35780930bfe 0x91407181170052 0xa401e80930d8a))) (q (q (w 0x24a01ec0e3022e 0x185c30c87dd005a 0x9140118a11007a 0x45c01487a30eea) (w 0x46c357835301c6 0xf610186e8805b 0x46c3578775005a 0x30c0fd40298052)) (q (w 0x70410a86a903c6 0xf7c01c807c805b 0x5bc0128034808f 0x42c50a81b30082) (w 0xf7c08b80e30202 0x1abc21b80290f5e 0x16c01740298236 0x3044fc8155095a)))) (q (q (q (w 0x106407286a50a86 0x1abc01480e30f3e 0x8b408840298236 0x2b3201ac38b032e) (w 0x23040ea8993005a 0x195409186170d6a 0x236c050865b0ca6 0x153412282931572)) (q (w 0xf3404b833d015a 0x4a4002402d961e 0xa2c0fb8155004a 0x27e408684ad01b6) (w 0xb43cf841901ca 0x1dd43d18785007a 0x284420e80e300da 0x1608d8029006a))) (q (q (w 0x41a016ca1501b1 0x290436c81b50302 0x1ba455c865b0b8e 0xcf408980970f3e) (w 0x1dd43c287af015a 0x46c014800500da 0x3dc0368752800b 0x5ec0354005800a)) (q (w 0xa605983b9096e 0x1401ac06d0f55 0x10602981ec800b 0x24541e881250595) (w 0x18e4008849305d2 0x1bf401480cb157e 0xd4c27a86e90166 0x152c41384c701c6))))))) (q (q (q (q (q (q (w 0x9142cc85530a2a 0x7143d680f70ea6 0x8c00287750f3e 0x25c08d806d1422) (w 0x24da014c06d0eea 0x3f4119805380c6 0x32c479810904ce 0x3dc1dc80b30dfa)) (q (w 0x1ba202dc0ed07c2 0x112c36c805b0306 0x188446086870e7e 0x91401486cd0d8e) (w 0x28443d680f70ea6 0x1e7c26387a30b06 0x46c0368005038a 0x173c0418a4c8053))) (q (q (w 0xaf40e082150686 0x1054219405b9042 0xa444f681590566 0x1b1c3438853061e) (w 0x2aa03ec6c90c8e 0x2f6c03e805b072e 0x1fec3e686470392 0x1b2409186211182)) (q (w 0x5ac06486cd0d8a 0x2844122803d0b32 0x142a684c70f46 0x714014804b0eea) (w 0x1b407180050f3e 0x554057806a8053 0x4a402e802e80d7 0x10dc22c845b053e)))) (q (q (q (w 0x4a4035402f8a86 0x63c0a0405d81a6 0x894017805d147a 0x942a1806d0f5a) (w 0x38c21782e10516 0x41400284f50b06 0x96014841908e2 0x212403f88c10065)) (q (w 0x1dd43d18753048a 0x38451e81bd023e 0x15942608a550296 0x10bc08282e1004a) (w 0x10642a1847101ee 0x2844071806d0052 0x160c00284f50046 0x2542b0402586a6))) (q (q (w 0xca415d40298716 0xf04208840d0db2 0xf4587883501d6 0xe2c0568379048a) (w 0xbe3c287750ac2 0x9408d80050096 0x146407f402580da 0x18643e487cd03c6)) (q (w 0x69c13184550c2e 0x6ac06c40338ad2 0x99c03c8059014e 0x16dc030405981d6) (w 0x294c3588291030e 0x191c04d81f900e2 0x186c30e88530b72 0x240436c832104c6))))) (q (q (q (q (w 0xf7c05180a900b2 0x13d406580390022 0x36403a86dc80bb 0x1e402c80a7128e) (w 0x3ac06583df04ce 0x17401940598072 0x7143cf80590db2 0x2f7449c40338f46)) (q (w 0x20ec2e48221052e 0xcc11e803f0146 0x16448086d90642 0x32c07580390022) (w 0x1e8c27a81c50f3e 0x2e9417082468023 0x1064238842f0862 0x38c0028a110022))) (q (q (w 0x241c587850eea 0x8c01287910f5e 0x622019c0550096 0x188414986ef01ce) (w 0xcf455c865b1182 0x63406c403f815a 0x1e41198393014e 0x10c05b803b0c7e)) (q (w 0x99c525803f047a 0x3ac31681f90002 0xa4c55c865707ce 0xd4c50881c50f3e) (w 0x605687a3067a 0xbc414a82870131 0x79445881930bfe 0x1dc00a81bd023e)))) (q (q (q (w 0xa2c26080070036 0x11c4217843105c2 0x25c37480010832 0x38c00284f51422) (w 0x1e441168189067a 0xd4c1bc87af0f46 0x8c0128775015a 0x3bc3a940018066)) (q (w 0x1e443d783790002 0x13d4011803306a6 0x60368025000a 0x3f405a805300c9) (w 0x2cc1dc807911e6 0xf8406582670dfa 0x314034400581da 0x2d4031805101be))) (q (q (w 0x27340b6400781d2 0x2bca00ac7fb162e 0x21ec1fd866b0a2e 0x98c03780ba8037) (w 0x1f5430b85bd07fa 0x98a011c24511de 0x23043ee85b3001e 0x24405484670c42)) (q (w 0x1e0433a86690136 0x91418f89df0026 0x7c36c400f8502 0x1bf400e800f0027) (w 0x3e00087990196 0x5145eb811d0985 0x16f404e87bd0fba 0x2574253815b0b7e)))))) (q (q (q (q (q (w 0x1a4434c826304c2 0x266404789890c26 0xe6c3d6800f0796 0x9143cc87a3073a) (w 0x3e00087ab0192 0x20844ae892d1291 0x15340408967057a 0x23c130826302b6)) (q (w 0x8bc0ca401f848a 0x19d406784671182 0xc7c54a819f0d56 0x26c048801302b6) (w 0x7c3d686fd003a 0x32c047826304c2 0x1eac007801b0796 0x91438187a31422))) (q (q (w 0x43cc82810192 0xff43f8885a801f 0x2e447982308037 0x15c039401f8166) (w 0xf0400f8981002e 0x33c08180e90036 0x6740d281a10db2 0x32c13182611226)) (q (w 0xc743d6807b011e 0x3241bd800f01f6 0x9143cc87a31422 0x1dd45d180010f22) (w 0x3e07b87850ea6 0x5200bc49702a5 0x1b4007401b8fba 0x9a417785f2801f)))) (q (q (q (w 0x16b41fe81a915aa 0x8c0ad817f0faa 0x123c584824503b6 0x28441e487a30ea6) (w 0x3dc036800f015a 0x123c27d8b08803f 0x7c00783c9015a 0x3dc0368753048a)) (q (w 0x1b43cc400f822a 0xee400c401f8002 0x15ac420811c8033 0x10400380fc8047) (w 0x1b400c8054800f 0x660cb800f0716 0x2d3c0b68311140d 0x3c1fb8397074a))) (q (q (w 0x21c2012c2451422 0x186410a85e7114e 0x27c0c885ff0d8a 0x175401288e30442) (w 0x240404d8bdd0d62 0xa043d18a110db2 0x1a012c0a90eea 0x16f2003c0cb07c2)) (q (w 0x9452085bf0036 0xfdc3ba80070db2 0x9143d18a11001e 0x6c01e87748037) (w 0x5200dc019003e 0xfdc2ff88c10d9a 0x12a00aca11001e 0x6e00780370036))))) (q (q (q (q (w 0x21c44c281b10099 0x9631085c712ce 0x5b4019c49f1641 0x193c35f86cd12fe) (w 0x54395809b004a 0xa0400386d9048a 0xfdc3ba80f70ea6 0x7c00c854d001e)) (q (w 0x59a003c7630f46 0xa8c09683a90732 0xfdc111824511c6 0x1d8c3d1854d001e) (w 0x3dc3a980158dd2 0x118c51c8019000e 0xd40cb800f0036 0x660008048800f))) (q (q (w 0x2840f386f71015 0x202a00dc7c90fba 0x1f7405081e70886 0x6ec0d440258f92) (w 0x2ebc2f2825f0be2 0x191433b865f12c6 0x75c01286170d6a 0x914056801f082e)) (q (w 0xf341e7833d0a9a 0x76201ac007161e 0xf341e7880b0116 0x1ad40198617161e) (w 0xd43cf81a30036 0x2b412287a30ec6 0x153407b87530eea 0x1c1a980190f5a)))) (q (q (q (w 0x2e5a01bc01f001e 0x23040f3805b0242 0xaf401b86cd0d8a 0x6c35a865f0066) (w 0xf3401a879f0346 0x1dd404b8b0f079e 0x91405687630f46 0x643d6801f0a9a)) (q (w 0x1d4c007800706a6 0x10ec46d403581ee 0x23040584037887a 0x2d0c4f086cd159a) (w 0x1ad432f8033006e 0x9140568417004a 0x2c3c19e801f0a9a 0xcc0b84025800e))) (q (q (w 0x1e7c00d86b50b7a 0x2c3c1e783cd004a 0x153401a84630eea 0x2b412280190f5a) (w 0x7c00780f70ea6 0x1d8c3d1800706a6 0x641c6400780da 0x1b400387aa8037)) (q (w 0xaac3de8490800f 0x96c57a81690d8a 0x1b640028054803f 0x1c12c85830e7e) (w 0x1ba2012c00f0716 0x24ac04b86d9000a 0x186c42987750502 0x1c12c8583004a))))))))) (q (q (q (q (q (w 0x4007838b0f32 0x43cc800708d6 0x3f419780cc800b 0x114065800b081e) (w 0x3cc3cf839107c2 0x1cfc36c80f10332 0x1e6424a87a309ea 0x3c3ba8245000e)) (q (w 0x1aa40db400b8002 0x1f3440588bb1452 0x153430b86190fba 0x1dd40058007092a) (w 0x1e643d18245002a 0x1b40008a11000a 0x3c00c8786800b 0x143c2400b800a))) (q (q (w 0x1dfc232801e802b 0x153424a80150006 0x143be80070016 0x1b40258001048a) (w 0x143f48006800b 0xd4c017800e8017 0x3a00ac007000a 0x3e00283530036)) (q (w 0xc003804f0f29 0x20da00cc001000a 0x2ebc11384cf08d6 0x7cc1228007042a) (w 0x2c3c1e683cf0016 0x704113401b800a 0xf3400d8ab50062 0x249458781cb079e)))) (q (q (q (w 0x6400581f30eda 0x1c0028353015a 0x3c508854d0006 0xe036804b002a) (w 0x1f0a002c0010f31 0xc18e88a11402 0x5c3a182bc800f 0x171c3fd87bd12ba)) (q (w 0xa0400386750cd6 0x27b43178200800f 0xa042338417000e 0x1e440048ba28017) (w 0x1dd401387ab0016 0x1e8c0028a110f0a 0x29ac00187ad0f5e 0xc7c009400b8f5a))) (q (q (w 0x84065801d0d56 0x1dd41bd8281073a 0x1e143d784370f56 0x2c1fb800508ce) (w 0x35c3ba400f8006 0x1543d1800b001e 0x152c2498022801f 0xe44270808903fe)) (q (w 0x11c0158393029a 0x1401c8185005a 0x443d583df0a82 0x1dd421b87850016) (w 0x3c3c887af1422 0x1dd2005c0550006 0x1400580ad010e 0x2e03380f4800b))))) (q (q (q (q (w 0xdac3ec843f0019 0x2a8c0bb80dd096a 0x3640fb808d00be 0x95c11d80c7017e) (w 0x4641bd83f3026e 0x143cf853f09b6 0x2e8c00187af0f0a 0x2e3a006c00502c6)) (q (w 0xba406c8393010a 0x2cc00380a50dfa 0x284428287ad0aae 0x1e7c3d787990f46) (w 0x58c00687ab0f0a 0x1e0018001000a 0x1eb431180590db1 0x58c00387910012))) (q (q (w 0x1e1400287af0f32 0xc000800d0f56 0x145d18162800f 0x35415e4007800e) (w 0xf1c1ce80811186 0x2b4504839d12de 0x58c1a98029067a 0x28443d18799000e)) (q (w 0x1e7a004c001000a 0x1e443d78005026a 0x1b62004c0030012 0xab431183910016) (w 0xd4c014879f0f5e 0x58c04b86e9067a 0x1eac0038799000a 0x1b400180010012)))) (w 0x6d0096 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h106 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1482 85),Z2462,Z3575⟩,⟨(R u10 (R u1 Z411 1) 10),(R u36 Z1726 36),(R Z2696 u100 100),Z3783⟩,⟨Z883,(R u101 Z1996 101),(R Z2880 u64 64),Z4004⟩,⟨(R u21 Z1140 21),Z2299,(R (R Z3210 u122 122) u128 128),Z4128⟩⟩,⟨⟨(R u65 Z62 65),Z1515,Z2560,Z3619⟩,⟨(R u10 Z484 10),Z1809,Z2771,Z3828⟩,⟨(R u27 Z953 27),(R u36 Z2030 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4031 u20 20) u60 60)⟩,⟨Z1191,Z2343,Z3322,Z4154⟩⟩,⟨⟨(R u65 Z129 65),Z1557,Z2607,Z3675⟩,⟨(R u79 Z645 79),(R u101 Z1891 101),Z2803,Z3880⟩,⟨Z1038,(R u57 Z2074 57),(R u121 Z3037 121),Z4049⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2382,Z3434,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2645,Z3749⟩,⟨(R u79 Z773 79),(R u101 Z1937 101),Z2840,(R Z3950 u106 106)⟩,⟨(R u21 Z1081 21),Z2198,(R u121 Z3150 121),Z4095⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u79 Z2415 79),Z3519,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1490 85),(R Z2482 u128 128),Z3589⟩,⟨(R u65 Z450 65),Z1757,(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨(R Z906 u20 20),Z2009,(R Z2885 u64 64),(R Z4017 u20 20)⟩,⟨(R u85 Z1156 85),(R u101 Z2317 101),(R (R Z3234 u59 59) u64 64),Z4132⟩⟩,⟨⟨(R u65 Z68 65),Z1525,(R Z2566 u58 58),Z3653⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1814 u100 100),Z2778,Z3833⟩,⟨Z969,Z2046,(R u121 Z2938 121),Z4036⟩,⟨(R Z1205 u20 20),Z2349,Z3328,Z4160⟩⟩,⟨⟨(R u12 Z146 12),(R u27 Z1566 27),(R Z2618 u59 59),Z3710⟩,⟨Z671,Z1905,Z2812,Z3884⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R (R Z3099 u122 122) u128 128),Z4070⟩,⟨(R u121 Z1280 121),Z2388,Z3441,(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1656 u128 128),(R u36 Z2653 36),Z3758⟩,⟨(R u79 Z805 79),Z1958,Z2850,(R Z3958 u60 60)⟩,⟨(R u85 Z1104 85),Z2217,Z3178,(R Z4115 u106 106)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2420,Z3525,(R (R u27 Z1367 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1501,(R Z2486 u128 128),Z3602⟩,⟨(R u12 (R u10 Z463 10) 12),(R u36 Z1771 36),(R u101 (R u85 Z2746 85) 101),Z3816⟩,⟨Z925,(R u36 Z2018 36),(R Z2910 u128 128),(R (R Z4023 u20 20) u106 106)⟩,⟨(R u85 Z1166 85),Z2329,(R Z3260 u128 128),(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),Z1542,(R Z2591 u122 122),Z3660⟩,⟨(R u27 Z532 27),(R u36 Z1831 36),Z2793,Z3866⟩,⟨(R Z988 u91 91),Z2053,(R u121 Z2942 121),Z4041⟩,⟨Z1218,Z2359,Z3339,Z1218⟩⟩,⟨⟨Z173,(R u79 Z1589 79),Z2630,Z3716⟩,⟨Z721,(R u37 Z1911 37),Z2823,Z3901⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57),Z4075⟩,⟨(R u10 Z1305 10),(R Z2404 u15 15),Z3488,(R u10 Z1305 10)⟩⟩,⟨⟨(R Z378 u16 16),(R u37 (R u1 Z1678 1) 37),Z2677,Z3762⟩,⟨Z818,(R u37 Z1969 37),Z2856,Z3984⟩,⟨(R u85 Z1109 85),Z2221,(R Z3183 u58 58),(R Z4119 u106 106)⟩,⟨(R u92 Z1438 92),(R u79 Z2426 79),Z3550,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1511,(R u121 Z2516 121),Z3615⟩,⟨(R u12 (R u10 Z473 10) 12),Z1782,Z2766,Z3824⟩,⟨Z930,Z2025,(R u57 Z2925 57),(R Z4027 u20 20)⟩,⟨(R u85 Z1171 85),Z2339,Z3317,(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),Z1546,Z2598,Z3666⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R u36 Z1843 36) u44 44),Z2797,Z3875⟩,⟨(R u92 Z1026 92),(R Z2060 u100 100),(R u121 Z3026 121),Z4045⟩,⟨Z1224,Z2371,Z3395,Z1224⟩⟩,⟨⟨Z287,Z1606,Z2641,Z3722⟩,⟨(R u79 Z756 79),(R u101 Z1933 101),Z2830,(R Z3915 u60 60)⟩,⟨(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),(R u121 Z3137 121),Z4084⟩,⟨(R (R Z1339 u74 74) u122 122),Z2411,Z3501,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z403,(R u101 (R u65 Z1704 65) 101),Z2684,Z3776⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),Z2866,(R Z3995 u106 106)⟩,⟨Z1129,(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R Z3205 u122 122) u128 128),(R Z4123 u106 106)⟩,⟨(R u21 Z1452 21),(R (R Z2456 u44 44) u64 64),Z3568,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1484 85),Z2466,Z3577⟩,⟨(R u1 Z417 1),(R u36 Z1727 36),(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨Z901,(R u101 Z1997 101),(R Z2881 u64 64),Z4008⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z3211,Z4129⟩⟩,⟨⟨(R u65 Z64 65),Z1516,(R Z2562 u58 58),Z3620⟩,⟨Z512,Z1810,Z2773,Z3829⟩,⟨(R u27 Z954 27),Z2031,(R u121 Z2935 121),(R Z4032 u20 20)⟩,⟨Z1196,Z2345,Z3323,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1558 27),Z2613,Z3696⟩,⟨(R u79 Z647 79),(R u101 Z1895 101),Z2804,Z3881⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R u121 Z3039 121),Z4066⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2383,Z3436,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2647,Z3752⟩,⟨(R u79 Z774 79),(R u101 Z1938 101),Z2841,Z3951⟩,⟨(R u21 Z1083 21),Z2201,Z3155,(R Z4097 u60 60)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2416,Z3521,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1493 85),Z2483,Z3591⟩,⟨(R Z455 u74 74),(R (R Z1760 u100 100) u106 106),(R u101 (R u85 Z2736 85) 101),Z3791⟩,⟨Z922,Z2011,(R Z2906 u128 128),(R Z4019 u20 20)⟩,⟨(R u85 Z1157 85),(R u101 Z2320 101),(R (R Z3236 u59 59) u64 64),Z4134⟩⟩,⟨⟨(R u65 Z71 65),Z1532,(R Z2567 u58 58),Z3654⟩,⟨(R u12 Z521 12),(R u36 Z1819 36),Z2790,Z3835⟩,⟨Z972,Z2047,(R u121 Z2939 121),Z4037⟩,⟨Z1214,Z2353,Z3331,(R Z4162 u60 60)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u27 Z1571 27),(R Z2619 u59 59),Z3712⟩,⟨(R Z718 u74 74),(R u37 Z1907 37),Z2813,Z3885⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3105,Z4071⟩,⟨(R Z1282 u91 91),Z2390,Z3445,(R Z1282 u91 91)⟩⟩,⟨⟨(R u79 Z343 79),(R u37 (R u1 Z1666 1) 37),(R u36 Z2659 36),Z3759⟩,⟨(R u79 Z807 79),(R u37 Z1959 37),Z2851,(R Z3981 u20 20)⟩,⟨(R u85 Z1106 85),Z2218,(R (R Z3179 u58 58) u64 64),(R Z4116 u106 106)⟩,⟨(R u92 Z1431 92),(R u79 Z2421 79),Z3545,(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1503,(R Z2487 u128 128),Z3603⟩,⟨(R u12 (R u10 Z470 10) 12),(R u36 Z1773 36),Z2753,Z3817⟩,⟨Z926,Z2019,(R Z2911 u128 128),(R Z4024 u20 20)⟩,⟨(R u85 Z1167 85),Z2330,(R Z3261 u128 128),Z4140⟩⟩,⟨⟨(R u1 Z102 1),Z1543,(R Z2592 u122 122),Z3661⟩,⟨(R u79 Z551 79),(R (R u36 Z1839 36) u44 44),Z2794,Z3868⟩,⟨(R u92 Z1017 92),Z2057,(R u121 Z2943 121),Z4042⟩,⟨Z1220,Z2365,Z3341,Z1220⟩⟩,⟨⟨Z179,(R u79 Z1595 79),Z2633,Z3718⟩,⟨(R Z722 u74 74),(R u37 Z1913 37),Z2824,Z3903⟩,⟨(R u85 Z1068 85),Z2170,(R u57 Z3117 57),(R Z4076 u60 60)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2406 u15 15),Z3491,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z400,(R u101 (R u65 Z1692 65) 101),Z2678,Z3763⟩,⟨Z819,(R u37 Z1970 37),Z2858,Z3988⟩,⟨(R u85 Z1111 85),Z2222,(R (R Z3184 u58 58) u64 64),(R Z4120 u106 106)⟩,⟨(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u79 Z2427 79),Z3551,(R u92 (R (R Z1441 u76 76) u91 91) 92)⟩⟩⟩,⟨⟨⟨Z35,Z1512,Z2537,Z3616⟩,⟨(R u12 (R u10 Z474 10) 12),Z1785,Z2767,Z3825⟩,⟨Z931,Z2026,(R u57 Z2926 57),(R Z4028 u20 20)⟩,⟨Z1180,Z2340,Z3318,Z4148⟩⟩,⟨⟨(R u65 Z125 65),Z1548,Z2600,Z3668⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R u36 Z1844 36) u44 44),Z2798,Z3876⟩,⟨(R u92 Z1029 92),Z2064,(R u121 Z3027 121),Z4046⟩,⟨Z1227,Z2375,Z3417,Z1227⟩⟩,⟨⟨Z288,Z1608,Z2642,Z3724⟩,⟨(R u79 Z761 79),(R u101 Z1934 101),Z2837,(R Z3943 u20 20)⟩,⟨(R u21 Z1078 21),(R (R Z2194 u44 44) u59 59),(R u121 Z3138 121),Z4086⟩,⟨(R u27 Z1352 27),(R u79 Z2412 79),Z3505,(R u27 Z1352 27)⟩⟩,⟨⟨Z404,Z1712,Z2686,Z3778⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1987 101),Z2869,(R Z3996 u106 106)⟩,⟨(R u21 Z1130 21),(R (R (R Z2275 u76 76) u100 100) u106 106),(R (R Z3206 u122 122) u128 128),Z4124⟩,⟨Z1470,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3570,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1487 85),Z2472,Z3578⟩,⟨(R u65 Z446 65),(R u36 Z1728 36),(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨Z903,(R u101 Z1998 101),(R Z2883 u64 64),(R Z4011 u60 60)⟩,⟨(R u21 Z1144 21),(R u101 Z2310 101),(R (R Z3232 u59 59) u64 64),(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1518,(R Z2563 u58 58),Z3651⟩,⟨(R u27 (R u12 Z515 12) 27),Z1811,Z2776,Z3830⟩,⟨(R u27 Z956 27),Z2035,(R u121 Z2936 121),(R Z4033 u20 20)⟩,⟨Z1197,Z2346,Z3325,(R Z4157 u60 60)⟩⟩,⟨⟨Z139,(R u27 Z1560 27),(R Z2615 u59 59),Z3707⟩,⟨(R u79 Z648 79),(R u101 Z1896 101),Z2806,Z3882⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),(R u92 Z3088 92),(R Z4068 u106 106)⟩,⟨(R u121 Z1268 121),Z2385,Z3437,(R u121 Z1268 121)⟩⟩,⟨⟨Z333,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2648,Z3756⟩,⟨(R u79 Z775 79),(R u101 Z1939 101),Z2842,Z3952⟩,⟨(R u21 Z1085 21),Z2205,Z3158,(R Z4098 u60 60)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u79 Z2417 79),Z3522,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1496,(R Z2484 u128 128),Z3593⟩,⟨(R u12 (R u10 Z460 10) 12),Z1765,(R u101 (R u85 Z2742 85) 101),Z3792⟩,⟨Z923,(R u36 Z2016 36),(R Z2907 u128 128),(R Z4020 u20 20)⟩,⟨(R u85 Z1158 85),(R u101 Z2322 101),(R Z3258 u128 128),Z4136⟩⟩,⟨⟨Z88,Z1533,(R Z2588 u122 122),Z3656⟩,⟨(R u27 (R u12 Z522 12) 27),(R u36 Z1825 36),Z2791,Z3854⟩,⟨Z981,Z2051,(R u121 Z2940 121),(R Z4039 u106 106)⟩,⟨Z1215,Z2354,Z3333,(R Z4165 u60 60)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1583,(R Z2620 u59 59),Z3713⟩,⟨(R Z719 u74 74),(R u37 Z1908 37),Z2814,Z3886⟩,⟨(R u85 Z1062 85),(R Z2112 u106 106),(R u57 Z3106 57),Z4073⟩,⟨Z1288,Z2394,Z3447,Z1288⟩⟩,⟨⟨Z353,(R u37 (R u1 Z1672 1) 37),Z2674,Z3760⟩,⟨(R u79 Z812 79),(R u37 Z1960 37),Z2852,(R Z3982 u20 20)⟩,⟨(R u85 Z1107 85),Z2219,(R (R Z3180 u58 58) u64 64),(R Z4117 u106 106)⟩,⟨(R u92 Z1433 92),(R u79 Z2424 79),Z3546,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1504,Z2488,Z3613⟩,⟨(R u12 (R u10 Z471 10) 12),(R u36 Z1774 36),Z2764,Z3820⟩,⟨Z927,(R u36 Z2022 36),(R u57 Z2923 57),(R Z4025 u20 20)⟩,⟨(R u85 Z1168 85),Z2332,(R Z3262 u128 128),Z4141⟩⟩,⟨⟨(R u1 Z104 1),Z1544,(R Z2593 u122 122),Z3663⟩,⟨(R u79 Z556 79),(R (R u36 Z1840 36) u44 44),Z2795,Z3873⟩,⟨(R u92 Z1020 92),(R Z2058 u100 100),(R u121 Z2944 121),Z4043⟩,⟨Z1221,Z2369,Z3378,Z1221⟩⟩,⟨⟨(R Z268 u5 5),(R u79 Z1599 79),Z2636,Z3719⟩,⟨(R Z723 u74 74),Z1931,Z2826,(R Z3907 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2181,(R u57 Z3118 57),(R Z4081 u106 106)⟩,⟨(R u92 Z1316 92),(R Z2408 u15 15),Z3495,(R u92 Z1316 92)⟩⟩,⟨⟨Z401,(R u101 (R u65 Z1698 65) 101),Z2680,Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1972 37),Z2859,Z3989⟩,⟨(R u85 Z1112 85),Z2255,Z3192,(R (R Z4121 u60 60) u106 106)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),(R u79 Z2428 79),Z3563,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1513,Z2541,Z3617⟩,⟨(R u12 (R u10 Z475 10) 12),Z1791,Z2768,Z3826⟩,⟨Z932,(R u36 Z2028 36),(R u57 Z2927 57),(R Z4029 u20 20)⟩,⟨Z1182,Z2341,Z3319,Z4150⟩⟩,⟨⟨(R u65 Z126 65),Z1553,Z2601,Z3670⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 (R Z1888 u5 5) 37),Z2799,Z3878⟩,⟨(R u92 Z1033 92),(R u57 Z2067 57),(R u121 Z3028 121),(R Z4047 u60 60)⟩,⟨Z1235,(R Z2376 u106 106),Z3432,Z1235⟩⟩,⟨⟨Z289,(R (R Z1627 u16 16) u28 28),Z2643,Z3735⟩,⟨(R u79 Z762 79),(R u101 Z1935 101),Z2838,Z3944⟩,⟨(R u21 Z1079 21),(R (R Z2195 u44 44) u59 59),(R u121 Z3143 121),Z4090⟩,⟨(R u27 Z1355 27),Z2413,Z3506,(R u27 Z1355 27)⟩⟩,⟨⟨Z405,(R u36 Z1723 36),Z2688,Z3780⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1988 101),Z2872,Z3998⟩,⟨(R u21 Z1131 21),Z2276,(R (R Z3207 u122 122) u128 128),Z4125⟩,⟨(R u85 Z1475 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3572,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1488 85),Z2479,Z3579⟩,⟨(R u65 Z449 65),Z1729,(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨(R Z904 u20 20),(R u101 Z2000 101),(R Z2884 u64 64),(R Z4012 u60 60)⟩,⟨(R u21 Z1145 21),(R u101 Z2311 101),(R (R Z3233 u59 59) u64 64),Z4131⟩⟩,⟨⟨(R u65 Z67 65),Z1521,(R Z2565 u58 58),Z3652⟩,⟨(R u12 Z516 12),(R Z1813 u100 100),Z2777,Z3832⟩,⟨(R Z959 u20 20),Z2045,(R u121 Z2937 121),Z4035⟩,⟨Z1202,Z2348,Z3327,Z4158⟩⟩,⟨⟨Z141,Z1562,(R Z2616 u59 59),Z3708⟩,⟨Z651,(R u101 (R Z1904 u69 69) 101),Z2811,Z3883⟩,⟨(R u21 Z1052 21),(R u121 Z2102 121),(R u92 Z3098 92),Z4069⟩,⟨(R u121 Z1271 121),Z2387,Z3439,(R u121 Z1271 121)⟩⟩,⟨⟨(R u79 Z334 79),(R u92 Z1638 92),(R u36 Z2650 36),Z3757⟩,⟨(R u79 Z776 79),(R u101 Z1941 101),Z2849,Z3955⟩,⟨(R u85 Z1103 85),Z2211,Z3166,(R Z4114 u106 106)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R u79 Z2418 79),Z3524,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,(R Z2485 u128 128),Z3598⟩,⟨(R u12 (R u10 Z462 10) 12),(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨Z924,(R u36 Z2017 36),(R Z2909 u128 128),(R Z4021 u20 20)⟩,⟨(R u85 Z1159 85),Z2325,(R Z3259 u128 128),Z4137⟩⟩,⟨⟨(R u1 Z91 1),Z1536,(R Z2589 u122 122),Z3658⟩,⟨(R u27 Z528 27),(R u36 Z1828 36),Z2792,Z3861⟩,⟨(R Z983 u91 91),Z2052,(R u121 Z2941 121),Z4040⟩,⟨Z1217,Z2358,Z3337,(R Z4166 u60 60)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1588,Z2626,Z3715⟩,⟨(R Z720 u74 74),(R u37 Z1910 37),Z2815,(R Z3900 u20 20)⟩,⟨(R u85 Z1064 85),(R u10 Z2135 10),(R u57 Z3111 57),Z4074⟩,⟨(R u10 Z1296 10),Z2399,Z3449,(R u10 Z1296 10)⟩⟩,⟨⟨Z372,(R u37 (R u1 Z1677 1) 37),Z2675,Z3761⟩,⟨(R u79 Z813 79),(R u37 Z1961 37),Z2855,Z3983⟩,⟨(R u85 Z1108 85),Z2220,(R (R Z3181 u58 58) u64 64),(R Z4118 u106 106)⟩,⟨(R u92 Z1435 92),Z2425,Z3547,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1507,(R u57 Z2490 57),Z3614⟩,⟨(R u12 (R u10 Z472 10) 12),(R u36 Z1775 36),Z2765,Z3823⟩,⟨Z929,(R u36 Z2023 36),(R u57 Z2924 57),(R Z4026 u20 20)⟩,⟨(R u85 Z1170 85),Z2335,Z3263,Z4142⟩⟩,⟨⟨(R u65 Z117 65),Z1545,Z2594,Z3665⟩,⟨(R (R Z562 u76 76) u91 91),(R (R u36 Z1842 36) u44 44),Z2796,Z3874⟩,⟨(R u92 Z1023 92),(R Z2059 u100 100),(R (R u121 Z2945 121) u122 122),Z4044⟩,⟨Z1223,Z2370,Z3385,Z1223⟩⟩,⟨⟨Z284,(R Z1601 u91 91),Z2639,Z3721⟩,⟨(R u79 Z751 79),(R u101 Z1932 101),Z2829,Z3912⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),(R u121 Z3132 121),(R Z4082 u106 106)⟩,⟨(R u92 Z1325 92),Z2409,Z3500,(R u92 Z1325 92)⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1703 65) 101),Z2682,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),Z2863,Z3992⟩,⟨Z1128,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3204,(R Z4122 u106 106)⟩,⟨(R u21 Z1449 21),Z2435,Z3564,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1514,Z2554,Z3618⟩,⟨(R u10 Z478 10),Z1808,Z2770,Z3827⟩,⟨Z936,(R u36 Z2029 36),(R u57 Z2928 57),(R Z4030 u20 20)⟩,⟨Z1190,Z2342,Z3321,(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1554 27),Z2604,Z3672⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1889 101),Z2802,Z3879⟩,⟨(R u92 Z1035 92),(R u57 Z2070 57),(R u121 Z3036 121),Z4048⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2377 u106 106),Z3433,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z290,(R (R Z1628 u28 28) u64 64),Z2644,Z3746⟩,⟨(R u79 Z772 79),(R u101 Z1936 101),Z2839,Z3946⟩,⟨(R u21 Z1080 21),(R Z2196 u59 59),(R u121 Z3144 121),Z4091⟩,⟨(R u27 Z1358 27),Z2414,Z3517,(R u27 Z1358 27)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R u36 Z1724 36),Z2691,Z3782⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1995 101),Z2875,Z4000⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),(R Z3209 u122 122),Z4126⟩,⟨(R u85 Z1481 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3574,(R u85 Z1481 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
