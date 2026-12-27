import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2506856 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228358203) (lf 59380406452260) (lf 548888)) (node (lf 47830433718279) (lf 56630687883271) (lf 8855504637150434525356) (lf 14362894422)) (node (lf 56628540203047) (lf 6510223439) (lf 16980598971) (lf 56628540203047)) (node (lf 3288719399) (lf 16980353243) (lf 3326251) (lf 3288719399))) (node (node (lf 11208302727) (lf 4094074925) (lf 131407143297191) (lf 1335363)) (node (lf 1319067) (lf 745549) (lf 8855513644349823500462) (lf 123159664394326)) (node (lf 8486322024707295297670) (lf 132505178579089) (lf 1153060608667254972) (lf 8486322024707295297670)) (node (lf 62125695688745) (lf 1576312652513886286) (lf 3293515) (lf 62125695688745))) (node (node (lf 2751602697) (lf 1564847) (lf 1080992019110461608) (lf 123156577386536)) (node (lf 1319057) (lf 5436448837) (lf 9445818464107210014896) (lf 15301697636)) (node (lf 8560081976655523119240) (lf 52232641372183) (lf 17248952545) (lf 8560081976655523119240)) (node (lf 132503030833297) (lf 1827031) (lf 3244397) (lf 132503030833297))) (node (node (lf 13892706439) (lf 1728707) (lf 68727060930637) (lf 1925172)) (node (lf 55528894308389) (lf 1695823) (lf 1859763) (lf 136355548954736)) (node (lf 1417261) (lf 16711885015) (lf 3293449) (lf 1417261)) (node (lf 34088551858214) (lf 8302034753247350751392) (lf 9664102416) (lf 34088551858214)))) (node (node (node (lf 1597575) (lf 8254906427) (lf 1062975421309026468) (lf 15301640216)) (node (lf 10256777044238822162438) (lf 1035945575865442498) (lf 62129856897071) (lf 15302418532)) (node (lf 88859811120685952352403462) (lf 7583965261) (lf 2072701) (lf 88859811120685952352403462)) (node (lf 7449468967) (lf 16980386013) (lf 3211583) (lf 7449468967))) (node (node (lf 11208417415) (lf 11658900734477227950124) (lf 1071984270166769830) (lf 15302156388)) (node (lf 1548449) (lf 876635) (lf 62129722499121) (lf 15772336214)) (node (lf 26391030841380) (lf 1728595) (lf 17248805055) (lf 26391030841380)) (node (lf 3288702993) (lf 15101321435) (lf 3244381) (lf 3288702993))) (node (node (lf 9664798854) (lf 4094042145) (lf 893035) (lf 15771959336)) (node (lf 303139) (lf 7315497029) (lf 9445818463007429755056) (lf 138553766936676)) (node (lf 385069) (lf 51682885550102) (lf 141303956250849) (lf 385069)) (node (lf 3959857203) (lf 53332690051105) (lf 3211631) (lf 3959857203))) (node (node (lf 6493974569610265067656) (lf 5167947781) (lf 110016382146554406048989228) (lf 12214362166)) (node (lf 88253503491431971867082756) (lf 6375989319) (lf 141303956185305) (lf 88253503491431971867082756)) (node (lf 4094009381) (lf 1794139) (lf 3227941) (lf 4094009381)) (node (lf 105015777091763) (lf 9445746396616225063072) (lf 117657408552976) (lf 105015777091763)))) (node (node (node (lf 4630814725) (lf 12819325107) (lf 61029808136231) (lf 16107044888)) (node (lf 118209782145159) (lf 4765294601) (lf 132507192058063) (lf 1925187)) (node (lf 100616656707719) (lf 6510223377) (lf 68727664902204) (lf 100616656707719)) (node (lf 12819226791) (lf 16980386013) (lf 3178821) (lf 12819226791))) (node (node (lf 1122313) (lf 4228341815) (lf 128108608659625) (lf 16107462768)) (node (lf 999903581619536014) (lf 1794253) (lf 62129655382064) (lf 125359358771296)) (node (lf 101716168335525) (lf 1794259) (lf 140754267390142) (lf 101716168335525)) (node (lf 62125695639569) (lf 15101321423) (lf 3244383) (lf 62125695639569))) (node (node (lf 112711552868493) (lf 4026925088) (lf 1941739) (lf 12214255668)) (node (lf 1351843) (lf 15906513101) (lf 811091) (lf 136354877866086)) (node (lf 1433773) (lf 118211661586583) (lf 3195139) (lf 1433773)) (node (lf 12550856883) (lf 53332622934048) (lf 3342703) (lf 12550856883))) (node (node (lf 7674638256168252850312) (lf 125358017388738) (lf 132507057823917) (lf 125356540198966)) (node (lf 94569275629730) (lf 14966989007) (lf 140754200232120) (lf 94569275629730)) (node (lf 11879686309) (lf 1810525) (lf 3227943) (lf 11879686309)) (node (lf 828762948696850582) (lf 15504023779) (lf 15771762704) (lf 828762948696850582)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 60480052314150) (lf 426019)) (node (lf 17593863946248) (lf 4698177544) (lf 132507191861423) (lf 16643981379)) (node (lf 127005875364007) (lf 123709085573265) (lf 1153060609606910172) (lf 127005875364007)) (node (lf 16040452239) (lf 16980353229) (lf 3162443) (lf 16040452239))) (node (node (lf 22541666164741) (lf 1564859) (lf 136905372803301) (lf 100066832859176)) (node (lf 53328528744465) (lf 1925327) (lf 132507057856721) (lf 131956428636256)) (node (lf 128105521225897) (lf 120960776290500) (lf 17249050865) (lf 128105521225897)) (node (lf 132503030849705) (lf 14967070935) (lf 3342687) (lf 132503030849705))) (node (node (lf 11745239183) (lf 680003) (lf 1941613) (lf 15033172020)) (node (lf 1351717) (lf 13758931085) (lf 2056419) (lf 16643981419)) (node (lf 1433763) (lf 972895731106496662) (lf 3293443) (lf 1433763)) (node (lf 3557179428) (lf 123710025179345) (lf 3277179) (lf 3557179428))) (node (node (lf 1237015) (lf 6912925767) (lf 139104127590605) (lf 131953610063926)) (node (lf 56628003282983) (lf 13893165199) (lf 8389615675) (lf 56628003282983)) (node (lf 11611185293) (lf 1567320846287716428) (lf 3195179) (lf 11611185293)) (node (lf 12416630952) (lf 59930162274341) (lf 1335320) (lf 12416630952))))) (node (node (node (node (lf 155655) (lf 4094124083) (lf 1062977070778040516) (lf 1597464)) (node (lf 47832447000599) (lf 127008023109831) (lf 9298240007368015970476) (lf 15033172035)) (node (lf 56628540137479) (lf 7583965263) (lf 2056411) (lf 56628540137479)) (node (lf 4228259887) (lf 1810651) (lf 3178801) (lf 4228259887))) (node (node (lf 13355786375) (lf 8389107765) (lf 1071984270166999238) (lf 1597603)) (node (lf 1269901) (lf 876621) (lf 1974385) (lf 125358687682646)) (node (lf 1384489) (lf 132506252353681) (lf 17249034479) (lf 1384489)) (node (lf 7583703087) (lf 1576312102422495310) (lf 3342667) (lf 7583703087))) (node (node (lf 2751668233) (lf 4228358193) (lf 1117024664621465768) (lf 125355600674856)) (node (lf 1843361) (lf 6241787981) (lf 8892402629997261095088) (lf 15772450916)) (node (lf 8560118005452542083208) (lf 51682885648454) (lf 141304224751857) (lf 8560118005452542083208)) (node (lf 132503030800529) (lf 1827023) (lf 3260781) (lf 132503030800529))) (node (node (lf 113811198697607) (lf 1859779) (lf 68727060930605) (lf 16107044916)) (node (lf 55528088969221) (lf 5436465223) (lf 1728691) (lf 138554572243056)) (node (lf 3288703013) (lf 136904298930391) (lf 3277079) (lf 3288703013)) (node (lf 34088551858198) (lf 9445746397716005191840) (lf 100065222246416) (lf 34088551858198)))) (node (node (node (lf 13020446854) (lf 12819341499) (lf 1062977070777794724) (lf 15435874328)) (node (lf 12282159239) (lf 963883583311200390) (lf 13503521126143666798638) (lf 15435874371)) (node (lf 100617059377319) (lf 62128917192781) (lf 68727732019261) (lf 100617059377319)) (node (lf 7449600047) (lf 1843421) (lf 3277119) (lf 7449600047))) (node (node (lf 13355901063) (lf 16980091067) (lf 1071983720075411622) (lf 15436374118)) (node (lf 12819112087) (lf 12175328519692063703106) (lf 62129789829200) (lf 131955757547606)) (node (lf 22542538801160) (lf 6107619411) (lf 16040845503) (lf 22542538801160)) (node (lf 7583703085) (lf 123710025162959) (lf 3277149) (lf 7583703085))) (node (node (lf 11275411590) (lf 4161241136) (lf 909419) (lf 131952670539816)) (node (lf 319523) (lf 7315628109) (lf 1007715) (lf 15435915366)) (node (lf 483373) (lf 119311441748119) (lf 1157563659344281824) (lf 483373)) (node (lf 3557187603) (lf 53332689952801) (lf 3244399) (lf 3557187603))) (node (node (lf 7674566190327676371080) (lf 6778560517) (lf 110016824868412175078228012) (lf 13087719478)) (node (lf 88255274378863047984037892) (lf 7449731143) (lf 141303956185273) (lf 88255274378863047984037892)) (node (lf 7315234853) (lf 6376104027) (lf 3309861) (lf 7315234853)) (node (lf 105015777091735) (lf 1859683) (lf 123154966773776) (lf 105015777091735)))) (node (node (node (lf 1543577607) (lf 12550824091) (lf 60480052543558) (lf 16643981336)) (node (lf 18143619768329) (lf 5436399625) (lf 132507192058031) (lf 1597547)) (node (lf 127005875314855) (lf 7583965201) (lf 68727664771132) (lf 127005875314855)) (node (lf 11745419407) (lf 16980353229) (lf 3227973) (lf 11745419407))) (node (node (lf 22541666164743) (lf 4228309039) (lf 136905372803303) (lf 16644333688)) (node (lf 999903581216882830) (lf 1925325) (lf 141303419363565) (lf 126458870415456)) (node (lf 128105521160359) (lf 14698602707) (lf 140753462083774) (lf 128105521160359)) (node (lf 7583703057) (lf 15101321423) (lf 3277151) (lf 7583703057))) (node (node (lf 9731956871) (lf 1597507) (lf 1958123) (lf 548916)) (node (lf 1368227) (lf 14027432077) (lf 811059) (lf 138553901154406)) (node (lf 1417379) (lf 122609976533143) (lf 3227907) (lf 1417379)) (node (lf 102266796662946) (lf 53332622835744) (lf 3252619) (lf 102266796662946))) (node (node (lf 7674638256168252833928) (lf 1630279) (lf 139104396091597) (lf 126456051843126)) (node (lf 125355869642914) (lf 16040730831) (lf 136904768684216) (lf 125355869642914)) (node (lf 12685025453) (lf 68725987057755) (lf 3309863) (lf 12685025453)) (node (lf 855785096552431766) (lf 8634112179769926238370) (lf 131951059927056) (lf 855785096552431766)))) (node (node (node (lf 4764917767) (lf 4094124085) (lf 495452590436827174) (lf 1335348)) (node (lf 2147688456) (lf 5369282568) (lf 16040911055) (lf 16644595832)) (node (lf 127005875298439) (lf 132505178595473) (lf 1153060609606910140) (lf 127005875298439)) (node (lf 8781505959783715618958) (lf 1826911) (lf 3195211) (lf 8781505959783715618958))) (node (node (lf 1677795333) (lf 12819292335) (lf 132506789388457) (lf 11274838056)) (node (lf 6509830169) (lf 1794243) (lf 141303419347121) (lf 136354475212896)) (node (lf 128105521160329) (lf 1761367) (lf 17249050849) (lf 128105521160329)) (node (lf 132503030849681) (lf 1827035) (lf 3309923) (lf 132503030849681))) (node (node (lf 13892722831) (lf 811075) (lf 68727060930661) (lf 15301640244)) (node (lf 29140078370853) (lf 15906611405) (lf 2056403) (lf 16644923512)) (node (lf 1532079) (lf 999917878962077846) (lf 3326211) (lf 1532079)) (node (lf 4026966052) (lf 141302345474265) (lf 9663873040) (lf 4026966052))) (node (node (lf 30238247673875) (lf 5839052807) (lf 139104127590573) (lf 136351656640566)) (node (lf 30239321546759) (lf 16040845519) (lf 13946297033705294348346) (lf 30239321546759)) (node (lf 15906218149) (lf 15101305051) (lf 3244331) (lf 15906218149)) (node (lf 16644513974) (lf 59380406698052) (lf 11274616856) (lf 16644513974))))) (node (node (node (node (lf 9518817198302440767492) (lf 4094124059) (lf 1062977070778040484) (lf 14362001432)) (node (lf 47832446984211) (lf 118211393151111) (lf 1957999) (lf 15033983072)) (node (lf 88858040197222780681601030) (lf 62128917192783) (lf 2056379) (lf 88858040197222780681601030)) (node (lf 7449485359) (lf 16980353243) (lf 3211569) (lf 7449485359))) (node (node (lf 11208351879) (lf 8389107757) (lf 1071984270166999206) (lf 14362632278)) (node (lf 1548443) (lf 647235) (lf 62129856946257) (lf 126458199326806)) (node (lf 22542605918217) (lf 1080987069898670284) (lf 17248936159) (lf 22542605918217)) (node (lf 3288703017) (lf 123710025195735) (lf 3178845) (lf 3288703017))) (node (node (lf 79790579942186610048679940) (lf 4228358177) (lf 1117024664621449384) (lf 126455112319016)) (node (lf 15100813457) (lf 7315529805) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 8560118009301034123400) (lf 51682885648406) (lf 141304224751841) (lf 8560118009301034123400)) (node (lf 1466419) (lf 1843297) (lf 3309933) (lf 1466419))) (node (node (lf 26940249612297) (lf 1613893) (lf 68726792429645) (lf 16643981364)) (node (lf 55528894341157) (lf 6376005711) (lf 137454121795762) (lf 138555109113976)) (node (lf 4094042157) (lf 16711950553) (lf 3293473) (lf 4094042157)) (node (lf 30239925518358) (lf 9445746397716005126304) (lf 9664225296) (lf 30239925518358)))) (node (node (node (lf 2483101701) (lf 12685107379) (lf 1892455) (lf 876568)) (node (lf 14429642887) (lf 1035941177349128326) (lf 13503516619794991923246) (lf 15436636262)) (node (lf 96218610196615) (lf 53331750395921) (lf 68726792364093) (lf 96218610196615)) (node (lf 11879702695) (lf 139103322218701) (lf 3326271) (lf 11879702695))) (node (node (lf 13356032135) (lf 16980091053) (lf 132506789404901) (lf 1335403)) (node (lf 999903581619568790) (lf 1695949) (lf 62129789829168) (lf 136353804124246)) (node (lf 26391030841352) (lf 5839151123) (lf 140754267521246) (lf 26391030841352)) (node (lf 3288670225) (lf 15101321431) (lf 3293533) (lf 3288670225))) (node (node (lf 11611021453) (lf 4161241120) (lf 876643) (lf 136350717116456)) (node (lf 417827) (lf 14027432133) (lf 1007699) (lf 15772467302)) (node (lf 876591) (lf 122610110881991) (lf 3162371) (lf 876591)) (node (lf 3959873587) (lf 53332555735073) (lf 3285391) (lf 3959873587))) (node (node (lf 7674638247921714299016) (lf 11953940561512599404548) (lf 139104396091621) (lf 117659958689846)) (node (lf 88255274414894044026257412) (lf 7449862223) (lf 140754200363224) (lf 88255274414894044026257412)) (node (lf 4094009357) (lf 6376087579) (lf 3326245) (lf 4094009357)) (node (lf 855785096552530086) (lf 6913040483) (lf 125353990062096) (lf 855785096552530086)))) (node (node (node (lf 2617319431) (lf 16845856923) (lf 60480052543526) (lf 16912449560)) (node (lf 2147688470) (lf 5436383241) (lf 16175194319) (lf 16107044931)) (node (lf 127004935774343) (lf 62128917192721) (lf 68726725247036) (lf 127004935774343)) (node (lf 16040452263) (lf 1810637) (lf 3293509) (lf 16040452263))) (node (node (lf 1677795335) (lf 1432179320012849198) (lf 132506789404841) (lf 16912769148)) (node (lf 1318945) (lf 1695939) (lf 141303419363561) (lf 15033262176)) (node (lf 101716705222821) (lf 14832836805) (lf 137454927200446) (lf 101716705222821)) (node (lf 91882494582086001678942224) (lf 1843423) (lf 3293535) (lf 91882494582086001678942224))) (node (node (lf 96216999387271) (lf 565315) (lf 1925347) (lf 1597492)) (node (lf 1466531) (lf 14832738501) (lf 679987) (lf 16107044971)) (node (lf 1532077) (lf 999917878962176198) (lf 3252619) (lf 1532077)) (node (lf 32988906012708) (lf 53332488618016) (lf 3187075) (lf 32988906012708))) (node (node (lf 3422740499) (lf 5839118407) (lf 139104396091565) (lf 12214689846)) (node (lf 1368103) (lf 14966972615) (lf 2056315) (lf 1368103)) (node (lf 15906250925) (lf 68725987057741) (lf 3326247) (lf 15906250925)) (node (lf 855784546461073558) (lf 1876069) (lf 136349106503696) (lf 855784546461073558)))) (node (node (node (lf 4765048839) (lf 8389107771) (lf 128108608643271) (lf 12215148598)) (node (lf 1532059) (lf 5369266184) (lf 16040911023) (lf 16912449603)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 1153060609606779068) (lf 6715398561535624495238)) (node (lf 1450033) (lf 53332690034775) (lf 3244363) (lf 1450033))) (node (node (lf 2751537157) (lf 12819292335) (lf 136904835899561) (lf 13087604776)) (node (lf 6509830161) (lf 1053962173398220994) (lf 141303419314353) (lf 138553498501216)) (node (lf 6789194545579406164104) (lf 52232641470535) (lf 17249018097) (lf 6789194545579406164104)) (node (lf 97318390276241) (lf 14967038159) (lf 3178861) (lf 97318390276241))) (node (node (lf 113811198713999) (lf 1614019) (lf 62129722662989) (lf 15435874356)) (node (lf 55528357437477) (lf 15906480269) (lf 2056371) (lf 16912449643)) (node (lf 1925307) (lf 999917328870719638) (lf 3350935) (lf 1925307)) (node (lf 1499191) (lf 141302345441489) (lf 10939924496) (lf 1499191))) (node (node (lf 47830433718291) (lf 6912794631) (lf 130307497500845) (lf 138550679928886)) (node (lf 56628540153895) (lf 16040714383) (lf 2072827) (lf 56628540153895)) (node (lf 15906349229) (lf 139103322218715) (lf 3260715) (lf 15906349229)) (node (lf 16644513960) (lf 59380406698020) (lf 426008) (lf 16644513960))))) (node (node (node (node (lf 1335431) (lf 4228341811) (lf 1044961022799544484) (lf 15033171992)) (node (lf 47832446984199) (lf 127008023044231) (lf 62129856897103) (lf 15301640259)) (node (lf 88859811084653856798556166) (lf 6510223437) (lf 16846119099) (lf 88859811084653856798556166)) (node (lf 4228243495) (lf 15101305037) (lf 3277117) (lf 4228243495))) (node (node (lf 13355835527) (lf 68723570810925) (lf 1044962122311188646) (lf 15033720928)) (node (lf 1319053) (lf 745551) (lf 62129856946225) (lf 14362173526)) (node (lf 26940786663433) (lf 1008921229322190992) (lf 17248936127) (lf 26940786663433)) (node (lf 62125695672361) (lf 15101321435) (lf 3195229) (lf 62125695672361))) (node (node (lf 92918464454791) (lf 4228259873) (lf 1925227) (lf 11275165736)) (node (lf 15100813457) (lf 6241755205) (lf 9445818464106941382832) (lf 136354743648356)) (node (lf 8560118009301034107016) (lf 47834259308566) (lf 141304224686305) (lf 8560118009301034107016)) (node (lf 3691421747) (lf 53332690051153) (lf 3342701) (lf 3691421747))) (node (node (lf 2951695242168969035784) (lf 6778626117) (lf 68726792429613) (lf 16912449588)) (node (lf 55528894275589) (lf 7449747535) (lf 2039929) (lf 55528894275589)) (node (lf 7315267629) (lf 136354476007638) (lf 3178789) (lf 7315267629)) (node (lf 34088551759894) (lf 9445746397715736690848) (lf 13087408144) (lf 34088551759894)))) (node (node (node (lf 4630585349) (lf 12685107355) (lf 56631493189671) (lf 1925144)) (node (lf 14429905047) (lf 5436399685) (lf 16175194343) (lf 876611)) (node (lf 127005338443943) (lf 7584096337) (lf 68727664902236) (lf 127005338443943)) (node (lf 12819243183) (lf 15101305037) (lf 3350935) (lf 12819243183))) (node (node (lf 7305658333200028598407) (lf 1564735) (lf 136904835916005) (lf 1925283)) (node (lf 999903581619568782) (lf 1679555) (lf 62129789599792) (lf 138552827412566)) (node (lf 26391030824968) (lf 1761491) (lf 140754267521214) (lf 26391030824968)) (node (lf 7583703081) (lf 15101321431) (lf 3211615) (lf 7583703081))) (node (node (lf 13758505101) (lf 4161142816) (lf 1007723) (lf 138549740404776)) (node (lf 811043) (lf 14832771277) (lf 1007667) (lf 131956831289446)) (node (lf 10994736881380318609442) (lf 119311441649815) (lf 3187075) (lf 10994736881380318609442)) (node (lf 3691405331) (lf 53332622934096) (lf 3309935) (lf 3691405331))) (node (node (lf 7674638256168252850316) (lf 15369609413) (lf 132507057823949) (lf 123157516910646)) (node (lf 125905692598437) (lf 14027448519) (lf 140754200363192) (lf 125905692598437)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3211559) (lf 7315365933)) (node (lf 855785096552530070) (lf 106993846205060452603936802) (lf 126453501706256) (lf 855785096552530070)))) (node (node (node (lf 4764803079) (lf 9224227824150620029082) (lf 56631426072614) (lf 11275624488)) (node (lf 1677901832) (lf 5369282628) (lf 16175194287) (lf 16107724912)) (node (lf 100617059360903) (lf 132506252353743) (lf 139104127525053) (lf 100617059360903)) (node (lf 16040583343) (lf 2072797) (lf 3342661) (lf 16040583343))) (node (node (lf 2751537159) (lf 12819325111) (lf 136904835915945) (lf 11274715176)) (node (lf 2214797329) (lf 1794255) (lf 141303419347177) (lf 15772418144)) (node (lf 101716168319113) (lf 1777861) (lf 17249050873) (lf 101716168319113)) (node (lf 97318524493969) (lf 14967070935) (lf 3318163) (lf 97318524493969))) (node (node (lf 113809185431687) (lf 581699) (lf 2056427) (lf 14362001460)) (node (lf 1859747) (lf 15906480325) (lf 67076786634802) (lf 16108052592)) (node (lf 1925293) (lf 999917878962176150) (lf 3260675) (lf 1925293)) (node (lf 4026966066) (lf 123710025212121) (lf 3219847) (lf 4026966066))) (node (node (lf 369322658980085779) (lf 6912860231) (lf 132507057627309) (lf 15772074038)) (node (lf 30239724216359) (lf 16040714439) (lf 8389615707) (lf 30239724216359)) (node (lf 12684992677) (lf 1567305453124927564) (lf 3162411) (lf 12684992677)) (node (lf 136901614297257) (lf 55531981545509) (lf 138548129792016) (lf 136901614297257)))) (node (node (node (lf 10134560903) (lf 68723570860085) (lf 131407277777095) (lf 548899)) (node (lf 1794203) (lf 647245) (lf 16040714415) (lf 16913031292)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 1139548160517701820) (lf 8486285992611741450374)) (node (lf 3288719401) (lf 53332690001999) (lf 3260747) (lf 3288719401))) (node (node (lf 1677860873) (lf 1564855) (lf 136905372803241) (lf 117659019165736)) (node (lf 1297089471455625232) (lf 1679437) (lf 9445818464107210014928) (lf 126459138850916)) (node (lf 8560118009301034123428) (lf 52232641470487) (lf 17249018081) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 14967038159) (lf 3195245) (lf 132503030833321))) (node (node (lf 11745222791) (lf 1630403) (lf 62129722662957) (lf 876596)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 1859795) (lf 16913358972)) (node (lf 1053944579064430754) (lf 15101272279) (lf 3211529) (lf 1053944579064430754)) (node (lf 34638307581975) (lf 9445746397716005191888) (lf 92368640737296) (lf 34638307581975))) (node (node (lf 30238247673863) (lf 56630687948871) (lf 139104127393965) (lf 14362001475)) (node (lf 56627600613383) (lf 1712209) (lf 16980599003) (lf 56627600613383)) (node (lf 1433647) (lf 15101305051) (lf 3309867) (lf 1433647)) (node (lf 1531963) (lf 55531914428452) (lf 12214255640) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd0a27dc44f09f5 0xe7c1a146e784f2 0xe5c28f46e984fe 0xd52376c2190dd7) (w 0x9e414c46ef877a 0x105c26981e48de3 0x1bd613c83488de7 0x9c237bc4e10849)) (q (w 0x13fc28c833908da 0xfc04c46f98662 0x1bf626781e28df7 0x1bfe1d983a90579) (w 0x78a380c4d50689 0x13f428c4703838e 0x199c383c5370e0b 0xfb420947098cca))) (q (q (w 0x1c362eb859a8e17 0x14722e1c5cd0b85 0x9040af470f89fa 0x1c4e29b84ec8e23) (w 0x7ba38ac23f03e5 0x11b42014717847e 0x1c6e1d783568e33 0x1c3a38ec4fd0a35)) (q (w 0x71c0ec471f8a76 0xdc422c851e8e43 0x1c9623685208e47 0xaac2bf85b70b41) (w 0x125c0af4727829e 0x15742c0472988a6 0x134c1ff4581829e 0x5c60b8815e8e57)))) (q (q (q (w 0x1a6e319869b0015 0x13ba396c23702bd 0x1164290472f8a6e 0x1cce27181f08e63) (w 0x1c7a2bfc57f029d 0x3840ed47358712 0x1ce622d85148e6f 0x93a39dc1c703ad)) (q (w 0xcbc1ab473d835e 0x1d0607081d48e7f 0x7823a1c4cf0a25 0xf4a3a2c535045e) (w 0x97c0054747861e 0x1d2e01680d30e93 0x1d36155870d0b91 0xf4a3a7c265052d))) (q (q (w 0x71c0f04751817a 0x1d5627e852c8ea7 0x142bd85d30aa5 0x101c0bd84828eaf) (w 0x38409447598806 0x1d7622c84b08eb7 0x14423afc4dd0a69 0x3d40f247618446)) (q (w 0x1d9622d84b08ec7 0x16723b3c1c703a9 0x132c1fe47698ba6 0x1db60d784b08ed7) (w 0x57a3b7c4790809 0xffa3b8c22b045a 0x15742ad477381c2 0x15760e884e48ab7))))) (q (q (q (q (w 0xf523bac1d102bd 0x11dc15e4777861e 0x97c26384c105de 0x131c0ba84be8ef3) (w 0x1df61b084ec8ef7 0x2ec3bfc2230499 0x1e0e282815e8f03 0x2ec3c2c22304a1)) (q (w 0x10c187829a8f0f 0x1e2e021829a8f13 0xd223c6c2730f11 0x71c0f2478f8106) (w 0x1e4e23185108f23 0x1e123cac0c10bc9 0x154c0024797835e 0x27405645538aaa))) (q (q (w 0x1e6602182988aab 0x2523cdc5810ba1 0xb24287479d80f2 0x4643ba81ee8f3f) (w 0x43c0af47a181a6 0x1d5e3ab814e8f47 0x101a3d2c31107a9 0xa5a3d3c0d904ca)) (q (w 0x15ec0a747a9861e 0x1eae26583fa8af7 0x14d22cec59d0555 0x1b8a3d6c22f0736) (w 0xdba3d7c5370a7a 0x140c1dd87b1813e 0x1d6e0d7875a8f67 0xf4a3dac0c100e5)))) (q (q (q (w 0xfc2ef47b78176 0x11ec20247b98086 0x153c2a680048f77 0x153e04183468a9b) (w 0x2623c1c4570f05 0x13f429747bd80fe 0x1f0611781e68f7f 0x1d1a145c25f0515)) (q (w 0x20c0f247c38176 0x1f1e26a81e48f8b 0xd1a3e4c083068e 0x10c04c47cb89aa) (w 0x1f3e11f85348f9b 0x9323e8c0e10255 0x6cc12847d3845e 0x1f5e026806e8fab))) (q (q (w 0x75a3a1c74303ad 0x7140f747d9838a 0x1f7618883d28fb7 0x9423a8c3110ea1) (w 0x10c04d47df835e 0x1f4602187d08fc3 0x198a3f1c2390a69 0x1f9e29e87e58eee)) (q (w 0x143a3f4c5370ea9 0x84c27247eb88b6 0x89c2884213842a 0x6b4128421588c6) (w 0xaac38685ae8fdb 0x14143f1470d8746 0x1fbe1b284ec8fc7 0x10123f8c0430259)))))) (q (q (q (q (q (w 0x134c1fe47f385ae 0x13023fbc1d90feb 0x13ca3fcc4c705a2 0xd9427847fb86c2) (w 0x1ffe26884128ffb 0xc4c14d4801868e 0x20161f884269007 0x12740af4807885e)) (q (w 0x202e1d583549013 0x14c2406c32f06b1 0xfb420a480f876a 0xac01681f09023) (w 0x205626884169027 0x106240bc3f10849 0x132c209481981fa 0x207622c851a9037))) (q (q (w 0x1bfe32a86610dfd 0xf9a40fc3af07cd 0xf8a410c3170756 0x116c288482386fe) (w 0x209e139842a904b 0xa72414c42f09e5 0x20541a3482b8626 0x20be1c4851c905b)) (q (w 0x148210bc09d042d 0xd7c39f48318712 0x20ce236851a8e7f 0x109a0b8c18f02e1) (w 0xe6c05848358046 0x20e626c852e906f 0x1241dc2d107d1 0x10414e455b8ab6)))) (q (q (q (w 0x20fe02c80b0907b 0x14ba396c23d0e59 0x14d2420c22f090a 0x6b42f94843890a) (w 0xc4c25841ad835e 0x21161f684168be7 0x5e4036484784f2 0x212e1f884229093)) (q (w 0x14cc29884970f05 0x78c1178530909b 0x164a427c4cf09ea 0x21323b4c2ab0ed2) (w 0x1c4624787e30e22 0x1e0c0af82390a61 0x74e06a81d290a3 0xa22250c4530941))) (q (q (w 0x97c146428984be 0xa3613183f284bf 0x472138c25d04e1 0x34c090411d81a6) (w 0x47e069811e8243 0x120a1f9c4510901 0x344078448188a2 0x3ce06880f281e3)) (q (w 0x11aa0b8c0d102e1 0x1124234446b8892 0x416065810488d3 0x41a084c0cb0211) (w 0x95413640cb8196 0x3a606480e8820f 0x1232136c44b0915 0x11341f744838896))))) (q (q (q (q (w 0x3ae06480ea87df 0x1de2076c0c901d9 0xaec37c448b82ae 0x15662ac8004891b) (w 0x122a8c5510009 0x15dc0a740058aae 0x15de2bc814e8aaf 0xaaa0a7c57d029d)) (q (w 0x166c15545798b32 0x16662cf82aa8afb 0xaaa2cdc5a10555 0x16ec1f742ab8b46) (w 0x13ee2ec84fa87df 0x15e22abc5d50aad 0x175c2d345798baa 0x16862eb85be8b3f))) (q (q (w 0x15da2a8c5d70aa1 0x175c2be45778bae 0x15a62e985688afb 0x164a2b8c5d30ae1) (w 0x173400245938ba6 0x53e2e6814e800b 0x15822ccc5cd0b31 0x16dc2b245618b6e)) (q (w 0x16562db85948acb 0x16d22d1c5b70b59 0x16dc2ac45a78b6e 0x166e2db859a8ab3) (w 0x15b22c6c58f0b19 0x163c2ba456d8b1e 0xad615a800a8aeb 0x2a130c2610015)))) (q (q (q (w 0x1a4c005425d84ba 0x94e129800a8b1f 0x2a131c2630015 0xaec00542af855e) (w 0x16b631e800a8577 0x2a2dac6890015 0x1a5c00545b78d3e 0x16fe340800a8b77)) (q (w 0x2a2e6c66b0015 0x180c00545d38d1a 0x175e342800a8bab 0x2a2ecc6550015) (w 0x188c15e400b8bce 0x2600482bc8bcf 0xa3215ec62f0bcd 0x18b42c7428d81ae))) (q (q (w 0x94e31082528b1f 0xfba131c0d704c5 0x185c2d640cf819e 0x16b631485b487df) (w 0x16ea2dac6350b6d 0x18942df45b78c62 0x16fe30e85cc8b77 0x17522e6c62b0ba5)) (q (w 0x189c2eb45d38bf2 0x175e30d85d88bab 0x7ca005c5dd0015 0xac424645d98f42) (w 0x177626981d8891b 0x10222f3c0e10fed 0x1cac0ea460388b2 0x7243ab462381c2))))))) (q (q (q (q (q (q (w 0x75c06f862f8396 0x2434d463d83b6 0x44c21346558db6 0x11bc18e84be8cd7) (w 0x1a060be851c897f 0x1cb40f7468587e6 0x6cc22d85f28d13 0x1a3613c865c8be7)) (q (w 0xd24196827b0aa5 0x6cc1274693868a 0x1a1634285188d2f 0x1a7e1d8831707bd) (w 0x1b6e19c82d70d09 0x1be61c4870509fa 0x50c0f6823702e1 0x123c21a86f7028a))) (q (q (w 0x44c21241458226 0xfc411bc48f02e3 0xe5c28e47798876 0x1fde05d87968f43) (w 0x214e41284cf0e81 0xa7242ac0bb0eed 0x2ec3ef4857861e 0x216e1cd835c90b3)) (q (w 0x1d5a42ec36109e1 0x14c23abc0f901fe 0x1ec2a9485f89fa 0xc1418582aa90c3) (w 0x219622e84aa90c7 0x1c8e1ea87230961 0x219e242839b0a59 0x21a6224844b0959)))) (q (q (q (w 0x22604480050ac5 0x158e2cd85c508d5 0x1ec435c1cf03c5 0x21be1db865490db) (w 0x78a438c485095d 0x53c2c3487389aa 0x16941bc42298452 0x21d61b585878af2)) (q (w 0x21de25684590dd5 0x147243cc0fd082d 0xe0432a42db85b6 0x21be1df886e90f7) (w 0x21f609783f90961 0x21fe021830f053a 0x12aa440c0fb03c9 0x134034488388b2))) (q (q (w 0x112c255488580a6 0xbb425548878892 0x218603f88609113 0xf4a445c45b07f5) (w 0x113c287488d85da 0x22460c5824e911f 0x144a449c1cd09ad 0x6bc43f489589f2)) (q (w 0x105244bc6a310ff 0x1a6a44cc48901f2 0x8fc42f489b811a 0x160a44fc539113b) (w 0x14e43aa48a18aae 0x95c12a87989147 0x229e22683fc914b 0x19d2454c53910bd))))) (q (q (q (q (w 0x16d2455c6d5113e 0x6040f348ad8122 0x112444748af8306 0x22c60b28514911f) (w 0x143a459c21d1129 0x22d623282c10f56 0x105a45bc0bb07a1 0x604408401b8036)) (q (w 0xfb41fe48b9830a 0xba417684129177 0x6e00c801a917b 0xfea263c48f098d) (w 0xb2c20048bf87da 0xb2c1fd48c1858e 0x23161f6801a9187 0x932463c3c10a69))) (q (q (w 0x229a464c22f0432 0x59428848a78892 0x1eac28848cb88ce 0x2336180829a8f57) (w 0x232a467c3110539 0x16b2233c4670ed6 0x59c458476b8012 0x14d4247854a9163)) (q (w 0x123c29a48cb8a62 0x38c01c812e91a3 0x235607a812c91a7 0xfea46bc0d104b9) (w 0x1d5246cc449089a 0x14e438748db892a 0x166c2e2846891bb 0x2386247842491bf)))) (q (q (q (w 0x238e24981190849 0x16ea472c3970d5d 0x8d2473c6a90012 0xc1c1ea48e98b16) (w 0x23b6021829c91d7 0x23be10e82310499 0x21ea478c32f06b9 0x9ac14c487b8732)) (q (w 0x23d61f683fe91e7 0x4aa47bc2670555 0x30403548f981fa 0x23f617283d091f7) (w 0x123c29684d90849 0x108a47fc4330a7a 0x1d2c480c52d09b2 0x14f421988ff091e))) (q (q (w 0x240e120884c91ff 0xe8a482c30107a5 0x14f43be43a386d6 0x24260478716920f) (w 0xf4a485c5370e39 0xbdc29a490d8736 0xc3618683d4921f 0x244622984570a59)) (q (w 0x244e03c827306b9 0x16da48ac28706b1 0x94248bc6d70012 0x11541464919844a) (w 0x246e0cb84a0851b 0x207216dc2db1215 0xc443db481d8432 0x11cc1c98704923b)))))) (q (q (q (q (q (w 0x1d960d78764923f 0x1640374921861e 0x14ba492c1bb1247 0x1a2493c4970482) (w 0x14f4276492980a6 0x24b607e84829257 0xf4a467c03f119d 0x3a2497c29705d2)) (q (w 0xc0449749318ada 0x24ce01a8098925f 0xfea49ac8b9049d 0x24e6133893788ca) (w 0xa5a49dc2d704e1 0xa5a49ec25704aa 0x9dc14b493f85d2 0x250e45e83d29283))) (q (q (w 0x6d247ec8fd07a9 0xc40a048a19142 0x8cc08081e0928b 0x218408181e4928f) (w 0x25262bf857b0ab2 0x252e17382e30825 0x172413649439286 0x253e1db8354929b)) (q (w 0x8da074c16b01d1 0x13342894237886a 0x108c3a5842492a3 0x107c17b825e8e97) (w 0xbd41a9828a92a7 0x14fc27843538056 0x255e22d84ac92ab 0x14624acc39b0685)))) (q (q (q (w 0x8441a495b88da 0x1ce61118738906b 0x47a4aec45907f5 0x257e01681950842) (w 0xd624b0c54309e1 0x9dc20949638e66 0x20543734965890e 0x259e21984ee902b)) (q (w 0x13ba4b4c3f10809 0x100a4b5c53d0872 0xfba4b6c42f07e2 0x46c403496f8116) (w 0x25ce07a81f292e3 0x25d621783f10e95 0x1a4c03e80810ab5 0x222a4bbc59d0556))) (q (q (w 0xfc415497987da 0x25ee1b289549057 0xf42401c03f1005 0x25fe1b9897d873a) (w 0x9424c0c3750eed 0x153a4c1c2251162 0x13924c2c25904ae 0x88c429498787e2)) (q (w 0x26261b0835690a7 0x19fa4c5c0bb0129 0x71c26b498d930a 0x14ca4c7c25b04b2) (w 0xd7c4c64991892e 0x95412b87a8931b 0x264e29c85188f53 0xf824cac2ff1279))))) (q (q (q (q (w 0xc8c1f24997818a 0x106c468868a9333 0xa9412b869504da 0x1ea434a441b84b6) (w 0x6a43cd841a91a3 0x6a6347861f0366 0xd1a20dc48f0a59 0x14ca3cdc25904ae)) (q (w 0x267624a899b8762 0x267e12d82550ee5 0x21e24d0c17b01e1 0x18ea4d1c25b04ae) (w 0xed429949a5914a 0x12541e18532934f 0x26ae27e89269353 0x217a4d6c31907cd))) (q (q (w 0x88c0ea49af8a6e 0x1a2c4d1863a9363 0x26d614186ee9367 0x104a4dbc1bf0ff1) (w 0x268c34549b9890a 0x26ee2a487fc9347 0x13b24dec43309d9 0x14fc27649bf885e)) (q (w 0x270e19783549383 0x27161aa802b06ad 0xfea4e3c32f06c2 0x70c0a049c98a16) (w 0x2341ae49cb8062 0xd8c2a484ec939b 0x274606183e2939f 0x274e12c82570685)))) (q (q (q (w 0x14c24eac3b307bd 0x78a48dc52d1236 0xa141ae49d78106 0x276e0e284e493b3) (w 0x1c6a41dc83b0a41 0xf924eec32f06be 0xed41f249df8716 0x18044c6866893c3)) (q (w 0x10b421d89b2931b 0x278e1d683de9367 0xf824f2c3f1080d 0xe2c4c683b5132a) (w 0x140c1b7498d8186 0x136c28c4995874e 0x279e16682d10672 0xf823c9c2250f25))) (q (q (w 0x10cc4d149e98186 0x6cc18984ae9347 0x27b619989c493d7 0x19a24f3c2cf13cd) (w 0x6bc25749ef930a 0x27ce3be867e93e3 0x27d64c687a90d05 0x27de190804f00e5)) (q (w 0x14f44f989ef0c01 0x268c4fa869513df 0x268e4fa86950cd2 0x268c31d843f13dd) (w 0x26aa4d1c9f50d2a 0x187c45049ab8a72 0xe5c4c9461f8d1e 0x6a2347c4f508da)))))))) (q (q (q (q (q (q (q (w 0x58c09f861f01ea 0x8bc119819d01b2 0xf04126825103aa 0x1a3c34e822309f2) (w 0x7ec05d84a31366 0x261433f898f09ea 0x194c0e3898d0d06 0x1a3e09186691346)) (q (w 0x6a425a80f5027d 0x39430f85310a6a 0x8bc119819d01b2 0xf04126825103aa) (w 0x71c251822309f2 0x6a609184f50cd2 0x1a741cb895d1325 0x95434786870352))) (q (q (w 0x13d40fd80bb04b6 0x1a0c4c2867f131e 0x19a44d18653131a 0x263434188d1134a) (w 0x12d624c84c08353 0xd520d4c1a90c01 0x2684201461f84be 0x44c0a14669880e)) (q (w 0x1a3e3ae851e8287 0x1c92450c23f03e9 0x11b44c948d18a8e 0x624136495d89fa) (w 0x263e2a184ee931b 0xce2311c2230c45 0x14ec38249938712 0x44c0f849a38712)))) (q (q (q (w 0x263e219898e934b 0x14b24d9c4850f7d 0xec446d49ef875a 0x5e60bc80f091b7) (w 0x86c4f9c1c903ad 0x27e627a87ce93eb 0x27ee2ba85d104d9 0x2282452c8a50c01)) (q (w 0x104c07a84850ebe 0xa1c130475f882e 0xaaa1adc35b06ae 0x10a24fec2cb06d6) (w 0x5dc07849ff891e 0x146426c84051403 0x1c962a1846d0e4a 0x104c20b81890209))) (q (q (w 0x28161f8866a9407 0xc2428782c7052d 0x24c1e94a0788c2 0x242e94a098536) (w 0x14ec4074a0b8c1e 0x1cb43df4a0d89b6 0x20c38081e2941f 0x5f4105815e9423)) (q (w 0x75a0bec51d0a32 0xccc4a7462f8c5e 0x253e23e84088667 0x3aa502c4311409) (w 0x15642b480871102 0x1282440c57f0af6 0x1b20ccc19905fa 0xd12053c071014e))))) (q (q (q (q (w 0x205a17ec5350736 0x11641fe48178232 0x285624787be9427 0xdc422c82190a3d) (w 0x2f41ea84b104a2 0x14ca18ac1b3062a 0x13ba50bc4850736 0x136c1ae4a198a7a)) (q (w 0x25561b189549437 0xa2a3a6c74d04d9 0x12aa50ec42505ee 0x28743354a1f890a) (w 0x288e247874a9443 0x1cc2279c1f709e5 0x8643d047318432 0x289e13c8788944b))) (q (q (w 0x75219ac33512d9 0x13f43d04a298432 0xfa2515c2190f43 0xb0c1bc4a2d85e2) (w 0x28c604580b0945f 0xf4a10bc1d1042d 0x259a519c39b05fe 0x2ec12849678a7a)) (q (w 0x288e2198a22946b 0x186406480cd03b1 0x33621f877c8193 0x33a1c6c38d1075) (w 0x261430040cf84b6 0x20ee19789888c33 0x1a7a4c2c5391429 0x11244fe469f8a82)))) (q (q (q (w 0x12361c0848c9313 0x1be216dc4fd05b5 0x11242b146f98a76 0x119e0b184668ac7) (w 0xb6a4fec1ab1231 0x10e439242db8a6e 0x22d616188b48e4b 0x1c823b9c3ed0ee5)) (q (w 0x39c0ec4a1581c2 0x28e629d8754946f 0x13ba4ccc5411331 0x3f44234a3b83ee) (w 0xcb403e8346947b 0x28ea520c279147f 0x10f409f4a43887e 0x80410181e0948b))) (q (q (w 0x291e13c84128407 0x20c04b4a4987da 0x1dae361876a9497 0x412526c4fd09c9) (w 0x1f41a24a4f802a 0x15f42d783a094a3 0x295613c834694a7 0x1344133845d07f5)) (q (w 0x2140e781e494af 0x296e0c4848294b3 0x10a2076c16301d9 0x148c2724a5d893a) (w 0x298622d88ba94bf 0x2022531c49d0a69 0xf8a404c42b08a6 0xe4428f4a2d945a)))))) (q (q (q (q (q (w 0xc741c783e494cb 0x6040c484ae871f 0x29a61af899294cf 0xf42535c53b1139) (w 0x13b2536c3d30586 0x32431e4a6f8a86 0x1d5e06487568c7b 0x122a6c0c90a99)) (q (w 0x3242a840058192 0x156e064855a8aa3 0x15622a9c0c90aa5 0x3242bf45598192) (w 0x160606485808aff 0x155a2bdc0c90af5 0x3242bb45578192 0x53e064814e8aef))) (q (q (w 0x222349c0c90d25 0x32439340898192 0x8a606482288e4f 0x2522430c0c910c1) (w 0x3244bb49498192 0x18be064862e92ef 0x1c9a064c0c91101 0x10f427948818602)) (q (w 0x29ce1b0860494e3 0x32a53ac5431485 0x16aa53bc5590ae6 0x15fa2ccca2f0b32) (w 0x15cc0824a798ab2 0x9f420b4a7b8ab2 0x29fe21b84f294fb 0xfc408984310849)))) (q (q (q (w 0x1a8c070863e9503 0x15ec2b881049507 0x2a1e3f4867c950b 0x1752544c30f095d) (w 0xaaa545c6b70012 0x9d414b4a8d8ab6 0x3840ec4a8f8602 0x13dc23287269523)) (q (w 0x2a4e289851509f2 0x1e8a54ac4dd0a31 0x16941bb47a381a6 0x53c4744a978af2) (w 0x2a6607281d491d3 0x2a6e08a8287084d 0x2a761cf839d0b39 0x7cc0f7810b0ee9))) (q (q (w 0x1cb429a477583ee 0x275e0e389d6953f 0x10c550c0e1025d 0x2a96011828a9547) (w 0x108a553c42d0849 0x11542298425005a 0x2aae0218a4a9553 0x782556c2871399)) (q (w 0x4b2557c1c701fa 0xcbc30f4ab181fa 0xe243824ab3938e 0x2ade2318726956b) (w 0x20c55cc0fd0f21 0x2af62698a469577 0x1ada55fc043025d 0x9e414b4ac18ffa))))) (q (q (q (q (w 0x2b1605a80989587 0x153a563c6eb0dbd 0x1462564c1e509aa 0x1012565c45108ae) (w 0x1154228815701e2 0x2b36042834482af 0x1f3a567c4d503ad 0x2b4622984570736)) (q (w 0x183a0abc1570d85 0x114c0b84ad38176 0x21cc2a7417188aa 0x299436f48738106) (w 0x115c12582190446 0x2b56117853494cb 0x2b1a56bc45308ae 0x86422884570446))) (q (q (w 0x29a61978a68958f 0x231a54cc2211531 0x231e117845308ae 0x114c22b83ad0a69) (w 0x2b6e1da853495b3 0x2b762298457045e 0x29960ce845114ca 0x1adc5638ad304a1)) (q (w 0x2996330819d14ca 0x27be229845713dd 0x1d5a563c2230495 0x93a569c1c90396) (w 0x88c0ed4adf8176 0x205613c881495c3 0x20b2571c3c10d51 0x7b2416c281010e)))) (q (q (q (w 0x8bc2974ae5838a 0x269e11789a695cf 0x1742574c3b50a59 0xb412f4aeb8b02) (w 0x2bbe06c81d495db 0x2afa578c4890e4d 0x130436b8af3835e 0x384228845314ca)) (q (w 0x7dc324860f0cc2 0x22ea0abc1f702ae 0x2bde22d8af581c2 0x2b9e229845715cd) (w 0x2b9c4eb877d0d51 0x55c330860f0cee 0x2b9e0d78ade82af 0x2ba6229845715d1))) (q (q (w 0xd220abc15709dd 0x2be618782791412 0x14d257dc53702ad 0xd241cd8afd8fa6) (w 0x1fec354808304f2 0x114c3a586cd08ae 0x14fc35b80bb08aa 0x1e2a3fdc1570c1e)) (q (w 0x2b441e94aff84f2 0xc3c3fd8b018cee 0x1b5c29f86b70176 0x88c30781570a7a) (w 0x1fee57d86df0cc2 0x2c0e50185590ae5 0xca4582c1d309c9 0xd1422a815d08ae))))))) (q (q (q (q (q (q (w 0x275c11785350736 0x19dc22984570106 0x1aa4463824c82bb 0x1fdc32481f702ba) (w 0x2bec36f86610446 0x2ec29e86d70ff6 0x183c0ab853f0d6e 0x1fee06c81da82af)) (q (w 0x2bee37384d1148d 0x246c1cd87c30dad 0x55c21b843f08ae 0x2b063078ac10572) (w 0x20c4eb87ad0691 0x1984580845308ae 0x183c05d830f04f2 0x243455947ad8dae))) (q (q (w 0x183c05d830f0572 0x14fc35b87ad0d52 0x10fc36b84370d9a 0x55c3248ac109d2) (w 0x1eb626a86e689d3 0x14bc11f8a3d0ced 0x1b0c274845308ae 0x10cc36686a90872)) (q (w 0x2b0642e81570dae 0x38e071826b07fd 0x2c0627281c503a9 0x2b0636b853d1581) (w 0x2b7a3dbc39b0f6d 0xf4c1cd8535045e 0xc3c0d7845308ae 0x183c05d84e91582)))) (q (q (q (w 0x117c22e872689d3 0x2ba629f8ae89583 0x13a6274897b0d6d 0x131417f87b71221) (w 0x13a42758a6508a2 0x1ede0ab86d708a6 0x1edc4bdcae90d6d 0x57457147b78c1e)) (q (w 0x13ac48881f70cc2 0x19220aec15709d2 0x2ec3db815d0e7a 0x55c275852f045e) (w 0x25ec274845308ae 0x9c12f41578c1e 0xa6c13c86a882bb 0x17c4193803f13de))) (q (q (w 0xace17f82b90566 0xf3a193c22f13ad 0x3a41fd44e986e6 0x7240ea40e987fe) (w 0x115c1118afc8e7b 0xe6c33087b788a6 0x25ee30780bb07a6 0x25ea4f7c7e10c91)) (q (w 0x114422984c305fe 0x6d24bdc6d714ca 0x15f41cd8585123a 0x250c54983730f6e) (w 0x1b0c1f684671272 0x1a4422381230876 0x94412681830dae 0x111e30780bb0446))))) (q (q (q (q (w 0x1a462ad8597020d 0x183c05d844713dd 0x1982223c97b0cc2 0xa2c07a88c70ea6) (w 0x108c55484250cee 0xae4229843502e2 0x111c36689ef08aa 0x5c630786d70176)) (q (w 0xae61d7835f07c1 0xae2223c8c50ab1 0x155c2de42b98716 0x2260e580888b7b) (w 0x1b0e06e81a5025d 0x1b5c0b885410d6d 0x1dfe117877e82e3 0x2dc35b83230be1))) (q (q (w 0x13143f085f18176 0x1ede532845108a6 0x10d436683230565 0x130426287b70c92) (w 0x1b5c228845314ca 0xf4c1cd89108567 0xbfc2f882b30d6e 0x11442298171098a)) (q (w 0x5c630786d714ca 0xc1c14e82c707a9 0x1b7c29c86d68567 0x2ad436f464982e2) (w 0x1b36228864902e2 0x1adc1ea83711595 0x131417f85f10d9a 0x299422884530c92)))) (q (q (q (w 0x5c436f860f0dae 0x99c46183d482e3 0x15442c245f1860e 0x19260da803b006a) (w 0x2b6a366c4511345 0x2b7435b46d7847e 0x230e1cd8ad68f6f 0x244627b836b0a1d)) (q (w 0xf441e9837310c5 0x1f4040855a923b 0x13e410f85109287 0x1b7c36686b692f7) (w 0x27be04789dc8d9b 0x1b5e22984570dad 0x1adc3db8a110cee 0x1b5c35b47b78c1e))) (q (q (w 0x1adc1178ad894cb 0x78a549c7b70d52 0xcbc39f807913b6 0x11561d6845508ae) (w 0x6ac125473f8cee 0x115435b49db844a 0x299433b87b70d52 0x1f0c30744559526)) (q (w 0x12aa22ac17108aa 0x2b223dbc4af02ce 0x2a4e0418017002a 0x86428f837110a9) (w 0x114422b88c7049a 0x114630780bb02e2 0x2b4433b8ad513ad 0xe6c22984570d52)))))) (q (q (q (q (q (w 0x1144330860f08aa 0x15ba228c6df0d9a 0x230c4eb46cd8aee 0x1aa422a8a650cee) (w 0x12aa307c6610c1e 0x1986230850f0586 0x32a33bc2e5127d 0x1b5c39f46a98d9a)) (q (w 0x1adc3078ad9045e 0x115c2a5852c8c1f 0x11541cd84a308a6 0x114430783c50a12) (w 0x10620abc15702e2 0xc3c1e7417181ea 0x114e1b9888088a3 0xc3222ac37511d5))) (q (q (w 0x21c2a9430d86ea 0x183e081882c88af 0x1ade0c3818b0829 0x1b3607a80d90279) (w 0x3762cd80dd0afd 0x1b5e0198081012d 0x1b7e17682e5095d 0x217a39fc3b514d5)) (q (w 0xa041a3482d8a76 0x2662440c9430ab6 0x150429948c3876a 0x123c1da88c7847e) (w 0x24fe11f898491d7 0x4ac09781810211 0x299627c85108213 0x4b2535c4ab0da9)))) (q (q (q (w 0x12c2076c12b01da 0x1cfc32c4aa98366 0x76a564c6510cce 0x17fa565c22101ca) (w 0xe9c5054ad18e7e 0x2b5e10e8a6495ab 0x135a434c1af10d1 0x42256cc44f089a)) (q (w 0xbac2554adb8ade 0x8840ed42eb85c6 0x14c0174add81b6 0x10b4247884a805f) (w 0x19c439f86b09097 0x9e42cd80ce95c7 0x6842bd40cf84ea 0xb2c2354ae9834e))) (q (q (w 0x1cf610f873c95fb 0x2c1e29d85390d71 0x7b2584c1790811 0xd1a585c0d501a6) (w 0x123c5534b0d810a 0x13642014aa787e2 0x2c4655386d4961f 0x100a589c49d1471)) (q (w 0x2144354b15885a 0x1974553866290d7 0x2c443654b178cb6 0x11ec0784b118d82) (w 0x2c561f88b149633 0x17620afc15702bd 0x55c3b845d982ae 0x1d660ab87588ee3))))) (q (q (q (q (w 0x1cb2388c1570e21 0x55c428472d82ae 0x1a260ab868890a3 0x220a2c1570289) (w 0x55c0be400982ae 0x283e0ab8a0e82fb 0x2a7a3bac1570ee9 0x55c3d14a9f82ae)) (q (w 0x1e8e27c889282af 0x4a2449c08b03e5 0xba452941df83be 0x2c76119857e9637) (w 0x8cc118814f0b65 0x242e645b38742 0x2c8621a89fe963f 0x175a591c273068d))) (q (q (w 0x11c42024b258012 0x102a593c43b01de 0x2ca621d80ef08e2 0xa8614f82a10741) (w 0x57a4c8c2411321 0x6c5014b2b8482 0x2cb611185148037 0x2792597c4cf03a9)) (q (w 0x8842bf49e58862 0x2cbc2894b318436 0x2cd613d83469667 0x14ca531c24114c5) (w 0x21c59a4b37890a 0x2cd608881ec810f 0x1a259cc21d0499 0x1dc43874b3b80b2)))) (q (q (q (w 0x6fc0af4b3d8a76 0x2740af4b3f8372 0x2d0e2b380ea9683 0x2d16327873f0c71) (w 0x1482501c3ed1405 0x13744074b4782ee 0xeec1e18a8a9693 0x14ec2a086e29697)) (q (w 0x2d3e1dd8a8a969b 0x13f435c8b0712b5 0x296c1198752960f 0x6fc2604b518906) (w 0xfba5a9c435091e 0x242df4b558012 0x8cc0d1824e96af 0x2d6e0c380ca96b3))) (q (q (w 0x7b2435ca5910d6 0x13840f64b5d8226 0x2d86088889296bf 0xa625b1c08b0ba9) (w 0x2d9613d83470026 0x151c5b3c31707c9 0x1cb42aa815e96d3 0x10ec2368b0e8aab)) (q (w 0x5a40754b0f92b6 0xa5a5b5c1d903ae 0x105436542c38586 0x113422580f50226) (w 0x2dbe045869a96db 0x10dc50eca1d084d 0x1974346870a96e3 0x2dd6040855896e7))))))))) (q (q (q (q (q (q (q (q (w 0x1c3a5bbc199015d 0x15144174b798a6e 0x2dee07787ba905f 0x1e92249c4930849) (w 0x20c04a47a5817a 0x2dfe1d9865496fb 0x1a1428c82d107c9 0x1a1627e853b076a)) (q (w 0x22125c0c3bb0ca9 0x151c4ad4885808e 0x11b421d84049707 0x2e1e23d815e970b) (w 0x12025c4c39b0dcd 0x101c5c5c40505ae 0x22160de8884971b 0x2e3e1cf827f0691))) (q (q (w 0x29da55bc461156d 0x127c29a4b9194ce 0x1ecc32a83c31727 0x2dc37d4b9589c6) (w 0x240e48188508df7 0x2dfa5cbc49b0ca9 0xf0c5c04b7f874e 0x2e661bf8b249703)) (q (w 0x2e6e0af81570925 0xaaa5cec4850851 0x66429a4b9f9286 0x1b7c5294ba18162) (w 0x2a3613d8a8c9747 0x1bda5d2c11316e1 0x44c4d281f30a4e 0x204e40987488a4f)))) (q (q (q (w 0x16d2293c4370a4d 0x10c40a149a58116 0x16f62de84688287 0x7d23eac0b70fa9) (w 0xc741f4423b8476 0x2ea61398958974f 0x27425d5c43d1475 0x15c454e49d1876a)) (q (w 0x40e0818a78975b 0x57a53cc2731739 0x2c725cec1bd036e 0x9043df4b1d8462) (w 0xe4459e4baf893a 0x2ec61cd889c967b 0x12c25d9c3110535 0xf0c5ab4bb58492))) (q (q (w 0x1dc428e4bb78776 0x2eee06080689773 0x2e160688b850c61 0x13f429782fb10bd) (w 0x4bc2b88ae885f7 0x8640ed4bbd8212 0x2f060ca81f2977f 0x1cc60ed87310bcd)) (q (w 0x2f0e4c284750e59 0x2c662018b19080d 0x2d4a5e2c49d0849 0x55c5e24b5388ea) (w 0x11d40af415782be 0x14044718521178b 0x57a471c51d09b2 0x5cc2604bc78472))))) (q (q (q (q (w 0x85c0af44c188ea 0x8b424b8a0e842f 0x2e0444e4bc98ee2 0x13fc1c2851e9797) (w 0x29e607a8a78979b 0x25a2595c2391655 0x12745074969885a 0x2f4625087be979f)) (q (w 0x245a5e9c72d0bb1 0x2f5644e83bb0786 0x22725c3c501170d 0x1cb410b4bd79696) (w 0x146210bc51f08f6 0x2d525ecc4790732 0xcc04c4bdb8776 0x2f7605d87e08067))) (q (q (w 0x2f7e28e8baf0ee1 0x14825f0c1c90e4d 0x2e1e3b8851d170e 0x2b525e8c2fb17a1) (w 0x46411d4ad585f6 0x11ec5a387ba8233 0x5de0bb84088f77 0x2e1a5a3c1a31661)) (q (w 0x127440b43918722 0x2bc62438af0970f 0x236a5f1c0db03a9 0x31446148db8a76) (w 0xae606182b89187 0x2aca5c2c0d71709 0x7dc2934ab386c2 0x2f2629c8bc88a4f)))) (q (q (q (w 0x33a5ebc73f17ad 0x112455b40cf84b6 0x2b062248ac0956f 0x21aa578c44b15e1) (w 0x13745ca486b8006 0x1ff62a287fc972b 0x33a442c0c11109 0x9045ca40cf889a)) (q (w 0x85e3b88216972b 0x2c4e42f8b1302f9 0x2f125f2c2ef0845 0x1dc428e85210a02) (w 0x2f9e0fb85fe978b 0x2fa605b803f0135 0x7d2417c219105d 0x26445e24beb89ba))) (q (q (w 0x2fbe3f0864c97db 0x1556396883f0aa9 0x214241fc0df03b1 0x1d5424a8497057a) (w 0x9045c94bf18a6e 0x126c3a54b938786 0x26f25f9c3f1085e 0x68c2c04bf58a86)) (q (w 0x130428d4bf78356 0x2614247872d08ea 0xf8a260c4fd0a72 0x25a21bec37d0752) (w 0x2d4c39649699402 0x55a5a9c539130a 0xeec5fccb3f0916 0x123c20d82390846)))))) (q (q (q (q (q (w 0x2fee27e8539130a 0x2d4e5a980d7046d 0x238606980d711c1 0x55a5fec00904c5) (w 0x7b45ffc4e103a2 0x238a600c1130e5a 0x26a471c397177e 0x3843984c038176)) (q (w 0x151c602c3890e63 0x19343638bdd0d76 0x130626084330cca 0x150c3f78bdd0c4d) (w 0x130431986170866 0x3842fc88e28983 0x17ec30484330a86 0x130626086130bfa))) (q (q (w 0x130433d81f9131d 0x76c073862e8983 0x2ec41e948e39596 0x2b2e1878537131f) (w 0x2ec5ee864d0c96 0x1aea604c4c1180f 0x15143f74c0b8e7e 0x303e37086b9181b)) (q (w 0x1ac2551c1af1545 0x303a608c6c7181a 0x1902607cc111546 0x1962608c64d181a) (w 0x30446078665181a 0x3012604c4c11812 0x2a8c36286b90a8a 0x2f5c3b882da9547)))) (q (q (q (w 0xb6e29b8627175e 0x28b44f3837d0ed5 0x26c1c480b507d2 0xd942a28bd78086) (w 0x301c2228aa30d62 0xce41c682709547 0x86441784db018e 0xe361c4854506ca)) (q (w 0x26c01f85df04a2 0x26c01a88e2905f 0x68c0d985df071a 0x190c323863b105e) (w 0x279c1be8b54871b 0xe2405a83e9145a 0x192c1b28545071a 0x301c551864d0c82))) (q (q (w 0xf8c4f386fe86fb 0x1f841c480b507d2 0x19641b28545071b 0x301c1be86650c6e) (w 0x2de21bec4c11812 0x130639b8219072e 0xe5c27e853717bd 0x17ec2608608905f)) (q (w 0xdf61be86130bfa 0x7e43fe8bdd0cdd 0xdf433d86390bfe 0x11b419a872486fb) (w 0xb6c337433597ea 0xdf42178bdd181a 0x1306198855c85b7 0x25a6236896911a1))))) (q (q (q (q (w 0x279e3198b6f17a5 0x19541f0c31907c1 0x1024137833716fe 0x279c23d822d179a) (w 0x2dc2fa8af301b2 0x25a43708bef016a 0xfc45ee86bb0712 0xdf416d81fd0cf6)) (q (w 0xe041c98b5485b7 0x57c2608b5493cf 0x279c28c87bb08f2 0x13f45c38bf30a6e) (w 0x193430b8639085e 0xb6e1be83f105b6 0x25d40d7830f10e1 0xcd430386110983))) (q (q (w 0x184c2fd842f181a 0x1c1216dc37d05b6 0x16b219ac4fd0d02 0x85c22c85d70bce) (w 0x8b426e811b0dd6 0x17640f781f302a2 0x7be27381fd1616 0x2f4c3b884750a3d)) (q (w 0xe5c11f81ee86fb 0xb6c04a81ef80f2 0x68c44884ac8bb3 0x192c22c85590afe) (w 0xdf428f800d0436 0x71426e81d903ae 0x5840a886470c76 0x1c5c30b8bd3045a)))) (q (q (q (w 0x4c03c807d072e 0x176431b809b012a 0xdf616d84e703fa 0xdf61be87e10c71) (w 0x17665de81c903b1 0x24ea1bec0bb06f9 0x137419c86eb042e 0x46c0f8873306ce)) (q (w 0x5441cb822d0ba6 0xf14273833b17a6 0x22c2e941f18bf2 0x139c0fe81f1045b) (w 0x1a063a3861083e3 0xb6c1be81f10bfd 0xdf639f864083e3 0x1eee1268b47049d))) (q (q (w 0xb6a084c0df0211 0x10c04b41ef83de 0x7c41be81ef05b7 0xdf6021863883df) (w 0x18f459880df0ab1 0xe4433c817f0bb2 0x1034398867112d2 0xe2433a861d0352)) (q (w 0x14ec31c865115ba 0x1b5c1be809700fa 0x7c40f786390cde 0xdf602d80b083df) (w 0x9bc20443918766 0x159405f45d988f2 0x7c45688606817f 0x10dc51d41ef83de))))))) (q (q (q (q (q (q (w 0x2e94015866a83e3 0x5ec0794565886e 0x5d43964871827e 0xfc428f81ed10e2) (w 0x159426c84e101ae 0xcec21b81f70a4e 0x1ecc5cb48718226 0x11fe23f8b810a6a)) (q (w 0x39c36385d91729 0x57c0bf8b310ab2 0x7640eb80d908fe 0x138427181d10a3e) (w 0x1b640fa8beb038a 0x20411f86330d32 0x254089807900fa 0xe5c38788710176))) (q (q (w 0x1f4c0fa447f83de 0x2ec0eb81c50f3a 0x63c0af45d98226 0x1c3e3ce88a0831f) (w 0x7bc23f82190bb1 0x10dc0fb872e88ff 0x7bc23f86bb0bb3 0x11fc2ec866488ff)) (q (w 0xe4c5ab447f83de 0x217c24d817d0702 0x13f430e8509150e 0x11cc3e186788bb3) (w 0xe6c5db83930a32 0x14dc27e8baf0bb2 0x11fe23f867b0cde 0x26a2ecc1131441)))) (q (q (q (w 0x10dc60647c38076 0x7bc23f873f0cf6 0x26c0ce894488ff 0x2d8c08c487184a2) (w 0x21c405d86270ee2 0x75c0ed81c501b2 0x46608987a10432 0x1c3a448c3bb1649)) (q (w 0xe4c19a815f03a2 0x2ebc1e183bb164a 0x186c32c80bb113a 0x21c208cc1130232) (w 0x5d4375470f8ff6 0x7640ab80d90282 0x71406a84e103a2 0x44c45084fd0226))) (q (q (w 0x5d410c870e82eb 0x25404d80790062 0x20d2387c1130176 0x22840ba85d509c2) (w 0x2ea20bacb630226 0x75c5318a5d09aa 0x189c0ba82190ee2 0x5d627e81130e1e)) (q (w 0xc542f088850bad 0x228427081d102ae 0x196433180bb0f3a 0x14e427e81750c36) (w 0x4660f781190226 0x5d626c80d702f9 0x1c3e13187490cd5 0x2a7208cc73f0231))))) (q (q (q (q (w 0xec2a9829704ce 0x26c03e80810682 0x2ec1878747012a 0xce449d851e8ff7) (w 0x138c0eb8219072e 0x21c627e88a1038a 0x22c04a80bb0ba9 0x21c6089887100f2)) (q (w 0xe7c4a188f7052d 0x196a47bc34106d6 0x194c32c86630ff6 0xcec1b388710cbe) (w 0x2cc447147fb89ce 0x251612288e290e3 0x91404a807d16e9 0x1fea4b4c1d7146e))) (q (q (w 0x7bc21884350e7e 0x1caa08cc47f0232 0x11fe0738a3704d6 0x1a4c1958a570b39) (w 0xb341384693868a 0xe2406286848e57 0x2fa42f18431086a 0x25447b87468ff7)) (q (w 0x19bc05d8855061e 0x19e433a81a90ff6 0x10c4338847f086a 0x23de1c98bb68ff7) (w 0x2c4a510c00f07fd 0xe2427e853b076a 0xaaa52ec61d14af 0xe7c4a18297058e)))) (q (q (q (w 0x1d1c01d836b0682 0x19e405d8855061e 0x5d2543c6750352 0x2614493841b11ee) (w 0x13f4543853917f6 0x19bc05d80950136 0x19443fd861d14ba 0x2b4408cc1ef0232)) (q (w 0x1cb40e881f482eb 0x864124868e8ff7 0x71411688a08493 0x13f41cb824903ae) (w 0x1c9c10c89f28d1f 0x68c22c82cb0a3e 0x121454484ab0356 0xe7c1ce83710f9e))) (q (q (w 0x1a3c1e983d50736 0x181c3068601061e 0x44c5a9861109fa 0x17f40f781750bfe) (w 0x91439d41198232 0x71c0f1809502eb 0x295c32c41ef8106 0x7bc30d80831316)) (q (w 0x2b642bb468f8232 0x32c53b856f065a 0x3454981690402 0x794525873b030e) (w 0x6a40e3872113ae 0x942065c08303ba 0x23de11081db02c6 0x2ba52ec39717bd)))))) (q (q (q (q (q (w 0x86439a4a879682 0x16042e88b509527 0x12c43a381a3073e 0x86c18784ab0492) (w 0x86428f84590442 0x183420685390c22 0xe5c30384fd0a3a 0x46439d8a930432)) (q (w 0x7e208cc68f0bfa 0xe5c5dc468f886e 0x2a8e591866a9527 0x9bc15e800904b9) (w 0x2b6605d824c84df 0xa7414d82671519 0x2b6e2a88ada951b 0x41a579c0c316d1))) (q (q (w 0x2040194b138b22 0x24ce04089328067 0xe5c27f83310f61 0x38406d80c88f63) (w 0x10dc2938a3a8193 0x28ee13287988a4f 0x7740d481c70191 0x297627e8a5c8193)) (q (w 0xe5c19a8bcf1525 0xf0c3f44b2389fa 0x2d1e24287ce9683 0xf0c5a8c3931649) (w 0x106c493817d0776 0x13f430d8539130a 0x2da650f87be924f 0x108a5a8c38116a1)))) (q (q (q (w 0x4ce26c842b0266 0x2b325bac32b0689 0x17e44174acd865a 0x2dfe029806a905f) (w 0xa2a0a7c14f09f5 0x34c06b842b05ea 0x13441a144fb800e 0x2e5e01f85f4972b)) (q (w 0xaf45d2c33109c9 0x13925d4c0d501ae 0x5cc2624baf841a 0x2eba178c2f108ea) (w 0xaf4004815f04c2 0x26144d483bb051a 0x2ebe4d584fd135e 0x2ea415b83c317e1))) (q (q (w 0xcd428e8baf02fa 0x26ac48f84fd12ba 0x2d0624a8b40975f 0x5f25dbc397175d) (w 0xce25dcc4fd0482 0x211a49dc5191276 0x20743a04bbd81ea 0x147240ec1c715ea)) (q (w 0x7d45f581c51452 0x2c3c27f826e9453 0x288c3154b0f92b6 0x2bd43594bcd81ae) (w 0x2f3e32c86410d62 0x28b4246831d16a9 0x1022516c38907d2 0x2ee44c24bd381e2))))) (q (q (q (q (w 0x1c1422c8af50d66 0x1d5257ac6590c4e 0xbc624a8a0f05e2 0x106a5efc3a70f61) (w 0x30145aa4bf1874e 0x11cc5ef88db0ed6 0xe244ae4ab5956a 0x8bc1cd8a1097bf)) (q (w 0x301e1e1899097f7 0x2f12604c32b0dcd 0x2a2a607c6271356 0x57a609c3810726) (w 0x14045bd8b3f096a 0x12d621d846d09b2 0x57a280ca490c15 0xe9c4ca820f1322))) (q (q (w 0xc9c2994c158662 0x2654107815f092e 0x1c7a107c331074e 0xc9e1c48335182a) (w 0x1c7c1938bc916ad 0x792193c389123e 0x2ee4299499594ee 0x2bce1d98af2982b)) (q (w 0x1f2260bca171001 0x2cda60cc0fd04f2 0x20c4398801045e 0x290c57a86409837) (w 0x10c55086589487 0x19040d786b10c0e 0x7740fc4af58d72 0x27545aa47fd8ffa)))) (q (q (q (w 0x12341c484730972 0x12340548830891b 0xd942768c05145a 0xd945eb86088153) (w 0xaf4130448d8c86 0x20c61cd83488973 0x1efa4eac0831836 0x1c1228bc5171772)) (q (w 0x145e30b8517072e 0x279c4d48c07178d 0x145c38e851d08ea 0x207430b8a49090a) (w 0x8bc50b447589fa 0x3f45578819102a 0x11d623a864304f2 0x22ec22c8bbf0e39))) (q (q (w 0x26cc524451781c2 0x145c31c881d847e 0xf0c1dd876a8a2f 0x145c338889d13cf) (w 0x1d0223ac91f08ea 0x297228bc645144a 0x145c20d848f09f6 0x279c20d44fb89fa)) (q (w 0xcec0e384fb0d7e 0x1c7227dc91f09fa 0xcc422c8b1f05e2 0x7142698a4d07fa) (w 0x18ac28b867301c2 0x247c27e828d0c8a 0x1cdc49f863885e3 0x11d427d82f11456)))))))) (q (q (q (q (q (q (q (w 0x1afc591867085e3 0x11d427d82f10c52 0x11d651e863685e3 0x11d427dc9270cb9) (w 0x207432844758cb6 0x20762428a488a2f 0x13ec17884750a2d 0xbc6178865b05e2)) (q (w 0x2faa23ac1c50e81 0xe5c4ae44fb81ea 0x6ec0af42f185e2 0x145e3a3864a8377) (w 0x6bc36287370cc5 0x13f41cd8530924f 0x8bc12889270a2e 0x24fe1788219049a))) (q (q (w 0x279e36287310cc5 0x26ce22c89b30959 0x92c117870513ce 0x2ec2fd8219124e) (w 0x18e2493c2f1127e 0xc2c44e87270462 0x18ec323864b0356 0xe5c493493f8306)) (q (w 0x1c9c0c584ac924f 0x249c3d045638ac6 0x2f5439d8678924f 0x86427e8bd90cc6) (w 0x1c12493c2f1124e 0x12141ea83711106 0xe7c1ce8533127e 0x93411787470736)))) (q (q (q (w 0x249c10c82f104a2 0x220e49382190fbe 0xe5c0d789b30e09 0x8640d7824b045e) (w 0x249c44180bb0bf6 0x62c47448838f42 0x92c42084ac924f 0x13f410c870508b2)) (q (w 0x190417886b9035e 0xbc63d083971106 0x94412681ab1639 0x1e8629c82f08e0b) (w 0x2ec28b4841878a 0x8fc4b78ba08a2f 0x30408c8b7d0c72 0x17ec05d85170736))) (q (q (w 0x192c27e83150bbe 0x7243a045179082 0xe601c809a9107 0x24fe243827f0e15) (w 0x1b524d9c0531461 0x2cc44414a1790d2 0x1db43ad8a671582 0x117622e876c9107)) (q (w 0x28ae15589430f99 0x28aa516c32d068d 0xb042004a2b8072 0x1842162c3d5058a) (w 0x210428b8a3197ba 0x8fc5728a90949b 0x1d6c50a80f50bfe 0x1d1c05d85fd03fa))))) (q (q (q (q (w 0x29362738517149a 0x1172560c1190c15 0x2ec515445d8616 0x28ae50b86950c22) (w 0x1dda4cfc99f0ca5 0xe7c515899f0b0e 0xe7428b8841142e 0x17f2572c509149a)) (q (w 0x2b9405d83cb1106 0x285c515899f0b36 0xe741cf88410a2e 0x3843314883949a) (w 0x267c46082c4933f 0x220c22e86110176 0x15da162c5171082 0x8d42c4865b0442))) (q (q (w 0x161c19583450106 0x1a1c360850907a2 0x2cc432d445d8402 0x182422e839d0b36) (w 0xc1422c84ad0316 0x93c10c87230dd6 0x6bc34386c10fbe 0x1822182c4fd0d8a)) (q (w 0x145c182845d8176 0xf52182c2c51082 0xc2c3b682cb08ba 0xb1442086c5060a) (w 0x81c26b42c58a2e 0x102c1f88442840f 0x99422c80d90812 0x10441e84b1025e)))) (q (q (q (w 0x15342c840418362 0x134400d8348860b 0x192a22ec6e704f2 0x145e1e282f10a72) (w 0x13c10c81ad04a1 0x9bc23c82df0dd6 0x19e410b8b93122e 0xda419583450106)) (q (w 0x184427e83010b32 0x145c29c86310daa 0xb141e282f10a12 0xf441b889d314da) (w 0x6b63a383d305fe 0xb1c14b83410129 0x192c42a830f0b0e 0x18ec32385fb0a72))) (q (q (w 0xe7c1e282f10a12 0x184228bc1ad073a 0x296a2c4c5390fc2 0x8d409484ad01fa) (w 0x5a40b7858d0b9e 0x158c431859b0292 0x15520a4c30b0402 0xd1c375807908f6)) (q (w 0x188412c85e50f2a 0xc540a482570352 0x93c10c84fd0e46 0x16240d788690fbe) (w 0xe6c1cf839d0a2e 0xf141788509035a 0x15320a4c2c507ea 0xa6c007832d006e)))))) (q (q (q (q (q (w 0x9d454785a50686 0x8d20d6c58706f2 0x2bf40a5816b03be 0x17242e885a10b1a) (w 0x62c1a286e70906 0x6b412582a70656 0x1db41b882cb0492 0x14241878a89079e)) (q (w 0x13f40d780bb0c02 0x17ec30685390c22 0xb141fa83c505e2 0x1f020d6c1490176) (w 0x1cec2fe41df81ea 0x92424287cf0bfe 0x13f429c861113e2 0xe6c1e585fb072e))) (q (q (w 0xbc40a480bb035a 0x241304149878a 0x291c225874c835b 0x1b9c08084d10656) (w 0x28ba080c301102a 0x1174195856f0b3e 0x261436542598dce 0xb165e488dc854f)) (q (w 0x115a178c2750d25 0x86439d4085810a 0x1b2a22ec8dd08af 0x29aa28bc44b1492) (w 0x25322b1c4490896 0x2924423857d0312 0x3c08345898a2e 0x2a4a2c6c29b052e)))) (q (q (q (w 0x14e444e89910c3a 0x2eb4527459989fa 0xfb4244829b0be2 0xc3c13c8a49108e) (w 0x16342c98a9c8b43 0xf5414b82c70d0f 0x154c0428a2c8d27 0xa5c1358267153a)) (q (w 0x1f1a3a6c2790c1e 0x2c32043c087002a 0x1142af8551065a 0x183c14b829b001e) (w 0x10aa2afc60104f2 0x2cc4382479589b2 0x9e44ea47058b36 0x12ac16585868f83))) (q (q (w 0x6a43a381008f8f 0x182c53683d303ba 0x1d3434948158232 0x1d3613c81dd0352) (w 0x1d34187845d0c21 0x4641cb860b0c1a 0x14e45f6445d902a 0x2056041898a8e9b)) (q (w 0xc3c080445d88ba 0x7740d4855f060e 0x182c05e81490246 0x40608c845d0176) (w 0x182c08083cb0abd 0x46422e80bb017a 0x4062fe81490246 0x40222ec7c707a9))))) (q (q (q (q (w 0x17e41624101902a 0x4042ff8681058b 0x1a4a340c3d106e2 0x168618782790b42) (w 0x1a4e268833d0825 0x48c08c85a10c15 0x184430686010292 0x17fc1cd889d0a72)) (q (w 0x2b3a340c6810202 0x184418786e70492 0x4042ff84fd058a 0x4643058681072e) (w 0x8b45d047c78bfa 0xe6c27e823f058a 0x2d41cb81190f8e 0x8b608085ff0d02))) (q (q (w 0x291a162c7470d9d 0x6b42724681890a 0x2ea40af820d0776 0x217c29782fb092e) (w 0x8641468ad9045e 0x247c46e895d066a 0x13f411681190a72 0x48c2848258835b)) (q (w 0xf441e981010292 0x26c0738a20841b 0xdc40d682c484b3 0x6b608c820d07a2) (w 0x250c00685dd0035 0x83604a809b0682 0xb161ce839f0b0d 0x17761ce839f08b9)))) (q (q (q (w 0x1662106c5750419 0x16660d6839b0202 0x127c10b88bf0d89 0x18c43e787b1122e) (w 0xb1c16585990cf2 0x14241b882c5057e 0x13f40d6839b0202 0x1a4c4c68416858b)) (q (w 0xc1c10682aa8b33 0x52409182c507aa 0x6b41ce839f0202 0x227c34a420d845a) (w 0x404455820d0352 0x6b42d081ad0736 0x5260a481230202 0x524225844d148d))) (q (q (w 0x104c27e88428293 0x95c0d4825b047e 0x198c18785dc841b 0x13f429a8539090a) (w 0x194432f823f113a 0x404284820d0292 0x75a0a4c1ad0736 0xc3c22e420d97c2)) (q (w 0x14d429c84850d9e 0x1a2c11f889d09fa 0xe740a486730d96 0x4640d6839b073e) (w 0x8b405d81010a12 0x5261c08b248203 0x19bc3588a150cb1 0x28f432d41ad8c82))))))) (q (q (q (q (q (q (w 0x8b631b86510cba 0x151c2fd8c050c11 0x19143e0863884af 0x1afc55d8670858b) (w 0x8b412b82c5180a 0x2f7c08081ad0a8e 0x9e43cc41ad8f42 0x2b242a38ab4845b)) (q (w 0x6b40ee81010a12 0x5dc5e941ad8f42 0x5dc579826e82ef 0x23445c184d909fe) (w 0x1e841c481ad08da 0x2b4c376874082ef 0xfb422c845f01c6 0x1a0c3588bcf0eb6))) (q (q (w 0x196432086b30d6a 0x8c401e80c881c7 0x2ac452c81290466 0x181a064c0fd155e) (w 0x2d7c20341298202 0x3d413280d9047e 0x1fc411681fd025e 0x32433781290086)) (q (w 0x6bc35a865901c6 0x1acc35c84fd0c82 0x5dc27384430202 0x14244ea8b4481c7) (w 0x283c16285fa835b 0x190c5248485066a 0xb1607183890c2e 0xe2430487310bf9)))) (q (q (q (w 0x41c0708ac888bb 0x3fc008855b0b2e 0x279c0d7812d025e 0x2904116878b0582) (w 0x229413c8c190086 0xb1422e81010a12 0xb16071838902ee 0x17f40d780c915a1)) (q (w 0x3262fd8a170c22 0x19e20d6c2790359 0x37c348445d8e7e 0x1fc40978ac901fe) (w 0x1e2c160845d035e 0x229460c8043045a 0x142413c8a41035a 0xb1406483f50202))) (q (q (w 0x38c29d817701c6 0xbfc05a89e08193 0x116410c876d04a2 0xe244d1853b0e3e) (w 0x32432286cf035e 0x2832064c17701c6 0x1ada071c53b1772 0xcc43d940ff89a6)) (q (w 0x85c5c98b4e825f 0x7d20bbc4fd0c4e 0x1a344ea41ad8116 0xe240618684858b) (w 0x3054242850088bb 0x18241c4853b076a 0x2ea222fc1290bf2 0x303a27fc4fd123e))))) (q (q (q (q (w 0x14060808539072e 0x145c520847f1291 0x117c30c81c71532 0x14042a38231058a) (w 0x145e22f83ed0d6e 0xc9a2eec73f0c39 0x1774193c54711b6 0xb1228bc5010a2e)) (q (w 0x117c280854713ae 0x13fc19345178a2e 0x14042a388db0a2e 0x1dac107832689ff) (w 0x247c38f83350cb6 0xe2446d84ff0c52 0x83e22f85010a8e 0x2df2193c03b11e5))) (q (q (w 0x1f417e417582ea 0xa0453d42fd865a 0x81a27fc8110e16 0x167411a832b0412) (w 0x81e00285530b16 0x82604082810691 0xbf454582bf040d 0x1a0c29283c30776)) (q (w 0x2942103c22f0d6a 0x2d1c27f4235865a 0x1adc341820705fb 0x962103c66f07da) (w 0x8d41038259928a 0xfb435b893f0412 0x81e34186b502ea 0x13fa280c1cb12d1)))) (q (q (q (w 0x4142b9850104b2 0x1adc408870b0502 0xe6c103425987da 0x96424287bf0a6a) (w 0x13f435a868302ea 0x4040918659045e 0x4044eb865882eb 0x8d42ac8870840f)) (q (w 0x2c0a11ac6b50d06 0xbf212cc2791482 0x53a140c66f0d06 0x135c0eb820506da) (w 0x1f40e580771532 0x8d41cd8281065a 0x1ad41f681230a12 0x2d1a03bc47f09fa))) (q (q (w 0x410484ff0736 0x1a0c09180770006 0x21da03bc66f09fa 0x5fc0d184890ee2) (w 0x13f4103862700ee 0x5d432c81010d72 0x83c22e81010d72 0x2b8a03bc0c908be)) (q (w 0xe2438f82190e76 0x1dc32d81010d62 0xe2422b871e80ef 0x11e456a8530829f) (w 0x5d627e89a30a76 0x53c0ba872d0bfd 0x4a44d1847b0bf2 0x132c523412980ee)))))) (q (q (q (q (q (w 0x4a609485fc82eb 0x294c19c83090e9d 0x2004194832b05da 0x9e452a86f506ce) (w 0x1ad434184e70676 0x4041cb8083160e 0x30411f8836840b 0x13442f586e700a6)) (q (w 0x200452389eb00f2 0x4d43b7420784f2 0x66c0bb84e10272 0x17c38a87cf03ea) (w 0x121411f821716c6 0x189c2ea8111040e 0x2c1c27e82050cde 0x2d5a02fc101072e))) (q (q (w 0xed460a87b3093e 0x14ec30e8b3d01c6 0xe244d184790e7e 0x324094805f03de) (w 0xec14c405f80ee 0x294c2d7855104d2 0xcac22582ed0742 0x153c0d488010692)) (q (w 0x9e40ee80830c1e 0x142456480779482 0x17e094805f0202 0x18ac22e83b50e99) (w 0x40402f86b30712 0xf941798b1e8193 0x2ee406187b30a66 0x14ec31580e3076a)))) (q (q (q (w 0xe2406489a308f2 0x464080805f0d66 0x326178834880bf 0x1b42071c11b0359) (w 0x406363864d147a 0x14dc080412980be 0x17c48f8bca8203 0x6b61cb873082ef)) (q (w 0x11020f7c543176d 0x7740fc872f176e 0x40602f81010252 0x2edc325830f131d) (w 0x19342fd86390176 0x5dc33d412980be 0x1b820bbcbb700be 0x17c3098a2510b2))) (q (q (w 0x6b60d68608840b 0x8fc1cb80f51451 0x1e436280e1108e 0x2ec1e98099061e) (w 0x7e40d68bb10086 0x13f409482050e5e 0x6b65ee860a8253 0x5dc22081290c8a)) (q (w 0x290c57a41298202 0x1ac435d866f072e 0x4a6080805f0252 0x184a0bbc3070535) (w 0x150c5f742058a6e 0x81e02f82050176 0x14dc32687890dc1 0x17c13c8205040e))))) (q (q (q (q (w 0x14dc36842058252 0x816094805f040a 0x4a410285370d75 0x2d040a4412980be) (w 0x19942a1891f175e 0x2b2c331414980be 0x196432880bb0292 0x40409486650bfa)) (q (w 0x3034309410180be 0x40402f82570882 0x193405486428253 0x1b1a0a4c54700be) (w 0x8162a3805f180a 0x8142a38c050919 0x30420a4c1010292 0x1cfc33d4205878a))) (q (q (w 0x8143f7805f1832 0x524220853b00be 0x1102094c1010252 0x1afc2a28c0d0152) (w 0x40402f81290da2 0xd941c685fc8153 0x2a433286370a8a 0x2a608c805f0202)) (q (w 0x10c080c0bb0131 0x6bc43e88568253 0xbdc2504149861e 0x2fac1ae81950842) (w 0x816298853309b6 0xa9c36e87610cbd 0x217a103c44f0892 0x1b7429d8b7b0e5a)))) (q (q (q (w 0xfc4218865f0ec2 0xeb4227862d0892 0x285c11f82068413 0x1b0407088a6840f) (w 0x81e1038674841f 0x85e36a830f0ac5 0x14f436e87970da9 0x6bc25642358a6e)) (q (w 0x9a6219892a84af 0x221c18782090d69 0x81c32381131622 0x19d435386cb0d82) (w 0x1d8453486dc8413 0x2364132844f0892 0x1b745a982168503 0x191c14086b50ec2))) (q (q (w 0x1a9c2278449040e 0x197c36582090cea 0x826047871a840f 0xa06226844b0825) (w 0x19d2153c34b0e65 0x1b72178c6a7011e 0xbf622784490ec2 0x14a423d87710a35)) (q (w 0x7cc1ae872d047a 0x105413980f5054e 0x197c17e84fd0826 0xa9e226844b0c5a) (w 0x3843238b6d0e29 0x197c33a84491176 0x19d417882a70d82 0x258a153c6a7040e)))))))))) (q (q (q (q (q (w 0x104c20a827301ea 0xa9c047844d0896 0xa9e10386a70cea 0x1df41078439042d) (w 0x191c32f80bb046a 0x113c3b0420f83ee 0xbf432f42358892 0x15bc2cf837885e3)) (q (w 0x5340fe8123020a 0x41628482a90546 0x14e445f88330d81 0x21541ea86d5051e) (w 0x13f43068449020a 0x112c209827d082a 0x83c1788219089a 0x183415386750d4e))) (q (q (w 0x22fc3604105840e 0xf4c1b8828f12b6 0x14e4454839b07a2 0x414126822f042e) (w 0x113422584490826 0x2ec10382f109fa 0xd7c1aa41058c1a 0x81e4ee86b4829b)) (q (w 0x83e1a783510411 0x83c153c32f0299 0x1ad41038675075a 0x1c2a082c6a7020a) (w 0x2adc28842078896 0xbc622c8760841f 0xd2e35e85490dc5 0x2e521a8c3b307c1)))) (q (q (q (w 0xa6a1b6c94b05ca 0x2221c6c0991226 0x75c009803b038e 0x1392044c0950136) (w 0x7d21f0c0d501ae 0x17c31243e5805a 0x107620e828c8897 0x4ba1d5c3ab1359)) (q (w 0xa0c211412f8706 0x69448c444d8936 0x22cc2bd444f8176 0xeb441644579306) (w 0x117e27e851e88bb 0x11ee425802d154d 0x105a246c22717c5 0x231404c8015002e))) (q (q (w 0x1d241308354802b 0x1061898040802f 0x11ae2c085c708d5 0x101a185c30b10c9) (w 0x13dc55b449f885e 0x219c1a444d789f2 0x10fc27944f99002 0x140605b87ec89ff)) (q (w 0x36426782f10815 0xbc611181db03ae 0x145e1de83b71649 0x26f2294c05f0cad) (w 0x10e433445458a92 0x154611187408a8f 0x214c314842f1719 0x35c06881530a12))))) (q (q (q (q (w 0xcbc1f045638c62 0x162e29b8bd08ae7 0x28722b9c4fd0ae5 0x167e06b80d3000e) (w 0xd0a2eec38b0671 0xb0a307c32b06d6 0x12a42c642c3858e 0xeb451c44a988b6)) (q (w 0x1a162b986348cd3 0x1012348c5031751 0x2502349c0d701a2 0x14e441946bf9296) (w 0x11b420446c189fa 0x1bc2365c0d701a2 0x97c1ae46ed84ca 0x14c429984db092a))) (q (q (w 0x1c7e177825e8de3 0x15f42d785a10745 0x10c42e684a105c2 0x27c425586170596) (w 0x1c42a874706d6 0x1214316862102b2 0x18c418785f90176 0x162c464890a8b43)) (q (w 0x564255845b0c6a 0x17e418784a30176 0xab41f980070b5a 0x54c21e84370942) (w 0x27c430b84a302b2 0x14d20a9c485061e 0x1214299854b09fa 0x16ea1f9c22f0736)))) (q (q (q (w 0x16be02f84a18ae6 0x19dc393472f800e 0x1684204823104ca 0x116c29986290d26) (w 0xb2c39786350a96 0x12ac0d581a308b2 0x128c11783f31512 0x18b431080d701a2)) (q (w 0xdac1cd830f078a 0x17e442a80bb0e8e 0x1c9a1f9c0070d36 0xdd428685a19112) (w 0x93431686211672 0x68c0d5836b0176 0x18d2314c5f915be 0x215431485af8b5e))) (q (q (w 0x2ec18780070e8e 0x29542e646298bf2 0xca40a980830b3e 0x1fa444e83e10b7e) (w 0x1c19d84fd0a6e 0x18cc250839b0bf2 0xc3c1e980070c52 0x17e20a9c5f90176)) (w 0x186c0a986350f02 0x2a7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,119860593524871),(5,9664774160),(10,3800484196624749502471),(11,999917878961782918),(13,88859848212345678522023959),(23,7305658333200229924999),(25,391835709717291015),(28,22542136057861),(32,74962256284679070644772881),(47,16979533911),(59,463923544016216089),(66,14647106643980540108804),(67,391843405627465735),(68,3173137251242355195929),(83,936845489248256136),(84,139103523110999),(95,1824010627857973264),(100,279806489139381418887819214852),(101,3763527634444456624153),(102,1153058409979502761),(103,3689794720588882346055),(110,17614319690372888063741565640026431525),(113,1040435979809603719),(116,88255311515560969450618884),(117,10773348923201055662084),(118,88255274414892394825711620),(120,11544101029),(121,15302230181),(127,56629077106735),(128,53327991848968),(129,17614360195764928077432756408097587204),(130,7181353014),(131,1459221259950268420),(132,727939572700690847966047551493),(140,16980435031),(142,819750800968704134),(143,1035923583082487942),(144,1035927981531652230),(148,53329065615382),(151,219),(153,9261337508720391168169),(161,69823915520293541906776200),(162,8892371076209278525576),(164,508962289739964424),(166,1013431976379171014),(167,139103320858677),(169,89617781760062),(171,70126220951326327857029282),(174,126457663250575),(175,102266259734690),(184,91816603738182),(186,67627347927127),(187,53331481903112),(188,11275640973),(190,77380587633858430155210914),(199,860289795288826018),(204,131957436235919),(212,1491011),(214,126450683093033),(221,8892168410377017901201),(233,12483739827),(239,105014568083478),(247,16980582641),(248,1153058409308151977),(257,33539064520742),(258,77380107892408975294390422),(259,58830785126470),(260,1013428677844287671),(262,2150158270771006118242927549726764),(263,2535603291981519605144082547425326),(265,124258908332187),(266,563017031214342189),(267,16107004001),(276,37480611392548597437677612),(278,463918594938707993),(282,8389484597),(283,1085494518957400233),(285,824256600089084054),(292,76473782453516195873660961),(297,1097795),(299,62129789829161),(300,2089330851720393778252733109813252),(302,13221773446),(303,126457663250566),(304,14161297542),(305,1859718),(308,136905372786904),(310,1648379043718479918),(311,125908712800453),(312,15302492357),(320,7181492294),(324,126458200178887),(325,117661570228358),(326,15436906723),(336,192420978090061),(339,123709958054086),(341,15053020595190753755202),(343,13758644358),(345,53331481591816),(346,13892862086),(348,15101255888),(349,14698168454),(350,119860593524899),(353,6241755206),(354,77379738421528767641321497),(365,2751668246),(373,62129655373895),(376,1044961020785696821),(381,140754468593854),(382,16912310325),(386,1463706163987136516),(389,508967237811183693),(390,563003284902903825),(394,1139548152262303761),(403,55530035027973),(409,120411020517574),(410,140754468700333),(421,9482761497890326970464),(424,8302025743848468381841),(425,14966907031),(429,8523395679932774629526),(438,463918595811434566),(446,8191286718314249896081),(454,67103316034363518663991304),(455,9445818456959444689056),(456,8301967182756507205777),(465,1576312102623821902),(469,77379554463065167384281233),(498,7342659925882862485639),(503,11275386920),(505,1116982325369643071),(525,1153058959735447774),(526,128108407316679),(547,122407539720160235898421252),(549,139102583545977),(550,1044962122311327951),(551,563003282755493913),(552,62128917299292),(553,20771337609745775726571586984662646828),(554,68725986926624),(555,14610384314611676856352),(558,139103322169534),(559,139104060407996),(563,68726255132717),(564,13429734148748914294828),(565,307042076882518952194490089516),(570,806199862663487529),(573,132506655170695),(575,6778429445),(576,1135039063399170220),(577,1648378493358686254),(581,633898146676441616215547707565),(582,562979093835259945),(585,8892375605650314879142),(591,9187519006130528878756),(592,139099160756310),(596,97927603583770076916531249),(602,633901773933556344464017268898),(604,981900731069595782),(607,77380144857964065217847501),(608,9187519006122944765993),(611,9445818460808339390640),(619,37783470270965980770877486),(628,563003286044237904),(633,1121523865061089449),(636,9445858922276820926486),(637,1130507972356784167),(639,1121528812863414441),(640,32988100501521),(651,122609976574004),(659,1121523313090568342),(660,139102583201844),(674,1121528813870391512),(675,9187564042126802583720),(678,1751936540138848260),(679,391858252256043033),(680,563005482315694121),(681,1787965337157812228),(682,67102135271651103980306577),(683,1751958533056086060),(684,1823994134176776196),(685,1842008532686258180),(686,1126024165750956215),(687,31133049948863736154619920),(688,3318025),(689,75264487748587179219525673),(690,75264155684703895750516887),(692,3252517),(694,3350821),(696,3252519),(697,16980304035),(698,3350823),(699,1769972931565568044),(700,14352044320389790793794),(701,1783483730447679532),(702,14499618272979467206722),(703,1819512527466643500),(704,1842030525603495980),(707,37480611536681379444654146),(708,4665231538542250625440836231987266),(709,9335174029561080299694),(710,1459221260218761286),(711,1097835),(713,3252549),(714,3318085),(716,7423639244638767145151218621988934),(717,14942340130748496445506),(718,14610298737421724516418),(719,127558852722851),(720,153825576576377935648053573835921901862956),(721,3318109),(723,3318111),(726,15301918820),(727,89619191267449),(729,262472306053458110235267227692),(730,16912531580),(731,16107225200),(733,14362394710),(734,277331515939669825596911108140),(735,12214911030),(737,3285357),(742,15436136550),(745,1097752),(746,15033483360),(747,1097780),(748,70126220951341721758015622),(750,123709555359940),(755,59380406329385),(760,454917444944371744),(761,68727060865041),(769,1031448572636463213),(775,51133398310982),(780,5839020087),(783,69521425955105635693084806),(785,563005483322351657),(791,262463237818372264577114095620),(798,262463237818372264577114382342),(804,18610530701354691351287750754771795977),(810,1117012568181407864),(816,563017031214809165),(820,139104194666711),(821,8560329705973257527465),(827,6375989316),(832,131398552535127),(834,14429741180),(835,2150183035314890539879303909785666),(836,6789226075725002719382),(838,126449676247092),(839,1121524415823552694),(840,120410349338787),(843,62126567981073),(845,16644096120),(847,1085491220020134095),(852,262474118076930293647676858374),(859,56631426015279),(863,56631426146372),(864,139104396026044),(865,55528357437448),(869,1139543212245418147),(870,6789194545577391874085),(875,47831507476487),(877,5192923331761425261497770068082898),(879,62128782958640),(883,56631157776466),(884,463924093772251215),(885,139105000063164),(886,108308808261640),(887,972895731106570438),(888,633898146381248673390049542278),(889,463909248217432086),(890,56631157776406),(891,1071984270166614182),(892,9335133490567028867282),(893,1677901841),(894,67624126308374),(895,123710025072692),(896,51682885394454),(897,34088551882774),(898,18777495598732707710884514905230524448),(899,139104932954332),(900,1062970466660974644),(901,60480052568134),(902,32040039506532928642973762),(903,8560329682331811201158),(904,9445818460257979302050),(905,139104932921560),(906,101167352037526),(907,101167352135830),(908,9335137996365948010692),(909,1013428677844287638),(910,140754468831420),(911,126457864577158),(912,3691421732),(913,626473224678613065226743316512),(914,9335174030110769250472),(915,262470492037476332793191841836),(916,1085498914319466658),(917,15302533317),(918,105015642783906),(919,16979878009),(922,16980385980),(923,55529364168745),(924,563012082607030325),(925,4026982453),(926,68723436593188),(927,16980385975),(928,454896551270432809),(929,68725651243061),(930,9224444015615572066342),(931,62128917299232),(932,13355991174),(933,130857454854370),(934,1139543211775852706),(935,13221101638),(936,6510329873),(937,34088551882790),(938,140754468847838),(939,2150190453584585897409895756611588),(940,76171182117838041390874820),(942,130299711848496),(943,67102393575601130919706694),(944,68727664902197),(945,91812912316438),(946,563012082606932009),(947,32989040255012),(948,11990861078954968186946),(949,1026940575633997924),(950,62129655382057),(952,139100905914530),(953,463926291520200745),(954,75262642858011976906588310),(955,62128917282848),(956,1085494519158726825),(957,9445818464106941382829),(958,140754200363223),(959,105011749494816),(960,563003283896442905),(961,138000387637410),(962,68723033899040),(963,563003283292422169),(964,508960088904769561),(965,43985163067417),(966,896278454763593753),(967,423386198426705945),(968,30240126844950),(969,68727664943149),(970,1130534363857469606),(971,563012079385387040),(972,38487470710809),(973,5839020054),(974,10133700633),(975,563017029805252677),(977,563003834994483255),(978,6510313489),(979,1044961022798503973),(980,7584096323),(981,563009333827764284),(982,56631157776435),(983,141303955292272),(985,14765744338),(986,936845489248239752),(987,62129789599789),(988,92368640614409),(989,14905478176593488027680),(990,247715573369208839),(991,140754468847806),(992,1152978135294599193),(993,2147688453),(994,391843407506751513),(996,391851654179504153),(997,47833453846550),(998,22542136057878),(999,137454927200439),(1000,454892702174330905),(1001,12818284576),(1002,62126433706001),(1003,7674638263316085088398),(1004,12012978229),(1005,855785096552300595),(1006,53332622442513),(1007,62126433837088),(1008,2751725593),(1009,15973728443),(1010,1080917243057307680),(1011,9482747903526413172768),(1012,139104932970718),(1013,563017031214735452),(1014,32988100558865),(1015,140754200363233),(1016,26391030841369),(1017,8560320698774472663204),(1018,59380406312996),(1019,4612194978515151822873),(1020,9445818464106941358256),(1021,6899906536868322492566),(1022,1139547610023264311),(1023,60480052420678),(1025,62127104794641),(1026,1044962122512515238),(1027,1121523316177813670),(1028,69823804902881143901438114),(1029,8302007728900404797638),(1030,118761685827734),(1031,140754267414718),(1033,896317493198864546),(1034,53332152868889),(1035,8781695141208258961583),(1036,495452588557656105),(1037,67627347927110),(1038,131398552559703),(1039,9445746394417134698656),(1040,77380144799408473029337248),(1041,9445746397715938082976),(1042,563017031214735420),(1043,1071983720075149383),(1044,1121523316177961144),(1045,62126970576913),(1047,139104932913176),(1048,122601385541654),(1050,1044962122310688903),(1052,140753462124734),(1053,136904097587350),(1055,29140413915141),(1058,56631627399206),(1059,56631627538470),(1060,62870636653088117823225992),(1061,132506655170758),(1062,9445818455308029493410),(1063,1153043558652370966),(1064,1153043562075881634),(1065,563012082606710825),(1066,62128917282841),(1067,62128917086216),(1069,968389381894357087),(1070,140754200223928),(1072,14647012062339038109700),(1073,123314603042287727034376258),(1077,10847144930335655264275),(1078,34088551653395),(1079,1117015317564457080),(1081,391851654649405465),(1082,37480611545690227966836802),(1084,463924642386993193),(1085,1139547059999326328),(1087,508962289739964441),(1088,1012666085185398941849200246788),(1090,95119098388615),(1093,563012082607079492),(1094,499952890321428512),(1095,8389484636),(1096,122609372594228),(1097,855785096552431751),(1098,68725651243067),(1099,68916667433457500624855065),(1100,508963389318750249),(1101,136353871487096),(1104,100617260679318),(1105,139104396099806),(1106,548905),(1110,1135025315879510140),(1111,30239858483222),(1112,68725651152941),(1113,8389361723),(1114,68726255394893),(1115,53332622934041),(1116,56631627227183),(1117,59380540940324),(1118,56631426277455),(1119,59380540940356),(1121,132506252443793),(1123,1085498367181308087),(1125,76171551124778208997392574),(1126,53331616120840),(1127,53330877554705),(1129,454889953395154949),(1130,91812442480648),(1131,13221798022),(1133,139104395993295),(1134,139104395952316),(1135,2271899778577775274351287710793772),(1136,132506722295971),(1137,32040260759361126771572742),(1138,121510397182038),(1139,981902380337037398),(1140,3910993502292410744876),(1141,132506655137975),(1142,43985028849689),(1143,68723436609568),(1144,122060220711062),(1146,56631627382820),(1147,3557138464),(1148,463901000940683272),(1149,936828446616682632),(1150,53332488609824),(1151,136905372786910),(1152,9445804950009457393862),(1153,1153054010657570978),(1154,53332622827552),(1155,136905372795095),(1156,118209849516210),(1158,122602056712224),(1159,1126021966526472382),(1160,68726725271643),(1161,999917328869679127),(1162,8523368657784918950023),(1165,9445858997602965242062),(1166,1010196855158174857030877593632),(1167,140754468872397),(1168,563012082607071273),(1169,7674638264415596716172),(1170,8892267488468502978700),(1171,4095654600562530762796),(1172,6493974569610130817159),(1173,136905372795096),(1174,110620808023233943598080039),(1175,53331616104480),(1176,15089670863666976956420),(1177,47830903496711),(1178,463926291117498400),(1179,563005485335814212),(1180,68726255534157),(1181,77380587633862830148223186),(1182,655427),(1183,508963389520404559),(1185,15089828501747556081668),(1187,56628540227631),(1188,144296838723706290810476723457673614475268),(1191,8449626711987856973988),(1192,68725651431484),(1193,131407277514886),(1194,136904298913976),(1195,563012083211083824),(1196,122601385640006),(1197,9445872513900143747292),(1199,131404995559591),(1200,1139547611097399480),(1202,62129319985231),(1203,136905372786872),(1205,136905372770488),(1206,1121526065091354820),(1207,100616589467688),(1208,9187519006128649724039),(1209,855785096552300583),(1210,136905171460325),(1211,2150168177918503742550628370685956),(1212,563012082741321796),(1213,68726724976693),(1214,436899747497435168),(1215,563003285842878496),(1216,563012082338471968),(1217,68725651120160),(1218,139104396042430),(1219,1126026915805282482),(1220,15053034108739421585474),(1221,6509764630),(1222,1648379043718479911),(1225,1139534415280095428),(1226,16948995721480035981189144502956244996),(1227,8302034753247350751377),(1228,8892344075504718184593),(1229,1153052361591742654),(1230,1153054010859184318),(1232,15906177189),(1234,138550747259004),(1235,140753462108223),(1236,140753663287486),(1237,16980517039),(1239,139104932839614),(1240,68723033915428),(1241,8191210153272293859463),(1242,1040450275608510671),(1243,77380144857964063606808745),(1244,131398552535110),(1245,136905372737720),(1247,1153058409308528856),(1248,136904768757976),(1249,122060287959238),(1250,999917878962176135),(1251,136904097587335),(1252,4612240016713468903485),(1253,72846340682231216505757705),(1254,999917328870719623),(1255,1121528813937500375),(1256,140752589652184),(1257,6308945987),(1259,391847256133115929),(1260,8191322758109539254407),(1261,68727060545581),(1262,15101255830),(1263,1153045214564843680),(1265,9445746396616225120464),(1266,1040457421158686884),(1268,1013431976714764496),(1269,7584202769),(1270,999919528296767623),(1271,15101255863),(1272,62129789599785),(1273,4027015221),(1274,483381),(1275,8892253978219376681096),(1276,130856783372411),(1277,1328623470175174702),(1278,68727060406304),(1279,1085495069048881318),(1280,12684951717),(1281,88859848225856477404135430),(1282,1040457421293019305),(1283,563017031214538822),(1284,3579091732649788776471),(1285,119860593524760),(1287,9445872507299181199522),(1288,423386197889835033),(1289,130298906689572),(1292,136905372795064),(1293,1130525566690705558),(1295,131399223705680),(1297,136905372786914),(1299,4169428084752130580505),(1304,131948912320553),(1305,122609573044256),(1306,53330340872217),(1307,55528894382085),(1309,108306593292313),(1310,463926292795285545),(1311,47833453633555),(1312,56630687506451),(1314,75264081708555524902273188),(1315,60480052543575),(1316,60480052568151),(1317,47832447000584),(1321,32040076422541273222185026),(1322,56630687973398),(1323,139103724904610),(1325,1648378493358686247),(1326,140754468790434),(1327,1157556511042060466),(1328,563012082741321764),(1329,137454457438383),(1330,68726724984891),(1331,62127776063527),(1332,139103322169540),(1334,53332622811168),(1335,1139547611097530584),(1336,1121522215793647785),(1337,136903760986136),(1338,1139547611097129129),(1339,252559716987521837668862312452),(1340,1044962114592628775),(1342,56631425810439),(1343,1121523315305275561),(1344,1071983720276615337),(1345,8412679160296561352741),(1346,262460819745340580137078677510),(1347,67102393535080832861208718),(1348,62129789739056),(1349,1008926177124515936),(1350,17614319690375608294463698737041571844),(1352,55528894382121),(1353,1153060609606402210),(1354,1153060608667254963),(1355,32040076413534073967444034),(1357,8560329705974398263431),(1358,119687567288493311217205314),(1359,9224444015624163000482),(1360,454892702644117512),(1361,574474002033251765351130742806),(1362,117661570228361),(1363,132506655170726),(1364,62129655382033),(1365,47832447131673),(1366,1040453574143393927),(1367,463904850171043881),(1369,1121522765952377038),(1371,309519165997544756919495245870),(1372,463901001746030614),(1373,3800421122591875735577),(1374,60480052453427),(1375,26391030824985),(1376,139095066730520),(1377,56630687957060),(1378,88512363937800),(1379,68723637919792),(1382,51682885427219),(1383,5570527285),(1385,2150190453584401461496005454520324),(1387,8389492795),(1388,53330475188249),(1389,2068969203979667413389927084244996),(1390,3557138473),(1391,53330475089945),(1392,8389042212),(1395,508960088367898649),(1396,14610330271413866733609),(1397,1652879341253935148),(1398,126457663250599),(1399,90713736257586),(1400,279808000370424893023302664236),(1403,4612194981816908029993),(1404,4169428084752600719385),(1405,60480052510807),(1406,13429788191944442880044),(1407,463918595744014361),(1408,9224389965823309422628),(1410,1126024165750948022),(1412,8707894651363544858765),(1413,104465954168995),(1415,77380587593330983257620649),(1417,1747451636101980164),(1418,1085497268072390852),(1419,747659117640581172),(1420,9335097462319832662184),(1421,32040076422541273087926338),(1422,1819512527802261548),(1424,1085494517078237350),(1426,119860593524788),(1427,1085493419445690537),(1428,1085493417432424617),(1429,12819202210),(1430,68726725247029),(1431,67623992074276),(1432,1819512527668027438),(1433,563000534983155748),(1434,7010591510958326489223),(1435,140752388079727),(1436,68723637968928),(1437,6494042131851214160008),(1439,1085469776657326242),(1440,139104932995279),(1441,14315123785353289572356),(1443,137453853139055),(1444,140752589406387),(1445,123160269258848),(1446,141302344679536),(1448,139103053660212),(1450,981897982156013608),(1451,981897982156128310),(1452,62126098341920),(1453,10847144917140509089798),(1454,8523251547150365376681),(1456,855785096552456327),(1457,123157584470112),(1458,47834259292167),(1459,77380144799411771899764896),(1460,9445872480906203988048),(1461,10773348928149529100292),(1463,136351724003448),(1464,75264155684703894810968198),(1465,1035888394213449780),(1466,51683154124822),(1467,72544367756494956485935258),(1468,139104932823228),(1470,47832447057945),(1471,7674566190327542120583),(1472,136354408792184),(1474,1139536611148849264),(1475,1044962122512392367),(1476,122602459422802),(1477,623994323909329235073576566948),(1479,463924093772226582),(1480,2292164849161604518157858751168516),(1481,16778911919),(1483,1116971880478351369),(1484,1013431426019328052),(1485,596757225156504618829234905250),(1486,837766848812695697),(1487,2150158273491163044391430960373764),(1488,75566719199019676841803926),(1489,279806488954918483400289959984),(1490,137454121869490),(1491,77380144799410672119685280),(1493,1153058409173934249),(1497,53331011706888),(1498,508966136889974817),(1500,1153060607593275554),(1501,792713258540826760),(1502,91816133959767),(1504,8818399452329718177942),(1505,9335137999114860945570),(1506,9445872508950931685538),(1508,1139543209560957090),(1510,136905372229734),(1516,1153060609606852813),(1517,1004415980292866088),(1518,6509895705),(1522,8781695141208057848015),(1523,1121498023382663192),(1524,204817),(1525,1130507972356915350),(1528,9445858998152788189403),(1529,136904701681871),(1530,1139547611097522392),(1531,1842034377115516977),(1532,348489191548201966848297795505104807600290),(1533,1004407726102994969),(1534,124809201172684),(1535,70126220757667695589400738),(1536,70126220762173494240026786),(1537,6509764616),(1540,56631157809239),(1541,1139547057448484960),(1545,1139533865859792992),(1547,77378262682007271071334422),(1548,463918594066292761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506856,get4 s2506856 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506856 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3543a58a5f0ef9 0x186a1f0c32f01ae 0x1c21b83ef0ac6 0x18ac25183e10d0a) (w 0x16b21f0c15307e6 0x2dc421783ef10fe 0x1c31583e10b3e 0xfcc2fc80d701a6)) (q (w 0x2e3c38240d782a6 0x1884119808312fe 0x2ec30d89810c5a 0xfcc2c586350bf2) (w 0x10342518153045e 0x2c2a0acc15901ae 0x185c0ac85bf03ee 0x17e400382790f12))) (q (q (w 0x35c0a983f3045e 0x1ac05180ae82b3 0xc401f800b0182 0x9cc38f82f90536) (w 0xcbc1e08ab306aa 0x16ec2fc830f06c2 0x8bc1f9800702b2 0x1ae06b840d02a6)) (q (w 0x1a42051ca1f0855 0x1e0206bc2b70562 0x1fd451b4153845e 0x88c30d40e781ce) (w 0xd5621789c082b3 0xf7a1f0c2cf07c5 0xe2c4e843f3876a 0x189c2b1c53f06ca)))) (q (q (q (w 0x23c450458b80d6 0x18a606980d50b3f 0x18d4111873b0b7d 0x2c6a315c00700be) (w 0x14441a3836b08c2 0x133c26a87010a26 0x7d403c862d0c42 0x88c31580d5047e)) (q (w 0x1a6c2eb805f0c6a 0x1c069806b0b16 0x17c31a822303ae 0x1c2c5869b0bae) (w 0x1cec31485be80d7 0x15cc31a8223000e 0x1c2eb806b0b76 0x9843a4814c80d7))) (q (q (w 0x282a0a6c3af00d6 0xaec0a68a8b0176 0x15ce03582af056a 0x2543a3807910b5) (w 0x174c03582610e92 0xad40a68a8b0ae6 0x15ce03582bb055e 0x1daa2c5c4370e1d)) (q (w 0x10f43ac46038c06 0x18a63e285d28c43 0x2dc42df80f5038e 0xad42b988e70b16) (w 0x1ac15785d70576 0x2ef438a462b84c6 0x173404185bf03ee 0x173452a8a0b00f2))))) (q (q (q (q (w 0xad42b988e70c56 0x142431085ad0576 0x98c035825d055e 0x2e2448d462b8946) (w 0x173425184fd0a6e 0xad42b988e70232 0x16d403582bb055e 0xd944c9462b8c56)) (q (w 0xd942ee462d9516 0x154c01a8a8c8d0b 0xcac196839f153a 0x13441fd826b04ce) (w 0xcb6187845b0dea 0xcb419fc33f07a5 0x94c2c785d30176 0x2a2c187857311ce))) (q (q (w 0x98c31085ad0d0a 0x98431585b50946 0xaec15782b504ba 0x3d4314432d80d6) (w 0x17342c58b710b7e 0x15cc4738263065a 0x1ac15d82af056a 0x1bd2196c62b09aa)) (q (w 0x174c1cd80bb067e 0xc3c27e85371236 0x4642e6862b0946 0xad42b988e7065a) (w 0x18b403582bb055e 0xad412e82bb065a 0xcb60358261055e 0x1ac130825d0d09)))) (q (q (q (w 0xfbc2f385d687f7 0x174a2c5c45b065a 0x10bc2e682790f12 0x162c3b587590bcf) (w 0x97413184a30a12 0x15cc47383fb1516 0xad4157832d07de 0x2c622c5c06b0576)) (q (w 0x162c2da80a90bce 0xcb41f783fb1516 0x15cc473825d04c6 0x1ac15d82af056a) (w 0x20943018760865b 0x75c0ed84cf01b2 0xf1403b43fb8446 0x98c1fd85d68b17))) (q (q (w 0x239c02f85b504ba 0xaec15782b50ae6 0xcb6196869b00d6 0x10ac21181130889) (w 0xcac488834287f7 0xc3c1ce83ce8bcf 0x18862858bb48c07 0x140c2828bf90845)) (q (w 0x106c247843509b2 0x13341a346298a82 0x18b62818ba48c57 0x1a461f686b71269) (w 0x962349c0bd0fd9 0xf5212cc03b006a 0x6bc54446b786ea 0x10e423784028e0b)))))) (q (q (q (q (q (w 0x1c3e111876688df 0xd22398c1af158d 0xdc45994733873e 0x1d6e02188f88eb3) (w 0x202a3b5c0430719 0xe5c19c476f8506 0x1ec61c38ba68f43 0xa44147890d0719)) (q (w 0x5bc0b382508523 0x5be01a87bc82cf 0x127a083c2c1020d 0xee4137449f87e2) (w 0x1f1626589c88f7b 0x1f1e0b2816303b5 0x822263c541098d 0x20ea104c36309b6))) (q (q (w 0x2554104853103d6 0x2c92104c3ad0a7e 0x2c921b1c31f0632 0x116c25547ed870e) (w 0x20c34684f88feb 0x199c29b84fd0bfa 0x46432e4801881a 0xce2400c6671002)) (q (w 0xedc1378b250726 0x199c29b89af05f6 0xd62405c32f06c2 0x8240f586590f1a) (w 0x202c31b85fd03f2 0xd8421c843d0cc6 0x14dc42e877d065e 0x8440e9478d8cce)))) (q (q (q (w 0x7e421b828d09ca 0x14dc42e877d09fa 0x8463c6832f0cce 0x7ac272841d06b1) (w 0x1df427e821103d2 0xd84333853710ba 0x24ea0f4c78d065e 0xbec1db8b250726)) (q (w 0xcbc3c681e9135e 0x199c29b84fd06c2 0x20c3ba865083d3 0x464346834900f2) (w 0x2d4419a80a90bfa 0x186c4d782fb0736 0x7a432b86670a6e 0xd6630d8bb88423))) (q (q (w 0x2d441e1881d0fd1 0x14dc08c865d06b2 0x196c33381e90cae 0x20c2fe42118422) (w 0x107611f865086b3 0x7a60f488010cad 0x14dc5a8823f05f5 0x26bc17d889089cb)) (q (w 0x1c2419a84790e5a 0x8440f4865109ca 0x199c29b861b09ce 0x84610c87de83d3) (w 0x5a23cc3610cad 0x80a1adc35b011a 0xc7459244e594ee 0xe941b14709862e))))) (q (q (q (q (w 0x1fb21d2c3e307d2 0x31c1d2837f0756 0xeae2f981e8874b 0x196c1d583a50bc1) (w 0x10f410481f8874b 0xf8a104c3a509da 0x30c410838f1732 0x8261048663075e)) (q (w 0x198a1d2c8390e95 0x211432d43ab8fd6 0x69e0d384b087d3 0xac419785171389) (w 0xe5419c45178bae 0x145c592826f0be7 0x145e19789b5065e 0x10c42b80bb0521))) (q (q (w 0x198c19786370f12 0x145c2fe835f0cb2 0xfc454d85d68523 0xa4614885178862) (w 0x10c09587a70531 0x2c5c42580f504e6 0x128c1f8840d07ea 0xa4428b8637085a)) (q (w 0x27b412f412b8bfa 0x23c1ae42918666 0xec01a85528667 0x1d8e26a87628a2f) (w 0x1dd6425847b0515 0xe2c3c6c8550cb1 0x1e9e2fe866306e2 0x1fa63d3837b0e11)))) (q (q (q (w 0x1782400c0bb07a9 0xe0c592831b017a 0xb3c1b882ff07aa 0xb3e3f486590f4e) (w 0x10723d3cb770a69 0xd844e1441d8106 0xaac0d589308fd3 0x25943b284b10022)) (q (w 0x116c45d88bf1272 0xef4451476587da 0x1c241ef480b892a 0x204629c891e87bf) (w 0xb3e1f382cf07c5 0x1d221f3c74f0671 0x245240ec7e9138e 0x14c2eb482d811a))) (q (q (w 0x20de0b2824e9067 0x14d241cc05300dd 0x1f3431b483d943e 0x5f40cb87549083) (w 0x161a0cbc4fd0a62 0x147c22c84ab05da 0x194c1178ad90432 0x13f415f83710cbe)) (q (w 0x199c3a3836b061e 0x30405280ac85db 0x116422f809500f2 0xbb429a84850956) (w 0xdc418783150bc2 0x204433184fd0782 0x196405d85fd0cce 0x186c33381970a76))))))) (q (q (q (q (q (q (w 0x2961e083710bfa 0x196c09581991775 0x12145ce84ab08b6 0x186c29885330a0a) (w 0x13c02186370062 0xc3c1c6803f0bc2 0x2ec19786630782 0x1682056c0a50bfa)) (q (w 0x2ce44ed850d0346 0x2b41178ad9049e 0x2ec1b9830f0e8e 0x197c32986590a96) (w 0x2943318509057e 0x27140a640a58bfa 0x198c052832f06be 0x29630d83c1103a))) (q (q (w 0xdc41af854107bd 0x9c03640ad8782 0x70c1ae8321009e 0x18dc03c80310bc2) (w 0x1f8404a809b17d2 0x2b432c80bb0bae 0xf042fe832f0562 0x4bc59240a5814a)) (q (w 0xcbc4e680a5050a 0x2a7a052c5d70782 0x2344ec40ad8e52 0xa1628b859c829b) (w 0x822176c37b0fd9 0x196a104c9550a7e 0x7e421e843f0756 0x14b429984f503d6)))) (q (q (q (w 0x7ae0f4895309d6 0xd84052892b0fc9 0x7ac3f384f08757 0x82432c80bb0756) (w 0xd843f489c71076 0x7ae05285fd0cca 0xfb442286cd07fd 0x10ec21a865b0cba)) (q (w 0xc414a82098c6e 0x8221d5c0990f9a 0x82614c80310086 0x9cc10482950135) (w 0x198c05d84bd07aa 0x8262fe80a510aa 0x1e404c82930755 0xcbc25e820906ba))) (q (q (w 0x215433180bb07aa 0x14d2104c5fd014a 0xb8c1b6434d869a 0x82c0b9818e85c7) (w 0x1e4c267848c82e7 0x360068720831f 0xd4c0fa420b8136 0x10d408986f70852)) (q (w 0xeae58482de86db 0x6a1efc40d0b11 0xffe1a4834309a2 0xbd614582f5121d) (w 0x16da25ec05f0d39 0x1ac31844eb865a 0x250c19583468a3f 0xc0c2c885970af2))))) (q (q (q (q (w 0x1e2c00881070612 0x16260d78799157e 0x222d0c5051011 0x2d222dbc49b0c5a) (w 0xb7c1ee88a1047e 0x7f40f942df870e 0xcbc1ae852b0c5b 0x10ac40382df06ce)) (q (w 0xfc420481790236 0x22c004826f140a 0x744071417989d6 0x5e423e815f0e5a) (w 0x46c1f8842b093a 0x5e628f84eb0012 0x57a16fc26f0805 0x27945c380ef0ff6))) (q (q (w 0x7f438a452b8862 0x46c015826f0a56 0x13ac0bc851f06ca 0x127c4d0896c8d3b) (w 0x1a741b3852704de 0x13ac0bc802b050e 0x17ce27185f282f3 0x1cb40fe847d12d9)) (q (w 0x9bc2f981f51026 0x5e4004811b0a3e 0x14aa0bcc4eb0056 0x147c015817904de) (w 0x2d520bcc4eb0236 0x199a1bdc37b070e 0xe1e32d86631116 0x11f626c850502ad)))) (q (q (q (w 0xd1c139828f0145 0x10041fe84d107d6 0xa3e0ac8ad88147 0x1006422898d0e15) (w 0x277a295c0c71331 0x15041da800b0646 0x93431380b5016e 0x1cbc31a8159051e)) (q (w 0x1c03586310bf2 0x114c1e94323845e 0x792229ca6d07a2 0x65a318c1e316b6) (w 0x26e429a453b8a76 0x209a34ec4f50996 0x27405746cd87d6 0x1ae0358b84813b))) (q (q (w 0x147a057cbcd0a3d 0x1b2c28f472991c2 0x1f961c48c128d97 0xe423f3c3b51695) (w 0x1ac25a4391818a 0x11ae224846a80d7 0x155225ac4d90b41 0x9d439945558182)) (q (w 0x96602182588b43 0x32222bc88f08ad 0x48c02040c993a6 0x15042818bf08083) (w 0x1fa6396884c8e67 0x10923f6c3230e59 0x63626c8783031a 0xac415681791409)))))) (q (q (q (q (q (w 0x14cc0ef84248563 0x13dc1b5851283bf 0x204e1d689c48ff7 0x207a413c439139d) (w 0x57a1f0c3af07c2 0x207e27081d1164e 0x2a1a375c7710dd5 0x1bc49281c11656)) (q (w 0x20ee02f864e80df 0x210e0c3818b0831 0x41e14d81070531 0x121420b84fb0f9d) (w 0xea61d4882289f7 0x1dca411c03f0bed 0x3f4379484584ca 0x216617a88088de7))) (q (q (w 0x27e281809f0f4d 0xe9629e848f0749 0x1e9e28183bb0a61 0xd32043c013010d) (w 0x218c35b434d92be 0x24741cf839d0556 0x166626885988d6f 0x21428789f90ca1)) (q (w 0xa6c14b800f0592 0x172c2be8375060e 0xe6c329865f0b92 0xfa242dc39d073e) (w 0x1c5c07a81fd164e 0x13743c18beb0a7a 0x8fc3e7853309b2 0x186c2fe854f0ca2)))) (q (q (q (w 0x5fc13c86630736 0x18da1f4ca5500f2 0x3e432d81f5103e 0x121420c8a4901ea) (w 0x198c30d817f07d2 0x207c0fe40f984f2 0x3d432d81f50e2a 0x121424b84191492)) (q (w 0x295403c84e70c36 0x9e42a78651047e 0x5c45f543e98bfa 0xfa442d87cf04da) (w 0x194403c823f01f2 0x199c331854f14aa 0x17f413c833b0a52 0x5da07cc39f0736))) (q (q (w 0x17242e5857d0a2e 0xe7c1ce80f90b32 0x290413c86530cbe 0xf3445b40f98bfa) (w 0x16742b883ff0fc2 0x282404182e3060e 0x3e437383490656 0x9e42fe86530cbe)) (q (w 0x1ec437f82ce81f3 0x10c2fe41718a82 0xd7c37c41498292 0xfd40a48659065e) (w 0x7a433285290946 0x204c2eb41778cce 0x1e341f4c32f06be 0xff21ffc0a50bfa))))) (q (q (q (q (w 0x132c27b818b01ba 0xb9c53288250496 0x1db445a81af12ae 0x235421440dd88b6) (w 0x4b2149c2730526 0x1fac0c487c5052a 0xa4c2f38a970e4e 0x37410e8225088a)) (q (w 0x121417388b5061e 0xffc32b89570eda 0x48c1fa86530cbe 0x5dc32e845b0946) (w 0x1962096c4e7035e 0x4b433281490ac6 0x195c03e86f4825b 0x1d5c48887eb014a))) (q (q (w 0x2bc427b865f0fe2 0xfb446989390ca6 0x116c09685fd035e 0x197c06e414982ee) (w 0x255a06ec1770ca6 0x1b0c06e821d0292 0x5dc2fe81af0086 0x5262a487ee81bb)) (q (w 0x1c6c0b880791589 0x2dca0b8c32f06be 0x277a0bbc485091e 0x14cc20e8099016a) (w 0x1ccc38483b50527 0x5c432b81770a82 0x5de06e86630086 0x233214ac8c30bc1)))) (q (q (q (w 0x68c56f42e784ea 0x276c2c086b687ff 0x7a41ff80bb1672 0x78a1ffc65f0ca6) (w 0x10dc4e045998f96 0xed406182ce8b93 0x6ea167c3650a7e 0x10fc49541bb8382)) (q (w 0xf0427381ea8383 0xb3c601865883d7 0x27f439346c38086 0x8c4119885506ea) (w 0x70433183ff0df3 0x194404185a112fe 0x2ec0f486530cbe 0x7ac32b82cf0cb2))) (q (q (w 0x2cd237fc6c30c6e 0xce427185d7047e 0x198c187880106e2 0x18dc37f81f709fe) (w 0xb3c32c82650d86 0x196c4bc865c8d87 0x1b0c0f48a7114fe 0x1bfc47686368dff)) (q (w 0xb3c32c830f0d86 0x2ec37c46ff8cc6 0x20c2d0897f0df3 0x1bfc328871b87fe) (w 0x2ec0f486530cbe 0x7ac32b82cf0cb2 0x1f160e086ff8cc6 0x1b0c134868d0f31)))))))) (q (q (q (q (q (q (q (w 0x1f1431b86570dfe 0x134c43c426983d6 0x9a613485fc8d87 0x19442b2c5650a4d) (w 0x194c32f871a8dff 0xb3c32c80bb03d2 0x1304096865a8e37 0x198c38d86ff0c6e)) (q (w 0x10342fe86591446 0x9a41b082cf0cae 0x7dc11f8b5c825b 0x7ac32b871b0ca2) (w 0x13842fe80dd0c6e 0x4b609683f10cb6 0x1f320f8c53d03e1 0x7c431b83a5083a))) (q (q (w 0xb3c32c85fd0176 0x7c632b86630866 0x194447f8bfb0749 0x10cc2fe865703e2) (w 0x9a409683610cc6 0x8b419380e8825b 0x24dc155856d07da 0xfb4329865f11fa)) (q (w 0x19640f480bb12fa 0xe7c1e840e9859e 0x290428b809883e3 0x7c4155859d1286) (w 0x25f4074826704d6 0x196405d86530cbe 0xf1c14d40e9859e 0x2904499855a83e3)))) (q (q (q (w 0x197c1ba82ab0176 0x196407483730ca6 0x3a619381e9059e 0x3a42b6c39f1209) (w 0x2ec0f586570d1a 0x196c16786590bfa 0x175a074c12d0cba 0x8fc328863716c2)) (q (w 0xb3c32c87890ca2 0xffe37c83fe83d7 0xe741cf865f03d6 0xb3c32c80bb0e8e) (w 0x19420f5c65303d2 0x18dc0f581f707fe 0x1d1c1cf839d0f12 0x2ec0f486530cbe))) (q (q (w 0x21020f4c2cf0cb2 0xb3c32c80bb1756 0x7ae0f486630a7a 0x9bc59488311099) (w 0x14f430d89a90f4e 0xb3c1178598859f 0x25ac0f5865103f2 0x7ae2fe81e90cc6)) (q (w 0x13641f586810a5d 0x9bc592846f059f 0x7ac20e89a90f4e 0x17f40f486630a7a) (w 0x3a4096865d0d1a 0x1c52074c26908f2 0x6f4024412d8226 0x3004077813f0286))))) (q (q (q (q (w 0x44c50284310056 0x178437d85fc8093 0x1e4089813d037a 0x7c2eb4143825a) (w 0x50e0968143003f 0x14a4051845b0ccd 0x28e07486650cae 0x1e405180910ae5)) (q (w 0x36400f81450cc6 0x12432d81130286 0x14d200fc61b025a 0x57c404849d06a6) (w 0x2d7426e84e103a2 0x44c30d801f0e5a 0x5b4474401f825a 0x19c127818b0402))) (q (q (w 0x6cc05b89eb0faa 0x1e32024c313007e 0x198c2fe80a513ba 0xdb429a4067811e) (w 0x2c8414385d6825b 0x502033c11300ce 0x2ffc2f08b9d01de 0x20d42db89eb03a2)) (q (w 0xac458b85d9090a 0xfc43bc8a810862 0x19c206861b07ea 0xbfc42441438226) (w 0x20d401384ab0282 0x1bdc2ec866b090a 0x5160de811309c2 0x50420e80d90145)))) (q (q (q (w 0x19ac015883503ea 0x5140de86570bb2 0x116c32f80490bc2 0x7742fe81430cb6) (w 0x3a433285290cce 0x175a0a2c11300ce 0xff406c8141008e 0x116c0de814507d6)) (q (w 0x44c03385290cce 0x50c32d80490bc2 0x3a433281dd0bfa 0xc0c52941458cbe) (w 0x2444465883d078a 0xe1c13580c90736 0x3a4329865f1272 0x199c32d866308b6))) (q (q (w 0x13441f58aa28193 0x2ffc0fa80790192 0x186c0a2847d0e5a 0x44c03386570a52) (w 0x198c0a180e90cca 0x19841e28a96828b 0xfec25a84851196 0xdac1cd867704e6)) (q (w 0xfdc3f58345068e 0x5b639684cb09a2 0xac0cd805d0515 0x17625a8783083e) (w 0x17406483eb02d9 0x194c0fa80790146 0x19c29486670cae 0x198c02485e10226)))))) (q (q (q (q (q (w 0x7742fe81430cb6 0x4e432f80e90cca 0x186c396801f028a 0x15424e819a80bb) (w 0x13840e8885902be 0x186c396805d09ba 0x1242f0811300ce 0x197c0ee85fd0cc6)) (q (w 0x15600f81450272 0xda459280510f69 0xc0c18481a30e4e 0x126c25584ad05fe) (w 0x584329865f090a 0x14bc1da854a80a3 0x4ec02a80510a6a 0x178456b81450272))) (q (q (w 0x196c22d865f0092 0x14a433386630286 0x17f403380e90cca 0x1b202ec1dd003e) (w 0xa2c02682ef05f2 0x1745f581330056 0x4e409d805500a2 0x1242f08ad7028a)) (q (w 0x50c32d845b0cbe 0x199429486670cc6 0x17f4089806701d2 0x7e11f81dd003e) (w 0x123c26c823f0259 0x196200fc01f046e 0x17f40bb804997ba 0x15600f863700a3)))) (q (q (q (w 0x136c19489590a69 0x9bc4a78b2480bb 0x57c3c1855c80cf 0x11c451d8b1480db) (w 0x205c139805d00da 0x186c247842d1096 0x195c2fe83f10c6e 0x17602a865b003e)) (q (w 0x126c271806700d9 0x10ac0f6812f093a 0x2afc13980f501b2 0x197c30d85890fe2) (w 0x196c0fe83f10ca6 0x17433181af00aa 0x17f400f86570c6e 0x5c4024405581d2))) (q (q (w 0x198c024c5fd0086 0x18dc095865b01ba 0xd74210853480bb 0x15400f805c80cf) (w 0xb8c155401f847e 0x29407c865680ab 0x3a433283d10e8e 0x30441980b080bb)) (q (w 0x1741cd823f011e 0x195c05287a50bc2 0x17f405d801f0cba 0x202c5a8406d8cb2) (w 0x145c54e40a38e9a 0x215418783750536 0x9e407c8a410cce 0x2ec02e806d00be))))) (q (q (q (q (w 0x194c32f86590bfa 0x7c32e80e90cca 0xd4182858c80bb 0x197c14d87650076) (w 0xdac529406d8ca6 0xfc14a86628193 0x324171829b00da 0xf14329865f1482)) (q (w 0x199c1b5837100ba 0x195c13c82c30a52 0x19740748665014a 0x1552036c5fd003e) (w 0x175c31b808b110a 0x9e434e87eb0b12 0x27bc11f86630cae 0x186c05b85e11186))) (q (q (w 0x197402e86530cbe 0x1b41cd85fd003e 0x14ea064c05d0716 0x259426b40f98712) (w 0x144c28a81a30996 0x16e4150412b84a2 0x4b60d187270b02 0x12c4256830915e1)) (q (w 0x13dc2858965025a 0x197c474412d8996 0x1a344f786568267 0x22cc0ee81331086) (w 0x3e433380c91306 0x197430d805d0736 0x195a099c06d003e 0x4e6139868d054e)))) (q (q (q (w 0x68c254859308ad 0x143c2308133049e 0x194c32f812b025a 0x3244c188b3078a) (w 0x197430d80f90cce 0x1741cd813900da 0x61420c412b803e 0x22f4200412d8302)) (q (w 0xb94529413387da 0x171c234858d1222 0x260c2c085d10266 0xa8422b85931166) (w 0x194c32f85810b72 0x4ce4c188b3078a 0x4b6421812d049d 0x199c064812b0266))) (q (q (w 0x1b432e861b01f2 0x7c02e839b0272 0x3264f7805c80db 0x1e420e84fb148d) (w 0x9e437386f509a2 0x17f4036801f0cba 0x1741da80c90cae 0x17626e834c803f)) (q (w 0x3b2036c2330aad 0x15a42a980fb006e 0xde00f86510ca6 0x120a064c463034d) (w 0x164c2e7858d04f2 0xe7c1ce8a9d0b36 0x173c496820281db 0x3e6393859b14ca))))))) (q (q (q (q (q (q (w 0x3e413a87890bf9 0x61407683cf06e6 0x194c32f84b10956 0x7c328830f0192) (w 0xf4566830481db 0xb9c1cf858d010e 0x292c2fe40f984ea 0xdcc2ce8037007a)) (q (w 0x3e432f8acd079e 0x7c3288637061e 0x62c0f340378ca6 0x2adc0d080f71512) (w 0xcf406783410f46 0xe7454e85930b1a 0x197c07680f9006e 0x7c31b86510ca6))) (q (q (w 0x188428a4037861e 0xdd423083d50a1e 0x1a3201bc30f006e 0x197201ec2731096) (w 0x12432b8a3d00a2 0x14600f86510c6e 0x195c00f83590ca1 0xd1c3b18b16819f)) (q (w 0x196c01e80cf0de6 0x128c024865700a2 0xf600f86370ca2 0x195c05288550bf9) (w 0xf433180dd006e 0x198a01bc6370cb2 0x21541e080498146 0x186c29480a50bfa)))) (q (q (q (w 0x199a028c0e90cca 0xde32c8051006e 0x7c3288b7d0bf9 0x14632c85fd0176) (w 0x17f405d80a507a1 0x28e02886570cb2 0x196430d88550091 0x2942fe80a30736)) (q (w 0x1ba024c0510cae 0x186c592804f1066 0x28c06083690736 0x131410484c280df) (w 0x244422c806f092a 0x198c2f081c30e1a 0x197c42a83070622 0x7ec1cd80370ca6))) (q (q (w 0x28c40082e505fe 0x2942fe80490cce 0x7c32c80510cae 0x19a4294403781d2) (w 0x12601b80e90cca 0xeb42a0861b10a1 0x840904051806e 0x10ec077813f028e)) (q (w 0x9cc153406f837e 0x144037865b0e16 0xf400f80e903f6 0xdc1d68497090a) (w 0x162c01b40518cba 0x7c32b86510cba 0x1462fe805100df 0x143a051c06f0bf9))))) (q (q (q (q (w 0x1c242628459014a 0x13d42828503167e 0x199c05183ad0a5a 0x186c2a080510092) (w 0x18a2024c03d006e 0x186c01e8049076a 0xb14328403d806e 0x2e6a024c65d003e)) (q (w 0x1461f88507164e 0x17f432b80830df5 0xd8a051c01f0ca2 0xdc05185e1025e) (w 0x2961c589968147 0xdc1c583b513d1 0x10c40ef40a38146 0x10c26c865b0c6e))) (q (q (w 0x213c149852d0fd6 0xbb41eb80490936 0x17f4041837107b6 0x198c0518657006e) (w 0x19942948667007a 0x33e00f865101d2 0x37600f8b7d0ca1 0xbac1a2830914a5)) (q (w 0x133427b862b0962 0x3b63c984630356 0x3de27b85b30df9 0xc242308bb50a21) (w 0x16dc13783aa81f3 0x109c21584310936 0x78c1f880f5038a 0x91432d85d703ce)))) (q (q (q (w 0x24443fd87eb08b2 0x3dc07c8a5306d6 0x4bc067827304ea 0x20c076806f01ba) (w 0x195c29486670bfa 0xdc1e2803d0cc6 0x3a4332801f0ca2 0x2e8a037c65f0ca6)) (q (w 0xd1c12380f90656 0x20c03788730c56 0xf1406e865f0ca6 0xdc2fe801f0ca2) (w 0x14a4333803d0cc6 0x1be32b80e90cca 0x9d4266832b041d 0xd141188233048a))) (q (q (w 0x3740378a110692 0x195c2fe80830ca6 0x14a4333803d0cc6 0x7c32880e90cca) (w 0x6c42ba863080df 0x198425785e10556 0x14cc281848506c6 0x9ec13a832b0a62)) (q (w 0xd243808345045e 0xdc329865f1422 0xf4331884f05fe 0x33e00f86510106) (w 0x14cc242866114a5 0xf14329865f045e 0x37601e8663006e 0x12c452d816515d5)))))) (q (q (q (q (q (w 0x73455b85110956 0x3740f381e314ce 0x213c17f86530cbe 0x12420680cf0106) (w 0xf6400f86510cc6 0x17f401e806f07ba 0x14a433380a3006e 0x37632b80e90cca)) (q (w 0x1354043803b1329 0x28fc3c5829b115e 0x20c13a86df068e 0x1042188636810f) (w 0x20ac1f882650806 0x1fac22c85e10cb6 0xda41b5891106c6 0x213c067808701ba))) (q (q (w 0xf741ec8049081a 0x17f4041806f05fe 0x195c29486670146 0x194407486650ca6) (w 0xf43318037003e 0x18c200fc03707d2 0xbe40ae4037839e 0x1261d88b66807b)) (q (w 0x2522037c2c70f3d 0x123c463408780f6 0x33e48a84ea8147 0x218206ec48f12e9) (w 0x87c44a40e98416 0x3ee3ca853481ef 0x1c0c0f281870205 0x17c3714103838e)))) (q (q (q (w 0x4ae04884ea8243 0x1a92099c16b03b5 0x17c350413980be 0x364570801e8277) (w 0x261a09fc337093e 0x148c5ab833103a6 0x101416b8bf30e96 0xfc40aa80ef093e)) (q (w 0x127a0a1c9bf085e 0x51621783f11716 0x1f5401380a70bc5 0x1204168881d0516) (w 0x19f411186790c3a 0xdc41b740a7803e 0xb7c19882130eee 0x4dc09a8807014e))) (q (q (w 0x19bc05d81450262 0x11f40ab874b0a4a 0xfc44e0871317e6 0x2f9c4df861d085e) (w 0x29e33c81431052 0x36402883311601 0x12cc248840505be 0x150c33e82230e96)) (q (w 0x10bc1f8801f014e 0x19ba028c9bf0c3a 0x18e44df84c10a7e 0x26fc29e867900a2) (w 0xd8408c866c80a3 0x142098c051014f 0x146098867d027e 0x5e2098c3610cd9))))) (q (q (q (q (w 0x2fcc2758971025e 0x1c142fd40dd81ba 0x4de1798324826b 0x1d82028c0dd00a1) (w 0x158c35e40dd899e 0x19ac1a78564827f 0x7dc0f681f309c2 0x8fc21b84f30226)) (q (w 0x19bc4c585fe8287 0x250c35b41458286 0xd8433680e7028f 0x116c33a81a90176) (w 0x14433885ff003e 0x51433e866f0cf2 0xd940a180a70286 0x516486881c814f))) (q (q (w 0x178c552802711f5 0x4543ea84850852 0xcb43fa82ad059a 0xc3c19c827105b2) (w 0x12143fa40278ce2 0x51401384df0e96 0x19f4111873906e2 0x29c00f80bb0a3e)) (q (w 0x14433884370bfe 0x50c3378679061e 0x17fc05d8144804f 0x464336866f061e) (w 0x50c33c851f004e 0x9c05385c8804f 0x29e1698136804f 0x17fc31c887f0ce1)))) (q (q (q (w 0x14401386790cde 0x3740eb41378ac6 0xcbc09580ce81bb 0x88c39b40cf86c2) (w 0x51639e88e88287 0x113c1288781033e 0x1aac08c86e30446 0x38430880bb019e)) (q (w 0x1ae436a864b003e 0x4dc01380510d8a 0x21fc36441558ac6 0x46444b41578fee) (w 0x1440aa801f02ae 0x214c08c861482af 0x1440ab86090c0a 0x2520abc01f02aa))) (q (q (w 0x116c07380bb028e 0x17ec31f81190c9e 0x55c323863b0c86 0x7c0aa802700a2) (w 0x1aba0a3c137019e 0x214c320415790a6 0x1ac40aa8027003e 0x9e2b18051028e)) (q (w 0x1af408c80cf0d41 0x158c0a38137004e 0x1df40a1834a804f 0x1ac41b08a6f0946) (w 0x33e013843300a2 0x1ac40548143027d 0x48c02880cf0d42 0x19045b1852680a3))))))))) (q (q (q (q (q (q (q (q (w 0x52400f866f00a2 0xe92028c0270866 0x17fc013843302a6 0x19f2028c01f00a2) (w 0x2fd409880510232 0x14601380510cfa 0x9c219823f0749 0x88c39d402780a2)) (q (w 0x33e1ce8b7480a3 0x4c619783610671 0x1fe209bc815004d 0xf0c11c8a0b167e) (w 0x123c47f83a50776 0x103405786110a7a 0x118428a4147886e 0x144013414986ea))) (q (q (w 0x55630a8153803e 0xcb20a3c4a3028d 0x29cc302832f105a 0xf041ad415d8232) (w 0x18440ae815482cb 0x1ff40134147828e 0x1824429801e82ab 0x17ec1b285450c22)) (q (w 0x55430a8355028e 0x556303814706ca 0x4d20aec49b1335 0x5544ba8485028e) (w 0x4d44908608826b 0x4d60a385fb02aa 0x9c0ee81f912cd 0x4d609a8611028e)))) (q (q (q (w 0x23fa0a3c7f3093d 0x2c740f141558776 0x5c643a83d282db 0x18520bbc537032d) (w 0x13aa09ac135105e 0xfc40a341798012 0x4dc09a4147885e 0x61600484b8826f)) (q (w 0x29720c0c1810d51 0x68629b81190c4a 0x69e1c2839902f1 0x13c20d0c3610341) (w 0x9c0ee84ed0d1e 0x5920d0c5370342 0x73e1b0840d015e 0x7c0ab85c90c7d))) (q (q (w 0x6841b285450d56 0xd543514157839e 0x55e0e7836502ae 0x4bc4738aef028d) (w 0x1abc5f98223038e 0x73c013801f0342 0x7e44db8bfc828f 0x14f40aa83c31656)) (q (w 0x259c24788ff074a 0x189401381dd1446 0x7a0aac433039e 0x120a0e9c0270f22) (w 0x172c187818b111a 0x39c0ee81a910c2 0x74c3a984ab08b6 0x684357845b081a))))) (q (q (q (q (w 0x1aac18781470d46 0x73c0ab86a102aa 0x39e0138135003e 0x5bc3f087c70d51) (w 0x62c10f873a8317 0x103407384b114ce 0x1abc22d830f0d4e 0x9c0a386a30342)) (q (w 0x1a8400f81550d56 0x2ec0e7813502ae 0x73c09a81570d42 0x15e45894027826e) (w 0x4d61bb888e81cf 0x6840a98027027d 0x1b6118806c804f 0x4de2ef87b91765))) (q (q (w 0x16320a3c3b716a9 0x4c20a9c45b08c2 0x1d520aac1a704de 0x55e1de86ef05ee) (w 0xdf20c5c3c317b5 0xec04b41a18786 0x74e0258070839f 0x1f5c03480230e3d)) (q (w 0xfba0efc03d009a 0x28cc05841e5850e 0x14c011802b00e2 0xbbc17c81d28047) (w 0x8bc0ce80230516 0x7c05d87810f0a 0x79431f883b0182 0x9cc013864d026e)))) (q (q (q (w 0x1d3440881468047 0x2daa0a3c6171016 0x15bc43080751406 0x15dc2bd85590ace) (w 0xd410d8b310aae 0x23dc044812d0076 0x18ec00f809b012a 0x8c32280bb0c8e)) (q (w 0x77a03ac83b04e6 0x8bc595824f033a 0xf430b80c10162 0xe6c13981370046) (w 0x74e05d809500f2 0x7fc1128b1d11d1 0x6740dd825115be 0xc042cd80c100e2))) (q (q (w 0x29b4325837305fe 0x74c3a383d107a6 0x1d40968c030062 0x185c323863b026e) (w 0xf432280bb04e6 0x3e41bb40238046 0x1d6266832b12a2 0xd1413a87fb0741)) (q (w 0x2641228075068e 0x169c2b8886b0a2e 0x3b458e857b0b46 0x10340138367078a) (w 0x20c32586470c76 0x1d611982310c7e 0x22f42c586f90c81 0x29541a484d10656)))))) (q (q (q (q (q (w 0x18ec03a864504f2 0x18fc041864b0c8e 0x88c597876080eb 0x4de111801e81f3) (w 0x7d20e9c3c11205 0x8bc0eb81c515da 0x18e4047880d049a 0x88c15680270e76)) (q (w 0x17ea0efc3610c9e 0x77e00f81df0176 0x7c20f2ca410509 0x18ac2ce85130a2e) (w 0x191c31d85a10692 0x7a65208279057e 0x18ec2ce85170135 0xcfa0f5c2bf0c8e))) (q (q (w 0x7a40f586e90602 0x191452080bb0446 0x17ec05d897f004e 0x77c327801f0c7e) (w 0x7a61e0881c83bf 0x28405841eb8c2e 0x275c31c40a18166 0x184050822f047e)) (q (w 0x2d5400f83c307de 0x25403c863f025e 0x77c2fd81eb0176 0xadc1db829080c3) (w 0x60c47b820c8167 0xf420efc24d04a2 0x290428b41ed86e6 0x7fe29e89a883e3)))) (q (q (q (w 0x1b72100c23f0f4d 0x58c597420980be 0x8840b382510ec2 0x128c2738040841b) (w 0x84e06d81da841f 0xaba112c08b0b75 0x684058865500a6 0x147c11f8b6f013e)) (q (w 0xcbc4e28016813f 0x298200bc35f075a 0xdfc29540e581ca 0x30c1c74237874e) (w 0x3f436181e08473 0x8bc59b881883c3 0x88c47241e183c2 0x9a61658468848b))) (q (q (w 0x9ee21c87370d45 0x1dc2142c06d1685 0x146428d81a71726 0x6cc544429189fa) (w 0x25ec07082688527 0x18ba0a5c14b0e7a 0x36c06f84d31132 0x612134c1db03ae)) (q (w 0xac1f241858662 0xa5611180dc8057 0x145428984a51035 0x9fc3ff83428543) (w 0x13aa13fc39f090e 0x8fc31680b1004a 0x64c012811f0146 0x8fc4b7862d0162))))) (q (q (q (q (w 0x75a012c0c3076a 0x28e0fe82230fb6 0xfba0c9c0250c71 0xebc1af832f138a) (w 0xe2c06383508563 0xb162a0899c856f 0x20ec2fd81370fa9 0x177c1c5869f0c96)) (q (w 0xade158863f056e 0x1ccc322827907cd 0xbfc18e8b55030a 0xac431f82b706f6) (w 0x150415b837b07e6 0x5e40c287b2858f 0x17ec5f485df063e 0xade16382b706f6))) (q (q (w 0x2fa42ef83b50149 0x2d52052c5fb056e 0x1ee411b80c713ee 0x20c0c942378062) (w 0x91c16282370132 0x18fc2fd84e7033a 0x177a0c9c22f0562 0x94411bc0b71186)) (q (w 0x64e1c585fb0326 0x17ec0c982370499 0x18fc41d81370716 0x740c041938562) (w 0x3b41258873039a 0x162c03a81e303ce 0x191c01286390106 0x17ec31f83c50c76)))) (q (q (q (w 0x18fc41d84e70c96 0x4dc05281930562 0x96158863f1076 0x18e411f80a3003d) (w 0x139c04a80790106 0x9432080bb1076 0x218437d40758bf6 0x23a4254820b036a)) (q (w 0x144c1ba898905d2 0x2ec22982230ec2 0x160c2bd85930b02 0x75a051c1830aae) (w 0x18ec32380a3099e 0x8343c0822304a2 0x18b2051c6410176 0x2424199835700ba))) (q (q (w 0x8c431c83c1011e 0x7f43c080a3045e 0x9432084e70bf6 0x7c03a863f065e) (w 0xe6c3ce835c80bb 0x192c05d87470046 0x94320832f028e 0x17432785fb072e)) (q (w 0x1932011c0750c7e 0x552012c02303d6 0x158c326405d82ae 0xe5c0bb40758046) (w 0x185c03a864100c2 0x62a051c0230c9a 0x193427e853717b2 0x18fc05480a30046))))))) (q (q (q (q (q (q (w 0x1d43204025804a 0x94011864d00c2 0x7540b584ac8047 0x2a12012c2210356) (w 0xc0c255401d803a 0x1d641b824c80c3 0x28e3a980190e05 0x2b64128818311c5)) (q (w 0xbcc5f240a58176 0x4de0a7801e81db 0x51e01180470d35 0x53e30887970c29) (w 0x184435c87870dc5 0x24408b823a82ab 0x9a43ab8a7c8123 0x134c0e481cb01be))) (q (q (w 0x153208bc1d703b6 0x15fa03dc07b00fe 0x284c38e407f92f6 0x1a941f685430303) (w 0x1a8c10c80e1004e 0x6020c5c2190d82 0x1b043518a8307da 0x150c09180270d4a)) (q (w 0x1d9c5e4866c8303 0x18941cb87251506 0x7c0c0818b0246 0x256c0358b0e8303) (w 0x12643e9819a80d7 0x9840c2810d00c6 0x18940ad81b9160a 0x2ec53a8027051a)))) (q (q (q (w 0x11cc2b186a10c0a 0x150c28c81810046 0x18943b84063872e 0x18c1cb85430a3a) (w 0x218404a406389fa 0x8845e2817f0af6 0x1ac03187c30436 0x19fc3538397003e)) (q (w 0x1a8405d85430c4a 0x8c53a866d0ac6 0x5da031c6050302 0x1ae1c48625076a) (w 0xbec3d38bd902f1 0xa42086c53709fa 0x1a8418784ab08b2 0x12143558625101e))) (q (q (w 0x14dc03184fd0a5e 0x1ac42a86a082ff 0x5fc120817d06e2 0x18c35586050c4a) (w 0x2aa2031c53709fa 0x1b6c28c406b8626 0x5fe1dc8a8a82fb 0x17aa010c02116fd)) (q (w 0x181a0c0c5db0176 0x19b205ec0b7017a 0xef40bc418580be 0x10ec38c418b876e) (w 0x7263b9801e8327 0x7362dd8aab0045 0x35c13783230589 0x13ac413869b04ba))))) (q (q (q (q (w 0x78e2a089e283ab 0x7560ea872b0571 0x13fc057822d0045 0x2a057c5f906ca) (w 0x1e437d81e79186 0x2bc34d832303ea 0xb5406980d504ca 0x16ec12e85f909d6)) (q (w 0x1f042e640af83aa 0x2bc2df81cd1642 0xab414580d30bf2 0x9742a081d50b76) (w 0x73613880af89d6 0x7562a084390fdd 0xc8c16280d70579 0x2bc0e681d50d36))) (q (q (w 0x18d2057c25d09d6 0xa620e6c25d0942 0x2c3cc80231396 0x13ac21388cf04e6) (w 0x34c46b826504c6 0x75605785d504ba 0x10d40118623003d 0x16b413284eb03aa)) (q (w 0x1fec0f641d5839a 0x6d42c2857d03d7 0x2ec348815904a2 0x974129858f065a) (w 0x22fc23288f502d6 0x99446783ed0d7e 0x2bc2ea85ad0b9a 0x7340ea85cd0392)))) (q (q (q (w 0x13aa0b5c5ad04ca 0x17e20e0c3610382 0x9720b5c25d02d6 0x188c30d41c98bf2) (w 0x99409180a90b6a 0x7360b585ad04ba 0x1e404181f50c39 0xf7a06ac0d301aa)) (q (w 0x10d42e683ed0d7e 0x33c04c80310282 0x8bc0ce846501aa 0x5641478a350f56) (w 0x13ac02f85b50176 0x235c1328253065a 0x7242d6825d01a6 0x8c0b580af0baa))) (q (q (w 0xfc00540cf839a 0x235c01881410386 0x13ac21f81c901a6 0x33c31981cd0046) (w 0x1bb42e640d584ba 0x9740678633004e 0x2912067c16b01aa 0x18745d581f70976)) (q (w 0x1e9c0ff826e81ab 0x16ec4eb822f0a7a 0x33c12e85f90382 0x97406980d509d6) (w 0x13ac0678439080a 0x16ea06ac8d704c6 0x99429e877d045a 0x10e401385cd0bf2)))))) (q (q (q (q (q (w 0x8c067825d09d6 0x186c12e40d581aa 0x56412e40d581aa 0xf343f041598e86) (w 0xf3414e416b91da 0x70c0a080310136 0x5640b580230876 0x2c06988d709d6)) (q (w 0x994067825d119e 0x17e400f80af0baa 0x1cbc31a400b84ba 0x35434d825d0016) (w 0x29a45ee85d48017 0x2be011800b0bf2 0x2c36580a90b75 0x332057c5b5015e))) (q (q (w 0x13ac2d786330a86 0xaf2057c0af0b6a 0x18cc40880d71682 0x16d427580af0896) (w 0x2a62a380a8815f 0x13f446e822b1609 0x19540548a75072e 0x2c13184eb00be)) (q (w 0xabc15d82b504c2 0x1b02054c5b5015e 0x64c23684091402 0x2be005826309d6) (w 0x29410c839711b9 0x16b404d80950026 0x2ec129858f015e 0x16ec53485d509d6)))) (q (q (q (w 0x16d42e9801f0152 0x23c11240138016 0x2a605e8180814b 0x16f2024c5410091) (w 0x112446f40af8892 0x33623084a8817b 0x8a00ac3ed0029 0x6f401140cf887e)) (q (w 0x3560df802281a7 0x8a06bc43d0045 0x10c401141418876 0x5ae21a802282b3) (w 0x8a0c0c1f70045 0x6e401141938386 0x6de0db80228373 0x8a023c0470045))) (q (q (w 0x43c011410b8216 0x45608a8022821f 0x8a089c1130045 0x44401140ef81de) (w 0x8e09e80228223 0x47a08ec1230239 0x48c078411f8246 0x4f6091844481e3)) (q (w 0x11020dec1230885 0x48c02541bf8246 0x70609181fc8097 0x102091c12303f1) (w 0x27bc2ea40418946 0x5042e987e10176 0x11c40e941c389d6 0x1d6c06c8409096e))))) (q (q (q (q (w 0x17340e185bf0ba6 0x2c1318141085a 0x36407c41c389d6 0xaec16f840708b2) (w 0x70c00f8013056a 0x3c207cc2630016 0x3c6201840702f6 0x5120bdc141080d)) (q (w 0x58456c82510306 0x2ec111858f01e6 0x3ce06c80130e1e 0x3e41b387590671) (w 0x98406c800b01e6 0x282c00982230baa 0x34415a82af0576 0x3ce0c8811c81a3))) (q (q (w 0x108a078c43901e1 0x13ac24787290e92 0x33c48340f984c6 0x1a142ea8bdd09d6) (w 0x47619785d30016 0x3e20a2c7e10ba5 0x238a07cc4eb02d6 0x60c07c85cd002a)) (q (w 0x5ec2d6825115b2 0x2ec111814501a2 0x13ac2c78253078a 0x47400982630016) (w 0xcbc2ee411d8ba6 0x4742ea800b06be 0x5161118742823b 0x174c2758be903cd)))) (q (q (q (w 0x2b4c4d841918716 0xe422788470387 0x3c42d680bb01c2 0x13ac2c7825301e3) (w 0x4742dd82630016 0x4c2e981910baa 0x28620e4c0270b9a 0x13ac0e481cd819e)) (q (w 0x6045be85be8393 0x6442ea85d30176 0x3c40e4811d0b76 0x163c12980270b9a) (w 0x16ec131800b09d6 0x6442ea85d3023a 0xcc31e40f18026 0x88c47140338446))) (q (q (w 0x17320e4c7810306 0x16b40e4801501f2 0x8340c1803302f6 0x3c43c280d10f02) (w 0x4c2c782530176 0x1754131800b09d6 0x4742dd85d30322 0x1742009c01f0017)) (q (w 0xf7c200832b1102 0x57a00aca4104f2 0x182019c0d50372 0xc0c2c64061890e) (w 0x145c2ad859d0b2e 0x248a068c03b006a 0x103c3c840f1836e 0x3e626880830a9e)))))))) (q (q (q (q (q (q (w 0x27ca08ec05f0c29 0x6462bb817b843e 0x72c569801915b5 0x384548847f012e) (w 0x7a20dcc7d10086 0x1720e9c6bb0c4e 0x134c3a2405d865e 0x3f440c8879090a)) (q (w 0x75601e80b081fb 0x29bc4b08123019d 0x2f1454a809083cf 0x1e8413882d505ae) (w 0x150c5378439065e 0x7cc085815e8123 0x7de344872d03a2 0x7e638a81110025))) (q (q (w 0x294a0fec0110e41 0x564402421f940e 0x2d8c0fc42258226 0x8de02389288457) (w 0x4c11dc0d3009a 0x18ba123c0c10aaa 0x60411540038006 0x1f940bf81968457)) (q (w 0x4ec40586271022 0x97c478417f8d7a 0x5ac0878492832f 0x11c406a84c8821f) (w 0x204c30f40d58282 0xb8c00a4253875a 0x96449c83270536 0x63200ac3ed04f2)))) (q (q (q (w 0x63624784c70ef6 0x9763698c190cf9 0xa9c29982f704a5 0x97e1d6832f06be) (w 0x1312004c0090025 0x2a130c31d08ee 0x2084004400b800e 0x98e1af83e10752)) (q (w 0x1354195883f12ed 0xecc00442698dce 0x1a2138c7b10752 0x12bc0ce8071014e) (w 0x1012034c4850332 0x15643dd428d81de 0x8fc0478204851f 0x2fdc15542058782))) (q (q (w 0x6a4436828e8523 0xba4385428f83ba 0x1edc165846b0e4e 0x8cc29a84850956) (w 0x7740d4822f0462 0x4a14ec36b0736 0x2d41178ba1011a 0x23dc04342ab8782)) (q (w 0x6d40c88584855b 0x1e043c2820d0306 0x14e40bf42af8176 0x111c081417f8d7a) (w 0x9341188b1d050a 0xa163878223041a 0x1c4027805702f1 0xc640bc40579072))))) (q (q (q (q (w 0x22158c057063e 0x150416282b58f4e 0xaee02d8008856f 0x215a15ec1891509) (w 0x792006c1fd001a 0x9fc561829b00de 0x8a037c279061e 0x2cac3a980d301ea)) (q (w 0x252011c00b045e 0x15ec0ee81a901d2 0x5ec057829481d3 0x6442c281b5061a) (w 0x83451a824d0306 0x23a20c8c2230176 0x3fe0bd81d701fe 0x220dac5830369))) (q (q (w 0x13640c6844d063a 0x1ccc2a083ad0836 0x341878b90831b 0x1ca0f2c1dd0352) (w 0x136060804d01a6 0x1ce08784d914c5 0x454023808d005d 0x1214366408d850e)) (q (w 0x43e18582c30be2 0x8340d1817b0b01 0x88c05d8a350d6e 0x115454e8746822b) (w 0x2404019848a83fb 0x123c1da87e30e22 0xb1e2a0873302d6 0x54411e8bc1153d)))) (q (q (q (w 0x9cc50d853082a3 0x2ae40f0822f00f2 0x138c03341e1955e 0x152c10240678e2a) (w 0x23c26e8066840b 0x1dbc00440679212 0x29e211ec4db0a06 0x1fc43c584af027a)) (q (w 0x139c0d88313041e 0x6c611f867c827b 0x3ce553847b01e5 0x1482107c1c70919) (w 0xe24004826102e6 0x236c4c28bc3141e 0x5ce399848f0a82 0xb0c139879d11e1))) (q (q (w 0x59c2e18afc84c3 0x259403085ab07da 0xdac130858706f2 0x215405d87470736) (w 0x19bc08286730bfe 0x14240d4833b0cf2 0x114159837882cf 0x28c3dd85610b46)) (q (w 0x34284860b053a 0x1d1c1b584fd062a 0x1b2022c30f07aa 0xde436f85a50356) (w 0x5bc130828f0b0e 0x1d1c1ea836b008a 0x116187800d0a12 0xe5c0d5c2490e75)))))) (q (q (q (q (w 0x92627e830f008a 0x159c139840116d5 0x218403d835d0b96 0x5e4170898b00f2) (w 0x184405d820b025e 0x71c19782490d9e 0xc3c0d5804480f7 0x11603d839309fa)) (q (w 0x71c4a382ad1315 0x86c56c407b8176 0x2ec105807b0462 0x114367861100f7) (w 0x940744045842e 0x8bc1188535090a 0x251c105816f051e 0x53419640e9838e))) (q (q (w 0x364011414d865e 0x65c5d08721008e 0x534155870300f2 0x181c07480b50152) (w 0x11435a86b90d66 0x7ec0b383c109fa 0x7c011c1a909ce 0xb0c2088202808b)) (q (w 0x18425585870452 0x8640d1845f08b2 0xa741268075049e 0x1d1c1ea837106d6) (w 0x3a618784fd0a12 0x15642b88861006d 0x12143db8b1d0af6 0x8bc11882330a6a)))) (q (q (w 0x68c272857e806f 0x2b6456f80750ab2 0xd401d803710da 0xcbc18780e9071a) (w 0x1922074c0bb09fa 0x1142a54197807e 0x14400f41ab89ce 0x2cac06987d683f7)) (w 0x14c4296805b05e6 0x13aa02dc51f1236 0x7ec30a40d3808e 0x101c5ff008a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,262463237818372264577114202116),(2,1805979735667294212),(4,14631420108),(5,1335349),(6,508960087898234885),(9,134),(10,309518863544778468921390317593),(11,15101255842),(13,88859848212345678522023959),(14,262464748901864310168371920935),(15,52),(16,7674597723771606499463),(17,5132043910464229337350789143109672),(18,508967234589573165),(19,2040039),(21,896320791733747847),(23,7305658333200229924999),(25,1085469776657268776),(27,22838438619837639184313491525038089354202748862468),(28,22542136057861),(30,15436669071),(32,1117018609252900881),(34,626470203914090495282078752808),(35,79723788034088),(36,1085491220020060320),(37,9195012137),(38,936843839980765224),(40,8389058613),(42,1010191112391524742975638306882),(43,594277112988789785409853915271),(45,633900866833313720423180017704),(46,633901773859764864570290274519),(47,16979533911),(48,62129655570511),(49,139104932773974),(51,8523395679381341274295),(52,4868370109736678803360605614776400),(53,7584186385),(54,1751958533391704108),(55,20771662167917445231095614513753899033),(57,1085494518688899112),(58,4161118240),(59,463923544016216089),(61,32040334685952308727423001),(63,122106119953543011462660140),(66,14647106643980540108804),(67,144296838723706290810476723457673614516228),(68,3173137251242355195929),(70,1040449721154461736),(72,626472924402976969022380458119),(78,999903583431557262),(79,614090803521227667740170526840),(80,122058542596238),(81,34088551882759),(82,12282159190),(83,1080995317242536077),(84,15033565217),(86,75566756056459235562979490),(87,33853944789819433645621292),(89,126458535805143),(94,277331515718263861816842534956),(95,1824010627857973264),(100,563012081197359145),(101,3763527634444456624153),(102,11954053171846933168177),(103,136905372803112),(104,18777495623495135274068984734681284617),(105,131951127240744),(106,9445818459157528158248),(107,136904835899432),(110,68726724984885),(113,1040435979809603719),(114,4612194981816908029997),(115,262473514794756239832709087236),(116,344402645761870627714509005863446687055897),(117,10773348923201055662084),(118,1044962122311278799),(119,125905692565544),(120,7674633752568625463336),(121,8892371100948827127849),(123,68725651234869),(124,3800475183379724541977),(125,8781690632658748948646),(126,9224371892601598959657),(127,309517050155877895347575889964),(128,53327991848968),(129,17614360195764928077464281604348329988),(130,7181353014),(131,1459221259547115524),(132,727939572700690847966047551493),(133,100617059360808),(134,1139547611030397118),(135,571978472740778771667424485408),(136,100616522227752),(137,127005875298344),(138,309519165886895822622431813657),(139,279806489213042279548811837481),(140,16980435031),(142,68177841807384),(143,1035923583015108649),(144,1080932088410931287),(145,12416630825),(148,53329065615382),(149,131955825238167),(150,56629546836000),(151,219),(152,136903963369668),(153,59927410679853),(154,12839496884085584511052),(155,16980385847),(156,1139537163924217958),(157,1139533865389334624),(158,72544072117637484365684753),(159,138555176222816),(160,132506789388328),(161,68726255165481),(162,8389361717),(163,1116972431375794216),(164,563012082338471996),(165,110016861775403971802210345),(166,122060220784753),(167,9298239906199992795160),(168,75566054909045998955544726),(169,11954053171846933250118),(170,9298240000213001871408),(171,9445872495206701088975),(172,128108608659496),(174,1153048513301045438),(175,102266259734690),(178,127008090284194),(179,76473413563731749912363062),(181,132506789404712),(182,14905446623357744545814),(183,30238717452295),(184,2515281263461018213571061480964128),(185,9335137995815923409058),(186,67627347927127),(187,1139547609822363810),(188,131956026753228),(189,8389091381),(190,633901773896658352168087781586),(191,1085490663821090912),(192,136901614297128),(194,1139528365683712054),(197,131956362371276),(198,8892375605650248097954),(199,563012079385419817),(200,309518863655454435260705865753),(201,132503030603816),(203,2271793298505211346592743012057097),(204,131957436235919),(208,932349587208978577),(211,139104328851662),(212,1491011),(213,636373724228373537481271746600),(214,126450683093033),(216,138551283908662),(218,117269936793993214347771920),(219,97318524297256),(220,262473816140659328914825748505),(221,1085469776657268881),(222,1117024664621465641),(223,1080992019110461481),(224,16644513833),(225,20771337624592894915551954475541626884),(228,2535563674273743214498087092559878),(230,136905372401704),(231,1677901829),(233,123159731699808),(234,8486502182437828952214),(239,262470492037476332793326116896),(240,77379443778035542647021609),(241,8892344074404938571984),(242,2292164854299133481697757454548998),(243,1139547611097399478),(244,16711868578),(245,563003285842657312),(246,563003286044237856),(247,16980582641),(248,14647178713120188342281),(251,6789226072425796649000),(252,101167351906344),(253,1024055),(254,980486294215325730432828850208),(255,136905372590270),(256,17181663415),(257,594280740356720092134567641112),(258,9298276037813631377591),(259,58830785126470),(260,68177841971287),(261,247727118711201797),(262,68723033874464),(263,562980193548214313),(264,103911432462368),(265,32988905971753),(266,563017031214342189),(267,16107004001),(271,20771662167917444972832190281961488450),(274,1040457421293019176),(277,1121519464799273000),(278,463918594938707993),(282,8389484597),(283,6493974569610130808872),(284,1153054010859307213),(285,779210706197209128),(286,9261305980225672896716),(290,995413171164913717),(291,8191178616529359085608),(297,8486515702584238031054),(299,62129789829161),(300,31133455808764603409833993),(302,76170812957718852141391897),(303,1153047963545297086),(305,1153054010859249824),(308,17614360265098335838291605338993270809),(310,1648379043718479918),(311,125908712800453),(312,9445818456959511888032),(317,616566985941897714259475210281),(319,508963389251969103),(320,7181492294),(322,20771337624592894989379462616800444420),(324,126458200178887),(325,117661570228358),(326,8707908163813707718696),(327,2292174747241346843107552382730244),(328,279806488733480985624857493553),(329,62129789739025),(330,8389492789),(336,37783101291039164658663484),(339,123709958054086),(343,309518863655440900271695405072),(344,594279228977908992485100683399),(346,140751314452670),(347,132506252312766),(348,15101255888),(349,119860458823823),(350,274854727395639739822861770758),(353,6241755206),(354,132506252337342),(355,1085494518890119208),(359,1153046311928127575),(365,2751668246),(369,56630687965263),(376,1044961020785696821),(378,1126017567943016582),(382,16912310325),(394,1139548152262303761),(406,1097841),(409,999917328870719671),(410,140754468700333),(454,67103316034363518663991304),(456,1013423728363749521),(465,1576312102623821902),(495,277329702366427932968436203586),(525,1153058959735447774),(552,62128917299292),(554,68725986926624),(558,139103322169534),(563,68726255132717),(564,13429734148748914294828),(567,9187564042126802657476),(570,806199862663487529),(573,132506655170695),(575,6778429445),(606,68177841807427),(607,77380144857964065217847501),(628,563003286044237904),(629,1966214),(636,9445858922276820926486),(640,32988100501521),(651,1787965337627672585),(678,1751936540138848260),(679,391858252256043033),(680,563005482315694121),(681,1787965337157812228),(682,8191178622027722571921),(684,1823994134176776196),(687,31133049948863736154619920),(689,2040033),(694,53332153065504),(696,3252519),(700,14352044320389790793794),(701,1783483730447679532),(704,1842030525603495980),(707,37480611536681379444654146),(710,1459221260218761286),(713,3252549),(714,3318085),(717,14942340130748496445506),(718,14610298737421724516418),(719,118209782366374),(720,53332153065494),(755,563009333156831302),(761,118761014722739),(769,508960090381574231),(775,51133398310982),(780,5839020087),(789,67625804152854),(827,6375989316),(835,2150183035314890539879303909785666),(841,53330340814865),(843,62126567981073),(846,999903579136122950),(847,1085491220020134095),(852,262474118076930293647676858374),(875,47831507476487),(879,62128782958640),(883,56631157776466),(885,1139548160517324962),(888,633898146381248673390049542278),(890,56631157776406),(891,1071984270166614182),(896,51682885394454),(897,34088551882774),(898,62129789739049),(899,139104932954332),(902,32040039506532928642973762),(903,68723168157732),(905,139104932921560),(906,101167352037526),(907,101167352135830),(912,3691421732),(913,626473224678613065226743316512),(915,262470492037476332793191841836),(918,105015642783906),(920,563012079989465129),(922,16980385980),(923,55529364168745),(925,4026982453),(926,68723436593188),(927,16980385975),(928,454896551270432809),(929,68725651243061),(931,62128917299232),(934,1139543211775852706),(935,13221101638),(936,6510329873),(937,34088551882790),(942,130299711848496),(943,67102393575601130919706694),(944,68727664902197),(948,11990861078954968186946),(949,67103316034363519268028441),(950,62129655382057),(953,463926291520200745),(954,1085494519158980814),(955,62128917282848),(957,9445818464106941382829),(958,140754200363223),(959,105011749494816),(960,563003283896442905),(961,138000387637410),(962,68723033899040),(965,43985163067417),(967,423386198426705945),(968,30240126844950),(969,68727664943149),(972,38487470710809),(973,5839020054),(980,7584096323),(982,56631157776435),(983,141303955292272),(987,62129789599789),(990,1031446924644434117),(991,140754468847806),(995,3557171245),(996,391851654179504153),(998,22542136057878),(999,137454927200439),(1002,62126433706001),(1004,12012978229),(1006,53332622442513),(1007,62126433837088),(1008,2751725593),(1009,15973728443),(1011,14966947936),(1012,9445818455307559731362),(1014,105015642783865),(1015,140754200363233),(1016,26391030841369),(1019,4612194978515151822873),(1021,68725852823612),(1025,62127104794641),(1029,139104395911375),(1030,118761685827734),(1032,16980517069),(1033,1013428677844287623),(1034,53332152868889),(1038,136904097587362),(1041,1134986279256268809),(1042,563017031214735420),(1055,29140413915141),(1057,56629546967087),(1058,887265758219247657),(1059,56631627538470),(1065,563012082606710825),(1066,62128917282841),(1070,140754200223928),(1072,14647012062339038109700),(1078,34088551653395),(1079,1117015317564457080),(1085,1139547059999326328),(1093,563012082607079492),(1097,855785096552431751),(1101,136353871487096),(1104,100617260679318),(1106,548905),(1110,1135025315879510140),(1112,68725651152941),(1116,56631627227183),(1127,53330877554705),(1134,139104395952316),(1140,3910993502292410744876),(1141,132506655137975),(1143,68723436609568),(1155,136905372795095),(1156,118209849516210),(1158,122602056712224),(1161,999917328869679127),(1170,8892267488468502978700),(1171,4095654600562530762796),(1175,53331616104480),(1177,47830903496711),(1182,655427),(1183,508963389520404559),(1187,56628540227631),(1202,62129319985231),(1205,136905372770488),(1209,855785096552300583),(1213,68726724976693),(1215,563003285842878496),(1216,563012082338471968),(1221,6509764630),(1234,138550747259004),(1235,140753462108223),(1237,16980517039),(1241,8191210153272293859463),(1244,131398552535110),(1245,136905372737720),(1259,391847256133115929),(1262,15101255830),(1263,1153045214564843680),(1269,7584202769),(1271,15101255863),(1272,62129789599785),(1273,4027015221),(1274,483381),(1275,8892253978219376681096),(1277,1328623470175174702),(1279,1085495069048881318),(1283,563017031214538822),(1287,9445872507299181199522),(1299,4169428084752130580505),(1304,131948912320553),(1306,53330340872217),(1310,463926292795285545),(1312,56630687506451),(1315,60480052543575),(1316,60480052568151),(1321,32040076422541273222185026),(1322,56630687973398),(1323,139103724904610),(1327,1157556511042060466),(1329,137454457438383),(1332,139103322169540),(1346,262460819745340580137078677510),(1348,62129789739056),(1353,1153060609606402210),(1355,32040076413534073967444034),(1358,119687567288493311217205314),(1360,454892702644117512),(1365,47832447131673),(1366,1040453574143393927),(1372,463901001746030614),(1373,3800421122591875735577),(1374,60480052453427),(1375,26391030824985),(1376,139095066730520),(1377,56630687957060),(1379,68723637919792),(1383,5570527285),(1385,2150190453584401461496005454520324),(1388,53330475188249),(1390,3557138473),(1391,53330475089945),(1395,508960088367898649),(1396,14610330271413866733609),(1398,126457663250599),(1400,279808000370424893023302664236),(1403,4612194981816908029993),(1404,4169428084752600719385),(1405,60480052510807),(1407,463918595744014361),(1422,1819512527802261548),(1429,12819202210),(1430,68726725247029),(1437,6494042131851214160008),(1440,139104932995279),(1443,137453853139055),(1446,141302344679536),(1452,62126098341920),(1457,123157584470112),(1458,47834259292167),(1460,9445872480906203988048),(1461,10773348928149529100292),(1468,139104932823228),(1470,47832447057945),(1471,7674566190327542120583),(1472,136354408792184),(1479,463924093772226582),(1483,1116971880478351369),(1487,2150158273491163044391430960373764),(1488,75566719199019676841803926),(1518,6509895705),(1524,204817),(1525,1130507972356915350),(1537,6509764616),(1540,56631157809239),(1541,1139547057448484960),(1547,77378262682007271071334422),(1548,463918594066292761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506856 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8bc06080690a65 0x19f400f830f0f02 0xc40d580450bc6 0x1d1c1cd838d007e) (w 0x80c05d830f065e 0x2c740018558808b 0x121454480250486 0xa3c5ac822f0a66)) (q (w 0x2ec3a3839b038e 0x9dc1f6858c804b 0x2c74386859512ca 0x121425587b70596) (w 0xe6c1b5822f0a66 0x87414f83788453 0x16a42d8857b0746 0x2b7c03a85170346))) (q (q (w 0x1d1c1b5886d15b2 0x16542c640758176 0x2c7422d82e9043b 0x11543c984ab0e1a) (w 0x14cc36984f5090a 0x1d411782290a62 0xec022802501d2 0xdac1cd838d006a)) (q (w 0xcec42a830f0e8e 0x85c0d581a9065e 0x1b8a022c2030176 0x11433c802300a2) (w 0x8340014045803e 0x2d6435e8223050a 0x1ad40d480230416 0x181c33786b30d72)))) (q (q (q (w 0x3040344023808a 0x8e011801e80d3 0x16c27e81fb0d79 0xf0401180b50152) (w 0x8e0d580450cde 0x23c199803d0141 0x8c1978045847e 0xe0400440238782)) (q (w 0x16e408880b0e9a 0x17fc03ac0510c29 0x8c2fc805b01d3 0x4c02782368357) (w 0x6ac00f41fb8012 0x3c00181968357 0xe180892f071a 0x6a4369807b0cf9))) (q (q (w 0xfe446782ae80f7 0x23a40c8873d12f6 0x1e143c08183041a 0x128c03d80510176) (w 0x14435e407b85fa 0x16c03d81978cde 0x7c0d580230016 0x2bb4014835c8017)) (q (w 0x1ee06081fa8053 0xae2003c0070025 0xcbc12982a705de 0xcb2011c02306be) (w 0xc542ed808d811a 0x6ae27e86070c22 0x7ee196832f1559 0x1e41ae828709d5))))) (q (q (q (q (w 0x6ac011832f1316 0x2342f541ab8046 0x298c375845900d6 0x8c27e81ab0d72) (w 0x1442ff406b800e 0x68c4fa88e8811b 0x88c05d8a35041a 0x3a433c867d0f02)) (q (w 0x920d5c06b05fa 0x9600680bb02de 0x21b43a980a303c9 0x7962a580248147) (w 0x1c9a101c2fd09ce 0x7ac22a82310006 0x1e04111818302c6 0x1b8c0aa80bb0e1e))) (q (q (w 0x6ac17e832f0406 0x65c03580e90352 0x3d407d406b80d6 0x1e43818791045e) (w 0xcbc24d828306ba 0xd7c003816481d3 0x1ae035802301f7 0x4ac1ae82870025)) (q (w 0x139c28482048257 0x8c197812a82cb 0x5c41ea402380d6 0x8e011801e80d7) (w 0xbfc19088230719 0x4bc00484770986 0x19f430a80e90176 0x1c247805b065e)))) (q (q (q (w 0x15e43a881b481d3 0x11540c180030e1a 0x2ec3c08a3503d6 0xcbc19d85ff0446) (w 0x16c17e81a90946 0x3a402880070046 0x57c0b0803302d6 0x8c039848f0fc6)) (q (w 0x1e42001c0070016 0xc0cb400b90c2 0x7c003802300b6 0x2b44568bea8007) (w 0x1c02d815b0216 0x297c1f584128067 0x57c29a81d1090a 0x1fb43f480330f06))) (q (q (w 0xce0038023065e 0x50401984710519 0x1d7c1f583ed0d92 0x8fc011805b0da6) (w 0xcbc047833304e6 0x5ec4744033800e 0x934039c183041a 0x774056c22304a2)) (q (w 0xcec0ee8105016a 0xcbc199803d0162 0xc019808f047e 0x44c37b859e8067) (w 0xcc247816b007b 0xe00f80030046 0x632019c0ab04bd 0x98c019800702d6)))))) (q (q (q (q (q (w 0x8c001854113ba 0x2ae448980fc8007 0x8c38286ce8047 0x13f40b38535090a) (w 0x1b8a019c003065e 0x139c30a867d03ca 0x2b9c30540ab8352 0xcc011822f0d9e)) (q (w 0x85c05584fd02ce 0x8a019c003065e 0x1af433786b309fa 0x8e001832f0066) (w 0x1b3a019c7f70cf1 0x23401981e1004a 0x9600182350352 0x9433781e10d65))) (q (q (w 0x142400184e70a96 0x2ec3b540238046 0x2ab41964025861e 0x28c40fd80228067) (w 0xcc35c40ab8006 0x8e011832f0156 0x13f41878b4713e1 0xa019c0030c2a)) (q (w 0x9401940ab9462 0x8c0558003065e 0x3d40478714804b 0x181c0e081af0fe2) (w 0xc27380250d72 0x8e01181650046 0x1852012c591020d 0x16c001803397ba)))) (q (q (q (w 0x234055c0070046 0x3a65ee8002811b 0x3040ea408d811a 0x1a4c2ed808f0666) (w 0xcbc074823f0446 0x2ae04680030156 0x704055823f00cd 0x2362738003011a)) (q (w 0xb40a88067023d 0xccc484871509ba 0x704016c23f011e 0xcbc27380510cde) (w 0x16c04686bd0006 0x8e00f80070046 0x1c0c117845d0c29 0x8c4ee80790bfe))) (q (q (w 0x37c092802480b7 0x8d40a1870f00da 0x1e4410782a704e6 0x1e402d85ff0e06) (w 0xb6c001802313ba 0x8c4ee80790006 0x1c00b4003803e 0x8c4f78002802f)) (q (w 0x44c4ff40038782 0x27dc15d80708047 0xc6c00440258182 0x16e0c989f7004a) (w 0x19e4f889270e61 0xc402dc0c100b5 0x1b65f4809b0bc6 0x1c3a6881110dd))))) (q (q (q (q (w 0x2363ee85f480e3 0x1ea055c37100e1 0xa4c54485f5033a 0x1b843688487025e) (w 0x2ab4275407b85c2 0xcbc03d83c101bf 0x1a6436c85090b0e 0x5340bc407b8156)) (q (w 0xafc43786e1025e 0x1b8203dc0ab00f6 0xdac30980bb0e8e 0x1df203dc0ab00f6) (w 0x2ae03d8543019e 0x4c40c582d70e0d 0x2ac074c007103a 0xba03dc37100f6))) (q (q (w 0x942017c0470222 0x14433d40478522 0x1ec07ec6e50157 0xcbc1e08044820b) (w 0xf407e4045820a 0x1ec022816b091e 0xf0419780de807b 0x6641e080a0808b)) (q (w 0x1dfc1e085331136 0x11630980bb008a 0x11206fc1590809 0xf14372803d0a96) (w 0x1c0f4403d80f6 0xf04016403d807a 0x70419780ab000e 0x136c0148bea805b)))) (q (q (q (w 0x23c0ff85310de2 0xa629e8027047e 0x1ef2022cbdd0079 0x1dcc304807b877e) (w 0x207409882650c16 0xb40228007004e 0x184a016c03d06e2 0x9c0d64045808a)) (q (w 0xca047c045007a 0xb401e837101d2 0x21140984033808a 0x24604880128157) (w 0xf402283710155 0x1ec098403d811e 0x1c1b886c9103a 0x1c1b0809080f7))) (q (q (w 0x23c1b081e6811f 0xb4022803300f6 0xf04014402d807a 0x20741d781d28053) (w 0xf60168033800e 0x11618c831f0011 0x94c18e823d0835 0x13ac34f81e30a82)) (q (w 0xcbc1b883ad1026 0xb401e86bb06be 0x31c1588012805b 0x8e4004403d81a6) (w 0x12606180490a82 0x84a03dc1b71675 0x2e4046408f844e 0xe0c004408d8bea))))))) (q (q (q (q (q (q (w 0xb442a4091872a 0x184c35d86e10157 0x202c43d80708173 0x1c40a286e480e3) (w 0x57a038c0b9005a 0x1c39640b9800e 0x4160038a0e81d3 0x295a085c0070aa9)) (q (w 0x1c5494111800e 0x4ae0038b2a824b 0x6ea098c0070fd1 0x1c0bb414d800e) (w 0x566003874c82a3 0x7da0adc007048d 0x1c163415f800e 0x1e003817282c3))) (q (q (w 0x69a00bc01700e1 0x5a038c17d02ae 0x35c276415786c2 0x13f4197807081af) (w 0x55c00b853701ae 0x2ac0a286e280e3 0x1852055c02d00e2 0x1c401680d7828a)) (q (w 0x14dc02e40718156 0x1c4a02ec0270166 0x35c013805d037e 0x5c016807117ba) (w 0xb600b803302ae 0xce09189bb0cdd 0x217406780290245 0x5c016853d120e)))) (q (q (q (w 0xa60f8829a802f 0x11a016c5f31141 0x20c05d89810b42 0x1b9411188ef12fe) (w 0x1b8436c86990232 0x1ab4309867b0176 0xb0c2c34047802e 0x9e41ce885500bb)) (q (w 0x2e3c36c86990dea 0x184c33d80830da2 0x11c37080170d5a 0x13aa023c67b00a2) (w 0x14c426e807181c6 0xc3c1e9839b047e 0x37a055c0bb0dc2 0x2ac02340b387e2))) (q (q (w 0x1ab408c83c50a96 0x11e3688613002e 0xf4c1ce839f00b9 0xc3c05d86d90d32) (w 0x215400b86ad04f2 0x145c601405d8dc2 0x1f41e980ab953a 0xc3c02e89811316)) (q (w 0x5c35686d90d32 0x184c02386e10176 0x19ec09b80fc808f 0x302a02ec0470d76) (w 0x17d206bc05d008e 0x1b840ce81b3007a 0x22c02980a0807b 0x1aec1da823f09d6))))) (q (q (q (q (w 0x2dc2fa805d008e 0x28630980950c26 0x6bc0e089730fe1 0x2c4029828b044a) (w 0x1f542fa80c50722 0x88c00b86130dc2 0x17411f80d70dca 0x31602386bb076a)) (q (w 0x1b1c06fc45b0529 0x1b840508079018a 0x28636880d70dca 0x1aec3ef803d04a1) (w 0x17d201ec6e10446 0x4bc01e80b7013e 0xed420686e50186 0x35c050805d0d76))) (q (q (w 0x56201ec0470c26 0x1b941cb88111702 0xc402d8b96808f 0xf435d812f0202) (w 0x1154055405d8c26 0x1ab436c8699013f 0x28630980bb002e 0x284046814700b5)) (q (w 0x11c097805d00fa 0x1ab430986bb007a 0x136417a4047802e 0x17621286f70056) (w 0x236089823f13fe 0x1aec3098bdd008d 0xe2c0978048808f 0xf6023803d0093)))) (q (q (q (w 0x150411f8239056d 0x11c1da803c8143 0x54c2438768807b 0x2faa023c4b1095e) (w 0xed405040c5823e 0x13f429b84f88143 0x18c35740d784f2 0xc3c486815080c7)) (q (w 0x1b4c1cb860b0176 0x2da207ec0270d66 0x1c1c09284590482 0xe5c18784fd0a6e) (w 0xe6c3c74101807a 0x8ac13c81510cde 0x18c07e83970202 0x66a080c017007a))) (q (q (w 0x6dc03d8057014e 0x304095809d0172 0x13ac060823b00a6 0xfc09785f700af) (w 0xa6c07a839b0062 0x19f404187c90dea 0x18c07e830f04f2 0xf4080813f002e)) (q (w 0x17dc4d2815a80f7 0x1bd414d839b007e 0x5c03180fd04f2 0xf4080813f061e) (w 0x1e40fc409d80f6 0xf403d8181013a 0x2761cb815080f7 0xb4416e80f10151)))))) (q (q (q (q (q (w 0x2d409783c30012 0x14dc09283970e0e 0x2741cd83d309fa 0x1ec303803d061e) (w 0x2de203dc07b0c2a 0xf41cb80bb0422 0x289c369409d80f6 0xf40318027013a)) (q (w 0x1aca04ec07b002e 0x5c031802701ae 0x95a053c03d027e 0x8fc22c87bf090a) (w 0x4fc1cb85370e0e 0x27405380830cde 0x1ec01e801700c6 0xc3c3ae8706813b))) (q (q (w 0x1ec0d7803d072e 0x27430a809d0c0e 0x1ebc19a815e80f7 0x19e40c0898b00f2) (w 0x1ae43718397102a 0xf403d801700c6 0x1ec09486b8813b 0x11d40fa40a7813a)) (q (w 0x86408681950d8a 0x8fc19a8105024a 0x1e43d784fd16f2 0x205433c809d014e) (w 0x1ec37183970d72 0x184400b803d00c6 0x1ee01e856300f6 0x19b40c080a503f1)))) (q (q (q (w 0xf400b807b00a2 0x22e0458012813b 0x2aa053c18103f2 0x8d449e898b00fa) (w 0x2ec03d830f1302 0x29c01e409d813a 0x2ec04e87468157 0x144053866e813b)) (q (w 0x27604e807b007a 0x19e204fc07d013d 0x1aac01e8815014e 0x27604e86b9002e) (w 0x29e04e87f700f5 0xc2405cc4610ed9 0x6bc3fd86df14a6 0x35e35a86830446))) (q (q (w 0xc246048a970541 0x35c1118aff0606 0x1acc35a868304f2 0x5c05386a1004e) (w 0x29e04e803d00f6 0x1a5405d809f0251 0xdd45cf409f8daa 0xe41e8856d0132)) (q (w 0x10c04f80bb03da 0x1aac36a869500f6 0x27405386b9002e 0x276013860a8073) (w 0x88c30081490d0d 0x27413c860d00f6 0x181c187803d0c0a 0x17fa04fc0170072))))) (q (q (q (q (w 0xa44055824d0462 0xe7c1ce860104a2 0x222c133860d0446 0x181404e83ed00f6) (w 0xe400b8607007a 0xf2459640a7813e 0x181c04f80a708b6 0x15e204fc07b0072)) (q (w 0x18042c6859104fe 0xc3c27482790c1a 0x9c305845106ea 0x5c3038605013e) (w 0x29e01c803d00f6 0x16742cd808502d9 0x17fc49f826b038e 0x2ac1f6888b01ca))) (q (q (w 0x13a43068601014e 0x182c2288375061e 0x181c302809f004e 0xe401e807b002e) (w 0xc3c05c8686810b 0x11a04fc85304f2 0x11441ba8279061e 0xc3c300809f09d2)) (q (w 0x9c305860d035e 0x181c03d8605007a 0x184404280170072 0x158c01e40398072) (w 0x14403140398072 0x6043368017007a 0xf400b8039039a 0x1fba042cbdd00f7)))) (q (q (q (w 0x1ec031822304f6 0xf404286a10a92 0x13ba031c0170072 0x26ac092407b8302) (w 0xe2c13883e2810b 0x27e2a483650186 0xad2042c4fd0109 0xe44eb822f1682)) (q (w 0xe4408803d00c6 0xfc02d85f6814f 0x20c09780990062 0xe4053813f0176) (w 0xc60288063007a 0x19bc09780bb00d9 0x1fba018c0390062 0xc401c803d019e))) (q (q (w 0xf401c80cf00f6 0xc601c803d0a7a 0xfe004826f08dd 0x1aca02dcbdd0061) (w 0xe401e80271376 0x1b460c803280db 0xe401e812300b6 0x8b2019c03100c6)) (q (w 0x1b6018806304aa 0xe401380a10d65 0x26602d803d0066 0x13641f589b90a5d) (w 0x8fc10081ff007e 0x28435840a78a7a 0xcc04c8279014e 0xf402d803900c6)))))))) (q (q (q (q (q (q (q (w 0x9ac0d281c2814f 0x204409f87731542 0x8fc10081ff0012 0x14f4103884701c2) (w 0x26413c80a70066 0x18c018804300b6 0x264036803d0072 0x12543bd80e88063)) (q (w 0x1ec2ff4033858a 0x18e1e3868680b7 0x1b601e81ef0071 0x11c417f874f0815) (w 0x1ee13c80d501de 0x33c02d806d00e9 0xf401c80310a7a 0xc437a860480b7))) (q (q (w 0xc404e406d802e 0x25ac3044099807a 0xf40ee8a3d0246 0x5c01886050072) (w 0x7fc167803e813b 0xc4302823f0402 0xe401e853d002e 0xfe018809d0bfe)) (q (w 0x14f41008b410011 0x2742ff80391022 0xf7a053c031007a 0x128c055c39d073e) (w 0x5c01886050c02 0x8408f40178072 0x1e42a881c51142 0x304027892500da)))) (q (q (q (w 0x5c3a885db0642 0x8040ff8009057e 0xe429e8027047e 0x182404e85ff007a) (w 0xc40538615007e 0xe200bc09900b6 0xf40188607013e 0x1aa40054017802e)) (q (w 0x5bc0ee81a90af6 0x9f401a829a8017 0x9e27180e28043 0x1d1c0b7839b006d) (w 0x3427e830f0f52 0xc0c280bb0146 0x32c3574031802e 0x5c00180310cfa))) (q (q (w 0xde09780568063 0x1d1c2f4839b01a6 0x4e408980bb062a 0xc400184fd00be) (w 0x1b2201cc017042e 0xb0c0878273044a 0x1ea43bb856d00d6 0x1abc05d8113061e)) (q (w 0xc01880390da6 0x19b2018c017042e 0x14243d480030406 0x85c3d48115002e) (w 0x29401640398062 0xb8433b800904ca 0x1a943868113025e 0xd9c08a80170006))))) (q (q (q (q (w 0x85c3d484e70006 0xdcc3a384550072 0x2ec01880170eee 0x64449981c8805b) (w 0x1aac36a869502aa 0x2ec00b86e30006 0xc01686ab00be 0x4e4369402d802e)) (q (w 0xce401384ea8063 0xb65ee802c804f 0xa3c10c82430e45 0x1abc00684fd0e76) (w 0xc3c01080030cda 0xb0c035400d802e 0xc3c3d4827904fe 0x1a43e740218eee))) (q (q (w 0xc542f480d3081a 0x84357800d09fa 0x85c00187470736 0x2ec00b802d061e) (w 0x3409086aa801b 0x75a006c0170006 0x259403084d30a1a 0x1d1c3bb83730e1a)) (q (w 0x19fc05d821708aa 0x24c31540218d56 0xe740f8806f03fa 0x1ea41878af90536) (w 0x7c404d403984f2 0x11542b6897f0b3a 0x8401c86950176 0xb410b8003001a)))) (q (q (q (w 0x2b2006cbdd002e 0x1af435086b50196 0x8600b80030276 0x9c00982cd16fd) (w 0x1f9c0488027809e 0x8fc06980370786 0x32c33781130152 0x139c1b38021016a)) (q (w 0x1acc00b80030d42 0xc0c3c54021801a 0x2d8c0f9402d84ea 0x19bc3f8822f01ea) (w 0x1440d787310382 0x4ec35e84e70042 0x5c00686b90006 0x9344f988e88043))) (q (q (w 0x2df4111820d025a 0x9e409d86bd0d6a 0xe600b80030d42 0x18ac4b2832b043d) (w 0x20c07c854f0dea 0x305c37a403d84f2 0xbc009403f84f2 0xfc03c81a10512)) (q (w 0xe405a854b047e 0x200c2f5840d09ce 0x8401e866f04f2 0xc350813b0d7a) (w 0x5c35c86b50d06 0xbc4358402f801a 0x6f4116885304ca 0x1af4010840d005e)))))) (q (q (q (q (q (w 0x3435c86a10276 0x3600b84e70006 0x15b41ce822303bd 0x183430084550e8e) (w 0x181408e86070c22 0x8600680170006 0xf0c04880270011 0x8fc08980d3006e)) (q (w 0x2a409780510bfe 0x139c1b38021016a 0x5c0018605023a 0x180a010c00d0c16) (w 0x5ec033402786e6 0x183401080c900a2 0x4743038611061e 0x5c00680030c0a))) (q (q (w 0x334233807e8043 0x11c07385931172 0xa6c007859d0b36 0x49c2af8a84801f) (w 0x22c403284170032 0x12c4265862b0912 0x260450380f70956 0xa6c007837508c2)) (q (w 0x8413f82791586 0x1814187811d004e 0x1804308860d0c0e 0x3600b8003001a) (w 0x1e6403c82731019 0xd7c5348265012e 0x7420a400f8086 0x88c08b401d8826)))) (q (q (q (w 0x4443574021811e 0x2282013c0170006 0x88c0eb81c5014a 0xc028866d0226) (w 0x1f6438b402f802e 0x14433681c10446 0xbc021809700f2 0x5c013800309ce)) (q (w 0x5c00186a5001a 0x1cec39f866c804f 0xc35787350432 0x129c00e402f802e) (w 0x134c07f8ac70346 0x14414a81d708c6 0x5ec00186a70446 0xbc0108017005e))) (q (q (w 0xc33f86a7001a 0x154a00ec017004e 0x4d2010c5710212 0x2b1a013c2a30552) (w 0x15ec57487f1030e 0x1f401085a9004e 0x23c55586d7012e 0x20c3cd803c804f)) (q (w 0xa6a017c2790502 0x269408540378606 0xed402280d3009a 0x2fa42fb8039825e) (w 0x17c00680cb0cfa 0x13aa01ec017003a 0x6c41da80b100a6 0x25c05a85f700f2))))) (q (q (q (q (w 0x10c3f08aab027a 0xcec0068031007a 0xf600b801d00be 0xf1403b80390cf9) (w 0x200c2fb801700be 0xe600b805f04f2 0x2e8402c80530189 0x9a40d8839b0162)) (q (w 0x25c05a830900f2 0xb43f0825d0f16 0x17dc01c80431576 0xf420682791006) (w 0x12f4104805f001a 0x249a016c017003a 0x27ac34b82210436 0x19c201cc0b70faa))) (q (q (w 0x17ba01ec6730166 0x364059404797d2 0x2fa40ed84590bda 0x11c06f8223052a) (w 0x134045810a808f 0xed4097804501a6 0xf2022c0cb0ce6 0x76c22c845b01b2)) (q (w 0x1c201ec223052a 0x88c0eb81c5047e 0x8fc4d9832c809b 0xf2027c0c7076a) (w 0x32c0238045009a 0xf6016801d001a 0x9a01cc0390bc5 0xf402188a502f6)))) (q (q (q (w 0xb400e800d078a 0x2a5c0688036804f 0x209450385130c1e 0x88c1da823f0d3a) (w 0xbc52080390bca 0x9e44018281078a 0x134c4b28a96805f 0x5140eb84610c1e)) (q (w 0x88c13c8281052a 0xbc1e2804f0352 0x9c016801d001a 0x9e0018016803b) (w 0x1e41bb87fb0e01 0x2d9400288a10b56 0x2cc362847f07f2 0x13540e580d90226))) (q (q (w 0x19e422c82cb038a 0x51414a81d703b6 0x88c34a86cf0196 0xf1400b805f0dc6) (w 0x7401386ab001a 0x1f401085c0800b 0x25c0dc82cb08d2 0x1b5c0a28add052a)) (q (w 0x224a010caab0086 0x84002402d8236 0x9c355805f0dc6 0x7436a8695002e) (w 0x7400186aa800b 0xb8c014402f802e 0x183c1bb8a970b52 0x1a743b085130596))))))) (q (q (q (q (q (q (w 0x88c33c823f076a 0x17c13c86e300ee 0x1a5400683c5005e 0x5c002801d0daa) (w 0x182c07d800c800b 0x181200ec0050c0a 0x5c00280298006 0xde5608074805f)) (q (w 0x116c06c80b30c11 0x88c14a81db08b2 0x182c0178ac10c2a 0x47201cc0050c22) (w 0x14017801700a2 0x75c5788abc807b 0x281c289860f02f6 0x88c1da869d042a))) (q (q (w 0x3401e85ff047e 0x184408e82790c02 0x1401780170072 0x11605f8b1c8073) (w 0x1142ff802d0025 0x214c11786090082 0x7040a7818f0e62 0x183430883c509ce)) (q (w 0x2b0430a860b0072 0x1400b800d003a 0x5c08e802e8027 0x13c006401d800a) (w 0x2bdc30480410bb6 0xe4009801d09ce 0xf42ff80170c22 0x4dc3574005800a)))) (q (q (q (w 0x4e00186a4801b 0x9c35785390109 0xb6001866c803b 0xbe00b80030019) (w 0x1a9a00ec01d0009 0xc35740398006 0x6c401582f4807b 0x8c21286f709b2)) (q (w 0x123c065867d0226 0x5c19d803102d6 0x5c002801d00be 0x9c5ee813a803b) (w 0xae00b803d003a 0x3c00680070cd9 0x5c009803d0056 0x72003c01d000a))) (q (q (w 0x269c4eb400d97ba 0x128c5a6848f0cfa 0xc400686bd11d6 0x14003833b00be) (w 0x82c0054007802e 0x1e0411a82310466 0x88c3878a3502c6 0x8fc02e400b8176)) (q (w 0x44c001848f0046 0x4c0b5800b005a 0xc350400d802e 0x4c0b08017001a) (w 0x1e40d0400d802e 0x1a8c3e687750182 0x8fc35087370176 0x4c01385e911d6))))) (q (q (q (q (w 0x14401682230a02 0x5c0038005001a 0x15b422a81de801b 0x1a2c35980bb12fe) (w 0x28d2007c2350446 0x2ec005878100e6 0x19ba005c2350446 0x123c00580cb011a)) (q (w 0x1c002800f02d6 0x122005c00d0676 0x2e002800b076a 0x2c45282350041) (w 0x142518007001a 0xc12288dc800f 0x2ec00b80890432 0x71c4a380868017))) (q (q (w 0x3e0bf8016801b 0x3c017873f0059 0x1400b803d0016 0xc05086a08017) (w 0x14401682af0027 0xe400284a30016 0x19fa005c01717d2 0x4c01640038006)) (q (w 0x5c001800a8027 0x2e02f86bc8007 0x2daa00ec1850cf9 0x156426983ed0ad6) (w 0x26c040803b04b2 0x865208b7d012a 0x15342ca8035020d 0xaf2011c5670ad6)))) (q (q (q (w 0x291c20b8a550032 0x3ac0ec84d309aa 0x40a00cc2790502 0x1c8439d81cf02d2) (w 0x9e41408a410106 0xaf420b402782f6 0x76411384d3148e 0xec14c801103b6)) (q (w 0x5ec13c82810002 0x89c09980dc8003 0x5400080230032 0x290413c817b004e) (w 0x4605d80208003 0x2c03b80a10039 0xcec25180010022 0x6244fd4001802e))) (q (q (w 0x1e6c52384170036 0x4152825b0c32 0x14251800304f2 0x1f1c55f4001800e) (w 0x20fc006400381b6 0x27d405d8013038e 0x1f8404b80030072 0x5c4528007000a)) (q (w 0x277a001c0010086 0x183c0a2800f169a 0x1f8405a83cb14a6 0xb04134839b05fe) (w 0xa043c582e3045a 0xc25188a504f2 0x600280070002 0xdc001c0170052)))))) (q (q (q (q (w 0x5ac04640078002 0x1c2ff400b891e 0x182c001833b0016 0x1eb2003c001000a) (w 0x9e43a181d700c6 0xb2428a400b8c02 0x361838375052e 0x88c006860d0015)) (q (w 0xc13c8001023a 0x1b9a005c017000e 0x3400580ab159e 0x5c08e822304f2) (w 0x430080070006 0x12fa005c0050946 0xe9c57d8009090a 0x50403d81310736))) (q (q (w 0x2fac29740098a82 0x2924423848501ea 0xfc03c80090c12 0x2c3038541058a) (w 0x1402885ff047e 0x1c0018001023a 0x12c0124007802e 0xf0c07687e3029a)) (q (w 0x1dd423d83f1085a 0x4bc2ed81430c12 0x474111833b0d26 0x123c0018017000e) (w 0x26000860b000a 0xc5c0ae803301e5 0x2e2a08775085a 0x181c00587370c11)))) (q (q (q (w 0x182c19d80050012 0x4003811d0446 0x152004c003002e 0x9e4057858d0bce) (w 0x872005c5810b2e 0x52c05e85c505c6 0x3dc4bd82c30c1e 0x210c125400d84f2)) (q (w 0x9b40ba400f833e 0xa7c16185d10a26 0x9e4006800b0b02 0x1d041358ad28017) (w 0x23c0058773108e 0x2413c8223001e 0x18340038003023a 0x1425180010c02))) (w 0x1f002e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h58 h59 h64 h74 h78 h79 h96 h100 h106 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u78 (R u74 Z492 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z498 74) 78) 106)
  have u66 := (R u106 (R u78 (R u74 Z503 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z504 74) 78) 106)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2506856 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1449 21),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3926 u76 76)⟩,⟨Z521,Z1785,Z2802,Z4084⟩,⟨Z954,(R u36 Z2016 36),(R u121 Z3138 121),Z954⟩,⟨(R u21 Z1130 21),(R u106 Z2361 106),Z3525,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1511 32),Z2639,Z3991⟩,⟨(R u78 (R u74 Z698 74) 78),(R u37 Z1875 37),Z2855,Z4124⟩,⟨Z988,Z2053,(R Z3210 u122 122),Z988⟩,⟨Z1189,(R (R Z2406 u15 15) u63 63),Z3668,Z1189⟩⟩,⟨⟨(R u36 Z160 36),(R u127 (R u79 Z1599 79) 127),(R Z2696 u100 100),Z4025⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1906 37),Z2907,Z4142⟩,⟨Z1038,Z2188,(R u127 Z3298 127),Z1038⟩,⟨Z1224,(R u127 (R u79 Z2427 79) 127),Z3813,Z1224⟩⟩,⟨⟨(R u79 Z344 79),(R u101 (R u65 Z1703 65) 101),Z2767,(R Z4045 u90 90)⟩,⟨Z898,Z1958,(R u121 Z2943 121),Z4162⟩,⟨Z1076,(R u106 Z2252 106),Z3357,Z1076⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2483,(R Z3901 u90 90),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1462 21),(R Z2592 u122 122),(R Z3932 u76 76)⟩,⟨(R Z538 u15 15),(R Z1812 u100 100),Z2813,Z4088⟩,⟨Z962,(R u36 Z2023 36),Z3158,Z962⟩,⟨(R u21 Z1142 21),(R u106 Z2367 106),Z3608,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1525 u14 14),(R Z2645 u123 123),Z4002⟩,⟨(R u78 (R u74 Z709 74) 78),(R u37 Z1885 37),Z2875,Z4128⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2064,(R u127 Z3247 127),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1196 32),(R u79 Z2412 79),Z3745,(R u32 Z1196 32)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R u32 Z1620 32),(R u37 (R u21 Z2710 21) 37),Z4029⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z2911,Z4146⟩,⟨(R u21 Z1044 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3307,(R u21 Z1044 21)⟩,⟨(R u57 Z1242 57),Z2439,Z3820,(R u57 Z1242 57)⟩⟩,⟨⟨Z400,(R u36 Z1725 36),Z2776,Z4051⟩,⟨Z904,(R u37 Z1969 37),Z3095,Z904⟩,⟨(R u21 Z1081 21),Z2276,Z3491,(R u21 Z1081 21)⟩,⟨Z1368,Z2487,Z3908,Z1368⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1484 85),Z2613,(R Z3936 u76 76)⟩,⟨Z558,(R u36 Z1822 36),Z2838,Z4092⟩,⟨Z970,(R u36 Z2029 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z970⟩,⟨(R u85 Z1166 85),(R u78 Z2371 78),Z3632,(R u85 Z1166 85)⟩⟩,⟨⟨Z141,(R u32 Z1554 32),Z2677,Z4010⟩,⟨(R u79 Z775 79),(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4133⟩,⟨Z1017,(R u121 (R u106 Z2096 106) 121),(R u127 (R Z3260 u123 123) 127),Z1017⟩,⟨Z1201,(R u127 Z2416 127),Z3753,Z1201⟩⟩,⟨⟨Z289,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),(R Z4034 u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),(R u57 Z2926 57),Z4151⟩,⟨(R u85 Z1060 85),Z2211,Z3319,(R u85 Z1060 85)⟩,⟨(R u121 Z1274 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825,(R u121 Z1274 121)⟩⟩,⟨⟨Z404,(R (R Z1761 u66 66) u100 100),Z2792,Z4057⟩,⟨(R (R Z930 u66 66) u90 90),(R u101 Z1986 101),(R (R Z3101 u122 122) u123 123),(R (R Z930 u66 66) u90 90)⟩,⟨(R u85 Z1103 85),Z2329,Z3501,(R u85 Z1103 85)⟩,⟨(R Z1391 u123 123),(R u121 Z2516 121),Z3913,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3983 u90 90)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2842,Z4097⟩,⟨Z980,Z2046,(R Z3205 u122 122),Z980⟩,⟨(R u85 Z1171 85),(R u78 Z2375 78),Z3661,(R u85 Z1171 85)⟩⟩,⟨⟨Z155,(R u127 (R u79 Z1595 79) 127),Z2684,Z4018⟩,⟨Z795,(R u101 Z1896 101),Z2897,Z4137⟩,⟨Z1033,(R (R u106 Z2164 106) u122 122),(R u127 Z3292 127),Z1033⟩,⟨Z1215,(R u79 Z2421 79),Z3757,Z1215⟩⟩,⟨⟨(R u79 Z334 79),(R u37 (R u1 Z1677 1) 37),Z2753,(R Z4041 u90 90)⟩,⟨Z883,(R u101 Z1938 101),(R u121 Z2939 121),Z4156⟩,⟨(R u85 Z1065 85),(R Z2220 u123 123),Z3325,(R u85 Z1065 85)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2466,Z3870,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z512,(R u36 Z1773 36),Z2796,Z4061⟩,⟨Z943,(R u101 Z1997 101),(R u57 Z3112 57),Z943⟩,⟨(R u85 Z1108 85),(R (R Z2354 u14 14) u42 42),Z3519,(R u85 Z1108 85)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z2560,(R Z3921 u76 76),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1452 21),(R Z2588 u122 122),(R Z3927 u76 76)⟩,⟨Z522,Z1808,Z2803,Z4085⟩,⟨Z956,(R u36 Z2017 36),(R u127 (R u121 Z3143 121) 127),Z956⟩,⟨(R u21 Z1131 21),(R u106 (R u78 Z2362 78) 106),Z3545,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1513 32),(R Z2641 u123 123),Z3992⟩,⟨(R u78 (R u74 Z702 74) 78),(R u37 Z1876 37),Z2859,Z4125⟩,⟨Z989,Z2057,(R u127 Z3239 127),Z989⟩,⟨(R u32 Z1191 32),(R (R Z2408 u15 15) u63 63),Z3670,(R u32 Z1191 32)⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1608 32),(R Z2698 u100 100),Z4026⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1907 37),Z2908,Z4143⟩,⟨Z1039,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3301,Z1039⟩,⟨Z1227,(R u127 (R u79 Z2428 79) 127),Z3814,Z1227⟩⟩,⟨⟨Z345,(R u101 (R u65 Z1704 65) 101),Z2768,(R Z4046 u90 90)⟩,⟨Z899,(R u37 Z1959 37),(R u121 Z2944 121),Z4163⟩,⟨(R u21 Z1077 21),Z2255,Z3427,(R u21 Z1077 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2484,Z3902,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u85 Z1475 85),(R Z2593 u122 122),(R Z3933 u76 76)⟩,⟨(R u79 Z555 79),(R Z1813 u100 100),(R Z2830 u63 63),Z4089⟩,⟨Z967,Z2025,Z3167,Z967⟩,⟨(R u21 Z1144 21),(R u106 (R u78 Z2368 78) 106),Z3610,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1536 78),(R Z2646 u123 123),Z4004⟩,⟨(R u79 Z756 79),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4129⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2076 57),(R u127 Z3257 127),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1197 32),Z2413,Z3746,(R u32 Z1197 32)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4030⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u57 Z2923 57),Z4148⟩,⟨(R u21 Z1046 21),Z2200,(R Z3316 u96 96),(R u21 Z1046 21)⟩,⟨(R u57 Z1245 57),Z2444,Z3821,(R u57 Z1245 57)⟩⟩,⟨⟨Z401,(R u36 Z1728 36),Z2778,Z4052⟩,⟨Z906,(R u37 Z1970 37),Z3096,Z906⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3495,(R u21 Z1083 21)⟩,⟨Z1373,Z2488,Z3909,Z1373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u85 Z1490 85),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3937 u76 76)⟩,⟨Z570,(R u36 Z1825 36),Z2839,Z4093⟩,⟨Z971,(R u36 Z2030 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z971⟩,⟨(R u85 Z1167 85),(R u106 Z2372 106),Z3635,(R u85 Z1167 85)⟩⟩,⟨⟨Z149,(R u32 Z1558 32),Z2678,Z4012⟩,⟨(R u79 Z776 79),(R u101 Z1892 101),Z2887,Z4134⟩,⟨Z1024,(R u121 Z2102 121),(R u127 (R Z3262 u123 123) 127),Z1024⟩,⟨(R u32 Z1202 32),(R u79 Z2417 79),Z3754,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z331 79),Z1659,(R u101 (R u85 Z2742 85) 101),(R Z4036 u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1935 101),(R u57 Z2927 57),Z4152⟩,⟨(R u85 Z1061 85),Z2214,Z3321,(R u85 Z1061 85)⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨Z405,Z1765,Z2793,Z4058⟩,⟨(R (R Z934 u66 66) u90 90),(R u101 Z1987 101),(R (R Z3102 u122 122) u123 123),(R (R Z934 u66 66) u90 90)⟩,⟨(R u85 Z1104 85),Z2332,Z3505,(R u85 Z1104 85)⟩,⟨(R Z1392 u123 123),Z2537,Z3914,(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1501 32),(R (R Z2620 u59 59) u179 179),(R Z3984 u90 90)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u127 Z2849 127),Z4098⟩,⟨Z982,Z2047,(R Z3206 u122 122),Z982⟩,⟨Z1180,Z2382,Z3663,Z1180⟩⟩,⟨⟨(R u36 Z156 36),(R u79 Z1596 79),Z2686,Z4020⟩,⟨(R u32 Z796 32),(R u101 Z1898 101),Z2900,Z4138⟩,⟨Z1035,Z2170,(R u127 Z3293 127),Z1035⟩,⟨Z1218,(R u127 (R u79 Z2424 79) 127),Z3773,Z1218⟩⟩,⟨⟨(R u79 Z335 79),(R u37 (R u1 Z1678 1) 37),Z2764,(R Z4042 u90 90)⟩,⟨Z894,(R u101 Z1939 101),(R u121 Z2940 121),Z4157⟩,⟨(R u85 Z1066 85),(R Z2221 u123 123),Z3327,(R u85 Z1066 85)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2473,(R Z3895 u76 76),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z515,(R u36 Z1774 36),Z2797,Z4062⟩,⟨Z944,(R u101 Z1998 101),(R Z3129 u63 63),Z944⟩,⟨(R u85 Z1109 85),(R u106 Z2356 106),Z3521,(R u85 Z1109 85)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3922 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1455 21),(R Z2589 u122 122),(R Z3930 u76 76)⟩,⟨Z528,Z1809,Z2806,Z4086⟩,⟨Z957,Z2019,(R u127 (R u121 Z3144 121) 127),Z957⟩,⟨(R u21 Z1133 21),(R u78 Z2365 78),Z3546,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1515 32),(R Z2642 u123 123),Z3998⟩,⟨(R u78 (R u74 Z703 74) 78),(R u37 Z1878 37),Z2862,Z4126⟩,⟨Z992,(R Z2058 u100 100),(R u127 Z3245 127),Z992⟩,⟨(R u32 Z1193 32),Z2409,Z3742,(R u32 Z1193 32)⟩⟩,⟨⟨Z162,(R u32 Z1609 32),(R Z2699 u100 100),Z4027⟩,⟨(R u79 Z812 79),(R u37 Z1908 37),Z2909,Z4144⟩,⟨Z1040,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3302,Z1040⟩,⟨Z1235,Z2435,Z3816,Z1235⟩⟩,⟨⟨Z370,Z1712,Z2770,(R Z4047 u90 90)⟩,⟨Z901,(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4165⟩,⟨(R u21 Z1078 21),(R u106 Z2261 106),Z3473,(R u21 Z1078 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2485,Z3904,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1478 85),Z2594,(R Z3934 u76 76)⟩,⟨(R u79 Z556 79),(R Z1814 u100 100),(R Z2832 u63 63),Z4090⟩,⟨Z968,Z2026,Z3178,Z968⟩,⟨(R u85 Z1156 85),Z2369,Z3612,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1546 78),Z2674,Z4007⟩,⟨(R u79 Z773 79),(R u101 Z1889 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4130⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R u127 (R Z3258 u123 123) 127),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1199 32),(R u127 Z2414 127),Z3747,(R u32 Z1199 32)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z4031⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),(R u57 Z2924 57),Z4149⟩,⟨(R u21 Z1052 21),Z2201,Z3317,(R u21 Z1052 21)⟩,⟨(R u57 Z1248 57),Z2450,Z3823,(R u57 Z1248 57)⟩⟩,⟨⟨Z402,(R Z1737 u42 42),Z2790,Z4055⟩,⟨Z908,(R u37 Z1972 37),(R (R Z3099 u122 122) u123 123),Z908⟩,⟨(R u21 Z1084 21),(R u37 Z2291 37),Z3496,(R u21 Z1084 21)⟩,⟨(R Z1389 u123 123),(R u57 Z2490 57),Z3910,(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u85 Z1493 85),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3938 u76 76)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u36 Z1831 36),(R u127 Z2840 127),Z4095⟩,⟨Z972,Z2031,(R (R (R Z3184 u58 58) u64 64) u190 190),Z972⟩,⟨(R u85 Z1168 85),(R u106 (R u78 Z2373 78) 106),Z3639,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1579 u15 15) u63 63),Z2680,Z4014⟩,⟨Z777,(R u101 Z1894 101),Z2890,Z4135⟩,⟨Z1026,(R u106 Z2154 106),(R u127 (R Z3263 u123 123) 127),Z1026⟩,⟨Z1205,(R u127 (R u79 Z2418 79) 127),Z3755,Z1205⟩⟩,⟨⟨Z332,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z4037 u90 90)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),(R u57 Z2928 57),Z4154⟩,⟨(R u85 Z1062 85),(R Z2217 u123 123),Z3322,(R u85 Z1062 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z420 1),(R u36 Z1770 36),Z2794,Z4059⟩,⟨Z936,(R u101 Z1995 101),Z3105,Z936⟩,⟨(R u85 Z1106 85),Z2343,Z3506,(R u85 Z1106 85)⟩,⟨(R Z1393 u123 123),Z2541,Z3915,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1504 32),Z2623,Z3986⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u127 Z2850 127),Z4099⟩,⟨Z983,Z2051,(R Z3207 u122 122),Z983⟩,⟨Z1182,Z2383,Z3665,Z1182⟩⟩,⟨⟨(R u36 Z157 36),(R u127 Z1597 127),Z2688,Z4021⟩,⟨(R u32 Z797 32),(R u101 (R Z1904 u69 69) 101),Z2903,Z4139⟩,⟨Z1036,Z2181,(R u127 Z3295 127),Z1036⟩,⟨Z1220,(R u127 Z2425 127),Z3810,Z1220⟩⟩,⟨⟨Z336,(R u101 (R u65 Z1692 65) 101),Z2765,(R Z4043 u90 90)⟩,⟨Z896,(R u101 Z1941 101),(R u121 Z2941 121),Z4158⟩,⟨(R u85 Z1073 85),(R Z2222 u123 123),Z3328,(R u85 Z1073 85)⟩,⟨Z1341,Z2478,Z3899,Z1341⟩⟩,⟨⟨Z516,(R u36 Z1775 36),Z2798,Z4063⟩,⟨Z945,(R u101 Z2000 101),(R u127 (R u121 Z3132 121) 127),Z945⟩,⟨(R u85 Z1111 85),Z2358,Z3522,(R u85 Z1111 85)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3923 u76 76) u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u21 Z1458 21),(R Z2591 u122 122),(R Z3931 u76 76)⟩,⟨Z532,Z1811,Z2812,Z4087⟩,⟨Z959,(R u36 Z2022 36),(R u121 Z3150 121),Z959⟩,⟨(R u21 Z1140 21),(R u106 Z2366 106),Z3602,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1518,(R Z2644 u123 123),Z4000⟩,⟨(R u78 (R u74 Z708 74) 78),(R u37 Z1879 37),Z2863,Z4127⟩,⟨Z995,(R Z2059 u100 100),(R u127 Z3246 127),Z995⟩,⟨Z1195,(R u127 Z2411 127),Z3743,Z1195⟩⟩,⟨⟨Z173,(R u32 Z1614 32),Z2700,Z4028⟩,⟨(R u78 Z818 78),(R u37 Z1910 37),Z2910,Z4145⟩,⟨Z1041,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3304,Z1041⟩,⟨(R u57 Z1239 57),Z2437,Z3817,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z379 u136 136),(R u36 Z1724 36),Z2771,(R Z4048 u90 90)⟩,⟨Z903,(R u37 Z1961 37),Z3052,Z903⟩,⟨(R u21 Z1080 21),(R (R Z2274 u76 76) u100 100),Z3488,(R u21 Z1080 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2486,Z3905,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1481 85),Z2610,(R Z3935 u76 76)⟩,⟨(R u79 Z557 79),(R u36 Z1819 36),(R u127 Z2837 127),Z4091⟩,⟨Z969,(R u36 Z2028 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z969⟩,⟨(R u85 Z1157 85),(R u78 Z2370 78),Z3613,(R u85 Z1157 85)⟩⟩,⟨⟨Z139,Z1553,Z2675,Z4008⟩,⟨(R u79 Z774 79),(R u101 Z1890 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4131⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 (R u106 Z2093 106) 121),(R u127 (R Z3259 u123 123) 127),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1200 32),(R u79 Z2415 79),Z3752,(R u32 Z1200 32)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z4032⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R u57 Z2925 57),Z4150⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2205,Z3318,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1251 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824,(R u57 Z1251 57)⟩⟩,⟨⟨Z403,(R u106 Z1755 106),Z2791,Z4056⟩,⟨Z922,(R u101 Z1985 101),(R (R Z3100 u122 122) u123 123),Z922⟩,⟨(R u21 Z1085 21),Z2325,Z3500,(R u21 Z1085 21)⟩,⟨(R Z1390 u123 123),Z2511,Z3911,(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1496,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3982⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u127 Z2841 127),Z4096⟩,⟨Z979,Z2045,Z3204,Z979⟩,⟨(R u85 Z1170 85),(R u106 (R u78 Z2374 78) 106),Z3641,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u127 Z1592 127),Z2682,(R Z4017 u90 90)⟩,⟨(R u32 Z794 32),(R u101 Z1895 101),Z2896,Z4136⟩,⟨Z1029,(R u106 (R u74 Z2158 74) 106),(R u127 Z3291 127),Z1029⟩,⟨Z1214,(R u127 Z2420 127),Z3756,Z1214⟩⟩,⟨⟨Z333,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),(R Z4040 u90 90)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4155⟩,⟨(R u85 Z1064 85),(R Z2219 u123 123),Z3323,(R u85 Z1064 85)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2462,Z3868,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u36 Z1771 36),Z2795,Z4060⟩,⟨Z941,(R u101 Z1996 101),(R u57 Z3111 57),Z941⟩,⟨(R u85 Z1107 85),(R (R Z2351 u14 14) u42 42),Z3517,(R u85 Z1107 85)⟩,⟨Z1429,Z2551,Z3916,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1507,Z2626,Z3989⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1873 37),(R u127 Z2852 127),Z4100⟩,⟨Z985,Z2052,(R Z3209 u122 122),Z985⟩,⟨(R u32 Z1187 32),Z2387,Z3666,(R u32 Z1187 32)⟩⟩,⟨⟨(R u36 Z159 36),(R u127 (R u79 Z1598 79) 127),Z2691,Z4024⟩,⟨(R (R Z799 u14 14) u15 15),Z1905,Z2906,Z4141⟩,⟨Z1037,Z2183,(R u127 Z3296 127),Z1037⟩,⟨Z1221,(R u79 Z2426 79),Z3811,Z1221⟩⟩,⟨⟨(R u79 Z343 79),(R u101 (R u65 Z1698 65) 101),Z2766,(R Z4044 u90 90)⟩,⟨Z897,Z1957,(R u121 Z2942 121),Z4159⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 Z2250 106),Z3352,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1358,Z2482,Z3900,Z1358⟩⟩,⟨⟨Z520,Z1782,Z2799,Z4083⟩,⟨Z946,Z2011,(R u121 Z3137 121),Z946⟩,⟨Z1129,(R u78 Z2359 78),Z3524,Z1129⟩,⟨Z1447,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3924 u76 76),Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
