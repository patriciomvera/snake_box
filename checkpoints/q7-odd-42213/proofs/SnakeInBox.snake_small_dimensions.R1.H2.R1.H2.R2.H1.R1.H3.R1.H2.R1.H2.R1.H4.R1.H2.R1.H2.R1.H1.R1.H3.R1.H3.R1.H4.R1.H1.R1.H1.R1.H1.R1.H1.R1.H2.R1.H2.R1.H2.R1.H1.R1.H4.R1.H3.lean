import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2743046 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686285) (lf 14765719748) (lf 141304359002337)) (node (lf 79174032212100) (lf 29140413874196) (lf 17114603743) (lf 3342663)) (node (lf 2214764553) (lf 17248526497) (lf 1117024664621465828) (lf 14362632278)) (node (lf 8412526037914533249156) (lf 6241755205) (lf 62129789599792) (lf 15436636262))) (node (node (lf 1089541) (lf 4228243471) (lf 16711950553) (lf 9482770506747171700960)) (node (lf 1187857) (lf 104465886920854) (lf 141302345490649) (lf 3318163)) (node (lf 4093911053) (lf 5167947781) (lf 68727060930637) (lf 17046683683)) (node (lf 100616656707719) (lf 5436465223) (lf 1007715) (lf 14362173526))) (node (node (lf 13221798021) (lf 62125695672361) (lf 8389369947) (lf 3277083)) (node (lf 10134659219) (lf 8389107765) (lf 55531981545509) (lf 3252619)) (node (lf 1319057) (lf 127008023109831) (lf 8855504637150434525356) (lf 100067638165556)) (node (lf 792726454291169416) (lf 16040714383) (lf 1761463) (lf 15772450916))) (node (node (lf 13355901063) (lf 11879653521) (lf 53332690001999) (lf 3211569)) (node (lf 5838659603) (lf 1564859) (lf 61029808365607) (lf 15771762704)) (node (lf 55528088969221) (lf 876635) (lf 132507192058031) (lf 123157516910646)) (node (lf 1925293) (lf 132505178595473) (lf 140754468831452) (lf 16913358972)))) (node (node (node (lf 286739) (lf 15906218149) (lf 120960776175764) (lf 17249067249)) (node (lf 95117487743109) (lf 12617949332) (lf 17114587351) (lf 3260747)) (node (lf 2147663880) (lf 1153025970829394080) (lf 1117024664621449384) (lf 15302156388)) (node (lf 56628003282983) (lf 14027432133) (lf 132507192107217) (lf 1925315))) (node (node (lf 2483200005) (lf 12819243183) (lf 6241869907) (lf 3227907)) (node (lf 6493974569610265067656) (lf 4228341787) (lf 123709890896033) (lf 3309923)) (node (lf 414348759649124364) (lf 13758931077) (lf 68726792429613) (lf 11274838056)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 811059) (lf 138552827412566))) (node (node (lf 4764803079) (lf 11879702697) (lf 8389369933) (lf 3326245)) (node (lf 172051) (lf 139100906021045) (lf 55531914428452) (lf 9663963152)) (node (lf 1335331) (lf 1035941177349128326) (lf 69826572574823) (lf 123157382692916)) (node (lf 1044931881915957384) (lf 7583965263) (lf 8523849851) (lf 139653278580836))) (node (node (lf 2751537159) (lf 8855234388183685070992) (lf 69825364418639) (lf 3211583)) (node (lf 47832446984211) (lf 17114325175) (lf 60480052543526) (lf 139647641436176)) (node (lf 88253503491431971867082756) (lf 1794253) (lf 140203773452463) (lf 15772074038)) (node (lf 1532067) (lf 132506252353681) (lf 1153060608667254972) (lf 138554572243056)))) (node (node (node (lf 1335429) (lf 8707709976289488437388) (lf 52232641372183) (lf 17249050873)) (node (lf 112161729912964) (lf 1499191) (lf 53332690051105) (lf 3211601)) (node (lf 1270064576834265106) (lf 565315) (lf 876643) (lf 1925155)) (node (lf 56628540203047) (lf 14832738501) (lf 132507057660081) (lf 16644595832))) (node (node (lf 10000343173) (lf 16040452263) (lf 4501428942933745877018) (lf 3326211)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 8302034753247350751392) (lf 3342701)) (node (lf 999903581619568790) (lf 5839118407) (lf 139104396091621) (lf 125355600674856)) (node (lf 26940786663433) (lf 4058707078566841466894) (lf 2040039) (lf 15033262176))) (node (node (lf 4765048839) (lf 16174686383) (lf 15101305037) (lf 3326247)) (node (lf 434197) (lf 139100905971885) (lf 128108474179749) (lf 100065222246416)) (node (lf 811043) (lf 5436383241) (lf 69826572574767) (lf 15772057652)) (node (lf 876589) (lf 62128917192781) (lf 8523833403) (lf 136354877866086))) (node (node (lf 73733) (lf 3959873587) (lf 123710025195735) (lf 3326271)) (node (lf 14429642899) (lf 12819325111) (lf 132506789404901) (lf 12080930868)) (node (lf 125905692598437) (lf 1925327) (lf 9372026984762365821102) (lf 139650191573046)) (node (lf 3288703013) (lf 6107619411) (lf 69827243532351) (lf 139654889193596)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 51682885550102) (lf 141303956250849)) (node (lf 13892722831) (lf 34088551858214) (lf 53332622934048) (lf 3211615)) (node (lf 2214813717) (lf 1614019) (lf 1941613) (lf 16107462768)) (node (lf 88859811120685952352403462) (lf 14832738445) (lf 8892402629997261095088) (lf 17047249022))) (node (node (lf 11074117765) (lf 1450033) (lf 122060556427418) (lf 3211535)) (node (lf 3422724115) (lf 68723570860085) (lf 9445746396616225063072) (lf 3260783)) (node (lf 270353) (lf 6912794631) (lf 139104396091565) (lf 131952670539816)) (node (lf 26391030841352) (lf 14027448463) (lf 2089175) (lf 138553498501216))) (node (node (lf 13355786375) (lf 132503030833321) (lf 1135030266232520908) (lf 3260715)) (node (lf 12147925125) (lf 69823216672815) (lf 127558718357668) (lf 123154966773776)) (node (lf 29140078370853) (lf 5369266184) (lf 110621361578709332567638062) (lf 139650057355316)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 68727664902236) (lf 16108052592))) (node (node (lf 2751602697) (lf 33538661834789) (lf 140202833862871) (lf 3293509)) (node (lf 963870385950048390) (lf 12819341489) (lf 136905372803301) (lf 1597475)) (node (lf 125906229502117) (lf 1679437) (lf 62129856946225) (lf 15033983072)) (node (lf 4094009381) (lf 14832836805) (lf 69827176415294) (lf 4094009381))))) (node (node (node (node (lf 548869) (lf 15906250925) (lf 14765719700) (lf 17249067261)) (node (lf 92368171745412) (lf 32988905898004) (lf 14967070935) (lf 3162443)) (node (lf 17593662603272) (lf 104466222547104) (lf 1080992019110461608) (lf 15033172003)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 62129655382064) (lf 876611))) (node (node (lf 1409359877) (lf 7449600047) (lf 136354476007638) (lf 3162371)) (node (lf 44531361882121) (lf 4228358203) (lf 141302345474265) (lf 3162467)) (node (lf 6241624097) (lf 6778560517) (lf 68727060930605) (lf 17046986878)) (node (lf 127005875314855) (lf 6376005711) (lf 1007699) (lf 15772336214))) (node (node (lf 1105927) (lf 62125695639569) (lf 68725987057741) (lf 3178789)) (node (lf 10403094675) (lf 8389107757) (lf 59930162274341) (lf 3187075)) (node (lf 15100813457) (lf 118211393151111) (lf 9298240007368015970476) (lf 12080144436)) (node (lf 1044931881915957412) (lf 8781650092566125265038) (lf 2039929) (lf 131956697071716))) (node (node (lf 13356032135) (lf 16174686377) (lf 69825498701911) (lf 3260721)) (node (lf 3691175943) (lf 17114325179) (lf 56631493189671) (lf 131951059927056)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 140203907735759) (lf 125356540198966)) (node (lf 1433763) (lf 132506252353741) (lf 140754468831420) (lf 17046683755)))) (node (node (node (lf 9518817198302440767492) (lf 12684992653) (lf 1761367) (lf 17249067233)) (node (lf 112709673787525) (lf 12148048020) (lf 17114587343) (lf 3293515)) (node (lf 2147647496) (lf 140750240481440) (lf 1925227) (lf 15435874339)) (node (lf 30239321546759) (lf 14832771277) (lf 132507191877809) (lf 16107044931))) (node (node (lf 4630683653) (lf 16040468655) (lf 6376087635) (lf 3252619)) (node (lf 7674566190327676371080) (lf 8254906427) (lf 141302345441489) (lf 3178861)) (node (lf 414364153214615564) (lf 15369543813) (lf 110016382146554406048989228) (lf 13087604776)) (node (lf 8486322024707295297670) (lf 5302181903) (lf 679987) (lf 139652339056726))) (node (node (lf 1543626759) (lf 97318524493969) (lf 15101305051) (lf 3211559)) (node (lf 3556941843) (lf 12685058221) (lf 59380406452260) (lf 10939924496)) (node (lf 303139) (lf 5436399685) (lf 62129856897103) (lf 125356405981236)) (node (lf 1044931881915941000) (lf 62128917192783) (lf 8389615707) (lf 15435915366))) (node (node (lf 73735) (lf 3691421747) (lf 12913153249393756520526) (lf 3244351)) (node (lf 47832446984199) (lf 1564847) (lf 56631426072614) (lf 11274616867)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 140203773255855) (lf 131953610063926)) (node (lf 1925307) (lf 1080987069898670284) (lf 2089087) (lf 139654083887216)))) (node (node (node (lf 1597573) (lf 1433647) (lf 51682885648454) (lf 141304224686305)) (node (lf 1216014783430647814) (lf 34638307680279) (lf 53332689952801) (lf 3162451)) (node (lf 12550627475) (lf 581699) (lf 1007723) (lf 1335403)) (node (lf 56628540137479) (lf 15906480325) (lf 141303419314385) (lf 16912449603))) (node (node (lf 11074084997) (lf 16040583343) (lf 14967087323) (lf 3350935)) (node (lf 7674638256168252833928) (lf 104466222637210) (lf 9445746397716005191840) (lf 3162479)) (node (lf 999903581619568782) (lf 6912860231) (lf 132507057823949) (lf 126455112319016)) (node (lf 26940786647049) (lf 14027448519) (lf 2040023) (lf 15772418144))) (node (node (lf 9597689991) (lf 132503030849681) (lf 16980386013) (lf 3162411)) (node (lf 3556941829) (lf 1135011022429913260) (lf 130307497435301) (lf 9664225296)) (node (lf 1351843) (lf 5369282628) (lf 69826438291535) (lf 131953475846196)) (node (lf 385059) (lf 7584096337) (lf 114248139091603012690067514) (lf 138553901154406))) (node (node (lf 2751537157) (lf 3691405331) (lf 140202833862875) (lf 3350935)) (node (lf 12282159239) (lf 17114325179) (lf 136904835916005) (lf 12214255651)) (node (lf 99517145063557) (lf 1794243) (lf 9372022478413690945710) (lf 14362001475)) (node (lf 4094042157) (lf 5839151123) (lf 69826438225983) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 999917878962077846) (lf 17249018097)) (node (lf 113811198713999) (lf 34088551858198) (lf 53332622835744) (lf 3244383)) (node (lf 4093911067) (lf 1630403) (lf 68727060930661) (lf 16644333688)) (node (lf 100617059377319) (lf 15906480269) (lf 9445818464107209818288) (lf 123159664394326))) (node (node (lf 13221601413) (lf 62125695688745) (lf 1810525) (lf 3227927)) (node (lf 5570207763) (lf 8389107771) (lf 6913040483) (lf 3285391)) (node (lf 794657) (lf 56630687948871) (lf 139104127590605) (lf 136350717116456)) (node (lf 26391030824968) (lf 16040714439) (lf 2089143) (lf 139653010145376))) (node (node (lf 11208351879) (lf 11879686289) (lf 1826911) (lf 3309867)) (node (lf 98966046916740) (lf 1432179320012849198) (lf 129757741613220) (lf 125353990062096)) (node (lf 55528357437477) (lf 647245) (lf 110621361574202983892762670) (lf 12214362166)) (node (lf 1433773) (lf 101553901350691461298487312) (lf 68727664902204) (lf 16643981419))) (node (node (lf 335881) (lf 33538661720085) (lf 15101321431) (lf 3342661)) (node (lf 2214780949) (lf 17248542909) (lf 132506789388457) (lf 1335363)) (node (lf 125906229436549) (lf 5436448837) (lf 62129722499121) (lf 15301640259)) (node (lf 7315234853) (lf 14832836757) (lf 69826371108926) (lf 7315234853))))) (node (node (node (node (lf 155655) (lf 12684992677) (lf 14497120404) (lf 17249067257)) (node (lf 1155085) (lf 103915996881045) (lf 17114587355) (lf 3195211)) (node (lf 2147663892) (lf 140750240579760) (lf 1117020816129425576) (lf 15033720928)) (node (lf 1368103) (lf 7315628109) (lf 132507192107241) (lf 1925187))) (node (node (lf 2483101701) (lf 4058562945784431820814) (lf 1794139) (lf 3187075)) (node (lf 44533509529617) (lf 4094124083) (lf 123709890961569) (lf 3195235)) (node (lf 6241296397) (lf 11953940561512599404548) (lf 62129722466349) (lf 98967321215016)) (node (lf 127004935774343) (lf 7449747535) (lf 1007667) (lf 131955757547606))) (node (node (lf 1543577607) (lf 11215841098488869093392) (lf 6510321741) (lf 3227941)) (node (lf 84672462880915) (lf 12685107381) (lf 59380406698052) (lf 3219847)) (node (lf 1843361) (lf 127008023044231) (lf 9298226494919463764140) (lf 13087703092)) (node (lf 8560081976655523119240) (lf 1712209) (lf 141303956185305) (lf 136354743648356))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 69825498701903) (lf 3326257)) (node (lf 5838659591) (lf 12819292335) (lf 61029808136231) (lf 136349106503696)) (node (lf 55528894341157) (lf 1695949) (lf 140203907735727) (lf 126456051843126)) (node (lf 1532079) (lf 123709085556881) (lf 140754468700348) (lf 17047576702)))) (node (node (node (lf 1106053) (lf 15906349229) (lf 52232641470535) (lf 141304224751857)) (node (lf 112711552868493) (lf 103366241058964) (lf 1843297) (lf 3342667)) (node (lf 1269787) (lf 140750106263712) (lf 893035) (lf 15436374118)) (node (lf 56628540153895) (lf 15906513101) (lf 132507057856721) (lf 16107724912))) (node (node (lf 4630814725) (lf 12819226791) (lf 8255168603) (lf 3260675)) (node (lf 7674638247921714299016) (lf 4501284810151336230938) (lf 141302345441441) (lf 3195245)) (node (lf 14966595727) (lf 1026932878448541828) (lf 110016824881924623630434348) (lf 117659019165736)) (node (lf 1384489) (lf 7449862223) (lf 67076786634802) (lf 125359358771296))) (node (node (lf 2617434119) (lf 132503030849705) (lf 139103322218715) (lf 3227943)) (node (lf 3556941843) (lf 16980091061) (lf 130307766132933) (lf 92368640737296)) (node (lf 319523) (lf 4765294601) (lf 62129856897071) (lf 126455917625396)) (node (lf 385069) (lf 6510223437) (lf 8389615675) (lf 15772467302))) (node (node (lf 2751537159) (lf 3959857203) (lf 12913288357932669026382) (lf 3277119)) (node (lf 10256777044238822162438) (lf 17114325167) (lf 60480052314150) (lf 11275624488)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 9372026984762366017710) (lf 136351656640566)) (node (lf 1053944579064430754) (lf 1008921229322190992) (lf 69827243663455) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 51682885648406) (lf 17249050865)) (node (lf 9731956871) (lf 30239992635415) (lf 53332555735073) (lf 3227987)) (node (lf 14698111123) (lf 680003) (lf 1941739) (lf 1925283)) (node (lf 88858040197222780681601030) (lf 13758931085) (lf 9445818464107210014928) (lf 16913031292))) (node (node (lf 13221568645) (lf 16040452239) (lf 14832853147) (lf 3178765)) (node (lf 1204243) (lf 1548349) (lf 9445746397716005126304) (lf 3211631)) (node (lf 999903581619536014) (lf 6912925767) (lf 132507057823917) (lf 11275165736)) (node (lf 26391030841380) (lf 14966989007) (lf 2039991) (lf 131956428636256))) (node (node (lf 10134560903) (lf 11879686313) (lf 139103322218701) (lf 3195179)) (node (lf 3556941829) (lf 1564735) (lf 129757943210180) (lf 13087408144)) (node (lf 1368227) (lf 4698177544) (lf 69826438291503) (lf 136351522422836)) (node (lf 876591) (lf 6510223377) (lf 2072701) (lf 139653412798566))) (node (node (lf 2751602697) (lf 92484965266054652776169490) (lf 15101321435) (lf 3178821)) (node (lf 14429642887) (lf 12819292335) (lf 128108608659625) (lf 12215148598)) (node (lf 125906229469349) (lf 1925339) (lf 1974385) (lf 14362894422)) (node (lf 3288702989) (lf 6107586579) (lf 69827176546398) (lf 3288702989)))) (node (node (node (lf 1597587) (lf 3154436111) (lf 15101272279) (lf 17249018081)) (node (lf 11745222791) (lf 30239925518358) (lf 53332488618016) (lf 3277151)) (node (lf 4093911061) (lf 1613893) (lf 62129722662989) (lf 16912449571)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 125358687682646))) (node (node (lf 11074183301) (lf 62125695688721) (lf 68725987057755) (lf 3277079)) (node (lf 1812127763) (lf 4094074925) (lf 106993846205060452603936802) (lf 3309935)) (node (lf 6509830161) (lf 56630687883271) (lf 139104127590573) (lf 138549740404776)) (node (lf 128104984289445) (lf 13893165199) (lf 1892567) (lf 126459138850916))) (node (node (lf 13355835527) (lf 16174686381) (lf 53332690034775) (lf 3326251)) (node (lf 1237015) (lf 1432213954964701230) (lf 1062977070777794724) (lf 126453501706256)) (node (lf 29139809902597) (lf 630851) (lf 140203907735783) (lf 13087719478)) (node (lf 1417379) (lf 132506252353743) (lf 68727664771132) (lf 16644923512))) (node (node (lf 92918464454791) (lf 32988906012708) (lf 140202833862863) (lf 3162439)) (node (lf 1543675913) (lf 17248542897) (lf 136904835899561) (lf 1597603)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 62129789829200) (lf 15302418532)) (node (lf 7315365933) (lf 14564237461) (lf 1153061708313116862) (lf 7315365933))))) (node (node (node (node (lf 548871) (lf 11611185293) (lf 14765555860) (lf 141304358904033)) (node (lf 9887797121270329483268) (lf 12617949348) (lf 14967038159) (lf 3244363)) (node (lf 1476558856) (lf 140750240579744) (lf 1117024664621465768) (lf 15301640227)) (node (lf 30239724216359) (lf 3984911095072614285324) (lf 141303419363565) (lf 1597547))) (node (node (lf 4630585349) (lf 11879702695) (lf 6376104027) (lf 3195139)) (node (lf 2951623176328392572936) (lf 4228341811) (lf 141302345474257) (lf 3228003)) (node (lf 270233571573268492) (lf 15369609413) (lf 68726792429645) (lf 100066832859176)) (node (lf 100617059360903) (lf 6375989319) (lf 811091) (lf 136353804124246))) (node (node (lf 2617319431) (lf 11216124826914795126800) (lf 8389402717) (lf 3309861)) (node (lf 1220629) (lf 16980091067) (lf 59380406698020) (lf 3342715)) (node (lf 15100813457) (lf 963883583311200390) (lf 1957999) (lf 117659824472116)) (node (lf 1044928033423917192) (lf 6510223439) (lf 140754200363224) (lf 138553766936676))) (node (node (lf 1122313) (lf 16174686353) (lf 69825364451415) (lf 3227955)) (node (lf 5838921751) (lf 1564855) (lf 60480052543558) (lf 138548129792016)) (node (lf 55528894275589) (lf 1679555) (lf 140203773452495) (lf 12214689846)) (node (lf 1925295) (lf 132505178579089) (lf 139104060407996) (lf 136355548954736)))) (node (node (node (lf 1204357) (lf 15906218125) (lf 52232641470487) (lf 141304224751841)) (node (lf 94567664820356) (lf 103366241058964) (lf 53332690051153) (lf 3178833)) (node (lf 6107389979) (lf 1597507) (lf 909419) (lf 876579)) (node (lf 56627600613383) (lf 14027432077) (lf 132507057856689) (lf 16643981379))) (node (node (lf 9463472261) (lf 11745419407) (lf 6376087579) (lf 3293443)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 9445746397716005191888) (lf 3309933)) (node (lf 999887088542466190) (lf 1630279) (lf 110016824868412175078228012) (lf 123156577386536)) (node (lf 22542605918217) (lf 7449731087) (lf 2089209) (lf 126458870415456))) (node (node (lf 4764917767) (lf 11879702673) (lf 16980353243) (lf 3309863)) (node (lf 172037) (lf 16980091053) (lf 130307766132901) (lf 98965710602256)) (node (lf 417827) (lf 5436399625) (lf 69826572574799) (lf 12080472116)) (node (lf 483373) (lf 7583965261) (lf 8523833435) (lf 131956831289446))) (node (node (lf 2751537157) (lf 3557187603) (lf 12913288357382577635406) (lf 3309887)) (node (lf 12282159251) (lf 2089151) (lf 1071984270166769830) (lf 12080021539)) (node (lf 99517413531813) (lf 1794255) (lf 8855513644349823500462) (lf 138550679928886)) (node (lf 1417261) (lf 1080978823360118928) (lf 69827243663423) (lf 139654620758136)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 47834259308566) (lf 17249050849)) (node (lf 11745239183) (lf 34638307581975) (lf 53332622934096) (lf 3277139)) (node (lf 119859250946194) (lf 811075) (lf 1958123) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 9445818464107210014896) (lf 17046683715))) (node (node (lf 10000375941) (lf 8781505959783715618958) (lf 14967070875) (lf 3244301)) (node (lf 1543675923) (lf 4094124085) (lf 9445746397715736690848) (lf 3244399)) (node (lf 1318945) (lf 5839052807) (lf 139104396091597) (lf 15771959336)) (node (lf 22542538801160) (lf 16040730831) (lf 2089191) (lf 136354475212896))) (node (node (lf 11208302727) (lf 97318390276241) (lf 16980353229) (lf 3244331)) (node (lf 12147925139) (lf 69823216705591) (lf 129757943210148) (lf 117657408552976)) (node (lf 1351717) (lf 5369282568) (lf 110620845065368920025317422) (lf 138550545711156)) (node (lf 876603) (lf 7583965201) (lf 68727732019293) (lf 16107044971))) (node (node (lf 139273) (lf 1482805) (lf 123710025162959) (lf 3227973)) (node (lf 14429905047) (lf 17114325167) (lf 132506789404841) (lf 548899)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 62129856946257) (lf 15033172035)) (node (lf 7315267629) (lf 12470404365078690807826) (lf 69827176546366) (lf 7315267629)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 16711885015) (lf 17248952545)) (node (lf 927837190414786694) (lf 34088551759894) (lf 123710025179345) (lf 3293535)) (node (lf 6241394709) (lf 6778626117) (lf 62129722662957) (lf 16912769148)) (node (lf 127005338443943) (lf 1695823) (lf 9445818463007429755056) (lf 126458199326806))) (node (node (lf 13221666949) (lf 26941055115281) (lf 6510321755) (lf 3326231)) (node (lf 3025491222364862709779) (lf 68723570810925) (lf 1876069) (lf 3342703)) (node (lf 6509830161) (lf 98531217821735768159698950) (lf 130307497500845) (lf 139649252048936)) (node (lf 128104447385737) (lf 16040845519) (lf 1892535) (lf 15301697636))) (node (node (lf 11208417415) (lf 132503030833297) (lf 69825498701915) (lf 3178801)) (node (lf 3691175955) (lf 12819325111) (lf 1892455) (lf 9664552976)) (node (lf 55528894308389) (lf 647235) (lf 132507192058063) (lf 117659958689846)) (node (lf 1532077) (lf 123709085573265) (lf 68726725247036) (lf 16912449643))) (node (node (lf 92918464454789) (lf 32988906012692) (lf 15101321423) (lf 3211591)) (node (lf 2214780937) (lf 17248526513) (lf 136905372803241) (lf 14362001443)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 62129789829168) (lf 15435874371)) (node (lf 11879686309) (lf 14832672917) (lf 141304359002353) (lf 11879686309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a2e9c5130ba5 0x118420947f3866a 0x17242fc47f58676 0xb8c17681ec8fef) (w 0x1fe62d185f885c7 0xa623fdc3350831 0x5ac0ec82d9030e 0x189431586430cae)) (q (w 0x1ff600586230c52 0xcb23ffc5490bed 0x10042018531007e 0x1dc08448018bc2) (w 0x20162d2829a9007 0x201e23f847506ed 0xa6a404c5ab0829 0x34413f480b84d6))) (q (q (w 0x203e0a287b8901b 0x204617082eb03d9 0x1792409c4bb09cd 0x5143db48158c06) (w 0x181430887f0902f 0x206e36286849033 0x12ca40ec2cd1029 0x207e0a284810c16)) (q (w 0x1fba410c5b90eb1 0x208e40c87ed0c06 0x104c412c5a30be9 0x5d43e081ec904f) (w 0x192414c15302de 0x18042f2482b834a 0x20be12a81ec905b 0x876110821d0531)))) (q (q (q (w 0x1eaa110c26b0501 0x17a2418c5af0b66 0x5d414348338a62 0x196c350868a906b) (w 0x7b241bc1d906c6 0xb1c16785170aca 0x20ee06b82889073 0x209a41ec0d7003d)) (q (w 0xc121d7c3ab075e 0xb342f2482784c6 0x210615a85e4907f 0x210e09481270876) (w 0x19760ec86330cb9 0x211617381a10541 0x1322423c2ef0269 0x1b0431d48498b52))) (q (q (w 0x18fe319863e8c77 0x1e4638d8791003d 0xa82425c4630935 0x5540e3484d8336) (w 0x14642f4484f82a6 0x214e2e785f890a3 0x20b232dc65b03b1 0x15242fd485588a6)) (q (w 0x514240884690af 0x21662e086f4908f 0x216e22382c10bb9 0x9fa41ec0d91079) (w 0x17242ee485d84d6 0x21860af827c90bf 0x104a431c5a50bb9 0xf4c24d486588c6))))) (q (q (q (q (w 0x1ad2434c46310cf 0x155c435c3631036 0x21be135829890db 0x195c438c6c10c51) (w 0x8242a148738016 0x7b243ac4d509b2 0x57c0da487785a2 0x21ee21d840690f3)) (q (w 0x1a1a164c2c910ed 0x21c61b1800b10e2 0x127243bc02d036d 0x9ac13e487d888e) (w 0x22062d084c690ff 0x72a441c2b50bb5 0x57c264488580fe 0x18c63198630910f))) (q (q (w 0xc22319c5770be9 0xf4c24e4889856a 0x1ec1e983569117 0x223e03d8356911b) (w 0xa72448c0e70831 0x2256073889384d6 0x1dac44bc4631121 0x226e29185da9133)) (q (w 0x126a44ec0dd0211 0x18a4005489f87b2 0xe342a246298c56 0x16722a2c5970b3a) (w 0xad42ee462b878a 0x228e03d83549143 0x1762452c0dd0209 0x67c0f648a78706)))) (q (q (q (w 0x21ce43981d89153 0x1362455c3d50939 0xf4c1a948ad863a 0x195e32b81d8915f) (w 0x1312458c5a90531 0x1a1c1b148b38b42 0x22d616281ec8d0f 0xa2245bc0670215)) (q (w 0xcc04148b9807a 0x22f610282889177 0x22fe03d80770d99 0x17e2460c53d09ad) (w 0x188c00548c38b4a 0xb9c18146238c4a 0x231615a83028c4b 0x105a463c13b0931))) (q (q (w 0x1d436b48c981ce 0x233607181089197 0x412467c1410605 0x34c08548d1818e) (w 0x2356038810a91a7 0x235e063843b0805 0xa7246cc0e70539 0x39c46dc4170b56)) (q (w 0x237e19584d891bb 0x1762470c07b0211 0x57c0db48e3888e 0x216e2e4885a91cb) (w 0x9fa473c86304fd 0x9ac474c0d10582 0x23b6231849691d7 0x1262477c0d10209)))))) (q (q (q (q (q (w 0xf5424d48f188c6 0x23d603d810a91e7 0x101a47bc0dd0269 0x1ec47248f9818e) (w 0x1cb4231873e91f7 0x23fe1f8886491fb 0x1762480c0c3025d 0xafc2ed49038a36)) (q (w 0x206c34c49058a46 0x241e237881b86c6 0x125a45ac2cb1169 0x15442fa4909888e) (w 0x243603a86d89217 0x12c2487c07b0371 0x146426b49118766 0x24562d484c69227))) (q (q (w 0xe342cb49178502 0x169c27349198b3a 0x93c45a491b882e 0x171a48ec30b060e) (w 0x133c143491f8842 0xb8a490c5c70bc6 0x248e183830d04b6 0xd5a492c2030bc5)) (q (w 0x25c058492787ae 0x24ae2a485f49253 0x101245cc8b9050d 0x1f8445a492d883a) (w 0xc7426d492f859a 0x24ce25d84e89263 0x24d60ef817f050d 0x20da49bc157051d)))) (q (q (q (w 0x13aa49cc5530aaa 0xc6c41e493b8b4e 0x24f60c684ec907b 0x1524274493f8a92) (w 0x250e128830a9283 0x17d24a2c4530971 0x1d4440349478b92 0x97440848078e8a)) (q (w 0x12da4a4c307061a 0x11ec25b494b87ba 0xf7423b84b6929b 0x254628d85da929f) (w 0xc2a4a9c3d706b1 0xb2c45a8811044e 0xc3412d8810844f 0x25c11b4955860e))) (q (q (w 0x89c408824f12af 0x89e4aa82cb116a 0xb7c172825d03d9 0x105a4acc307061a) (w 0xb7c0f6495b9276 0x257e22985e892bb 0x178a4b0c31d0991 0x178c3f049638a62)) (q (w 0x259e2a4894692cb 0x2424b4c2ff1251 0x18c4005496b8736 0x25b62e485d88c63) (w 0x22d24b7c07906b1 0xb9445a497184a2 0x13b24b9c30d0616 0x25c09a4975866a))))) (q (q (q (q (w 0x25e604a80b092ef 0x16024bdc17b0515 0xa2a4bec3d70a92 0xb5415048bd917a) (w 0x15fa4c0c18512ff 0x8bc09a49838a92 0x160a4c2c2f50542 0x12ec275498787ae)) (q (w 0xc2a4c5c3351313 0x13b24c6c1451022 0x100a4c7c3350a92 0xb1c0f6499188a6) (w 0xb9c1504993859e 0x265e2e485f6932b 0x25c64b9897112b1 0x25ce165825d0619))) (q (q (w 0x5fa4ccc2cd0511 0x266e0a98039040e 0x15ba2b9c5170ae5 0x145c2b6456f8a2e) (w 0xd2618d83488adb 0xcb21a3c31b068d 0x5540d5432d8632 0x6a60aa81a88357)) (q (w 0x15022b8c5170ae1 0x14542a145418a2a 0x5fe0a9817e8a87 0x6020bec15302f9) (w 0x54c0c1418182a6 0x14be286852e8307 0x14aa296c50d0a59 0x5340ca452b8a1a)))) (q (q (q (w 0x6660a68198832b 0x9d20cbc14d032d 0xc541fb4275829e 0xc96188832487ef) (w 0x5a219fc313067d 0x143c2ac41698296 0x156e287855a8ab3 0x12f22abc50f0aad)) (q (w 0x52c0b544bd8a22 0x5b60a5816c82d7 0x2492422c0f31089 0x7a449a492585a2) (w 0x24d60a0895483d3 0xeba400c3731001 0x143c49c43af88d2 0x89e0a082269273))) (q (q (w 0x1ff24aac7691021 0x18bc00547fd8296 0x189e313800a8c5f 0x762005c62d0015) (w 0x19540ec462d8ca6 0x76632c81d88ca7 0xd8a13ac66704e9 0x1a141b146558d06)) (q (w 0x199e34483628cb3 0xd8a341c68b06c5 0x1a541fb43638d1a 0x1a2634b83f68d0b) (w 0x12f21fbc69307ed 0x1a9425e468b8d4e 0x1a4e35484bc8d1b 0x174a25ec6a30979))))))) (q (q (q (q (q (q (w 0x1b0c33e45d38d8e 0x1a5636186b28cfb 0x1952316c6c30c59 0x1b0c1fb46558d86) (w 0x12f636184bc87ef 0x189a34bc6c50d59 0x1b1432946278d8a 0x196636286588ca7)) (q (w 0x1912346c6c50d19 0x1b0432646458d82 0x19de36086768c9b 0x1a1213ac6c104e9) (w 0x1b0434546858d82 0x1a8e35d86b88d17 0x2a331c6bb0cc5 0x1aec0ec400b8d76))) (q (q (w 0x199e35d866683b3 0x1a7a33cc6a10cf1 0x1a84317469f8d42 0x1a0e35086828c5f) (w 0x1922338c6730ce1 0x19cc32846498ce6 0x199633986648ca3 0x7a339c789003d)) (q (w 0xc6400f436d86da 0x1a8637c801e8633 0x7a352c787003d 0xc6c00f430f861e) (w 0xd9e1b3801e8637 0x7a1b9c373003d 0x1df400f46a78e56 0x1ab63ca801e8d53)))) (q (q (q (w 0x7a359c799003d 0x1dd400f46b98f1a 0x1b063ae801e8d77 0x7a361c781003d) (w 0x1d1400f46c58ef2 0x7e36a801e8d8f 0xdda00ec01d06ed 0x4c1bb46d58dfa)) (q (w 0x6600c83768027 0x19ca1bbc7150da9 0x52435046738e2a 0x1a9638986a48d43) (w 0x1a4a187c6fb061d 0x54425e469382a2 0x1a360a8868c897b 0x1a9a345c1510d15))) (q (q (w 0x1c2435446a78dda 0x1ab638f86ac8d53 0x1ae2359c7230d65 0x1c0435d46b98e32) (w 0x1b0637a86c08d77 0x1b12361c70d0d85 0x1bc436346c58e0a 0x7e365801e8d8f)) (q (w 0x2552365c3691001 0x16a414046d58dea 0x1bf60af89168df3 0x9f238ac51909b5) (w 0x21ca395c15f1092 0x5743a2c26f04da 0x1e423aec28304fe 0x1f740098019003a))))) (q (q (q (q (w 0x1de648a827c8eeb 0x15043bec20d0bc9 0x1e1e0ba828a8f03 0x14340fb8383106d) (w 0x1d323c4c4c70992 0xcdc314478d866a 0x1e5620a841907e6 0x1e663a985490e99)) (q (w 0x17823eec1730515 0x1d40dd47818f02 0x257248ac2431003 0xc34183824f04b6) (w 0x2556172830a922f 0x257648b8993049e 0x21824cec31d080d 0x17da4cfc9510b4a))) (q (q (w 0xf414349a18a8e 0x8a40f681e983d2 0x26641868307124a 0x131c2d085d88453) (w 0x26961e983589347 0x15024d3c1570991 0x179414383970412 0x63c43949a98bc6)) (q (w 0xb3411449ab8312 0x7a60f482888453 0x26b612d824f03d9 0xc0a4d7c0df0c51) (w 0x63427449b185aa 0x214a4d9c4bb0a92 0xf441b1485388be 0x173c21849b58796)))) (q (q (q (w 0x26de28e857c8863 0x24ca4dcc0cf0215 0xa5c0dc49bb831a 0x37c43849bd8212) (w 0x1434287857e90e3 0x5340a581b4937f 0x270e07880c49383 0x18f24e2c1410db5)) (q (w 0x13431ec0ed0016 0x1a0c357852e938f 0x272e07186309393 0x37c4e6c2730535) (w 0x27462e08762939f 0x12624e9c5c10ed9 0xbbc3b849d588be 0xe5c2a049d785ce))) (q (q (w 0x16ac14d49d98bc6 0x277604c80ae93b7 0x2424eac43f13a9 0x1ec4de49df872a) (w 0x32406789c693c3 0x271e08581090372 0x10419649e380f6 0x279e22d85f893cb)) (q (w 0x27a606f80c90209 0x12ec4f5c18d09d5 0x35c06c830e93db 0x27c617785fc93df) (w 0x55c4f9c07b0375 0x27de064862e93eb 0x27e625d854909cd 0xa724fdc5a50531)))))) (q (q (q (q (q (w 0x6435949fd8316 0x15f24ffc7e50026 0xbbc1844a018a32 0x5042e086d09407) (w 0x1434287857c940b 0x5442638706940f 0x38c4d74a098296 0xc74063887a935f)) (q (w 0xf4c1ac810b093a 0x15242be4a0b80f6 0x282e09d8a0a941b 0x27a408480cf1395) (w 0x146c26249cb8216 0xc5c3bd8793141f 0x176c3ef4a118622 0x2542509c50d0a26))) (q (q (w 0x7643364a158b92 0x100a0ecc2a305ba 0xb541844a17818e 0x286e28985d89433) (w 0x217c2ee85cb120d 0x287e13885ac943b 0xaec510c5cd0bb9 0x15340c484e89447)) (q (w 0x85c10c85f6944b 0x85c10c85fa944f 0x28ae30185e29453 0x7460e881d5048d) (w 0x6da516c0c70215 0x28be0348109009a 0x91c29686970cc1 0x14b234bc1f706fe)))) (q (q (q (w 0x6da518c6550d56 0x14345184a3380de 0x28d640883089463 0x289a51bc1f71461) (w 0x27ee10b821513f6 0x6dc25d8051067d 0x91c0e781f10f12 0x1964330867f13f6)) (q (w 0x280a3c4c3a708be 0x18b432f4a398c12 0xac2654a3b848e 0x28fe29c85e2947b) (w 0x1dac30a83091022 0x1a3a520c7690dea 0xb5c14c468f8caa 0x29160fb852c9487))) (q (q (w 0xa72521c2711485 0x42a523c1090362 0x28145204a498056 0x197c1234a05859a) (w 0xc4419181f10c46 0x228a520c4c5098e 0xd8c3c486310646 0x38c5208511062e)) (q (w 0x1ec0858109016e 0x27ec34b845f0746 0x1a5c5048789879a 0x170411c8a0513f6) (w 0x16e43b84a0587aa 0x18c2525c5c11483 0x1ac43cb81b702c2 0x14b451581d3042a))))) (q (q (q (q (w 0x293628c81f70d2e 0x293e18983111145 0x241c34e866303a1 0x24dc26341d188de) (w 0x7d40f9812a8cc7 0x13040db8215048e 0x7d619186270cc2 0x58419f86310d01)) (q (w 0x12ec0fa84cb1146 0x293c0e8842f0cc6 0x2dc0718a4d1412 0x1ec0858109018e) (w 0x292c1e682cd0746 0x126424e8a0507aa 0x144431f836283a3 0x7d651784c701da))) (q (q (w 0x195a31fc511098d 0x189a13ac2a704ea 0x144434c84c50646 0x742237c90708de) (w 0x1e220e8c13b1416 0x17043b7869d87aa 0x16e43f847898e3a 0x12640e88789140b)) (q (w 0x746505813b093a 0x91c3c4c66506c5 0x289c0f9850d0a4e 0x217c22f84650bb2) (w 0x85414f4a4d8b92 0xa942d64a51842e 0x1bdc3c183171476 0x293451381f3062a)))) (q (q (q (w 0x286a3c1c5c910be 0x12ec2d64a1b8a1a 0x52c0db4a4d8aae 0xf543c14a53829a) (w 0x177a3c1c49d1416 0x28ea52ac52903e6 0x295652a8a1b1446 0x130c31e804f1145)) (q (w 0x4240db80b702c2 0xcfc4514a578216 0x38c4dd86310d02 0x295c06f81610986) (w 0x176403d8109036e 0xe8c50d89070b96 0x241e0a08a388d03 0x1e2c3698797116a))) (q (q (w 0x127434086fb0f0a 0xdec45985d88d03 0x85434048b38a4e 0x8e452a82130432) (w 0x1a0609d849d1166 0x1a0451cc07b14a5 0x4ec24e878307aa 0x74646381d11416)) (q (w 0x291a340c04f09d5 0x1984138862701c6 0x131a3c1c2471476 0x24bc1474a578976) (w 0xeb42734a5990b2 0x1bc5244a5b874e 0x42405b86309493 0x29760d981610216)))))))) (q (q (q (q (q (q (q (w 0x131a340c04d0d01 0x29440d985a90d2e 0x1fc2528c109148e 0x50451a44898912) (w 0x28d639187e50dd2 0x74e0e986971411 0x6da52fc4bb0989 0x298e0cc8a6180f6)) (q (w 0x28ca51ec1611479 0x1aac358862314ba 0x29761e386869467 0xa1a532c2cd0bc5) (w 0x29a63ef8a67859a 0x296608580c714b1 0x29ae53385bb0fe1 0x29b63b786150ed5))) (q (q (w 0x91c33084450cb1 0x6cc5348a590426 0x132a52cc15703e2 0x18a2537c381070a) (w 0x17da538c6870192 0x91c2ab81cf05b6 0x19b433286bd144e 0x199c1b186830b42)) (q (w 0x28dc52b84c70a22 0x109c2488a5914de 0x18543c5466588ca 0x4940534a598f26) (w 0x58431e804b14e7 0x28dc0fa404b816e 0x294c05b804b14de 0x199403a81090216)))) (q (q (q (w 0x1244247842708ca 0x10a405d83f68097 0x9d41d28a4c83eb 0x1a540fa85f90bea) (w 0x42c32f85d1016e 0x29a41238a3b0212 0x9dc0ab81f10366 0x194453141f59452)) (q (w 0x17d41d285570d7e 0x28bc52b84c70b42 0x28a434b81d303ea 0x170453641f58936) (w 0x37c31342759416 0x91c084866101c6 0x52c0f881b302c2 0x29244388a468ccb))) (q (q (w 0x131c26585a90a22 0x28bc5378a371412 0x18e40498a728d2b 0x42c07180df0c4e) (w 0x6cc0b086650212 0x109c23286950296 0x155a049c491091e 0x18a42fa86b7074a)) (q (w 0x28bc06f85a11492 0x294452b84c70996 0x27ec34b81d30cca 0x4ec24d83d503a7) (w 0x296413a89fb0126 0x24a13ac1d11416 0x7d2025c04b13f6 0xa32049c49b03a6))))) (q (q (q (q (w 0xf5404941d3859a 0x744505804b0936 0xb34428404b8276 0xc5c3c98093898a) (w 0x10ec13a804b0622 0x143c2fa404b83a2 0x20743f141f58a26 0x18543f542758fbe)) (q (w 0x29cc3c146398c06 0x1996084810b016e 0x18e43f486090fe1 0x1a565358a408c73) (w 0xd8a34bc3850989 0x38c318843f088a 0x17f2438c10901be 0x1f4c2448a378aba))) (q (q (w 0x26ea523c7e90fe2 0xbbc52385fd0a8e 0x31c0e987f10912 0x55c0d986950216) (w 0x33c43841b38c72 0xb8c52341d38216 0x122638f87e10fe2 0x122416688151469)) (q (w 0xeac053866503de 0x8e41e38357024a 0x42c31c843b04ea 0x33c0db818d042a) (w 0x10ec13a810b03a6 0xb740e78782814f 0x131c2d48299042e 0x2c519866d148a)))) (q (q (q (w 0x29c03780750362 0x28bc53788e101be 0x9d409d81b31496 0x282c0e8804b0876) (w 0x1c7440e8720814f 0x1e4c40e8796824b 0x74421d8125014e 0x12ec340404b8096)) (q (w 0x126c1d285f4814f 0x143431f412588ca 0x14a40f985da8363 0x74e1e383568367) (w 0xd621d5c0410631 0x22040d9448987aa 0x111c02541b38a52 0x14e40bf404b83a2))) (q (q (w 0x185401e85e903a3 0x6b41668a671332 0x1bc4e5463f8876 0x1a5630a85e48ccb) (w 0x1f1a3c1c0691199 0x12c3e184470c7e 0xa40db463f9416 0x1c1c332863090e3)) (q (w 0x199606f87830ef6 0x117c4e5c3cd06c5 0x1efc33285b90f92 0x2384332c3a30ef6) (w 0x28be4e88499093a 0x4c00e80190d51 0x18fc09d8a2e9467 0x14ac2ec404b8096)))))) (q (q (q (q (q (w 0x58403781ba8c7f 0x291e0d7829c948b 0x24ba524c0d90d59 0x278a497c2cd0e3e) (w 0x12c2e086f30eb6 0x25e60a0897893c7 0xc5c3c98a590125 0xf1c19f40938622)) (q (w 0x101c18e835906aa 0x42c0dc80c7031a 0x24c313867f00f6 0x2704522844713d2) (w 0x12c50589e30f06 0xeaa049c13b0876 0x37420d43ab82a6 0x292e22d841a93c7))) (q (q (w 0x18dc21780870255 0xf54314863106c6 0x2dc0ad83cd078e 0x6e424e8499009a) (w 0x4240858a450376 0xcbc525442f80f6 0x293635b85569497 0x294637482670fd5)) (q (w 0x271a531c5d10bed 0x286c511865b030e 0x198a534c1b91382 0x42c063842f056a) (w 0x10be4e08a4f00f6 0x144c1b085f708dd 0x155c45184c1085e 0x26f40c68187067e)))) (q (q (q (w 0x189c35a867f138e 0xe8c3178a690a5a 0x2dc31186ab0932 0x6e4084804d0216) (w 0xf3452289c1149e 0x1ec0dd815b093a 0x24c0258a0b06c3 0x24e088812a8097)) (q (w 0x446202839108b1 0xf0a217c2d1147d 0x2641f0855f0682 0x4ec0254341890e) (w 0x126433289d08097 0x11be4708447093a 0x198e34186af0a55 0x1f0a332c6bf0aad))) (q (q (w 0x28ba34ac2cd0d2a 0x11bc3e386950876 0x12e505804b0276 0x1ea2237c9bb0f3d) (w 0x1a5621d881d088e 0x85445a8937036d 0x42c52a80c70426 0x1c043d1807b07aa)) (q (w 0x1e7434a849d0dfe 0x24dc34a8360926f 0x151c23746958f3a 0x1aea237c5fd0b6e) (w 0x1e8c00e80130032 0x26f6219848b126f 0xb8c2dd846f0ebd 0x1e8c3808609085e))))) (q (q (q (q (w 0x20745158397137a 0x1e9434a87a9059a 0x31c47a446f8f3a 0x217c15a82890d2b) (w 0x282c23787ab088e 0x10ec2f249bd8096 0x274630a82cd138f 0x1d7a517c2e70609)) (q (w 0x1bfc11c8a2f0d3a 0x126424e8615059a 0x1e743d287a913a2 0x27441b0846f0f56) (w 0x282c3d289bd0f52 0x12e09d804b0f3a 0x106a1b0c07b06b1 0x6140db446f81ea))) (q (q (w 0x26f619183548d3b 0x17624e8c4bb0991 0x5041844a0b86fe 0x106a52ac267148b) (w 0xcb2534c0dd065e 0x29ae20184050722 0x1162536c00f01ae 0xb2451f4a6f86de)) (q (w 0xc741aa42c983da 0x29ce00c83aa947f 0x1a0a53ac4470931 0x1a1a53bc46508be) (w 0x126a53cc46508be 0x744ff4a7b878e 0x8cc45a49ff8fca 0x50449a8227123a)))) (q (q (q (w 0x97412881ec844f 0x29fe0a9828694fb 0x16b2217c42f05c5 0x29e42fa4a818526) (w 0x1f6411386e29507 0x1f0411386da950b 0x7400c86b8950f 0x6340da4a898fb2)) (q (w 0x106c06e829e9517 0x2a3e07a86b2951b 0x2a4629b84570bc1 0x2742549c097015d) (w 0x6342ad4a95863a 0xffe1ff828c952f 0x4fc54cc3d510f9 0x22e40e882869537))) (q (q (w 0xedc2b841d18bc6 0x122603b84888ae3 0xf1c1a983a70935 0x2a7e0358108953b) (w 0x2a8618f85270989 0xd4a551c3930659 0xd4a552c3130622 0xccc1a94aa7874e)) (q (w 0x2aae52d849a9553 0xa62556c6790d5d 0x64c14e4aaf8322 0x196c32b862f135e) (w 0xe941d084e69563 0x1312555caab1567 0x156255ac311062e 0x7ec0b44ab78d6a))))))) (q (q (q (q (q (q (w 0x2aee2d185dc9573 0x23ca55ec13b14e9 0xbc0484abf827e 0xa82017c0af0162) (w 0x2b0e0c28ac181ba 0x80401b83990121 0x15fa01bc0ab0162 0x184c2f042018a36)) (q (w 0x2b1e29885e0958b 0xb1c4c98a7d12a9 0xabc08b495992b2 0x2b2e28c84c49593) (w 0x12724acc61512b1 0xccc2734acd87b2 0xc1a568c54b159f 0x26a2569c97305c6))) (q (q (w 0x22f40bf41d183a2 0x174441b4ad58516 0x17ec2fc83a90aa2 0x24ec3f94ad78826) (w 0x374150818515b3 0xcd43fb87fb05aa 0x14d40bc84d695b7 0x2b7e28d896c95bb)) (q (w 0x2b8607780f30d4d 0x2b8e06c80d70d4d 0x15fa572c1850541 0x153c2fa4ae78472) (w 0x384072863095d3 0x2bae34383630f2a 0xcc41d7c3af0761 0x12ec50743b18a9e)))) (q (q (q (w 0x5044d68302941f 0x2bbe2e088fc95db 0x4d24a9c07712a5 0x249a578c2a100b6) (w 0x51c4ae4af380ee 0x10f422e849892bb 0x5340a7829895eb 0xc5418988c895ef)) (q (w 0x1e5c2e4879295f3 0x12cc57dc60b0c2e 0x100401f840295fb 0x2c0609d849c95ff) (w 0x1dca581c13b11dd 0x9ac2d64b0595f2 0x20fa583c317062a 0x15942fe4b098c22))) (q (q (w 0x17f411a81349617 0xc5457e85ac961b 0x10745824afd862e 0x10d44f78403160b) (w 0x9ac0a28afc961f 0x2c3c3a18afd960a 0x10de3ad8435086e 0x22be1888313115d)) (q (w 0x1794587c2b51019 0x2c4e3c98a591623 0x172458ac5b90f2d 0x16b44578b13162f) (w 0xc541358af90ee6 0x1ddc3ad8435062e 0x22841464b13886e 0x2c5c08a83ab088e))))) (q (q (q (q (w 0x2be43b989ef080e 0x22bc52c48a1886a 0x22843c982cd0bca 0x1d6c21a8b130e86) (w 0x1dea21bc4370eee 0xc4428c8531098a 0x50c25848a1862e 0x2c5e1f484b49627)) (q (w 0x13243bd4b198c26 0x2c760ba828e9637 0x2c7e18a831310c9 0x105a488c4771221) (w 0x17f2590c3150626 0x2c962b18b2388fa 0x2c9e00e8013061d 0xc4c1aa4b2987ba))) (q (q (w 0xc444434b2b8622 0x187c25a4b2d862e 0xc5c18989ea965f 0x2ca61f18b289663) (w 0x2c6c0ba8a4f0e51 0xa2c18b831102ae 0x2cce24085fc9637 0x17f258dc9ef1635)) (q (w 0x158e2b18b358916 0x178c22b88a10a81 0x22bc3bb48a18bca 0x228459bc61714b2) (w 0x4ec09448a18baa 0x185c21d80850eee 0x178c2f382550422 0x1e4c11081571142)))) (q (q (q (w 0x34442e82b50582 0x131428c8b2d0e52 0x4343bd8311062e 0x21658d87430eb6) (w 0x84629e82cf0bc5 0x22bc2438afd0eed 0x14ec08b878b003a 0x17942f082af0a62)) (q (w 0x228657c87730f0a 0x18dc0d7864502d5 0x28c2f8808710de 0x210c24c849d057a) (w 0x8842d6810b04fe 0x10ec22987770276 0xc5c00183151142 0x1e5c25f810d06ba))) (q (q (w 0x34457c87730b72 0xe2ea8b3704d6 0xc051c8e90f25 0x2c6c3a1826b010a) (w 0x2032001c75b086e 0xf7c25b408584d6 0x100c1c8840486bb 0x4460888402886f)) (q (w 0x1ca2421c8ab0da5 0x2ca2450c77f1662 0x18742e348ab8f0a 0x2c6e1a1841a95fb) (w 0x14c426b4b2981ea 0xc541898412966f 0x2cee073829a9673 0x25e259ec0e70211)))))) (q (q (q (q (q (w 0xf141ea86d300fa 0x1ca43c58263154a 0xc4bcca4f115e 0x2d061ea8086967f) (w 0x12625a1c4350805 0x2a925a2c43b026e 0x2d1e2588aa5878a 0xd0c21a84510031)) (q (w 0x3d423d841b168e 0x5143c28af90ee6 0x1d6c0018b3f0eee 0x1d6c59f8777160a) (w 0x10d624084b48007 0x167a582cb050eb5 0x28b42014b3f84c6 0x4dc0a186d300ee))) (q (q (w 0x2d1e02b8080945b 0x12e2516cb051459 0x644554b498c3e 0x28b45528b489157) (w 0x13ec4504a2d960a 0x6459348a189e2 0xf743c288aa964f 0x253c59348ab8716)) (q (w 0x12dc22d84130ee6 0x187c22584511156 0xc543c28313028a 0x2c9a455ca2d160a) (w 0x11fc25b4a2d8f0a 0x2d261078542964f 0x2c525a5cb051321 0xad458e4b4d90be)))) (q (q (q (w 0x1ca4201843b169a 0x2be45278a110ee6 0x2c143ad8b4b0f26 0x20fa58ec8ab0f16) (w 0x16c0584b4b8c2e 0x2a940a382610382 0x1dc39486d302ea 0x28445958a4f00ce)) (q (w 0x984186405b8baa 0x1b4c1668617028e 0x293c394835500ee 0xc4c4f7805b0f26) (w 0x22ac3c58b1d0622 0xed41db85fc80b7 0x9fc06389908da7 0x9ac051882d056a))) (q (q (w 0x172458887929157 0x2c1c13588ab0f2e 0x1d0c5838b0515f6 0x28a455c75b00b6) (w 0x1d6c13588ab08a6 0x12e202dc05b0e86 0xc4c27340a38712 0x8342a148ab862e)) (q (w 0x2bee2a488aa954b 0x1ca42a382630b35 0x131459884e70a32 0x1d6c18b83110626) (w 0xd061a088428627 0x1dfc18989630ef5 0x4ec24e83c50682 0x10ec22b844f145a))))) (q (q (q (q (w 0x16c3bb8af90ee6 0x2b2c3bd43138eb6 0xc4418988330bd2 0xedc2cb4313862e) (w 0xb3404287428683 0x1e4c52c8313056a 0x2d32189c5750eb6 0x1ddc57c8773088e)) (q (w 0x1dca421c75b00b6 0x28b63ad8af9162a 0x296602d813b0eed 0x210c565c2b50511) (w 0x28b42e48b070e86 0x1ca2421c75b0626 0x165413188a10096 0x151c1e285190b36))) (q (q (w 0x111c4cb849d0bb2 0x210c06381050526 0x2c1c2d6874314b2 0xc5c18a8a2d0b92) (w 0xc4c02d877715f2 0x25e43bb48438eb6 0x1f7439448a180b6 0x27bc4e1830f149e)) (q (w 0x172458387431142 0x1dcc42186090f2e 0x1d6c001831315f2 0xc457878a8007) (w 0x20ca001c05b0eee 0x17fc2f0405b8c26 0x87c2ac43138a62 0x20ce22984008eb7)))) (q (q (q (w 0x180622986010bc1 0xa72421c3fd09b1 0x25441548a19012 0x924417482b868a) (w 0x67c12681c8905f 0xcd40d7835492f3 0x109c1b141af9316 0xb6441b49c3870a)) (q (w 0x1040be49ef85ae 0x135c516c4d5040a 0x13ac10f819494b3 0xe041a94b0589ce) (w 0x2c1e29083cf0bb2 0x2c561ab80ff0935 0x2402062c0d70189 0xac408b49018182))) (q (q (w 0xac6404829a822f 0x4c5444b1d81ce 0x1d1413f4a898fb2 0x45e08b812e8e8b) (w 0x5aa097c2bf0bb9 0x18bc32280eb13fa 0x177a598c65b0cae 0xf042b74b4d83f6)) (q (w 0x2d3413e456f846a 0x14420b4b4d857e 0x131a5a7c0eb053a 0xcd42754b518a36) (w 0x2d5606b86a096a7 0x2d4e0a8814d16a5 0x25025abc5cb0b59 0x28224a0c151029a))))))))) (q (q (q (q (q (q (q (q (w 0x217a504c7070a36 0x3643ee4b598876 0x17045a986fe8fbb 0x268a5a9c5bf0e16) (w 0xbd41504b5b8a36 0x25864b0840696bb 0x10525afc519098d 0x1d40854825904a)) (q (w 0x2d8e22985e096c3 0x2d960a7814d0539 0x4c00c801d0d41 0x51416a83068d43) (w 0x185c5a986f315ee 0xb5457b4b67859a 0x53c0a688d896d3 0x20d246ccb530de6))) (q (q (w 0x14642f14b6b859a 0x52c5b58707098e 0xc125b6c2cd02a2 0x270416a8b6f8472) (w 0xb345b686eb15ee 0x20aa5b6cb530de6 0x180c5b6482b80fa 0x2dce1c1835296e3)) (q (w 0xdf45bac6670d11 0x4ec24c849b13aa 0x39c38786f70012 0x2d9c3818b530de6) (w 0x2d942f985ef0b5a 0x5440a7854f15ee 0x2dc439086150e2e 0x17be5b68b530de6)))) (q (q (q (w 0x9842c083d90d91 0x227c3644b778472 0x1baa5bcc1370282 0x2dde11c8b771382) (w 0x2dee5a98b690de5 0x17c41c28b750b59 0xf6457b857d093a 0x1b2422f846308ca)) (q (w 0xc0c09b814116f2 0x1c5c2f78b7716f6 0x2dc439082cd0c2a 0x1bdc0a88009029e) (w 0x1c0c5a986f30e1e 0x17f22f7cb6d16ce 0x1c725b3c54708b6 0x1a82504c5ef1412))) (q (q (w 0x1a863888483090e 0x2db62e484631255 0x2dc62e484630be9 0x5043818a990d91) (w 0x1c741818137028a 0x236437f47038bde 0xb1441a4a998b7a 0x2de609c810a96ef)) (q (w 0x1bfc4a085b90e41 0x250654c870b11b2 0x2d52484c3d31211 0x70c02b87870062) (w 0x250438b84fb0396 0x5240ba8b77105e 0x50436449418e22 0x294c11c80750606))))) (q (q (q (q (w 0xe3c3504b559382 0x25c09a80a90162 0x19c03a86c90282 0x22d44e08a530472) (w 0x5245b28b5501ba 0x1bcc46c86ff0e22 0x2da44a086eb16a6 0x2dd20a4cb530de6)) (q (w 0x172442f85ad0852 0x1c0c15a85b90e42 0xb5437583a904c6 0x2bdc51c84e909d6) (w 0x53c0a68a570a4e 0x1bdc0a8814b0012 0x1bfc2f7871d0e1e 0x2a64385870711b2))) (q (q (w 0x2d4c3798a090e2e 0xb8c4a140098292 0x5265698973116a 0x52c0a6c0d10501) (w 0x260a780090dde 0x21420a5c0e71141 0xcd4448414f856a 0x24a22f7c46302a3)) (q (w 0xed425c46a18496 0xe842d188648d93 0xf8c2cf46eb824a 0xe5c2a146ef8a6e) (w 0x1a4e18b86928de7 0x12f2345c3170d15 0xc5c34644bd862e 0x1bde1cd8b488d1b)))) (q (q (q (w 0x241a108c6030421 0x183456346ff84ce 0x1c1e07a882a8e07 0x270a385c4f712f1) (w 0x113c365470f8a1a 0x1c4628689c88d97 0x2a1238bc709150d 0x18240a4471d8e32)) (q (w 0x10be304842e8293 0x6ca390c61712b9 0xd9453741b383e2 0xec623483b09057) (w 0xec2428c37d1165 0x57c11043b18792 0x22ce0b78a669123 0x28ea443c4bb110d))) (q (q (w 0x236600482b9057e 0x241e00480cf13ed 0x21ca494c01d14e5 0x85c15180b70d02) (w 0xa740da828104fa 0x240c6826b10de 0x6d40f9827c90e7 0x21ce0c6826b10e6)) (q (w 0x9ac43980230501 0x6340db82910006 0x26ec287815f0976 0x195c28f855890e7) (w 0x250600486b70a1e 0x6da4a1c1670501 0x2c5a4aec18f00d2 0x97c2cf49798c0e)))))) (q (q (q (q (q (w 0x63414e425f8a72 0x270e1c985e89383 0x262a4e4c3c506ad 0x151c31549f7831a) (w 0xfcc07084168c57 0x2ac251cc3351413 0xa7414d81910546 0xa9414c4a538012)) (q (w 0x22c42744a6f8546 0x29ce10c82171163 0x2a1602084d10659 0x12ec543c33509cd) (w 0x2b4e07381069533 0x28ca115c22b0ae1 0xb442f445718f82 0x11c0ca42d18a72))) (q (q (w 0x2bde30f87ba9467 0x2c5e32c869908d9 0x13125a4c335082d 0x2d4e2d3831f0a3a) (w 0x2d5607482730539 0x5b25b2c21f0ab5 0x111c42f4b6983e2 0x2df622385de96f7)) (q (w 0x25425bfc51b14ad 0x2832440c51b1102 0x1bcc26a4a0d8a36 0xac1ac46f387f2) (w 0xcc45758071020e 0x2e0600480e70832 0x64009801d003d 0x1b242594b838dc2)))) (q (q (q (w 0x10a421584968d93 0x85410f8580970b 0x2ba62d18ae8970f 0x1c425c4c41d1065) (w 0x2e2e2be858103ee 0x106a5c6c42b0d11 0x106a02fc05f00c6 0x20da031c05500b2)) (q (w 0x132426383830a3e 0x119c2fa4b8f8012 0x20142fb4b918b9e 0x119c23488369727) (w 0xf7c0094b958012 0xdf424c4b9787ca 0x2449c4b998936 0x1d76004875c9273))) (q (q (w 0x188a4d5c0091355 0x2400546238012 0x189e00486268017 0x18a2318c0090c61) (w 0x2431746298012 0x196e004865a8c5f 0x195a32ec0090cb9 0x2431646578012)) (q (w 0x194e00486528c5b 0x18f23cac0090f29 0x2441b463d8012 0x28ee0048a3a906f) (w 0x762538c00914e1 0x244d741d98012 0x2ac60048ab0935f 0x2baa56bc00915ad))))) (q (q (q (q (w 0x244f74aeb8012 0x1d16004874493df 0x1d92004c0091661 0x65a598c5b50b62) (w 0x196a5cdc62f0c9e 0x193c0ca4b9d8c5e 0x2e8619c84ea973f 0x2e8e3ce815f0e59)) (q (w 0x191a1e0c3c10159 0x2e9e0b58ba58c5e 0x16d45d4c5af0ee1 0x195c32681949757) (w 0x2ebe1e98580975b 0x2ec62d785b10fa9 0x7400980190d89 0x18c41b14bb38f66))) (q (q (w 0xa742d484e8976b 0x64416c886e976f 0x270e1c889c29773 0x70a5ddc15f0501) (w 0x22a25dec1c90066 0xd2420d48a982aa 0xa45d34bbf8b7a 0xc225d3c27d04fe)) (q (w 0x15f25e0c20d0406 0x2f0e2a785f50746 0x2f1623483310825 0x1a1a5e3c16504f9) (w 0x1ffa5e4c46108ba 0x9ac59d47ff8b92 0x1ec0af81ba9677 0x2f3628a85e29797)))) (q (q (q (w 0x1f625e7c4630fed 0x24da5e8c6e104ce 0x1641a34bd38b7a 0xb9c59d876897ab) (w 0xdc41b58bd305aa 0x16fc3b44bd786ea 0x1ec0de873697b3 0x31c197810709de)) (q (w 0x16ac0c282891192 0x145c073829b053e 0x2b4a5edc7a3050e 0x16f45ed4bdd80f6) (w 0x2f5c3a882f905aa 0x63414c4bd797b2 0x2f343f04bdb84d6 0x2f8649c85f697bf))) (q (q (w 0x15245e8c07517a1 0x1f940c689970372 0x8e417382ef0ed2 0x1cdc5eb87cd05aa) (w 0xb543ff87d904c6 0xbbc3f28bd70f9a 0xbe417e851512ca 0xbf62a4820085f3)) (q (w 0x24c24b2c18d0371 0x6ec1ac893182ae 0x55c4004bd78a2a 0x2e0c28a823909b6) (w 0xdac1ba837104ce 0x1da42e089369003 0x6e41aa818d066a 0x1e41ba837106d6))))))) (q (q (q (q (q (q (w 0x1cdc11c8801063a 0xdd41b882671706 0x243c39b480186d6 0x2f9603d873697c7) (w 0x251c23180f7126d 0x1f845d987e50a92 0x141c308861d0c0a 0x137c1ba837106d6)) (q (w 0x6ec0ab84d70fb2 0x6343b482a117ca 0x145411c8be3030a 0x1cdc3e0880105f2) (w 0xad40a0830697cf 0x141c26b4be990be 0x2a2c3b44beb8a2a 0x18a45414a8b8b76))) (q (q (w 0x63c06685a507a2 0x6d4141827d0b02 0x5f422980211766 0xb342f082b50ea2) (w 0xdc41b581e1179a 0x1e1428a850b06ea 0x2a0e2a481570e6e 0x17d42c0848f17d1)) (q (w 0x1bca5f4c5c90a92 0xf1425b84b50a0e 0x51c2fa858108b6 0x1f842e487d903c2) (w 0x1bcc5f48bb28de7 0x1f942a48a830fc2 0x8e45f581571516 0xbe41ba837106d6)))) (q (q (q (w 0x79c0f0826909be 0x1cdc3e088010fb2 0x148c41b426997ce 0x2a0e0c688928de7) (w 0x16d43b44a8b81ce 0x1e8c19a893f17cf 0x1f6413487370b66 0x2a1a400c7c11002)) (q (w 0x16bc3f2493f8b52 0x52a134c2691002 0x1e8c3b48801831a 0x17f42dc85bb08b6) (w 0x2fa628b82f90e6e 0x1f8428d83d30b05 0x2ecc30487d90c06 0xdd41b583710c16))) (q (q (w 0x2fa611c826917d2 0x2f942e089650ed1 0xdd449b87370472 0x2f325f6c36b06e2) (w 0x2fbe0f387e1125e 0x295c0dd851b17a1 0x2f4639b82690472 0xad42ed84c3035d)) (q (w 0x6be0ab85c9050e 0x55c0d78a670fc1 0x299c45c817e835f 0x2f443f0892f17e3) (w 0x12fc0f381e1035e 0x9a45f487e517da 0x17cc14f41af8e6e 0x8e45f281ba97a3))))) (q (q (q (q (w 0x1d4439b826902be 0xf5c2c041af835e 0x24bc3018bcc84d3 0x1da25f2c1e70fc2) (w 0x16ec22d87a302a2 0x2fa628b85fd0b72 0x200a5f6c2b910b9 0x16ec3d1876901ce)) (q (w 0x182c5d9813f0b72 0xdc41308b8317d2 0xbe40d7836b06ea 0x2e0c11c826885f3) (w 0xdac1ba837104c2 0x6bc13187d90a92 0x12e20d7c2f90fca 0xcbc2774269828e))) (q (q (w 0x1e8c231814a85f3 0x145c27781850b7a 0x32c16b800897d3 0x9ac59d815f02b2) (w 0x31c014828b0ea2 0x1ec0dd8ad302ae 0x8e41308737030e 0x16dc3f287850a16)) (q (w 0x4225f9c1af0f9a 0x2fde03b8bf58272 0x2e0a5f9cbf30ed1 0xdac1b8837517ee) (w 0x9845f98be29707 0x1da411c80e71706 0xdd40d787cd17a6 0xd521bac36b06e2)))) (q (q (q (w 0x142403d81bb1262 0x197429086649263 0x2f4e03d8bd69707 0xdd25ebc5bd0f99) (w 0x6be0d787cd0b7e 0xdd639b85151261 0x1352498c15f0ea1 0x2ec2d64be38a2a)) (q (w 0x2fe62f885ac97e7 0xc6a5fdc0e90829 0x135a5fec03f0186 0x7ac0f387c11052) (w 0x276c4644bff8a2a 0x2bfa601c0e71803 0x55c4b04c0588a6 0x5a60148168980f))) (q (q (w 0x131a604c3f10825 0x26aa605c1f903fa 0x2b62606c26d04de 0x3ac4ad4ad9866a) (w 0x191432b495b867a 0x2b0616a8ac0981f 0x20da608c65d0d7d 0x16cc3d14c138a9a)) (q (w 0x305e0af8a56982b 0x17242ed4c198a36 0x3076073891a9837 0x1e8c60fc3350a92) (w 0x1f342d785b30fca 0x6bc2cb87d90b62 0x2f9e5f385150a2e 0x1f943088b6d0fc1)))))) (q (q (q (q (q (w 0x1f642d887cd0c0a 0x2f9c30e87b30c36 0xcd44474b6d982a 0x2c14317864e97cf) (w 0x30860688282982b 0x27e2611c13b0215 0x6344c74c25866a 0x267e160899e984f)) (q (w 0x1ffa614c5c911c5 0x27ac39b4c2b85aa 0x2db43ec84ff066a 0x1da43d18c250976) (w 0x16d42d987e50f9a 0x1e8a616c5af0b62 0x16cc3f28769184e 0x13f439b85af0b6a))) (q (q (w 0x13cc3e684f90fb2 0x13ce5b68c2d0f82 0x2db63f985a7150d 0x23b2613c2a3106d) (w 0x11642004c2d87a6 0x58419184c888b3 0x30c63438629185f 0x20da619c549175d)) (q (w 0x222a61ac51f0a3a 0x1741a44c378276 0x30ee5878bcc9873 0x1ecc61ec13b10f9) (w 0x5443d14c3f878a 0xbbc2fe85b908b6 0x1da42db87cd0a2e 0x2e020a8c6090b76)))) (q (q (q (w 0x12c2318497087a 0xc7c3c2850b17de 0x2e063e0807b06b2 0x61c15a88d917bd) (w 0x9ac472827d0376 0x142c5c0875102be 0xf140a887e500f6 0x13c43e084f70e6e)) (q (w 0xdc41f680a10f66 0x6bc2cb836b0b36 0x23663ec85150a2e 0x2f62472cc3f17dd) (w 0x107420d48d991b2 0x39c3d1847b1703 0x2f7e1978bf501ba 0x1cdc03d83c5111e))) (q (q (w 0x145c2cd83e90dc2 0x23645ec81af0a2a 0x1f6428b859709ee 0x26ba46cc1af0a2a) (w 0x29e41ab8bd980e2 0x265c3fc829b09ca 0x9ac3c2850b10de 0x34c0658ab097df)) (q (w 0xc2415a827f178e 0x5045f782d505ae 0x17245508bb90b5a 0x1d441358c3b0fc2) (w 0x13ec3e084bb11ca 0xfb41e287850a16 0x1f343d981510fca 0x145c2cd83710b2e))))) (q (q (q (q (w 0x30fe1b581af0a2a 0x198416b89cf0c4d 0x29cc123802d1476 0x6dc1ac833903e2) (w 0x63403d888f0372 0xfb40508c3f0e6e 0x1e14285837106d6 0x6bc3e6859b078a)) (q (w 0x5443f285150a2e 0x59c31e40a18fb2 0x4141418463014e 0x9bc09d80d10936) (w 0x1e145e68c3b056a 0xb9c18542478f66 0x91c42d87e086d7 0x13ec47287c10ea2))) (q (q (w 0x1f943d98597078a 0x145428b859b02a2 0x17043d14247835e 0x223c1f6c33506e3) (w 0x2843b482470e6e 0x1f6428b859b078a 0x2863e681af0a2a 0x1dc1e28bdf06ad)) (q (w 0x6bc2cd83e90dc2 0x195a123c5150a2e 0xfb41ab48e5935e 0x1b8403b82470ed2) (w 0x23643e680a107d2 0x145428b859b078a 0x195a050c7d9035e 0x26bc110827f03f2)))) (q (q (q (w 0x1e14285807101fa 0x16f43d1424784d6 0x1f945f4832f112e 0x10f424b43ed82a2) (w 0x142c53c868711b3 0x9cc5f94bcd8f0a 0xc8c4d78629020e 0x269c0e54bdf86b2)) (q (w 0x2f345ef8067069a 0x6bc3c283390666 0x269e25d8aa10b92 0xd5c0c280670391) (w 0xf145ff89a71312 0x145428b81af0b32 0xfb43e681510fca 0x2fa606f8104934f))) (q (q (w 0x2b3a5e3c2bf178d 0xb5c5e388371272 0x16b45508b8517de 0x9ac3c2850b0976) (w 0x91a567c5c91772 0x294a123c0fd17da 0x88413e80cb057e 0xa740c281c502ae)) (q (w 0xd640338071048e 0x2b3c3e08be3063a 0x269c3a8826b1772 0x16641e287850a16) (w 0x1f9428a8517035e 0x91e1f687cd02a2 0x13743e0804b1261 0xd640db831d02ae)))))))) (q (q (q (q (q (q (q (w 0x1cdc0c685ef00f6 0x1f941f687cd048e 0x6bc2cc83c502a2 0x2b6a123c5150a2e) (w 0x216c3a843ed88c6 0xdc61f683709263 0x5443f285bf0f9a 0x18543f082470ed2)) (q (w 0x91e3ec861f0f66 0x13124d3c85b0fc9 0x1c41a684c91572 0xccc5e6864517be) (w 0x2a842e487850672 0x25433946458976 0x50431480b1016a 0x7043708bcd02e6))) (q (q (w 0x19c03880770aa6 0xd5c27381850326 0x6bc3c286451312 0x1da425d8aa1035a) (w 0x2dea322c75106e2 0x302c41b4a53856a 0x123c2d685dd04e2 0x1fdc2aa86870d0a)) (q (w 0xb544e7899710a6 0x1b840a08a530606 0x17bc32283c707aa 0x2a844d383710ed2) (w 0x13ec3e687c10976 0x6bc3c2850b09ee 0x18543f085930b92 0x187c3d981510fca)))) (q (q (q (w 0x19160658bb48bdf 0x1f9430a89310fc1 0x1f6430f87b302a2 0x269e136827c9263) (w 0x1224521ca431475 0x55c0f884db063a 0x6344b28a73036e 0x137c28283710ed2)) (q (w 0x5443f285150a16 0x1cdc03d84f30fb2 0x155c550886a86e3 0x105419885a707e2) (w 0x16fc3b480e7112e 0x118c5b887f70446 0x1f3427887c10096 0x17bc39b893106e2))) (q (q (w 0x1f8412387850a16 0x1ecc0a887e50c2a 0x17d20a8c7d90c3e 0x282123c4650aa6) (w 0x107425840a182a2 0x119c209415188f6 0x18f21b8c33507e2 0x1a3c1ed45ef84de)) (q (w 0x63c19e89888d1f 0xd641c0849c8fb3 0x1a5c24e4931879a 0x2d8a34bc3cd063e) (w 0x2542529c5150c2e 0x146c2e485d90246 0x2843d98a530fc2 0x176409185da9573))))) (q (q (q (q (w 0x17d45e98577159f 0x1ecc52987e10b92 0x2ae43e087370142 0x1a4c13985ac95b7) (w 0xa434183630c62 0x1e8c5698467081a 0x1442df85bd0ed2 0x6ec0ab84d706ea)) (q (w 0xe8c487807b079e 0x142c3e68adb17a6 0x17242ba87850a2a 0x13cc3d98a530fc2) (w 0x2ae43e087370142 0x137c4fa8bea86eb 0x284279857506ea 0xdd655c87c10e6e))) (q (q (w 0x217a4fac3a7111d 0x31c203843b023a 0x1da43d18ad315b7 0xd6418e85bf0b7a) (w 0x294c3f087cd00f6 0x2f9c2354b638f66 0x217c21386590d32 0x2dee39b87850a16)) (q (w 0xb6c5dcc18d14c1 0x2dec15186530cd2 0x27d439b81570a16 0x1ffc2be852117d6) (w 0x2d8c26f85491256 0x294c3f085c90aea 0x2ae43e084f30f66 0x1cdc1ba82410476)))) (q (q (q (w 0x15ec56744f38142 0x1f842e4837509e6 0xdd605087b314a6 0x13ce1d1854f0b01) (w 0x146c2bb8bd30f81 0x110441b4ab98142 0xdf416187850a16 0x17642ed85830546)) (q (w 0x17d42a8854f1572 0x294c3f085c90fee 0x5b25b1c7370142 0x42c0dd802901a2) (w 0x1e14387864900f6 0x19a44f082da8c93 0x243a4f0c50b0ca6 0x217c15189e10436))) (q (q (w 0x148c55c89970c92 0x13cc52987e10a36 0x1cdc3d9837516c6 0xb0c41b43758142) (w 0x109c2a8837d0576 0x17642ed857f0b06 0x142c5b184f306ea 0x294c3f085c90f0a)) (q (w 0x223a1bac0a10f66 0x2f9c34985ad081a 0x20dc34c82a708d6 0x217c21386830cb2) (w 0x90411d87850a16 0x265c28d85210af6 0x17241ba85790bea 0x1cdc3d98a530fc2)))))) (q (q (q (q (q (w 0x51c0d788c50142 0x265c16a82430dc2 0x294c3f083750af2 0x27d439b80a10f66) (w 0x17242bc857b0bea 0x2843d98a530fc2 0x1fda279c73706ea 0x1b840a381af1362)) (q (w 0x17242ed82b50486 0x1cdc0508a530fc2 0x142c15d88368c93 0xdf41b046e18f0a) (w 0x192421386e10702 0x13cc5e185d90bb6 0x17241ba823b0482 0x28439b8a530fc2))) (q (q (w 0x86c0dc43758f66 0x195c0c5862889e7 0x169458787508317 0x15dc2f385f5125e) (w 0x79c24c849b0876 0x1f8409d80a10a2a 0x1b862a48bd68c93 0x1e8c1e980a10b02)) (q (w 0x2786050864908c6 0x298c3a882a7161d 0xe142f38837125e 0x15e42bd849d0876) (w 0x11944f0823b0482 0x79c09d864908be 0xdd43c285150a16 0x19263f080a10e6e)))) (q (q (q (w 0x1b8605086e10af9 0xa0c48581590cb9 0x3442d2826d136a 0x24bc3a88b0f13aa) (w 0x126c21d85e7056a 0x145428581e70932 0x1f8409d80a10f0a 0xf4c37087a29217)) (q (w 0xdd4324890b08c6 0x2ae2324c0a10e6e 0x172405085f50af2 0x28455c8bae8dc3) (w 0xb5c2e087689217 0x8ec2bc8837132e 0x119423187a31216 0x148c29086e108be))) (q (q (w 0x238c05087850a16 0x1cdc1ba86490b92 0x6342db87cc86eb 0x1e8c3b480e71142) (w 0x1f9439b85b90b76 0x6343e6464986ea 0x182c2fe46e1853e 0x1f9428b82d511c7)) (q (w 0x1ecc324845b06ea 0x172c21385d89217 0x16dc07386e093c3 0x16ec3d186e18ed2) (w 0x1f9448589f58b72 0xc12485c73706ea 0x9ac5878ab985de 0x180c3a885bb0ed2))))) (q (q (q (q (w 0x1f940d787e117ca 0x3943184b6386ea 0x7ec32d4b7b81c2 0x26d427485830446) (w 0x18bc31885a904e2 0x1a40da8b55053a 0x39c4b2818d00de 0x1e8c3b487cd08ba)) (q (w 0x142c2dc85bb0b6e 0x1cdc1ba87e50f0a 0x2f1e32480a11216 0x1e8a370c5bb0dc1) (w 0x2f1c4fa4bcd8b72 0x27d639b83750fca 0x2f1e2e682b90bb5 0x9c42ee8443106d))) (q (q (w 0x39c0c6829d0b4a 0x16ec2db87690f9a 0x118422e86e103b2 0x2f343f287850a16) (w 0x8ec120864916c6 0xdd43f2890b13ea 0x1eca1bac0a10e6e 0x195a324c7e114a6)) (q (w 0x7cc41b46e18aa2 0x242e2dd87e48e6f 0x19242df87cd12ce 0x2d4c3e049f58142) (w 0x13bc32584f50cb2 0x24ac57487cd032e 0x2843c2850b0a2e 0x168c0c28375035a)))) (q (q (q (w 0x16dc3fd87cc94a7 0xcbc1f88a530fca 0x106420a821b00a2 0x27d43b480e71142) (w 0x27d458e87688f9b 0x24ac5eb47cd8f9a 0x2843e687a30b92 0x1e8c2dc87e50c92)) (q (w 0x16e43f247cd8f9a 0x3740c2899493eb 0x2ba609d886694a7 0x15f23e6c0a10f9a) (w 0x226a5b1c58103ee 0xc7c1a9489b856a 0x242e231890a979b 0x29e44f789af0535))) (q (q (w 0x1f3423287850a16 0x12402388da97a7 0x10ec44548db81ce 0x79c49785e717bf) (w 0x1f8409d80a10a2a 0x39c4774be38c92 0x1e8c485876911df 0x242e3a8813b0f9a)) (q (w 0xf4415e802517a5 0x127442e810b0442 0x1f9421d80d108be 0x9ac5878a2b0bce) (w 0x1d4448585c10ed2 0x1454324813b17c6 0x19263f087cd0142 0xad43e081571101))))))) (q (q (q (q (q (q (w 0xdd414487870516 0x192a3f0c0a10c92 0x226c181490b8ca6 0x1e1428582d513de) (w 0x19242e480a1035e 0x154402881969137 0x300c3ff8997053e 0x142c1b186511136)) (q (w 0x19241ba81ad0f0a 0x1f3423384690142 0x35c42286729137 0x19ce1ba87e10fba) (w 0x172444d8521159d 0x39c09b80a10c92 0x1f9430589f08fc3 0x145c33987690fc2))) (q (q (w 0x1f863d987cd08b6 0x226c15a85210bb5 0x19242e481450512 0x20a244dc0e70142) (w 0xa2c40282b512a2 0x182c2fe82d50512 0x414063889b0fca 0x1f84339876901ce)) (q (w 0x7ac0f385170ea2 0x1ecc3e6845b06ea 0x19ce05086490f46 0x1f8617382d30605) (w 0x14842ec837d0af9 0x226c48289ee9137 0x172423484670be6 0x19243e687850a16)))) (q (q (q (w 0x1f92567cb3b0142 0x2cec16a8acf11c6 0x5143f047e58ed2 0x17540d781eb03c2) (w 0x19cc13b86490f66 0x145c3d186730fca 0x7863d987cd08b6 0x2a9a28bc7ff17ad)) (q (w 0x20dc339c31d0746 0x20a4291842709b6 0x25442ed85dd0f82 0x226c0a28303056a) (w 0xb5416c82d70be6 0x145428581eb03ce 0x2843e681af0f0a 0x145c1ba86490b92))) (q (q (w 0x28432485c10ed2 0x7844fa81e10f66 0x79e4858196835f 0x19242ee88d704fd) (w 0x17043b4826b0582 0x1ecc32485c9083a 0x27d40d7875103c2 0x111c44541af83c2)) (q (w 0x6bc0f5c13b03c3 0xa7a050c0a10c92 0xfa42cd41af830a 0x142e1778b3286eb) (w 0x13a228ac43b1859 0x152449585178b42 0x260ae80088c93 0x2c23a8c07906ad))))) (q (q (q (q (w 0x3ac31447698b26 0x1e8e0c9895a8f0b 0x1ece10d822309d1 0x125a3e0c1fd0b05) (w 0x39408347cd87a6 0xe8c2c047e180d2 0xcf420b47e5875a 0x251a414cb7b0c62)) (q (w 0x12044bc48d78752 0x242e2138a7091c7 0x6624adc5290bb5 0x25e60db81bb042a) (w 0x176a4fac66905b9 0x26543b74aa78b9a 0x2f4e2be87d6959f 0x2da60db8b690371))) (q (q (w 0x1d625ebc9990f8d 0x2f963a08be38b76 0x2606324898110ad 0x25e2438c02310e1) (w 0x173c1b14be78c96 0x9ac0ac87fc97d7 0x25403247fd82be 0x174415185f880cb)) (q (w 0x1d8c2dd87c897db 0xf8c00c809e97df 0x12d409a83dd07d2 0x1a0c349409f8142) (w 0x16b25f9c331066a 0x8ec32b46938d26 0xae44d34bff8482 0x1c244b887c2934f)))) (q (q (q (w 0x30ee050874b0ec6 0x1eec3a4881d0f71 0xa6415585ac987f 0x9d613a874e9883) (w 0x10d2621c5a50bb1 0xe0c2c14c458c16 0x1c42623c9b506c6 0x185c3dd4c498706)) (q (w 0xaf41414c4b8c06 0x9bc3184c4d82b2 0x314607480be989f 0x6345ed85f309d9) (w 0x314e533874897b7 0x15243494c558f72 0x7ec0dd45ed8bda 0x315e33c86468d27))) (q (q (w 0x135262cc5bb0e81 0x3a44e64c5b89e2 0x31762db874c939b 0x14f40be4c5f8eb2) (w 0xb8e05082e298c3 0x20420f6c0a103d9 0x2842a248118142 0x21d605088748a8b)) (q (w 0x252245ac0a11169 0x2844b849498142 0x24d6050893492e3 0x264a4c6c0a11319) (w 0x28448e49938142 0x4e0508012923b 0x245a114c0a10451 0x28449149178142)))))) (q (q (q (q (q (w 0x26b605089ac9247 0x7200cc0a10031 0x284164401d8142 0x89e05082268593) (w 0x52253ec0a114f9 0x28421741498142 0x25660508958885f 0x1c82576c0a115d9)) (q (w 0x28441747218142 0x2e5e0508b96905f 0x22a2494c0a11251 0x9c462040a18142) (w 0x310650d87de9153 0x1c32631c1fb02d9 0x319e3918c658b6e 0x15f42ad823b0b05))) (q (q (w 0xc1c2b4892e98d3 0x31ae30582ef0bfa 0x25c250fc5cd143d 0x2b940db4c6d8c3e) (w 0x31be11c830295cb 0xa82638c0130d8d 0x16ec3604c7381e6 0x87c10d899698eb)) (q (w 0x31e64f78b1698ef 0x31ee1668a7f0451 0x31f6009801d0d81 0x31fe3688b190ed5) (w 0x1b0a640c01d0d59 0x320e009801d0032 0x1ed2642c26306d5 0x2632643c60b0c12)))) (q (q (q (w 0x322630f826312e6 0x31c2645c2cb05c5 0x31d2638c01d0032 0x323600d8011002e) (w 0x1a9a217c42f104d 0x10ba647c013003a 0x10be1668a7f0c06 0xc3418382df105d)) (q (w 0x264c417895485bf 0x2c2a16fc2df058e 0x45c09a495585ee 0x32463408b04822f) (w 0x3202649c4f509b1 0x105a640c0130032 0x15bc09a4c95866e 0x7b42db82f30bfa))) (q (q (w 0x2c3617b8b0c85e7 0xbca64bc5470bf9 0x3ac64a42f3961a 0x324e0ba8c92961b) (w 0x1c9a64ac0970151 0xbc40f64c998b76 0x12ec58242f185ea 0x6464742f58c96)) (q (w 0x31f600c8c7c960b 0x2734647c21b032d 0x5143b04c9b96aa 0x327e4cc87b8993b) (w 0x32860a98a670e3d 0x328e30b814505bd 0x2632652c2551021 0x329e16782c7105e))))) (q (q (q (q (w 0x1b12010c0210c61 0x17da654c0ef01e6 0x16242774cab8aa2 0x184c1ee84b4995b) (w 0x32c62a8857e995f 0x3212659c5bf0e19 0x1fa44078c858c3e 0x19343434cb5891a)) (q (w 0x9fc0fc816a996f 0xb546374cb98502 0xdf61be83529977 0x32f607980ef0f21) (w 0x1dd2460c1711181 0x41265fc3df07ca 0x11fc3ba4cc181ce 0x331623f8cae9987))) (q (q (w 0x2b1a663c37f06a5 0x13ec26b4cc98c26 0x18642e34ccb8a62 0x289c6584ccd89fe) (w 0x1c42a88b9a999f 0x18342e34cd18bee 0x7c42bf4cd389fe 0x2f864f78be099ab)) (q (w 0x13a266bc33b0831 0x1bca66cc54d0322 0x81418646f38a42 0x60a102c145131a) (w 0x14a45ca4cdb801a 0x337e5c38b9a99bb 0x41a670c4ef0fa1 0x33960728ce380d6)))) (q (q (q (w 0x335a673c54709dd 0x2dec1b14cd788d2 0x33ae19b8bb499d3 0x33b607780f30d59) (w 0x1524677c3351235 0x26c615a89b099e3 0xa74679c21b03b1 0x4fc5664cf59676)) (q (w 0x33de1f184b8959b 0x70a679c2bf19e5 0x171a67cc15302aa 0x4dc1834cfb89fa) (w 0x64c5ce4cfd85aa 0x339e1978ce699ff 0x5aa680c1a30a01 0x118c3db4d03981e))) (q (q (w 0x34162ea88230c2e 0x115622684550ee9 0x118c683c5bb0fdd 0x342e17883049a13) (w 0x246a686c3d506ad 0x31f2687c0e5067a 0x1362688c4850916 0x32941834d1382ae)) (q (w 0x32960a28ca7061a 0x104a3fec15d0ff9 0x3744c04bdb97b6 0x8441714ca7882a) (w 0x96c4ec85e49a2b 0x4fc5b049d98612 0x345e408830896c3 0x245c18582c71359)))))))))) (q (q (q (q (q (w 0x74248bc2e70282 0x1d720e8c611059a 0x53c37e4d19989a 0xb3c0c1414f8506) (w 0xc1429c88109a37 0x318426c4d1d8bc6 0x20bc0e44c6189aa 0x2840e1484f909e)) (q (w 0x2ddc0ba88c1105e 0x22ce45982f09a3f 0x2862690c0e71939 0x328c3d64d23826e) (w 0x349e1098d189a4b 0x27fa694c5370b3d 0x258a695c55d0abe 0x13e4306853114b2))) (q (q (w 0x339e0c28ce694b3 0x422696c4f109ad 0x152c6094d2f80d2 0x34c60ac827c9827) (w 0x277a036c06d0371 0x107460249df8076 0x1bbe30986ee980b 0x3142471c14311c5)) (q (w 0x54c1024c5184e6 0x2fce18b8bf2840b 0x30d2379c50d0de5 0x13d468f4c358a1a) (w 0x34963848d249a3f 0x29ca609c50f1825 0x5146354a738322 0x160028c9a98d7)))) (q (q (q (w 0x2e3a188c311188d 0x2bfc1964b8f8362 0x10041c985c7099a 0x183c22985e10842) (w 0x183e1f98c50899b 0x32225f9c51117e5 0x185c6524c47828a 0x31ae2408c6a98a3)) (q (w 0x2ed2188c9bf0621 0x42a644c3cf00e6 0x11d46614c9b80ee 0x330e0fe857e994b) (w 0x32261a98c8906a9 0xa02608cc110ab5 0xf7c25a4d3382ba 0x28b65168d2c9a6b))) (q (q (w 0x1c8a079c0f30d65 0x57c0a74d378b6e 0x34e65c88836829f 0x34ee22784571609) (w 0x317a69ec13b11e9 0x245c36c4c5f88c6 0x1d2269fc7050272 0x16ec47e4d41899a)) (q (w 0x351648b86cc9a87 0x351e376810b00ee 0x35166a3813f1a89 0x17826a3c5bf0ed9) (w 0x16dc3ac477d8efa 0xd3c47f8aea9a93 0x1cfc47fc071078e 0x42c5cc849b0b6e))))) (w 0x23d439487351a86 0xd4b8816 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,10847144930335655264275),(4,9683563503006389360224246080095095127960367439890),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,1842045369547112454),(23,62871669684270893737582734),(27,66800826099900788803485832),(37,1026920227353051177),(45,9335137994716412084412),(47,999917878961823879),(49,999917878961578119),(50,7305658333200229924999),(54,26391030841351),(66,4026982453),(73,698225990771489792647470661644),(79,42540184482971909164453014456585420950),(80,1040433780048076967),(81,77379554481080115515662496),(83,56631627014151),(98,99516138307731),(121,9371770231199187894398),(136,1135030266031177876),(139,8191336241416805433486),(146,572024229395554336),(151,563017029805056045),(164,1148550408278655136),(165,51682885427238),(166,3557179428),(167,77380587498685011130130452),(168,1013430876867526816),(180,10773132750418941878293),(181,10773348923201055662084),(182,10773348927599370608644),(190,810742502202318980),(191,1026915284316102788),(192,1026919682362613892),(193,1026919682631049348),(197,17613609726801645310645872814238875652),(202,10846928735012546469894),(203,10847144907794660253702),(204,10847144912193109417990),(212,1035923583082487942),(213,1035927981531652230),(215,91813382119446),(216,7181475876),(217,68726255132717),(232,1139547610224697512),(233,53331616120840),(236,4649056922774018572332),(240,68727060832288),(243,262474118076930293647676858374),(244,1026924081684324520),(245,8389533793),(246,102266259734690),(250,8523702366),(256,563012083211083824),(258,140752589291685),(264,140204712960173),(270,30239925592079),(272,30240126828564),(275,140749636386961),(276,77380587534757796332716192),(277,1144046262788169905),(291,572024229798355023),(303,77380587593332631719485585),(308,9445746396616225063057),(314,990861195576434740),(344,423386197889835030),(356,77380587593307341140115618),(360,9445872508950931742893),(367,9445872477061671829664),(369,140200551743650),(376,105015642783906),(377,633902377990552182424973082774),(378,118478530806414892184436742),(380,1071984270166507591),(382,4686036006804967432240),(391,80273342496835),(392,123314603001751481291939888),(393,1148557009375502556),(396,887298196832829572),(397,896305396087570564),(402,1459221259950268420),(406,125358017388676),(415,12027736550504854511622),(416,77380144848956864620781744),(419,117661570228358),(420,126457663250566),(430,77379554490087314904318097),(432,5369266217),(433,15053020595190753755202),(435,923326993851793540),(437,140749770719392),(438,932334193106534532),(440,69825901322327),(441,986377388634980484),(442,77380144857966263972266129),(443,119860593524899),(446,51132458647620),(469,108312969494662),(471,38387453479846891496267846),(472,69826572378191),(480,72240992499850645983035528),(502,6752080356856761688151),(507,1751949738842415122),(511,995403832162164900),(535,1148557009375109289),(536,4685896383670841393178),(538,9445881507354093682848),(539,14497194132),(554,9335169517714511872120),(556,9298167939327409619140),(567,999917878962077831),(580,6510116881),(606,213861857525859),(614,16980582625),(633,283753167957860360),(645,140754603065569),(650,995365344221339735),(651,67627347927078),(661,13429734148748914294828),(662,13429788193594314162220),(663,13429788191944442740780),(672,1080994217999302828),(673,1135039063399170220),(674,633901471333153050184327233708),(683,13503521126143398363182),(684,13503584177088541343790),(685,13503584176538181550126),(689,1153061708514320574),(694,1144046262788341934),(695,131957436235919),(696,1026940575633997924),(697,1144045712428351662),(745,15053110685878018850874),(758,1000293939306824141793743487026),(759,212945636025596127444004290564),(768,140204713017569),(775,391843405895991315),(785,1751936540138848260),(786,103366375375008),(787,1769950938648330244),(788,1787965337157812228),(789,9445818460804647608401),(790,1751958533056086060),(791,1823994134176776196),(792,1842008532686258180),(793,4686022496006487916625),(796,141295700902000),(797,3252503),(798,25994340335139282386731012),(799,901258132033129809413424119852),(802,2150158270771006118239077111218180),(804,572019281996005414),(806,3252519),(808,3350823),(809,1769972931565568044),(810,14352044320389790793794),(811,1783483730447679532),(812,14499618272979467206722),(813,1819512527466643500),(814,1842030525603495980),(817,2271899778577775274351287710793772),(818,15053047628335000698926),(819,14794766178158820032578),(824,3350847),(825,13221224527),(827,3252549),(828,3318085),(830,3187015),(832,56631425687559),(833,14942340130748496445506),(834,1787978535861379090),(835,14610298737421724516418),(836,1801489334743490578),(837,218259904036963),(838,216060880781411),(839,2271892347914856037619194541916176),(841,490918750682685448),(842,9999556640),(843,454917444944371744),(846,91811972677640),(847,3318111),(848,7674633757517434462344),(849,3285359),(850,80273342496875),(851,756685010740740136),(852,1026900988382969956),(854,1134987379439861884),(857,1143994578694602878),(860,1080944183911415920),(861,963850593599782998),(864,819735405523927094),(865,1035908187637710950),(866,1008886589873487968),(867,810728206269186100),(868,9445746396616225054880),(869,1153060609002791128),(873,1153061706366836926),(874,105015575674934),(880,119688342123810798424244268),(885,4685909891720273322016),(887,9335137996365679403184),(889,309519165997544756919495245870),(891,138554573168781),(892,54429382639636),(894,486444288650321940),(895,140203907317905),(897,1139547611097506012),(899,1040449722765156487),(901,1085494515534733448),(903,15053034108739421585474),(904,307042076661112988414421516332),(906,125907236061293),(907,1153046861079937040),(910,1153053458149802000),(912,1139534413065109649),(917,454900949786730537),(923,2150158270771006118243477641109550),(930,2150098844208105591415719610859524),(936,43985163067409),(941,13503584177088541343783),(942,2150098844208105591415721020260358),(948,636374026570292702559656329352),(954,1117012568181407864),(956,486444289120182308),(958,140754468700333),(960,9445872508401713119436),(961,30239321489415),(962,119989097627488584571437060),(963,125906229469332),(964,11252991316006586122306),(966,1035926876180766772),(968,1116972980930379896),(970,14647138180723541983236),(972,8855473082259450224692),(977,56630687752199),(985,56631426015279),(992,508950742452011053),(998,62128917299292),(1004,463926292795170823),(1006,12148088965),(1008,47831507435527),(1010,62128782958640),(1017,56631157776466),(1018,463924093772251215),(1019,69827377741886),(1020,69825297276990),(1021,56631157776406),(1022,21103644531929143198848045331077283846),(1023,572025879736934462),(1024,463922444504588329),(1025,2147663889),(1026,67624126308374),(1027,1013432525396541492),(1028,51682885394454),(1029,34088551882774),(1030,4026966066),(1031,138549270642784),(1032,12819202210),(1033,60480052568134),(1034,140204712886460),(1035,136350247354464),(1036,141303955308668),(1037,12950091770787864870978),(1038,140204712886453),(1039,140202833838296),(1040,118209580613684),(1041,141295700902008),(1042,572017632124526614),(1043,1153054008510218409),(1044,123616465476733269268643844),(1045,138553499295951),(1046,1148557008301686972),(1047,102266461036706),(1048,16711139414),(1049,139103322177732),(1050,125906699329705),(1051,262470492037476332793191841836),(1052,9408979020804787773602),(1053,12617949331),(1054,896315842521899142),(1055,140754468700341),(1056,140754468700221),(1057,1044961022195302549),(1058,12282306695),(1059,140202833264782),(1060,55529901023268),(1061,572010484829126688),(1062,855784546259771542),(1063,1044937379474096264),(1064,68726255394893),(1065,69825498669118),(1066,140204712927420),(1067,572019281996005438),(1068,14429741110),(1069,69827377766453),(1070,32989040254996),(1071,69827377725500),(1072,454896551270432809),(1073,68725651243059),(1074,572010484829143110),(1075,62128917299232),(1076,572019281593294880),(1077,13540387581146570522690),(1078,2271904730338006202848682145497134),(1079,34088551882790),(1080,22542538678277),(1081,463926290647785513),(1082,9298240004618901356740),(1083,310770916827136005),(1084,454892702644117542),(1085,13154549853),(1086,68725986951200),(1087,32989040255012),(1088,563012082606768164),(1089,103912238432364),(1090,8560081976655388745861),(1091,463926291520200745),(1092,1153025970023956541),(1093,62128917282848),(1094,62128917102633),(1095,5369282601),(1096,454893802491289620),(1097,30240126844950),(1098,47832447229990),(1099,572010484829044791),(1100,72542264363739312596639814),(1101,563017031214809165),(1102,10133700616),(1103,508960090515308561),(1104,423386197419933718),(1105,4698177577),(1106,10133700628),(1107,563017029805252677),(1108,441397847418920998),(1109,7382818883),(1110,127558718095429),(1111,7584096323),(1112,495452588020785190),(1113,9334912789443322912930),(1114,103915996954786),(1115,9194176532),(1116,12617949317),(1117,92370050818182),(1118,12148121748),(1119,11275468809),(1120,1139538264442904745),(1121,69825297104947),(1122,104465417109565),(1123,6510329948),(1124,47834259308599),(1125,963849490866184201),(1126,30238717313031),(1127,104466222547089),(1128,9999482902),(1129,29139205685253),(1130,2147647493),(1131,572025878461669447),(1132,563003286044237904),(1133,47832446869511),(1134,47833453879334),(1135,127558718095493),(1136,2751725590),(1137,1148550411231920273),(1138,262463237744594295481530769412),(1139,563000534983155732),(1140,8389042226),(1141,8389058613),(1142,572010485164728400),(1143,47832447229984),(1144,572010485164728352),(1145,53332622442513),(1146,2751725588),(1147,999903581619470359),(1148,14765555733),(1149,55528894308390),(1150,9371909852130196578344),(1151,2576128492272010149857897312960521),(1152,999887088206897294),(1153,563017031214735452),(1154,563017031214342189),(1155,222655533981702),(1156,68727060832350),(1157,2150170654704944627616123445100548),(1158,1008885487810977801),(1159,3221561382),(1160,68010194893611054185111712),(1161,127558718095469),(1162,62125158727697),(1163,1153060605110010001),(1164,9445818464106941358256),(1165,495452589698629654),(1166,9445588749185166082193),(1167,140754200363233),(1168,77380587629359780008001717),(1169,9445881487009235861649),(1170,1153060604975915181),(1171,62127104729096),(1172,981897982156251301),(1173,572024230469492830),(1174,123709488136340),(1175,103915996954748),(1176,53331481591816),(1177,60480052568102),(1178,140750106149009),(1179,981902380337037398),(1180,314470321470415540720478142508),(1181,56630419439654),(1182,495452588557656105),(1183,60480052453427),(1184,980486596373007170792585642030),(1185,454892702778163205),(1186,9445872500154570506400),(1187,69827377872990),(1188,1153054008375787680),(1189,77380144799411771631329440),(1190,9445746394417134698656),(1191,77380144799408473029337248),(1192,563017031214735420),(1193,7583858705),(1194,1153061708514443439),(1195,8781505959783715618961),(1196,1139543209158131872),(1197,563017030409093165),(1198,56627600588807),(1199,1153060608667295932),(1200,990873288660762660),(1201,1153060609002873020),(1202,463901001410486280),(1203,572025879736934494),(1204,77681158607051135227404424),(1205,130303671771268),(1206,69827377856604),(1207,43985028849681),(1208,9445818433866948690080),(1209,1153054007906115744),(1210,60480052453414),(1211,8191210148874247389329),(1212,88859811120683203371794438),(1213,125906229297285),(1214,572019281995628561),(1215,100616455241791),(1216,6752183940748373975134),(1217,572019282331623472),(1218,999899734335553686),(1219,62129655119889),(1220,56631627399206),(1221,56631627538470),(1222,1153045211477541026),(1223,572019281995948070),(1224,139103322177684),(1225,139100905914530),(1226,12282282134),(1227,69827377872958),(1228,16980025492),(1229,125355601207437),(1230,14765162565),(1231,563012082606710825),(1232,131400163344446),(1233,563009333827960868),(1234,62128917086216),(1235,68723436593188),(1236,9445872508401712857269),(1237,2150190453584585897409895756611588),(1238,102266460979345),(1239,1787965339640979460),(1240,96767761178685),(1241,4685981958111746252841),(1242,123314603042287727034376258),(1243,508967237811044429),(1244,2147549189),(1245,495452590638030889),(1246,55530034888709),(1247,7584178224),(1248,463901001544704022),(1249,1153060606586691772),(1250,125355130912784),(1251,140754468438109),(1252,14026326024),(1253,123314344747334449559617602),(1254,47832917008403),(1255,4161200147),(1256,56631627382820),(1257,136353871233078),(1258,69825498669088),(1259,12818825270),(1260,633901773527669406605499433105),(1261,45633893752854),(1262,7674777876553801015436),(1263,13221855373),(1264,68726725271643),(1265,999917878962077719),(1266,125358017388709),(1267,122604070322238),(1268,3691249683),(1269,463924642386993193),(1270,463926291654434857),(1271,2576128490155799620174094440783916),(1272,140754603065566),(1273,3221561380),(1274,1765480327390117934),(1275,463926292795285545),(1276,572019281996062790),(1277,69822679752751),(1278,247725470047715335),(1279,1144034165945630846),(1280,130299712094288),(1281,1153061704957296800),(1282,138552894537852),(1283,7584178256),(1284,5839044627),(1285,563017029805285453),(1286,4686036006804967432272),(1287,563012082741321796),(1288,138553766846531),(1289,16912310332),(1290,572025879736918076),(1291,14765719573),(1292,1153024870512328767),(1293,8389484636),(1294,2535563672460170107721144490016828),(1295,563003834994483255),(1296,68725651243067),(1297,8389361723),(1298,508963389318750249),(1299,69827176046639),(1300,69825296998447),(1301,140204713017532),(1302,596758434119240263244606505128),(1303,140750106321072),(1304,307042983687519092713074475052),(1305,10846928735012546469897),(1306,77380624248099210146070544),(1307,9445881516150925017278),(1308,6912925715),(1309,33853833920188962826453008),(1310,486444287844851717),(1311,13221019656),(1312,118209714831414),(1313,2576143350271125651360332959236112),(1314,1153025970829394065),(1315,2029367050631890780169),(1316,9297974246605583335548),(1317,972895727079120967),(1318,14610325770565971460142),(1319,548905),(1320,1144011620587798544),(1321,12281241623),(1322,1153054008510218385),(1323,59380540940324),(1324,9335174030110768922792),(1325,56631426277455),(1326,119687567288490562035482690),(1327,59380540940356),(1328,2751774756),(1329,69826370846779),(1330,140754468831413),(1331,16980025508),(1332,999917878961037335),(1333,125358822293636),(1334,125358822563987),(1335,33539064520742),(1336,262470492037476332790708486148),(1337,56628540219439),(1338,68725987065888),(1339,122408425186410819356295234),(1340,119688342092277903713206338),(1341,53332622827552),(1342,132503634845858),(1343,12617949347),(1344,4501446951832817950743),(1345,463901001746030614),(1346,128106796458149),(1347,60480052543575),(1348,1080983771162443888),(1349,463918594066391081),(1350,67103352950434537419497510),(1351,9371914346387263750270),(1352,140754468872397),(1353,7674638264415596716172),(1354,108308808376356),(1355,906210194015744717419274641447),(1356,60480052568151),(1357,8389402641),(1358,53331616104480),(1359,2147663879),(1360,68726255534157),(1361,130307430326404),(1362,1135039063399170237),(1363,68726724984891),(1364,56630218186820),(1365,463924644199129120),(1366,2990405),(1367,463904850171019311),(1368,17614360195764928077450771906454241284),(1369,56631426162767),(1370,7248584771),(1371,14462814868921438027822),(1372,140754602655920),(1373,68725651431484),(1374,8389402718),(1375,6510329873),(1376,100616454529047),(1377,104465885880343),(1378,1139543212715417820),(1379,1153060609002873052),(1380,119859452272786),(1381,12147916861),(1382,62128917282833),(1383,1134998375629815862),(1384,62129319985231),(1385,47832446959624),(1386,1026920232118288516),(1387,172882219891445379294602827415091591757868),(1388,56631157776422),(1389,882775354341859349),(1390,1085495068914524333),(1391,572025879736918108),(1392,824251100920053800),(1393,815243901531111464),(1394,7010586989207562256392),(1395,97314363261036),(1396,7584096350),(1397,262471701406067351385574752260),(1398,855787295776981137),(1399,9371770240541748092968),(1400,8191210153272293900423),(1401,7583875089),(1402,563003285842878496),(1403,1157564758385213536),(1404,5839020087),(1405,69826572509251),(1406,136904768757976),(1407,14765719685),(1408,6510313552),(1409,6509994006),(1410,981897982156013608),(1411,563017031214538822),(1412,139104932823221),(1413,9445881516150320775343),(1414,47834259185671),(1415,12684009522),(1416,1153060607592144946),(1417,8302034753247350751377),(1418,436900846270726167),(1419,311992929976338370547801489474),(1420,76473450434700800018350225),(1421,8191327264457945694343),(1422,51682885484599),(1423,69825498636355),(1424,5839020054),(1425,9445881514501254799550),(1426,9445881516150522241214),(1427,9445746394416664928416),(1428,999917878962151559),(1429,548872),(1430,55529833930793),(1431,8892344075504718577824),(1432,16710942774),(1433,1153061708313141438),(1434,1153061708312993982),(1435,1139543212447015076),(1436,6308945987),(1437,47832917008437),(1438,47832447057928),(1439,9445818463007429755049),(1440,81001608947363808570089476),(1441,120411020026004),(1442,121506840191070),(1443,91818885718148),(1444,56630687973398),(1445,139103322210485),(1446,563000534513369133),(1447,391858251249369095),(1448,563012082607079460),(1449,62129185644621),(1450,47832447107091),(1451,563003835598651442),(1452,121504558719036),(1453,563012082607030308),(1454,100617059352726),(1455,130298906689572),(1456,53329065574417),(1457,62129789599789),(1458,13503584176538181550119),(1459,1153061705090981983),(1460,88255274414892394825711620),(1461,139103590326441),(1462,60480052510807),(1463,140750240579633),(1464,572025879535558743),(1465,59928753053766),(1466,262470492332655769768214151186),(1467,125906632220841),(1468,1342316552),(1469,1842020080779714564),(1470,68726725287996),(1471,563012082741321764),(1472,1013431976379072662),(1473,20771439051508284711458845205685714988),(1474,53332421533776),(1475,62127776063527),(1476,139103322169540),(1477,2515298598550835422096582739853378),(1478,1801492083522560018),(1479,2292162378722577750530310229311524),(1480,69826371084375),(1481,572017629976780822),(1482,2576128491667288936085707345477676),(1483,1013429776952729733),(1484,53332622811168),(1485,252559716987521837668862312452),(1486,262463237744553761983627837444),(1487,14905212431228647825414),(1488,56631425810439),(1489,8412679160296561352741),(1490,1319590975911280644),(1491,2028404386586195586886435954900998),(1492,136901412503606),(1493,16711139382),(1494,262460819745340580137078677510),(1495,62129789739056),(1496,16711139430),(1497,1008926177124515936),(1498,262470492037476332790507159556),(1499,495452587550883862),(1500,56628540153892),(1501,454892702778335252),(1502,1044931881915957381),(1503,8191327264457878585478),(1504,1153051809486839968),(1505,572024230469533775),(1506,69824827506767),(1507,68726724976693),(1508,119687567288493311217205314),(1509,55528894365737),(1510,55530706542662),(1511,572025878663061566),(1512,4685972946511357853718),(1513,1080924390957080656),(1514,117661570228361),(1515,1026920230775914596),(1516,1787965339640979465),(1517,314467903028444469007130992681),(1518,47832447131668),(1519,121503618965536),(1520,172883715272962920245334912622559960162348),(1521,100617394569268),(1522,98964502659124),(1523,118478493701241618152095750),(1524,30238717411347),(1525,123315119627687931564097602),(1526,69825297096763),(1527,125352782102582),(1528,9335079425378314715304),(1529,3689794720588882346055),(1530,1476534280),(1531,180241),(1532,4685914399718014181426),(1533,423386199232012307),(1534,7342691439533838475398),(1535,14610330271413866733609),(1536,391851654649405462),(1537,47833453936695),(1538,139103322169477),(1539,990882637663740002),(1540,51683154124870),(1541,55531914371117),(1542,2150190453584401461496005454520324),(1543,1319612968828518444),(1544,311994441502579288907440308268),(1545,279808000370424893023302664236),(1546,2089330846582459044890558647549956),(1547,486445391383273513),(1548,4612194981816908029993),(1549,69827377856572),(1550,495452589698629687),(1551,572019281995948087),(1552,4026966052),(1553,6509723656),(1554,572019281996062807),(1555,2150158270771006118244577354039340),(1556,69827377856609),(1557,860257356205662311),(1558,572019281593335895),(1559,55531914207237),(1560,17614319710183555543598510614759227398),(1561,572019281996030000),(1562,279807395833728110513388732462),(1563,7584096348),(1564,126457663250575),(1565,77379664891271398478495796),(1566,8389402704),(1567,8265132206217455468596),(1568,16912310364),(1569,68726725247027),(1570,1148541614803255456),(1571,1085491217402503330),(1572,307042076661112988413951754284),(1573,141304223744096),(1574,29140078370836),(1575,15089733919010300411908),(1576,139103321792674),(1577,1139533862033686580),(1578,1008896484806754356),(1579,2662693),(1580,140199812579380),(1581,1085497268072390852),(1582,140199812972596),(1583,6641287287030120374324),(1584,76473118411307575420452996),(1585,10773389486384832880644),(1586,17114095718),(1587,10939777126),(1588,906210194089666827543739220009),(1589,1148544913673461884),(1590,8892344054061624213664),(1591,104466222415921),(1592,981897982156111924),(1593,104465886920839),(1594,1148498178321973302),(1595,69827377356839),(1596,17614218290707897049534109230584750124),(1597,9445872501801488810144),(1598,981897982156128310),(1599,5132006769845051414129811208454160),(1600,1135026966690889852),(1601,1035947774888738918),(1602,1085491217536721056),(1603,141304357847136),(1604,18777495598732707489532599266479063046),(1605,1148522921024987298),(1606,17114095670),(1607,10847144917140509089798),(1608,88859848212345678522023959),(1609,1040457421158785193),(1610,6494042131851214160008),(1611,1153061707239112815),(1612,140199007273000),(1613,2147647505),(1614,100066363441206),(1615,1008905832266432608),(1616,12148039804),(1617,1139534413065167010),(1618,1117016417612955768),(1619,55313042229327396019560530),(1620,1008906931979452512),(1621,572024230469156911),(1622,72846525433434467273851046),(1623,76473450434700800018735264),(1624,572019282331172911),(1625,12282257510),(1626,9298172423682428731504),(1627,10884056434532395089986),(1628,88255274419400942389723140),(1629,103364830945329),(1630,1116993323036344440),(1631,9150598490336890331256),(1632,47832447057940),(1633,508967235126427693),(1634,9335137992517053178016),(1635,59928551669828),(1636,1139543212245655772),(1637,1139543212245196964),(1638,1121528813467664553),(1639,572024230469533743),(1640,172883715414937304336672659187074489982982),(1641,1139547611097399465),(1642,508967238280519717),(1643,572013783364001814),(1644,508963389318815791),(1645,1026919682631049351),(1646,172884213794315999365151217887529065201710),(1647,2292164849161604518157858751168516),(1648,74962182511230070920511590),(1649,1476558855),(1650,5838635015),(1651,1044962114592628775),(1652,262470492369526738817313333252),(1653,2150158273491163044394182490865668),(1654,1135007721545826428),(1655,60480052453398),(1656,572019281995948054),(1657,38085775481295445602770983),(1658,2555846079644826301157929310846998),(1659,77380144799410672119685280),(1660,127555161366691),(1661,1153058409174204585),(1662,140750105337889),(1663,17614360195764928077432756408097587204),(1664,74962256302726459201757351),(1665,262473513614020486333089488900),(1666,9482766000939929952343),(1667,136351723798648),(1668,9150409285268954406999),(1669,9445579743086362591394),(1670,53331011706888),(1671,60480052453383),(1672,1148540514217672758),(1673,127558718357541),(1674,1148557008569884834),(1675,9445579739237803376800),(1676,262463237818372264576912883718),(1677,9335079425928003362948),(1678,9445872508948784218274),(1679,9335092958717185171618),(1680,819743649310629911),(1681,1153024870511534113),(1682,9335079422628729749600),(1683,433311052719343346734935998470),(1684,77380587593332631719747760),(1685,8892407130847169839230),(1686,1085497268072390820),(1687,22542136033287),(1688,270245118056177705),(1689,238718270792957957),(1690,77379554490089513927573649),(1691,15503483006),(1692,21103725760611526509206193100902744108),(1693,1139532215585407016),(1694,6509895700),(1695,9445872499602599182369),(1696,1139547607002775604),(1697,7896030714644983963688),(1698,633901771424470350825697640468),(1699,136354944974902),(1700,127005673635892),(1701,69822218347733882086096916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743046,get4 s2743046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x349e15a8d271325 0x2d843f086d1126a 0x1c9c3a086f50ece 0xc226a5cd4b0006) (w 0x4ec6a54d4d84a2 0x350c43387389a97 0x352c205861511ea 0x350c47a87269a87)) (q (w 0x352e03d81069a87 0x25e26a1c13b1a85 0x26409a4d4f82ba 0x7c42c14d5188fe) (w 0xc6934d5383f6 0x185c2f287670dea 0x1d843f084531aab 0x350c2df87270e82))) (q (q (w 0x2ef410481829a87 0x151c41241838386 0x35661e7857c9aaf 0x12d4277858b0455) (w 0x19c22d832f038a 0x16ac0838809082e 0x131c1c18b948457 0x9e44618cab0992)) (q (w 0xa0413685a50b52 0xf3c1c342798506 0x10c26adc51d063e 0x3562218c46707e2) (w 0x35765c883630a3a 0x357e15b82bd0cb5 0x357c14181650e89 0x2dec3178d5d0aa2)))) (q (q (q (w 0x21226b0c0e501c2 0x59e0b389430646 0x18c41f9826f017d 0x46c6ad843106c6) (w 0x3572424c1230242 0x59431887450aa2 0x356e13f828304de 0xfc45a9cb530d0d)) (q (w 0xcb26b1c4150f2a 0x21246ad4d658712 0x414083806b1093 0x13dc3b587670006) (w 0x16dc3b884f50ec6 0x16dc3b883b11ac2 0x13dc3b587670006 0x4126adc4f50ec6))) (q (q (w 0x16dc3b84d678276 0x1d8c0b38d5a9ad3 0x21243b14d5b89ea 0x16dc3b887670006) (w 0x55c11548498ed6 0xb1c13f82830142 0x41409b8617056a 0x98442488c11a2e)) (q (w 0xec403b80710da2 0x1dc430b8d5b00d6 0x41c37a84530b6e 0x8ae3b58105026e) (w 0xfa422d8d570b39 0x8ac36882631632 0x414083813700ee 0x16dc3b886171ab6))))) (q (q (q (q (w 0x59c6b0422b88a6 0x1dac3b380030ec6 0x4d416d89e69093 0x84c04b85a504da) (w 0x179415a899304fe 0x9b40b1865293cf 0x9fc14182130c4e 0x279c15a89930cd2)) (q (w 0x4e464d41638bca 0x20440b186d113cf 0xc1d888491182 0x1dc430b8d5b0ece) (w 0x37437a84530b6e 0x394070848d1a42 0x31fa0b1c76b0456 0x1bbc63e847513ce))) (q (q (w 0x58c2ba8263198a 0x1234229822b1a42 0x4ec3b041639ab6 0x2e6447f422b82c6) (w 0x118c115810b0936 0x1d9c0b187611ad2 0x350c2df80030e82 0x8ae136827e82c7)) (q (w 0xa7c4e68cd115a5 0xa440018c03066e 0x300a377c0e7100a 0x39c5c9854705f2) (w 0x13dc0d7c0e7035e 0x183a17cc6ef0ea6 0x1ac0388b9b0236 0x2b4c082885d0436)))) (q (q (q (w 0xc1358b3b053a 0x3e2377c0e70522 0x24409a800f001a 0x1a8405483e5100e) (w 0x17941678993012e 0x1a8630b82610de2 0x137c0d686ef05f1 0x1a8622986a085f3)) (q (w 0x1054424c3f31735 0x1a843a48c5f1142 0x1b3c17c82d505b2 0x1ac0388077026e) (w 0x102c569810500ce 0x1bbc07382910006 0x352426f8163035a 0x6b40b184df0dde))) (q (q (w 0x1a86673882485f3 0x1bba460c8971142 0x39c1358221148e 0x279c5ee872493cf) (w 0x58c26f82f915a6 0x105416c884882c7 0xa440018b1d1142 0x39c46042f981ce)) (q (w 0x14420c484988c6 0x279e075829d1183 0x16240e28bd509dd 0x13dc25a8caf0b22) (w 0x71466d8346838b 0x13dc25a8cad195e 0xd1e0af8778838b 0xddc00c801d0631)))))) (q (q (q (q (q (w 0x164619583270b13 0xd641ab831f19d5 0x2cac07e8b208ef3 0x1e541d48a4c948f) (w 0x2f9a3cac419104a 0x3440b14a4d8c4e 0x2c761bd83549633 0x1d02595c0e51a5d)) (q (w 0x1fe25eacb190b7e 0x1e5441284150446 0xbe402888968f2b 0x2f9e23180e71142) (w 0x39c45088c105f1 0x23063788c5085f3 0x2f9c01580231349 0x23043a481ad09be))) (q (q (w 0x33240e248c18ea6 0xb3c16380a1158a 0xbe422d81450bca 0x18540d684df0816) (w 0x21243a480cf08a6 0x1b3a050c8c109ee 0x4244c689ad0272 0x179403d82cf058e)) (q (w 0x1c94378861708a6 0x230609d88e0838b 0x7143a44be781ce 0x2c64050872517ce) (w 0x2860b18bd501ce 0x29c20b1c13b10d1 0x2846a441c58742 0x115c63840a19632)))) (q (q (q (w 0xd40554bd5889e 0xfc420a40ab8076 0x1b82656c46718ff 0xf3c2c185810a4a) (w 0x2fea370c68717fe 0x275452e4bfb87e6 0x218252ecb990936 0x61c4374bff823a)) (q (w 0x2ffc52e4cc585b2 0x118c3ca80eb0c52 0x334606680d504d6 0x27f266dcd550e4d) (w 0x10c437049fd81d6 0x1cac063899c99cf 0x1974332414f829e 0x33406a862e8ccb))) (q (q (w 0x345e2988d2c99d7 0x357a697c32d1065 0x9ac4304ceb99d6 0xc3411689929a87) (w 0xaf40ec4d498616 0x355e64b891a9aab 0x23bc6adc5bb0ed5 0x39c5814d618276)) (q (w 0x205441c85fc9ad7 0x2a445828d3b090a 0x15c241cc2ef0ac6 0x2a4440a8963089e) (w 0x25542dd8d109adb 0x16ec63e4d119326 0x2a446888815089e 0x35ac64682ef0ac6))))) (q (q (q (q (w 0x4ec06888f49adf 0x14c42788a2c9ae3 0x35ce2d38412945b 0x23bc3b888a51099) (w 0x264c40880d10276 0xc12452c723059e 0x229409d88ef13ae 0x39468c4d7584c6)) (q (w 0x35de068810501a2 0x2d844eb8a550dd1 0x2d8609d80d111de 0x320a6bcc13b1981) (w 0x255422d84851002 0xbbc2b189931a22 0x57c52b8c829af7 0x28ac6b6844f0a32))) (q (q (w 0x158c5488d7b102a 0x34426bdc83905de 0xad40a74d119ad6 0x113c18988150e12) (w 0x2a446bd86ed06ee 0x31f2189c2ef0ac6 0x20542dd844f1ad6 0xbbc2b18a911a22)) (q (w 0x17f42c28cf89a23 0xddc22784850bc2 0x158c18982631a22 0x35da189c2ef1522) (w 0xad44c982130276 0x16163cb87e30e46 0x25825e6c3cd1799 0xb5415849618b4e)))) (q (q (q (w 0x7b424289549a23 0xb3c16386f118e2 0x35f61778563059a 0x10bc41c89f718e9) (w 0x31c41bb801d0026 0x35b422780191906 0x16dc2b18d7d102a 0x26a2548c2ef1522)) (q (w 0x2eda6b6c2cd097e 0x2ddc39c818d01ce 0x35b43e1821103da 0x16dc2a3856b0f9e) (w 0x16ec245876b0bfa 0x207422784571512 0xbbc54887530e32 0x35b60b782868423))) (q (q (w 0x34721ffc3ff09b5 0x1cfa68ec2cd04c6 0x1d643918d1d17ce 0x258c0bf4d7d8422) (w 0x1dc3724925924a 0x28bc45c89249aff 0x24961668d1d14ce 0x1b6a551caa3080d)) (q (w 0x36c2034d8187b2 0x164400e80131b07 0x6144c54d858a76 0x36260688bba9b0f) (w 0x3446a24d8b8f7a 0x35ac6b886ed0e4e 0x2ef468d85e29a8b 0x13520c1c1830386))))))) (q (q (q (q (q (q (w 0x346e298870307f2 0x742686c0771a19 0xa220e8c2cd1242 0xb340e885e507f6) (w 0x363616689a89243 0x1cbc3d68c170f5d 0x1f8468c4c178e92 0x21040a74d8f81a2)) (q (w 0x8844fe8cea9b23 0x1d12675c26b198a 0x84c0b28ce599ca 0x179415a89930506) (w 0x1bb439480d102ce 0x114c0a74d938e6a 0x363a0a7c4531082 0xad44c988418426))) (q (q (w 0x363e3bd87090f7e 0x365609b80d10215 0x1e3454c862b111d 0x1d2c39285050e9a) (w 0xc2c09b8d768a0b 0x1cbc3d887771022 0x29f416782b50e92 0x1c144c98213058e)) (q (w 0xb345f8462b92c6 0x1b644088a5497e3 0x258a6cbc7050272 0x4dc4684d99859a) (w 0x366e4c985e491a3 0x4122b1c2ef0ac5 0x348e0738b3b1a46 0x367622784571765)))) (q (q (q (w 0xbb45914d9f958e 0x5940b38ce49b43 0x2c3c18441658506 0x2b1406d8aa299cb) (w 0x2a8e008801b08a6 0x34ba562c15314cd 0x2e72697c45315fe 0x2d543d18cd904e2)) (q (w 0x12ec52b8161053a 0x26746444161831a 0x24f45aa80c70a96 0x9ac0c689fd10ba) (w 0x16ec3b0499d866a 0x1ec43bb899d173b 0x205415a85b70f5e 0x178429d8bb3084a))) (q (q (w 0x1eec2ea8d9d187e 0x151c59a499d8e5e 0x6340738bb7187f 0x1d8439785b70f5e) (w 0x34543da899d0b76 0x246a4cec7bb0e0a 0x57c5f74c8996ce 0x34442e82831932)) (q (w 0x114c41682b50bd6 0x2f9407381609b47 0x16dc3a68a5702b6 0x1d0c392874b0ea6) (w 0x14642f58da30e9e 0x586229881d0c02 0x368e39c83470f85 0x326406887e119b5))))) (q (q (q (q (w 0x114c41682b5010a 0x63446e4cdb8b76 0x16dc3a6878d1b4b 0x17ac66d872517ca) (w 0x237266dc453103a 0x36a60c68da7866a 0x1d4a6d5cd910f85 0x2d2c15a89931082)) (q (w 0x1e2c39c84530bca 0x17826d6c7190fae 0x21043ac4daf8a76 0x17945a582b51326) (w 0x1c8c3cb87e308a6 0x36862b58da09083 0x2172420c8410e7d 0x2143a94db191f2))) (q (q (w 0x2b441f88bb49b67 0xb45dacb491472 0x12ec52b87a3098a 0x1d2c13a85b70e9a) (w 0x39c0018db3010a 0x14642f585d50522 0xde440e882d056a 0x9d630084530f02)) (q (w 0x5923c0cca30ed5 0x2fbc55a8a990a1e 0x84c651876501a2 0x14642f585b71326) (w 0x114c41682b50c02 0x3234651874104ea 0x9d6229881d04ea 0xb8c3a6878d1aad)))) (q (q (q (w 0x39c04286f10b6e 0x24fa55ac81d0efa 0x1d942fe827f0a8e 0x2f942db82e301a2) (w 0x1df42f58ab5191a 0x361423985bb103a 0x20b440e82b504ea 0x1d62300c4530c02)) (q (w 0x328c3b8477d907e 0x1bc40428c8c927f 0x20746d082b51326 0x348a416c453105a) (w 0xb5464b4ab581a2 0x2fbe0738c031236 0x42a64bc0c101b5 0x166a6abc0d11a7e))) (q (q (w 0x16444194da18ae6 0xc7c6058a309067 0x57c443886114ae 0xf745934a318976) (w 0x36ce29c859a964f 0x60e27f82630305 0x2f6a6dac45b0831 0x24ee0c683351276)) (q (w 0x2f6e0738db517dd 0x20e25f7c2511325 0x1c346bd4db58dda 0x296c4a04db78b6e) (w 0x2a644c587f3043e 0x2e4136802b0c52 0xad443082830b56 0x221c26385191456)))))) (q (q (q (q (q (w 0x2cb425d815f0fb2 0x1c246bd40b98bd6 0x16dc6da8db70172 0x2d9a4a0c5750422) (w 0xa5c3fc4a2b85aa 0x23f456c87fb0fe6 0x21cc397840b0e7e 0x1f54668889090e7)) (q (w 0x15d457c87330f96 0xf341e3836296cf 0x46408f8431092e 0xa4318862914ba) (w 0x2fec57c885d04fa 0x2d9a4f3c26b13ce 0x1eba5b3c2770142 0x21cc5b38cd18142))) (q (q (w 0x154c518487384ee 0x1fcc54c85ab07e2 0x2c541e6865896cf 0x32441f885530c96) (w 0xcd43fd87f31532 0x1ca439a873f11fa 0x2d826bdc4bb0816 0x118c5b34b618b0a)) (q (w 0x2cb42ba85d516c2 0x2843994b2d9af6 0x2cb659682771ae2 0x119c1b18c4f1461) (w 0x1f645b383830646 0xe7c3d78c17110e 0x36446ce87bb0142 0x2cb43bb87b10e5e)))) (q (q (q (w 0x25042ba85d510e6 0xaf4004487384ee 0x2fec4f38ceb17da 0x1dec3df826b198a) (w 0x25fc3fc400988c6 0x1fec3f9818501ba 0x1d8c3bdc46315b2 0x2843de40098012)) (q (w 0x1eb439887c90012 0x2613b894110e6 0x35f2439c21f106d 0x24943b8497f8aea) (w 0x25fe391875912fe 0x4224f3cb4518f5 0xbac1854a318276 0x76c129802e95b3))) (q (q (w 0x2afc13386ce965b 0x31ea5a2c0a10a0a 0x20fa5b3c499026e 0x118c2e18b4513ce) (w 0x25064a0800912fe 0x157c1f082671b65 0x4246ce86d91b2e 0x1ec073883f17ee)) (q (w 0xb3439789f70f5e 0x157e4a080090e92 0x25fe063813711e9 0x157c3b08c9f12e2) (w 0x2504382872f0e92 0x12722afc0090baa 0x25061e68445888a 0x2f5a5a2cbe70e61))))) (q (q (q (q (w 0x17545a28c3b12fe 0x157c3d6874b0e62 0x1cfa004c5750012 0xba2afc6ed1072) (w 0x2e43d748398132 0x2d1621d88c692ff 0x157c5ebc463158e 0x28b4189455f8012)) (q (w 0xc4e5b085310bc6 0x36641898a910eb1 0x2bc105802e8627 0x157c5eb8312945b) (w 0x366431543138012 0x3262004c3130012 0xad439f87251b62 0xc4e10685410726))) (q (q (w 0x36442dd8db10ec5 0x18ae1e9857c8abf 0xad41a3855f0f91 0x8342a083930a32) (w 0x16ec4fb87408abf 0x1d2c3ac85b70e9a 0x2a4a189c3130abe 0x4f4366855f935a)) (q (w 0x4dc37682c71326 0x4f42af86ce9523 0x157e37882c71326 0x26b404b8141015d) (w 0xad44338da29527 0x2a4c3674b6188c6 0x1bc444f82c71326 0xe3428c8b610ea6)))) (q (q (q (w 0x118c10685410736 0xd1c6c743138626 0x4dc548855f056a 0x15041c6839b0626) (w 0x1d4a106c519041a 0x8342f0431390ce 0x2cd2106c009059a 0xba2afc2ed0ad6)) (q (w 0x1b34017c9ad0136 0x125c09b813d078a 0x264c2af88fd0932 0x1bb469d82c7059e) (w 0x26e22b843b0816 0x27fc05c85b71905 0x17f205cc57118e2 0xb3c4c982e30ad6))) (q (q (w 0x1bc46a186f485c7 0xad42dd82e30e12 0x9b41098b8e8abf 0x57c43089930b52) (w 0x1c8c3cb87590fd6 0xad405c855f0f92 0x116c231846108ba 0x157e245855e8ad7)) (q (w 0x157c2c2c5850eb1 0x169431940b98172 0x2a246388861068e 0x3ec404455f8ae2) (w 0x18ce0af88610506 0xb3c163802f1325 0xf6436786f1005f 0x3602404c3c50ea6)))))))) (q (q (q (q (q (q (q (w 0x18cc38487c3005e 0xf1405c855f1012 0x15ac24c8497026e 0x115c04d82cd056a) (w 0x24106843b089e 0x2e609b8a02805f 0xf64366814113b9 0x83c05c849d078a)) (q (w 0x10ec69d85410406 0x1ce42f18815072e 0x1cfc28a85e4841b 0x2f02106c739041a) (w 0x178c2a0851585de 0x80c55c455f826e 0x1ba22b5c5e30a82 0x1fac1ec8633926a))) (q (q (w 0x22422b5c56b0e46 0x27644eb826b17fe 0x1f243ac813d0dd2 0x15ac24e81370abe) (w 0x8342f284570876 0x82434a828c8abf 0x15ae22b85e30a82 0x15042b581370a29)) (q (w 0x17942af84570bc6 0x33c3144515841a 0x2f244e687831af2 0x27641e882d513ae) (w 0x4ec374849d0282 0x1f8c3cb87eb159a 0x157c4f3843b0a2a 0x179228ac20d0bca)))) (q (q (q (w 0x2b5c3a9455f805e 0x131c262815f06f6 0xf4456b456b8ff2 0x15040f7856b0f86) (w 0x1fe42d085e30a32 0x7d458f85f910a6 0x126424b8cfd08c6 0x10ec22b8b6708c6)) (q (w 0x1454231820d0abe 0x2e9a017c009005e 0x151c13e80cd19aa 0x17f4135885d0f46) (w 0x1464433845b1932 0x1c94399809b0bc2 0x1cfc1668d150b6e 0x12fc39486ed0e72))) (q (q (w 0x35843a9409b856a 0x83600487eb059a 0x27c228ac1411459 0x24a2afc57d0a8e) (w 0x19044da808703ae 0x188c00586310c6a 0x27f406a80cd02b2 0xf44135885d04fa)) (q (w 0x26b428a409387b2 0xb1c2fe856f0a2b 0x275c6b486f50da2 0xf1424783d90126) (w 0xc22e82b50abe 0x2eda247c45b0b76 0x17f42a3893d0822 0x317c5f28d15031a))))) (q (q (q (q (w 0xb3422d848f0de2 0x123e2f085190a76 0x219c24782cd0b09 0x24017809b041a) (w 0xad457c8092891f 0x24e24c845d093a 0x16ec37a82e318f9 0x1bc41718c708abf)) (q (w 0x116c2af8093059a 0x26428a40938932 0x1c8c4ff86e9058e 0x12741e283d90126) (w 0x123c21d844f08ae 0xbc004809b041a 0x26e22d87cc8127 0xc22049c13b0125))) (q (q (w 0x17f40a0854715ce 0x12641ec845b0d9a 0x30fc2bf420d893a 0x34ec10680b90472) (w 0x178c40a85190876 0x1bb439c873f1a2a 0x836477876a8173 0x17f42a38b6f0afd)) (q (w 0x126422d82e385de 0x2702106c5bb041a 0xbcc13587cf01ba 0x16ec3b585b70916) (w 0x122e09b87191512 0x1464171843b0135 0x122c04dc5e50bc6 0x146400480b9041a)))) (q (q (q (w 0xbc2f1853b0a7a 0x24c2f2844f0876 0xbe049809b0422 0x26e3f58bdf0bc9) (w 0x26c391813d0c65 0xbe0048093005e 0x4f4366824f15b1 0x1ce44c98869026e)) (q (w 0x84c6bb40938dda 0xad40fa87191326 0xb6a04dc463163e 0x2e642b892b0556) (w 0xc4c23188670135 0x4ec166809308c6 0x329a049c009005e 0x1fca04dc92b0b46))) (q (q (w 0x1b8a106c92b0b46 0x271c24c421187aa 0xbe017809308c6 0x2862049c51909a9) (w 0x63432442e38472 0xbe09d802e8627 0x2eda245ca7f0de1 0x25fc3a4448f831a)) (q (w 0x1eb439782cd0b6e 0xbc3dd899d005e 0x16fc3d745158012 0x1d845ca892b0abf) (w 0x1694135826d0a3e 0x1cac43083470706 0x15ae10987b10eee 0x16164c185190bc1)))))) (q (q (q (q (q (w 0x2044319c1410615 0x190611c82430db2 0xb3405087af0b0a 0x1ed428a82cf0e0a) (w 0x1616017872f0012 0x33406a818f0c61 0x1c440ac8c4d036a 0x2e442c0837f06c6)) (q (w 0x19043c1c5491306 0x36741cf80a10f5e 0x264c3a4856b0b0a 0x1ddc2ea82cf059a) (w 0x1ed439787050f62 0x145415a8009005e 0x1eb406886fc8a2b 0x24397899d0a32))) (q (q (w 0x15ae01785150bc6 0x242a0820918a5 0x14542f285e3072e 0x242b5899d005e) (w 0x14542f24397805e 0xac4d58cd08ad7 0xa0c28f826d04de 0x1ddc1a388610e56)) (q (w 0x57c43c82770f62 0x6245c88b8e8b0b 0xadc66885490976 0xe7c3bb88790b0a) (w 0x34e22c2c15f04ee 0x218428e857904da 0xd1e120823b068e 0x19a406882db04f1)))) (q (q (q (w 0xd1c67582b70ca6 0x57c2c2823b0482 0x9e61cf87b10eee 0x4dc0a0890d0211) (w 0x15041048c54868f 0x16165e8814a8a83 0x15042f14641830a 0x115c6ce82790baa)) (q (w 0x1ed439787ad0ad6 0xbc1cb85150012 0x1d841738a4484f3 0x8e412186d91516) (w 0xe7c05087af0f06 0x175413b856b1b3a 0x1ed439787b10eee 0xe5c28a8009005e))) (q (q (w 0x15242474541897e 0x15ae0638bdc891f 0x13bc267c4cf051a 0x228420c8185065e) (w 0x133c0d746fd81ce 0x15fc2a386fd0be6 0x39c24787af0a32 0x2b0c08244cf8bc6)) (q (w 0x31c69f81b505e2 0x315464f815702f2 0x1c142ea84cf0ec2 0xffc2f444cf8e92) (w 0xc24408853d02f2 0xffe38280e7068e 0x1d8462a81791a15 0x1d24267823907fe))))) (q (q (q (q (w 0x1c142ea82790a82 0x145400487b50e5e 0x2baa004c02f072e 0x1112017c8ff1372) (w 0x1bac017427987a2 0x4ec4ea8b990936 0x1854004402f88c6 0x18e21ffc48d072f)) (q (w 0x1bc5bd402f805e 0xbe3eb802e888b 0x18c2037c06f1371 0x41408480c900d2) (w 0x133e1b1806f16f6 0x1e5c3f1813b04f2 0x14562ea86390c06 0x1506231846108ba))) (q (q (w 0x2cb2375c1f50fc5 0xfcc20b46fd812e 0x215c10d80b88f07 0x23f443340b98c92) (w 0x185439c840b0c06 0x155a3e6c48d0012 0x14523fcc5f50446 0x133a28ac499087e)) (q (w 0x10fc1e5851503ea 0x2ce424c849b005e 0x241ff85410baa 0x18e2017c7cd091a) (w 0xbc5cc846304f2 0xbe24680090baa 0xc7428c815709b5 0x1e44b785830376)))) (q (q (q (w 0x188c33a40798486 0xbe09d802e87ff 0x106228ac6150e71 0x1fcc19a85a71922) (w 0x1f3621f84988a83 0x10ec2ce85611b35 0x185424d8499078a 0x218609b830a9013)) (q (w 0x21e600f82610381 0x126c24c843f1369 0x224606a8166887f 0xfc432682470d0d) (w 0x7d43f985410b46 0x24361988d62913f 0x1e124b7c615167d 0x11c31440e981d2))) (q (q (w 0x355442e80cd0ef2 0x3a414e829b0436 0x118423189411792 0x1de6448826b08ba) (w 0x1f2a3c2cd2b0b39 0x2f4a4bfc50f1532 0x2ada4cec50d0a1e 0x2a644c58659043e)) (q (w 0x180c4f8497f92fe 0xd4c0138324936b 0x2d9414e49c186ae 0x2e2c4e08411066a) (w 0x2f2432c86770d6a 0xf4c22e846108c6 0x27662ff8d6e938f 0xe044e086771791))))))) (q (q (q (q (q (q (w 0x1e0a4eec49d06a6 0xc7c5e4862901d2 0xcd43d183530646 0x18e46b78d608f07) (w 0x271a4f3c5eb0baa 0xa4400187791282 0x15d41e9899d04d6 0x1de64f385d510ce)) (q (w 0x1de24e3c33517b5 0x32c31847798276 0xd3c20c49f181a6 0x26643a74a038936) (w 0x25045e48a029433 0x324522c6291407 0x236c50c8a7f8046 0xc0828109018e))) (q (q (w 0x1de409d80e70522 0xc3c189dc8ef3 0x34723c1c3350522 0xfc40e249dd8c2a) (w 0x106420a849b1732 0x1f8c53f41c58dd6 0x236c01181c508c6 0xc07381050212)) (q (w 0x35d20e2c7790522 0xbc2ea87798c72 0x71609d81c49433 0x29fe2d3840d09cd) (w 0x71462c886713cd 0x175444f877893cf 0x2ce40e2802f035a 0x1faa3bcc9e71732)))) (q (q (q (w 0xbc0d68779113e 0x2ce44f38b99038a 0x19a45c886588ef3 0xc0a05cc0b90a92) (w 0x1ba41308141114a 0xf2c1ec80b913ae 0x1bac24d8b990ef2 0x279c0e2802f1672)) (q (w 0x6b45cc889e8173 0x1d643a181c5005e 0x1d9205cc9e70172 0xf660e283cb8b76) (w 0xb9442688ff1139 0x1dfc3e586151b36 0x7143b2802f0e1a 0x126421d849b1732))) (q (q (w 0x2e405083d90faa 0x1de643387ce8dd7 0x2e605080b90dd6 0x3242375c1951265) (w 0x10445bd80250df2 0x193406881050216 0x11742308bc906c6 0x16ec3b346f984f2)) (q (w 0x227445586f8913b 0x27646ad89b50a8e 0x116c0e2802f035a 0x227e50c87ea913b) (w 0x118c3cb87e30df1 0x6b45f2889d113e 0x2e423181c5005e 0x29fc3ad84ea8df3))))) (q (q (q (q (w 0x1be41ec87d4913b 0x2e605080b908c6 0xf662dd842f0ed5 0xbc37a89dd0ed5) (w 0x209a217c0b9038a 0x328416688b30c2a 0x1be601780b90baa 0x1f0c25d8b5f0bcd)) (q (w 0xb34533883502ae 0xbc24c843b0df2 0x10be43380b9085e 0x180c1668b6b1351) (w 0x1aca1ecc3d90aea 0x1f744cc884501ae 0x3ca1ecc3d90ee2 0x118c1ec40ef81de))) (q (q (w 0x2e40e2802f085e 0x9401384ca81e7 0x98c27b880887b3 0x10bc1e9876a885f) (w 0x1d9437a802f0936 0x1d92217c0f3038a 0x10bc23180f31ad2 0x211436141c5838a)) (q (w 0x3cc3ee899901ae 0x7142df802f0172 0x164426a402f8276 0x165c36583b70173) (w 0x14c4131861512de 0x7162298cc881e7 0x1cc2217c3351145 0x114c3928ac71b26)))) (q (q (q (w 0x29f428244cb8c26 0x53c6c745058de2 0x179430982c70a0a 0x132c30984530b86) (w 0x132e1cb81c5072e 0x114c30982d117e1 0x16a168c3970996 0x114c26582d1059a)) (q (w 0x2b0c276405b872e 0x1d84168c2e71236 0xcd439787491276 0xbc0048c4b0a92) (w 0x1b1409b8af0872f 0x36406b88f51952 0x1d8464f82e7018e 0x152422d8397127a))) (q (q (w 0x242ea8c4b041a 0x1ed401783350e5e 0xe5e02d802f0f5e 0x3262265c45b0419) (w 0x1782282c61717b6 0x51425a83c51402 0x1cfc106854908b6 0x1ce419a86170a0a)) (q (w 0xe5c229805b0e66 0x179e6d587528a0b 0x180e3ac814f0f91 0x309422d89c50969) (w 0x179c1eb8603041a 0xcd40b0888f078a 0x36443de416188a6 0x114c02d81610e9a)))))) (q (q (q (q (q (w 0x31820b0c505072e 0x14440c783630042 0xdec1d88a8709da 0x10bc51c888f063a) (w 0x15245c88a4f066a 0x8666d88411b5a 0x320a0c7c0d117b9 0x114c23f84751b5e)) (q (w 0x84c0688d188bcf 0xcdc2f282b51326 0x1dfc25a83c5111e 0x179c0a2870d0f96) (w 0x584010874d08a6 0xe5c2e1805b0a0e 0x861cb86170a0a 0xe5c02dc4531695))) (q (q (w 0x50c25a40218042 0x1d840358d5682c3 0xadc15e8d23175a 0x6b40688165056a) (w 0x27720b2c7b10eee 0x87c0b243978e0a 0x1d2425d8a871316 0x843d68263072e)) (q (w 0x2ad20b2c02f0c2a 0x24fa1cbc26b161e 0x2a8c62845058e46 0x1e345ed45e784ee) (w 0x1be656286f08c07 0x179e01085e718a2 0x592404cca30e81 0x2f6c3b041658bce)))) (q (q (q (w 0x27e462587bb0b76 0xbc3d687b5066a 0x185c2298b108bcf 0x30943b5484184d6) (w 0x1c8a44fc93f1946 0x227a452c719184a 0x1d4a44fc8a51082 0x114c3be48a5984a)) (q (w 0x2d2c452477d8c2e 0x9d4229889f0efa 0x1d8a3bec5e70c2e 0x152419a8d25183a) (w 0x9d43be87c30f92 0x9d601785e70c2e 0x17ac0688d5510b9 0x179e59d802f0f62))) (q (q (w 0x5960b282750041 0x260a13ac9db1691 0x1c44de477d83e2 0x39419e8418913f) (w 0xcd451c8c14867b 0x22ae57d878a914b 0x13b2300c82d0c01 0x13b2416c91b052e)) (q (w 0xd046cf48b394a6 0x14c430a826312de 0x10345fc434189f6 0x1524416882509c6) (w 0xa740c885e70f76 0xbc0738b3b04d6 0x23fe2dd87ba8bcf 0x22cc5a4493b805e))))) (q (q (q (q (w 0x152404d8a7f066a 0x1ed42f387611276 0x315204dc02f0682 0x175404d874902ea) (w 0x9ac588409b805e 0x312c0e286008683 0x312c1a08505005e 0xd0604d8453005e)) (q (w 0x14163fd85f31235 0x179e19a80e71676 0xd5a3c0c7190f01 0x196431383cf00e2) (w 0x17dc10d81950c96 0x2a1c27685a10a22 0x15241d88d0f1722 0xd0445585e70f02))) (q (q (w 0x7140d683351472 0x2d2c3ac41958136 0x312c0e284530c02 0x5940ca809b005e) (w 0x141460141c58042 0x2d2c404434181ce 0x114c19a83410df2 0x5940e281950136)) (q (w 0x1c41aa409b8042 0x2c5c34c86270642 0xfc428783ad08da 0x2324001891b0832) (w 0xcd414880e70f46 0x34437741659472 0x1d920e2c1ad032b 0x71638681c51946)))) (q (q (q (w 0x840e28b4b0e99 0x26c01787af08a6 0x26e50b8bdc8043 0x3e20e2c5bf0ec1) (w 0x26431481350086 0x116c23386d90dc2 0x2fdc16a82d71b3a 0x33c06483471ac6)) (q (w 0x2f7407381af0136 0x29b41d881c50522 0x170c20585090846 0x1cbc3da87b10eee) (w 0x312c30a80210142 0x2601787ad0012 0x233a04dcd6d1021 0x2fdc36c434784c2))) (q (q (w 0x1d84073809b068e 0x2405085bf059a 0x2601787050042 0x8204dc90d0831) (w 0x179e02d85058142 0x235431740098012 0x277c0574601920e 0x175464f4781880e)) (q (w 0x712282c02f0a0a 0x8428280c717ba 0x282282c02f0e5e 0x1c1400480211a3e) (w 0x262f38505005e 0x1f443f38d050419 0x184430a85d51046 0xbe6b5872e8043))))))))) (q (q (q (q (q (q (q (q (w 0xbc1358da91b15 0x1d346d48724805f 0x3514397402f805e 0x832282c0090042) (w 0x846a245e788c6 0x1ec6ab48098012 0x2401088090ec2 0x1d02282c02f0a0a)) (q (w 0x14143aa88098b6a 0x197a017c009005e 0xf341ab45058c5a 0x2dec3e683629167) (w 0x1cea3e6c10b019e 0x243600488d5899a 0x184c004814f0f89 0x2436017890d099a))) (q (q (w 0x1db42dd8c250fdd 0x1f143f380091b52 0x2446a84cd0012 0x1f4246ac02f121a) (w 0xbc00488d5099a 0x2354266875491ab 0x422017c009005e 0x126c1e383cd0f9a)) (q (w 0x369409d876d1a12 0x1e3c3ed873b00f6 0x248419a80090f6e 0x860048021005e) (w 0x2cc43e6c13b1679 0x243e8807b0f5e 0xbc02d80210e66 0x1e52017c0a10043)))) (q (q (q (w 0x1ec09d80e71372 0x1fbc23189250eda 0x1c6c3c784df0b6e 0xbc00485750e76) (w 0x4ec24d47958042 0x2457487e691ab 0x16dc3f7490d88c6 0x1edc0108795121a)) (q (w 0x175441147958012 0x118c46a48238012 0x1edc3f383d31046 0x1e5430a87950012) (w 0x184449080a08f2b 0x2823cac0210f2a 0x1e5422980211696 0x174416b85f88043))) (q (q (w 0x1f5c1e9899c8f2b 0x243606c897a9047 0x2486288850f09cd 0x24963d085c10ecd) (w 0x24ee288850f09d1 0x62a49fc0d30c51 0x47c2ef418b830e 0x25ee225840292df)) (q (w 0x35ca4c5c3830a55 0xa724cecab30746 0x32c069818b135e 0x64449949b584d6) (w 0x26341628a7c937b 0xfba4b9c9731292 0x12bc1b4836f0d96 0xfbe22684b30286))))) (q (q (q (q (w 0x114038826b0bdd 0x17be082810b04fe 0x17a629c82cf0bd1 0x185c238841d07dd) (w 0x2716121890e8d97 0x17924ecc0090e01 0x1c0408580691a4e 0x20fc3a380d10ee6)) (q (w 0x185c226872d0272 0x185c16f8291124a 0x1b2c38087210dae 0x8e44be4069828a) (w 0xc2c37287e70d97 0x1fbc178872112b2 0x185c266871b0fa2 0x25f647b8cf08e43))) (q (q (w 0xb3c0a285bb0e41 0x113441f80a10bca 0x1a400480690c2e 0xbc16f822880d3) (w 0xc1a017c61705be 0x299c166817905e2 0x12d41dc897c8453 0x1f9c3f7820d08b6)) (q (w 0x16ec36484210fa2 0x17841678d8505e2 0x242298ac70bca 0x1a401782290142) (w 0x133438d402f8c2e 0x133440b42298012 0x8a4017848d0012 0x1cb40a7879c805f)))) (q (q (q (w 0xbc30b85c10e8e 0x36c4c8414f80b6 0x1b5a16fc41d180a 0x1e941e283df00f2) (w 0x42c09b8caf096a 0x11fc396845300f6 0x185c2e0874701a2 0x11346d78936889b)) (q (w 0x16c0a784530b82 0x16e01780690c2e 0xbc02d87011945 0x2040e4402f8b82) (w 0x22fc085405b977a 0x53e6a886ce80d3 0x741bb83191711 0x11361f28b970032))) (q (q (w 0xfba1aec47706b9 0x4ec4a043ef88e2 0x25f616181d88e43 0x276e232854f0bf5) (w 0x8e08480230209 0x20424f3c1470161 0xc2c49a8a19859e 0x1002529c2670c2a)) (q (w 0x2a2e2c88a8988a2 0x237a548c2bf1a61 0x2a0420a4a9382f6 0x1bcc32b84290d16) (w 0x24ac3ca854f0446 0x148c2e489470fee 0x287c207829a9503 0x1ffc345865b04e2)))))) (q (q (q (q (q (w 0x27bc34386831956 0x17245408469084e 0xd8a345c523070a 0x1242754a81887a) (w 0x11e0538109008e 0x29e1ae844d1289 0x14ba03cc3d700f1 0x26da226c65d0d62)) (q (w 0x51464243d187a2 0x26de45a8288928b 0x1d1a551c04b0e59 0x98c67c4ab58012) (w 0x295c0fb81b4956f 0x109c20941b582b6 0xe041be4ac387e2 0x206e40d846a86fb))) (q (q (w 0x2aa2563c15309ad 0x21743604aa99566 0x17fe2ff896295af 0x2b660a9853109b5) (w 0x13b2573c3a7106d 0x15f20c9c1930672 0x2b0448d4af18de6 0xc2a560c5490ffe)) (q (w 0x2f640854afb84ce 0x179c3914b11820a 0x6c2df85bb0d86 0x170438080170022) (w 0x2cb61988418963f 0x4400d8b1f0d81 0x14141224b1f802e 0x2cd62dc86ba8a0b)))) (q (q (q (w 0x2cf600b801b0022 0x16dc361813b0f05 0x1c4c00b80110036 0x2ba459e8b1f07a6) (w 0xb5c16c8af08f07 0x6c3618549132e 0x1c7c37d80170022 0x119435d85bd0e46)) (q (w 0x1e0c391845f08c6 0xf4c00b80110036 0x1aea3c1cae9163e 0x1c8c2318af18b7a) (w 0x5c00d801115d2 0x19841518652967b 0x91437c885d1726 0xd641b0810101fe))) (q (q (w 0x14941c1888b159a 0x2e2c2be8a73070a 0xf4c38986fb0b02 0x12fc3c185d5163e) (w 0x1524574846508be 0x4400d8b3d0d86 0x1c6a07fc723002e 0x16e438080090b5e)) (q (w 0x2cf616b8a628a4b 0x152466c857d186a 0xf4c37d86c30976 0x1c8c232845f163e) (w 0x1e0c29280ff0d52 0x5c008801b15d2 0xb5c16c8c3481ff 0x3fa58fc5f70afa))))) (q (q (q (q (w 0x1c8c23186bb0b7a 0x6c0088ae90a4a 0x1b0a07fc783002e 0x16c43808723184a) (w 0x4400d85b30b5e 0x4400d86a9002e 0x16cc35d4525802e 0x33ec35387839b52)) (q (w 0x16c42da86c30d82 0x3fc382861d0842 0x6c00b80110a4a 0x2cfe0a2894c8a4b) (w 0x12ca5a5c38b0965 0x19cc2004b5f8896 0xb5c21d84410de6 0x259c2ee85db05b2))) (q (q (w 0x1b0439185c90ffe 0xad437d85c10b72 0x1c142de86c3083a 0x44562871f01fe) (w 0x3192339c0170036 0x172414e8723031a 0xcd45604b618b4a 0x1a2c36085bf0d86)) (q (w 0x55440f872316cb 0x177421d87130df6 0xa2c1fe80ff0e0a 0x54c4a8870909b6) (w 0x1c0415a85db0a32 0x44562871f0ce6 0x1bb21fec01b002e 0x2d84033813910f2)))) (q (q (q (w 0x1b040738ad31982 0xff42e487230b76 0x5540a9828b018e 0x6c0088ac50e3e) (w 0x122c3398701002e 0x2d942ed43fd84ee 0x1bec0aa89510bba 0x1c7c39185c90e26)) (q (w 0x4429287910012 0x1b1c16080170036 0x1e44004871f07fa 0x5c00d80110a4a) (w 0xcd45ed8c8c8917 0x3fc382848b0c16 0x182c0a284348a4b 0x122c2928c64886b))) (q (q (w 0xff447586c68917 0x149600b801b0022 0x1c1429282df0e3d 0x122c35d83fd01fe) (w 0x3fe00b801b0022 0x3fc1fec5c10d81 0x6c008848b0d76 0x10745d940ff802e)) (q (w 0x7dc56888368917 0x15f410d85a10556 0x152432485811256 0x6b456682448557) (w 0x197428386610e1e 0x14640fb84d50ca6 0x2ebc58f857d0ae2 0xc3c352857507a6))))))) (q (q (q (q (q (q (w 0xd9c1b6831906e6 0x117c361854901fe 0xb6416b852588ca 0x16f42e086c10be2) (w 0x1dc12246498b66 0xe9c330888f06ae 0xe140fb8c790ca6 0xb6416b857d0b02)) (q (w 0x206a339c4270a92 0x109c33983cf0792 0xdb4324848a8ce7 0x122e07f836706e6) (w 0x325c15a88350ae1 0x1ab442f85d90a36 0x19cc3538b89080a 0x1a94292848f1766))) (q (q (w 0xdb42058319061e 0xb6416b836706e6 0x1b042de86c30b66 0x106c06e85f10b82) (w 0x116c07f831b0916 0xdcc5c48bb28917 0x1ab41b3836d0632 0xaac1c284968a4b)) (q (w 0x173c29283d30afa 0x152424589671256 0xc3c35285bd0d86 0x119438742ab81fe) (w 0x26ba245cabf159a 0x63403d836110ee 0x19842458245091e 0x7dc32b86530cba)))) (q (q (q (w 0x15241e98baf0afa 0x149620f84048917 0x2eca2b8c41d0801 0xc3c352841d0916) (w 0x106c2d08cd914c6 0x17dc2d2829b01ba 0x116c18d85c10d82 0xdb41b3854910ae)) (q (w 0x16f436180ff06e6 0x16e435942ab8556 0xd1a155c2ab0637 0x117467445f185de) (w 0x39c3d18bb48c93 0x12ec2628323063e 0x152448d46738a36 0x1b0c19a85af0d66))) (q (q (w 0xaac49b80e70b62 0x3fc1b9836706da 0x1c162da86c08df7 0x61444a46fb8df6) (w 0xc6421184588e13 0xdb415589370012 0x1e4407f837306ce 0x34447344598df6)) (q (w 0x20d621d87138582 0x360a43bc549150d 0x1ab418c8277106a 0xdb415589370012) (w 0x1e4407f837306ce 0xa8436048798df6 0xd0406e818505aa 0x29fc5a484ed0ffe))))) (q (q (q (q (w 0x172419a85491256 0x1bec3c880090d5a 0xd9c1b682ab126e 0x20da44ac0ff06e6) (w 0x110415d82c3199e 0x146c53fc9510892 0x1b0c64986a91206 0x1a942e483b1112a)) (q (w 0x243568319061e 0xd9c1b682ab126e 0x1bec3c880ff06e6 0x48c6608c74912b) (w 0x254421d8407018e 0x24dc00486ad1206 0xdcc1b3836d0556 0x225435986fb0f22))) (q (q (w 0x3fc18c8c930d52 0xcc465b819692a3 0x2c34464829d0436 0x2a8436080e7100a) (w 0x16842d185cb0b76 0x324c35489510b4a 0xc6418786a50d86 0xaac49b80090d5a)) (q (w 0x3fc1b9836706da 0x225435986fb0f22 0x12340b241978d4e 0x1b042dd86b292a3) (w 0x22540cb8951158b 0x24dc35388790d8e 0xdcc1b3836d0556 0x1b0a0cbc45901fe)))) (q (q (q (w 0x31d46d484598b6e 0xd9c1b682ab126e 0x1a9e0cb80ff06e6 0xa843618185131d) (w 0x31c08380dd0b7e 0x1ec35386b305ce 0xdb41558937032e 0x21e607f837306ce)) (q (w 0x20d442f8acb0d8d 0xc6443c84070876 0x2435686a70d66 0xaac49b86fb0f22) (w 0x3fc1b9836706da 0x2f7456d810890f3 0x1acc43c86c101ce 0xc640cb807b0d4e))) (q (q (w 0xaac49b80090d5a 0x3fc1b9836706da 0x104a0cbc6fb0f22 0x125a155c3f113c2) (w 0x105a353c3d308ba 0x6840e046fb8b46 0x1f942a7894690f3 0x1bcc16185da912b)) (q (w 0xfa413449518cba 0x1a4c2ed42698c3e 0x29fa11fc2c3047e 0x146c2e4896d1786) (w 0x29fe06586268d27 0x2ec4565cda90ee1 0x1012566c5b51062 0x27fa542c437150a)))))) (q (q (q (q (q (w 0x1faa56dc3df07ca 0x2a542024b1f96a2 0x2a563e485b10faa 0x2c7e25d861b163d) (w 0x2d862208449106d 0x2d8240ccb1f1031 0x206258fc2bb0586 0x20662d887d502ae)) (q (w 0x1fac4d48b510fe1 0xa1440c85c709fe 0x16c43ea84bb152a 0x20660ba87c902ae) (w 0x1f8c081889f1489 0x4ec07383350f2e 0x1fc24d4c7ab1472 0x17143f58d8d03c2))) (q (q (w 0x10843dd813b09fe 0x1f2402189a88b8b 0x26a621087bb083e 0x1514118822700b5) (w 0x111c44587eb0c36 0x26dc16682490fe2 0x1eec09d87230b8a 0x1acc06b82890842)) (q (w 0x89a02dc7591352 0xf543f586e90c36 0x213a118c72307a6 0x19c46e81850b8a) (w 0x79420f87ab066a 0xd5c0638723136e 0x10843dd87590462 0x16c20f87ab066a)))) (q (q (q (w 0x1c403588a480b7 0x16c2da877083cb 0x1f542d887ee80b7 0x5cc0b7881900b6) (w 0x16e3f7875902ea 0x8c63f881e10fd5 0x12722a2cacd0e7d 0x1f522e2c3cd0886)) (q (w 0x36a43ea481993a2 0x22965bf87f0909f 0x16e3f7805b0a89 0x3442a2c2c10505) (w 0x1dc2522c1571353 0x55c0a64a959ad6 0x5362da877104d6 0x1fba566c88b0fd5))) (q (q (w 0x3c4547414d829a 0x16e0a6805a951f 0x1fc43f588810f91 0x164454489fe829b) (w 0x31ba544c47708e2 0x23d409b81bb1022 0x1cfc03d81570e46 0x31c0ba8179050a)) (q (w 0x2d862e0877096a3 0x2d443ac8b658442 0x1cfa5a8c0c702ae 0x2a3a5b3c17500f6) (w 0x2dae5a884050082 0x2dbe2ba8a510b31 0xeee1dd83bf0835 0xefe1a98a4b092d))))) (q (q (q (q (w 0x2efc04880630159 0x10cc0ed8253046a 0x2dbc1dd89290ae6 0xefc1e283d30fd6) (w 0xc7421b84890dd2 0x16f4542843b09a6 0x1014201804116d6 0x2d9c3ac423596a2)) (q (w 0xcbc3b888eb06aa 0x264420d87f10b82 0x2dac11a87bb1512 0x8d65a88405063a) (w 0x1d640ba8bb90e7d 0x1f542e0877111d6 0x94e3f885bd02ae 0xc744d286390bc1))) (q (q (w 0x10743dd83f909a6 0x94e12985d5046a 0x2d841dfc0d10441 0x1ec39f81750eb2) (w 0x1d62129c15704a6 0x177c15a82c10512 0x10ec28c85310fe2 0x24a61298b51080e)) (q (w 0x292e035804d0211 0x135249fc0cb127d 0x1faa494c2531252 0x101c21d8929186e) (w 0x10743dd8b5104a6 0x4ec3dd4253846a 0x2a2611a841d1253 0x2ee439f84fb1599)))) (q (q (q (w 0x16f42e087d50ee2 0x8d420e87bb02ae 0x94c26884070876 0x101211aca8916a2) (w 0x2a3c0208253807a 0x2c0c3ac44d1883a 0x2a2626887bb01ba 0x2a24566c40b0095)) (q (w 0x134626887bb0e7e 0x1cfc5668d710eb1 0x10741294a89846a 0x1acc23b8b1a84a7) (w 0x114422580d713fe 0x94c0c08401080a 0x16f440c4181883a 0x94e18e87c902ae))) (q (q (w 0x134454487bb0302 0x4b40594181846a 0x16f43ea40ad815a 0x134640c87c8825b) (w 0x1fc2129c23504a5 0x22943f5481996b6 0x2e2461b87ba914b 0x1fac40c843b0fd6)) (q (w 0x20660ab84010876 0xc0a2a2c0c70a89 0xd3408581371022 0x2a26391819109d6) (w 0x18bc131865b025a 0x16a413984c90646 0x288c02187970fc6 0x273a58dc9a30a52)))))))) (q (q (q (q (q (q (w 0x194c558866905ba 0x1f8c26483231512 0x16f43ea84bb0f2e 0x14a43b88b1b04c6) (w 0x1acc4d185c11446 0x100406b82850876 0xf42a2875902de 0x94c40c8157018e)) (q (w 0x101411a87c90302 0x114467b454584a6 0x1c8c4ee87589347 0x604063815716ca) (w 0x20642a287f1080a 0x151611a87c904a6 0x2066433843d0a59 0x10a65c684290931))) (q (q (w 0x13aa40cc8190931 0xd441a58109052a 0x1c3c216849d0b5a 0x18c434384291032) (w 0x27a455586290016 0x11c26886970646 0x1f8c26f84bb14ae 0x1eec20581570f2e)) (q (w 0x8d43e48545083a 0x1c3e35785c10ee2 0x1d6432d8213136d 0x4141358271018e) (w 0x20663f18723053a 0x1272214c42916ad 0x1a241e385ad0bae 0x174a214c4290d0e)))) (q (q (q (w 0x2e3421385ad1152 0x10a429688671116 0x26bc149800b0c62 0x1f8c647881901be) (w 0x1abc32781ad0f2e 0x10a603588cc8017 0x13241a8887b0939 0x174e0648b9a8a5b)) (q (w 0x16a425d829d0436 0x41408480c70a5a 0x10a40d687970046 0xad408681268baf) (w 0x1acc1a38087018a 0x18dc3ac81731282 0x1ba44d782810e0e 0x1e5c03b807101fa))) (q (q (w 0x4aa062c0dd02ae 0x76424e82a91682 0x84c21d863705ba 0x26dc203866f135e) (w 0x1c8c3ac8907019e 0x34406387970fc6 0x1f54062810b1262 0xa4c16a84290976)) (q (w 0x3160ab87c90bae 0xc8c317870f0015 0x31426384c90d2e 0x55c3cb85d701be) (w 0x10a420e87bb0816 0x94c2a285c10ee2 0x2e11a87c90302 0x273c317870f0259))))) (q (q (q (q (w 0x17043b884290016 0x1c44dc400b8f2e 0x174c14e400b8016 0x31c29685a90976) (w 0x1e5c01181050212 0x256a062c429035a 0xb3429687f10b42 0x1d641a382b5050a)) (q (w 0x1dc07e86e90442 0x55c0e680c51022 0x25da093c72303de 0xf5422d86e90282) (w 0x101c21d849d0932 0x31c0688759136e 0x37440881270216 0x2c0f781cd018a))) (q (q (w 0x10743dd81570e46 0x60412987c90a8a 0x4ec2e08771046a 0x2e2a2841d0f76) (w 0x31641d81a10d65 0x1eea093c17301dd 0x238409b813b18da 0x55c39187d5114a)) (q (w 0x24093873f01ba 0x1f2402d800b0f56 0x5ec07741278b7e 0x29143f840ef824e) (w 0x49e3ac87ab0012 0x3be005805b01de 0x275c150818514c1 0x4ae39f829102ae)))) (q (q (q (w 0x213415088b50189 0x4ac0b7817305e2 0x16c39180ef024e 0x234414440c58016) (w 0xd1c37440ef8606 0xa22093c1050272 0x1eac0738127018e 0x204406287710016)) (q (w 0x2042093c16f0e46 0xeb42ac412b8e46 0x12ec1a68a870832 0x1c2c35a87d509a2) (w 0x32403388db0c4e 0x1e5c08281090046 0x84c3e480e702ae 0x4b62ba800b0f56))) (q (q (w 0x4dc09d8af70615 0x4ac15a814d025a 0x49c39188b50492 0x3143b8817502de) (w 0x16c00587ab0012 0x33cc43f412782ae 0x1d641358b3b053a 0x1fc40ab87e3024e)) (q (w 0x2c3d580e70012 0x49e02d80c50ee2 0x32c06982b90315 0xa74110887f1522) (w 0x1e5c3f1875904d6 0x39c00487f102ae 0x112c203412b8e7e 0x60608e896e825b)))))) (q (q (q (q (w 0x61451a858709dd 0x1bec14e82b5065e 0x14642ec8c430bbe 0x8d62ba8a5118b6) (w 0x2cc1f484230809 0xfa42118a6a84a7 0xcc45d8053015e 0xf9c4f240539336)) (q (w 0x1ba402980b304a6 0x26da029c99b17ee 0xd841e285990ac2 0x94e278831d09a6) (w 0x108c204843b0469 0x39c00487f10b86 0x1e1211ac4f10f56 0x8d430f812d07d2))) (q (q (w 0x316c29984f10dd2 0x14c0bc825317ee 0x42411c80c7026e 0x1ec4f98bdd0faa) (w 0x170c0ab87231b52 0x1eac095873f01ce 0x4dc41c89fe80a7 0x4b456d80e70212)) (q (w 0x4b42288406825b 0x15ec0c0412d82f2 0x24a4096831d06c2 0x1fc408489150dd2) (w 0x27cc07382390012 0x2f7406380530fd6 0x55c39f812b00f6 0x1eac0628771024e)))) (q (q (q (w 0x532095c05b0016 0x2f74084812b023a 0x1cfc073815700f6 0x3143b8812700a6) (w 0x16c00587ab0012 0xb0c29185de8017 0x16e10389de80a7 0x171a062c37b0649)) (q (w 0x70a093c61909f2 0x30c21c412b84c6 0xa0a096c97b08e2 0x2efa0a6c1f303e2) (w 0x4b406d423588f6 0x112c20e840315fe 0xed41c58c70825b 0x220c18642538866))) (q (q (w 0x172428d82fd0472 0xf941ef8c70850b 0xd362288c7085fb 0x179c3a643b588ee) (w 0x361c0c144c78ea6 0x334c27f8d1b0e96 0x2843a685e70ea6 0x1d5c30885af0eb2)) (w 0x307 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,10847144930335655264275),(4,16979533911),(5,17047003262),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,139103523110999),(17,2147663877),(23,16980385975),(27,66800826099900788803485832),(35,463926293533294599),(37,1026920227353051177),(41,68727060791341),(45,13221798029),(47,999917878961823879),(49,999917878961578119),(50,7305658333200229924999),(52,92368640671764),(54,26391030841351),(55,2751725573),(60,125901665017873),(66,4026982453),(73,127558718357613),(77,279806489139381418887819214852),(79,42540184482971909164453014456585420950),(80,139103724535895),(81,77379554481080115515662496),(83,633901772974222062693402280081),(85,7674732831760427630725),(86,8228184702363708260488),(92,1062977070777974990),(98,1459221260285812740),(116,14647106643980540108804),(119,855787295441551382),(121,9335137996365947928745),(127,1335409),(136,1135030266031177876),(139,8191336241416805433486),(146,572024229395554336),(147,1121528813736173784),(149,1085495064887869604),(150,123709756727476),(151,563017029805056045),(164,1148550408278655136),(165,51682885427238),(166,29140346839060),(167,557135586600159664677950226448),(168,1013430876867526816),(176,9445746397716005126289),(177,69826572460119),(178,567510184340676663),(179,55528894136325),(180,10773132750418941878293),(181,10773348923201055662084),(182,10773348927599370608644),(190,810742502202318980),(191,1026915284316102788),(192,68726724763669),(193,75262273860053714820849716),(197,2150098843603716459575852614696964),(199,47832447229993),(201,60480052191239),(202,459414994439020584),(203,80273342496881),(204,10847144912193109417990),(212,1035923583082487942),(213,1035927981531652230),(215,8560329651539981877303),(216,7181475876),(217,68726255132717),(218,463926289976598566),(226,127008626180150),(232,9445872513348709818536),(233,53331616120840),(236,4649056922774018572332),(240,68727060832288),(242,31133455808764603409956873),(243,262474118076930293647676858374),(244,1026924081684324520),(245,8389533793),(246,102266259734690),(250,8523702366),(256,563012083211083824),(258,140752589291685),(262,572019281996005463),(264,1080943082923106385),(270,30239925592079),(272,30240126828564),(275,140749636386961),(276,139103321743447),(277,32989308690452),(280,9372081028500401430560),(282,8302007728900135895174),(287,4612235482323690332168),(291,572024229798355023),(297,1004424226965717044),(303,77380587593332631719485585),(308,1085491220020134033),(314,463918594536169494),(316,62128917159968),(322,77377155985465733974646885),(341,563009333156831302),(344,423386197889835030),(356,77380587593307341140115618),(360,824219211861254214),(367,1139534415212740754),(369,1153024869437792305),(376,105015642783906),(377,633902377990552182424973082774),(378,118478530806414892184436742),(380,38387158331941710465400836),(382,8302016732799110881332),(391,80273342496835),(392,123314603001751481291939888),(393,4685981958111276490793),(396,887298196832829572),(397,968354193227153534),(402,1459221259950268420),(406,125358017388676),(414,56631157776391),(415,12027736550504854511622),(416,572013783363928119),(419,104466222489745),(420,126457663250566),(422,8302030248547540434996),(430,77379554463065167384281233),(432,5369266217),(433,15053020595190753755202),(435,923326993851793540),(437,140749770719392),(438,932334193106534532),(440,69825901322327),(441,986377388634980484),(442,77380144857966263972266129),(443,119860593524899),(446,6241755206),(459,1153018267469013045),(469,108312969494662),(471,38387453479846891496267846),(472,69826572378191),(474,68010305596595144383430708),(477,1076479072627450006),(479,3691421732),(480,72240992499850645983035528),(485,140203168415798),(488,508967237811183693),(492,59380405968901),(502,6752080356856761688151),(503,9445872500154771898583),(507,1751949738842415122),(510,968354193227153462),(511,1463706163987136516),(532,3691249671),(535,56630687858729),(536,572007736318550042),(538,140202833838288),(539,14497194132),(543,123314603042287727302688800),(546,15089828501748629823497),(550,307042076882518952194490089516),(554,9335169517714511872120),(556,1148498178321973350),(567,999917878962077831),(580,6510116881),(581,2576145826152975325735737044164654),(583,4685981958108659130390),(606,213861857525859),(611,72544035489869415301439540),(613,1004372543476129879),(614,16980582625),(615,262470492369526738817313480736),(633,283753167957860360),(642,32038674262801896899411984),(645,140754603065569),(650,1157564203730337832),(651,67627347927078),(658,136903627669652),(661,13429734148748914294828),(663,13429788191944442740780),(672,10847149437785720930344),(673,1135039063399170220),(683,13503521126143398363182),(684,13503584177088541343790),(685,13503584176538181550126),(687,123157584068704),(689,140754603090127),(693,81919455191081),(694,1144046262788341934),(695,131957436235919),(696,123709823836356),(697,1144045712428351662),(706,4685972942113311342614),(708,981897982156251268),(712,125908712800453),(738,68725986926624),(755,572019281996030039),(756,1153060609002799277),(758,1000293939306824141793743487026),(759,3173137251242355195924),(760,140200350392465),(767,1148557009375502524),(768,1823994135116398598),(769,633902377621428111828247306292),(775,391843405895991315),(785,1751936540138848260),(786,103366375375008),(787,1769950938648330244),(788,1787965337157812228),(789,62129789829217),(790,1751958533056086060),(791,1823994134176776196),(792,1842008532686258180),(793,140750240481425),(796,141295700902000),(797,3252503),(798,25994340335139282386731012),(799,901258132033129809413424119852),(800,6161784538800400556054),(802,2150158270771006118239077111218180),(804,2150175607069896729350564233797636),(806,3252519),(808,3350823),(809,1769972931565568044),(810,14352044320389790793794),(811,1783483730447679532),(812,14499618272979467206722),(813,1819512527466643500),(814,1842030525603495980),(817,2271899778577775274351287710793772),(818,277332120402588641210264829996),(819,14794766178158820032578),(824,3350847),(825,309519165886922851918186823735),(827,3252549),(828,3318085),(830,3187015),(832,56631425687559),(833,14942340130748496445506),(834,1787978535861379090),(835,14610298737421724516418),(836,1801489334743490578),(837,21104030014093391959391525982865735735),(838,216060880781411),(839,2271892347914856037619194541916176),(841,4686036006805168758850),(842,9999556640),(846,91811972677640),(847,3318111),(848,574473998380395573308752715798),(849,3285359),(850,80273342496875),(851,508960090381574231),(852,1026900988382969956),(854,1134987379439861884),(857,1143994578694602878),(860,1080944183911415920),(861,963850593599782998),(864,819735405523927094),(865,1035908187637710950),(866,1008886589873487968),(867,810728206269186100),(868,9445746396616225054880),(869,797206960617086993),(873,1153061706366836926),(874,105015575674934),(880,8032148673972105493696688343695401),(885,727941992360327176379422801926),(887,3763527634444456624148),(889,309519165997544756919495245870),(891,138554573168781),(892,16979877940),(893,67625804152854),(894,8892267504412428337297),(895,140203907317905),(897,1139547611097506012),(898,1121476580557750326),(900,91815059841077),(904,307042076661112988414421516332),(905,8389361717),(906,125907236061293),(907,1153046861079937040),(910,1153053458149802000),(912,794701),(917,454900949786730537),(923,2150158270771006118243477641109550),(930,2150098844208105591415719610859524),(936,43985163067409),(941,13503584177088541343783),(942,2150098844208105591415721020260358),(948,636374026570292702559656329352),(954,1117012568181407864),(956,8855473039376483336224),(957,824228557710172247),(958,4685981960860659458085),(960,544756487922215902725232795790),(961,75261019323835114062274601),(963,125906229469332),(964,11252991316006586122306),(966,1035926876180766772),(968,1116972980930379896),(970,69825297080375),(972,8855473082259450224692),(977,56630687752199),(985,56631426015279),(992,508950742452011053),(998,53332152868872),(1004,463926292795170823),(1006,12148088965),(1008,47831507435527),(1010,62128782958640),(1017,56631157776466),(1018,463924093772251215),(1019,69827377741886),(1020,906210496653181138927253831743),(1021,56631157776406),(1022,21103644531929143198848045331077283846),(1023,572025879736934462),(1024,463922444504588329),(1025,2147663889),(1026,67624126308374),(1027,1013432525396541492),(1028,136901277696052),(1029,34088551882774),(1030,4026966066),(1031,138549270642784),(1032,12819202210),(1033,60480052568134),(1034,140204712886460),(1035,136350247354464),(1037,262472306053458114634320543810),(1038,140204712886453),(1039,140202833838296),(1040,118209580613684),(1041,16107004001),(1042,572017632124526614),(1043,1153054008510218409),(1044,123616465476733269268643844),(1045,138553499295951),(1046,4058747614811174461495),(1047,102266461036706),(1048,16711139414),(1049,9335083949321390588110),(1050,14832082997),(1051,262470492037476332793191841836),(1053,12617949331),(1054,896315842521899142),(1055,140754468700341),(1056,139103320858677),(1057,1044961022195302549),(1058,12282306695),(1059,140202833264782),(1060,8560329651540653170743),(1061,572010484829126688),(1062,855784546259771542),(1063,9371981886633818906665),(1064,68726255394893),(1065,69825498669118),(1066,140204712927420),(1067,572019281996005438),(1068,14429741110),(1069,69827377766453),(1070,32989040254996),(1071,69827377725500),(1072,140750240481313),(1073,68725651243059),(1074,572010484829143110),(1075,62128917299232),(1076,572019281593294880),(1077,13540387581146570522690),(1078,2271904730338006202848682145497134),(1079,34088551882790),(1080,22542538678277),(1081,2251609936497372893390938084573223),(1082,9298240004618901356740),(1083,572019281996038231),(1084,6752301057431852613767),(1086,68725986951200),(1087,32989040255012),(1088,563012082606768164),(1090,8560081976655388745861),(1091,463926291520200745),(1092,1153025970023956541),(1093,62128917282848),(1094,62128917102633),(1095,5369282601),(1096,6778429445),(1097,30240126844950),(1098,572025879736737840),(1099,572010484829044791),(1100,72542264363739312596639814),(1101,563017031214809165),(1102,60814736668099663551592576886139109446),(1103,6778568709),(1104,423386197419933718),(1105,4698177577),(1107,563017029805252677),(1109,131949919002691),(1110,127558718095429),(1111,7584096323),(1112,495452588020785190),(1113,53331481903112),(1114,103915996954786),(1115,9194176532),(1116,12617949317),(1118,12148121748),(1119,11275468809),(1120,6509895702),(1121,69825297104947),(1122,104465417109565),(1123,6510329948),(1124,47834259308599),(1125,963849490866184201),(1127,104466222547089),(1129,29139205685253),(1130,6510329936),(1131,572025878461669447),(1132,563003286044237904),(1133,47832446869511),(1134,47833453879334),(1135,127558718095493),(1136,2751725590),(1137,1148550411231920273),(1138,262463237744594295481530769412),(1139,563000534983155732),(1140,8389042226),(1141,8389058613),(1142,572010485164728400),(1143,47832447229984),(1144,572010485164728352),(1145,53332622442513),(1146,2751725588),(1147,999903581619470359),(1148,14765555733),(1149,55528894308390),(1150,9371909852130196578344),(1151,123157584265312),(1152,999887088206897294),(1153,563017031214735452),(1154,563017031214342189),(1155,222655533981702),(1156,68727060832350),(1157,2150170654704944627616123445100548),(1158,15369412741),(1159,3221561382),(1160,68010194893611054185111712),(1161,127558718095469),(1163,1153060605110010001),(1164,9445818464106941358256),(1165,495452589698629654),(1166,9445588749185166082193),(1167,140754200363233),(1168,7181492294),(1169,9445881487009235861649),(1170,7181353014),(1171,62127104729096),(1173,572024230469492830),(1174,123709488136340),(1175,103915996954748),(1176,53331481591816),(1177,60480052568102),(1178,140750106149009),(1179,981902380337037398),(1180,314470321470415540720478142508),(1181,7181492262),(1182,495452588557656105),(1183,1787965339506745350),(1184,6510190624),(1185,454892702778163205),(1186,132506252140713),(1187,69827377872990),(1188,1153054008375787680),(1189,77380144799411771631329440),(1190,9445746394417134698656),(1191,77380144799408473029337248),(1192,67959316887795806112162140191086559278),(1193,7583858705),(1194,1153061708514443439),(1195,8781505959783715618961),(1196,1139543209158131872),(1198,56627600588807),(1199,1153060608667295932),(1200,990873288660639780),(1201,1153060609002873020),(1202,463901001410486280),(1203,572025879736934494),(1204,77681158607051135227404424),(1205,130303671771268),(1206,69827377856604),(1208,9445818433866948690080),(1209,9445818456956692873376),(1210,60480052453414),(1211,8191210148874247389329),(1212,88859811120683203371794438),(1214,4649142514806572949550),(1215,38217860739756093822885803305158148162),(1216,6752183940748373975134),(1217,572019282331623472),(1218,999899734335553686),(1219,62129655119889),(1220,56631627399206),(1221,13429734148748914237484),(1222,1153045211477541026),(1223,572019281995948070),(1224,139103322177684),(1225,139100905914530),(1226,12282282134),(1227,69827377872958),(1228,16980025492),(1230,463918595811434566),(1231,563012082606710825),(1232,131400163344446),(1233,9445818456959042035872),(1234,62128917086216),(1235,68723436593188),(1236,8389042212),(1237,2150190453584585897409895756611588),(1238,102266460979345),(1239,1787965339640979460),(1240,96767761178685),(1241,4685981958111746252841),(1242,8052379075887457752606388582162453),(1243,99517480583316),(1244,2147549189),(1245,495452590638030889),(1246,495452590638030895),(1247,7584178224),(1248,1459221260218761286),(1249,1153060606586691772),(1250,62125158744081),(1251,1153061699252314167),(1252,14026326024),(1253,123314344747334449559617602),(1254,47832917008403),(1255,4161200147),(1256,56631627382820),(1257,136353871233078),(1258,69825498669088),(1259,12818825270),(1260,139102583545977),(1261,572019281593229374),(1262,1139543209023971490),(1263,13221855373),(1264,68726725271643),(1265,999917878962077719),(1267,8301971678658546483336),(1269,463924642386993193),(1270,463926291654434857),(1271,2576128490155799620174094440783916),(1272,1842008535035191302),(1273,3221561380),(1274,1765480327390117934),(1275,463926292795285545),(1276,572019281996062790),(1277,69822679752751),(1278,391843407506776071),(1280,130299712094288),(1281,980480551227301165146501726217),(1282,138552894537852),(1283,7584178256),(1284,5839044627),(1285,563017029805285453),(1286,4686036006804967432272),(1287,563012082741321796),(1288,138553766846531),(1289,16912310332),(1290,572025879736918076),(1291,14765719573),(1292,139101040255138),(1293,8389484636),(1294,2535563672460170107721144490016828),(1295,563003834994483255),(1296,68725651243067),(1297,8389361723),(1298,508963389318750249),(1299,69827176046639),(1300,69825296998447),(1301,1153061699789250623),(1302,62871669742819887916654734),(1303,140750106321072),(1304,6509740040),(1305,10846928735012546469897),(1307,9445881516150925017278),(1308,6912925715),(1309,33853833920188962826453008),(1310,486444287844851717),(1311,13221019656),(1312,118209714831414),(1313,2576143350271125651360332959236112),(1315,5839020053),(1316,9297974246605583335548),(1317,2617507847),(1318,2068969203979667413389927084244996),(1319,548905),(1321,1139543207748829329),(1322,1153054008510218385),(1323,59380540940324),(1324,9335174030110768922792),(1325,56631426277455),(1326,119688342092277903646015520),(1327,59380540940356),(1328,2751774756),(1329,69826370846779),(1330,140754468831413),(1331,16980025508),(1332,999917878961037335),(1333,125358822293636),(1334,125358822563987),(1335,33539064520742),(1336,262470492037476332790708486148),(1337,56628540219439),(1338,68725987065888),(1339,122408425186410819356295234),(1340,119688342092277903713206338),(1341,53332622827552),(1342,132503634845858),(1343,14499438108649581494276),(1344,1010196854899879905402200621122),(1345,463901001746030614),(1346,128107601502356),(1347,60480052543575),(1349,8449622215536397631693),(1350,67103352950434537419497510),(1351,1144032512986611838),(1352,562979093835259945),(1353,127558718234757),(1354,9371765713852376473653),(1355,906210194015744717419274641447),(1356,60480052568151),(1357,8389402641),(1358,53331616104480),(1359,2147663879),(1360,68726255534157),(1361,8412679167448890220630),(1362,1135039063399170237),(1363,68726724984891),(1364,56631426146372),(1365,463924644199129120),(1366,2990405),(1367,463904850171019311),(1368,17614360195764928077450771906454241284),(1369,56631426162767),(1370,1139528365549494324),(1371,132506721788067),(1372,140754602655920),(1373,68725651431484),(1374,8389402718),(1375,6510329873),(1376,453136229485999194528797089862),(1377,51133398310982),(1378,657599221734555702),(1379,129757943210147),(1380,119859452272786),(1381,9371765713852779126825),(1382,1026938924687958057),(1383,1134998375629815862),(1384,62129319985231),(1385,47832446959624),(1386,1026920232118288516),(1387,55011511845290072500248596),(1388,1139543212245418147),(1390,1085495068914524333),(1391,572025879736918108),(1392,824251100920053800),(1393,815243901531111464),(1394,7010586989207562256392),(1395,2150170653798176453410861072367660),(1396,7584096350),(1397,262471701406067351385574752260),(1398,855787295776981137),(1399,9371770240541748092968),(1400,1040411787265081430),(1401,7583875089),(1402,563003285842878496),(1404,5839020087),(1405,1153054008509989009),(1406,136904768757976),(1407,14765719685),(1408,6510313552),(1409,6509994006),(1410,981897982156013608),(1411,563017031214538822),(1412,139104932823221),(1413,9445881516150320775343),(1414,47834259185671),(1415,12684009522),(1416,1787965339641053204),(1417,8302034753247350751377),(1418,436900846270726167),(1419,311992929976338370547801489474),(1420,1139537711398051893),(1422,44535388880904),(1423,37782842991578438863134766),(1424,5839020054),(1425,9445881514501254799550),(1426,9445881516150522241214),(1427,9445818456959042052256),(1428,999917878962151559),(1429,47831507533831),(1430,51682885623830),(1431,8892344075504718577824),(1432,16710942774),(1433,1153061708313141438),(1434,1148498178321973334),(1435,1139543212447015076),(1436,6308945987),(1437,47832917008437),(1438,69826370822199),(1439,1153045214162247888),(1441,120411020026004),(1442,14831853662),(1443,91818885718148),(1444,56630687973398),(1445,77379554490087315038904480),(1446,563000534513369133),(1447,391858251249369095),(1449,980482667179589947666675122242),(1450,47832447107091),(1452,121504558719036),(1454,100617059352726),(1455,9445746397715938082976),(1456,139652406165558),(1457,62129789599789),(1460,88255274414892394825711620),(1462,60480052510807),(1464,572025879535558743),(1465,59928753053766),(1466,262470492332655769768214151186),(1467,125906632220841),(1468,1342316552),(1469,1842020080779714564),(1470,68726725287996),(1472,1013431976379072662),(1473,20771439051508284711458845205685714988),(1474,53332421533776),(1475,62127776063527),(1476,139103322169540),(1478,1801492083522560018),(1480,69826371084375),(1481,572017629976780822),(1482,2576128491667288936085707345477676),(1484,53332622811168),(1485,252559716987521837668862312452),(1486,140202765713462),(1487,14905212431228647825414),(1488,56631425810439),(1489,8412679160296561352741),(1490,1319590975911280644),(1491,2028404386586195586886435954900998),(1492,136901412503606),(1493,16711139382),(1494,262460819745340580137078677510),(1495,62129789739056),(1496,16711139430),(1497,1008926177124515936),(1499,495452587550883862),(1500,56628540153892),(1501,454892702778335252),(1503,8191327264457878585478),(1505,572024230469533775),(1506,69824827506767),(1507,68726724976693),(1508,119687567288493311217205314),(1509,55528894365737),(1510,55531847393350),(1511,572025878663061566),(1514,1139532215585505332),(1517,9445881440274957778999),(1518,47832447131668),(1520,172883715272962920245334912622559960162348),(1521,100617394569268),(1523,53332152868905),(1524,30238717411347),(1525,123315119627687931564097602),(1526,69825297096763),(1527,1139543209560907938),(1529,3689794720588882346055),(1530,1476534280),(1531,180241),(1533,51682885427219),(1534,7342691439533838475398),(1536,391851654649405462),(1537,47833453936695),(1538,139103322169477),(1539,990882637663740002),(1540,51683154124870),(1541,55531914371117),(1542,2150190453584401461496005454520324),(1543,1319612968828518444),(1544,311994441502579288907440308268),(1545,279808000370424893023302664236),(1548,4612194981816908029993),(1549,69827377856572),(1550,495452589698629687),(1551,572019281995948087),(1552,4026966052),(1553,6509723656),(1554,572019281996062807),(1555,2150158270771006118244577354039340),(1556,69827377856609),(1557,860257356205662311),(1558,572019281593335895),(1559,55531914207237),(1560,17614319710183555543598510614759227398),(1561,572019281996030000),(1562,279807395833728110513388732462),(1563,7584096348),(1564,126457663250575),(1566,8389402704),(1568,16912310364),(1570,1148541614803255456),(1571,1085491217402503330),(1572,307042076661112988413951754284),(1574,29140078370836),(1576,139103321792674),(1579,2662693),(1580,140199812579380),(1581,1085497268072390852),(1582,140199812972596),(1585,10773389486384832880644),(1587,10939777126),(1588,906210194089666827543739220009),(1589,1148544913673461884),(1590,8892344054061624213664),(1592,981897982156111924),(1593,104465886920839),(1595,69827377356839),(1596,17614218290707897049534109230584750124),(1599,51683154124822),(1600,1135026966690889852),(1601,1035947774888738918),(1603,141304357847136),(1604,633902376145341804362129260566),(1605,1148522921024987298),(1607,10847144917140509089798),(1608,88859848212345678522023959),(1610,6494042131851214160008),(1612,140199007273000),(1613,2147647505),(1614,100066363441206),(1618,1117016417612955768),(1621,572024230469156911),(1622,69825095983126),(1624,572019282331172911),(1625,12282257510),(1626,9298172423682428731504),(1628,88255274419400942389723140),(1629,103364830945329),(1630,1116993323036344440),(1631,9150598490336890331256),(1632,47832447057940),(1633,508967235126427693),(1634,571987392802971689),(1635,59928551669828),(1636,1139543212245655772),(1637,1139543212245196964),(1638,1121528813467664553),(1639,572024230469533743),(1641,1139547611097399465),(1643,572013783364001814),(1644,508963389318815791),(1646,172884213794315999365151217887529065201710),(1647,2292164849161604518157858751168516),(1648,74962182511230070920511590),(1649,1476558855),(1650,9445588746436251918386),(1651,539028372989374367974938920555675998560282),(1654,1135007721545826428),(1655,60480052453398),(1656,572019281995948054),(1658,2555846079644826301157929310846998),(1661,1153058409174204585),(1663,17614360195764928077432756408097587204),(1664,74962256302726459201757351),(1665,262473513614020486333089488900),(1667,136351723798648),(1670,6510133265),(1671,60480052453383),(1672,860239211713191958),(1673,127558718357541),(1675,1139543212379906212),(1676,262463237818372264576912883718),(1677,9335174030110970650841),(1680,819743649310629911),(1684,77380587593332631719747760),(1686,1085497268072390820),(1687,1139536065151566028),(1689,238718270792957957),(1690,77379554490089513927573649),(1691,15503483006),(1693,1139532215585407016),(1694,6509895700),(1696,1139547607002775604),(1699,136354944974902),(1700,9445872473213246914720),(1701,2751643668),(1702,9445818437715709255840),(1703,727939572700690847966047551493),(1704,8301967182756507205777),(1705,62127776047141),(1708,62129789829197),(1709,140203839586358),(1710,8275537589216073184806884866637890),(1711,1819512527668027438),(1714,125358352932996),(1715,6509740052),(1717,53332152868917),(1718,103366241132713),(1720,6509994025),(1724,53332152868884),(1727,136349106503689),(1732,55528894382121),(1738,10804961288),(1741,1153060607593136290),(1744,5192925804921273132636621099106478),(1747,56630687752230),(1748,56630687752233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x840508a59098d 0x1d5c2d787590306 0x60e2d987468143 0xf9c69440a18142) (w 0x132600680da898f 0x13461ee83e318e1 0x2863ab80a11a81 0x12cc25c847109a1)) (q (w 0x12cc4a7834c8967 0x2cfa259c4b30896 0x36a440444d387d2 0x151627f852d8e4a) (w 0x1d342d9852d0e8d 0x1d2c0a282848a5b 0x15143a9852d09fa 0x1d1c30e80a10e9a))) (q (q (w 0x187448f452d8b66 0x1d44367452d8a5a 0x15161e283e90f1a 0x12ca2c3cb590969) (w 0x7c452b44b3883a 0x221228fc51f1306 0x30420345d384c2 0x18664358c688baf)) (q (w 0x60a31bc5af0ea9 0x1d54050818396e2 0x1d1a34bc6370eb2 0x13e43a585b313ee) (w 0x1a5c3cc861b0b8e 0x18dc3ac875509be 0x1c1e12085828d2f 0x1d5434b85b10e99)))) (q (q (q (w 0xdb234bc7551012 0x1e640c1470b81e2 0x1d5405085750b62 0x171a0c1c6370eb2) (w 0x60c3a9861b09fe 0x60e3aa86970e4a 0x111c34bc13b11e1 0x18dc3ac80a10e1f)) (q (w 0x1d540c1841f0e8e 0x1d462a389468307 0x60c3a485b10a59 0x60e3aa86370eb2) (w 0x946128899312c5 0x316a296ca8b18e1 0x30a231bc5910a66 0x3c436347858a32))) (q (q (w 0x106c06e8a308d8f 0x1ec18e8355065e 0x1c403586289013 0x114c58087489033) (w 0xfaa41cc43b078a 0x192c64743eb9056 0x1d02415c29d0536 0x374073813505ce)) (q (w 0xbf41dc86cf17ee 0x94c254844b18e2 0xee62de87470716 0x2c02268c44b09a1) (w 0x1d24435c43b078a 0x12a425943b98772 0x12ce4358749094e 0x1ffc15a82e30b01))))) (q (q (q (q (w 0x16e43ac885f0f32 0x10ec1e284a70952 0xee43a684b30ea6 0xe2c1f588390eae) (w 0x1b4a171c8390966 0x129c2258c7105de 0x15d41c583eb0716 0x162c185438b9072)) (q (w 0x4dc17786090bfa 0x1d4c2688749093a 0x94c21d83c50716 0x160411e8b9484a7) (w 0x288c367892b0a42 0x134417e87530f32 0x7f447687490896 0x1d642e4885f12da))) (q (q (w 0x1d34171874704a6 0x1d0c41c87570772 0x94e21d83c50e9e 0x31c2171c6771381) (w 0x9421c5c483090e 0x25c51642518c2a 0x17e21dcc24f0282 0x12419f43eb8ff2)) (q (w 0x125a19fc35306b2 0x242254c465078e 0x2ec5ba40918416 0x50405840bb8856) (w 0x1d4c27d80f28967 0x2c41e288d481e7 0x134655f86cf0282 0x1c4318872106c5)))) (q (q (q (w 0xf1416a8357139e 0x1d0c0a080b1026a 0x3434367458b8e9e 0x119442287410b16) (w 0xcbc021845b08be 0x1344030805900ba 0x18602c805d04c6 0x13b459e8b870915)) (q (w 0x1e641e988450e82 0x1d3c3a180610ea6 0x1861a2874d065e 0x1d4c36782670965) (w 0xd5c44683c507aa 0xcbc030872500f6 0x366a02cc05900ba 0x187c1ba405d8c2a))) (q (q (w 0x99c059406184ce 0x60e2e1818286eb 0x1d22245c45b1689 0xed6219848b076a) (w 0x100a219c0f50d8d 0xf4c07943b5876a 0x3ce21d87571602 0xeec20d80590691)) (q (w 0x99427d85990866 0x85c61340598e92 0x2ebc3ff852108be 0x1643a9879912ce) (w 0x217c4b6851903fa 0x12a439286cf01e6 0xcac3a688090912 0xc743a787430b7a)))))) (q (q (q (q (q (w 0x1663a482530876 0xec079c14106e9 0x122419686cf006a 0x17244818753063a) (w 0x504055403b8e96 0xec3ab8bd50132 0x164244832d0d9e 0xed43a4843b04a6)) (q (w 0x21ca01dc403063a 0x265c14d829f04e2 0x166463845f13de 0x53a01dc03b0809) (w 0xc7419589530866 0x1ffc3a582d5125a 0x253430f87531206 0x16f43a685c9028a))) (q (q (w 0x112c63889910eae 0x100c01d843b04a6 0x2f843a0403b886e 0x27542de85c10e9a) (w 0x217c15d82c3024a 0x1d243ab85c90276 0x1d0c21d845108ae 0x287a055c3790e9e)) (q (w 0x152449c852b0976 0x16f44cb86890e9a 0x199c4f786af01be 0x7f422f8a7700b2) (w 0x1d3c3a1896d118e 0x166223885f0816 0x251c1118bed05b5 0x1a0c33785c90bf2)))) (q (q (q (w 0x99445b80ac829f 0x1c9422d88670ea6 0x4ec00a88f5177e 0xe5424486cf01b6) (w 0x100457f831d0712 0xd9401d80c70e92 0x5411a40ad8156 0x10041b2803f01b6)) (q (w 0xfe05680ab0076 0x542056c61f1345 0x1d0c349875307c6 0x1d5c3a580ab0e9e) (w 0xda41b2852d05be 0x2ae01d803f0182 0x31c05581370209 0x2ae01d803f01ba))) (q (q (w 0x3740558d670e91 0xfe01d80c7007e 0x1a1a055c0150991 0x25040388235935e) (w 0x1d3c3a18c71073e 0xdfc02c42df8276 0x2c043ab846512da 0xdbc21d8bd50932)) (q (w 0x42c2e0874105be 0x275401d80c7020a 0x10e202cc03f0276 0xb7c02c840117fa) (w 0x1bc420d85c10e82 0x37408589d5007e 0x2ac063813b020a 0x16601f838b0076))))) (q (q (q (q (w 0x2ae238847718e1 0xbf404c803702a1 0x4dc09c80670d9e 0xb7e0638105020e) (w 0x1b3c0a180371221 0xef41d9806700ee 0x4dc480811685fb 0x106c1de82fd0216)) (q (w 0x31c406382df01ba 0x1643a480ab0076 0x1643a4812d007e 0xd4c197846e8077) (w 0x250454e8234807f 0x1d0409d89d5020a 0x1d0c1ac80710b82 0xec20e87490e9e))) (q (q (w 0x174c5298d0080b3 0x36c01e8141132a 0x2d43a084bf080e 0x1b3c4d78757064a) (w 0x10ec22386770c52 0x11453c807700e2 0x127424d872501ba 0x23d408289410216)) (q (w 0x1bc43a787430276 0xec20e8749083e 0x1d0201ec059063a 0x1c4022c9af0b82) (w 0x2754082810b0d0e 0xf343a787430276 0x10743a4803d078e 0x4fc401403d8076)))) (q (q (q (w 0x2ae53c8a5c80b3 0x1ac06489410c52 0x1d0c09d80230212 0x10743a4803d0e9e) (w 0x11453c40b58076 0x3f4498874f0e86 0x1d2401e80b501f6 0x101a022c03b083a)) (q (w 0x10ec314804f147e 0x1d3c3a1849914ba 0x11401d841d0e92 0x3f405b80c7019e) (w 0xee01e80b501f6 0x182451b403d9042 0x2d6225834c808b 0x267208bc0d314fd))) (q (q (w 0x94110412d8742 0x8d6469802581a6 0x1d1a16fc8bf020d 0x2fdc36742fd81a2) (w 0x2ab4062434981a2 0xb40fd84c31316 0xdd626f897e869b 0x106420985a71921)) (q (w 0xca4045839c8717 0xca600487928117 0x1c621cfc0d70519 0x1c7c0a980ff1a2e) (w 0x136446f83188743 0xed60cb86b88767 0x1c620bdc3b302f6 0x5e414340ff81fe))))))) (q (q (q (q (q (q (w 0x2c121d9c2f1116a 0x183a20fc44b08a2 0x40433582dd0552 0xd3c647849d0c9a) (w 0x2d544e6821b1472 0xd72154cbfb08c6 0x3445bc42dd828e 0x1bc595862886bb)) (q (w 0xc8c1ec83588867 0x10de2d58b0c87b3 0x2734074862f0536 0x26243ad881281d3) (w 0x25b41908cc688df 0x24e432d837d0c5e 0xc8c1a9448b8aaa 0x1a0c1d883a50a56))) (q (q (w 0xd6c5c144b38a1e 0x1974358865b0966 0xf644e0435b8a1e 0x25b41be8683074a) (w 0x196c33c862f06b6 0x103c24587f705b2 0xa44001850f01d6 0xdfc5b9435b87e6)) (q (w 0x251a1bec37d12da 0x1dd21ecc7f70446 0x3fa207c44b08a2 0x18242b1448b95b2) (w 0x132655b80fe8967 0x35b2268c2e51099 0x50c6a8452d8596 0xece17283b28ac7)))) (q (q (q (w 0x35222c5c02f1969 0x1434226459982aa 0x174e2878664889b 0x25ca179c0ff05e5) (w 0x1ec0f2460f8c3e 0x26e59c809a83cb 0x306a0a7c1f5029d 0xed2332c2b50a32)) (q (w 0x119c1f5466b8026 0x19be5f586bf06c6 0x1a261b185c912a1 0x1772357c2c31835) (w 0x20a35cc5cb084e 0x174a007c00f002a 0x24e41118577074a 0x563fb8947092e))) (q (q (w 0xa9615282a30535 0x2532309c61312bd 0x1d92363c47b1696 0x11342be47198b82) (w 0xf0c119856c8e43 0x8ce07a8343026a 0xf0e1ef84770961 0x217a2b6c3a711ad)) (q (w 0x251a3adc11d023e 0x1cf23fcc3a50746 0x88c27648038012 0x3141aa48098436) (w 0x11d45af40c586ae 0x21160c6890e9073 0x39c426c5b50edd 0x33bc3d4486b8f52))))) (q (q (q (q (w 0x1f4c2d787f10a92 0x108466687e90b62 0x1dba435c86b0e7a 0x16cc43548738b82) (w 0x112c2288c8090d7 0x36a42d987a88897 0x16c43e9486b90d6 0x70a426c84d10d6)) (q (w 0x21ae0ba8b77105e 0x118c43dc4e51049 0x21aa441c0e70682 0x179c3e9486b89f6) (w 0x22961cc80ae910b 0xa1a454c9ad1929 0x2f2421f48bb925e 0x23363148631087f))) (q (q (w 0x234649782fb12ed 0x1344356805510f1 0x234e4838be890f3 0x111608284450215) (w 0x23562948c0b1835 0x10c424c811b10bd 0xf6246bc463087a 0x169c44e48ed88c6)) (q (w 0x24062318be2913b 0x1d6419a88c918b1 0x2064459490388c6 0x227435a86b70cb2) (w 0x118c230845d1206 0x28e419a87430e9e 0x23d424a88c6913b 0xd54326802b0716)))) (q (q (q (w 0xf340f2868715d6 0xfc458a80e7025a 0x22743f984190b4e 0x227619a87430e9e) (w 0x306c347823f0cc5 0x53c1c58357113e 0x39432688190c52 0xd042a987fb0d0e)) (q (w 0x1d5c3a1874f06fa 0xfc42d1840b156a 0x169c19a84e707e6 0x206458e8356829f) (w 0x156435a86b70cb2 0x192c5ed8a328717 0x223c013806b0c4e 0xe2c1d28aa906ae))) (q (q (w 0x1d3c0a787590c0e 0xfc43a487530e86 0x13ac273821f07e6 0x2a1a0a7c5a7066a) (w 0x16842e585211826 0x2ad21d2c5dd0bbe 0x192e3ab84e7807a 0x284273c4e70ea9)) (q (w 0x151c10040a18eae 0x240e01e87469167 0x24463a1874f0d25 0xd6248ac75b0211) (w 0x74a48fc31f10a2 0x16a44f541d38662 0x253640c81089253 0x2da24a8c46114f5)))))) (q (q (q (q (q (w 0xfa4258495b974a 0x110c50584968963 0x1d54223864a92bf 0xf4c44e464b8306) (w 0x1d1c2df874d092e 0xf43a38901007a 0x25143a4464b8c96 0x2d425a489d8c96)) (q (w 0x151430f84810966 0x192c3a485bf028a 0x27ca480c89d0e4a 0x1764184834d0472) (w 0x12d42c3843b056a 0x53c3f9496f8b92 0x10bc447896f08b6 0x1d642a28575066a))) (q (q (w 0x1d340a282e71202 0x2274392802f0eae 0x16fc32587490c3e 0x53e48181830eaa) (w 0x1e643a3878d05a1 0x16fc3a6814f0076 0x5dc283414f97c6 0x6ea168c4d509b6)) (q (w 0x1c1a013c027005a 0xcd42ad41bb8a46 0x1a0c33b86bd1382 0x1516230845d1792) (w 0x2a9c35e8a9714dd 0x22322adc8370d06 0x125c21e855b0662 0x160c2be82190a8a)))) (q (q (q (w 0xf4c0dd87430e9e 0xffa24bc14f0e82 0x270446d807317f6 0x1ce19881d308c2) (w 0x61c5d78223053d 0x104450f86f30476 0x19dc4e0840d17e6 0x1cc484845d1792)) (q (w 0x1d043a1874f092e 0xffe1e9814f0e4a 0x25f41c3832101d1 0x8ec32b81210cb6) (w 0x17642ef85830b9a 0xffc2218521093a 0x1d0c3a783d30376 0x3a60a787250e82))) (q (q (w 0x1d343c685471279 0x116c17785b70bfa 0x18243a3814f0e82 0xc862db878c8243) (w 0x104c2d389eb18b9 0x3a43a981210642 0x1d640a787250e82 0x3172074c03d0e8e)) (q (w 0xf43a380e913ee 0x53c39287410e92 0x15b443640e98eb2 0x153c0dd89ee8243) (w 0x235403941bb87a6 0xf1c2d3841906b6 0x20044368bc50662 0x1fdc3ca895f0376))))) (q (q (q (q (w 0x118c4768b7111ae 0x3a401d85c90e8e 0x1d243a087430e9e 0x139a039c14f0e4a) (w 0x1cc3ab40e98306 0x220c450407381d2 0x11840738b2c81d3 0x6ee3a4814f0e82)) (q (w 0x8c31882a91411 0x272c073810911b6 0x1cc0d687430e9e 0x1d043a48af50376) (w 0x102c55a8757029e 0x1d2409d81830eaa 0x1d5c22387491602 0x60c3aa840b156a))) (q (q (w 0x25aa039c9030e92 0x15c0d541bb841e 0x5c40e181cb0357 0x2ad2107c25909f6) (w 0x180c3a042a98076 0x412190c74d029e 0xd2609b81470692 0x187c190c5b70641)) (q (w 0x1d64410874700e6 0x4821c3c03b06b7 0x1fec1ec837907e2 0x201c20a8419128e) (w 0x1d5c0a284b508b6 0xe1c3a38ab501ce 0x187c2ba87430e9e 0xd6c0a7874100e6)))) (q (q (q (w 0x2b4a090c1830eaa 0xc7401d874711f2 0xfa4367807706b2 0x1d040398121078a) (w 0x338a090c35b029e 0x5144a4437981c6 0x1d5c2e485dd056a 0xd6c090843b08a6)) (q (w 0x486039861f0de2 0x94c1adc81f00e5 0x11f40a284b684a7 0x94c305835b016a) (w 0x128c19040b580e6 0x94e05a874700e6 0x31121a4c34900e5 0x1d04073834904a6))) (q (q (w 0x1d640398747029e 0x94c255832084a7 0x1d640398747016a 0x7dc28240739042) (w 0x1d5a05ac57d0b02 0x24545ee41f78552 0x13bc27a872500f6 0x39c05080730a8e)) (q (w 0x53c3a0803d0e8e 0xf43a380e70c82 0xf6039814f0e82 0x1ca129c0e70b09) (w 0x1d2c09087531222 0x1aba01ec0a1007a 0xec3a38b950a46 0xb5c16c89470553)))))))) (q (q (q (q (q (q (q (w 0x1d3c01e89971136 0x1d4c0a787410e86 0x1cc05085c90242 0x1d0c3a782a8807b) (w 0xb5c2e4889b0553 0x1d4c4a3899705b2 0x1d0403981210f32 0xf6050803d029e)) (q (w 0xf41978c030e8d 0x1cc01d814f0e82 0xec60487468143 0x1d0c3a7837d0d12) (w 0x153c2a8803d065e 0xb5c090875300e6 0x53c3a080a10be6 0xaa44a3403b80e6))) (q (q (w 0xb6403981210ea6 0xec4cb889b05ae 0x1cc0a787410b92 0x1cc0fb81210ea6) (w 0x30e201dc1830eaa 0x25a445a403d877a 0x9440f48a7c80e7 0xea050c263059a)) (q (w 0x232c4b241218292 0xea0a4c23904ce 0xad4042414f916a 0x7de017875f0307) (w 0x7de0fb85310c25 0x1cb40fb8d890f39 0x7de017875f04d6 0xea154cb770075)))) (q (q (q (w 0xe0445342cd859a 0xec17e885c8643 0xbf615a8701116a 0xd26239847d126d) (w 0x1f7445d80d710f1 0x1c7c5bb882f0f0e 0x2b4c063828a86b7 0x20bc0ba81c100ce)) (q (w 0x1ab21c0c71f16ee 0x1f7449780d7033a 0x241c082870516 0x20ec524438182ea) (w 0xe1e38f88b5136e 0x263425584a30f01 0x108c3738147012e 0x170c2058a6d17ee))) (q (q (w 0x9240ed838101ce 0x76e004871f136e 0x14b41788ced0541 0xd6c3b743bd8fba) (w 0xd6e00481750702 0xe06004871f0779 0xfc43148b530715 0x28e41d6889f0be6)) (q (w 0x300c48d8419082e 0x39c3d188dd0322 0xd6c3e383810ede 0x1e4c3ef87d3066a) (w 0x1dc56943818012 0x26dc1dec6e7018e 0xffe38f824904c2 0x25c05f810d0265))))) (q (q (q (q (w 0xc0c49781390dce 0x116c0738cc1026e 0x32413983f305aa 0xec42f98d5c817f) (w 0x187c30587e90fe2 0x20643188a030f72 0x1e4c3ef81090852 0x12ac5a1410d81ce)) (q (w 0x3e402a8ac900e6 0x1ee404b88d10266 0x33c0ed810d0276 0x116c148871f018e) (w 0xc2c3e3892f017e 0x3bc5fb86e70282 0x241ff80e70816 0x277c200405585aa))) (q (q (w 0x1cc05484ab094e 0x2b4c3dc8067012e 0x50418580551af2 0xb2c38f8bf70dce) (w 0xffc16a80ef125e 0x131202ac00901ce 0x32ac61a8b9b0646 0x201419b85a904e2)) (q (w 0x2734601829f0536 0xd6c3e38055184a 0x6b4004879301ce 0x311c3f4846908ce) (w 0x1c7c3f884630f72 0x17c41de40558012 0x2438f88b5136e 0xd1c02a8d108153)))) (q (q (q (w 0x41409c86e70152 0x39c45a89b7018e 0x2438f85bf0ede 0x33c0388ad28153) (w 0x52c5fd80511736 0x137c0d687930832 0x16dc02a40bf81ce 0x1dbc0548213017e)) (q (w 0x1f4a02ac0090b7e 0xe0400481851b4e 0x6841c340a980aa 0xe04054876f0336) (w 0x1cf202ac00900aa 0x61445d815714c2 0x1dbc6768ace8153 0x22d445c80a9017f))) (q (q (w 0x128c11340a98e3e 0x101420387b90dce 0x414020813b0272 0x1c7c05f80d90516) (w 0xd8c1f88b4881df 0x25744e886310706 0x1f7c3e38a5719ae 0x243405f410d8f26)) (q (w 0x33c1458157021a 0x37407780c70192 0x1dbc2dd82a10fe2 0x1a7403d873c817f) (w 0x2922077c73d02ae 0x3bc145410d81ae 0x1f4c05f81a7021a 0x1cf405482e50b7e)))))) (q (q (q (q (q (w 0x17043d440a98ede 0x2ee2054c76f0152 0xbac45a828702ae 0x1ea42de87d30e3e) (w 0x204205fc0c717ba 0x2a405f871f117a 0x23043dc40bf8e7a 0x2b3421140ef81ce)) (q (w 0xc2a099c5c30f72 0x8e409984a3094a 0x2434020840513e6 0x4ce086828b02ae) (w 0x1b9c48e84a700e5 0x4dc09d81390f72 0x1ea407381090e3e 0x1ec5dc87d30b7a))) (q (q (w 0x55c09986ad001e 0x2a405f82890516 0x1b9a099c10d0e7a 0x1c7c09b81391152) (w 0x39c2de87a883b7 0x2ee43e981db0212 0x1ab4203800f00b6 0xa2c0ab82c5121a)) (q (w 0x1cf40548289125e 0x101a007c133021a 0xa2c0078ad50082 0x1cf403d8133021a) (w 0x27423d8134801f 0x31c6a580dd101e 0x55c143828b125e 0x1cf42de87d31772)))) (q (q (q (w 0x3c24680bf0152 0x16e49880aa8083 0x23d406789af140a 0x1ec3c987df0276) (w 0x1043dc88c10f72 0x1cf2020c0a90e7a 0xb5c15640bf81de 0x1b84077c5d104e2)) (q (w 0x1fa431483b10862 0x46408f811d0fe2 0x31ac30780c9019e 0x1f7c084813717ba) (w 0x1ec073871f0f26 0x1cf405f8da90fa6 0x1043d4800f0086 0x13c456e400f8152))) (q (q (w 0x114405184008083 0xb2c12d83088147 0x2fe21b89fc8153 0x23d406789af11c1) (w 0x46603d813b00b6 0x198a099c843051d 0x17dc1d688371956 0x26b431941db8fee)) (q (w 0x9ce0af89a884b7 0x1ff411080fd036d 0x2a0c16b80df01c6 0x892147c18d10de) (w 0x8742aa819114e6 0xae4510421d85b2 0x17745a681d8844b 0xa7410d8cfe855b))))) (q (q (q (q (w 0xaca172c26b1016 0x218a159c1ed05de 0xc8e47482c1088e 0x23a21a3c0090fd1) (w 0x187c59f435b8b56 0xe1e1608c1a8703 0x1821dec9710075 0x26aa1f9ca550cca)) (q (w 0xb2401d43ff804e 0x103633482da8593 0x306c209c1fb0505 0x1540074431857e) (w 0x257c00a400f8f52 0xb0c15d88d712da 0x5622385c910be 0x1563fb89b110bd))) (q (q (w 0x1e6a21bc0090f3d 0x194c20644618012 0x11ce0698644881b 0x11f613f80cb174d) (w 0x2ea224bc84d0f71 0x116c55e44a388c6 0x12e025803a894b 0x31fa253c2e718e5)) (q (w 0x15ec1b0445d88ba 0x3ac19b84188957 0x13162b38b2281d7 0x139e4918c8b1239) (w 0x1e6a282c0190cd5 0x7428245459546 0x156e2e7881a8a0b 0x1bca2b3c8810f59)))) (q (q (q (w 0x51c05345858a9e 0x17360a286c6814f 0xc622f8c8e90f51 0x100457f84390186) (w 0x180e08b882a8873 0xc32b89b517b9 0x39c14e81870522 0x184e1358a9104d6)) (q (w 0x18a2319c42119f5 0x1b321fac5ad07ea 0x126409b813d15f6 0x186c47e87f705aa) (w 0x16cc22385af0e7e 0x16cc396413d8e5e 0x12fc39e80210c83 0x165c1db8d3a8c8b))) (q (q (w 0x1c0c29882510b3e 0x1cf4322873109f2 0x4f609e861b0dda 0x20e40568b271609) (w 0x186c21080ad828a 0xcd460e413d827a 0x1ccc2a485b50e4e 0x1ce42d7873f0b62)) (q (w 0xa1a09ec641027a 0x1cb21dbc1790596 0x4f439d80090b72 0x19062dc873e8b2f) (w 0x18a45d385270d0d 0x172c06680d5169e 0x177442e85df0b46 0x33613582c1169a))))))) (q (q (q (q (q (q (w 0x165c39e81eb0e71 0x17742d187f481ab 0x33622382c1019a 0x55c0bc89d10e61) (w 0xec45a828d0566 0x10145a1831d019a 0x16dc58587330222 0x1cd439480d50c12)) (q (w 0x165c39e848d0dda 0x12946bc82ef018e 0x165c39e86410e5a 0x123421140cd8e7e) (w 0x1cfc06685b9027a 0x35645c803a819b 0x33639f80cd1931 0x44603880d3020d))) (q (q (w 0x182c23c841d096d 0x5e639f80cd0e5e 0x141c28d88750e61 0x107c1fc84c50afe) (w 0x15d425b84b508a2 0xace39d88030baa 0x33439784810e7d 0x8e444483a487f3)) (q (w 0x288c26282b30e66 0x10ec20f854700a6 0x1ca41fc84b50bfa 0x1cb4401873f0c16) (w 0x1cec066872f02f2 0x5e639f82ef027a 0x151c2c082390615 0xf1439f860b0bfa)))) (q (q (q (w 0x3343978179093e 0x207a159c73f05de 0x182c17786d3083e 0xacc0bc80cd0e5e) (w 0x33439781450e7e 0x12d419a89c882f3 0x12cc022841f0e66 0x182c0a2848105de)) (q (w 0x1cb40bc87390e7e 0x33445f872f083a 0xace2db873e808b 0xba4592841f11c5) (w 0x1ccc19a8bdb0e4e 0x107439680450566 0x1cfc066872f0c16 0x182c05681790e72))) (q (q (w 0x1ce439f80cd0e5e 0x2fbc183404582f2 0x1ffc39940ad8616 0x1a22066c739008a) (w 0x2cf444d846905b2 0x17245c88947132e 0x1544514858082f3 0x42c06789ae8567)) (q (w 0xe9609d807700b2 0x33c53889af153d 0x170439343f99622 0x4ec13c8a7907f2) (w 0x117c23287350e52 0xfe602285eb11fa 0x126a23ccabd1005 0xfe61e9813b07f2))))) (q (q (q (q (w 0x1cca24fc43d0931 0xa842df8185131e 0x1c9c17384a5808a 0x1602262c0dd01ce) (w 0x11f22cbc551144e 0x241415c826d142a 0x243ef45a38b92 0x17a630a85e88c83)) (q (w 0x260a1a0c3350681 0xf3c1ac464583f6 0x5bc01d464b8642 0xa1e143803a82df) (w 0xea145c28b0075 0xb1401d42898512 0xb2e165803a858b 0x36a146c28d0075))) (q (q (w 0x35c01d40db84ee 0x36606c803a81af 0xb4a0b9c1730075 0x5d401d42d384ee) (w 0x5f613b817c82eb 0xea332c8bd0075 0x7a401d4669923a 0x19ae4cc803a83d3)) (q (w 0xea34eca670075 0x207401d46cf94da 0x1bc6571803a8dc3 0xea113c2270075) (w 0x1c7401d46f38e2e 0x1c1e41f803a8e07 0xea38bc83d0075 0x2c2401d471d98da)))) (q (q (q (w 0x1d0613b8a588e4b 0x2c620e8c1d10075 0x14b401d427784ee 0x1d0e4ee803a8a5b) (w 0xea3a3ca930075 0x20ec01d460f8c1e 0xece1d9803a8e93 0xea0bdc17b0075)) (q (w 0x3c01d474b921a 0x1ce039803a801f 0xea054c0a90075 0xe7c01d41338266) (w 0x436086803a873f 0xea050c0a10075 0x10401d474d94ca 0x1d3e435803a8083))) (q (q (w 0xea273c4e70075 0xedc01d45458a8a 0x1fdc1d6881a8077 0xd5a1dbc5c90bee) (w 0xa0a3a9c7f90ada 0x1dc1ae475582b2 0xfa43acc6d70eaf 0x1843a887aa8f03)) (q (w 0x12d428c845b0692 0x1b5c21d85db028e 0x23a43ab88e70b4a 0xb0430f878101a2) (w 0x1eaa3a8c02f0f52 0x116c2a38947188a 0x51c28c84b500c2 0x1d5c2d286d70bb6)))))) (q (q (q (q (q (w 0x1ea4160861f11d2 0x1d4422883e3005e 0x37457240618f4a 0xa2c5fb82f102ae) (w 0x1dc47a80c70cca 0x12ec603828a8ccb 0x1d3c081879d018e 0x13440cd843b01ba)) (q (w 0x209c15a814f10be 0x14b43d5879f05e2 0x199439685bb0b7e 0x4dc0a386d700ee) (w 0xbc3d480610e3a 0x1863d2861f0e02 0xc2c18682eb05f9 0x1843af861f028a))) (q (q (w 0x134639687a504c6 0x1e9413581f70be1 0x13440d680610ebe 0x7de11c890e80c3) (w 0x9ac14e8cc511c9 0x19960698d328a5b 0x56443782d70a59 0x271436b452d82ba)) (q (w 0x1e7c0c681410e3b 0x14b43d5474f8b62 0x6343b987a10c0a 0x14b2302c5b10f3e) (w 0x1e7c0c687730f42 0xbb417e452d8b62 0x1eac0fb830b061a 0x6343a786050a5a)))) (q (q (q (w 0x17c20fbc5b10f3e 0x2e8c0fb87a50e82 0x7de1df81ad04d6 0xf4c5878a010bc5) (w 0x184413584cd0f36 0x16c43cf88310a92 0xefe45b81c885db 0xefc2cc81410eb1)) (q (w 0x1ea4628879b0276 0x98c135870111d2 0x7dc39684ff0c36 0x1cb21dfc7a501a2) (w 0xa143ce81f70c66 0x20c42d8879f028a 0x13343d441f7877e 0xbb41df41f783ee))) (q (q (w 0xbb6418885b0f52 0xbb43cd861d03ed 0xa8c513873685db 0x306c5e1857f13c2) (w 0x172444d8947132e 0xee61dc814e877f 0x1b60c5806d0c5d 0x146c2918c0f18c5)) (q (w 0xb7630f82dc8317 0x1062296c14502a1 0x2eda2ccc8a10d42 0x1662302c18d04a6) (w 0x18ce07381af0be6 0x11aa350c9290531 0x17e421586850d36 0x2e6434346858b5a))))) (q (q (q (q (w 0x3ee06980fb0c52 0x162234dc8730f51 0x185c1f786c91386 0x114c60281451326) (w 0x1d7c37a841d1712 0x17043b04589805e 0x16243a0c79b0e6f 0x243c40145898d36)) (q (w 0x1d462df87d28e9f 0x16041bf8711184a 0xca41d88b910afe 0x1d662c480090ede) (w 0x1ee43ac858b0e9d 0x88c2c480090ede 0x73416c82170436 0x139454642138426))) (q (q (w 0x6343504589865e 0x1a8603c87a48b17 0x14aa3a7c5191a59 0xf5436b452b870a) (w 0x28644a44759893a 0x21ba056c615015a 0x14aa111c21f0446 0x73c4d38bc702be)) (q (w 0xadc15e88e48a57 0x4dc135827f020a 0x1e8409b823501a2 0xc2211ac75f0ee6) (w 0x1d7c177823505fa 0x8d40a78ab8846b 0x1e9413186090e02 0x151c3af89330322)))) (q (q (q (w 0x1e942ae879f0aca 0xbf42ff85f08323 0x8d63af826b0f4a 0x8d4154820f03d9) (w 0x15742b281910f3a 0x24da0c8c7a50e02 0x2464107c6d3090a 0x83a154c5fd0b3a)) (q (w 0x98c430420f87ce 0x4244d786b685fb 0x2aac1a5835108de 0x12ec52f8a57005a) (w 0x14643af85eb0ee6 0x2afc36b820f0b36 0x17f422d849b0f4a 0xd4427d879c86a3))) (q (q (w 0xaa427b879f05fa 0x644268879b05de 0x1e9430481ad04c6 0xaa658783048323) (w 0xf1c3438029135d 0x10f45dc88e111ea 0x1b8427887a90f3e 0x1cb43b987a10a8a)) (q (w 0xaa217ec43b091a 0x2e6424c82fd04d6 0x18242fe845b0936 0x1674177813b0ebe) (w 0x182459942a98c12 0xaa617782a90f36 0x116c1078abf0dad 0x1e6c1f18348841f))))))))) (q (q (q (q (q (q (q (q (w 0x182417785fd041e 0x16dc0a4879e841f 0xaa20a4c72d0ebe 0x256a107c149041e) (w 0x4dc36b806f00ea 0x8d40a783090dfe 0x37c17789bb0f3a 0x1e7c0c68bb701c6)) (q (w 0x83c2a3855d0aca 0x1d7c0c8872d0292 0x1e9430487730e02 0x51430740758b76) (w 0x6462d285da8293 0x5742d48a250e89 0x566141827f02b2 0x20942b684e510d9))) (q (q (w 0x10f40a5889703ea 0x2f3c4b682d90886 0x39c23182910006 0x225c43d82f883eb) (w 0x34c23180e70296 0x83e07386048297 0x338203ac0750f55 0x229211ac185031a)) (q (w 0x53c1dc824f012e 0xecc150424f8282 0x10cc06484448553 0x56231801485f3) (w 0x52457084a50e71 0xbf637683b30e96 0x6bc23486b918f1 0x1ccc39c84f10b32)))) (q (q (q (w 0x1c9c07383410d16 0x17242ee838505fa 0x1ca439a80451836 0xd2639787311006) (w 0x39c0a283bd0e4d 0x1bb4366875717ee 0xb541f983518c3e 0x187c4a387f70a8e)) (q (w 0x200c55e872f008a 0xb7c09b84b08767 0x37420e8a17020a 0x2fdc16e86cc878f) (w 0xf1a16ec0dd083a 0xb7623d82dd083e 0x22fc1e3c3c51625 0x100418e835506a6))) (q (q (w 0x187c542859487e7 0x146415a86f1051a 0x1cf44b6885f11d6 0x114c1ee83bb0686) (w 0x1c9c1f9843b083e 0x107420d832f0b82 0x11ec16e85b90e7e 0x10e418e803e85bb)) (q (w 0xf141f285050802 0x41416f813702a2 0x31c20f841d0dda 0xf1c366403f88f6) (w 0x100418e895306a6 0xfc06e841b065e 0x107c39c841d08f6 0x107420f840305ba))))) (q (q (q (q (w 0x264119870a807f 0x3342f582d50ac6 0x11dc3768045028e 0x254c36680cd87be) (w 0x1cc4496831d0656 0x100c21d804515be 0xb7439c89910e7a 0x8ce20e803f0b7a)) (q (w 0x1a6366813900d1 0x33404c8031006d 0x51403483c307be 0x10742de82dd018e) (w 0xf0a01bc233007e 0xc744a986cd0286 0xdc39e8b8908a6 0x107416e8739007e))) (q (q (w 0x2fdc2628738806f 0x79a01fc6cd06a2 0x5e42a882530586 0x1a607382a50682) (w 0x265c14f821f0ba5 0xb0c2348a5505aa 0x1ce430f83b3007e 0xad4394873500d2)) (q (w 0xd0440180e7054a 0x11401b872d0e4e 0x27bc0fe86ae80d3 0xdf4601846708d2) (w 0x1c9c034833701d6 0x1cb440187290e6a 0x2bb2034c045006e 0xfc16082fd03d2)))) (q (q (q (w 0x200c376806905ce 0x1a615a80370e5a 0x19c420a80e705b5 0x336436866f07e2) (w 0x3342628c7f0d11 0x1ca44018045128e 0x7a619a83310e6a 0xfc39c83e9165d)) (q (w 0x7a422d86b90d12 0x17741c281450876 0x1140348c1b0b92 0xcc439a87291006) (w 0xef20f4c0370e5a 0x1bb439c861f101a 0x168c50a83488467 0xb5c15387270466))) (q (q (w 0x1140348145039e 0xcdc394848d1006 0x41a0e7c0370e5a 0x165c1a4834f01a2) (w 0xf6420881cd142a 0x11403485c9091a 0x73601b872d1006 0x1ce430f83e90b0d)) (q (w 0xf6422d803f039a 0x1a40a281cf03d2 0xdc3968803008a 0x12d41f4803e839b) (w 0xfe30f843b08b6 0x148c20b835b0691 0x306c24684c5142a 0x1cb4401804500d2)))))) (q (q (q (q (q (w 0xfc1d941cf806e 0x5140e681cf0e72 0x11403485c90bba 0x73601b872d1006) (w 0xd2432d83370b45 0x28542918551039e 0x11a401f86830e72 0x7343fb85f70d72)) (q (w 0x306c2ee8385028a 0x200c02285c900d2 0x1cd424680370e5a 0x118c23c40378e52) (w 0xfe01b872f008a 0x17da034c45f093d 0x26e431441cd8446 0x27bc4e784291032))) (q (q (w 0x2bbc53c81fd0e4e 0x25044b685dd0952 0x111c09d8abd13aa 0x17242f587290e6a) (w 0x73e01b872f008a 0x50437680ad0e71 0xb220f4c7570d9a 0x1bb452a82e105d6)) (q (w 0x8ce0e7873d059a 0x1b3445f83a500b5 0x7a42e087270466 0x1cd41fc87390a2a) (w 0x1cf401f872d0e52 0xdc397813b039e 0x4f439d4037808a 0xfa40b04037806e)))) (q (q (q (w 0x11633f833e807f 0x15242cb8b870a2d 0x289c10a851680b7 0x21bc026880a827b) (w 0x11632c804482c3 0x122c408853d0bc5 0x51436441cf859a 0xd5a0f4c61708a6)) (q (w 0x12d41e28cbf1afe 0x9dc3e88335194a 0x114c1b783650f4e 0x7a4210841d0c2e) (w 0x11fc69a4215828a 0x85400487570dae 0x7a420e84530c2e 0x1fec3d341e9828a))) (q (q (w 0x8ce53484ec842b 0x17dc2fd842d08d5 0xa9e3ab86de854b 0xb263ba85b11905) (w 0xb762298cc90041 0x185c16e81f70f4d 0x205c4088ce483ef 0x185c24684cd0e36)) (q (w 0x17a40fb826304d6 0x14dc2f041f788a6 0x115420e83ef0eea 0x16cc0fb81e90c2e) (w 0x185c2e641f783ee 0x10741f788331a5e 0x15d40fb800900c2 0x1c1a0f4c1e90c2e))))) (q (q (q (q (w 0x21040fbc61708a6 0xc036865a85bb 0xb640e6406d8522 0x1fc03e8790839b) (w 0x1a3c17142df806e 0x11a41d742e38d0e 0x2e8217ec7f90aa6 0x9bc0ae81591356)) (q (w 0x9fc14185a904da 0x37c071862282b3 0x1c44d780aa81c7 0xcde08581051282) (w 0xd0e14483fb0bc9 0xda1a4c60d0bc9 0xbb43af435191ea 0xd241a9c2cd0b6a))) (q (q (w 0xfec176866a8693 0xd242da8cd30ebe 0xd4606883508693 0xd4c1a8834303a1) (w 0x13343cd860d0276 0xbc3af41d18692 0x30dc3cd434985ba 0x10ec0e887a5099a)) (q (w 0x1334315879a86a7 0x15241a985e10a32 0x7443d285af0f56 0x74630885b10f3e) (w 0xda1a9c9a10b35 0x5d401b41cb8396 0xd6e54d86e882eb 0x7a108c3d30421)))) (q (q (q (w 0xb045be436f9536 0x71e0e38036870b 0x2eca151c2a314c5 0x174a1d2c4870906) (w 0x84c65543af875a 0xeee1e98a0c8767 0x297a1dec5b10f3d 0x1f521e1c5270642)) (q (w 0x1fc43f587c9141e 0xfce004875e878f 0xdda1fcc32f0b15 0x12a1bbc47108ee) (w 0x10741c04403910e 0x2f743ad8c668703 0xdc6d4807b0212 0x107e35d80e70632))) (q (q (w 0x7c1e2807706b1 0x10ec30f8269095e 0x107456385190bb2 0x172418c831d06ee) (w 0x1ab43598327076a 0x16e41d583b5166e 0xd841e2838086ef 0xddc27d8037063a)) (q (w 0xb743604377876a 0x187c2e64381805e 0xddc196841d076a 0x187c0a2809e86ef) (w 0x6bc2cc82d508b6 0xd0407c870d09ee 0x1b040f183b501ce 0xda4360841f0d76))))))) (q (q (q (q (q (q (w 0x1aec11486ad0722 0x32ca04fc31906ee 0x251401b80f9885e 0x1b0c21780368453) (w 0xc74114809e8873 0xed418c83770d76 0x27c21a8722813f 0x27e18c83910712)) (q (w 0xed427d84f10871 0x3e437a4229863a 0xc6418e8037083e 0xddc35d83810d5a) (w 0xc640aa83ab0256 0xddc35d8229076a 0xed204fc09f065a 0xd946d040f984c6))) (q (q (w 0xed407c832d1aca 0x1b0c52f851903c6 0x1854354831d0632 0xdc18c871f076a) (w 0x1aa418e86c30806 0x27c36286bb0b72 0x13dc395803681f3 0x270c26382b5059a)) (q (w 0x7c18e861504ce 0xed407c832d0912 0x27c36286a9063a 0x18c207cc3190e3e) (w 0x42c1b180df0052 0x152034c0690212 0xce403484950926 0x2cc033835506b2)))) (q (q (q (w 0x16e436086b30282 0x274418786a50b82 0x2aa46b28a5f0a4e 0x99419683950976) (w 0x1b0c18e8489003e 0xdc04f86c50d52 0x2bc43618403076a 0x27c362831d01f2)) (q (w 0x7a02ac6bb0d52 0x20c1ca848901e6 0xed40d6832d1aca 0x1a604f86c5063a) (w 0x16fc35988490d81 0xcd438685b709ee 0x504059806706aa 0x1a401b82630632))) (q (q (w 0x7c1ca8d65076a 0x27c362831d0912 0xc6202ac055065a 0xed402a84f90992) (w 0x16d43c186c080d3 0x16c43618069006e 0x1b040fa86ba80d3 0x34dc28c85bf0b7a)) (q (w 0xeac0cb83b51a5a 0x27c36280550632 0xa3415a8b7c81e7 0x1b14063851901a2) (w 0x1b1207cc3ab013e 0x1c8a0fac09f088e 0xad40fa885f0b72 0x7d618c83ab051a))))) (q (q (q (q (w 0x10f42e5812f0c7d 0x34c31886b106c6 0xce41e681f50196 0x228c1b086bb0666) (w 0x2b1c27d8037085e 0x31c07986c301f2 0xc3c3528197076a 0x12fc04f86c5063a)) (q (w 0x4aa079c31900aa 0xda07cc15509f6 0xeac1da80f91a7a 0x27c36280550632) (w 0xf042b940f381e6 0x1854133859b13be 0x12241b0801f078a 0x276401b85b90106))) (q (q (w 0x1c7c1d08ccb0a62 0xeac18e83b501e6 0x15418c81e303ba 0x1a43c8809f0d8a) (w 0x1a627f84c880ab 0x1a9409d80d1066d 0x1e444ec8859061e 0x1b141da86f900d2)) (q (w 0x12a04fc6ad0702 0x154245802106a2 0xe04362813b006e 0x27e356809f01e7) (w 0x276438d806901e5 0xed404f87230b72 0x2459a40698d5a 0x27e35685af0f22)))) (q (q (q (w 0x1a94068833707f9 0xc12079c13b061e 0x209c01b804b04a2 0x1b141da861500d2) (w 0x3e635682cd0702 0x1d0c0e7804b006d 0xed407980f90c2a 0xe04362806900aa)) (q (w 0x2435d809f0d66 0x39c38240f38d5a 0x1aec23183350832 0x27c35980550a4a) (w 0xdcc07987750592 0x1b14034836706da 0x334a04fc6ad0702 0x16cc35d80210686))) (q (q (w 0x27c06d82cd12c6 0xdcc1b680f30eea 0x1ab430a806906ce 0x121c5944021876a) (w 0x27e23d83a480d3 0x18da050c6f90141 0x143c60840f386ca 0x4ae2aa89bc81f3)) (q (w 0x2ea07fc0ff02f5 0x143c43640bb862a 0x5562868662825f 0x4f2053c3ef014d) (w 0x15442c2413d8432 0x62e286818a82f7 0xbf2039c30100e5 0x12ec02341cf8676)))))) (q (q (q (q (q (w 0x77627f8036808f 0xda0f1c255006d 0x96401b41f584ae 0x5be0b780368433) (w 0xda114c249006d 0x98c01b424984c2 0x95627e803684a3 0xda12bc4fb006d)) (q (w 0x13dc01b425989ea 0x98e132803684c3 0xda126c24d006d 0x6f401b424b8496) (w 0x1fe03f8036837b 0xda03ec07d006d 0x66c01b417382e6 0x6760ce80368337))) (q (q (w 0xda0cfc19f006d 0x68c01b41a5834a 0x5c60b880368347 0xda0bbc177006d) (w 0x68401b41bf837e 0x70e0e180368343 0xda0e0c1c1006d 0x6b40d440378392)) (q (w 0x5fe0d6817e8353 0x14220bec1ad02f9 0x6b428341c9835a 0xb260d6850284cb) (w 0xe2a041c1ad0105 0x14340ed41ad8a1e 0x1b1406d892c83b7 0x100420e86c485fb)))) (q (q (q (w 0x1acc4b6843b088e 0x55c26d85190b72 0x1b0c2e086c11772 0xed402a825709e2) (w 0x344c5dc43018042 0x1b0c18083fd00aa 0x5d426c43158b7a 0x146402a83850633)) (q (w 0xc041b9836d0172 0xc5418c82fd0042 0x5f217ec30100aa 0x82626a84d90412) (w 0x1aca180c251006d 0x18241da43158d2e 0x843628447062a 0xcb60a0836e862b))) (q (q (w 0x94415a88110606 0x841da86b310be 0x12c0b786090d8a 0x111c18a86bb05fa) (w 0x843628153076a 0xcee12b8318862b 0xa821a1c96d0d65 0x821a8c2e70346)) (q (w 0x20d420443598646 0x1b1420e805501b6 0x2b5a06dc02106b2 0x10ec42f86b30b76) (w 0xc2a1b3c0d10582 0x57c173836d84a2 0xed442e82830d82 0xb9c59d86c086e7))))) (q (q (q (q (w 0x36e06d86bb05aa 0xc2411c8bcb04a1 0x36c1da8373056a 0x5f42c784da86e7) (w 0x976128825d0412 0x163460d84350d65 0x55c26c84db0a32 0x97418482b50506)) (q (w 0x15406d83730d52 0x5141da861f0042 0x36e010836701a2 0x36e06d83590d89) (w 0x2e0212ec1dd0b8d 0x51409a84df007a 0x1b0a1acc2d508f6 0x3741ac83678b7a))) (q (q (w 0x10742c443598212 0x17dc2d4847b09d6 0x1acc1b382990b4a 0x1a1214cc3590b72) (w 0xeb42de86c309c2 0x42406f82950bf2 0x102c01085c9132e 0xc6c14c8359091a)) (q (w 0xe64048429987fa 0x51c25a830d0166 0x98c1f480670c3e 0xa6403d8077003e) (w 0x134a14cc47b076a 0x107409c801f0c3e 0x1b1200fc3b50532 0xcda14cc01f0276)))) (q (q (q (w 0x217c15a828d018e 0xc3c18a86090d66 0x36c22383b50d4a 0xc56010801f0d8a) (w 0x1b14010832d0619 0xc361da8251003e 0x214418682b51439 0x1a94187833b0d52)) (q (w 0x111c2058055076a 0x36c010801f0d8a 0x6ec26d430d8746 0x54c13381410166) (w 0x12c17e836f0106 0x1541da8021061a 0x36c00f86c50816 0x126424e8315078a))) (q (q (w 0x111c2e086c10532 0x7e00f86c50042 0xdb20a9c5b70d65 0xb54362861f028a) (w 0x16fc36081af1092 0x1aec1da826102a6 0x296c1ba4153803e 0x232420c85f307e2)) (q (w 0x2a1c19a80e71802 0x20a435f41bb8976 0xcd41ba846f07e2 0x2dec5fb42999472) (w 0x1dec1b8868f06c6 0x7941ab8ab30532 0x2a8444f81bb0d82 0x65c352830f066a)))))))) (q (q (q (q (q (q (w 0x840a986c30976 0x1b020a9c01f0d76 0xdc461841bb8b7e 0x1f6451c81cf05fb) (w 0x247c0dd86c30976 0x1a941878ac500f6 0x54c00f86bb0042 0x28ac14f41bb8d52)) (q (w 0x39c0c689bb1002 0x7c35d815308b2 0x332186c3b50c12 0x225c4af87950752) (w 0x118c5e788ed16e2 0x2a8409740cd8b92 0x119c10f85a9062b 0x2e4c14f829b08d2))) (q (q (w 0x840cb830f0562 0xc34359820f01ce 0xa6e0a9801f0d76 0xcc42d383f10629) (w 0xc3c2f98419082a 0x1aec0738021032e 0x25b2158c2d9003e 0xc6e29383158892)) (q (w 0x2e540d9815b13e5 0xb5c15889470636 0x1acc107829b05b2 0xc3c0a981bb061a) (w 0x7c35d80210d4a 0x4e421941538d52 0xfb41b8868705c6 0xdec09685bb0d66)))) (q (q (q (w 0xcd42178a3906ae 0x1a9418785bf0d86 0x8403d84bf032e 0x15406d81530676) (w 0x56e00f86bb076a 0x101c2db843b0685 0x1b0c0638c5b0a32 0x56c3608da917ba)) (q (w 0x7c35d81530676 0x841da805501b6 0xcd40888b9a803f 0x14d4696402180a2) (w 0x7d403f80b280ab 0x263c3f440898112 0x16fc0c2861f0fa6 0x10d4150825b0fe2))) (q (q (w 0x114417387a90e3e 0x22404c8ced1902 0x2260a181df015e 0x36e08a84750261) (w 0x1f4c30f89810fd1 0x12043f885bf0616 0x7b4089813108b6 0x1ab417380db0112)) (q (w 0x25c38f807f19da 0x50c05980af012a 0xd401884068113 0x2cc04480830166) (w 0x112c0a180af012a 0xc60a180af0132 0x20e299832709b9 0x94430f82570b3d))))) (q (q (q (q (w 0x2666bf89268113 0xd9405c40af8dca 0x263205cc39b06d2 0x1c6c26d81bd02e2) (w 0x2e4210839b064e 0x7c2eb813081b7 0x279c1698095055e 0x23c1c7832708a2)) (q (w 0x6fc0b888110606 0x1c6c26d82d1037a 0x12b425086170172 0xc9c1cd838f0112) (w 0x4c205cc42101b6 0x10d440887ef0996 0x101c06180c10e36 0x14cc29f801f0fce))) (q (q (w 0x2cc1ce807f00fa 0x1e9c0a3824907ca 0x108422883270ae2 0xf8c29980888183) (w 0x2e40ba84da8113 0x2e61938451073a 0xda405c8cbf015d 0x15c43d387d1066a)) (q (w 0x2243f38451064e 0xcd405740b98842 0x1bdc06087d10187 0x2243f380b90a76) (w 0x114419385710f4e 0x6a2044c4210fa2 0x261409a82a9012a 0x19a43a584a1197a)))) (q (q (q (w 0x1f446d4876d0e36 0x136205cc1470842 0x260c3f740338066 0xcc05984350472) (w 0xbc40a380b90412 0x1f446d4876d0e36 0x2bc21085710f4e 0x1bdc29f87e704ca)) (q (w 0xcd428c8533071a 0x2246d4876d005e 0xc9c2b887a70fa2 0x23a019c42108a2) (w 0xa1a01cc4db0072 0xe4103820b0eae 0x2bc3f383e3073a 0x1e9c3e883350dca))) (q (q (w 0x108422883270ae2 0x5f405c40398066 0xe7404682f109b6 0xcc01c83e50116) (w 0x1c6c0448da90eda 0x114419385710f4e 0x312019c4210fa2 0xf244e040398cf6)) (q (w 0x206431886870cf6 0xa82044c07100d6 0x23e4140408b997a 0x13640ab8d4704d6) (w 0x23619382590632 0x101a047c8eb0ed9 0x1db404687a70ad6 0x15c421080330b7e)))))) (q (q (q (q (q (w 0x224a019c451064e 0x169c07388c909c6 0x30340268a4c811b 0x2eec0b3810704de) (w 0x2be47d807b02be 0x126024804f020d 0x237a059c2e90615 0x101205cc25902ee)) (q (w 0xf409a40c18656 0x8640e5403d8836 0xb4015822081b7 0x45632989f48227) (w 0x1052098c2b90455 0x31e20a1c417074e 0x1ecc5734153960e 0x24e42fb8813128e))) (q (q (w 0xcf20adc5c90976 0x5bc0e5415f88c6 0x59e0ce805703da 0x22c20bbc7570dd1) (w 0x4b414c417d831a 0x794550889f06ae 0x139a0cbc4bb066a 0x51c05441a9828e)) (q (w 0x1f4c6d4876e8153 0x6fe124830a8377 0x2020f6c8eb0fa5 0x59c0e141f5833a) (w 0x64009801e840f 0x661ee8013803a 0x1b1c41c894f0025 0x82620e8145003b)))) (q (q (q (w 0x2baa00ec41d0039 0x1fcc2d583f10cca 0x20e423f80128417 0x1560b88054841f) (w 0x13c404188df0121 0x1f1c0ab83e90062 0x313405782830dce 0xc2415a80d10eae)) (q (w 0xb9c00e87df0f26 0x69404040318ede 0xcec0e581c3006a 0x1f0201ac26102ea) (w 0x6144ba409183e6 0x86610f8bac82e3 0x9608980251349 0x172c20a814308d9))) (q (q (w 0x36e0b780da8227 0x9e20a1c1f90bbd 0xf4c66f422b8276 0xa6e1488003004a) (w 0x984126819f006d 0x1f407a8064849b 0x18a2032c345034a 0x8da002c64d000a)) (q (w 0x67c17b80970496 0xe4c55240978ad2 0xaa660987208497 0x50a157c09103b1) (w 0x1b64f9806d0316 0x2da20a1c8450fa5 0x21c407180fd0c86 0xa74138811481c7))))) (q (q (q (w 0x1a640894115853e 0x62e06484328227 0x7f62ee81fd0bb1 0x9c603e807f0769) (w 0x7a158c44f0025 0x4600d8011002e 0x159a00bc3230ec1 0xa2c15a815702ea)) (q (w 0x326a00dc0d70e92 0x58414d42d1827e 0xd5214dc9cf10de 0x53c18142d39032) (w 0xbbc1248141012e 0x26bc44940978022 0xbc6469860085d3 0x191c0b642f78852))) (q (w 0xc36525863c82db 0x4a187ca7710cd 0x88c2fd432b87c2 0x152414d432d85b2) (w 0x264a19dcb3d05ae 0x2d8c154433d8336 0xd0e4d7894c8553 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,982955222011022847953982242820),(4,16979533911),(5,17047003262),(7,1135024762164027444),(8,163),(9,14631420108),(10,572025878663061570),(11,1008906380478169141),(12,1085491219885859020),(13,67705269804188986662879272),(14,1153054010859249824),(15,9798992004),(16,1764745442952505436583216841670674),(17,2147663877),(18,508960087898234885),(19,37936372719621),(23,16980385975),(24,348491019297540922223265813671770998612009),(25,1031448024290271352),(26,72846304058964542944084008),(27,1044931881714384936),(28,1837523628246237188),(29,15369347124),(30,69521425955105634350530710),(31,9445818456959444811921),(32,1085494519158644788),(34,2150187984959095424155178775380034),(35,56631627087879),(36,4764893191),(37,1026874047126208553),(41,68727060791341),(42,1085494519158644776),(44,6509740049),(45,572019281995890735),(46,1139543211641258146),(47,999917878961823879),(48,1013427571419430965),(49,999917878961578119),(50,1040449721154461736),(52,118761685901447),(54,1393950400152149279982808312818923228065054724),(55,2751725573),(57,77681158607043987395117108),(58,117656200806486),(60,125901665017873),(62,79723788034088),(63,79723788017704),(65,1085495068914720932),(66,4026982453),(68,2292174758727433505135374113062921),(69,9150440845105593090168),(70,463925193283657781),(71,1116992771535601717),(72,62127776178221),(73,127558718357613),(75,1148544908303695912),(76,9150233644884560494609),(77,34156065568772145859969028),(79,122609976574048),(80,139104395599924),(81,1153045214162165920),(83,9445872500154570563729),(84,9445746380120664449076),(85,119688342092277902438055968),(86,139104395477152),(87,262473816140659328914825748500),(89,1153061704621752480),(90,279807698249605407915045617680),(92,127008962027560),(93,32040039488516880866050069),(95,47832447131655),(96,125908578107525),(97,9150233644884560765015),(98,1459221259547115524),(102,2576175538527417607283763155845175),(106,12617556020),(107,10000425012),(108,10000310324),(109,8892375573758436868136),(113,247607957162475754192420134933),(116,38387195238944507204919318),(117,51682885427207),(119,571990141984759834),(121,1085494519159013581),(124,38085258954455229361668140),(125,144295842370696156140246871918623695454214),(127,8855482116398015103028),(134,1134989028707237940),(136,3556950021),(137,970583076575296010303868387350),(138,38085074275327716654104598),(139,1769950940997263366),(140,4685950429613470965801),(144,1148550407003570228),(146,572024229395554336),(147,1121528813736173784),(149,572013784303329327),(150,56630687965263),(151,277332120254960645426268094510),(152,68723436593172),(153,8560320693825529217076),(158,69825900978223),(161,9298194909237321531433),(164,132506251968564),(165,38386973832958183658029077),(166,29140346839060),(167,103915527094324),(168,1013430876867526816),(169,11419342040930033483032814816905422287905889902636),(170,277331515718263861816842534956),(172,2292174759633242354063866572644372),(173,21104029996760417836154294109888528428),(175,572013784035155975),(176,34088551882759),(177,69826572460119),(178,567510184340676663),(179,574460399773034631962852491304),(180,10773132750418941878293),(181,10773348923201055662084),(182,14905419600110310170628),(183,95118829191208),(184,91816603738199),(185,90718635196456),(186,125905154768936),(187,139647641436213),(188,314474553079809161883411824695),(189,314474553079813667132507963450),(190,495452588020785193),(191,1026915284114505769),(192,68726724763669),(193,12684025909),(197,14647106643979600658453),(199,47832447229993),(200,68726724984883),(201,60480052191239),(202,459414994439020584),(203,311998672964313385240023810102),(204,10847144912193109417990),(205,100617059360808),(206,96218475716648),(207,127005338427432),(208,100616522227752),(209,127005875298344),(210,127004801294376),(212,9445881507350200852532),(213,1035927981531652233),(214,2555860942179922658157416654684178),(215,8560329651539981877303),(216,7181475876),(217,68726255132717),(218,463926289976598566),(221,9298194941127789568041),(222,128104984256552),(223,1153025968950091816),(224,792724804889280552),(225,1044931881714614312),(226,127008626180150),(227,1044926384022028328),(228,1117024664621449257),(229,1044931881580167208),(230,572024226576769071),(231,572025879065714767),(232,139104932773974),(233,53332153065480),(236,4649056922774018572332),(237,172884214057994751550442673791004609822764),(238,136905372803112),(240,68727060832288),(241,11879686184),(242,3800470679780835377161),(243,262474118076930293647676858374),(244,1139543211975827509),(245,8389533793),(246,1135033556780113973),(250,6457112606110146134056),(251,16980385844),(254,68727664771117),(256,563012083211083824),(258,140752589291685),(259,574460399773021121163970379816),(260,140753663434967),(261,2150190462048136699010205729857577),(262,572019281996005463),(263,9445746398265492471968),(264,131951059804241),(265,4686031507602916499503),(266,9150548896857805537302),(268,274854727395639739822861770758),(270,572013781216280623),(272,30240126828564),(273,61026586763311),(274,68725651234869),(275,140748361179188),(276,11879702568),(277,7584096333),(280,9372081028500401430560),(281,67103352950386161659199511),(282,614090199131996715687700930599),(287,4612235482323690332168),(291,572024229798355023),(292,11879456808),(293,1135039063399112893),(294,1085494515534463016),(295,8154397733216836526132),(296,16174686248),(297,572018181410316326),(298,136904835899432),(299,132506789388328),(300,128108608659496),(301,1153025970695061649),(302,1153058409979510824),(303,77380587593332631719485585),(304,132506789404712),(305,132503030603816),(306,1117024664621465641),(308,1085491220020134033),(312,1080944184649654312),(313,68726255165481),(314,463918594536169494),(315,139103723774005),(316,62128917159968),(322,77377155985465733974646885),(323,12617809972),(324,12617678900),(325,11007066164),(326,103365100077108),(327,38387305946415151916163113),(332,2555860939762476887834575279505412),(333,34155917976787563340800040),(337,69826370838587),(338,105785695184723516353790014),(339,9664553013),(340,168798831569546042090781371160463501901870),(341,563009333156831302),(342,2555893131946080440841698588114990),(343,38085332759447022556651566),(344,139103053660364),(345,572019281391910959),(354,12685107252),(356,1080992019110461481),(357,12684992564),(358,16980090932),(360,6509723665),(361,1787967539537002514),(366,16980385847),(367,9150242665829321605160),(369,18611342124023834695230299157373141008),(370,17614360195764928077464281604348329988),(372,14647012062340917280772),(374,1121513960731238453),(376,1823994136660017158),(377,77380661375799826956157078),(378,118478530806414892184436742),(379,222655534260256),(380,15091224629179664637984),(382,1416241616946128259159331978041594020624482310),(384,1085495064686297128),(390,212945636025533066603860738052),(391,1002769819385372382694862241824),(392,123314603001751481291939888),(393,4685981958111276490793),(394,69827377856589),(396,1044961020785098792),(397,69827377799245),(400,68727664648261),(401,8389402677),(402,1459221259950268420),(404,68177841807427),(405,1085487370991141009),(406,572008833413980207),(411,38387305919393554151768084),(413,38387564173806737794965544),(414,9334903782243128590376),(415,12027736550504988786756),(416,69825901289527),(417,14647012062339507830788),(419,1080932088410931287),(420,139103322161238),(422,504463087085592613),(424,127005875159080),(425,633898146602546530435076145214),(429,1143993478646046817),(430,3556909064),(432,5369266217),(433,15053020595190753755202),(437,140749770719392),(438,1153054008509988904),(440,69825901322327),(444,3691151367),(446,69827377602630),(451,69827377856565),(459,1153018267469013045),(463,103365100068916),(471,33854018585813373099032620),(472,69826572378191),(473,38387970114800438842490927),(475,2576175536713659888931101622157374),(476,7674764372901878702132),(477,4686036006804967432289),(478,136903559790678),(479,38388006967750141965844546),(481,563017030543646797),(483,76776087785532471915823172),(485,140203168415798),(488,508967237811183693),(492,69827377741871),(501,110621398517234025747955790),(505,1139528365683712054),(506,982961267046061886760135213060),(507,1751949738842415122),(508,896272954856759337),(511,17614360203194986275473738957488185362),(518,3910993502292410744876),(519,1117016417478754424),(521,490925348289355796),(532,3691249671),(535,56630687858729),(536,572025875709927444),(537,14647106643979600658450),(538,140202833838288),(539,1139537163924217958),(543,8276203600957061104902096953032736),(550,37480722248663321169739820),(558,53332421566486),(560,1139533865389334624),(569,262470492037476332792856092678),(574,247607957346947703477348139014),(580,6510116881),(583,4685981958108659130390),(587,138555176222816),(593,9187298257172228137014),(595,12282282119),(597,508966685840384041),(601,17114734799),(606,213861857525859),(611,77380587593332631518183569),(614,16980582625),(615,262470492369526738817313480736),(616,1013427571419430952),(627,9445881472715450359860),(633,283753167957860360),(645,140754603065569),(655,572019281996062765),(661,110016861775403971802210345),(662,123709823836368),(663,13429788191944442740780),(672,10847149437785720930344),(673,1135039063399170220),(683,13503521126143398363182),(684,13503584177088541343790),(685,2576170584953502769928000296812610),(687,123157584068704),(689,1013423728363749521),(694,69827377619015),(695,131957436235919),(707,633893310382759229058416877628),(712,125908712800453),(715,572024230469304367),(716,70126220505419381507285014),(738,68725986926624),(755,572019281996030039),(756,139104395952301),(758,1000293939306824141793743487026),(759,3173137251242355195924),(769,2068969204282341653213843757899782),(777,37782842964545845244370985),(780,171521090464356158835883649262087309901865),(785,1751936540138848260),(786,103366375375008),(787,1769950938648330244),(788,1787965337157812228),(789,62129789829217),(790,1751958533056086060),(791,1823994134176776196),(792,1842008532686258180),(793,8560329651541592694839),(796,141295700902000),(797,3252503),(798,25994340335139282386731012),(800,68177841971287),(802,4685981958108189401125),(804,2150175607069896729350564233797636),(805,563017031214538760),(806,3252519),(808,3350823),(809,1769972931565568044),(810,14352044320389790793794),(811,1783483730447679532),(812,14499618272979467206722),(813,1819512527466643500),(814,1842030525603495980),(819,14794766178158820032578),(821,16979755060),(825,309519165886922851918186823735),(827,3252549),(828,3318085),(830,3187015),(832,56631425687559),(833,14942340130748496445506),(835,14610298737421724516418),(836,21104030014092484674631916113218715694),(838,216060880781411),(839,2271892347914856037619194541916176),(841,4686036006805168758850),(842,9999556640),(845,138546787303478),(846,16979886132),(847,3318111),(848,8855468597348768489489),(849,3285359),(851,508960090381574231),(860,68725852823612),(869,797206960617086993),(871,125358822285364),(874,105015575674934),(880,140204712886324),(885,727941992360327176379422801926),(887,3763527634444456624148),(889,1153046855643725840),(893,67625804152854),(894,8892267504412428337297),(897,1153053453518798864),(900,91815059841077),(903,69827377766487),(904,307042076661112988414421516332),(905,8389361717),(906,125907236061293),(907,896305396288897076),(908,126458266435638),(910,7895855044022208110630),(914,139104932823092),(923,123159731503158),(928,123151745466422),(931,127558717841460),(932,12617670708),(933,15369019444),(934,140754468831284),(935,1085494519158571117),(936,138550747037798),(937,69827377618952),(938,270245117720600596),(939,434193),(940,7895855035226518110240),(941,69827377242133),(942,2150098844208105591415721020260358),(948,636374026570292702559656329352),(956,8855473039376483336224),(957,824228557710172247),(958,4685981960860659458085),(962,130300651741281),(964,11252991316006586122306),(985,56631426015279),(998,53332152868872),(1004,463926292795170823),(1008,47831507435527),(1010,62128782958640),(1019,69827377741886),(1020,69827377635407),(1021,56631157776406),(1023,572025879736934462),(1028,56629546967087),(1031,138549270642784),(1032,12819202210),(1034,140204712886460),(1035,136350247354464),(1036,218257487446025),(1037,262472306053458114634320543810),(1041,16107004001),(1044,123616465476733269268643844),(1046,4058747614811174461495),(1048,16711139414),(1051,262470492037476332793191841836),(1052,1153045214363582624),(1059,140202833264782),(1061,572010484829126688),(1063,9371981886633818906665),(1064,68726255394893),(1065,69825498669118),(1066,140204712927420),(1067,572019281996005438),(1069,69827377766453),(1070,32989040254996),(1071,69827377725500),(1074,572010484829143110),(1075,62128917299232),(1076,572019281593294880),(1081,138552894521398),(1083,572019281996038231),(1086,68725986951200),(1087,32989040255012),(1090,76170812710020874381303895),(1093,62128917282848),(1094,62128917102633),(1095,5369282601),(1096,6778429445),(1097,30240126844950),(1098,572025879736737840),(1099,572010484829044791),(1100,72542264363739312596639814),(1101,563017031214809165),(1103,6778568709),(1105,4698177577),(1109,131949919002691),(1110,127558718095429),(1111,7584096323),(1113,1076429038002413616),(1120,6509895702),(1121,69825297104947),(1122,104465417109565),(1123,6510329948),(1124,47834259308599),(1126,18777495616066588343973959022728495108),(1127,104466222547089),(1130,572025878931587117),(1132,563003286044237904),(1133,47832446869511),(1134,47833453879334),(1136,2751725590),(1137,1148550411231920273),(1140,8389042226),(1141,8389058613),(1142,572025878663061551),(1143,47832447229984),(1144,572010485164728352),(1145,53332622442513),(1146,2751725588),(1147,999903581619470359),(1151,123157584265312),(1154,563017031214342189),(1155,222655533981702),(1157,2150170654704944627616123445100548),(1159,3221561382),(1161,127558718095469),(1162,572025873629356040),(1163,1153060605110010001),(1165,495452589698629654),(1167,68726255362056),(1168,7181492294),(1170,7181353014),(1173,572024230469492830),(1176,53331481591816),(1177,60480052568102),(1178,140750106149009),(1180,314470321470415540720478142508),(1181,7181492262),(1182,495452588557656105),(1183,1787965339506745350),(1184,6510190624),(1185,454892702778163205),(1187,69827377872990),(1188,1153054008375787680),(1189,77380144799411771631329440),(1192,53332153065504),(1193,7583858705),(1194,1153061708514443439),(1195,8781505959783715618961),(1196,1139543209158131872),(1199,563017030140936269),(1200,990873288660639780),(1201,1153060609002873020),(1202,463901001410486280),(1203,572025879736934494),(1206,69827377856604),(1210,60480052453414),(1212,88859811120683203371794438),(1217,572019282331623472),(1219,62129655119889),(1221,13429734148748914237484),(1222,1153045211477541026),(1225,139100905914530),(1227,69827377872958),(1231,563012082606710825),(1233,9445818456959042035872),(1234,62128917086216),(1236,8389042212),(1239,1787965339640979460),(1241,4685981958111746252841),(1245,495452590638030889),(1247,7584178224),(1251,1153061699252314167),(1252,14026326024),(1255,4161200147),(1256,56631627382820),(1257,136353871233078),(1258,69825498669088),(1259,12818825270),(1261,572019281593229374),(1264,68726725271643),(1265,999917878962077719),(1269,463924642386993193),(1270,463926291654434857),(1271,2576128490155799620174094440783916),(1272,1842008535035191302),(1273,3221561380),(1274,1765480327390117934),(1276,572019281996062790),(1277,69822679752751),(1283,7584178256),(1288,138553766846531),(1289,16912310332),(1290,572025879736918076),(1293,8389484636),(1297,8389361723),(1299,69827176046639),(1303,140750106321072),(1308,6912925715),(1309,33853833920188962826453008),(1310,486444287844851717),(1312,118209714831414),(1313,2576143350271125651360332959236112),(1315,5839020053),(1317,2617507847),(1318,2068969203979667413389927084244996),(1319,548905),(1322,1153054008510218385),(1323,59380540940324),(1325,56631426277455),(1333,125358822293636),(1336,262470492037476332790708486148),(1337,56628540219439),(1338,68725987065888),(1339,122408425186410819356295234),(1341,53332622827552),(1344,1010196854899879905402200621122),(1347,60480052543575),(1351,1144032512986611838),(1354,9371765713852376473653),(1356,60480052568151),(1357,8389402641),(1360,68726255534157),(1362,1135039063399170237),(1363,68726724984891),(1365,463924644199129120),(1367,463904850171019311),(1368,17614360195764928077450771906454241284),(1373,68725651431484),(1374,8389402718),(1376,453136229485999194528797089862),(1377,51133398310982),(1381,9371765713852779126825),(1384,62129319985231),(1385,47832446959624),(1391,572025879736918108),(1396,7584096350),(1397,262471701406067351385574752260),(1401,7583875089),(1402,563003285842878496),(1404,5839020087),(1406,136904768757976),(1409,6509994006),(1411,563017031214538822),(1419,311992929976338370547801489474),(1423,37782842991578438863134766),(1424,5839020054),(1429,47831507533831),(1432,16710942774),(1433,1153061708313141438),(1437,47832917008437),(1438,69826370822199),(1443,91818885718148),(1444,56630687973398),(1454,100617059352726),(1456,139652406165558),(1457,62129789599789),(1460,88255274414892394825711620),(1462,60480052510807),(1464,572025879535558743),(1468,1342316552),(1469,1842020080779714564),(1474,53332421533776),(1476,139103322169540),(1478,1801492083522560018),(1485,252559716987521837668862312452),(1486,140202765713462),(1487,14905212431228647825414),(1492,136901412503606),(1493,16711139382),(1494,262460819745340580137078677510),(1495,62129789739056),(1496,16711139430),(1499,495452587550883862),(1500,56628540153892),(1505,572024230469533775),(1508,119687567288493311217205314),(1510,55531847393350),(1518,47832447131668),(1523,53332152868905),(1530,1476534280),(1531,180241),(1536,391851654649405462),(1537,47833453936695),(1545,279808000370424893023302664236),(1548,4612194981816908029993),(1549,69827377856572),(1551,572019281995948087),(1552,4026966052),(1553,6509723656),(1554,572019281996062807),(1557,860257356205662311),(1558,572019281593335895),(1559,55531914207237),(1561,572019281996030000),(1566,8389402704),(1568,16912310364),(1572,307042076661112988413951754284),(1574,29140078370836),(1579,2662693),(1593,104465886920839),(1595,69827377356839),(1596,17614218290707897049534109230584750124),(1603,141304357847136),(1604,633902376145341804362129260566),(1608,88859848212345678522023959),(1613,2147647505),(1614,100066363441206),(1618,1117016417612955768),(1621,572024230469156911),(1622,69825095983126),(1624,572019282331172911),(1628,88255274419400942389723140),(1629,103364830945329),(1630,1116993323036344440),(1632,47832447057940),(1633,508967235126427693),(1639,572024230469533743),(1644,508963389318815791),(1646,172884213794315999365151217887529065201710),(1651,539028372989374367974938920555675998560282),(1656,572019281995948054),(1658,2555846079644826301157929310846998),(1665,262473513614020486333089488900),(1667,136351723798648),(1671,60480052453383),(1676,262463237818372264576912883718),(1677,9335174030110970650841),(1680,819743649310629911),(1699,136354944974902),(1701,2751643668),(1702,9445818437715709255840),(1703,727939572700690847966047551493),(1705,62127776047141),(1708,62129789829197),(1709,140203839586358),(1711,1819512527668027438),(1717,53332152868917),(1720,6509994025),(1724,53332152868884),(1727,136349106503689),(1738,10804961288),(1747,56630687752230),(1748,56630687752233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb21a2c25909ad 0xf940094359888e 0x1f400f436587be 0x97630d825c86cf) (w 0x11ca1b4c2bf0ea9 0xcda1b7c3330672 0x34409d878f0fb6 0xdd6016832486e7)) (q (w 0x17043b683730f6d 0x35fc1ae43738b66 0x16e43f743778dca 0xbc3b6437386e6) (w 0x187c104438185ba 0xe2630f801c870b 0xa86150833d0609 0xcf600880f705ce))) (q (q (w 0x24d2150c0110541 0x1441ab438b8022 0x34442e89d2871b 0xdcc1c087ed0582) (w 0xe3e008881086e7 0x25220a7c011029d 0x444c643918022 0xe660088992872b)) (q (w 0x2562090c0110241 0x4438b439b8022 0xe860088916873b 0x1ca02ec01100b9) (w 0x4411340738022 0xe8e00884e6844f 0x2b20a4c0110291 0x4412740ad8022)))) (q (q (q (w 0xe9600883b8849f 0x81a12dc01104b5 0x440d442078022 0x4600881668353) (w 0x59e30f814706d5 0x4f60c4813d0371 0x1daa0c4c5b306e5 0x16e43f5436b8b82)) (q (w 0x70c0d581ca86e7 0x1f4413b83588357 0x1e9c3f787e70bce 0x23ac3f643598312) (w 0xd643db83810753 0x15240b88ac08757 0xdd41694171866a 0x19dc47489a904de))) (q (q (w 0x1f42169c4490d0e 0x1fbc0c487a702e2 0x2e40d1808a876b 0xe043f682e7076a) (w 0x22e3f383590f6e 0x1b946bf81390205 0x30942df87d08173 0xeac3b6808b0f8a)) (q (w 0x6243d387ef0fce 0x1f442f387b68117 0x6243d382770702 0xd660688d4a8207) (w 0xd645bd815d1351 0x1104224836302bb 0x1f9c3f783b10757 0x1e3c3ed81890f4e))))) (q (q (q (q (w 0x1f9c3f781030fda 0x11a44a3408b8116 0x40c3f643b58a9e 0xb6a081c7ef0fce) (w 0x2bac069885d0262 0x199c33683d90fee 0xee6208810685b7 0x22c3f7885f0205)) (q (w 0x8ec0c3890e8117 0x22c16081028783 0x1fdc1ec840c8117 0x16ec3b6410388ce) (w 0x6243d38d6b07bb 0x22c3f683810f6e 0xf86042876c87bf 0xafc073826b19e9))) (q (q (w 0x22c2f587a70fb6 0xf7c1f081890eda 0xf7c2dd808a87bf 0x9dc04787ec8117) (w 0xf7e28c8344811f 0xf861c08b030f6d 0x1e9c3e884630429 0x34405c42158312)) (q (w 0xf94133816687cb 0x1edc1d4876d0116 0x8563f783e1042a 0x4ec3db840f11c5) (w 0x1e9c06883e51982 0x22c25981890116 0x1e9a10ac21507ba 0xdb2047c189011e)))) (q (q (q (w 0x187c04782e706b2 0x85458187b7102e 0x1854150408f8116 0x23c4683421584a2) (w 0x8543f684470276 0x1db417380dd0116 0x6243d3808f01ce 0x158c1bb42159ae2)) (q (w 0x3445bc86e48543 0xcc13987c486b3 0xd6401f8269194a 0xdb403d82a1081e) (w 0x205c1c0861f0fda 0x37404582150f6e 0x23c073876d05ce 0x70a019c1890f4e))) (q (q (w 0x8a41cc408b8346 0x3532047c3070616 0x1762f4805d071e 0x1fb210ac71512d9) (w 0x179c3f842698702 0x1ea43f487d304e7 0x624108887d0b62 0x348467842a18066)) (q (w 0x1ed43d7879b06b3 0xcc2d881890542 0x2a543dd42a1826e 0xa860c482a10f56) (w 0xcc0c4884b03a1 0xcc0c481d1152a 0x1eba108c1370422 0x8443da87bb06b2)))))) (q (q (q (q (q (w 0x62415081d10b62 0x179c36c42118066 0x1b5c37186dd0dd2 0x8442da80328543) (w 0xd6642d87aa8423 0x1d82108c1410421 0x1ea21b6c7af183e 0x22143f4435986b2)) (q (w 0xcc2d8846314ea 0x8c6118818906b2 0x7421acc1710ec1 0xdde019818910d2) (w 0x1dac1d088f30541 0xddc06886111982 0x6240e884630b62 0x74454a813b0066))) (q (q (w 0x23a150c0330312 0xdde30882e711ea 0x844068813b0542 0xddc01942a18066) (w 0x74406888ef0ec2 0xe3a1bbc0330312 0x23e047838b059e 0x23c6d483a10ec1)) (q (w 0xddc09c86110db2 0x6240e882a10f5e 0x84610880330b62 0xd62118c13b0462) (w 0x1ebc3cd849711d6 0x84411887b50f76 0x84601985b10312 0x84610885af0065)))) (q (q (q (w 0x10fa118c2ef037d 0x3940708b7b0c52 0x624176427984f2 0x16d43af42a18066) (w 0x62601981890542 0x1234150c4cd092d 0xd66019821105db 0x1d8c142cc9d0509)) (q (w 0x16bc2e3877104aa 0x16c43b2848d0842 0xe6647583778c3a 0x12dc25c8451041d) (w 0x1b44210883906ca 0x187408387571a42 0x344246885d00f6 0xd9616080330312))) (q (q (w 0x4e418582490dc5 0x187466082d5026e 0xd941cc876b1676 0x624068803306b2) (w 0x84601985b50422 0xd662a4882d0ffd 0x129a0e8c1d10f51 0xe6600f83658342)) (q (w 0x23da1acc33506b1 0x15bc59943a98ade 0xf763b889d7108e 0x16c43d78d6b1661) (w 0x33021f0c1890066 0x84437380ad026e 0x50404740ad8312 0x2b444b8497011f))))) (q (q (q (q (w 0xcd40198ad300ee 0x1b42056c18907c2 0x1dbc3b0808f05a2 0xcc2da80d1015a) (w 0x23e01982110c36 0x2c3b887090385 0x8440ee82510b5e 0x23c2da80330312)) (q (w 0x118c074408f8066 0xcc176808e815b 0x9441cb8188811f 0x128c55e40e98422) (w 0x16d40c480e90ec2 0xd9a047c08f0066 0x186c047407f80fe 0x972047c2110066))) (q (q (w 0x23c10880330842 0x4ec06888f5011f 0x1ebc0f4876481d3 0x77610880330b62) (w 0x7746d484cd0ec1 0x77604781890066 0x7740dd88eb0ec9 0xcc2d8818901d2)) (q (w 0x252c00941dd811e 0x10844d18839041e 0x1d844708d2105db 0x186c0c4808f1b52) (w 0xbb21b3c0330422 0x1d8430d8367026e 0x23c10881dd1b52 0x23e07480330312)))) (q (q (q (w 0x23a074c2a10ec1 0xe2019c0330b6a 0x87c275403996f6 0x62668d85c6811f) (w 0xa720eec2d91a05 0x26bc40c8629071a 0xf4c14d82d90cae 0xa44001826b0676)) (q (w 0x9419d81dc8423 0x16f43d241dd8536 0xa8641181dd0f9e 0xa82176c13b066d) (w 0xa86135828103f2 0x34c1e980910421 0x34415042118196 0x2440ee82808543))) (q (q (w 0x160a0eec3d30422 0x135c1578519042e 0x2c1e9829b04b2 0x8463f587d50fc6) (w 0x3120a5c14b0ddd 0x206414e805180a2 0x195c33b8629135e 0xcde14880031046)) (q (w 0x846108814b0541 0x1f0c3e487bf03b9 0x1e6a0eec26b0422 0x3443d786ef0b7a) (w 0xc17641dd83ba 0x79c17442118522 0xba606882108543 0x85c5d742ed9046))))))) (q (q (q (q (q (q (w 0xf4c14d82af0446 0x85e41182ed0fd6 0xa4400182a10cad 0x32c428e881a8537) (w 0xcb44fd842d0fca 0xc15b829b0766 0xa860fc80330522 0x172415c81cd0535)) (q (w 0xa044a181f90542 0x34413586ef06f2 0x85c3da87bb0f62 0x250418741cd83ba) (w 0x7360e6808483bb 0x85e1118a73175d 0x5844e7862f1abd 0x85c042809103b2))) (q (q (w 0xbb43f583d3004a 0x9641182910006 0x32c55881fb0ef9 0x9ac43f827f0052) (w 0xfd2042c2910006 0x20dc4a184bb0b9e 0xf241e7857f089a 0xc3ab80b5048a)) (q (w 0x197c32b81930522 0x2cf4135821d0c5a 0x195c49f88eb0a92 0x9ac10e82910006) (w 0x5862a48b3d0326 0x5840ecc1f31985 0x152410e8b3d010a 0x943da87bb0f62)))) (q (q (q (w 0x3b2012c1cd04d6 0x118c08383570092 0x9fc13788c31032 0x12631d83d3115e) (w 0x269409f82450621 0x12406588191262 0x197c42989db0d06 0x196c32e862d081a)) (q (w 0x160a024c8af0cae 0x18f42618059048a 0x19fc33083d3067e 0x1d443b740858c4e) (w 0x11f2076c0330012 0x9f401488af010a 0xfda042c27f0196 0x190c25e85ad170a))) (q (q (w 0x2e143c4413f82d6 0x13042c185ad048a 0x13c02c831f0986 0x21403589a506ae) (w 0xa4065813f115e 0x1744136827d04fe 0x17d2042c3d30092 0xb6a09fc54f08ca)) (q (w 0x30b407688d90886 0x174409f808508c6 0x2161e988af0092 0x18c423e83d106c5) (w 0x9fc065827d0052 0x26942618c488053 0x172413e802900d6 0x18ac22f84650b4a))))) (q (q (q (q (w 0x2142a882b30b2e 0x1d7a042c3d3115e 0x308209fc79f0b7e 0x2161e980851aa6) (w 0x22bc32d813b03b9 0x1c401689a4839b 0x24415b81cc83bb 0x7ce2a883d3010a)) (q (w 0xe0c321867d067d 0x1120fdc71102d6 0x7740fd83d10986 0x117c23285a50502) (w 0x3b40e682b30b2e 0x18ac1e98091115e 0x165c20640458546 0xa8c02285c9132e))) (q (q (w 0xf4c042809103e6 0x3dc1a8404581a2 0x216c07687a5010b 0x9402287cf0ed6) (w 0x2143d540459046 0x1f5419187f104ee 0x11602280250ee2 0x24619c806b06ad)) (q (w 0x24ac123845f0051 0x16c02485d104da 0xf4c048854916c6 0xa415181cc8053) (w 0xf4c2a4805b16c6 0x1dec2e087a48053 0x22ac41180290ed6 0x170400487aa8053)))) (q (q (q (w 0x1dc419180330fe2 0xa601280450052 0x1ebc01480250389 0x170423040458052) (w 0x17043cd40498066 0x1ee2076c1710123 0x1143da80ed0092 0x9401487610f76)) (q (w 0xb3c1c7825a804b 0x462014c38b058e 0x92022c823149e 0x16f423040499ae2) (w 0x1243dc87af0066 0x1ec4147873681db 0x3b40198461149e 0x9402487bb0f72))) (q (q (w 0x103411d84f281db 0xe1c098844103b6 0x3444cf88eb0e26 0x17243258905149e) (w 0x1ed43d880f780f6 0x18bc02881b6839b 0x177432d827b0cf2 0x32aa028ca4f044a)) (q (w 0x3b20edc23b09e6 0x9402487bb039a 0x42c0388278804b 0x12645780d11606) (w 0x292c37d84910559 0x86c5cd802101d6 0x2cec14e80d30196 0x3ae13586ef01ce)))))) (q (q (q (q (q (w 0x2052076c4370fa5 0x16e43af87a90306 0x1242dd888b0876 0x12609d8823004a) (w 0x16e402483470f49 0x1261918033004a 0x1bbc07384290c05 0x1e6c3bb81c504d6)) (q (w 0x2c5a0c1c7af0b72 0x10641e483cf07e2 0x86c01083571192 0x2cec06581011126) (w 0x60c5ce86ef01ce 0x1ddc3d887b50bd6 0x12401285b90f36 0xcc41e4888e8043))) (q (q (w 0x60e1d587128203 0x11843dc87770f62 0x16e43cd80210202 0xcc02487b5004a) (w 0xfc448281528043 0x23243fd86fb15a2 0xcd40738b3b011a 0x11843dc8b9d02a7)) (q (w 0x1ec43bb85b90f36 0x1fea0e2c0330f6a 0x820e6c3351912 0x860248025038a) (w 0x1f4a012c43d0d4d 0x71616e80498b7a 0x7140f9c5bd0e31 0xbc05386d083f7)))) (q (q (q (w 0x254a053c41d0c2e 0x85e5c480a7063a 0x1ea20fdc1fb0041 0x840fd821b8692) (w 0x249416e87de83f7 0x289c3f2881a843b 0xedc0bd840d128e 0x1c4c09885210882)) (q (w 0x5ee2e480d1070e 0x123447585c9120a 0x88c04287708447 0xa042c8eb0e32) (w 0x4fa042c0850b82 0x7ec010808511d6 0x4fe0fd80f7010b 0x4fc111c8eb16c1))) (q (q (w 0x3dc3d5413f83f6 0x2160fd8085027e 0x3de28683870fc5 0x215a042c1fb010a) (w 0xecc1e483cf0ab6 0xa0a09fc05b0426 0x3440a6c14d0c8a 0x1a6a0fdc54903b2)) (q (w 0x1d5c0b080a7814e 0x214010821b03f6 0x5360ec814c83f7 0x76616e802f0ee1) (w 0x840fd82138fe2 0x1fe4044835683f7 0x226c4b3881b06de 0x15241df851b0b92))))) (q (q (q (q (w 0x5840bd40898196 0x58645585c9120a 0x5840bdc2230f55 0x214010848d03f6) (w 0x86c3ab80a682c3 0x5362a4814c814f 0x84c527828f014d 0x29e0b080850042)) (q (w 0x1420fdc1310819 0x34c0658089084e 0x172448281db03f6 0x293c3ff8967051e) (w 0x29c0bd8c1900f6 0x214010848d02c2 0x1f8c1c3821c80a3 0x14601080510a1a))) (q (q (w 0x1442dc879f0b6e 0x21742dd875e810b 0x16e43d48855056a 0x1dc0df86d68113) (w 0x15bc42380dd020e 0x182c0a282ef1666 0x562053c4df0b72 0x22405383690582)) (q (w 0x16e43b987a10042 0x146068808500a2 0x1bbc042c5bf0edd 0x144004840b01da) (w 0x16941d940898066 0x29e019827f1a32 0x32e3268d4f0c51 0x48c08d82b719cd)))) (q (q (q (w 0xcc1948641014e 0x1f8408380e10196 0x22403d88f517ba 0x123400487f10762) (w 0xcc02883290042 0x241a087f08113 0x46e00487f0814f 0xecc2fb82a30819)) (q (w 0x5342d485a104fe 0x29c08d854910ee 0x8424686410112 0xee2044c03300a2) (w 0x1a1c16d82d31032 0x285413f852104de 0xb041d8885f1836 0x1dfc0a6c4310206))) (q (q (w 0x56637781310faa 0x1dc20a6c1310299 0x16fc00141618b7e 0x1bbc0ac8161029a) (w 0x1f2c2df8766829b 0x60a0a6c6ef029a 0x3dc0acc101149e 0x2c840a9414d829a)) (q (w 0x54e19a892101ce 0x1ffc21888090819 0x1e5c60941618262 0x16942d48905150e) (w 0x23a438984490882 0xcd4490813102c2 0x224246814d02a6 0x22606880510042)))))))) (q (q (q (q (q (q (q (w 0x22420585b701d9 0x8c20a6c03300a2 0x24246880f0c16 0x182c28541618066) (w 0x1b9a0c1c54702f7 0x2419a8af302c2 0x16ec0dd41618066 0x840a684df02c2)) (q (w 0xcc02880890012 0x5863ab86d0829b 0x16dc0dfc7570db9 0x2cc2db876483f7) (w 0x1bbc0fd81470492 0x84044860b00a2 0x6460c8827e83f7 0x284a0fdc0d103f5))) (q (q (w 0x23d40ac8a1b0246 0x240a681fb01a2 0x1b42091c0510066 0x3740e641598b76) (w 0x137c2f582ef07ba 0x1440a6812302a6 0x84044860b091a 0x7ee06e83dc839b)) (q (w 0x51c12480b30399 0x54c044860b02b2 0x2bcc010848d029a 0x2ce0288123066a) (w 0x25d201cc0fd0071 0x15dc2bd822507fe 0x172c1558ac3120a 0x223c1e7820b162e)))) (q (q (q (w 0x2cc527842f0202 0x48c19a8a391242 0x14404485eb029a 0x1daa028c021091a) (w 0xdaa044c2dd005e 0xebc4cb40b391d6 0x1fa207ec40d0fee 0x84059c0890166)) (q (w 0x16fc3b5412380a2 0x1e9406887cf0dde 0x14aa0a6c0510246 0x184c4f882250d62) (w 0x1a1a0a9cbdd017e 0xf64234841106fa 0x1faa0acc6570206 0x32c0ac81cd8b76))) (q (q (w 0x4c41b4810701c2 0x54c3b5807b0fc2 0x1f5c01980090fd2 0x1e940a680d10f16) (w 0x1e92065c0510246 0x2ce02880210166 0x24e441b8809132d 0x73c1b8837d0862)) (q (w 0x356a091c131066a 0x48a0a6c60b138e 0x5343f5415981a2 0x2cc00487e902b2) (w 0x1443eb878b0042 0x1eba010c0330196 0xba436c405185d2 0x113c195825e8167))))) (q (q (q (q (w 0x50452a805d071e 0x185426380cb8c2a 0x53615a825104c2 0x2cc0a682e90f71) (w 0xa2059c85d0eae 0x344059414d8c2a 0x1b42028c02100a2 0x1dbc06882d1029a)) (q (w 0x14601080510ec2 0x1342059c1e90fa5 0x7a62ba861f0412 0x1e7a028c02100a2) (w 0x1ba2104c7d50b72 0x16e43f88757029a 0x1d7a109c57500ea 0x14410942239482))) (q (q (w 0x84e2e080518042 0xc041cd80671b29 0x68c01082610f52 0xcc028821301da) (w 0x84e01787d280a3 0xa9a112c5c10f55 0x8402887df029a 0x4e079801280a3)) (q (w 0x3ce3f885b90f51 0x102c076814b0109 0x6543b740858066 0x59c3ab86e68297) (w 0x1ee40a5814d84a2 0x1440108009010a 0x16dc3f840858066 0x214019840b01da)))) (q (q (q (w 0x14601980510012 0x2cc3b240859ae2 0x8404287af0426 0x34462680ae810b) (w 0x16f404240b3949e 0x52c6b884608297 0x86a0a5c0510066 0x216042814b0b7a)) (q (w 0x2140288d710f71 0x8404287a9070a 0x52e6b887ba810b 0xc20c7c18f0edd) (w 0x1d5c373880f04ce 0xa446b887b90c3e 0x63c019840b01da 0x21402880090042))) (q (q (w 0x14647580318066 0x24200bc031002e 0x216018801710b6 0x17245138c770371) (w 0x842ba80608123 0x1d7c1c2802080c3 0x182028c08500a2 0x14602880850b82)) (q (w 0x186218813101f9 0x58442f843b007d 0x1841ec845b0582 0x23ac3b3861f01a2) (w 0xc40108575002e 0x216476855e802f 0x3b62878b710f61 0x214030c0d100c1)))))) (q (q (q (q (q (w 0xc407682910aea 0x21600b802100a2 0x9840d182050385 0x187c1288167037e) (w 0x8400b808501fb 0x293c07b8152802f 0x1ec0488060810b 0x5c07b85eb010a)) (q (w 0x15d402885eb0062 0x16ec11240178042 0x144475822280a3 0x1eea028c0170062) (w 0x22a030c79b0b72 0x1f5407587710016 0x1dc2042c7e30f2e 0x2143dd80fd11d6))) (q (q (w 0x2163ea826104a2 0xc42db83230f5d 0x3f40f687648117 0x84042808b0b6e) (w 0x14400b80310baa 0x22e6b887ae810b 0x45c0eb81d513e9 0x2fc0a98bdd1676)) (q (w 0x16dc0a54091949e 0x22e04280170116 0x1f22075c3cb0fa9 0xb0405981910e9e) (w 0x2ce00587e301a2 0x3ac059855d02f5 0x842ba80910116 0x14404280170062)))) (q (q (q (w 0x1d5c01486d8802f 0x8417487b90c2a 0x17bc15a80ca8063 0x4ec00186d107ce) (w 0x1854298833d0b3e 0x17ba028c25704a2 0x4ec1738141118a 0x2163c9876f0dce)) (q (w 0x34412882d100a2 0x10ec043812880a3 0x195405e805d0c6a 0x2aac31e82b5057a) (w 0x12ec44880470bde 0x2c0c4a089d50282 0xc36887630276 0xb441288615067a))) (q (q (w 0x14412882d1010a 0xe8436b404781a2 0x1ea43af86150eae 0xc400b8021008e) (w 0x1d84128833c808f 0x11c3dc879b0c2a 0x2c0a018c0210062 0x1ec42fb84e9052e)) (q (w 0x144c2878511124a 0x1dba018c0170062 0x7a40104047829a 0x2abc6af40318062) (w 0x18bc0a0830905aa 0x9ac42e80df056a 0x88a028c7e30f2e 0x1ac03880510b82))))) (q (q (q (q (w 0xb44082810b0dd2 0x7643dd80d10276 0x1d431c82510b72 0x842ba803101e6) (w 0x1d041918031802e 0x62028c03111d6 0x278428c835307c6 0x1a7c2a9846b084a)) (q (w 0x103432d89970fee 0x66492848d0b92 0x265c3d985a911d1 0x4c430f80190aaa) (w 0x34447582510862 0xc400b802100a2 0x1461c487ba8033 0xc8c3dd816702ed))) (q (q (w 0x16e412888eb0446 0xc400c857500ea 0x16e43f140198042 0x79461140318f42) (w 0xcd41a088650b4e 0x21600487b880bb 0x11e0428009008d 0xcd4490812300ba)) (q (w 0x3ea02ec0330682 0x57c5b687fb0aa6 0xcd44908a3908c6 0x11c019408786e2) (w 0x1740438159008f 0x1761a083351242 0x32e2043c3f30edd 0x18bc2d484bb0c8e)))) (q (q (q (w 0x42c072807103ca 0x22e51c8cc1020a 0x188c33c806b0189 0x862035c6430c8e) (w 0x2a1c2758b49009a 0x5ac14085a90b56 0x22a026c3351242 0x271c053408b8276)) (q (w 0xcc2ba8639008e 0x4440fc82e4808f 0x28e4073822110ba 0x24609883351242) (w 0x16a4543821909d5 0xb41418281057e 0x2484000807106aa 0x642000c131066a))) (q (q (w 0x1ac02682bf0826 0x4c404881970002 0x11a000ca39066a 0x1742ba80010116) (w 0xcd45e682988003 0xfc452d81ac808f 0x23243fd891b1012 0xcd40738b3b011a)) (q (w 0x23c0d6404d9472 0x246c2d383f1075a 0x28e419a87fb1692 0xe408b82f480d7) (w 0x34c026806b01ca 0xcd42ba805d0002 0x1afc21885588003 0x4c410f8651175a))))))) (q (q (q (q (q (q (w 0x291c54384eb1922 0xc5c57c83291642 0x2484000835f000e 0x842ba8019066a) (w 0xa3a000c033002e 0x11aa003c18d1276 0x139415240198b9e 0x28ec206869f0372)) (q (w 0x35c43ab82b71abe 0x313419c875d0666 0x1c492807b027a 0x16a4340404d949e) (w 0x27ca02ec75d04fe 0x357c51d867906ea 0x313402e8757056e 0xdec527807b020e))) (q (q (w 0x4f405788a3111e 0x1ec6268007124a 0x142003c04d149e 0x4dc03a85b91ae2) (w 0x842ba800711ea 0x16b2003c001002e 0x344003404d971a 0x118c1ae868e800f)) (q (w 0x82c03d857506e2 0x4b4527842f06f6 0x14619a8921111e 0x102c04385bb0235) (w 0x262c0ae86b080bb 0x293c2ba805d0556 0x2bc58b8c4d0066 0x36a447a8c4d0926)))) (q (q (q (w 0x4b4217837b0416 0x14419a8921111e 0xa6401c4033949e 0x144035803301a6) (w 0x10bc447812d06f6 0x45278007066a 0x60108575002e 0x275453b8a7b0d05)) (q (w 0x115c15840079282 0x1eb401787c6802f 0xbe346804c8043 0x1eea019c21b0f35) (w 0x3cc01985b903b2 0x1f242dc879c809b 0x1761b987a480a3 0x1ec2035c6410f41))) (q (q (w 0x24019408b843a 0x23e2218a80811b 0xe2048cb170829 0x23d419a81090056) (w 0xa2a015c07b085e 0x70c0e58057021a 0x40ba825704a2 0x8ac02d82a88073)) (q (w 0x152409d83d313aa 0x93c0868288814f 0xf40a886e701ea 0x2d8c1c783c507ae) (w 0x423d841d03de 0x260c1e7852e815f 0x1aac09c8245016a 0x194c31682f10cc2))))) (q (q (q (q (w 0x203c09f80af0cb6 0x64c59e80a70f72 0x1e4c25f84df0a92 0x1fa43d480f30fbe) (w 0x16f43e988730072 0x1e4c08c40a78f52 0xe143dc40af8fbe 0x29c07987a9015e)) (q (w 0x9040ee8336815f 0x10740a187b91772 0x116c19782d90836 0x5f406e80df0526) (w 0x123c1898b3d127a 0x1243f484df0a92 0x1ea407984bf015e 0x1263d48873014e))) (q (q (w 0xfa401f824f14a9 0x29e205800e807f 0x29c02440af8002 0x5d434e40498002) (w 0x2ce02480a78002 0x7c00b83fb00d1 0x5e00080d701b2 0x430a82cd12c5)) (q (w 0x23d407188e080d3 0x63409d8001149e 0x2f60348048816b 0x191c05b830d16d1) (w 0x1bc00388f511c2 0x2425f80450276 0x44118a4f00f6 0x13c1d3890a808b)))) (q (q (q (w 0x23d447088671116 0x223409d806f1282 0x2f4411804500ba 0x2cc52780490012) (w 0x4d404a80fe808b 0x37422d82d5073e 0xc4c132817d02ae 0x137c2a48bb9091e)) (q (w 0x1eba027c0010b86 0x50402780c58b7a 0xb343da80790db2 0x114059804905ba) (w 0x222027c001017a 0x1140278737042e 0x11402680bd0092 0x462027c0490012))) (q (q (w 0x11401940b38ee6 0xce0248009009e 0x1fb2022c0010d39 0x1792024c0330b66) (w 0x5e000828d002e 0x122027c0d90181 0x2f600081750d3a 0x2ee40ab86950519)) (q (w 0x12405e87d1059a 0x1edc09d80010066 0x1242e0876d0702 0x1262d985bd0066) (w 0x23843e880e71a8d 0x36a43e840bd8bce 0x1fbc2dd85b70eda 0x1a43f3813b017a)))))) (q (q (q (q (q (w 0x1e9c1c087b7014e 0xce02480330fda 0xd5c0c28067038d 0x9cc3f4406991ba) (w 0x1240e880390b5e 0xcc2d887d3092e 0x16c42da81ba8073 0x12401981d10072)) (q (w 0x95430681888073 0x183427c8188814f 0x83419a8898817b 0x118c09d877908c6) (w 0x3041b687b48183 0x7442d880a70b6a 0xe401984cd0092 0x3462da876a8197))) (q (q (w 0x34e231820d1b52 0x118c0698ae90f9d 0x16d43b040d38b62 0x1ebc075cda901cb) (w 0x16c406580bd01a6 0xcc266804903a2 0x2b2c3ea40bd8072 0x29c065c5af0b6a)) (q (w 0xf4c03440a78b62 0x5d412a85af0fd6 0x419a80a71b52 0x74401c80bd1756) (w 0x1eea024c0330092 0x133402480698b5e 0x2ec40198039017a 0x7d2019c033017a)))) (q (q (q (w 0x70c0d581cb028e 0x94430f801d0e8e 0x40ba85bd04ae 0xe60008148803b) (w 0x4a024c2d507f1 0x5e2009c47f08ea 0x29e14880030a92 0x9641a2824b09b1)) (q (w 0x40ba80330baa 0x34e114814e817b 0x18c02f82870382 0x50437e40638002) (w 0x67461e8081078a 0x3de456848881e7 0x7c07dc0d70515 0x1d1c0e181ab033a))) (q (q (w 0x5d4148825704a2 0x2a6c38140fd8002 0x17ac2ea80fd0c42 0x43600084df0066) (w 0x7c0a080f10269 0x674117822d0102 0x1d1c0e181ab0396 0x95c041809f04a2)) (q (w 0x5d4148810d0f6a 0x72a040c00109be 0x1d1c0e181ab01e6 0x1e9412b808304a2) (w 0xa4426f80810f36 0x206000803302ea 0x1f3a04fc5bd01f9 0x27e040809f0b7a))))) (q (q (q (q (w 0x1e6c3cf87850689 0xcc0ba8081013e 0xe941cf40818002 0x67461e801f078a) (w 0x98c3a381c30356 0x16e42de80f70dd2 0x20c03080330522 0x5d4040805d04ae)) (q (w 0x20604080750002 0x326a041c1eb0065 0x196c36c8139120e 0x64c1df8523044e) (w 0x1ffc2a482d705b2 0x43d882910006 0x27e0198083018a 0x188404f81eb0f35))) (q (q (w 0x15d401985d50bd6 0x7ac030409f8102 0x2060198081013e 0xa4400180ad0199) (w 0x233c01a409f81ce 0xe3c60d8251056a 0x1ebc1a280550a32 0x3b404f87b50682)) (q (w 0xd6000803302ea 0x19c56980c70515 0x5d412b82510396 0x10a453840558002) (w 0x35e406785c512a2 0x117402a87d70276 0x39c01982910006 0x5943d7409f8102)))) (q (q (q (w 0xd404f87bb0b6e 0x236c46640358102 0x33c0848c410192 0x4ec223822b1af2) (w 0x39c14880030baa 0xd40408033013f 0x6146d387ae815b 0x9c40e581c104b2)) (q (w 0x6c5fb86d90492 0x39c01a8575015a 0x40ba80330102 0xd61be82e28037) (w 0x107420d839d0515 0x402740818002 0x204078801f009f 0x2b620e847b00c6))) (q (q (w 0x400d817509a2 0x3c60008286819b 0xd0460d83df0f9d 0x3ce00081750066) (w 0x3cc3f58c870745 0x1b8c0a380f1056a 0x334073805517ee 0x400d848d02ea)) (q (w 0x1ae415a828680ab 0x4e4122889518f2 0x196c32982f10cc2 0xa4400183bf0a46) (w 0x172444d82d905ae 0xad407840cd8002 0x64c06680f39426 0x17543ff854912ce))))))))) (q (q (q (q (q (q (q (q (w 0x4246803302ea 0x5d4056879e81ef 0x2f0c58f40ad8002 0x14644b68c1b199e) (w 0x2b42de83450f42 0xa4400185c901ee 0x2b600081750066 0x13c0318a8f0101)) (q (w 0x5d42dc841d08f6 0x34c18340818002 0x1eac177860b0616 0x405681450102) (w 0x2b612c86328103 0x3c417d8957029d 0x436e8249044e 0x151c1298185015a))) (q (q (w 0x5e2056c00102ea 0xd045fb80ad01e6 0x5d414880030baa 0x4019808101ce) (w 0x77c1018206815b 0xe4c1cf854301fe 0x9641a280bd0632 0x15d40ba80330baa)) (q (w 0x152c58b40bd8002 0x20b437d8b0707e2 0x1fec13a8b491242 0x39c1488003066a) (w 0x3ce30581a881a7 0x2fdc06987d50dba 0x20407380ad017a 0xcc00d848d00aa)))) (q (q (q (w 0x407d401b8002 0x2066bf810880ab 0x25b40fe837f02a9 0x4942238c3d13aa) (w 0x1a8c01740ad8b92 0x265c3fb85570d6a 0x824017c5c90ea6 0xa5c14a818d030e)) (q (w 0x23d408480b701c6 0x403d82910006 0x24ec0f88a4281ef 0x6345dc8965027a) (w 0x315c19240fb80f6 0xd84016832116d2 0x2ee44b280fb014a 0x42e4807b031a))) (q (q (w 0x1e7c1c487ae805b 0x1d41c48060814b 0x4ec09c80a501f6 0xcc25f80f7026e) (w 0x3f62de8074814b 0x61c14b8295005e 0x23d408480b701c6 0xcc1488003097e)) (q (w 0x405284df00f6 0x295415a8586805f 0x187c1f4838f0026 0x4e42de879b0dae) (w 0x4dc02080330276 0x29401780fd0002 0x1f3c01680f6805f 0xbc3d285bd00ba))))) (q (q (q (q (w 0x17b2016c033097e 0x1fdc05d802f85e2 0xa5c14a87cb132e 0x23d408480e3031a) (w 0x1d4c14880030852 0x403d85c90c96 0xcc016813b014b 0x244c1df40b7897e)) (q (w 0x2ee42a4893b02ae 0x2ee1488003031a 0x37401e803b071d 0x10743ad810708f6) (w 0x29409b80b70f5e 0xb405d807b097e 0x2ec3cf80010066 0xb4019857504ca))) (q (q (w 0x1e8405940a58036 0xedc215802e8167 0xa5c14a89970fee 0x10a447a810901c6) (w 0x172432582910006 0xd82017c00100f6 0x15dc2bc806d004e 0x1ae44f084270576)) (q (w 0xc4cb87f7076e 0x172432581db0522 0x852013c00100f6 0x109422081570b22) (w 0xa5c2b18689036e 0x37c01382d505ae 0xbc3ad810701ba 0x1e8436b80b30f36)))) (q (q (q (w 0x76c32580a50b7a 0xc25f85c90ea6 0xcc03c807b0522 0x106a013c01b005a) (w 0x2a3c23d803d0092 0x18420e8147009e 0x16e437482090106 0x9c00d802d00f2)) (q (w 0x12041d4402f8b7a 0x51c08a82ef02f6 0x7c411d808300c2 0x8240c68bb912ca) (w 0x1eac018807b0aea 0x1e401786d7004e 0x1eac2db801b005a 0x2b4a013c027005e))) (q (q (w 0xd82016c0e7122a 0x7f40aa837f0642 0xb2017c5c912da 0x1b6019804980f6) (w 0x6a041c5210629 0x6a036c02700da 0x29601380e71182 0x189c2ee8abb0225)) (q (w 0x324067811f023a 0x2fc5ee8109014a 0x6c148800300f6 0x1b4019802701ce) (w 0x9e00080f28037 0x10f43288541025d 0x254447680ed011e 0x118c5b8895f0932)))))) (q (q (q (q (q (w 0x2b2036c5c9091a 0x88c223813b1116 0x1d840018033097e 0x219c036408f8036) (w 0x504090406d88c6 0x2963b586d10ee2 0x4ec44583d500da 0xcc0478447187a)) (q (w 0x400d87610006 0x231c22f802e80db 0x2382017c07b0ea6 0x2af41e6806f0c92) (w 0x1ec0e98c3d0276 0xcc3b0806d011e 0x1b600d87670006 0x763af801d0ed5))) (q (q (w 0x7c495845b00c5 0x742de80550eca 0x107402785c902ea 0x88c019806d0ebe) (w 0x7a00ec0010036 0x72c0e1874700ae 0x5d412b825100aa 0x2e7c4ba404f8002)) (q (w 0x152434188091a1e 0x1d941b883350ffe 0x1dac1d88083017a 0xcc3b38003009e) (w 0x70c3a38b4680af 0x95c12880270396 0x402b877102ea 0x7ec5fb86d0811f)))) (q (q (q (w 0x1dac05e860b004e 0x7402b8771011e 0x1d7a00ec06d0036 0x288c2064057870a) (w 0xefc40d85230882 0x17243ff85491256 0x76c0f9808f8106 0x1ec3a980570ed6)) (q (w 0xcc111875f0b92 0x123400d87670006 0xd202bc01d00da 0xac19a83710272) (w 0x293201ac07b0ea6 0x2cac070890702da 0x2fdc11f88f500de 0x2b6000807b0272))) (q (q (w 0x1b54056803f0da1 0xd43b280410026 0xc25f85c90c3e 0x15d4019848d0ece) (w 0x53c52a40138002 0xac09c86d113ae 0x16dc24089550eca 0x12fc00987710c0e)) (q (w 0xefa009c0010006 0x1524132831d0126 0x23d2015c4df085e 0xdd4255403f8316) (w 0x1f840cc8979121e 0xaec553803f0eb6 0x1a1c344864f0cea 0x20c08086830caa))))) (q (q (q (q (w 0x10603d85c903b6 0x1fdc51181fd0819 0xac02084670882 0xc25f85c903b6) (w 0x4c3b5807b0ece 0x7402b801b00da 0x148404840938066 0x17742ef8abb0b96)) (q (w 0x41c084811d023e 0x182c05482f301ba 0x24c3b889d70902 0x1e408086d10282) (w 0xc03d80130ed6 0x1b4246801b0ece 0x40198057003a 0x7602a83988027))) (q (q (w 0x15e00081750e96 0x111c01785c100e9 0x1e6a017ca4f097e 0x15d401785c10292) (w 0xba036c0010066 0x4f4047402f83d6 0x1b5c01387ab0ea6 0x1e7c3d286a10f36)) (q (w 0x293c036802f0b82 0x16fc019892500f6 0xbe00d801300ae 0xfc4a08c411791) (w 0x17542238abd0276 0x15c017803f949e 0x23fa036c0330026 0x293c3d787b1006a)))) (q (q (q (w 0xe401984bf0b7e 0x1f5c01a81cc811f 0x16fc25f808f0f9e 0x23fa01aca4f0066) (w 0x293c3d787b10056 0x16fc03680350aea 0xcc017801300ae 0x288c02981028057)) (q (w 0x5c43e580410882 0x16fc0368035149e 0x6c02b802f097e 0x136200dc0330026) (w 0x10bc18e85bb0016 0x1b7401387d48083 0x994015801b0082 0x1b401a857500f2))) (q (q (w 0x4c02b85bf005e 0x7ac54d80a48027 0x560008003002a 0x91c57a85c5099d) (w 0x135a00dc5c90276 0x175426c8327154a 0x16cc009402b8066 0x108405a879a805f)) (q (w 0x1d7c3cf861b0b8e 0x12fc27c804f005e 0x81a01ac0130b62 0x171c14382ff058a) (w 0x8a410340418002 0x10409982c5029e 0x95402a8747003e 0x14e000801302ea))))))) (q (q (q (q (q (q (w 0x196c09d89070215 0x223461983390482 0xb6416b807b0f42 0x15e2e485490bee) (w 0x1e6c30e82270e39 0xcc2d787ab00ae 0x16c43cf87a5031a 0xbc3af80010026)) (q (w 0xbe001803500a6 0x1b7201acda90f5d 0x36a430d8059044e 0x39c00985b1009e) (w 0x7a02bc001005e 0x1d1c0ba80550082 0x106000801304aa 0x954020802b0265))) (q (q (w 0x402b801302ea 0x1066d4802e8057 0x7ac3e7402b8056 0x16c401980570056) (w 0x104029402b8026 0x89c5fa86dc8083 0x1043d7861d00f6 0x16c401580e700a6)) (q (w 0xae000802f0026 0x13c2d7801b0ee1 0x1d943b380030066 0xac01780130b62) (w 0x1dac2f38ba88037 0x16c43b2802f0036 0x1b4200dc0130056 0xec11383950d96)))) (q (q (q (w 0x16bc30e876b0ee2 0x6c3b08421024e 0x4c2d8802b0eca 0x16d4009401b8002) (w 0x414540138036 0xae00082888037 0xa32017c0010595 0x406b40338002)) (q (w 0x10600080d88077 0x53a027c0010599 0x433540538002 0x1b600086ce80af) (w 0x12a03cc0010dc1 0x4379404b8002 0x2460008702811f 0x352049c0010241))) (q (q (w 0x439240a58002 0x2b600087488153 0x3a059c00103ed 0x4039400f8002) (w 0x28600080a080e7 0x93a05ac001044d 0x40b940b78002 0x2f6000816e8177)) (q (w 0x5a205fc00101b5 0x43a640d58002 0x46000801081af 0xeda000c001012d) (w 0x1e9a04bc9970a1e 0x125c3f640d99b52 0x3761198bb681b7 0x8d206fc3bd0f4d))))) (q (q (q (q (w 0xa7c4cb832f0a8e 0xd0c05540e19802 0x3241088941019e 0x29400f40ab8422) (w 0xec020801e819f 0x10405d801a8077 0x46008803681c7 0x3b60f180bd0381)) (q (w 0x13c12886150609 0x3cc05e838e81e7 0x2ec01940f3808a 0x4ec3ef80aa81ef) (w 0x7c02080f681fb 0x3cc41180aa803f 0x1704001813b01fa 0x16c2a486ea8083))) (q (q (w 0x1d8c02185bd0eca 0x1c32780cf0026 0x2b43b5813b07a6 0x1d9c3b7804f01e6) (w 0x1e2e080030082 0xc4b6850d0155 0x106223813b0b82 0xf340ad85bd0ec9)) (q (w 0x127422f82c30576 0x1d8c3b38abd10be 0xc09d84470082 0x1e00380130b82) (w 0xc0c28082e10021 0x504124801180ca 0x326c08586d900ce 0x1f400840418026)))) (q (q (q (w 0x4dc09c86d90492 0x13c02b80c70082 0x2b4079801f0026 0x164c05f4011809e) (w 0x25418180b1071e 0x1dc36c8141016a 0x2fa020c25100ce 0xe3c04a807d0ed2)) (q (w 0x4e41c883030db2 0x31c020810b026e 0x1a4c3da82510056 0x4c3d687b10eee) (w 0x2cf40ad87ae8083 0x112429485470ac2 0x67404e82370882 0x14c2ee8c1b05d6))) (q (q (w 0x9442e48041056a 0x1ec43bb86930f6a 0x7a020c0130f5a 0x19c126401f815a) (w 0x27bc0ad87530f5e 0x112429483b705ae 0x14c2ee8c1b0882 0x1ed4020801f056a)) (q (w 0x443dc85c90d26 0x1ddc3d885c10ec2 0x1e00980070f5a 0x35c29c817f002d) (w 0x4c30a800d009e 0x4c0258006801b 0x1ed44d980c48023 0x3600987ad001a)))))) (q (q (q (q (q (w 0x36006803b00ad 0x1a1c15d810f01dd 0x2fdc17889af0cb6 0x15545508c2f0272) (w 0x26ec0da84bb01f6 0x1ec3a98693031a 0x5e25d89eb0672 0x1ddc00687b9018a)) (q (w 0x1c00887ad0f62 0x1e00887370026 0x1e843b9813b0155 0x1892006c0070f36) (w 0x217c36b82b50282 0x12c3d282511536 0x1dcc3498013088e 0x4600987a10f3a))) (q (q (w 0x1ea40278365003d 0x1d7c009804b0022 0x1e003879b001a 0x3616182bb0cb9) (w 0x1d62008c5b3000d 0x186c223813b016a 0x1c0e8879b0f4a 0x1e743cd83bb0022)) (q (w 0x170c00881d101be 0x5fa003c013000e 0x66c5ae401183fe 0x16e0d08c7280af) (w 0x1db2032c00f0fd9 0x2845174067810e 0x1f9a03ec04f0c2a 0x102c032800901e6)))) (q (q (q (w 0x2761a387e6810f 0x2f9c033807d00c9 0x1c2058087013a 0x21e071839880fb) (w 0x1f6003870f00f9 0x13c05483fb0055 0x1f4a027c25d0057 0x16c412e802b0ff6)) (q (w 0xa442d884630182 0xa436e402b81ce 0x6ec6d480590c22 0x39c14885b10056) (w 0x1c387807d000e 0x23cc01486d08057 0x16d4231876f0276 0x1c03e80d10c36))) (q (q (w 0xa6003870f0056 0xa60148163000d 0x1ee43da80eb009d 0x2143db85b10f5e) (w 0x12ec43b8029000e 0x2143db85b10f5e 0x4c01480070f5a 0x13e1a080068057)) (q (w 0x217c60d844919b9 0xa43d887770f5a 0x7a03ec013000e 0xb6403e82b50082) (w 0x18cc0d78599167a 0x1ed402787af04c2 0xa4003802b01ce 0x10601580070092))))) (q (q (q (q (w 0x1f6425d8a3905f9 0x1c3d887770093 0x157c00980290f5a 0x21c03d8753123e) (w 0x1043b0842300da 0x1eb401580070816 0x392003c0130052 0x1e01480070082)) (q (w 0x1c3d887770d25 0x4c01487ad0056 0x1f0c014c039000f 0xb5c0ad402b8026) (w 0xc003848d012e 0x23542e483c30522 0xc17b40418976 0x1104511404f8522))) (q (q (w 0x14c00f407d8cb6 0x10446a807c810f 0xda03ec4bb0256 0x7c124827100be) (w 0x177409c82b50dc6 0x10403e8441009e 0x1b42de87cf0a02 0xac3eb85c3083a)) (q (w 0x2243f4847b0b92 0x4c01487a5000e 0x16f400b87ce806f 0x1fa43eb878b0056) (w 0x1e9401b80070112 0xa43d2836b0052 0x5c2d987e6802f 0x79a00bc0290f4a)))) (q (q (q (w 0x17cc14e88d5105a 0xb6416b85ab0b4e 0xac60188c90832 0x19201bc01701ce) (w 0x23540ad4041811a 0x124015405f8976 0x10444474049802e 0x4e43ad83db020e)) (q (w 0x1af417c869107d6 0xd8c34186870cb2 0x1242e48007091a 0xac03d891f0ea6) (w 0xec4b04049802e 0x18c41a6843b0086 0xaec5538a231052 0xd541ab805f06c6))) (q (q (w 0x73c1b88a39113e 0xc6c25d833503ca 0x1a1a021c02b002e 0x1c401b80050ada) (w 0x1e2c18d802d11b6 0x32b41a0809d0fae 0x5c014802b01ce 0x1e2c0738cad0092)) (q (w 0xa400b809d0fae 0x10c2df87ce8057 0x5c04e802b0ed6 0xae01487d70f16) (w 0x83c03b89c9096d 0xcd40a280910146 0x10842d880170f9e 0xac01480070c3a)))))))) (q (q (q (q (q (q (w 0x8416e8762802f 0x86009848d0f8e 0x215c2fb83a70031 0x5c2a48007091a) (w 0x274406a81068033 0xa62c0834b069e 0xa41228139009d 0x19843218019052e)) (q (w 0x196c329862d0d3e 0x147c25d8cd9167a 0x24cc4fc848d0116 0x5c2a480070042) (w 0xa6059876e8033 0x86a00cc0070032 0x1c00c802b838a 0x86c2e080070052))) (q (q (w 0x26cc0144019800e 0x1c01080170032 0x6401580068033 0x86c2e080070052) (w 0x2ec5354019800e 0x64c07a80cd0076 0x137c246841d007a 0x251c22d87ff05aa)) (q (w 0x5c2a481450f7e 0x643b18013000e 0x55c07840218026 0x285452b82b50053) (w 0x6400b80210a36 0xae2de87bc8043 0x1a4a01bc0210026 0xdc2de80170f96)))) (q (q (q (w 0x8600c80030042 0x63422d841d01b9 0x1c00b85490626 0x4c01087630056) (w 0x6400186928043 0x14b2015c021002e 0x10ec0158a07078a 0x64003802115be)) (q (w 0x26cc00b4021802e 0x862e080208057 0x1e743d087730d25 0x4c00c80170042) (w 0x1234046800e8033 0x8600c840b000e 0x1a1c46d80710009 0x1efc0538083005a))) (q (q (w 0x5c1da80e7195a 0x1d8c00980210032 0x32ea002c0130006 0x143c4df85f7028a) (w 0x842e48017000e 0x146c60d82b50d26 0x8400b8005005b 0x72431940058006)) (q (w 0x1d8c05381790f7a 0xc2e185750f7e 0x8400c8017000a 0x5c001802d0026) (w 0x4431240058042 0x4600980a501e2 0x142df81710f79 0x4c00b80210032))))) (q (q (q (q (w 0x17545088692800b 0x4c00b8021000a 0xb401481b0805b 0x5c0028a15056a) (w 0x133413440058042 0x14003848d01b6 0xa64c180168043 0xa411c8c2b0605)) (q (w 0x1c24682b5102e 0x8400b87c50a36 0x5c50a8013000a 0x4c01080050f8a) (w 0xb7c06380b88053 0x1405e80ed0066 0xcbc04c402d834a 0x1b940d2801709de))) (q (q (w 0x3c40de88b3000a 0xe3c18182390492 0x1f1400c80e7005a 0x205c0098017000a) (w 0x123415a801f015a 0xa43e8876d0042 0x5c50a8005000e 0x4c00287c50042)) (q (w 0x641ac80168053 0x2fdc36e402d8042 0x39c016861d016a 0x1c01485b10032) (w 0x8400b800706ee 0xb7406d40218052 0xa60028007091a 0x35641b1800d1429)))) (q (q (q (w 0x3842cc8cad0be6 0x15d40e483c10762 0x1f4400b851b01ce 0x8400c87db0056) (w 0x1401480030f8a 0xb2457e400d8026 0x8400b85750842 0x4c003800d0b62)) (q (w 0x1d9414280e8801b 0x1db43b185b10c3a 0x5c003848d001a 0x1a006c013000a) (w 0x21a00cc00504d2 0xb9c65e805b00ae 0x8600680e3000a 0x285415a88170021))) (q (q (w 0x640068007091a 0x5c01080050f8a 0x1600685b50026 0x2c5a003c0c91199) (w 0x25400f400d93c2 0x2d403f80730162 0x30f41ad83c50282 0x1412880f30fe2)) (q (w 0x78402287f08023 0x15409d80110fd6 0x1012008c0050016 0xf1c031831d0076) (w 0x76420e85bd08f6 0x140200bc0050026 0x7040e58053033e 0x1ba4124807f01e2)))))) (q (q (w 0x5c3d580e717ee 0x1dc400580550072 0x1400980110f76 0x2c071801c802f) (w 0x23a00bc005002e 0x4ec304810900ee 0x1d43b187c301ce 0x6600280130b72)) (q (w 0x16dc4e380b50db9 0x11c3e7401d8c12 0x4ec000802312a2 0x39c02c801d0dc6) (w 0x240078019002a 0xc00b85b900ea 0xf800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,140203235876904),(1,1491011),(2,127),(3,18777495616066588343973959022929821700),(4,16979533911),(5,17047003262),(6,2555893127714840090222488850104386),(7,9150404782220089499688),(8,17046446120),(9,229),(11,17047683112),(13,1343636),(18,563012082338586711),(19,17114603665),(23,1548461),(24,8456593494),(26,8486511133005321789481),(28,1974497),(29,1220742),(31,68725987008553),(32,1117010363654545504),(37,125350835830825),(38,69277554835542),(40,125352782102614),(41,1548462),(46,131949851967574),(48,123153758814294),(50,138555109851260),(51,1117010367546884150),(52,136904231075936),(53,117656066662507),(55,2751725573),(58,117656200806486),(60,17114833116),(64,1116971880478408726),(66,1008874494372872279),(73,17114734752),(77,34156065568772145859969028),(79,563012082338553911),(87,138546787590231),(91,121509995061393),(97,9150233644884560765015),(101,1121522759508877353),(105,38085775512842635576008759),(108,9150548896857805217833),(120,1540260),(124,38085258954455229361668140),(128,62128246087721),(138,38085074275327716654104598),(189,17114710241),(192,68726724763669),(193,17114603631),(217,68726255132717),(218,463926289976598566),(245,8389533793),(256,563012083211083824),(273,100064014549046),(276,11879702568),(277,7584096333),(458,140752589291692),(537,14647106643979600658450),(538,140202833838288),(595,12282282119),(780,171521090464356158835883649262087309901865),(825,309519165886922851918186823735),(998,53332152868872),(1041,16107004001),(1048,16711139414),(1063,9371981886633818906665),(1064,68726255394893),(1094,62128917102633),(1151,123157584265312),(1167,68726255362056),(1219,62129655119889),(1245,495452590638030889),(1251,1153061699252314167),(1259,12818825270),(1265,999917878962077719),(1270,463926291654434857),(1310,486444287844851717),(1356,60480052568151),(1363,68726724984891),(1374,8389402718),(1385,47832446959624),(1401,7583875089),(1429,47831507533831),(1508,119687567288493311217205314),(1518,47832447131668),(1523,53332152868905),(1531,180241),(1566,8389402704),(1603,141304357847136),(1614,100066363441206),(1667,136351723798648),(1724,53332152868884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743046 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x20200ac5b9002d 0x1e9c09b814101ce 0x1db43f38093002a 0x192007c017001e) (w 0x127421d844700f2 0xf4c00b85b90276 0x271c3d7400f801e 0x1d401c87610b6e)) (q (w 0x1400b8c870b72 0x9c5fb86e2802b 0x543b587b501ce 0x3c00b85b900ea) (w 0x60c2be4015800a 0x146c01386d707ae 0x142dc80510f36 0x2fdc36d40198026))) (q (q (w 0x1d8c3d680e7004e 0xaec553401d8026 0x19cc00087ae803f 0x39c5fb87b10db2) (w 0x271c2db86dc8003 0x2fdc000860b004e 0xcc407c400181ce 0x15f40d9823d066a)) (q (w 0x1b441eb898715e6 0x43b0801f004e 0x10400c801d0a36 0x3c00180170b72) (w 0x1f42000c005002a 0x1e9c06180198b6e 0x43db80270b72 0x16ec00b800f002a)))) (q (q (q (w 0x443dd4001802e 0x3e00085af000a 0x14c01782290729 0x3c30e800b01e2) (w 0x42d780050002 0x30f44288bc88003 0x1fc40648433157a 0x1e5c3f18009020a)) (q (w 0x4ec02580e70f92 0x3e00980050002 0x4600080130095 0x213c2d8800f0fdd) (w 0x4c3dd87710096 0x129a007c001000a 0x6c029803b034e 0x2c007801581e2))) (q (q (w 0x2f9c3b7400f800a 0x4004803f0002 0x1d842db8034802f 0x16e403a8001002e) (w 0x1f343b64017800a 0x5c03d85af0022 0x1a43db40118002 0x1400780170022)) (q (w 0xe4007c00f0b76 0x1db406c87d08023 0x1f3a00bc0010b5e 0x5ec2a38a990b6e) (w 0x443f587c300ba 0x3e0028013001e 0x46002801300a1 0x4c002804b00c1))))) (q (q (q (q (w 0x16c4065401b8002 0x1a00ec001000a 0x35e4037822b1656 0x3c03580850276) (w 0x6c20580670006 0x27c3b140078002 0x186200fc013001e 0xcd400f851b123e)) (q (w 0x941e9888d1046 0x404001807b0aea 0x7e0028001001e 0x2b4c51e800d0135) (w 0x1d8428d891f01ce 0x1c00f87ad0f62 0xc03d800f0202 0x4c00080050036))) (q (q (w 0x1db406c80188007 0x6c20580030fde 0x192001c0050002 0x7ac00d840b0012) (w 0x1400188ff001e 0xe00280031a0e 0x12340268009015d 0x452003c0050006)) (q (w 0x15340da832f13c6 0x1f540c689bb13da 0x1eac20e847b0b7a 0x140088003001e) (w 0x2dc21a40098002 0x90c1e283090dae 0x151c100857d0472 0x16e4305817b05de)))) (q (q (q (w 0xc428d81450012 0xc00780110446 0x260028001000e 0x1f2406985b70f79) (w 0x3c001848d0ec6 0x140098009000e 0x2f740c08108801b 0x6000807b01ce)) (q (w 0x8e42b480530611 0x151c54c82010eca 0x5ec64e89d70c16 0x3428d80010ee2) (w 0x123400780070012 0x52000c0050006 0x42dd80050016 0x16e42db80168003))) (q (w 0x16ec00280010fde 0x600280010fde 0x2001c0051062 0x3003a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h14 h28 h36 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743046 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1105 85),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3293⟩,⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3651⟩,⟨(R u12 Z576 12),(R u96 Z1648 96),(R Z2694 u100 100),Z3998⟩,⟨Z933,(R u37 Z1910 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4090⟩⟩,⟨⟨Z35,(R u21 Z1143 21),(R u106 Z2261 106),Z3311⟩,⟨Z353,(R (R Z1388 u89 89) u92 92),Z2467,Z3756⟩,⟨(R u14 Z685 14),(R u36 Z1725 36),Z2767,Z4015⟩,⟨Z970,(R u37 Z1959 37),(R u57 Z2923 57),Z4127⟩⟩,⟨⟨(R u65 Z71 65),Z1195,(R u14 Z2339 14),Z3446⟩,⟨(R u65 Z434 65),(R u14 Z1519 14),Z2551,Z3854⟩,⟨(R u96 (R u79 Z811 79) 96),Z1808,Z2802,Z4034⟩,⟨(R Z1036 u92 92),(R u101 Z2000 101),(R u123 (R u121 Z3041 121) 123),Z4143⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1225 96),Z2387,Z3546⟩,⟨(R u12 Z516 12),(R u96 (R u79 Z1582 79) 96),Z2607,Z3913⟩,⟨Z899,(R u37 Z1885 37),Z2839,Z4056⟩,⟨(R u85 Z1064 85),Z2047,(R (R Z3205 u122 122) u125 125),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1109 85),(R (R u106 Z2169 106) u122 122),(R u96 Z3299 96)⟩,⟨Z285,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u79 Z2427 79),Z3666⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 Z1656 96),(R Z2699 u100 100),Z4002⟩,⟨Z943,(R u101 Z1932 101),Z2888,Z4094⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1157 85),(R u37 Z2281 37),Z3321⟩,⟨Z400,(R u21 Z1461 21),Z2476,Z3773⟩,⟨(R (R u14 Z693 14) u142 142),(R u106 Z1756 106),Z2771,Z4020⟩,⟨Z985,(R u37 Z1970 37),(R u57 Z2927 57),Z4131⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1213 96),(R u14 Z2349 14),Z3496⟩,⟨(R u14 (R u12 Z460 12) 14),Z1533,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3898⟩,⟨Z830,(R Z1814 u100 100),Z2811,Z4041⟩,⟨(R Z1040 u92 92),(R u36 Z2017 36),(R u57 Z3106 57),Z4147⟩⟩,⟨⟨(R u12 Z149 12),Z1231,Z2399,Z3608⟩,⟨Z528,(R u96 Z1586 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3917⟩,⟨Z904,(R u101 Z1891 101),Z2850,Z4060⟩,⟨(R u85 Z1069 85),Z2057,(R Z3210 u122 122),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1128,Z2188,(R u96 Z3303 96)⟩,⟨(R (R Z298 u69 69) u78 78),Z1341,Z2439,Z3690⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z4006⟩,⟨Z954,(R u101 Z1936 101),Z2901,Z4098⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),(R Z2299 u173 173),Z3327⟩,⟨Z404,(R u85 Z1487 85),Z2483,Z3817⟩,⟨(R u79 Z773 79),(R u36 Z1770 36),Z2790,Z4026⟩,⟨Z995,(R Z1983 u167 167),(R u123 (R u121 Z3027 121) 123),Z4135⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1217 96),(R u106 Z2366 106),Z3506⟩,⟨(R u14 (R u12 Z471 12) 14),Z1544,Z2583,Z3902⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1831 36),Z2815,Z4045⟩,⟨(R u21 Z1048 21),Z2025,(R u57 Z3118 57),Z4151⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u57 Z1248 57),Z2409,Z3612⟩,⟨(R u79 Z551 79),(R u79 Z1591 79),Z2674,Z3984⟩,⟨Z922,(R u101 Z1896 101),Z2856,Z4064⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3227,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3307⟩,⟨(R u79 Z335 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u14 Z672 14),(R u101 (R u65 Z1692 65) 101),Z2753,Z4010⟩,⟨Z962,(R u101 Z1940 101),Z2908,Z4102⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨(R u1 Z414 1),Z1507,Z2487,Z3822⟩,⟨(R u14 (R u12 Z788 12) 14),(R u36 Z1775 36),Z2794,Z4030⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1988 101),(R u123 (R u121 Z3037 121) 123),Z4139⟩⟩,⟨⟨(R u65 Z118 65),Z1221,(R Z2379 u78 78),Z3522⟩,⟨(R u106 Z505 106),Z1571,(R (R Z2591 u113 113) u122 122),Z3909⟩,⟨Z894,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2830,Z4049⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4155⟩⟩,⟨⟨(R u36 Z160 36),Z1293,Z2414,Z3639⟩,⟨(R Z562 u76 76),(R u96 Z1634 96),Z2684,Z3990⟩,⟨Z927,Z1905,Z2863,Z4086⟩,⟨(R u21 Z1081 21),(R u106 Z2154 106),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1106 85),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u96 Z3294 96)⟩,⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3661⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 (R Z1653 u92 92) 96),(R Z2696 u100 100),Z3999⟩,⟨Z934,(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R (R Z2274 u76 76) u100 100),Z3317⟩,⟨Z366,(R u21 Z1449 21),Z2473,Z3765⟩,⟨(R u14 Z687 14),(R u36 Z1728 36),Z2768,Z4016⟩,⟨Z971,(R u37 Z1960 37),(R u57 Z2924 57),Z4128⟩⟩,⟨⟨Z88,Z1201,Z2343,Z3488⟩,⟨(R u65 Z437 65),(R u14 Z1520 14),Z2560,Z3866⟩,⟨(R u79 Z812 79),Z1809,Z2803,Z4036⟩,⟨(R Z1037 u92 92),Z2009,Z3052,Z4144⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1226 96),Z2388,Z3548⟩,⟨(R u12 Z520 12),(R u96 Z1583 96),Z2610,Z3914⟩,⟨Z900,(R u37 (R Z1888 u5 5) 37),Z2840,Z4057⟩,⟨(R u85 Z1065 85),Z2051,(R (R Z3206 u122 122) u125 125),Z4160⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1110 85),Z2170,(R u96 Z3300 96)⟩,⟨Z286,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u79 Z2428 79),Z3668⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u96 (R Z1657 u92 92) 96),Z2700,Z4003⟩,⟨Z944,(R u101 Z1933 101),Z2895,Z4095⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1159 85),(R u37 Z2287 37),Z3322⟩,⟨Z401,(R u21 Z1462 21),Z2478,Z3810⟩,⟨(R (R u14 Z695 14) u142 142),(R u106 Z1758 106),Z2776,Z4021⟩,⟨Z988,(R u37 Z1971 37),(R u57 Z2928 57),Z4132⟩⟩,⟨⟨(R u1 Z99 1),Z1214,(R u106 Z2356 106),Z3500⟩,⟨(R u12 Z462 12),(R u96 Z1537 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3899⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),Z2812,Z4042⟩,⟨(R Z1041 u92 92),Z2019,(R u57 Z3111 57),Z4148⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 Z1239 57),(R Z2404 u15 15),Z3609⟩,⟨Z532,(R u96 (R u79 Z1587 79) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3981⟩,⟨Z906,(R u101 Z1892 101),Z2852,Z4061⟩,⟨(R u85 Z1073 85),(R Z2058 u100 100),Z3211,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3304⟩,⟨(R (R Z326 u5 5) u15 15),Z1353,Z2444,Z3697⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z4007⟩,⟨Z956,(R u101 Z1937 101),Z2902,Z4099⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),(R u101 Z2304 101),Z3328⟩,⟨Z405,(R (R Z1496 u89 89) u125 125),Z2484,Z3818⟩,⟨(R u79 Z774 79),(R u36 Z1771 36),Z2791,Z4027⟩,⟨Z1001,(R u101 Z1985 101),(R u123 (R u121 Z3028 121) 123),Z4136⟩⟩,⟨⟨(R u65 Z115 65),Z1218,(R u106 Z2367 106),Z3517⟩,⟨(R u12 Z473 12),(R Z1551 u78 78),Z2586,Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2823,Z4046⟩,⟨(R u21 Z1049 21),(R u36 Z2028 36),Z3129,Z4152⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1251 57),Z2411,Z3613⟩,⟨(R u79 Z555 79),(R u79 Z1595 79),Z2675,Z3985⟩,⟨Z923,(R u101 Z1898 101),Z2858,Z4083⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3231,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1140 21),(R Z2218 u105 105),(R u96 Z3308 96)⟩,⟨Z336,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u14 Z674 14),(R u101 (R u65 Z1698 65) 101),Z2764,Z4012⟩,⟨Z967,(R u101 Z1941 101),Z2909,Z4124⟩⟩,⟨⟨(R u65 Z68 65),Z1189,Z2329,Z3425⟩,⟨(R u1 Z415 1),(R u14 Z1510 14),(R u57 Z2490 57),Z3823⟩,⟨(R u14 (R u12 Z790 12) 14),Z1782,Z2796,Z4031⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u123 (R u121 Z3038 121) 123),Z4140⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1222 96),Z2382,Z3524⟩,⟨(R (R Z506 u76 76) u78 78),(R (R Z1574 u15 15) u32 32),(R (R Z2592 u113 113) u122 122),Z3910⟩,⟨Z896,(R u37 Z1873 37),Z2832,Z4051⟩,⟨(R u85 Z1060 85),Z2035,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4156⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1305,(R u79 Z2415 79),Z3641⟩,⟨(R u12 Z566 12),(R u96 Z1636 96),Z2686,Z3991⟩,⟨Z929,(R u37 Z1906 37),Z2875,Z4087⟩,⟨(R u21 Z1083 21),(R u106 Z2156 106),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1107 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u96 Z3297 96)⟩,⟨Z247,Z1331,(R u79 Z2424 79),Z3663⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 (R Z1654 u92 92) 96),(R Z2697 u100 100),Z4000⟩,⟨Z936,(R u37 Z1913 37),Z2886,Z4092⟩⟩,⟨⟨(R u1 Z38 1),(R Z1154 u151 151),Z2276,Z3318⟩,⟨Z373,(R u21 Z1452 21),Z2474,Z3767⟩,⟨(R u14 Z689 14),(R Z1737 u42 42),Z2769,Z4017⟩,⟨Z972,(R u37 Z1961 37),(R u57 Z2925 57),Z4129⟩⟩,⟨⟨(R u1 Z90 1),(R Z1203 u32 32),(R u14 Z2344 14),Z3491⟩,⟨(R (R Z455 u89 89) u105 105),(R u96 Z1527 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u96 (R u79 Z813 79) 96),Z1811,Z2804,Z4037⟩,⟨Z1038,Z2011,Z3095,Z4145⟩⟩,⟨⟨Z139,Z1227,Z2390,Z3551⟩,⟨(R u12 Z521 12),(R u96 Z1584 96),Z2613,Z3915⟩,⟨Z901,(R u101 Z1889 101),Z2841,Z4058⟩,⟨(R u85 Z1066 85),Z2052,(R (R Z3207 u122 122) u125 125),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2181,Z3301⟩,⟨Z289,(R (R Z1339 u89 89) u122 122),Z2435,Z3670⟩,⟨Z618,(R u96 (R Z1658 u92 92) 96),(R u37 (R u21 Z2710 21) 37),Z4004⟩,⟨Z945,(R u101 Z1934 101),Z2897,Z4096⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R u37 Z2290 37),Z3323⟩,⟨Z402,(R Z1470 u157 157),Z2480,Z3811⟩,⟨(R u79 Z759 79),(R Z1761 u100 100),Z2777,Z4024⟩,⟨Z989,(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩⟩,⟨⟨(R u1 Z102 1),Z1215,Z2358,Z3501⟩,⟨(R u14 Z465 14),(R u96 Z1539 96),Z2579,Z3900⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z2813,Z4043⟩,⟨(R u21 Z1044 21),(R u36 Z2022 36),(R u57 Z3112 57),Z4149⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1242 57),(R Z2406 u15 15),Z3610⟩,⟨(R Z538 u15 15),(R u96 Z1588 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3982⟩,⟨Z908,(R u101 Z1894 101),Z2854,Z4062⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2059 u100 100),Z3225,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u96 Z3305 96)⟩,⟨(R u79 Z331 79),Z1355,Z2450,Z3701⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨Z957,(R u101 Z1938 101),Z2906,Z4100⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R u101 Z2311 101),Z3372⟩,⟨Z406,Z1500,Z2485,Z3820⟩,⟨(R u79 Z775 79),(R u36 Z1773 36),Z2792,Z4028⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u123 (R u121 Z3029 121) 123),Z4137⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1219 96),Z2369,Z3519⟩,⟨(R u14 Z476 14),Z1553,(R (R Z2588 u113 113) u122 122),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2824,Z4047⟩,⟨(R u21 Z1052 21),(R u36 Z2029 36),Z3158,Z4153⟩⟩,⟨⟨(R u12 Z158 12),Z1256,(R u79 Z2412 79),Z3632⟩,⟨(R u79 Z556 79),(R u79 Z1596 79),Z2677,Z3986⟩,⟨Z924,(R u101 Z1901 101),Z2859,Z4084⟩,⟨(R u21 Z1079 21),(R u57 Z2083 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1141 21),(R u106 Z2250 106),(R u96 Z3309 96)⟩,⟨(R u79 Z343 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u14 Z683 14),Z1712,Z2765,Z4013⟩,⟨Z968,Z1957,Z2910,Z4125⟩⟩,⟨⟨(R u65 Z69 65),Z1192,Z2332,Z3427⟩,⟨(R u1 Z417 1),(R u14 Z1517 14),Z2511,Z3824⟩,⟨(R u14 Z792 14),Z1785,Z2797,Z4032⟩,⟨Z1028,(R u101 Z1997 101),(R u123 (R u121 Z3039 121) 123),Z4141⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1223 96),Z2383,Z3525⟩,⟨Z512,(R (R Z1577 u15 15) u32 32),(R Z2593 u122 122),Z3911⟩,⟨Z897,(R u37 Z1874 37),Z2837,Z4052⟩,⟨(R u85 Z1061 85),Z2045,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4157⟩⟩,⟨⟨Z173,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2416,Z3642⟩,⟨(R u12 Z567 12),(R u96 Z1641 96),Z2688,Z3992⟩,⟨Z930,(R u37 Z1907 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4088⟩,⟨(R u21 Z1085 21),(R u106 Z2158 106),(R Z3261 u125 125),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1108 85),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3298⟩,⟨(R Z270 u5 5),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u79 Z2426 79),Z3665⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 (R Z1655 u92 92) 96),(R Z2698 u100 100),Z4001⟩,⟨Z941,(R Z1931 u166 166),Z2887,Z4093⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1156 85),(R u37 Z2278 37),Z3319⟩,⟨(R Z375 u136 136),(R u21 Z1458 21),Z2475,Z3769⟩,⟨(R (R u14 Z692 14) u142 142),(R u106 Z1755 106),Z2770,Z4018⟩,⟨Z979,(R u37 Z1969 37),(R u57 Z2926 57),Z4130⟩⟩,⟨⟨(R u1 Z91 1),(R Z1206 u32 32),(R u14 Z2345 14),Z3495⟩,⟨Z459,(R u96 Z1530 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3872⟩,⟨(R u96 Z823 96),(R Z1813 u100 100),Z2806,Z4040⟩,⟨(R Z1039 u92 92),(R u36 Z2016 36),(R (R Z3104 u92 92) u122 122),Z4146⟩⟩,⟨⟨Z141,(R u96 Z1228 96),Z2394,Z3557⟩,⟨(R u12 Z522 12),(R u96 (R u79 Z1585 79) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩,⟨Z903,(R u101 Z1890 101),Z2849,Z4059⟩,⟨(R u85 Z1068 85),Z2053,(R (R Z3209 u122 122) u125 125),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),Z2183,Z3302⟩,⟨(R (R Z294 u69 69) u78 78),(R (R Z1340 u92 92) u122 122),Z2437,Z3689⟩,⟨(R u14 Z628 14),Z1659,(R u37 (R u21 Z2716 21) 37),Z4005⟩,⟨Z946,(R u101 Z1935 101),Z2898,Z4097⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1167 85),(R u37 Z2291 37),Z3325⟩,⟨Z403,(R u85 Z1481 85),Z2482,Z3816⟩,⟨(R u79 Z772 79),Z1765,Z2778,Z4025⟩,⟨Z992,(R u37 Z1974 37),(R u123 (R u121 Z3026 121) 123),Z4134⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1216 96),(R u106 Z2361 106),Z3505⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1541 96),Z2580,Z3901⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1825 36),Z2814,Z4044⟩,⟨(R u21 Z1046 21),(R u36 Z2023 36),(R u57 Z3117 57),Z4150⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1245 57),(R Z2408 u15 15),Z3611⟩,⟨(R u79 Z550 79),(R u96 (R u79 Z1589 79) 96),(R Z2643 u113 113),Z3983⟩,⟨Z920,(R u101 Z1895 101),Z2855,Z4063⟩,⟨Z1076,(R Z2060 u100 100),Z3226,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u96 Z3306 96)⟩,⟨(R u79 Z334 79),Z1358,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3703⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z4009⟩,⟨Z959,(R u101 Z1939 101),Z2907,Z4101⟩⟩,⟨⟨(R u65 Z66 65),Z1180,(R u101 Z2317 101),Z3375⟩,⟨(R u1 Z408 1),(R u14 Z1506 14),Z2486,Z3821⟩,⟨Z777,(R u36 Z1774 36),Z2793,Z4029⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u123 (R u121 Z3036 121) 123),Z4138⟩⟩,⟨⟨(R u65 Z117 65),Z1220,(R u106 Z2372 106),Z3521⟩,⟨(R u106 Z495 106),Z1566,(R (R Z2589 u113 113) u122 122),Z3908⟩,⟨Z883,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2829,Z4048⟩,⟨(R u21 Z1057 21),(R u36 Z2030 36),Z3166,Z4154⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1288,Z2413,Z3635⟩,⟨(R u79 Z557 79),(R u79 Z1599 79),Z2680,Z3989⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),Z2862,Z4085⟩,⟨(R u21 Z1080 21),(R Z2086 u42 42),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1142 21),(R u106 Z2252 106),(R u96 Z3310 96)⟩,⟨(R Z349 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2466,Z3755⟩,⟨(R u14 Z684 14),(R u36 Z1724 36),Z2766,Z4014⟩,⟨Z969,Z1958,Z2911,Z4126⟩⟩,⟨⟨(R u65 Z70 65),Z1194,(R u14 Z2333 14),Z3430⟩,⟨(R Z429 u137 137),Z1518,Z2541,Z3825⟩,⟨(R u12 Z795 12),Z1791,Z2798,Z4033⟩,⟨Z1031,(R u101 Z1998 101),(R u123 (R u121 Z3040 121) 123),Z4142⟩⟩,⟨⟨(R u65 Z128 65),Z1224,Z2385,Z3545⟩,⟨(R u12 Z515 12),(R u96 Z1580 96),Z2594,Z3912⟩,⟨Z898,(R u37 Z1878 37),Z2838,Z4055⟩,⟨(R u85 Z1062 85),Z2046,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4158⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3644⟩,⟨(R u12 Z570 12),(R u96 Z1647 96),Z2691,Z3997⟩,⟨Z932,(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4089⟩,⟨(R u85 Z1103 85),(R u106 Z2161 106),Z3292,(R u85 Z1103 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
