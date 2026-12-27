import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2508842 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716168335497) (lf 8781650092566125265038) (lf 69827176415294)) (node (lf 110510650499207) (lf 11216124826914795126800) (lf 123709622509769) (lf 3309873)) (node (lf 5838659591) (lf 1564847) (lf 53332622934096) (lf 117657408552976)) (node (lf 10805813393) (lf 40136872591368) (lf 130307833036972) (lf 14362894422))) (node (node (lf 1409392645) (lf 1532077) (lf 101553901283135817486237712) (lf 3227907)) (node (lf 918828891648401540) (lf 3691421747) (lf 53332555816989) (lf 3293511)) (node (lf 2214764553) (lf 17248526513) (lf 9445746397715736690848) (lf 126454307012636)) (node (lf 1351717) (lf 745549) (lf 140203907735759) (lf 126458199326806))) (node (node (lf 2617319431) (lf 15906218149) (lf 132505178546321) (lf 3211543)) (node (lf 97316511015053) (lf 34088551759894) (lf 53332690034775) (lf 3178845)) (node (lf 144131132739452940) (lf 13490495621) (lf 60480052543526) (lf 17046986878)) (node (lf 56628003282983) (lf 7315529805) (lf 62129655382064) (lf 16108052592))) (node (node (lf 1122313) (lf 16040468655) (lf 52232641470535) (lf 3326245)) (node (lf 10403094675) (lf 12685107357) (lf 140202833862863) (lf 3342701)) (node (lf 14966595727) (lf 113812943986823) (lf 128108541313192) (lf 15033172020)) (node (lf 127005875364007) (lf 6375989319) (lf 67076786634802) (lf 127005875364007)))) (node (node (node (lf 1106053) (lf 128105521160329) (lf 62128917192783) (lf 140754603065534)) (node (lf 110512261111941) (lf 16174686383) (lf 6376104027) (lf 3244351)) (node (lf 10256777044238822162438) (lf 140200551866551) (lf 53332488618016) (lf 15771762704)) (node (lf 15100813457) (lf 128107668906183) (lf 62129856897071) (lf 1925315))) (node (node (lf 9463472261) (lf 1925295) (lf 114912858284177) (lf 3318163)) (node (lf 96216999387271) (lf 3691405331) (lf 6510321693) (lf 3244363)) (node (lf 2147663880) (lf 1153025970829459616) (lf 59930162520133) (lf 11275624488)) (node (lf 55528088969221) (lf 1679555) (lf 140203773452463) (lf 15033204832))) (node (node (lf 4764917767) (lf 1433647) (lf 8855378520966094717072) (lf 3326231)) (node (lf 7674638256168252850316) (lf 101167352037526) (lf 69825498701903) (lf 3342685)) (node (lf 121506572230797) (lf 47834058006599) (lf 130857454854342) (lf 109962437656616)) (node (lf 56628540203047) (lf 14027432133) (lf 9445818464107210014928) (lf 56628540203047))) (node (node (lf 4899020807) (lf 16040452239) (lf 47834259308566) (lf 3260711)) (node (lf 1946329107) (lf 69823216705591) (lf 14967070935) (lf 3309935)) (node (lf 14966513807) (lf 127008023109831) (lf 1958123) (lf 16107044916)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 8523833435) (lf 8486285992611741450374)))) (node (node (node (lf 1597575) (lf 8560118005452542083208) (lf 44535388905489) (lf 141304358904033)) (node (lf 1155085) (lf 11879686289) (lf 6376087635) (lf 3350935)) (node (lf 12282159239) (lf 17114325175) (lf 141302345474265) (lf 92369446043676)) (node (lf 15100813469) (lf 128107668906121) (lf 69826438291503) (lf 123158724870216))) (node (node (lf 10000375941) (lf 7315267629) (lf 123709085556937) (lf 3227913)) (node (lf 11745222791) (lf 29140413874196) (lf 123709890977949) (lf 3178833)) (node (lf 1270064574820999186) (lf 1614019) (lf 59380406698052) (lf 1597603)) (node (lf 95119098552453) (lf 1794255) (lf 1974385) (lf 139653010145376))) (node (node (lf 13355786375) (lf 4228243495) (lf 5839151123) (lf 3211553)) (node (lf 1543675923) (lf 1531963) (lf 12913288357932669026382) (lf 3162467)) (node (lf 8117288054694580748428) (lf 56629748359175) (lf 1071984270166769830) (lf 126455112319016)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 9445818464106941382832) (lf 88859811120685952352403462))) (node (node (lf 2751537157) (lf 62125695688745) (lf 122060287959238) (lf 3195179)) (node (lf 10182836931262867980292) (lf 1432213954964701230) (lf 17114587351) (lf 3219847)) (node (lf 999903581619568782) (lf 8486430125394151096454) (lf 7584194637) (lf 117659958689846)) (node (lf 26940786647049) (lf 16040730831) (lf 999532) (lf 26940786647049)))) (node (node (node (lf 1089541) (lf 483375) (lf 53331750363153) (lf 141304291786976)) (node (lf 112710479126669) (lf 16174686377) (lf 14967070875) (lf 3293509)) (node (lf 963870385950048390) (lf 17248542909) (lf 9445746397716005191888) (lf 109961632350236)) (node (lf 417827) (lf 8560262138234951729288) (lf 13503584176538181550126) (lf 131954818023496))) (node (node (lf 13221798021) (lf 11879686285) (lf 123709085556881) (lf 3277077)) (node (lf 26940249612297) (lf 34638307581975) (lf 123709890863261) (lf 3227987)) (node (lf 120407060603027) (lf 55530236715013) (lf 1892455) (lf 1335396)) (node (lf 94569074278532) (lf 1053962173398220994) (lf 62129789829200) (lf 17046683748))) (node (node (lf 11208417415) (lf 7449600047) (lf 14564237461) (lf 3178789)) (node (lf 3422740499) (lf 12819341499) (lf 15101321435) (lf 3178861)) (node (lf 8117414157133615890572) (lf 12027736546106405347334) (lf 128108608430249) (lf 12214255668)) (node (lf 100616656707719) (lf 1695823) (lf 1007667) (lf 100616656707719))) (node (node (lf 40134926016521) (lf 62125695672337) (lf 999917878962077846) (lf 3326251)) (node (lf 1237015) (lf 17114325179) (lf 53332690051153) (lf 9664102416)) (node (lf 2214830097) (lf 44535120453641) (lf 7315497005) (lf 15772074038)) (node (lf 26391030841352) (lf 13893165199) (lf 69827243532351) (lf 26391030841352))))) (node (node (node (node (lf 155653) (lf 128104984289445) (lf 1712209) (lf 69826371108926)) (node (lf 110512261111943) (lf 11879702697) (lf 15101272265) (lf 3326257)) (node (lf 5838921751) (lf 17114325167) (lf 436900847076114464) (lf 123154966773776)) (node (lf 1319069) (lf 43985364631560) (lf 1957999) (lf 15033983072))) (node (node (lf 2483200005) (lf 1925293) (lf 101553901350691461298487312) (lf 3252619)) (node (lf 918828892453707908) (lf 3959857203) (lf 6241869853) (lf 3342663)) (node (lf 17593662603272) (lf 17248493745) (lf 9445746396616225063072) (lf 15771861020)) (node (lf 29140078370853) (lf 745551) (lf 140203907735727) (lf 15772336214))) (node (node (lf 4764803079) (lf 15906349229) (lf 132506252353681) (lf 3227927)) (node (lf 6493974569610265067656) (lf 855785096552431766) (lf 69825498701915) (lf 3244381)) (node (lf 121506840682651) (lf 13758931077) (lf 56631426072614) (lf 11274715176)) (node (lf 30239321546759) (lf 6241755205) (lf 132507192074449) (lf 17047576702))) (node (node (lf 1140924423) (lf 11745419407) (lf 52232641372183) (lf 3162407)) (node (lf 10403111059) (lf 12684992669) (lf 15101321423) (lf 3211631)) (node (lf 10403111055) (lf 127008023060679) (lf 1080992019110232232) (lf 819252)) (node (lf 127005875298439) (lf 7449731143) (lf 1040507) (lf 127005875298439)))) (node (node (node (lf 1335429) (lf 6789194545579406164104) (lf 53331750412305) (lf 140754602934462)) (node (lf 110512261177481) (lf 132503030849681) (lf 6241869907) (lf 3277119)) (node (lf 12282159251) (lf 17114325179) (lf 123710025212121) (lf 131951059927056)) (node (lf 1843361) (lf 114912455598217) (lf 69826572574799) (lf 16107724912))) (node (node (lf 10000343173) (lf 1925307) (lf 132506252353743) (lf 3326211)) (node (lf 113809185431687) (lf 29140480991253) (lf 6241755165) (lf 3260747)) (node (lf 2147647496) (lf 1153025970829394080) (lf 59930162520101) (lf 426019)) (node (lf 55528894341157) (lf 1794253) (lf 8855513644349823500462) (lf 126458870415456))) (node (node (lf 4765048839) (lf 3288719399) (lf 8855446076609906933904) (lf 3244315)) (node (lf 7674638256168252850312) (lf 104465886920854) (lf 69825364451415) (lf 3211615)) (node (lf 103914386137229) (lf 56630151028807) (lf 130857454854310) (lf 117659019165736)) (node (lf 56628540137479) (lf 14832771277) (lf 9445818464107210014896) (lf 56628540137479))) (node (node (lf 40134925950983) (lf 8781505959783715618958) (lf 51682885550102) (lf 3309863)) (node (lf 3556941843) (lf 69823216672815) (lf 17114587355) (lf 3342703)) (node (lf 855771900466610318) (lf 118211393151111) (lf 1941613) (lf 17046683700)) (node (lf 1384489) (lf 4058707078566841466894) (lf 8523833403) (lf 1384489)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 62128917192781) (lf 17249067249)) (node (lf 9887797121271134789636) (lf 16174686381) (lf 4501428942933745877018) (lf 3178821)) (node (lf 14429642887) (lf 17114325167) (lf 141302345474257) (lf 10469408796)) (node (lf 15100813457) (lf 8560262142083443769540) (lf 61029808201775) (lf 13422592072))) (node (node (lf 11074117765) (lf 7315234853) (lf 132505178579145) (lf 3326217)) (node (lf 13892706439) (lf 3557064724) (lf 14832853149) (lf 3244369)) (node (lf 10537361555) (lf 1630403) (lf 59380406698020) (lf 13423108168)) (node (lf 94569275629730) (lf 1925327) (lf 62129856946257) (lf 15435874404))) (node (node (lf 10134610055) (lf 3154436111) (lf 1522266157846519826) (lf 3244321)) (node (lf 3422724115) (lf 4228341811) (lf 12913288357382577635406) (lf 3228003)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 130857387475110) (lf 15771959336)) (node (lf 100617059377319) (lf 13758931085) (lf 9445818463007429755056) (lf 100617059377319))) (node (node (lf 4899020805) (lf 62125695688721) (lf 999917878962077846) (lf 3244331)) (node (lf 10537312403) (lf 1432213954964668462) (lf 17114587343) (lf 85771570872336)) (node (lf 999903581619536014) (lf 8486466157489704943750) (lf 7584194605) (lf 123157516910646)) (node (lf 216195324652584968) (lf 14027448463) (lf 999516) (lf 216195324652584968)))) (node (node (node (lf 1409359877) (lf 1342104577880981538) (lf 62127843385361) (lf 3162371)) (node (lf 95118293049477) (lf 132503030800529) (lf 122060556427418) (lf 3342661)) (node (lf 2214780949) (lf 12819243169) (lf 8302034753247350751392) (lf 117658213859356)) (node (lf 811043) (lf 8560262142083443769480) (lf 140203907735783) (lf 139651399532616))) (node (node (lf 7231862348606289805445) (lf 15906250925) (lf 132505178579089) (lf 3293461)) (node (lf 2951623176328392572936) (lf 34088551858214) (lf 14832738461) (lf 3277139)) (node (lf 120409073885339) (lf 1459208065542299652) (lf 56631493189671) (lf 15436374118)) (node (lf 1368103) (lf 1679437) (lf 62129789829168) (lf 15772467302))) (node (node (lf 13355901063) (lf 4058562945784431820814) (lf 1810629) (lf 3195173)) (node (lf 5570224147) (lf 12685107355) (lf 123710025162959) (lf 3195245)) (node (lf 10805797015) (lf 12027736550504854511622) (lf 132506789159081) (lf 1597492)) (node (lf 127005875314855) (lf 5436465223) (lf 811091) (lf 127005875314855))) (node (node (lf 4899282953) (lf 62125695639569) (lf 122060220711062) (lf 3178801)) (node (lf 3691175955) (lf 12819292335) (lf 53332690051105) (lf 100065222246416)) (node (lf 6509830173) (lf 44535120437257) (lf 13429734148748914294828) (lf 131953610063926)) (node (lf 26391030824968) (lf 16040845519) (lf 69826438225983) (lf 26391030824968))))) (node (node (node (node (lf 155655) (lf 101716168319113) (lf 53331750412361) (lf 141304358887647)) (node (lf 92918464454789) (lf 97318524493969) (lf 123159866687688) (lf 3162431)) (node (lf 47832446984211) (lf 2089151) (lf 53332622934048) (lf 9664495632)) (node (lf 15100813469) (lf 43985364615176) (lf 69826572574823) (lf 1597540))) (node (node (lf 4630683653) (lf 1433763) (lf 123709085573321) (lf 3260675)) (node (lf 1171471) (lf 3557187603) (lf 6510321741) (lf 3162443)) (node (lf 2147663892) (lf 855787295642878112) (lf 6913040483) (lf 131951865233436)) (node (lf 29139809902597) (lf 181425459019852) (lf 132507191861423) (lf 131955757547606))) (node (node (lf 2617368583) (lf 15906218125) (lf 8855446076609906966728) (lf 3277079)) (node (lf 7674566190327676371080) (lf 104465954168998) (lf 53332690001999) (lf 3277149)) (node (lf 86322065875085) (lf 918844288368394372) (lf 60480052314150) (lf 100066832859176)) (node (lf 56628540153895) (lf 7315497029) (lf 141303419363537) (lf 139654083887216))) (node (node (lf 40133315338247) (lf 16040452263) (lf 51682885648454) (lf 3211559)) (node (lf 84672462880915) (lf 103916332482716) (lf 17114603743) (lf 3244399)) (node (lf 12819062927) (lf 118210990497927) (lf 131957033337000) (lf 15435874356)) (node (lf 6715398561535624495238) (lf 5302181903) (lf 1007707) (lf 6715398561535624495238)))) (node (node (node (lf 1597573) (lf 8560118009301034123428) (lf 53331750395977) (lf 1153061708313116862)) (node (lf 756683911430455428) (lf 11879686313) (lf 8255152219) (lf 3309887)) (node (lf 14429642899) (lf 12819292335) (lf 123710025179345) (lf 139647641436176)) (node (lf 10805813393) (lf 128107668971721) (lf 69826572574767) (lf 17047249022))) (node (node (lf 11074084997) (lf 1053944579064430754) (lf 123709085573265) (lf 3350935)) (node (lf 11745239183) (lf 3557179428) (lf 12839366271999406604316) (lf 3293515)) (node (lf 1269787) (lf 1153025970560958624) (lf 55531981545509) (lf 1335348)) (node (lf 55528894275589) (lf 1925325) (lf 9372026984762365821102) (lf 15772418144))) (node (node (lf 10134560903) (lf 4228259887) (lf 8855446076609772716176) (lf 3293467)) (node (lf 7674638256168252833928) (lf 12416639145) (lf 69825364418639) (lf 3293535)) (node (lf 121506572181645) (lf 56630687899719) (lf 1071984270166769830) (lf 123156577386536)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 8892402629997261095088) (lf 88858040197222780681601030))) (node (node (lf 1140924421) (lf 1450033) (lf 122610110881943) (lf 3326247)) (node (lf 3557007381) (lf 1432179320012849198) (lf 140202699579599) (lf 3252619)) (node (lf 999887088542466190) (lf 127008023044231) (lf 7584194661) (lf 13087719478)) (node (lf 26940786663461) (lf 14027448519) (lf 8255283293) (lf 26940786663461)))) (node (node (node (lf 1597587) (lf 8560118009301034107016) (lf 53331750395921) (lf 17249067233)) (node (lf 86321394720901) (lf 132503030833297) (lf 14967087323) (lf 3195205)) (node (lf 14429905047) (lf 12819341497) (lf 123709890896033) (lf 100066027552796)) (node (lf 303139) (lf 7969930299079227113608) (lf 13503521126143398363182) (lf 126457259802696))) (node (node (lf 13221601413) (lf 11879686309) (lf 114912724066449) (lf 3260685)) (node (lf 13892968591) (lf 1499191) (lf 15101305037) (lf 3293521)) (node (lf 12550643867) (lf 1613893) (lf 55531914428452) (lf 14362632278)) (node (lf 774711505958748292) (lf 1794243) (lf 62129856946225) (lf 1925220))) (node (node (lf 11208351879) (lf 7449468967) (lf 1810649) (lf 3293473)) (node (lf 5570207763) (lf 4228341787) (lf 123710025195735) (lf 3309923)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 132506789404873) (lf 131952670539816)) (node (lf 96218610196615) (lf 14832738445) (lf 1007715) (lf 96218610196615))) (node (node (lf 2751602697) (lf 26941055115281) (lf 122060287959190) (lf 3260715)) (node (lf 10537312389) (lf 12819325111) (lf 9371954918371161194702) (lf 10939924496)) (node (lf 999903581216882830) (lf 1646665) (lf 7315693645) (lf 12214632502)) (node (lf 26391030841380) (lf 14966972615) (lf 884828) (lf 26391030841380)))) (node (node (node (lf 2483101701) (lf 1433773) (lf 62128917192721) (lf 3187075)) (node (lf 112710479093893) (lf 16174686353) (lf 1810525) (lf 3211591)) (node (lf 1543675913) (lf 12685090993) (lf 9445746397716005191840) (lf 123155772080156)) (node (lf 1351843) (lf 8560262142083443753096) (lf 132507192058063) (lf 123159664394326))) (node (node (lf 1105927) (lf 12684992677) (lf 132506252353737) (lf 3326229)) (node (lf 2951695233922430500872) (lf 34088551858198) (lf 1008927827197264028) (lf 3293523)) (node (lf 981886983818403986) (lf 1459221259950268420) (lf 61029808136231) (lf 1925283)) (node (lf 30239724216359) (lf 5436448837) (lf 508967238280806448) (lf 131956831289446))) (node (node (lf 13356032135) (lf 11879702695) (lf 120960776175764) (lf 3227941)) (node (lf 3025491222364862709779) (lf 12819325083) (lf 140202833862871) (lf 3244397)) (node (lf 10805797007) (lf 118211393167559) (lf 131957033582792) (lf 13422362676)) (node (lf 127004935774343) (lf 6376005711) (lf 811059) (lf 127004935774343))) (node (node (lf 79791760605864921497911300) (lf 11215841098488869093392) (lf 15101272279) (lf 3211569)) (node (lf 5838659603) (lf 1564855) (lf 53332689952801) (lf 13087408144)) (node (lf 6509830161) (lf 43985364631620) (lf 132507057627309) (lf 139650191573046)) (node (lf 92919941079177) (lf 14966972559) (lf 69827176546398) (lf 92919941079177))))) (node (node (node (node (lf 1161947396767268868) (lf 128104447385737) (lf 62127843434569) (lf 140754603065566)) (node (lf 110510650499205) (lf 11879702673) (lf 1794139) (lf 3211583)) (node (lf 47832446984199) (lf 12819325111) (lf 53332622835744) (lf 126453501706256)) (node (lf 1319057) (lf 128107132035271) (lf 62129856897103) (lf 15436636262))) (node (node (lf 4630814725) (lf 1532079) (lf 132505178595529) (lf 3293443)) (node (lf 9731956871) (lf 3959873587) (lf 53332555702301) (lf 3195211)) (node (lf 1476558856) (lf 1153025970829459632) (lf 1594330349893869602) (lf 139648446742556)) (node (lf 55528894308389) (lf 1695949) (lf 140203773452495) (lf 139652339056726))) (node (node (lf 2617434119) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 3293463)) (node (lf 7674638247921714299016) (lf 104465954168982) (lf 69825498701911) (lf 3293533)) (node (lf 103914386186381) (lf 1630279) (lf 131407143297191) (lf 13087604776)) (node (lf 56627600613383) (lf 7315628109) (lf 141303419314353) (lf 56627600613383))) (node (node (lf 2751537159) (lf 16040583343) (lf 51682885648406) (lf 3227943)) (node (lf 1220629) (lf 1564735) (lf 140202699612375) (lf 3285391)) (node (lf 14966546575) (lf 127007083520135) (lf 1941739) (lf 1925172)) (node (lf 8486322024707362447522) (lf 7449862223) (lf 1007675) (lf 8486322024707362447522)))) (node (node (node (lf 1335431) (lf 8560081976655523119240) (lf 62127843418185) (lf 140203706269886)) (node (lf 900812293645844612) (lf 97318390276241) (lf 6241869851) (lf 3326271)) (node (lf 118209782145171) (lf 140200551833775) (lf 123709890961617) (lf 10940022812)) (node (lf 123705863938193) (lf 119311039013001) (lf 69826438291535) (lf 117661166649416))) (node (node (lf 13221568645) (lf 3288703013) (lf 132505178595473) (lf 3178761)) (node (lf 13892722831) (lf 3557179412) (lf 15101305051) (lf 3342667)) (node (lf 1270046982634954770) (lf 1153024871049330848) (lf 59930162274341) (lf 12215148598)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 9372022478413690945710) (lf 131956428636256))) (node (node (lf 11208302727) (lf 7449485359) (lf 6107619411) (lf 3178785)) (node (lf 1204243) (lf 12416630952) (lf 12913153249393756520526) (lf 3318163)) (node (lf 6936696433977169445004) (lf 47833655336967) (lf 127558852591782) (lf 11275108392)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 9445818464107209818288) (lf 88859811084653856798556166))) (node (node (lf 40133315338245) (lf 26941189333009) (lf 119311441649815) (lf 3162411)) (node (lf 3556941829) (lf 1432213954964701238) (lf 14967038159) (lf 3187075)) (node (lf 999903581619568790) (lf 7896134315035445444742) (lf 62129722662989) (lf 109963377180726)) (node (lf 22542605918217) (lf 14966989007) (lf 8188166236) (lf 22542605918217)))) (node (node (node (lf 873787397950718084) (lf 483373) (lf 62128917192777) (lf 17248952545)) (node (lf 95118293082253) (lf 11879653521) (lf 14832853147) (lf 3227973)) (node (lf 118209782145159) (lf 12819341489) (lf 141302345441489) (lf 13087506460)) (node (lf 319523) (lf 8560226109437932765320) (lf 13503584177088541343790) (lf 15772221512))) (node (node (lf 11074183301) (lf 12685025453) (lf 132506252353741) (lf 3227925)) (node (lf 927837190414786694) (lf 34638307680295) (lf 15101304989) (lf 3162451)) (node (lf 14698127515) (lf 55530505183301) (lf 59380406452260) (lf 15033720928)) (node (lf 92370051022980) (lf 1925339) (lf 62129856716849) (lf 16107044964))) (node (node (lf 13355835527) (lf 4228243471) (lf 14832836757) (lf 3326241)) (node (lf 1812127763) (lf 549473243359494170) (lf 140202833862875) (lf 3342691)) (node (lf 8117414155484147122316) (lf 12027664488512367419398) (lf 132506789404841) (lf 139649252048936)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 1007699) (lf 127005338443943))) (node (node (lf 4899086345) (lf 62125695672361) (lf 118761685827734) (lf 3309867)) (node (lf 85771907383428) (lf 1564859) (lf 1843297) (lf 92368640737296)) (node (lf 1318945) (lf 44535120453701) (lf 7315693613) (lf 126456051843126)) (node (lf 22542538801160) (lf 16040714439) (lf 2089087) (lf 22542538801160)))) (node (node (node (lf 4630585349) (lf 1417379) (lf 101553310987325458780586000) (lf 3195139)) (node (lf 112711552966797) (lf 8855234388183685070992) (lf 6510321755) (lf 3227975)) (node (lf 2214780937) (lf 17248526521) (lf 9445746397716005126304) (lf 10469802012)) (node (lf 1368227) (lf 647245) (lf 132507192058031) (lf 14362116182))) (node (node (lf 1543577607) (lf 11611185293) (lf 123709085524113) (lf 3162391)) (node (lf 2951695242168969052172) (lf 30239925518358) (lf 1826911) (lf 3342675)) (node (lf 1286173) (lf 13758963909) (lf 60480052543558) (lf 16107462768)) (node (lf 25841275035655) (lf 6241787981) (lf 62129789599792) (lf 139653412798566))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 1761367) (lf 3309861)) (node (lf 10134659219) (lf 104466222637210) (lf 15101321431) (lf 3309933)) (node (lf 14966595739) (lf 127007486189767) (lf 131957033582760) (lf 14362001460)) (node (lf 100617059360903) (lf 7449747535) (lf 679987) (lf 100617059360903))) (node (node (lf 92918464454791) (lf 11216124826914795126824) (lf 14564384969) (lf 3260721)) (node (lf 3691175943) (lf 17114325175) (lf 53332555735073) (lf 109960827043856)) (node (lf 1297089471455658000) (lf 360328107062231048) (lf 131957302050988) (lf 13423370312)) (node (lf 128104984289447) (lf 16040714383) (lf 69827176546366) (lf 128104984289447))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11923e3c38d0889 0x131423247c9869a 0x178c30047cb86a6 0x8f411f814e8f9b) (w 0xbe4181822c8f9f 0xc0e2eb860085f3 0x148a3e8c559072d 0x13b423847d38c2a)) (q (w 0x150c2ee82be8fab 0x1f661a6846a8faf 0x86c17581bd0575 0x188c32c8673035e) (w 0x1c30d86210c3a 0x1f7613480b68fb7 0xee23efc5850bfd 0x119a3f0c4e309b2))) (q (q (w 0xa8415e47e38bbe 0x136c1ae84728fcb 0x1fa607682ae8fcf 0x8b2334c6e70cd1) (w 0x14fa3f5c2f70602 0x1bc435347ed8a4a 0x139430a851c8fdf 0x13c423a47f18316)) (q (w 0x182a3f9c75f0ed6 0xc4416347f5860a 0x1fe61b184768fef 0x17f23fdc4df08e9) (w 0x1ffe23287fd8bae 0x13c423cc36508f1 0x200e146822c9003 0x94e12b82530575)))) (q (q (q (w 0xac212bc33f08b9 0x18a432348058542 0x19dc36786ac8c53 0xb22323c21b074a) (w 0xfa43ff480783b2 0xd9400b43e587ca 0x86c316867887d3 0x1ffe2ee85348cf3)) (q (w 0x1922321c6ed0c85 0xd9423b46498c5a 0x12ec079845c9013 0x74c161480b867e) (w 0xc26184822c901b 0x18021f4c33307d1 0x19dc10d480f8bd2 0x204624b851c8cef))) (q (q (w 0xcb209cc1390935 0xb2439748138532 0x12a42f94815833e 0x20662b685f4902f) (w 0x13d240dc4bb04ad 0x5cc0b583f50932 0xe943f786e2903b 0x1bb4310481f8b2a)) (q (w 0x7da410c0070ce6 0x12942804823804e 0x209e15082ac904b 0x14ca414c6ed0d51) (w 0x131c232482b8baa 0x20be15082ba905b 0x18aa418c1a70a69 0x38c08c462b8c5a))))) (q (q (q (q (w 0x20ce0d381f48c5b 0xca241ac5e30be5 0x15b43bd483785ea 0x105c28448398eea) (w 0x174411d85c89077 0x11aa11dc5c90b02 0x15cc2f8483d8206 0xcb417187ea907f)) (q (w 0x4a2420c183065e 0x1074283484381f2 0x188c3108006908b 0x188e0c181728c43) (w 0x172c2e883cd0b01 0x212609a816e908f 0xe02425c0750251 0xf142f7484d80f6))) (q (q (w 0x214620b8382909f 0x4d40aa485380f6 0x2086410821a90ab 0x86a42bc4170ea9) (w 0x177415d46738ce6 0x1d240ed876e90b3 0x21762ea853090b7 0x126a354c6a90749)) (q (w 0x2186275885f826e 0x218e20b841d0dfd 0x219603d80770ded 0x1a433c5d90c01) (w 0x5ba30dc61d0c36 0x5ec282461d8266 0x21ae17f860890d3 0x1c02436c0f908d5)))) (q (q (q (w 0x3fc094486f80ea 0x21ce0c3832490e3 0xafa43ac0e70249 0x177c15f48778542) (w 0x1ec094487988d2 0x21f6188860e90f7 0x7da43fc0ef0255 0x4cc0a94881834e)) (q (w 0x221604b80c89107 0xabc443c5d90be5 0x222e04d81589113 0x5ca446c2fd02e5) (w 0x22020a1c1750286 0x131c3ab417580f6 0x4cc072488f8e96 0x18b40b9489181e6))) (q (q (w 0xc2c307462d82e2 0x22562ec82ae9127 0x32c06183cf0889 0x226609b8152912f) (w 0x17ba070c0e102d9 0x1fbc365489b8ada 0x227626987ef874a 0x117244fc263016d)) (q (w 0xfb428d48a1866a 0x22962ee85329147 0xf342e548a78562 0x1ec0fc48a98ba2) (w 0x22b62ed853e9157 0x106c1c148af88d2 0x22ce05680ca9163 0x157a45ac5850bf9)))))) (q (q (q (q (q (w 0x12041ca8399087a 0x98411b829e916f 0x11c245cc32d0652 0x64417248bb89b6) (w 0x135423848bd865a 0x23060878476917f 0x230e03d80750dfd 0x231617082e30459)) (q (w 0x1502463c4e50c15 0x1bc434a48c98a4a 0x163c2c886468d2b 0x23362ed85429197) (w 0xcb419782fb1189 0x8b44628836919f 0x20de46782930512 0x148a468c5d50a7d))) (q (q (w 0x178c2fe48d38862 0x1d6c3b387e091ab 0xcbc14987ea8fc3 0x137c29048d78652) (w 0x10ac26d852091b3 0x23762b685f091b7 0x117246fc3470aa5 0xa443f548e1893a)) (q (w 0x9aa471c329065e 0xd1c2a748e5815a 0x150a474c1bb11cf 0xbd411648eb868e) (w 0x23be09a82de91db 0x11d2478c2ff0589 0x4d40a948f388fa 0x1e941a6879891eb)))) (q (q (q (w 0x23e620d838491ef 0xb22315c62b000d 0x2b40b948fb83c6 0x23fe05380ca91fb) (w 0x173a184c30f0611 0x16142dd430f8ad6 0x97612e82c29203 0x150a481c41b0b81)) (q (w 0x241e1a689058a4a 0x242602780550185 0x242e3cc827b0dfd 0x24360c587eb0659) (w 0x89e10e822705c9 0x97617d825d0659 0x182a172c5e30bfd 0x176415e890f85ce))) (q (q (w 0xe9441486969223 0x8b4185860a9053 0xcc11f81b48617 0x1f761ff87dc9227) (w 0x244a44fc055113d 0x67c0f34913833a 0x16be2b485ae83cf 0x16aa1b9c33306e5)) (q (w 0xccc1b845ab8ad2 0xdbe199836e86e3 0x1f9a1a2c3310689 0x67c0f247e78902) (w 0x7a60cf81e883cb 0x15fa2d6c5690b59 0x159c2c0457f8ace 0x6d60ce81b48b03))))) (q (q (q (q (w 0x6e20dbc19d036d 0x6740d941b9833a 0x7360cb81cc8367 0x73a0e8c19703a1) (w 0x6540d74197832e 0x73e0888806835f 0x238a400c1131001 0x13341f248e3830e)) (q (w 0x1f6e0ca87da87cb 0x1a313c627000d 0x1894003461f8c3e 0x1896337821a800f) (w 0x86a337c6710435 0x1a941d2421b8cea 0x19d635383a48ce3 0xe92352c6ab0749))) (q (q (w 0x1abc1d246a78d5a 0x1aae35e8452874b 0x114a356c6b908a5 0x1afc22946af8d76) (w 0x114e35b84528d73 0x149a35bc6d30a4d 0x1b5429346bb8dae 0x149e36885268d7b)) (q (w 0x18fa342c6ef0d09 0x1bbc331463f8dde 0x189637786248cc7 0x114a338c6ef0ce1) (w 0x1bbc29344538dde 0x196e378865a8a4f 0x187a35fc6f10db5 0x1bc4337461f8de2)))) (q (q (q (w 0x19d637886748cdf 0x18da318c6ed0c61 0x1bb432e46378dda 0x199e37686668cbb) (w 0x1a7a34bc6ed0d2d 0x1bb4356469f8dda 0x1ade37686b68d5b 0x19fa31ac6e70c69)) (q (w 0x1b9c003467f8dce 0x86e373821a800f 0x18ea352c6e70d49 0x1b3c326463b8d9e) (w 0x195636786548c9b 0x1a8234cc6cf0d31 0x1b3c35a46a18d9e 0x1b1e36786c68d6b))) (q (q (w 0x189a366c6cf0d99 0x1b3c35346278d9e 0x1aae36786aa8d4f 0x1982347c6910d1d) (w 0x1a4433646618d22 0x18ce34886328cdb 0x195a31ec6910c79 0x1a4434146578d22)) (q (w 0x1a463c480168d07 0x5a1d7c3af002d 0xccc00b43318662 0xea61d480168667) (w 0x5a1dac3b5002d 0x1e1400b46cf8e8e 0x1b4e3bf80168da3 0x5a36ac78d002d))))))) (q (q (q (q (q (q (w 0x1e0400b46d78f16 0x1b9e3b680168db7 0x5a376c787002d 0x1d6c00b46ef8f06) (w 0x1bf637e80168de3 0xee200bc717002d 0x1cc41dc4015802a 0x3600683b88e2f)) (q (w 0x1c5a008c0110771 0x1cf434843b98e7a 0x73e16681ce8d23 0x1af235dc19b0d75) (w 0x66c29346bd8336 0x66e0cd86b68a4f 0x1b4235bc7290d9d 0x1ccc36946cf8e72))) (q (q (w 0x1b4e3a086d48da3 0x1b6a36ac73f0dad 0x1cbc37346d78e6a 0x1b9e39d86ec8db7) (w 0x1bc2376c7370ddd 0x1bd437e46ef8e5a 0x5e38780168de3 0xab237ac1a7114d)) (q (w 0x208237ec1a70ffe 0x694387c2a50546 0x153a38bc2b3055e 0xa84157473183b6) (w 0xc2618482c68e8f 0x1d6e3ae834d0ec9 0x11ac228834f0c41 0x16143b2476d88ce)))) (q (q (q (w 0x76c2a5477f8ed2 0x9ec03a81fa8f03 0x1e160d382ac8f07 0xca4143829111d9) (w 0x17643c24787865e 0x17542f7478991ba 0x105c1c2478b8a66 0x7040e388208f1b)) (q (w 0xa44143822c9043 0x23b607d8620914f 0xe92407c4c3101d 0x16e2204c4090826) (w 0x71446449158ade 0x4240038644922f 0x24662c583a48c8b 0x3ec48dc2a90579))) (q (q (w 0x247e1f383a4923b 0xbca490c4c30a09 0x1df210cc2ef0432 0xaf2177c2fd060a) (w 0x29c0b942f38bbe 0x18e600386389247 0x1f52490c4a11241 0x161429f492586ba)) (q (w 0x25406649278a4a 0x24ae0e182be9253 0x1f0c00680110da5 0x25404380cc925b) (w 0x23fe04088fe925f 0x332498c3050655 0x254043800d0852 0x29c04b80c29267))))) (q (q (q (q (w 0x23b607f88ec926b 0x24de38c83630e41 0x14c223cc11308f1 0x178c46e49398ada) (w 0xc9417f86189277 0x58c0a7493d865e 0xf4c01a8344927f 0x250e2f385f29283)) (q (w 0x17fa4a2c3050c1d 0x173a4a3c24d049e 0x60c49849498b06 0x253608a84769297) (w 0x24c24a7c3470705 0x189433d49318c26 0x9429b49518502 0x255633886b092a7))) (q (q (w 0xd8c23849578842 0xcec315869a92b3 0x11fc23a495b804a 0x239618688e492bb) (w 0xe924afc11512b9 0x92c16046838d06 0x61c4984961849a 0xef442e85ee92c7)) (q (w 0x14ac2f049658aea 0x18e631c80f092cf 0x150a4b4c1831261 0x1494299496b8092) (w 0x25be1f3853e92db 0x11c4b5497187c2 0x25ce1de833a92d7 0x25d62aa83630a9d)))) (q (q (q (w 0x14c24bbc59b0ba1 0x6a44a949798a4a 0x25ee20286a892a7 0x25f61d183a10841) (w 0x14da4bfc2ff064d 0x17fa4c0c3c3078e 0x354229498385da 0x166c30649858916)) (q (w 0x26261b18548930f 0x183a4c5c52512d5 0x11041cb498d89e2 0x264603d8382931f) (w 0x132428383df0bf9 0x26562bb85f09327 0x17c24b3c5ed12cd 0x10141c1485d90ba))) (q (q (w 0x26660688638932f 0xe124cdc0390661 0x20ac4ca499d8832 0x19c43849958aee) (w 0x5400886ce933f 0x8c42fa49a1801a 0x6a403881fa9347 0x269e23f87f8934b)) (q (w 0x15424d4c4f112bd 0x12fc3e645518b36 0x266e0ce899a9357 0x16524d6c6130c15) (w 0xc144d649af8dca 0x26c62f585fe935b 0x26ce057842f0191 0x10bc2ce83690801)))))) (q (q (q (q (q (w 0xcca2cec4ef015e 0x1b7c2bd49b5802a 0x1bac2ca49b78d4e 0x26ee17c86089373) (w 0x1b5a4dec59b0a95 0x1e8c00a800d0022 0x270608b8476937f 0xd1c23d49c386ca)) (q (w 0x184c14989ba938b 0x271e19c83809377 0xcaa4a4c56b1291 0x22a24e4c29d030e) (w 0x166c4dd85550b36 0x11fc4ac49cb8c26 0x3e41a3847292b3 0x132426186a6939b))) (q (q (w 0x132426186a8939f 0x1f0c00a892c93a3 0x274e08a87f6925b 0x11124eac56d0b81) (w 0x105428449d787da 0xa4c144822c93b3 0x276e20c85068527 0x26d24eec0f91389)) (q (w 0x1b524dac35d06ca 0x277e3e080150022 0x11c24f0c5e50bdd 0x16aa4f1c35d09de) (w 0xf0c19d426784ce 0x23240f685ba93cb 0x44c36949e78a66 0x27ae04c815893d3)))) (q (q (q (w 0x3224f6c5a30c11 0x30a4f7c28b015a 0x16144f349f1814e 0x1dc4ce49e78a4a) (w 0x27ce1f08506933b 0x4a24fac40506fa 0xd2c4b749f780d2 0xcdc2ba853092df)) (q (w 0x25c64b8850693f3 0x23b44fdc1cb057d 0x27f633b86730c4e 0x27fe1ef83db0a7d) (w 0x1b8c2cb497192e2 0x32c01480c89403 0x280e0e982c48053 0x1b3a502c4e708e1))) (q (q (w 0x175c2f94a07821a 0x282e36c857a9413 0x14824edc17d13b5 0x283e2718a0d884a) (w 0x28a508c5850b71 0x8e401883d5029a 0x2172018c0c50196 0x166c4dd414d8ada)) (q (w 0x136c028837087ab 0x14c24ddc47508ee 0x141a509c5250ad6 0x2b40b54a15882e) (w 0x11d41fa8370942f 0xd2c29f4a1988ee 0xe5a50ec5871437 0x23343e443978806))))) (q (q (q (q (w 0x3e416181bb119b 0xd343e687d905ce 0x42c08886b6943f 0x288e1fd85aa9443) (w 0x2102512c05903d1 0x18aa513c2e1114e 0xe943b680fd0202 0xf941f54a298d52)) (q (w 0xfae2c5834907cb 0x238a515c5251271 0x229c19248e3944e 0x1dc47c4a27830e) (w 0x28be20185be945b 0x22c2518c43d0ba5 0x130428248b180ee 0x10f42904a33893e))) (q (q (w 0x28de0818468946b 0x28e60bd80ed0249 0x146251dc5a30c19 0x117251ec43d0902) (w 0x146a51fc0f50682 0x110c28f4a418312 0x291621d83d69487 0xd7e2d3835f0a91)) (q (w 0x228a523c59b0c0d 0x138430648a389b6 0x185c28f4a498b42 0x2936272860c9497) (w 0x293e2d084f30c19 0x6ba528c0ed0e8d 0x3e43fd4a538cba 0x295e216852094ab)))) (q (q (q (w 0xfd623a83f508ed 0x147252cc5830a7d 0x64428f4a5b896e 0x297e0c4852094bb) (w 0x2986238805b08e9 0x298e030829b041d 0x4a2532c11308f5 0x99c3054a6780ee)) (q (w 0xa6c2e842678c0e 0x21160be884494d3 0x11ea535c5d90579 0x137c23c4a6d86d6) (w 0x204624c881094df 0x147a538c4310a35 0x139428f4a73896e 0x29de271852094eb))) (q (q (w 0x126a53cc4e30a35 0xfc43064a7b89ae 0x139452f4a7d87de 0x29fe04c80cc94bf) (w 0x109c2e84a818876 0x2a1607387469507 0xe72543c37108e1 0x76c1084a89887a)) (q (w 0x2a3618882ca9517 0x181a547c2550b2d 0x21c1ca4a9189ba 0x2a563f182be9527) (w 0x200a130c2610b59 0x1441b948038506 0x2a5e1c9839d07ee 0x2a661e384890749)))))))) (q (q (q (q (q (q (q (w 0x2a6e17482eb0c8d 0x14fc2a182550399 0x17bc1e1837c953b 0x141a54fc571081e) (w 0x382550c383023e 0xb7409e40e181be 0x40c3f182bc827b 0x1f0400689de85bb)) (q (w 0x8c3158a9893bf 0xab42f982af0be2 0x12ec25989de9547 0x1c3e38782ae954b) (w 0x205a09ec13d02d9 0xff423d48178bc6 0x83a553c0b706d2 0x2aa604281b1051e))) (q (q (w 0x16aa555c2330be9 0xab2556c26907fe 0x12c2344aab9556 0x14ca557c107057e) (w 0x6641564ab18ada 0x76c1624195832a 0x280e17d8a028333 0x201a559c49d1069)) (q (w 0x20a44b94ab5822e 0x2ade0be85069053 0x12fc2334ab9898e 0x1ff42334abb8c1e) (w 0x2af603a812a8ffb 0x1aba55fc3c506f9 0x12fc3064ac18d4a 0x178c26385fc9587)))) (q (q (q (w 0x2b1e2548508958b 0x23ca564c57b0be1 0x5e40954acb89e2 0x6560ca872a959b) (w 0xdba395c2ff1025 0x16e2409c54b07ee 0x5f42824acf8b06 0x2b4e08d846a95a3)) (q (w 0x2a0a398c8130e61 0x39c45048138b42 0x2a0e1f785229143 0x2b5621e84830a45) (w 0x264c1ed85d71059 0x5644a0845c95af 0x29be2408a6e9283 0x26524b1c29d12c5))) (q (q (w 0x13341f54995845e 0x11341d3844a87d7 0x11361d689ca8897 0xfaa4b2c3bf12c9) (w 0x149441843eb880e 0x272e0d388269063 0x2b6635486970675 0x7da56dc1ad0561)) (q (w 0x290a56ec1c700ce 0x1ad436f4a438c22 0x2b86201838295bf 0x11a2571c43f0a45) (w 0xd34572c45101fa 0x17f4315891895cf 0x6542eb844f08a2 0x93442c85409233))))) (q (q (q (q (w 0xd3429f4859849e 0x49a575c52515d3 0x1ed44d04aed8206 0x10f424185189343) (w 0x2bc602081cc95df 0x4ac09480d112b5 0x3f42334af3832a 0x12dc0c8852295eb)) (q (w 0x2bde30b843d0906 0x134633a86cb09a1 0x14c257cc34d08d1 0x14c62ed83370ade) (w 0x2bee08282a9057d 0x183a57ec1031529 0x20ac46e4aff8b52 0x229c37f4b018ada))) (q (q (w 0x2c0e20b841d0f2e 0x2c1620e84190f31 0x4400680150de1 0x2a0c28e4b078e12) (w 0x10dc25c851e9507 0xbf416682c29613 0x122c24885009617 0x92c12a85be961b)) (q (w 0x231e18288c6961f 0x2c4616681db11e1 0x11ca589c4910d5d 0x22fa58ac05900ba) (w 0xd045494b1786c6 0x17a426585fc9527 0x2c6e53585fe9633 0x191a58ec6a306b1)))) (q (q (q (w 0x2c7e0ca84cb099a 0x2c8621c842d0019 0x2c8e28383bf0a09 0x1c5a465c1951195) (w 0x6544104717832a 0x186e0ca861a9043 0x187a003c195000d 0x654315461f832a)) (q (w 0x18860ca86208c57 0x19da313c1950c4d 0x65433c4677832a 0x19ce0ca86728cf3) (w 0x19ba312c1950c49 0x65410d466f832a 0x1db60ca876c8437 0x191a322c1950c89))) (q (q (w 0x6544a84647832a 0x256e0ca895a92a3 0x266231cc1950c71 0x6544764999832a) (w 0x27f60ca89fc91db 0x2a6a514c1951451 0x6543874a9b832a 0x6560ca8aa28e1f)) (q (w 0x65a551c0f30d6d 0x19da592c6270cd6 0xd442a14b278c4e 0x1f430d862e9653) (w 0x6bc313865e9657 0x19cc33381cc965b 0x2cbe20b85be839b 0x5400680110dd9)))))) (q (q (q (q (q (w 0x18ac1d24b318f5a 0x10141a4837c9667 0x2cde0c6832a966b 0xafc59cc5dd0a81) (w 0x724175882e9677 0x2cfe0878474967b 0x55e0ab815f02b1 0x5620afc1a70561)) (q (w 0x12b2121c2450486 0x123c122c6710d82 0xabc0118b2c891f 0xabc3b54b2d855a) (w 0x2d062f985d90bc6 0x162c2fe83dd0b71 0x2d160d582ac9687 0x2d1e26284c10d51))) (q (q (w 0xd0422e802b0729 0xa8408182bc9693 0x2d360ed85529697 0x159c2b4843d0b91) (w 0x2d4617f87c2969f 0x1f0c5a9c4c70f99 0x1f025aac2e7060a 0x105c5abc709053a)) (q (w 0x1e5c25f85010832 0xaf407c89a708ea 0x3cc3484b598542 0x269c1b6894101ea) (w 0xaf40dd80f90aa6 0x12742548723105e 0xbf43bc82a116b2 0xb9c2b48b55137e)))) (q (q (q (w 0xecc59883170636 0xaf218bc3b7075a 0xb9c3bc82a114aa 0x2d2c3bc431b85fa) (w 0xb9c18d87a305fa 0x69c3da4317862e 0x152c0dd81f50637 0x1e243e046918ad2)) (q (w 0x1d4c34885551342 0x1a461db83b3075a 0x2d5452ac4830f59 0x1a442ac89890f46) (w 0xc5e18b856904da 0x240c348c56d0f69 0xecc14b8b0704da 0xc5c3cb83ad076e))) (q (q (w 0x7ea5aac2990f82 0x7ea18dc07b0636 0xc6c3a94b59834e 0x9b418b879716aa) (w 0x7fc0f243178ece 0x1aa434f83588637 0x29961b68a6496ab 0x2d5a5adc1c5105d)) (q (w 0xb940fc858500ea 0xc143bc87c3038a 0x1eec173826d05fa 0x1f7a5aec753062e) (w 0xa645ae47df8bc6 0x1eec17387df0f82 0xc5e18287c3062e 0x191a20fc955083d))))) (q (q (q (q (w 0xc5c3044b5d8ae6 0x71457e4b5f8ad2 0x2d8e0d3876696c3 0x184c3e0856d12da) (w 0x2d7e3a987b516be 0x256a5b2c1c503f1 0x2d8c0fd4b6781d6 0x16fc1a3839696d3)) (q (w 0x1f042af8585124e 0x1ec3848797053a 0xcd40fd806100ea 0x9b43b381a71062) (w 0x2d7c3e187530a72 0x289416343978f6a 0x18545264a25858a 0x170420e87ad16bf))) (q (q (w 0x2c1c13685690ada 0xeb41db83b3052e 0xc5c1cb82990f82 0x2db62b4898c96d7) (w 0x14225b5cb6b0f69 0xd341be4b6f82fa 0x1f0c348890096e3 0xe5c14c87c116d6)) (q (w 0x64c291439784da 0x17ec517852096d7 0x177c25f82bd0316 0x28be0818a3708d6) (w 0x79414b80b70c59 0x18b618b83b30452 0x18b402a805902e5 0x6ec54a84bf0316)))) (q (q (q (w 0x40c51783470a9a 0x26243d1826d0ef2 0xe5c3dd86090f86 0x2d3c3e08569062e) (w 0xcd449c89a08c5b 0x7e42ed8061073a 0x64c29084bf08ca 0xd1c3a9829f087e)) (q (w 0x152c2a481bb03b6 0x9b45a787c10c5a 0x26243d182290446 0xedc1cb87bb0ad2) (w 0x2682316c3ad0766 0x1d4c5a7c7671066 0x152c0dd81db16e7 0xedc1d983ad04da))) (q (q (w 0x2dd61cb87bb0ad2 0x6ec5bbc3470a99 0x1de40818a9508d6 0x18b459884c716ea) (w 0xecc1db89890f46 0x1eec30487c3075a 0x18b62b48317072e 0x1c225bcc5690a91)) (q (w 0xe0c3a98077052e 0xd1c2a44b7b9322 0x15243dd4b7d96f6 0x152a5bfc569072e) (w 0x2e063a988ab0376 0x1f0420d8709052e 0x9b45bd84030b92 0x15a41cb87bb0ace))))))) (q (q (q (q (q (q (w 0x2dfc5c1c3470f2e 0x131c52a462d8c5a 0x1de252ac10308d6 0x26243d18a5516ea) (w 0x18243e183471706 0xe5c3dd8569062e 0xe5c3dd862d0a92 0x62c0b9462d8ad2)) (q (w 0x79425f805900aa 0x8a40dd81ff152a 0x154c3bc8103062e 0x1562b483970f76) (w 0x2dca0f2c8330ecd 0x9b452ac1bb03fe 0x2dce1db83b3075a 0x154a58ec62b1639))) (q (q (w 0x15a41cb87bb16e6 0x10645ab4b758c5a 0x1e5c115873d1606 0x11440bc86388e7b) (w 0x40c51b8aed0252 0x70c0d3847d0f46 0x1dc4d281f903f6 0xa6458387531342)) (q (w 0xecc1d6826d053a 0xa5c2b24b03876e 0x2d5e3e0841b0e12 0x2dec39e87ad1606) (w 0x2dd41a383890f2e 0x2dea581c62d0ef2 0x2d5e316879716ae 0x12745bac5e30bdd)))) (q (q (q (w 0x268403b8b6896ff 0xa7414c8b070ea6 0xedc136879716ae 0x1f025abc3ad0766) (w 0xd8c2aa87a3145e 0x1f0c136834716ae 0xc5c1cb87bb0c12 0x2c0c3bc862d0ad2)) (q (w 0x154c58a831a945f 0x28bc02a89bf09be 0x15a41cb87bb0452 0xeb41d983b70c5a) (w 0x1cf45bd40559606 0x154c1a383630f2e 0xc6e1cb87bb0ad2 0x40c26388df08d5))) (q (q (w 0x2cc45b9831b0f46 0x18243e1877900aa 0x15a418b83970f76 0x18b41d683b3076e) (w 0xb2c1a3886c80ab 0x792517c55310db 0x1d4c4d08a2f0376 0xecc1d6826d0ab2)) (q (w 0x18243e184c7076e 0x15a418b83970f76 0x1d4c0dd88aa83cb 0x1c241a382970aa6) (w 0x1e5c39e89db16f6 0x1f0c13684c703ca 0xc5c1cb87bb0c12 0x295418d41e58ad2))))) (q (q (q (q (w 0xeb413681e5137e 0x2dfa0f2c3b70766 0x119408089190ade 0x148c4d284bf08d6) (w 0xe1c3d189a10a42 0xecc1d683630712 0x64c2b28347076e 0x88c13687c1053e)) (q (w 0x154c0f287ad0452 0x1eec30487c316e6 0x1d4c2b48317072e 0x26844618b6883cb) (w 0x1d4c0f2829d0aaa 0xedc1cb87bb04da 0x15431683ad0766 0x1e5c20d8b7a80ab))) (q (q (w 0x156458387c103cb 0xd1c02a82970532 0xedc3168b730aa6 0x1eec2b483ad0766) (w 0x7945834055872e 0xecc1d682970ab2 0x7961cb87bb076e 0x26843a987890ecd)) (q (w 0x8a61d983ad076e 0xa7e02a85c70f82 0xa7c0ff88df03c9 0x1542b485c70f82) (w 0x2df202ac3970f76 0xa6458387c10836 0x1eec02a8569052e 0xeb41d983b7072e)))) (q (q (q (w 0x1eec2b4826d1702 0x16ea0f2c055072e 0x1542a541ff8ada 0xa7e1cb87bb0ad2) (w 0x1d4c14f81bb169d 0xeb41d983b704da 0x1de40818878853f 0x15240dd81db068e)) (q (w 0x15a44c487a30a96 0x7943cb829f062f 0x1561cb87bb00aa 0x119a0f2c4510bc1) (w 0x12dc28d429f820a 0x3e4163431b897e 0xe5e2b487808713 0xbce08182f3146d))) (q (q (w 0x1f0a1dbc5691699 0x1374307456f931a 0xa9441045c78ad2 0x2984543462d8546) (w 0x1e061a688cc8e7b 0x7ea466c65d0ce5 0x1744e048df80f6 0x17623f81e903ce)) (q (w 0x165c0f3c6790dd5 0x24662c4864683d3 0x11aa4c4c5e30be1 0x28be20b834d1542) (w 0x19aa52ac1a10429 0x232a543ca9d0c4e 0x22f41934b03893e 0x88e02a822b0446)))))) (q (q (q (q (q (w 0x8ae3e485db15d1 0x22f620b84c70a01 0xdc2583c33511c1 0x69c5584b1580ae) (w 0xc143044ab18a4a 0x15a45a7c613169b 0x2da608187d896af 0x1d45b1cb6303ed)) (q (w 0x2dce22087b50e12 0x1ed42a981bb16c5 0x100c4c8834700f6 0x1e5c2ab87530b9e) (w 0x15a402a85cb0aaa 0x11ca5b1c7c10ace 0x40c3d184df08fa 0x7145b94b7b81f2))) (q (q (w 0x23b25b9c55b0ea6 0x14f44e8838300e6 0x20bc1728303057a 0x3ac4fe4b7d8542) (w 0xabc5a28b7f81de 0x2cf42f08b7d05d2 0x1d9c15085e313f2 0x1e5c20187b50a4a)) (q (w 0x1eb45ab87c316e6 0x15a42e785cb0f76 0x2dce3e080550ace 0x12fc26384730f45) (w 0x5f4094850701f2 0x11043a9870900ea 0x172c2ad8387071a 0x159c2b485cf0806)))) (q (q (q (w 0xbf4196438780aa 0x205c391818d071b 0xe1c2238779059a 0xecc5ab87c30f5a) (w 0x1542b385690b9e 0x2dcc1c38561075a 0x172c5ab87c30f5a 0x1542b387c10ad2)) (q (w 0x1c58985fc870f 0x178c075853d0bc2 0xce45bd8127057e 0xd341a883470a4a) (w 0xe143b387b50542 0x100c5ab87c30706 0x110c38480770f76 0x15a42e7843d0f2e))) (q (q (w 0x26aa1d6c0550ace 0x11f4111847105ce 0xd343d18561059a 0xeb43bc8383068e) (w 0x110c3cb870900ee 0x2d8c3dd8387087a 0x15a42e585cf0806 0x2d5c3e180550ace)) (q (w 0x2ae438442238f82 0x100c1b184410f46 0xeb6263883c870f 0xe0c150811d055d) (w 0x152c0dd82bf088f 0x100c2b487670542 0x2de41c38797068e 0x159c2b480550b9a))))) (q (q (q (q (w 0x2da21c3cb570f86 0x127c2804723898e 0x2ae64e886a9107b 0x1ab406a80fb0249) (w 0x27443da85250bc2 0x141c24f84a5098e 0x1104384817d0a12 0x1542e684030bc6)) (q (w 0x286a5b1c5670ad2 0xba45a286471196 0x17844fc8b0d16fa 0x178c59e82a10a4a) (w 0x2d8c3cb87b51437 0x173420187670542 0x1f0c2b3856900aa 0xe1e1c387bb16ae))) (q (q (w 0x1e8a5a2c2a10ecd 0x141c25f84c712be 0x100c220870902fa 0x159c2b480550b9a) (w 0x152403d894e8e13 0x257e2b483970ea6 0xaca50fc4c7143d 0x14bc3108b6381d6)) (q (w 0x18452a4b698672 0x232252ac3850a6a 0xa8c16288cb0376 0x15dc52a852f055a) (w 0x12943da80550a4a 0x1d9c41a85f1093e 0x1eec17e85e3059a 0x2da455c4a5592be)))) (q (q (q (w 0xe140d3833712da 0x26441a5835100f6 0x1ed43e08b570f86 0x1eec52a87530ece) (w 0x1542e6840312be 0x1c243cb85670ad2 0xe1c3bc8b570f86 0x1563e086170f5a)) (q (w 0xa9409380db0bc1 0xe1419c862101d6 0x3ac15282ae870f 0x2ae41c380730c42) (w 0x27e42f183510696 0xe1e3e187bb0a4a 0x163c54e86671571 0xe1c1c1853f00d2))) (q (q (w 0x1f0c3dd852513f2 0x178407586ac870f 0x1aa446582d3055e 0x127c2bb87cd0bfa) (w 0x101441a85f109f2 0x1de41668a1f070e 0x14944fc81eb0bc6 0x1ae21c3c7c30f76)) (q (w 0x20d4075849f0c56 0x14d40d685678e8e 0x286c391835106ee 0x14942f182a10bc2) (w 0x1d1c07785668e13 0x1c8c38489050396 0x14942f182a10bc2 0x1d9c3dd87c3070e))))))))) (q (q (q (q (q (q (q (q (w 0x1eb45ab85570f6a 0x3ac59943878c2e 0xdd429c85608acf 0xab2384c7c1070e) (w 0x257e4a887238546 0x2744024869f06b5 0x264c0948337098e 0x5f44ce89db1322)) (q (w 0x251c4ca895f0832 0x1c243da81a703f6 0x2d5c3e185e30ece 0x1d4c03d86170f5a) (w 0xe1e3e08055070e 0x1c26264858f0bf9 0x257e15880ef0675 0x26940be894712a1))) (q (q (w 0xa94310807110fe 0x1f0c34b895f0546 0x257e0d387c116ae 0x1aa4210849f15a1) (w 0x257c3598ab913a2 0x25b456e85750aee 0x178c38481a71062 0x1d9c3e08b570f86)) (q (w 0x15543da87530f76 0x1541c387970ab6 0x1f0411186170f5a 0x88e173860e80ab) (w 0xcf21c3c0251331 0x146a359c62b0d36 0x2c9a3a9c4df08fa 0x12dc3a947c1932a)))) (q (q (q (w 0x113c265846492bf 0xa943224999869a 0x108e4aa84229437 0x2412448c10b1121) (w 0x14224aac1c706aa 0x287e20683850786 0x1ed252ac4830a35 0x5fa55cc0551276)) (q (w 0x120428d4b578caa 0x23240f6896c96d3 0x2dce03d838483db 0x18825bcc25103f1) (w 0x2d7a5bdc6730386 0x12242f74b5f8622 0x127c2044b7d8bca 0x18aa5c0c5050a0e))) (q (q (w 0x26325c1c0fd0202 0x1a442f8498d85fe 0x17c2348c4670bae 0x2e1e3238b858bce) (w 0x23ca114c22900a9 0x2e2e08a8b8989be 0xdba5c6c56916bd 0xedc2ac82c300b6)) (q (w 0xe5e1d9839703b6 0x1f0a1d9c5e31169 0x1eec1d98b8d971a 0x1eb411482cd072e) (w 0x1a425c7c45f00aa 0x2e3c3bc86918206 0x2d425c8c05505ce 0x2d465c88b8f0f9a))))) (q (q (q (q (w 0x2e445a882dd0ef1 0x171c55c87c296a3 0x2d443d187ad05ce 0x1eb43e68b8c8b8f) (w 0x156418b4b8d8b8e 0x3e45a282bc862f 0x1f343e184dd11e6 0x1de45a887a30f5a)) (q (w 0x2a822e3c5c7171a 0xd1c3cb846b082e 0x171c11483b7062e 0x8c42dc431780aa) (w 0x209419d43b78b7e 0x25b449c802712e6 0x1a543da856d0a4a 0x1eec10c8a2f0d0e))) (q (q (w 0xb3415a87a3072e 0x8a42e3805505ce 0x2ae43e1860f09e2 0x2aea10cc56905ce) (w 0x17642eb82af0236 0xbfc2b485f10ece 0x25c424f88288453 0x8a428285071646)) (q (w 0x14944b68939004e 0x1eec51787b50ada 0x1f343e187a3062e 0x263402a85c70432) (w 0x15a410c87cd0f86 0x1de434880548433 0x2ae42b740558432 0x1543d1856905ce)))) (q (q (q (w 0x1f0c1828b6c8433 0x1543d182190f9a 0x866254886880ab 0x1882114c2cd0659) (w 0x10443c4317869e 0x19921cbc1030086 0xefc2dc456f8cde 0x2a6a2e3c5710bde)) (q (w 0x132c2fd85c7107e 0x65a348c5e3099a 0x15c42dc456f8ade 0xbf411446958812) (w 0x2ae44a287c28453 0x15602a84bf0ad2 0xb022b4c41b161d 0x110c2e747678376))) (q (q (w 0x1e5e2ea85408ef3 0xcb203cc0790705 0x12944ec47a38c32 0x1ed612c85be8f5b) (w 0x18823ddc4c10749 0x9642a047c3820e 0x105c280482584a2 0x19c08081269053)) (q (w 0x263602581f892e7 0x27661f383dd0b7d 0x2e0c315835508d1 0x123624685e09573) (w 0x119455dc3e311a9 0x13945214b45899a 0x7ec12581d09487 0xb9c1724b5183ee)))))) (q (q (q (q (q (w 0x2e3602581f696db 0x2d425c7c68705e1 0x4d40b54b918cda 0x155421e83929727) (w 0xbec0cf822c972b 0x15416382c905ea 0x6c01181fa972f 0x2e6e3328b509733)) (q (w 0x2e761ed83e30b71 0xaca5cfc26f0ce5 0x17a41d24ba18346 0x2e9611881fa9747) (w 0x69c15081a30fb5 0x2e9e053805e8fb7 0x9c40fc82550b79 0x10dc00880b68b7b))) (q (q (w 0x147c0b9842b0886 0x1a9c35e4ba980aa 0x9dc13886729757 0x2e7e13a8b9e975b) (w 0xd341d2866d03a1 0x17642f74baf8692 0x2ece30a8a749763 0xffe0b983ff0c1d)) (q (w 0x2e325dac3110c15 0xfc0fb4b8d8086 0x2e365c68469008e 0x10241d283c50b81) (w 0x2ee608280dc976f 0xe025ddc59b0c11 0x7ea5dec34f00d6 0x41448d4bbf8466)))) (q (q (q (w 0xbe602a82f89237 0x1faa116c0550459 0x15442047eb80aa 0x211e02a88469083) (w 0x8ea462c0551189 0x154467423b80aa 0x235e02a88d6919f 0xc2a486c0551219)) (q (w 0x154184430b80aa 0x3602a800c8613 0x229a3c3c0550f0d 0x15400848a780aa) (w 0x5602a80148023 0xa4a499c0551265 0x1541ea429380aa 0x20de02a883687ab))) (q (q (w 0x289a4dac0551369 0x1544714a2780aa 0x200e02a880291c7 0x178202ac0551641) (w 0xadc2f04b21854e 0x166413885c0856f 0x179c5904bc18b72 0x2f0e00686ee9643)) (q (w 0xb925e2c1110585 0x13425e3c25504a2 0x5436d4bc99536 0x443734bcb801a) (w 0x1c925e6c00d002a 0x22c1ca4bcf8306 0x61c0c186f297a3 0x8a614c822897a7))))) (q (q (q (q (w 0x2f5630a86130f5d 0x2aba2a8c5570aa1 0x62c38e4bd78542 0x168c4624bd98306) (w 0x184c14c860d12d2 0x445e14bdb860a 0xa3417c4bc3802a 0xe0a5eec329065e)) (q (w 0x200c192406580ca 0x3400a86b697bf 0xbe4401832c97c3 0xca417a880297c7) (w 0xc4c51d4be5865e 0x4f609e817297cf 0xab25f4c96b1539 0x14bc5964beb8bb2))) (q (q (w 0x2fbe5f585f297db 0x14d25f8c34f08d1 0xc4c57f4bf38a4a 0x4c00586da95ff) (w 0x8b404d86da97eb 0x5640a981350266 0x160c306415397ea 0x2fc60838bf097eb)) (q (w 0x2f2a518c55b1461 0x14da5fbc6db013a 0xbe41964bf98ada 0xb841718be297f7) (w 0x30a5eec61517ba 0x18c0944be3815a 0x2ffe09a822c97fb 0x300618683070459)))) (q (q (q (w 0x2f7a601c5251539 0x19946014bdf826a 0x754058805e980b 0x10f42ad85d080bf) (w 0x3e417782c683ab 0x2f860088be0980f 0x16fa5e5c0111795 0x9440cb4c098b12)) (q (w 0x303657d891b1817 0x752607c18b0ee5 0x75614c855b152e 0x1bb254bc28d0fd5) (w 0x17fa608c10b0222 0x8fc0dc4c138b1a 0x305611982ac847f 0x20da60bc42b0a3d))) (q (q (w 0x212411648378c2e 0x23145ef48499802 0x30662c685ba97bf 0xac260dc19f1615) (w 0xefc1be4c1d835e 0x233c14188c4877f 0x30044064be597ca 0x30865568170983f)) (q (w 0x492611c56d0ec5 0x1fc49a4c258206 0x309e2c288d0926b 0x3062614c621168d) (w 0xa3c49a4c2b928e 0x30b60e48540926b 0x15c45ae4c2f8b12 0x30c60be870c96bb))))))) (q (q (q (q (q (q (w 0x62c486823d065d 0x30ce5878b24921b 0x231417185a3108d 0x4a403b86f8986b) (w 0x30e60bb818f186f 0x153261dc069024d 0xd344934c3d8b06 0x31065c183a4987f)) (q (w 0x310e0b98aad0c1d 0x150a622c34f1665 0x6ec15f4c478082 0xa5c271889e9893) (w 0x2f7c192816f02d6 0xbf4585880d118a 0x1422625c2cd0322 0xb2a626c17d083a))) (q (q (w 0x10dc291430d861a 0x314609b8150989f 0x2f72629c2e111dd 0x199c5a34bdd8322) (w 0x21ac0e98a2298ab 0x832435c8f1176a 0x2cca511c19d033e 0x2c9a62bc35506a6)) (q (w 0xd1c61e4b278396 0xa3c142822c987b 0x233646681ae98b3 0x2a2a62dc36f0aa5) (w 0x1b45c14a8b8ab2 0x317e60082ca98bb 0xe0a630c01d0565 0x13cc5e54c638832)))) (q (q (q (w 0x2a5c1944bcb89d6 0x1f6a54bc1831082 0x15c1b747db834a 0x212e0be884a98cb) (w 0x1f3a55ec17d1579 0x23bc1494c678266 0x229c0504c698656 0x3400886d098d7)) (q (w 0xb344784c6d802a 0xa2c459472f8e5e 0x30f60dd8c3c9167 0x141a637c4290189) (w 0x19c0944c718816 0x31d648b876498e7 0x2142186c1e10619 0x169c43e406b80d6))) (q (q (w 0x24662c3891890a3 0x316a63bc1a30559 0x316e05a80b104d2 0x256a58bc481162d) (w 0x18544634c798786 0x290e0c48a42918f 0x2ee24afc18512bd 0x64441b4bb98552)) (q (w 0x1cae309872a906f 0x24325f2c2cd17c9 0xb34435490d833a 0x98e1318c5a90d7) (w 0x301a42cc1c910b1 0x60c5ef4c07856a 0x30360028c0c97bf 0x30d25d7c34f175d))))) (q (q (q (q (w 0x11445dc4c358c26 0x1cae166872a9773 0x301a49ac1811269 0x1ec5764c078bee) (w 0x300447e884898b7 0x79e0f3859891fb 0xac22ccc13702dd 0x2bc6374c7b834a)) (q (w 0x29e62128a7898df 0x1b4a473c8e71059 0x26f43a04c7d8222 0x135c4ef49bd833e) (w 0x320603d812a98ff 0x146a641c10108cd 0x2045d34c85885a 0xd9e0f183670222))) (q (q (w 0x1172643c59f0ba1 0x2b5c2834c89806e 0x322e0d28b5095af 0x562571c48315c5) (w 0x5ca646c09501ea 0x8bc2e04c8f815e 0x97c1164c918466 0x1cc60ed873084bf)) (q (w 0xb9c2c1886d0a99 0x239c2eb83030bfa 0xce43ff486d898e 0x1aa23ffc1ad15b6) (w 0x119c3b6844f0a62 0x239e1e483448a63 0xaba649c01f0a69 0x160c2a94c958546)))) (q (q (q (w 0x325e23587fd068e 0x2c6c2c18b7705e5 0x1d9e08187670206 0x1ff25bbc4511649) (w 0xeb454a8c99987a 0x327607986ee9937 0x2dda441c0f31105 0xb7454a846705d6)) (q (w 0x40c64d4b778206 0x2ffc0b84c9b898e 0x327e1f883ef04d6 0xafc650c04b08d5) (w 0xfc42a94ca3820e 0x155c0ed886c994b 0xe0c19b8c44994f 0xf8c4d74c45870a))) (q (q (w 0x1db623587fd0eda 0x2e6a4d7c1a716a1 0x4841c24b9b8c3e 0x32ae349833c9953) (w 0x31ca656c3bd0701 0x4044fb4c738202 0x119c12c830293ef 0x18e23b6c76d0ffa)) (q (w 0x32845bb4caf8386 0x525bbc103152a 0x9445924ca18272 0xa846244cb197ae) (w 0x19620d80649893 0x132c659c44f08cd 0xa7e228829e996b 0x2c8c283892112f5)))))) (q (q (q (q (q (w 0xbac0de882e92f7 0x32e605380c4996f 0x32ee1e483f10021 0x1172495c1071255) (w 0x22841594cbd81ce 0x19e44dc4cbf8dfa 0xacc152895a9373 0xa840e282be9983)) (q (w 0x33162ed84649987 0xe92663c1031985 0x92c4a84cc9889e 0x333603b8c629997) (w 0x291a667c43717c1 0xce429a4cd189ae 0xc145274cd38352 0x33560bc8a66949f))) (q (q (w 0x1cba66bcb25057d 0xb9c5fa472f833e 0x2fd608182f3115e 0x336624184250a31) (w 0x25fa66dc0df01ed 0x10ac53b497f859a 0x2fd425f846a94ef 0xba433b4bf58206)) (q (w 0x337e5c6862699bb 0x129e20684a70a11 0x8b2670c52512e1 0x71459d428b8516) (w 0x23fc35b4ce38b0a 0x1bf2672c181125e 0x33060d387851982 0x21fa673c0711705)))) (q (q (q (w 0xd4c3f64ce980e2 0x9642ca4ceb8b0e 0x175c1818ced8bfa 0x33be17e82c68607) (w 0x33c621a842917c1 0x141c28284a10811 0x33ce2c28b188943 0x1f0a298c3490a61)) (q (w 0x9545004105820a 0x1f0e57589070cea 0xe0c1be801f0679 0x280434b8b469403) (w 0x33de1a68bf499eb 0x33e607780eb0c55 0x14fa67dc6a10cd5 0x324a67ec5db08c2))) (q (q (w 0x150a649c87f035a 0x31f267eccfd151e 0x7c29b4c7d8216 0xd344264cff803a) (w 0x340e0c4851e9a03 0x1aca682cb830d35 0x7ec20781c7004e 0x1ec68089911156)) (q (w 0xb2a0e3c34d15ce 0x62c56a46b38222 0x34263ad8bf49a0f 0xade58d85f9056d) (w 0x24022fcc1bb11d5 0x10cc00648eb845e 0x1cc4e34427884e 0x4041aa846a9203))))) (q (q (q (q (w 0x2bd62288af4938f 0x2a1e1a68ae7150d 0x342e0808355115d 0x11aa686c1bb1615) (w 0x40c17988af0bf6 0x31fe2708c7e9a1f 0xb7a539c4e314e5 0xa5c43942df85ea)) (q (w 0x14c6298846a85eb 0x18020f1c1e30d65 0x11c2359c5eb05d2 0x2eea439c4dd0902) (w 0x147a5ddc2ff0c26 0x13744ac418f831e 0x344e1a384769a23 0x297268ac47d08e1))) (q (q (w 0x3bc3104a5d8c2e 0x34665ae85f09a2f 0x32125bdc1bd16f5 0xf746624c8589c6) (w 0xa541164cc593fe 0x8a630b82289a37 0x3bc5bd88ed057d 0x23225bdc2a101d6)) (q (w 0x27741c14d1d8392 0x2032690c1291a3f 0xa8450d4d23859a 0x4ac157803f00e6) (w 0x135c5da4a1b824a 0x349e1ae84709a4b 0x1ec440824b03f5 0x1840934881834e)))) (q (q (q (w 0x34a60cf819d0416 0x349e26d84811a4d 0x34ae43288c30e91 0x2f3419889b51729) (w 0x4400a800d13be 0x441b84bcd8902 0x136c52b4d2d87da 0x13242c5860294af)) (q (w 0xfc42e284448c07 0x21822e2c60f0c16 0x43c19848618966 0x15b45964d2f822e) (w 0x6c0924d318ae6 0x127c1d24d338252 0x10402185429a6b 0x11c269bc98b0252))) (q (q (w 0x104c48a4d398666 0x34ee2f28b5c922b 0x34ea69ec9430be6 0x23141944d3b8bce) (w 0x62c1144d3f8322 0xd8c0cf854e8453 0xa645114d418e6a 0x113c24484649447)) (q (w 0xefe1e183be9a87 0x133a6a2c3c70489 0x15b439c47ef8fde 0x12742fa4d478b72) (w 0x2c1c2fa4d4988ba 0x1f62583c56d029a 0x14bc6a442b98572 0xd2c1be4d49866a)))))))) (q (q (q (q (q (q (q (w 0x1b6a6a6c9ff1a97 0x12e45384d4f8e8e 0x29c61f086468973 0x35460e583510a89) (w 0xee26a9c3ed06e1 0x148425784b5084a 0x12d44694d558a3a 0x138426b83b911a7)) (q (w 0x23526aac6151aaa 0xd242354d57899a 0x2e40f5827c9ab3 0x19f42a583830aca) (w 0x191c337873b07c6 0x93c2c18b851232 0x15b42e085b9132a 0x67c2d884a5093e))) (q (q (w 0x4c367841706ea 0x2854280800f0016 0x12fc4a24d5b882e 0x105c2dc8d5b0b06) (w 0x12945c34d5d8ada 0x1b3c2b68b7d16ea 0x357e007800b0026 0x93c6af8d5d0e81)) (q (w 0x17042dc899507ce 0x2c00986cf0ada 0x356e6ad8417001e 0x1bba4d8c2e91361) (w 0x2d1c2334d5d8e8e 0x1a5c39a8b831abf 0x117419d847f0d36 0x127425283350bb6)))) (q (q (q (w 0x1ccc3c585370a66 0x1a5c0808d5e8a6f 0x31e423f833b0e6a 0x17d46a485d7094a) (w 0x3ac29b885d11ba 0x1ccc2b6872d01de 0x278229bc0e71ab6 0x14dc39c485d893e)) (q (w 0x1adc37a872c8a6f 0x2c29b87390ada 0x19da4f0c00f0026 0x353c3774c2f985e) (w 0x1bc414b820b059a 0x2c29b819f033a 0x1844f0800f0026 0x3ec60d86da9a93))) (q (q (w 0x3c005801301f2 0x35240be81249abf 0x49c29b89e11abe 0x357e4f085371abe) (w 0x83c48285590e75 0x2cac14b80410086 0x49c0be80610de2 0x3c0058013024a)) (q (w 0x7ac399819f033a 0x16e424f891e9ac3 0x10743d68c4d0a0e 0xfc08f862b1a92) (w 0x15b44f08d5f1ac2 0x247e6ad85370e72 0x201429281ab185d 0x156437786e7170a))))) (q (q (q (q (w 0xa5c07f820f0c4e 0x306c37886db0116 0x3e448f812b02fa 0x15b40cf819d1ac2) (w 0x4c00585370e72 0x27846ad8733001e 0xa8456d491f9abe 0x3e460d86db0dde)) (q (w 0x278448f8cff024e 0x4c29b87390ada 0x2b6a29bc00f0016 0x2362452c1ad114a) (w 0x11c46a9891f8316 0x306e1e5851c93c3 0x12b2617c4af0a39 0x132c6414cff8d8e))) (q (q (w 0x3ac2568627089e 0x320e36380ef01da 0x1d042f188dd0e71 0x35562418d549a93) (w 0x71c4c885b7115d 0x2a3435b80f91562 0xd345fa86db0e5e 0x4c00786ef033e)) (q (w 0x1cdc6a486150016 0x12bc1dc41c78a6e 0x62c53a45b7896a 0x1154290472f8c2a) (w 0x185439785b709c2 0xfb46524a758316 0x160c6a34ca5833e 0x100c652836f0aa6)))) (q (q (q (w 0x1b440e3873b14ea 0x1cdc0cf818b1aaa 0x4c005845f0a6e 0x35520e3cd49001e) (w 0x13744f04a758316 0x16dc3f849e18c2a 0x11f453a89e106d2 0x71c36b84dd1a2a)) (q (w 0x1cdc00780130016 0xb2a0e3cd490a6e 0x23f229bc11505fa 0x154c3734737822a) (w 0xb042c185850376 0x3e408a86db1636 0x27860e3833308f6 0x137c0e383331a29))) (q (q (w 0x11fc50a86d094eb 0xccc23d8477097e 0x11fc6364b1b838e 0x351e2b885ee994b) (w 0x2f426a4c49d0be5 0x132454c4bd1887e 0x23b26aac9db189a 0x71403d8b731046)) (q (w 0x19f46aa827d19c6 0x8c4339866f0cf2 0x161420b8b2f0b72 0x2cc426f8d149047) (w 0xea41da83af0666 0x9942d64ce3838e 0x2c6a132c54f0a92 0xa8415f80f90236)))))) (q (q (q (q (q (w 0x1b6c6718d5d0dde 0x4544d34b1b8376 0xebc2fb82650aca 0x76c2d881c70666) (w 0x6340514b1b9636 0x1f1c1c880cb018e 0x1e0c378894d0902 0xea435b81a70aca)) (q (w 0x16b4134821d04c2 0x9943678b1b0aa6 0x71c19983af0bee 0x45440640a38b62) (w 0x16b417380a3059a 0x17dc1998b1b0aa6 0x28e2d881c7075e 0x19e433e8d5504f9))) (q (q (w 0x2cbc2dc82310cde 0x15643688ce3082e 0x16b4124858303d6 0x9941748b1b0aa6) (w 0x71c19983af0bee 0x87605186db0b62 0x1b3c10e87850d6d 0x1bbc05186db0542)) (q (w 0x2a6c08a86da8147 0x1c2425f84c308f6 0x178c41f88d50b8e 0x1b9c2c281c70666) (w 0x12fc68a421d8146 0xccc10e8b3111aa 0x71c1d483b5075e 0x28e05186e70b0a)))) (q (q (q (w 0x26aa10ec0ad1189 0x28e05189e10146 0x98605184f10da5 0x9a62dc85831289) (w 0x15b453a8b31082e 0xebc05186d304c2 0x1b3c0e383a9076a 0xea41da83af194a)) (q (w 0x71c199826108e2 0x98607388e08147 0x256a1c8c56d0de9 0xf0c07585db171a) (w 0x2fe41c8878b0a66 0xed405189bf0d9e 0x1f1e0e383a9075e 0xea41d781a71341))) (q (q (w 0x2682406c1c7076a 0xed440687c70ada 0x1f1e0e383a9075e 0x49469b80fd1655) (w 0x191a406c5250256 0x9cc13c88e1898a 0x1eb42e08507093e 0x9e60be841d189a)) (q (w 0x93c252849f11c1 0x16e42e085090a0e 0x2cac075880c91c3 0x25e469b8c9315e6) (w 0x104c3e886e70a4a 0x22c19983310806 0x15b45c282790de2 0xed463680a3137e))))) (q (q (q (q (w 0x1adc0e383a9075e 0x265447042798f8e 0x15b45c282790b82 0xea41d780a3137e) (w 0x2faa13cc1c7076a 0x119a209c83f0356 0x175c44a84fb0236 0x9e42b688dd0bea)) (q (w 0x28c4df84831662 0xea41d783b518da 0x225446e4279838e 0x21aa3e8c0e70f8f) (w 0x1f4422e480d8c2a 0x71c19886cf04f2 0x127440c86ce84f3 0x222213cc6ef04f2))) (q (q (w 0x161457447d181da 0x101c6648bd690d7 0x7ac2dc8197081e 0x153c2a985650b06) (w 0xdd419985b10dce 0x9e4367856d0dde 0xea41d780a3137e 0x65e0dd81c7076a)) (q (w 0xd34573890113f9 0x19cc33c8667032e 0xa845a582bf04a2 0x15b45c284130206) (w 0x26fc13c86ef0d9e 0xed41d483af0146 0x2df44e34197838e 0x240419b8a871232)))) (q (q (q (w 0x2ac44bc8aeb0a4a 0x22562b68b85069a 0x154c2a481db0ac9 0x76c0ba86b68aa7) (w 0x2df423248e18376 0x2c442d64919889e 0x17c22d6c5b10492 0x15942d686470bca)) (q (w 0x103c20388e10a9e 0x1b9c2a985830b72 0x2e140cb86db112a 0x1bbc367856d0826) (w 0x26fc1ba83330b62 0xed41d483af0146 0x2982051c279038e 0x1354530419789b6))) (q (q (w 0x154e3088a4684f3 0x4aa2d6c5d708d1 0x2daa1c3c129070e 0x17c244ac6170886) (w 0x187a470c275177e 0x2d2c31c494d81d6 0x20465c49ab9236 0x291e443878493c3)) (q (w 0x29d621684391259 0x2c6e6068c55053d 0x2dae0398069150d 0x10345dfc4a50a11) (w 0x2fae0c58a0e97af 0x322262ac49d17dd 0xfcc0614c898072 0x33260c68ca5819a))))))) (q (q (q (q (q (q (w 0x2312671c18302b1 0x13142354d55850e 0x1b4c0798c669ab7 0x4344f44c67926a) (w 0x1f1458087b893d3 0x357662a8c889603 0xfec2384d5f8342 0x237c3ab4d618a92)) (q (w 0x4a26b1c26d0536 0x345a6b2c069008e 0x1ec6904d1781d6 0x12cc664800c9acf) (w 0x12cc0064d698976 0x11bc6ae4d6b8976 0x35760db876b0342 0x141438681770185))) (q (q (w 0x12fc0b4849d1096 0xb407c84711912 0x30c49f87269adb 0x348249fc17702f6) (w 0x1ec0be8d6f8832 0x1c3449f81289ae3 0x11b43cd807b1ae2 0x8f46ae8d6d08fe)) (q (w 0x6cc0168037046a 0x244c3ab81b708db 0xda445d493f81f2 0x12d4257800c9177) (w 0x22ec4f48d5d9912 0x24fe49f87b108fa 0x9042e687890f89 0xfb41fb8561046a)))) (q (q (q (w 0x11c4693876b0366 0x11f44f48d5d09b6 0xfde49f87570f72 0x11b249fcc550ed5) (w 0x1ec43ab80f91226 0x1efa1fbc1b707ee 0x35b63fc846d97e6 0x24b41eb843b1601)) (q (w 0xff41f780c69603 0x276c38684e91602 0x57424d4b01897e 0x31c06683f9125a) (w 0x100c20c83d70e1a 0x2c0423d83471322 0x57623f879b08aa 0x357a580c17b0255))) (q (q (w 0x6cc11a824102ba 0x6dc01680390ed6 0xfdc48987570342 0x357426d847482bb) (w 0x5743d881b708fa 0x135423a415d87ee 0x1ee40d08d6c8483 0x86439343f7866a)) (q (w 0x6e425f823d02ae 0xd1422d83d308ea 0xe43fd87b107ee 0x3321fbc03913d2) (w 0x105c3e28d63030e 0xd1c1c0837d00c2 0x33222dc99d0e1a 0x9920b0c0c702c2))))) (q (q (q (q (w 0x153a101c2030536 0x80c0b0820703fa 0x1c343df845b08f6 0x68429a899d0a4a) (w 0xf244f487b1066a 0x1e6c1a283a707a6 0x1ee41fb847f08fa 0x39c15940398072)) (q (w 0xe40fec1a10ed6 0x11b43dc403982ba 0x1fb412a81e88407 0x11720f4c5250a86) (w 0xe40d081fd127e 0x7f625a8c4e8073 0x81e0ed81151615 0x1aa425f849f0a05))) (q (q (w 0xddc1a5862108f6 0x1b4c2a180cf068e 0x34dc1648ab50376 0xce419b8525059a) (w 0x1c3463381b887ef 0x5dc0bd817d0e4e 0x2e5a1fbc7b907ee 0x45416683f70362)) (q (w 0x68410387bf0406 0x11f43d8847f0f36 0x1daa01cc15d0072 0x5763be81a1104e) (w 0x127c28240398072 0xfde0348870840f 0x1f9211fc033047d 0x38c0a7445b85ce)))) (q (q (q (w 0x3b4159446d81be 0x1dac0d082b28a07 0x60c62a815890e3 0x21c40738c7d0066) (w 0x1dac0d085030e4e 0xd545438c788067 0x6643df820317de 0x6415a81eb059a)) (q (w 0xab415285dd0566 0x2a642f841998342 0x2e34315820397de 0x11a41f081990eae) (w 0x17642ef82a50fc6 0x3e43d381a1055a 0xcc11e8c010ed6 0x66601c80190e82))) (q (q (w 0x11a455c83e10405 0x177c15287e301de 0x80e15682b30bb2 0xcc11e81990371) (w 0x60c17783248067 0x66616682b50532 0x1d0427b8619152d 0x8fc0ac4871859a)) (q (w 0x3cc40386d2847f 0x12dc0c8823f006e 0x1c9c0cc88710f62 0xb340d0876b0a06) (w 0x8f460f88c48333 0x1c9c3a082cd0332 0x6660d0876b0a06 0x30c20d9c23d0365)))))) (q (q (q (q (q (w 0x12fc1f78505018a 0x4d411680b502e6 0x12dc25d87b1125a 0x53c0ac8497093a) (w 0x30040da802d006e 0x14120dac9130e82 0x21fc5c1823d8f76 0x1d4425817d0f5a)) (q (w 0xcac30c89b30e1a 0x1ec449683d905de 0x125c24e84b70976 0x1c9c0c187cf02b2) (w 0x8fe11a81a10a06 0xcac30b87830f89 0x1d5c55e87b105de 0xfbc53a84f48f07))) (q (q (w 0x5cc0b580c90932 0x1e0c38682ef014e 0x39c01b80f30da6 0x60c0da8235047e) (w 0x6643ab89130366 0x6843b585030e4e 0xe401982b50f4e 0xf845aa403382ba)) (q (w 0xe61de833c806f 0x29520aec3631729 0x8bc1594199896e 0x6d630889768367) (w 0x8be1d383b10979 0x3211ac4c70a09 0x2f0a11fc9b506ba 0x126624a83ef0796)))) (q (q (q (w 0x40c57e88e908d5 0x1e0e2578bc289eb 0x10e621c842d1785 0x18223ddc3c30489) (w 0x12d45e146099172 0x22d2403c4db0f9f 0x1a7c33a89d10bd2 0x10bc5e145e98d3a)) (q (w 0x27ba438c5d11152 0x16945e180990876 0x34e22d2c8710302 0x21c623a8113021a) (w 0x22e621584371785 0x22e23f9c0f90fe5 0x23a628e852309aa 0x12bc47488db0f9d))) (q (q (w 0x10f411d48e991d2 0x2414464875b0b06 0x28d2489c7630eca 0x2ba446a875d097e) (w 0x1e603c86f8927f 0x100c21e84430eba 0x24fc2c1853d0476 0x14943a181fd1226)) (q (w 0x246211dc7650ec6 0x18842e486a90ad6 0x334c2c1858f0806 0x2b9c4fc8aeb1322) (w 0x1494241875d0eb6 0x1d8c4aa823b0eca 0x279a11dc7650e86 0x8ec3b485c98ada))))) (q (q (q (q (w 0x8ee3b287430ec6 0x110c3ae875b00f1 0x8ea03cc403087a 0x15ac2f8423b8316) (w 0x8ec14c85e30ba6 0x24fe03b83829227 0x110c3ae875b0df2 0x244e4898403087a)) (q (w 0x5bc02983f3016d 0xb6c46a84bf02e2 0xca414182971006 0xada05bc72d065a) (w 0x1ff459d84610a76 0xb343ac81031a1e 0xb6e559851e856f 0x2dc16d84bf11a9))) (q (q (w 0x1dfc17282e7056e 0x62c11d87651226 0x9b461185ba816f 0x1da446e87628477) (w 0x2dc30b82b78bc6 0x118623e88e8816f 0x2314472c1e111c9 0x244e1b689c091d3)) (q (w 0x17d24dac8c50655 0x231412489c19a7a 0x27a627889ac93cf 0x211a29ac1ef0a69) (w 0x211e46282e30b3e 0x1694056813702e1 0xa740c389c9118a 0x5f437c45a58e5a)))) (q (q (q (w 0x16960bd87130b4a 0x2f0a4e4c1371785 0xa244624a358876 0x21040c188d791ae) (w 0x29d613b85c094ab 0x1e1a543c58311a9 0x4aa3c3c8cf1aaa 0x5f40944a9782fa)) (q (w 0x2ad608686ee9533 0x188259dc11508f5 0x30c60398c1f80d2 0xe2c1a24c4f9a42) (w 0x5ba62ac45d0792 0x5c2633c1150306 0x2f0a63cc325043a 0x1daa669c425162e))) (q (q (w 0x1d8428084c7128a 0x100c5e183f1084a 0x25643af83cb093a 0x308c2dc49458932) (w 0x1dac182860f0b06 0x12bc3b08501098e 0x100c4ac875f128a 0x25163b48499093a)) (q (w 0x11c2611c0851991 0xf2c24c89d708aa 0x19946054d37928a 0x1e0a69cc2bf057a) (w 0xf2c69b850f1176 0x34f617e87589a6f 0x335407c810302e6 0x2f0c21c83f30df2)))))))))) (q (q (q (q (q (w 0x145425b84af0e26 0x34dc3af83cb0932 0x17126aac9450eba 0x1d8445e876b060a) (w 0x127469b875f1aaa 0x1d743b483cb0932 0x12bc45c45c5928a 0x1c4a69bc5c5128b)) (q (w 0x1be26aac4b302f6 0x1274201842f16de 0x17162e28d370ec2 0x17145e18d550a11) (w 0x1d841e5849d0806 0x308430745c59a6e 0x34de2598bc29843 0x5ec37c87130852))) (q (q (w 0x12742018509189a 0x1e0a6aac7690796 0xf2c6aa8761084a 0x1be45b787608f07) (w 0x100c3c18441087a 0x10bc69b4783893a 0x5ec0be87130df2 0x127420185090796)) (q (w 0x144c28a846096df 0x1daa230cb6f0ec2 0x34b43ea8515906a 0xf2c24e84af1786) (w 0x11c23eac5c50f06 0xf2c24c87d513ae 0xeba3eac78308c2 0x44c16781491846)))) (q (q (q (w 0x229c5138171021a 0x1dac449830508f6 0x5dc4f38b3b106a 0xf641f883f3045e) (w 0x112c22289d70a12 0x1da43ea850f0ec2 0x100c396878308c2 0x112e1e58499093a)) (q (w 0x1be402688a70185 0x5dc396817d0232 0x4d40a4887d0ec2 0xc140b9817101c6) (w 0x14241f883f302ee 0x12dc25987611786 0xf2c24c849d0806 0xc1453e444b8896))) (q (q (w 0xf2c28984af1786 0x5dc1828c2088c3 0x1d8425e8509092e 0x1274201844b08c2) (w 0x16c42e283cb0932 0x18342e185a48897 0x1d8428483050c26 0x100c2258769128a)) (q (w 0x127428a8499093a 0x2ec010812a8897 0x50c117402180da 0x25ac4fd40bb87e6) (w 0x8be09b87128287 0x118627484ef1785 0x297a24bc0f9134d 0x229c4974499887e))))) (q (q (q (q (w 0x21c04a8c6e897b 0x11042ad8a688a1f 0x145614e8b368a27 0xdf22d2cced0c01) (w 0x132420285fd07c6 0xe14021835a8b87 0x60439b435b86fa 0x180604289288b8b)) (q (w 0x1cde290844b0a39 0x124624880d51581 0x17342e986130b5d 0x1e0e0c380ca8b5f) (w 0x13c408983051245 0x1f560bb817d0df2 0x5b2494c36d08ed 0x2f0c230817b045e))) (q (q (w 0x32c201843b0a0e 0x8be4ed86f9030e 0x1c4c1d2817b094d 0x247404b80730c56) (w 0x100c17387eb0706 0x61c06180cb02e6 0x333437c49458e5a 0x13240e78759128a)) (q (w 0xd1c01e84bf0986 0x8bc02d805100ae 0x14402b836b0532 0x2c3c411422f80b6) (w 0x73c3ac85451362 0x8bc3b4877f082e 0x8be1b68765068e 0x1da437c829d0f05)))) (q (q (q (w 0xe0c42984030832 0xd1c117874300f6 0xb22117c05100ae 0x85c5644783821e) (w 0x185c3bc48238bc6 0x11fc4044779853a 0xe02404c75d0226 0x117419a8477068e)) (q (w 0x275e2bb8762928b 0x279e26e86150e6d 0x32724fdc93b0ec5 0x44c4944a5f81ea) (w 0x12ec43487129253 0x21a625f8461093a 0x125443488070ec1 0x21a60898ab4900f))) (q (w 0x1d0c20b829b0ed1 0x18403d837d02c2 0x21a423b8945068e 0xcfc3ae899d0df2) (w 0xcd41e483d30686 0x137c230876108ba 0x161900e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,360305563516649477),(20,7674638256168252850309),(24,66800826099900788803485832),(25,17047003262),(27,30831113686912801507434502),(28,1459221260285812740),(42,1013429776952729733),(46,8486470658338875310247),(47,7305698876042572267655),(50,508946894765039623),(53,4169401049959085973511),(60,72846267147480135132151849),(81,80273342496881),(91,8560325201819108827188),(93,67708037248198391331537046),(112,999887088206897294),(130,1787976884513071108),(156,999920078253432979),(158,67103426489689768914469006),(161,463924641380319239),(166,7584129092),(169,4462595633270683776317297701994550),(171,8228238752157111845004),(174,72846304040972139433107652),(175,454892702778335252),(176,1004421478589038644),(186,454903698095939622),(199,77379554490089513994657937),(202,36875742730930105991970822),(203,1013428677844263047),(204,8302034746649273958557),(205,218259904036963),(215,10773348923201055662084),(217,29140346839060),(218,77077913376038260135559344),(219,11275640964),(220,11544076420),(227,1335409),(230,17531416839961858464342022),(231,12282306695),(232,10847144912193109417990),(234,42540184495352216104079571086688682153),(241,127006345191559),(242,549493036447842323),(243,38085258954455229361668140),(244,311994743623349224523654709292),(246,4058770141607484596265),(254,9445818456959042035872),(255,62129789771824),(257,463918593932034070),(259,53332622925856),(268,6510329885),(269,220455974060076),(270,851269400552153231),(273,140203706269759),(275,12685009052),(276,132506252140713),(277,495452590168531017),(278,102266259734690),(279,64987105216483429735538740),(282,572010485164728352),(285,97314363260980),(286,123314012683421475182051360),(287,8043748802220925706402),(288,1013430327178879126),(289,8744747577974843482260),(290,3542193746400837730332),(297,30239925592079),(299,990910679036272788),(302,9445561728687785902230),(303,860289795288826018),(304,118760409899029),(305,1040449175089963151),(306,9372026980913873797318),(307,9445881515601102094542),(308,1148539958354346064),(316,1013430327178879111),(325,8892168410377017901201),(329,132503634845858),(335,51682885427219),(347,16107167796),(348,31133308234815862628343847),(365,9445746397715199426687),(366,51682885484599),(367,103366643867802),(370,8523726910),(375,12818825270),(377,47833453936695),(378,855787295642820753),(380,140200551743650),(385,110621398472192531379150926),(388,9408668240540165488790),(389,9445881505701738938530),(390,127005875363990),(391,9445818464105330507885),(395,14647106647829904506884),(397,8302007725048758247519),(408,887298196832829572),(409,896305396087570564),(418,112163609419908),(429,98531217821736868141146180),(431,1148545463832142025),(435,1040442027123286151),(439,963883583378350214),(440,1035941177416278150),(441,1035945575865442438),(451,2545884886946606546950),(452,104465954168855),(454,1153022671958966432),(456,508962286787174420),(459,47832446869511),(466,224306412503116),(468,923326993851793540),(470,572010484829044791),(471,932334193106534532),(473,69826572509278),(474,986377388634980484),(475,62129789599789),(476,119860593524899),(479,51132458672198),(490,1148550411634221218),(498,38387453479846891496267846),(500,7933005284632488460420),(501,572019280922140745),(506,118761685901462),(507,40135865663495),(511,9408839390521353044118),(516,1837530776884428881),(521,62129185398829),(527,29017540449518823783596048),(529,33853465129440271045066768),(531,1085487370991116421),(540,1013429776952729652),(547,2951807853052924698647),(549,14832771124),(550,9408924972109419585698),(553,1751949738842415122),(557,105007051874326),(560,122609976574004),(566,6936696433976968110220),(572,999917878962102407),(582,441403896880578610),(583,3542193739803633352731),(584,3505268729207736336405),(587,127008023060503),(588,9445881507353825190033),(592,15053052124237509427229),(595,436891499951816733),(604,68010268680581851062206621),(606,515043811728072296005119385733),(616,4649011904371877331020),(634,1044962113451909175),(641,3557064733),(647,7637857358012323340421),(649,9445818464104860688529),(650,9445818437715709108369),(659,213861857525859),(664,34155881069802362142638084),(666,3726683693038958862345),(667,14429905062),(680,9408924972108949561510),(681,1148550411634614494),(691,27203708975707365268570116),(692,508946893221715985),(695,30829748429675369062522886),(703,16108069036),(704,15906472108),(716,8191340761509778399382),(718,1085494518219399313),(722,110621398517234025747955790),(725,1080995317645164718),(726,67625804152854),(727,596758434119235748101247860910),(731,123709890871459),(734,4169450593401734242312),(737,4686022487208381456452),(738,67103315912816914985099409),(739,67077793497165),(740,572019281996062761),(756,98834371735454046510235724),(764,109412614987874),(768,62870636635070971340005509),(769,572019281593229374),(772,633902377990408073834369646736),(781,213856219611140),(782,8191210140627708854419),(783,216055242866692),(784,218254266122244),(785,999903581418209422),(786,213858904293420),(787,222652312633348),(788,3318039),(789,224851335888900),(790,31131795439656287464644612),(792,3252489),(793,3350793),(794,3285261),(795,3252501),(796,1918587496001439842308),(797,3318037),(798,3350805),(799,3186967),(801,3252503),(802,3173083187703512612868),(803,3320765255823988736044),(804,3350807),(806,3318043),(810,3318049),(811,3350817),(813,3219749),(814,3252517),(816,3350821),(817,3186983),(819,3252519),(820,3285287),(822,3350823),(823,216057927548972),(824,213861052039244),(825,217707194990636),(826,216060075294796),(827,222105241501740),(828,224854020571180),(831,3285297),(833,167681563672652),(834,3187007),(839,3350847),(840,4685981953712760283191),(842,15053052131384536809549),(843,3252549),(844,3318085),(847,3252551),(848,3318087),(850,220458121805900),(851,222657145061452),(852,217709342736460),(853,1824007332880343058),(854,1787978535861379090),(855,1801489334743490578),(857,69825297080375),(858,3318097),(859,756685010740740136),(860,1837518131762454546),(861,224307217989731),(862,222108194734179),(863,3219821),(867,3318109),(870,3318111),(871,80273342496868),(872,900800198816596040),(873,1143994578694602878),(874,1080944183911415920),(875,963850593599782998),(877,819735405523927094),(883,1035908187637710950),(886,1008886589873487968),(887,80273342496820),(888,657604719426961424),(890,486444288650321940),(894,55529901039657),(900,572024229798355023),(903,1955562061586669551620),(907,1955562061588078952454),(913,3959857188),(917,1148550408412930208),(919,140202833838288),(920,70126220897290829648175238),(923,9445746397715736297524),(926,8486502191785355886792),(931,3691421716),(937,1013430876867526816),(941,1035937871297044532),(947,8560329651539981877303),(950,314470623664994976676645617668),(956,1085498367919530129),(959,1080990362929848372),(960,463922444504735782),(961,968375087236694163),(962,55528894382121),(963,77378041681403195285545105),(964,62129185398825),(965,59380406648868),(966,508960089106317320),(971,67627347927078),(977,76775644991595115663720608),(982,53331481591825),(986,508950742586228783),(989,3542193746400837672988),(992,30527516988283608685920260),(993,2555860939762476901350322098241609),(995,62129185398804),(996,463922444504809545),(997,463924093772251215),(998,8523595838),(999,1013431426824650804),(1000,6174449693),(1001,9408852908468805959840),(1002,9408807825735300841505),(1003,463909248217432086),(1004,463922444504735766),(1005,314454301432251563378183651334),(1006,131401304367238),(1007,69826572509246),(1008,123710025072692),(1009,51682885394454),(1010,34088551882774),(1011,1013428127551529110),(1012,3557179421),(1013,12819202210),(1014,60480052568134),(1015,3542202753600629358668),(1016,140202833838296),(1017,972846794516365335),(1018,17181958366),(1019,140200082071702),(1020,1040450275608436886),(1021,123709555400854),(1022,572017632124526614),(1023,454903698095767557),(1024,1148536666665328775),(1025,102266461036706),(1026,30240126828564),(1028,118206560272436),(1029,972890232944042131),(1030,9408920467961378431145),(1031,69825498669118),(1032,9445746396066468855963),(1033,77380661380308926490812592),(1034,101166009729078),(1035,8523620381),(1036,7584129116),(1037,972890232944042132),(1038,628941247698974383220416757902),(1039,33854018585810625662386222),(1040,31131979875570177766735876),(1041,13429801704392592293947),(1042,56631426015279),(1043,3691421732),(1044,508960090515800137),(1045,67627213692964),(1046,572010484829143110),(1047,34088551882790),(1048,463926291520200745),(1049,454892702644117542),(1050,1040476),(1051,8892344054611514245277),(1052,131953610039350),(1053,508960090381426720),(1054,53332622925904),(1055,8188207149),(1056,1153022671489089693),(1057,10133700616),(1058,62128917299217),(1059,633898146455076167786943496349),(1060,549700692219197857197966205078),(1061,53329065590801),(1062,40136872591401),(1063,67076383940677),(1064,1148544913472348343),(1065,508960089106333737),(1066,8117414171977224265868),(1067,8855193813449733382184),(1068,56628540219439),(1069,8523296573793340145704),(1070,7248552027),(1071,122060556427421),(1072,17114554525),(1073,900799097895395409),(1074,92368641007625),(1075,69825297104947),(1076,118207634505780),(1077,4685981958111545188425),(1078,70126220757660545743331415),(1079,963849490866184201),(1080,999917878961782916),(1081,1148541614467653830),(1082,9999482902),(1083,30240126844950),(1084,391851654179504150),(1085,40134926139414),(1086,140203706269879),(1087,29139205685253),(1088,454903698095988777),(1089,990895282853224595),(1090,62870636653085369849487502),(1091,753715),(1092,6174449684),(1093,66497856833787026402869381),(1094,999899733328838798),(1095,9371909852130196578344),(1096,12282208403),(1097,140203706269883),(1098,1085491220020134033),(1099,4868332964281059952614886513688712),(1100,8117553784115428565140),(1101,67077793423452),(1102,4649007398023202455628),(1103,113260906021007),(1104,120960775135253),(1105,68010194893611054185111712),(1106,486444288650149893),(1107,102266460979345),(1108,9445818464106941358256),(1109,40135395975206),(1110,60480052420678),(1111,495452589698629654),(1112,62127306489873),(1113,8892267488468502978696),(1114,572024230469492830),(1115,569520428081633533429688893576),(1116,1085491219885858868),(1117,1040455223477985487),(1118,4685981954812607651913),(1119,1013430327178879174),(1120,972895730301067411),(1121,109960826789897),(1122,103915527094429),(1123,2089185),(1124,60480052568102),(1125,38387490413869084560539692),(1126,30225285519868054475153412),(1127,77378041681410892001181853),(1128,67627347927110),(1129,9445746394416463552672),(1130,8523726942),(1131,77380144614739444273250461),(1132,9445746394417134698656),(1133,77380144799408473029337248),(1134,8188207205),(1135,40135395975204),(1136,549463896302428168),(1137,1153022670549524625),(1138,8781690611216795689105),(1139,114912388489348),(1140,589329281139617271048737890449),(1141,4685981960860659458085),(1142,218256749289476),(1143,104466222637213),(1144,140200082071718),(1145,123709958054038),(1146,8117414171977224265876),(1147,8855401035659521876039),(1148,508946894630821896),(1149,1040432681274491015),(1150,549700692145365843807141281937),(1151,7674750854956036792455),(1152,55530236723205),(1153,508966136420106257),(1154,56631627399206),(1155,463926292795432998),(1156,6494006103054195196039),(1157,8855337954475728314409),(1158,1153045212014444709),(1159,140754602934335),(1160,9445881505698315427862),(1161,1040450275608289415),(1162,508967237811183693),(1163,495452590638030889),(1164,59379735519302),(1165,47832917008403),(1166,4161200147),(1167,1153045214162247888),(1168,572010485097168925),(1169,8191210140627239051399),(1170,1148536666665377993),(1171,572019281996062790),(1172,127008090284167),(1173,391843407506776071),(1174,1144034165945630846),(1175,62871559003799854209179781),(1176,1148550408748531872),(1177,539803519761609985081052635269),(1178,779215654804922503),(1179,7932996253789706584092),(1180,62129185767492),(1181,8523751525),(1182,72543814165000669659267232),(1183,43985364631569),(1184,66498889973067737440952468),(1185,753723),(1187,69827176046639),(1188,9445818447610508075117),(1189,1153061704957296797),(1190,1769943792024076292),(1191,109406776270856),(1192,4132331908230449299472),(1193,486444287844851717),(1194,463926292795170823),(1195,33853243727977340482420752),(1196,127008492937417),(1197,2804229396311583113222),(1198,122060220735638),(1199,123709488234653),(1200,30239858483222),(1201,140203907317905),(1202,6778658893),(1203,4021845122763840700453),(1204,1148550408748531869),(1205,56631425687559),(1206,59380540940324),(1207,463924644064911433),(1208,463924644199129120),(1209,47831507435527),(1210,1085494518219350182),(1211,77380661380308928101482672),(1212,59380540940356),(1213,119688342051743856322674717),(1214,12396716470724299653136),(1215,9445881487010645278889),(1216,55531578957860),(1217,96114288681857373186736174),(1218,1751951388109856789),(1219,9445881516150925017278),(1220,1040492),(1221,56631627014151),(1222,319781964573900807),(1223,72846340826363998915141768),(1224,43985364631593),(1225,572024229395554336),(1226,6778396717),(1227,436892599463755784),(1228,572013783632502857),(1229,108312969494662),(1230,53331213451281),(1231,30239321489415),(1232,119860593524836),(1233,6174416941),(1234,55528558764037),(1235,127008023060630),(1236,140202162593975),(1237,26296424220596698611761156),(1238,17114734814),(1239,727939574434689301093657149446),(1240,69826370822199),(1241,8892262985418631422092),(1242,77378263010813479612579997),(1243,33853944789827131569438764),(1244,33854018585804027250196524),(1245,69521536635570077278847113),(1246,1085495069048594558),(1247,981902380337037398),(1248,62128581623854),(1249,972895730502393991),(1250,122060220317767),(1251,56631157776391),(1252,927853683961716788),(1253,55529028624425),(1254,999917878961037335),(1255,1824027674583752780),(1256,1783495277937418316),(1257,140202162454711),(1258,62129185620016),(1259,7315292205),(1260,62128782958640),(1261,53332622778385),(1262,122060219670551),(1263,1080983771162443888),(1264,7674750846158937096327),(1265,118761685901513),(1266,1459217411391135748),(1267,9408852906269715202100),(1268,17114734807),(1269,66498484090639526938181777),(1270,1153061708514181295),(1271,8892267488468502978700),(1272,6493974569610130817159),(1273,436893149622231072),(1274,436892599463739424),(1275,47833655017479),(1276,55531914502217),(1277,8523751476),(1278,255033179546539802133392408580),(1279,56631426162767),(1280,11953940563712092479558),(1281,101167352111273),(1282,1148538315999994054),(1283,968356942006222948),(1284,753747),(1285,14315177864286972772396),(1286,77379554490087314904653984),(1287,9445746394416597770400),(1288,572019282331623504),(1289,130299040931908),(1290,508960090515644448),(1291,7010550965915685666961),(1292,8486475169636828758150),(1293,387349703685308436),(1294,508963389319012425),(1295,436891499951816712),(1296,824251100920053800),(1297,1085495065894527139),(1298,8486358059002946240680),(1299,7010609527006506008721),(1300,28413077566733106960474116),(1301,62129320009796),(1302,62127306473489),(1303,4169428084752600719433),(1304,77380144848953015792959657),(1305,53332421566496),(1306,8892312543159561363508),(1307,47834259308599),(1308,53329870954518),(1309,9445881516150320775343),(1310,77380144799411771899830473),(1311,990910678767476869),(1312,8302034753247350751377),(1313,1148550411231920273),(1314,72846488485888829802291340),(1315,55531511652393),(1316,9445881516150522241214),(1317,8892344075504718577824),(1318,1153061708313141438),(1319,140754603090127),(1320,3691421725),(1321,14647165178680061501444),(1322,1153054008107352221),(1323,77379554463065167384281233),(1324,131398552535110),(1325,9445746397715736297629),(1326,8892344075504718577821),(1327,86321663098932),(1328,122060287959175),(1329,72846340682231216505757705),(1330,127008492937351),(1331,40134322077713),(1333,67624126308374),(1334,999917328668999815),(1335,123709488177287),(1336,28715308972093318854197292),(1337,9445746390018550923421),(1338,508966136889843753),(1339,9445818456959042052256),(1340,8302025743848468717728),(1341,1148541614803345562),(1342,1153061706366836926),(1343,62871706577752443885592712),(1344,72845344589573134576918664),(1345,9445746396616225054880),(1346,9999671349),(1347,16040058974),(1348,72846340934460285912645768),(1349,69822882502625414171885704),(1350,140200014823574),(1351,13503584177088541343783),(1352,1153061708313141463),(1353,7969930299079226695813),(1354,423386197419933718),(1355,53327656263688),(1356,53327790481416),(1357,38386715538020300621275180),(1358,88859848212345678522023942),(1359,549501282114150470),(1360,3579091732649990471703),(1361,6198813155830516449320),(1362,1080985420429500528),(1363,69823398966405338145874054),(1364,8560068465856640852101),(1365,50581092057133),(1366,131957436235919),(1367,391858251249369095),(1368,508963389520125993),(1369,1810559),(1371,53332622835729),(1372,15089900570890291265540),(1373,69825297244231),(1374,53329065574417),(1375,490936345016475718),(1376,3320801288470640820242),(1377,1153061708312854623),(1378,69826371133527),(1379,53331682918429),(1381,140202833797270),(1382,15944260919304),(1383,131399223705680),(1384,53332622934033),(1385,423386198426525717),(1386,9445818456959310438560),(1387,4685909895568966672416),(1388,3320765255824928448516),(1389,454892702778163205),(1390,56627600588807),(1391,2990417),(1392,114903864623112),(1393,9445746396615218036881),(1394,5839044627),(1395,56630687899667),(1396,495452590436966473),(1397,495452590638293065),(1398,47832446959624),(1399,9445818456959444811977),(1400,10846928735012546469897),(1401,2804229396312321228806),(1402,6308945939),(1403,132506252288157),(1404,463918595878494230),(1405,47832447107091),(1406,51682885427238),(1407,140203236507823),(1408,53328260268040),(1409,314470321470447075264389660716),(1410,1080973868241920017),(1411,118757188837477),(1412,77380144799411770892746909),(1413,100616656699542),(1414,53332421533776),(1415,62127776063527),(1416,140203236188329),(1417,1801492083522560018),(1418,1035941177416278159),(1419,1040455223679312073),(1420,69826371084375),(1421,30831187460378296322424851),(1422,30830486416546749686530052),(1423,38386900045993434027507756),(1424,53881573171255),(1425,53332622811168),(1426,30829305680793252013326340),(1427,255033179546521786635035754500),(1428,463924642588180487),(1429,21762140573662811898560516),(1430,30225101070441715888963590),(1431,508967237542551600),(1432,1008926177124515936),(1433,3320765255821304053764),(1434,436896997912944708),(1436,60480052158502),(1437,122060220711095),(1438,572013781216305199),(1439,999917878961954963),(1440,17046405140),(1441,572024230469533775),(1442,69824827506767),(1443,1783478785128718412),(1444,8117540284314414530693),(1445,47832917008437),(1446,17181958382),(1447,17114734830),(1448,88859811120683203371794438),(1449,69825498636350),(1450,30830929165428868883472390),(1451,1824010627858006032),(1452,454892702644117512),(1453,463904850171043881),(1454,4169455102501000265774),(1455,140203706294455),(1456,463922444504588329),(1457,3557064723),(1458,463901001410486280),(1459,2804229396313730621446),(1460,68010268698601747599925408),(1461,31133455808768451700654089),(1462,12818833518),(1464,463918595744276548),(1465,43985364615209),(1466,8523710556),(1467,38387158331941710465400836),(1468,283753167957860360),(1469,119988027666791615414214677),(1470,7248535643),(1471,255033179546553315131432206357),(1472,1837530776884461600),(1473,224855966539780),(1474,884795),(1475,3984902086773780627500),(1476,15101255830),(1477,15101255863),(1478,391858250309730311),(1479,1765480327390117934),(1480,123616428434603792144596998),(1481,7010605009111415439502),(1482,72846304040972138493558980),(1483,101167352086678),(1484,26391030702085),(1485,252556090025577527100190015492),(1486,62129655373895),(1487,1783457341564592145),(1488,29140078370836),(1489,1837538475210555468),(1490,490917101146767368),(1491,7305658333200229924999),(1492,42540184482971909164453014456585420950),(1493,3763586205431351590988),(1494,1783487578738401321),(1495,222855504012178968679329153063),(1496,7248511027),(1497,1148541614803255456),(1498,140754602934455),(1499,123314603001751481291939888),(1500,391843405895991315),(1501,140203907670199),(1502,391853304319385607),(1503,53331683287072),(1504,906210194089666827543739220009),(1505,119860593524788),(1506,855785096552431751),(1507,8523210791),(1508,237713202851774116047855476780),(1509,1148540514217672758),(1510,4564081967666118052877509807964262),(1511,131952200777756),(1512,68010047252095123510861969),(1513,10804756496),(1514,141304357847136),(1515,53331481927712),(1516,10805313564),(1517,9408924967159201022109),(1518,9408852888674442166429),(1519,57430765617233265681473691),(1520,981897982156013608),(1521,6494042131851214160008),(1522,9445557217390704722077),(1523,1153061708514443439),(1524,88859848212345678522023959),(1525,1153045214162182345),(1526,2210953498543565441169770309369862),(1527,6174449700),(1528,391858252457369607),(1529,56631627382820),(1530,9445881440274957778999),(1531,539804123523457941504101761078),(1532,62129185521700),(1533,77380661123572959055986848),(1534,17593662578695),(1535,783720904035377307),(1536,105015642783906),(1537,88859848225856477404135430),(1538,118478530806414892184436742),(1539,140200082071575),(1540,508963388110798895),(1541,10847144917140509089798),(1542,10847144930335655264275),(1543,100066363441206),(1544,1008906931979452512),(1545,572024230469156911),(1546,59926940893229),(1547,77380144799411771899764896),(1548,572019282331172911),(1549,77379554490087315038904480),(1550,722987208043732522256977526788),(1551,1787969185448534020),(1554,47832447057940),(1555,572024780225306694),(1556,29319956398883712532529156),(1557,572024230469533743),(1558,495452590436704303),(1559,9445746397715938082976),(1560,218257957208073),(1561,279805279438555332391464910852),(1562,77077913376015167102664861),(1563,648558482005688342),(1564,8301759999025867030550),(1565,40133650972679),(1566,1044962114592628775),(1567,4685981958111746515017),(1568,3320805789321354469380),(1569,77077876473537963310186646),(1570,2048746225472978488259036617703428),(1571,463924642386616327),(1572,91812912341014),(1573,8301859084820712497302),(1574,62128917282833),(1575,119994078919438577879482386),(1576,8117553768722064375948),(1577,12752216221),(1578,8117540284860613075076),(1579,31133160660864922755940356),(1580,837766848812695697),(1581,391853303446970388),(1582,1842020077893984265),(1583,824253300950188182),(1584,29138400387077),(1585,436889300727111688),(1586,963883583378350223),(1587,8191322747112812421274),(1588,77380144641767089351426205),(1589,61662079786373210780573828),(1590,981897982156275784),(1591,7637857358011517993096),(1592,436900846203306001),(1593,47831507533831),(1594,8485997725394433114153),(1595,29140413947945),(1596,4503165404842680964478750352949393),(1597,238718270792957957),(1598,1144014920800567422),(1599,9408920465212465315952),(1600,40134926139412),(1601,1002769818758124531896023425045),(1602,8302025743848468381841),(1603,77380144830941916288123055),(1604,120960775921797),(1605,727939572700690847966047551493),(1606,8117414157133615865989),(1607,8191286718314249896081),(1608,62127776047141),(1609,454917441991213061),(1610,3959857172),(1611,8523143429417253658646),(1612,574473998380395573308752715798),(1613,8560329651540653170743),(1615,34730280319139297086324912641604296846),(1616,8191345273908451582099),(1617,423386197420032007),(1618,7637744768020833730696),(1619,72846303851795110653861975),(1620,360328106927726613),(1621,1747451636101980164),(1622,364833905914200072),(1623,136189121869855490242397749252),(1624,16949421718934404128692279803545534468),(1625,51683154124822),(1626,69825095983126),(1627,571987392802971689),(1628,7674566190327542120583),(1629,1076480171736342663),(1630,120960776175637),(1631,8117540225480609046564),(1632,3726584616046985289734),(1633,463901001746030614),(1634,463918595811434566),(1635,463918594066391081),(1636,7637744766371566289032),(1637,4132331908230315040784),(1638,53331213467665),(1639,72846082648514208631947304),(1640,9445881516150925041883),(1641,69823768085966836679122996),(1642,40134120751121),(1643,2068941968090061800866585428148228),(1644,9445746397716005118153),(1645,85772041625732),(1646,14905541203348301398060),(1647,122406949338767741249798148),(1648,463926293466570784),(1649,990895282651824268),(1650,515043811359164434478686937128),(1651,1842020079101992969),(1652,29139809861637),(1653,508963389520404559),(1655,12349530262),(1656,8043721778971679006760),(1657,572019281995980887),(1658,247617327813474940895273492550),(1659,9445881440274957803575),(1660,224853684822022),(1661,2679079),(1662,60814736668099663551592576886139109446),(1663,14942295096402295488540),(1664,463918595274473513),(1665,9445746397716005126289),(1666,178676478173188),(1667,1153054010859290825),(1668,633902377621518183820794716212),(1669,60480052453383),(1670,100616656568359),(1671,572013783363928119),(1672,1148544913673740489),(1673,118761685434439),(1674,123709958054086),(1675,218256615055366),(1676,4501514510226281676846),(1677,8892168410377152118929),(1678,495452590638030895),(1679,8191322686632289820680),(1680,8191322686632289894408),(1681,855784546259771542),(1682,1153061707440677047),(1683,123709488226505),(1684,6789194545579203674132),(1685,109962438246409),(1686,8486484173537817460935),(1687,7932987261437885997188),(1688,34156176033039613593534470),(1689,2147663877),(1690,1837521980522872908),(1692,118478493705750165850341382),(1693,554004883889045550),(1694,12818235444),(1695,77379554345954532427841693),(1696,1044962120633180246),(1697,51133398310982),(1698,4021822604766240948252),(1699,67077793349709),(1700,1810554),(1701,463914747386470468),(1702,463924642991120452),(1703,6715272442052010745876),(1704,495452588758982663),(1705,1035942826683719814),(1707,69826371051599),(1708,423386199030833174),(1709,436896997912920086),(1712,8560329700476840435910),(1714,40134791921671),(1715,8191322686632289968160),(1716,66799645494767073151221893),(1717,121509860581509),(1719,67103315525452912480362504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508842,get4 s2508842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c2548bd30199 0x105c3a188350ed2 0xdf442686f90806 0xd41a0875d133a) (w 0x11d41a38869005e 0x5843b0833508e2 0xbc559845c805f 0xd644d8762805f)) (q (w 0xed2403c8250bfd 0x8fc1a0849b01c6 0x100c52086f8928b 0x1d741c0837d00ee) (w 0x11d45308347128a 0x2acc22e8471066a 0xbe0b0872d005e 0x11d422e834310d1))) (q (q (w 0xbe559802f02c2 0x1c4c52f822f1011 0xbc23b88350952 0x24120b0c7fb0ec2) (w 0x185c0fe422f8376 0x1fee0898a5e83fb 0x24ec3b484370ea5 0x492520c7631566)) (q (w 0x3e40738a4102ee 0x1c4a520c02f02c2 0x1d84092817b0ff6 0x39c0b080f91482) (w 0x12cc42f4161805e 0xdac42fcbc30ff7 0x297c230811308e6 0x11d2520c161005e)))) (q (q (q (w 0x5ec0928a6981f2 0xbc52080e70e26 0x2f0a520c16108c2 0x1d4a26dc4d509b6) (w 0x1be421c80af0062 0x49c0bb817900c2 0x228a21cc0e7024a 0x1dc37c81890062)) (q (w 0xc61fc83ed00c2 0x4ac0bb80e10279 0x1f9c1fc875d0062 0x39c21c80f908e6) (w 0x136c0178bc3027e 0xc60b08a410ec2 0x3862398b4919b5 0x185c3b289270ed1))) (q (q (w 0xbc28c80e1068e 0x1d8c257816109b6 0x1d840188b17027e 0x24ec3b440e19482) (w 0x1d8c070843d027b 0xe0a070ca410ec2 0x5e403b8123139a 0x48e20184430df2)) (q (w 0x48c21cc6170a31 0x3843ae893b0ed2 0x39c01884af0ec6 0x29043b084db005e) (w 0x298452f403182c2 0x1d8426d80310e26 0xbe01781611482 0x24d402f8bff02d9))))) (q (q (q (q (w 0xc60c08113014e 0x54414b81630185 0x60423d8869012a 0xc6396803114be) (w 0x1d8402fc17b158d 0xea070c02f08fa 0x12cc628403b8362 0x112c1f680308247)) (q (w 0x48c5e180af018a 0x1dc37c818100c2 0x1c4c017847f0eba 0xdac018416181c2) (w 0x5b409981490dde 0x21a40c08061015e 0x1d7403b86f9012a 0x58442f802f08fe))) (q (q (w 0x5b20b0c0e10e26 0x44c053836b1392 0x58422b8a5f0062 0x18403b86f90302) (w 0x1c4c017847f0eba 0x347c093403181c2 0xbc23f875d0062 0x26444ee81268063)) (q (w 0x1d74018874300f6 0x312018c02f08fe 0x21a4093809500c2 0x346a062c18101f2) (w 0x1bbc04a802913de 0x11ec099813506d6 0x1cb405780c502da 0x1da4201885f0302)))) (q (q (q (w 0xc420c86f9082e 0x11fc3ae847d0ec2 0x2aa462f40c5805e 0xdc4070c1db0aae) (w 0x1cb405380af0dde 0x31c048814082c3 0x35c3ac8b3b02c2 0xa6c31088ed019e)) (q (w 0x3e401f806100e6 0x49409586a90e86 0x1c4c0bd89211902 0x10142068403018a) (w 0x106437c84170ed2 0x1d7423e87610062 0x1aa2018c02f08fe 0x3a44908129183e))) (q (q (w 0x1014300871302f6 0x31600c8403081a 0x129c2838c4f13a1 0x2f0a063c17b01d2) (w 0x1c4c04a81231992 0xa5c0c380c5018e 0x21a404280f901ce 0x1d7423e87610062)) (q (w 0x299a062c02f08fe 0x247465740c782fa 0x26cc30c40d78582 0xb9c0b88135114e) (w 0x238c5e180af01ae 0x5ec38980950246 0x61c3a182cf10f6 0x6406386f9018a)))))) (q (q (q (q (q (w 0x11bc59d88690eb2 0x1d742fb872d01f2 0x1d8401880e708fe 0x2722062c02f08fa) (w 0x35e0b9816f015e 0x5640b2844b0191 0x229c04b82e3029e 0x1c4c06b82f70fd6)) (q (w 0x506396817702f6 0x35c173891d1a79 0x4a403486390e26 0x31c37c81411a66) (w 0x39c062847f0eba 0xc4017847d0ec2 0x31c37c87130302 0x11fc3ae847d0ec2))) (q (q (w 0x27444bd4161805e 0x3a4253862102cb 0x34cc094806902c2 0x1d7406386f90282) (w 0x1d8401880e708fe 0x586062802f08fa 0xbc23e88170ec1 0xe0c024838688af)) (q (w 0x1aa226dc419133a 0x35c20282e7101e 0x3c41c186370302 0x34408e80010092) (w 0x27141c046018e26 0x1be43008387870e 0x46c50f845709b6 0xc40628161023a)))) (q (q (q (w 0x11f43b0847f0eba 0xe1c3ae4031805e 0x47407c802f08fe 0x90c1eb40c58236) (w 0x6042e28403066a 0x1243ac83830702 0x1cb408e80c501fe 0xbc073847f0eba)) (q (w 0xc438980990976 0xba44eb8676818b 0x178c3e685f10eb2 0x231417182490b8a) (w 0x18dc0bb89d102b2 0x1a407881290c76 0x1d7439680050002 0x1d8407383bb08fe))) (q (q (w 0x26425d802f08fa 0x1606280310e26 0xe0c3b483e316b9 0x127c21d86b311aa) (w 0x3243ac84fb09fe 0x17142f188350be2 0xb8c4538249015a 0x5440ac8135118a)) (q (w 0x264396812902ee 0x1bbc01d822c82c3 0x30c1e480a7015a 0x54409a8c59019a) (w 0x33c04c872d0302 0x6c03d86390e86 0x314002816100c2 0x11fc3ae87130976))))) (q (q (q (q (w 0x11f43b080e70062 0x4aa002c457005e 0x11fc3ae89d11862 0xeec017847d0ec2) (w 0x30c44bd401b8062 0x4ac23f875d0036 0xbc23e876102f6 0x5943ae401b800a)) (q (w 0x5ec01883bb08fe 0xee017847d0ec2 0x1d8a062c2cd19dd 0x5861a387651806) (w 0x1d8c37780e10279 0x1d6459d816106da 0x199c09280f901f6 0x1a400d80cf0076))) (q (q (w 0x5ec64087430256 0x1d8423f875d0e5a 0x16002802f08fa 0x23742b58a450ed1) (w 0x1bbc1a185e30be2 0x12ec0c081510266 0x1d8c00dca5f0132 0xc4002871306da)) (q (w 0x5b409a88a68077 0x15c02881810186 0x1cb4237803b06e2 0x2641d3802f08fe) (w 0xee01880050e26 0x1d8c23d81130035 0xc400287130076 0x5f403b8d6e800b)))) (q (q (q (w 0x11fc3ae80050df2 0x16017847d0ec2 0x231200dc0950ddd 0x2640ab803193de) (w 0xee0c3872d14be 0xec070c0a70191 0x586389809902af 0x127414e81870952)) (q (w 0x90e118898882cb 0xa740c3881702c1 0x12fc4ed86f9093a 0x1da4201800508c2) (w 0x1d7423e8761082e 0x58641a802f08fe 0x26421d829d02ad 0x229c462885482af))) (q (q (w 0x55c15b4387850e 0x5dc0bd849d0e26 0x11840b085070a02 0x1425f89db0df2) (w 0x11fc23e875d0ec2 0x160c63a4005805e 0x1d0c3078aff0ec6 0x1bbc0618759010a)) (q (w 0xb8c09980ad0b8a 0x13c40ac8151118a 0x143b5872d060a 0x11f44f3402f94be) (w 0xba0abc0050ed6 0x1dac3ea872d070e 0x5dc0ab8761000a 0x2544348140805f))))))) (q (q (q (q (q (q (w 0x297c278802f0132 0x5dc0ab87610faa 0x5ec38980050ed6 0x55c3b0817d0df2) (w 0x12a4389402f82ee 0xd1c49f875c8283 0x99a0b0c6f90806 0x5842188cd3087a)) (q (w 0x1cdc28c83ed0326 0x11f426e86151a2a 0x25120b0c0050ed6 0x11c452f845d067e) (w 0xdd423f895d1012 0x15b413442b78e5a 0x1d8c3098769082e 0x1d84002876b0fea))) (q (q (w 0xade15b875d02c2 0xada1f1c613130d 0x5843b0814109e2 0x50624e80050ed6) (w 0x29b215bc4f10ed5 0x30c435444578226 0x11be25787ce88c3 0x3bc4a644db82c2)) (q (w 0xf6e1ed8cc48a33 0x97a300c4c715ad 0x201211bc2d9046e 0x21fc12fc0ef003a) (w 0x18de21a89e085b3 0x60445382f71725 0xb2c44f816a85ef 0x34ac093463b826a)))) (q (q (q (w 0x1f56076871a8f9f 0x335437c47f58ebe 0xcea404c0ed0eba 0x176c5f4433b803e) (w 0x1b5242ac46b08ca 0x71c39f46d58146 0x1cfe17e82c4838f 0x2f8242fc11711f5)) (q (w 0x1d3a44fc4af096a 0x119a47dc335029a 0x2ee2490c1031412 0x48434482f105aa) (w 0xde460585090cce 0x2bec48d825115ce 0x302a16ac29f098e 0x1da21bcc35919f6))) (q (q (w 0x295a344c7631272 0x3b4566491b8326 0x24d62ef8bf0924f 0x24fe4828a8f0fd9) (w 0x26aa0c7c443031d 0x30941608d330096 0xafa179c10305e6 0x280a4a2c2bd1816)) (q (w 0x2964307494d859a 0xf0455f497b8baa 0x23524c3c3bf16ea 0x5c24d5c7cd04b2) (w 0xe1c06649c5826a 0x26f64de81c69393 0x71a4e6c613149d 0xbec69149d79446))))) (q (q (q (q (w 0x277608a8cee85f7 0xffa0aec48102b9 0xda46b043ff89e6 0x282617e8c669407) (w 0x23f21bcc04b06f1 0xee45e648fd8302 0x29061a48d5a9447 0xe1a05dc3ef0175)) (q (w 0xfcc64f4387831a 0x291603d8b6a87e7 0x832527c0f304ad 0xb7a52bc299059a) (w 0x334209dc8c50276 0x15ac4c442df8c22 0x6d61ea81b494b3 0x4cc52fc00d0da9))) (q (q (w 0x2eac2f04a67826e 0xe9426585a494db 0x209a547cba30dd6 0x3462554c9890466) (w 0x12242f94ab58bc6 0xf5a564c5e5157f 0x226a04fc09f0afa 0x26431b4acd8bc6)) (q (w 0x231404b81548c6f 0x119a56bc3010fd6 0xde0818a37006e 0x28dc23384c506f1) (w 0x306c46c4b378206 0xf8455d48d989be 0x2dae1e18d469577 0x2dbe1ef83dd11a9)))) (q (q (q (w 0x35415f895b0a69 0x40c01b85df0bb6 0x151201bc07b00ce 0xe0206ac25104b2) (w 0x30ba01cc3830072 0x12dc51f453589b2 0x4dc258849a9727 0x1ff629e87fc8963)) (q (w 0x2e8e0818d0f098e 0x182a304c2ff0c11 0x6943154bab89d6 0x25de30989769773) (w 0x18843158b470941 0x339c09544a18c72 0x10245df4bcd824a 0x2e0426284c1074a))) (q (q (w 0x1cb425f8bda9703 0x1da425487130e86 0x1cdc0fe87e0977f 0x1cde30b818b0906) (w 0x20d25e9c5771311 0x131c4d54be9893e 0x1494465880697e3 0x2714453802897ff)) (q (w 0x2f0c06b80af10d2 0x12cc37c84f1060a 0xbc0be844b0976 0x143b5872d02ee) (w 0x1daa017c17b0e26 0x1da400280d7935a 0x143b584f11076 0x17ca017c141005e)))))) (q (q (q (q (q (w 0xd1c0a0830512f6 0x143b5847f08e2 0xbc3ae89590eca 0xbe002876b09e2) (w 0x5bc44980530fb9 0x4d4182818302e2 0x12fc26387130ed6 0x5f462685070952)) (q (w 0x14e3af86f9083a 0x25cc639817b01e1 0x1704204862b0c7a 0x3c62b6885d134a) (w 0x183c25f8af50ec6 0x1d7c110872d05f2 0x2f345cc862a8443 0x170427f840918e6))) (q (q (w 0x131c5ae883515ea 0x1dac2c6858b17d2 0x1d0c11d85830442 0x1d7c1688053052e) (w 0x2e64250405384da 0x5f43d6810101fa 0x1d0c37c884b157a 0x1cb40298803114e)) (q (w 0x33f2029c26d0ebe 0x2bac3b142218bb6 0x28dc3ac887d0b06 0x131c3b584bf069a) (w 0x30c420683828477 0x88437186e50cea 0x131c26284c10476 0x20d2110cae7069a)))) (q (q (q (w 0x21542cb8c8109fe 0xe0433386e9004a 0x95435486a71452 0x14fc1ed840d148a) (w 0x176c2278aa10206 0x8843e4846b0f02 0x23844db4221869a 0xe0c48089890846)) (q (w 0x199c618862110aa 0x163c3ec86a90202 0x113c2eb89871a1e 0x176c1a6853f08a2) (w 0x30c465683828477 0x165c37186e50cea 0x19945fa8af08b2f 0x264400f80690c3e))) (q (q (w 0x165c1ef8d4d0706 0x1da411d876b0c22 0x954228844f0ec2 0x176c1a685430a7e) (w 0x2bcc0f889d8803f 0x175c344853308ca 0x2e741cf85b10baa 0xcea11dcc730ada)) (q (w 0x256c5798bcd0d36 0x8ec46e433b98e6 0x50640c81410ebe 0xe944b2893b1781) (w 0x2b9448c862b0dd6 0x8ee63981a90ada 0x7c433a89650b81 0x3f457a812916fa))))) (q (q (q (q (w 0x8ec1ac8b1d0d3a 0x6a40a0856d18e6 0x1415b895883e3 0x2bd45be8b548477) (w 0x2fe44c0833b15ca 0x50463981f10f16 0x8ec3af83750ada 0x231c3b541418eca)) (q (w 0x2e040f8c93b0ec2 0x4a42b689531706 0x5043ae8c8100f6 0x1dac56587608477) (w 0x8ec3af8005005e 0x1d7403d812901f2 0x55c3b041418282 0x2e742324157805e))) (q (q (w 0x2e1446e86470bae 0x9dc2fa84a509f6 0x1d7c2b6885d04e2 0x8ee0a0817702ae) (w 0x170407884fd15e9 0x55c3af856d0476 0x3c60f8814102ee 0x5062b681ed03fd)) (q (w 0x55e2c481c10a81 0x2cca0f6c4a50be9 0x25541a68ae71232 0x8ee30a8a9083e3) (w 0x7c43af802f0ec2 0x17243b58979066e 0x160c2b6896d0352 0x7c607881410b0e)))) (q (q (q (w 0x7b42b6885d15b1 0x2b0c5b041ed8ada 0x1d643af830504ef 0x1d8430a8b5f0476) (w 0x160c2c381f103da 0x1dac4b681410352 0x3c42b689790b92 0x506002875e81e3)) (q (w 0x160c2cd8aeb0ec9 0xe844b28c4483db 0xe120f8c62b151e 0x2dd211dc33712ca) (w 0x34c12285e10a52 0x114409384cb01d2 0xce40f88b8315ea 0x178c4c88b73069e))) (q (q (w 0x34e03d823b151e 0x11720f8c349132d 0xa5414542b78686 0xce64fb862a8517) (w 0x26222d5c5ab0c1d 0x178c56285a50b66 0x264c35386e9098e 0x131c2f185390a0e)) (q (w 0x131c28284a5093e 0x8c40e881f28b93 0x1a2c33786690466 0x1d0a0e8c2ed0d0e) (w 0x6a45a841f383f2 0x1afc30f86630af6 0x1d720d4c67d0cf6 0x6ec43685550706)))))))) (q (q (q (q (q (q (q (w 0x85c0d4828103e6 0x1da4080811f03a2 0x2bd455d858b08d6 0x12944c484ff158a) (w 0x5f45f887cd106a 0xad42e48539098e 0x23a419541a98e86 0x1cb42d880530c32)) (q (w 0x160c17e84f708be 0x6a2029c76b158a 0x14c3b4881f194e 0x2fc441a849f094a) (w 0x5ec37c8713158a 0x14e42e4817702fa 0x185c68340538ed6 0x1d0c4c8875d0353))) (q (q (w 0x7440ed82ca83a3 0x2dbc173846b01f2 0x11bc26687cd1576 0x8a43b441d187b2) (w 0x207c24388b883e7 0x20d42b583c70b9e 0xbb41688b850526 0x235437585830d1e)) (q (w 0x178c39685a51356 0x1d8a118c7690c2e 0x1d0c29c840301a6 0x12fc11887cc81a7) (w 0x2b543ae80d30a3e 0x1da429c86170316 0x74415a81f30ec2 0x27ec55987610ed2)))) (q (q (q (w 0x1dac0a0876b00a6 0x34e221851a80a7 0x14a0e8cb6f0845 0x2eec3b441f39622) (w 0x7cc3a1805301e2 0x7ce30a8d2480a7 0x1d82029c0530ec5 0x151c3074231805e)) (q (w 0x29c377428188f6 0x151e3bf8ac48847 0x1d7a00fc01f0f91 0x5dc43a45c98442) (w 0x14041e085ee8c7b 0x184c5da4663894a 0x1afe017875e8d13 0x1e2e26386890ed5))) (q (q (w 0x141425f802f0ebe 0x12a4626876902ee 0x61c37c81830e26 0x241c12a8af08fbb) (w 0x28043b480f115d6 0x1dac3338697135a 0x13e42638b470706 0x1d6c1df82b5097e)) (q (w 0x200e029876506ea 0x1d7c4018a150441 0x200e01780530eca 0x217602982210ec9) (w 0x200c28484170d7e 0x140420b82209007 0xbc3af80530eca 0x226c5b58cf48443))))) (q (q (q (q (w 0x21741be876b12f6 0x88425f84fd098e 0xbf4017875f0eb6 0x200c029876506ea) (w 0x14c51787648443 0x1afc401822109f6 0x88401785c88443 0x23fa110c0530eca)) (q (w 0x1d8a2e4c29d0882 0x2af419d802317e6 0x1d0c2e486f902fa 0x1d9400c86ef039e) (w 0x1c4c44884a500a6 0xea19dc75d0952 0x10cc37c803b8c6e 0x21843a18bc3157a))) (q (q (w 0x1c243b589ad0e56 0xe9423283d90bae 0xcec3158c570c72 0x14c3b289c715ea) (w 0x127c252849d0fba 0x8843ae84a90e26 0x12fc26380d68677 0x12fc3c540d78676)) (q (w 0x1be425d803a8677 0x2f0c0bd817d0e26 0x184c4e686891756 0x140420188350ed6) (w 0xbf406b833b0a0a 0x1afc110875d0fba 0x212c3a1403b8ed2 0x14c556887c81af)))) (q (q (q (w 0x2244211433b8b62 0x107438980190df2 0x2bd428384a90c56 0xcec25f8505138e) (w 0x1d7c2a38b810ed6 0x1d9401d85b1005e 0xe1c064433b80a6 0x13cc37c8bc30132)) (q (w 0x100c20e871309d6 0x141c24e84a90ed6 0x1cb425f85050766 0xec3ee80530eca) (w 0x100c56387128847 0x1a2606180cb012a 0xa5c18583231449 0x21c3448291050e))) (q (q (w 0x42c08886ef0e5a 0x4543af85470ed6 0x1f7417e842302e6 0x8843ae803b0b62) (w 0x25345ef430b80a6 0x12a438980d7059a 0x3e418586f9189a 0xcec211817302e2)) (q (w 0xec3ee82fd0e5a 0x42c00d80c281af 0xb8c4628309015a 0xa5c04582f50c32) (w 0x1cb40e782cd17ca 0x3c43b1401b85fa 0x5f437c801b0e86 0x16c406b817b0e26)))))) (q (q (q (q (q (w 0x13dc3ee82210eba 0x8a43b0401b8076 0x11bc28f403b8036 0x1e430b84e5139a) (w 0x6c3b080530316 0x7a06bc03b0e86 0x1e42d882db097e 0x1d940c580d70ed6)) (q (w 0x1d8430b803b0e86 0x1cdc3ae80530036 0x50400fc01b0ec2 0x18342d084da8077) (w 0xec3b582ff09ba 0x1d8430b801f0ebe 0x34342b1401f8036 0x22bc05b854501f2))) (q (q (w 0x143bf875f0eb6 0x1d840298765003e 0x18545da403b8036 0x1d8401d876b09ca) (w 0x1e1c304403b8036 0x11ba03cc61517ba 0x6c3b081611a4e 0x171c56c40b78076)) (q (w 0x1dac2f1877f1632 0x25b4675880d004e 0x2dc3af83751272 0x15b402987650a4a) (w 0xec3b180f10e86 0x7c3b4801b0ec2 0x7e2b98a748037 0x1cb42268bab1785)))) (q (q (q (w 0xee18289cd0c26 0x1d9448b858304ed 0x6c3ac83050076 0x1da4309802f0ebe) (w 0x7b45a7403b81e2 0x3c43b4803b0eba 0x1d84017875f0ec6 0x250a017c76b0e86)) (q (w 0x2aec40f403b893e 0x131c1d68b6100a7 0x198c0788ac517e2 0x1d64002875f098e) (w 0x2fa43b185e30036 0xbe3b0802f0e86 0x2de00d8c9b0eb1 0x156c3b080050ebe))) (q (q (w 0x2e8c54a40d7805e 0x35c3b280f18206 0x1d84002875f098e 0x2da06bc01b0eb2) (w 0x1d8406b85470ab2 0x35e01780050ebe 0x28d20a0c0b904f9 0xfac55a41cf885e)) (q (w 0x1f345f482e905d6 0x1d64263875d0ed2 0xae43c041ed8036 0x1d942ab80b68443) (w 0x1f340f68221005e 0x6c3ac80d70eba 0x1d84002875f098e 0x35e2628500816f))))) (q (q (q (q (w 0x1d743b2855909e9 0x40c235834906a6 0xbc00d8759098a 0x9f42df41ed8ec2) (w 0xbc4490821709fe 0x302c699853d02fa 0x19ec335868d0c56 0x198c33886a7074a)) (q (w 0x94402585d7089e 0xb7414f846b08ce 0x2dc01781eb152a 0x1d643b0810303da) (w 0x34ec2f042218036 0x14f429d82510b72 0x303457d82a915ca 0x19ac1cb84a108a2))) (q (q (w 0xbcc09481251a66 0x12a427d84f90d4e 0x7b401781eb094a 0x130400d87590206) (w 0x17d2110c7610442 0x29ac15f82511a76 0x40c0f685f30bb2 0x886110801b0eb2)) (q (w 0x18ac03e82d515c9 0x4a41cb8d330c66 0x2f6c38942778206 0x2cac074c0e90553) (w 0x1cb413b83a5081a 0x2dc3b5802f03d6 0x28cc110876903da 0x141425f8d33024a)))) (q (q (q (w 0x1d840818129072e 0x18aa13bc01b0eb2 0x9dc20a83a501d2 0x49469984bf072e) (w 0x1cb42828a330252 0x7b405b876b005e 0x1d8411087690206 0x2482074c01b0eb2)) (q (w 0x1d643b080e909fa 0x5ec15440e98036 0x3a42808509097e 0x2dc3b5802f0e5a) (w 0x3a611087690ec2 0x2f6c0e781651785 0x1cb40be86f9139a 0x1dac430802f0ec2))) (q (q (w 0x2efc14f4165816e 0x49469983970c72 0x12a438981650252 0x40c110876901d2) (w 0xbc0f5801b0eb2 0xbe3b080b70ed6 0x18ac2288af91635 0x8c43af40b7820a)) (q (w 0x155c4bb402f805e 0xb743af40e98532 0x6c3ac84bf09ba 0xd1c68a4105805e) (w 0x73e272855282cb 0x1d9400d8d090eb1 0x1c4c693880883db 0x6440c9846f024a))))))) (q (q (q (q (q (q (w 0x279c0b087f302ee 0x1dac017845f08fa 0xbc4e6846e82c3 0x5dc0c98c368443) (w 0x138466c851f0eba 0x8c601786170856 0x185c577855303d9 0xdc3b14277805e)) (q (w 0xeec3328c571816 0x119c5e1861f089e 0x41414f8a9508d6 0xe5c13b84bf09ae) (w 0xbc09281291a66 0x1d7c08182210462 0x6c3ac876b02c2 0x15f41678bfa806f))) (q (q (w 0x22e45e185cf01d2 0x7b41ea82df0b36 0x1cb401b817715aa 0x884118802f0c2e) (w 0x1d640b0875f0206 0x1401bc76b0036 0xeec227805281d3 0x11ac46a87d91356)) (q (w 0x147c25f87e108ce 0x3a43af81030316 0x1d6401786170b62 0xba029c0370036) (w 0x12c438940e98fc2 0x143af810319aa 0x10dc45c86f901d2 0xbc3ae80530886)))) (q (q (q (w 0x6a401b801b0eb2 0x3fc61d4005805e 0x3a62c18b6c80a7 0x1601b8ab30009) (w 0x112c01bc7f1005d 0x13940c28198820b 0x13840c585208333 0x41430a803708de)) (q (w 0x169c3034037805e 0x1444237850b03da 0xdc3af802f0906 0x1c4c0c48808820b) (w 0xbc0bb8c39024a 0x122401a42218eba 0x8840828bb2806b 0x120c00d87590206))) (q (q (w 0x1dac01b802f0ebe 0x1d6448782dc820b 0xa9c68c42218036 0x243c16082bd161e) (w 0x1da408189110806 0x145c286801b0eb2 0xdc0178005020a 0x335a118c76b0ebe)) (q (w 0x25842ef839700e6 0x11a457289910706 0x9de081834913b2 0x88413b80350461) (w 0x14340f685391222 0x40c08284030a2e 0x1d7c01b84830eba 0x1da4017801b0eb2))))) (q (q (q (q (w 0x6e0b0876b000a 0x1d8c00d80050279 0x6e1fc8b14800b 0xbe0a78135144d) (w 0x2d9201ac4e1182d 0xde136829d10de 0x41621e85550369 0x213a09ec43d03a9)) (q (w 0x1fd43a341618786 0x6d639a88c5000a 0x75626b84e1137d 0x65e13c81970021) (w 0x17ac15382e905ad 0x88649a892a83db 0x152118c6150931 0x2f8a02ac95f10c2))) (q (q (w 0x1b3a13bc8c5070e 0xa9e0b580a701ca 0x2bc0b487fb1341 0x44436741698132) (w 0x6ec57e42a99122 0x231417088a704d6 0x21843dc42b98e72 0x160c1fd8ac51342)) (q (w 0xaa43ba84bf0572 0x52c153816902e2 0x2640a38181012a 0x136427189a08573) (w 0x1e7c0898a068583 0x5c416087a90572 0x2640c082a702d2 0x52e0a3814b012a)))) (q (q (q (w 0x5a627784e91341 0x25c39c87eb0295 0xa9e25988988297 0x1b3c4488afd0ee9) (w 0x32c13581bb009e 0x1e7c477822d114e 0x12fc0b483fb07de 0xa9c4d080af012a)) (q (w 0x1fac04c81810296 0x32a027c739012e 0x1b3c026805907e6 0x5c40b988a70266) (w 0x2bc3f5804f138a 0x60439c82a71342 0x52c04a8099012e 0xaa43a38774809f))) (q (q (w 0x514073818102d6 0x3cc36780a7000a 0x1ce43f58095009e 0x30417b404f812e) (w 0x51c50b88c4828b 0x304c4db414b8302 0x1f342ff83e70c8e 0x12ec43089a082d3)) (q (w 0x54424e88350f72 0x13c0c080af01e6 0xfbc4d042a98266 0x8dc24a80c90796) (w 0x3cc39c814f02a2 0x13c0c082a902da 0xc04462416d8266 0x1ce40b6846d0553)))))) (q (q (q (q (q (w 0x26820b6c04f0302 0xfbc0a884950796 0x5c40b580c901be 0x1ce446280ad050e) (w 0x5b4099804f0302 0x5b4079814e82db 0x53e02781810266 0x229c14887eb1389)) (q (w 0x5c661388b482db 0x210215cc4b5056d 0x28344ef42c191ae 0x3cc36a42d598fe) (w 0x27743d242dd81ea 0x1d1c11a877b05c3 0x8d6076817b0952 0x7da179c31d108d))) (q (q (w 0x3fc3ed8805023a 0x20bc66182e901f6 0x136425842f5838a 0x206c191c9df0617) (w 0x12dc53c874701ce 0xa843f487250906 0x1f343318a9a8677 0x25721e1c5e31552)) (q (w 0x278c6b543f3821a 0x11e41f986d5147e 0x131c078441588fe 0x14140be897c81e3) (w 0x19dc24f86b50a02 0x105425f86b30786 0x1ebc38480f10f4a 0x2cf455487990676)))) (q (q (q (w 0xa843f487250bc6 0x1ef415087e9179e 0x216412d433b8f8a 0xbac12985910392) (w 0x108e16c88ec84b7 0x28fc52788010da9 0x112e23f8925154a 0x4e6273813907d1)) (q (w 0x28fc22589df140a 0x24943f48725154a 0x11b615081c708fe 0x148c28e843118fd) (w 0x29443928191096e 0x11be3d78bd50906 0x198c62b80ef0e8d 0x2bd423585d7089e))) (q (q (w 0x250a24ac10308ce 0x1a1c35482f1094a 0x3ac07785190c42 0x125426084c50e8e) (w 0x2d2c15f81c90396 0x11b43d2810308de 0x1e643de833b0bee 0x13ec2f9433b8542)) (q (w 0x328c1cb812908db 0x3ac07785d7164a 0xafc1288747166e 0x11be5a582a10206) (w 0x128641381a70f6d 0x277a237c53908de 0x169c4ac844b09ce 0x272c3aa85590a9a))))) (q (q (q (q (w 0x1c9415f81bb0f6e 0x1e641b182a10fd2 0x1e6423787a5092e 0x64452d444b8676) (w 0x11bc528872488df 0x18f43e944978906 0x10c419f84b508ba 0x40c241849718fe)) (q (w 0x1ebc5ea8d110f4a 0x112e19d87990896 0x19e45478abb08d5 0xeec55482eb05d2) (w 0x1e944ef81030f9a 0x12fc26f84e309b2 0x12e453c8322892f 0x62c3f48725096e))) (q (q (w 0x14e41508483092e 0x269c3d243238f8a 0x328a24bc0f90206 0x189c4b386ab163e) (w 0x2dec0d7849f094a 0x17cc4c480eb01de 0x19cc32e8747104e 0xaf412882e90cee)) (q (w 0x178c5548497057e 0x112c3e283230f5e 0xc8e15087990676 0x1f9415f8251164d) (w 0x139c23a433b8542 0x2f5446982d48897 0x12d412b42d58f5e 0x125e08687e684af)))) (q (q (q (w 0xb5440884af14f5 0x1216ac4f717aa 0x12a444343238646 0x2a9451f44b18fd2) (w 0x186412e44b98daa 0xb0c4d389a900ba 0x2314392405d85fa 0x131c12e83290432)) (q (w 0x1ebc0e387c50c32 0xbf402e87a50fee 0x1d4493800480bb 0x2f3c0c3825d8e16) (w 0x2f3a02ec75500ba 0x1fdc3e28005046a 0x12c439242358ef6 0xc24146893d118a))) (q (q (w 0xbee17d87af038e 0xbec5cb828d0f45 0x1ebc02e8235000a 0x2f8a02ec77b05fa) (w 0x25401788c50642 0x31c211ac8e3010e 0x18ac31083a5168e 0x49409480eb00c6)) (q (w 0x1c2c0be87ad1466 0x12c439280f5046a 0x6417e81c7000a 0xbee2588004846b) (w 0x1e9436a8235179e 0x3e408a81110216 0x1763d7877b00ba 0x61c0768abd0e15))))))))) (q (q (q (q (q (q (q (q (w 0x224425c4235979e 0x270c1fa84b10e4a 0x143d2811508fe 0x1e64191877b0f5e) (w 0x323412488c48613 0x1d44ca870b12a2 0x6ec39181f703ea 0x71c3db82cb034e)) (q (w 0x4dc4ef43f58eaa 0x12e6053863702d6 0x5f43d68cc10f6d 0x1e6401e84b90e16) (w 0x136e25887250eaa 0xbf426d83f50da9 0x22441668755046a 0x142588725154a))) (q (q (w 0xc8c3bd879900ba 0x25413b43f58f5e 0x1b543858c8d010e 0x71c07c81111096) (w 0x8d455283f51122 0x12c439282cd0eaa 0x1dec3cc805d000a 0x31aa1fac7af0646)) (q (w 0x13cc30c832b0472 0x71c36a80b302e6 0x113c2494239874e 0xe9425f849f0bca) (w 0x1eb405a8b8302e6 0x1c2c116817d1096 0x8e400c8c8d0136 0x1ebc0e3812d026a)))) (q (q (q (w 0xff40b5409b87b2 0xe1c484423982de 0x1c2c1b08081174e 0x39c07a8abd0daa) (w 0x1ebc0e3809b02b2 0x64620409b8472 0x17cc36a884b093e 0x178c0ef870b0cc6)) (q (w 0xfbc3e2826b0192 0x5cc25f84f307f6 0x51c462831d016a 0x1c941668755038e) (w 0x8e41ec80050962 0x34461440b585fa 0x1eb455e8c730a0a 0x1c2a068c17d1096))) (q (q (w 0x71c00c80d1097a 0x1c2c25f8ad081a3 0x1b5405989e102e6 0x12740a480bb01a2) (w 0x8e409a80b50136 0xb343aa823505fa 0x1425887251122 0x143c385409b8f5e)) (q (w 0x3e4088884b0daa 0x1c9444883f50136 0x1d5411a83090962 0x1ebc02e82cd000a) (w 0x176191877b0f32 0x69c30d83c71415 0x25cc5a08ba11312 0x26e00280ed0a06))))) (q (q (q (q (w 0xb541a387c515ca 0x6421f81931526 0x9742418b930e4a 0x2ce2418b930e4a) (w 0x62c16a809b0f89 0x1fa428182a5034a 0x79205ac0050906 0x2c7c3e640bb854a)) (q (w 0x1a1c41882ed02c2 0x9bc333866f16a2 0x1c8c0fd8b9f04ea 0x1c2c03a87b7034e) (w 0x1b5401e81110972 0x1417e889114f2 0xb543e285e3096e 0x120c05a87250322))) (q (q (w 0x1eda059c0b30ef6 0x1f3417382cb045e 0x12fc1a387c50f7a 0x2cfc4608acb0ff2) (w 0xe7205ac481021e 0x69c28140d18abe 0x2e4c39280050f6e 0x270c05a86d50902)) (q (w 0x43c36a40b58902 0x2d43d24147822e 0x1b52059c77b0166 0x1d5406281110216) (w 0x5e45e8870a816b 0x29e40928a8b06e6 0x178c2f9849d1912 0xb5439287c501da)))) (q (q (q (w 0x142418b930682 0x2416680f9022a 0x191a062c18b0112 0x177c1518bff168a) (w 0xabc5e984a30956 0x1f143db85e3106a 0x1424182d501da 0x71c62587250316)) (q (w 0x31458581db0f7a 0x1d5405a82cd05c2 0xc8c02e877b0166 0x185c48f405d8f32) (w 0x6a2059c481087a 0x155454440b5896a 0x2d2422e83730056 0x2421e800d095e))) (q (q (w 0x120c5f583410906 0xa9404d402b8c2e 0xaa04dc0050fd2 0xae02e80b3016a) (w 0x31628181a50135 0x4f41ca82310119 0x5408283310666 0x349452483b90022)) (q (w 0x41621e861705fe 0x2340c98d4915c5 0xccc5ca8395027a 0x24b400a85e30662) (w 0x10f430b83b90022 0x283a082c483020a 0x4140c584830c2e 0x41425781a8820b)))))) (q (q (q (q (q (w 0xe4a082c02b00ba 0x45c0878d2f0666 0x541988392827b 0x4f4120823f0022) (w 0x8fa09ec4811a4e 0x120408788c10482 0x9e43f380108293 0x1208bc481022e)) (q (w 0x64c571849d148e 0xccc35b88b7011a 0xcc42ad85550d9e 0x10f430b813d0292) (w 0x135451e408d822e 0x23469383b90b6e 0xac02e8617020a 0x2362aa8d408057))) (q (q (w 0x416166855b13ad 0xaa08bc48304ad 0x1b42015c05d016a 0x249c38c889103c6) (w 0x1417e86ff1186 0x4f652c8778816b 0xa4a0a4c5610ba1 0x1b4408881490c76)) (q (w 0x2d449387191122 0x160c09e86ff1186 0x12fc272879b11aa 0x62c3a4851f000a) (w 0x1ccc30b822905fa 0x2d625a8437074e 0x1c6404e8a5907ad 0x12d4272879b0136)))) (q (q (q (w 0x8a43a483430032 0x10dc3c786170a3e 0x17401580b5096a 0x31438c409b8316) (w 0x34945248c6c816b 0x1fec38c40c58c2e 0x110c37f88c3124e 0x8a426c87490a3e)) (q (w 0x29ca0a4c617000a 0x12dc0a48c6d0856 0x8a43a480b50c2e 0x1e3c17e80c50f36) (w 0x17404d818b000a 0x9aa015cb8b0056 0xbb204dc1df0152 0x8cc15940a98d0e))) (q (q (w 0x23d2062c989016b 0x60c1448293118a 0x108456f857a8293 0xf145b341798782) (w 0x71e08481268353 0x2a20f1c4a51605 0x16c0b940a98cde 0x8be077856683cb)) (q (w 0x8c615780eb1659 0x166211ac3f10889 0x17642f8424189d6 0x323444180a284af) (w 0x3bc075833884bb 0x9d61e7823484df 0x1e212bc257055d 0x1e2438f40798322))))) (q (q (q (q (w 0xb560d38cbe84f3 0xb5616a849d148d 0x10141d2826f1799 0x14142838b23093e) (w 0xb8617e8bc484df 0x32ca184c3eb1451 0x356451443238982 0x346b582b68673)) (q (w 0xd0e1a78382856f 0x41e083834f08d5 0xe642a68cbb0735 0xdce41f8b8686c3) (w 0x17c21cdc49d0fe1 0x1641b0439d9056 0x4452f4059809a 0x2542244361802a))) (q (q (w 0x260048a6702a2 0x2d721e7cb050e15 0x62c46c43ef8b16 0xfee218836087eb) (w 0x2a6c1fec8ed0fc9 0x19cc5bd8c5a887f 0xa8408182bf037a 0x11163388caa837b)) (q (w 0x6f225ccc150be1 0x19ca0dec2a118ee 0x31dc3a384bd96f6 0x137c3cf44db8542) (w 0x139e04c8be089bb 0x13d637b886518c5 0x2f82285c4bf1359 0x62c29a81fd14ee)))) (q (q (q (w 0x1d5440c874e8a1f 0x145e4d687548a23 0x151e0c6829d14fd 0xf5a28bc4f10a2d) (w 0xa4425d833f0afe 0xa460c68099019a 0x16c4201841d0dee 0x1d5c17d87110a2e)) (q (w 0xa462d8829087af 0xcfc23f895901a1 0x1bdc0be8507097e 0x1ada068c5b10522) (w 0x11fc51f8a4f14c2 0x1bdc0be8507097e 0xf5c06883cb086a 0x1d5c17d87110a2e))) (q (q (w 0xcfc23f845c81a3 0x5f424e812b01ce 0x11fc5274291989a 0x43430e43d78976) (w 0x1adc2a9c30509e2 0x1bdc0c68081010e 0x145c06880610522 0x3463ab82fb0e22)) (q (w 0x2b3a148c1830aa5 0x157e3a7860f0ada 0x1d2420b830509e2 0x3463ab851701a2) (w 0x5b406483f10c1d 0x31c37b80af012a 0x1adc07c84ed0e52 0x60c1ff81130aa6))))))) (q (q (q (q (q (q (w 0x10543a443f1860a 0x2f8427685b107e2 0x34443087110a2e 0x3463ab82fb0e22) (w 0x1ca430982cf0581 0x34c400242c18306 0xad45c282c10eaa 0x19a41a9894487e3)) (q (w 0xbc4343868b0cea 0x9442eb866307e2 0x2a543f184670096 0x1d2c14f832308d6) (w 0x1d5c17d871101a2 0x1d2c08187e3057a 0x1f94002429f81a2 0x16ec4e6875487e3))) (q (q (w 0x12942bc89a317c2 0x1a1c33a866f0776 0x9441bc82f10a7a 0x17642f385ad057e) (w 0x1314260886107e2 0x3443a58375053e 0xde617d87110eae 0x1d3a276c9610f69)) (q (w 0xb043aa451791ba 0xbec38882b50a2e 0x1d2c08183790eae 0x13b44e042c181a2) (w 0x1d5420b810307e2 0x1d2c26282c10e92 0x1d5c25f89ad01a2 0x17d42d1830e86f3)))) (q (q (q (w 0x184c4b1829d118a 0x105c20c87550dee 0x1ca41bc85010806 0x1d243ab82fb0e22) (w 0xe5c05b43798582 0xe940818d330252 0xa7c26284fb168e 0x1d241bc849f094a)) (q (w 0x2de068874b0582 0x29405380210ded 0x6435b8a2102e6 0x26b42af87548043) (w 0x12fc27c80a585fe 0x27b446240d18e8a 0x1ca425487110a2a 0x5141c3429f8c26))) (q (q (w 0x60c12e894b0222 0xc742d488e4828b 0x28bc3a88145118a 0xb063a2872911c6) (w 0x3240148a210295 0x1ca44628321015a 0x13cc27343218306 0x29c0b982f70192)) (q (w 0x1ca4190825d0222 0xc86430818305fe 0xf3411681b7048d 0x4d45f0809b0132) (w 0x5ac17b84f30c0a 0x323408880a702e6 0x60c17f872904ba 0x2e5a04dc32110c2))))) (q (q (q (q (w 0x6419c41b785c6 0x1d52123c0f91442 0x2f8421d831f0582 0x2b427980c9036e) (w 0x23140a588fd050e 0x1d1417f872905c6 0xb020dbc8610306 0x6dc4b187550136)) (q (w 0x91c2548711093a 0x1d24068849f094a 0x276c37b409b8e8a 0x26e3a480d10136) (w 0x13c44d688570149 0x1d243a2809b0e96 0x29647d845c8137 0x33c404c838719c9))) (q (q (w 0x1ca4430889117c2 0x127404d84a90e22 0x211437b40d18e8a 0x12fc3aa80d1036f) (w 0x28fc0a340d189e6 0x6da0a3c95d08fe 0x22440b986b7014e 0x28843aa82ff0306)) (q (w 0x1d14254871101a2 0xa9407580dc836f 0xf43158b8308a2 0x5bc35b8021025a) (w 0x13ec5c081831122 0xbfc51081b709f2 0x51c3a58755000a 0x26c254871101a2)))) (q (q (q (w 0x2722010c745093a 0x1bdc67880dd812a 0x184075862b00c6 0x60c4308129024a) (w 0x1ca427d8b811706 0x127400c84a90e22 0x33c404380dc80c7 0x211437b818310c2)) (q (w 0x51c3a5802100c6 0x14394875501a2 0x127404d84a90e22 0x25c459940218e8a) (w 0x271c292817d1926 0x1d4457a86f70e9e 0x21845f0844d053e 0x127c17f8729139a))) (q (q (w 0x12a43888005094a 0x142c3a2809b0042 0x112c11f40218042 0x1adc08788c107ae) (w 0x1d2c23f89c3147e 0x26c25487110042 0x863a28729093a 0x8427889ad0a21)) (q (w 0x26e149896880c7 0xc2068c4f3191d 0x100c37b85150132 0x2f84282850102fa) (w 0x184c4d689cd097e 0x1d22018c1830e52 0x376201841719ca 0xc84064821d0289)))))) (q (q (q (q (q (w 0x1ca404c83870306 0x288449141458976 0x121422e80f50d6e 0x12fc0a284350792) (w 0x2641c380dd0a02 0xbfc27b87290976 0x183a06ec8910306 0x28844998029046a)) (q (w 0x13cc05780d102da 0x313437b80dd17c2 0x60c43080310eaa 0x8403182fb0e22) (w 0x13dc05b874505fe 0x49a010c7570e52 0xcb2018c07301de 0x115428f4063859e))) (q (q (w 0x13943ab40b78a42 0x185405b80210e9a 0x2de010874d0eae 0x148429184e1113d) (w 0x5162b6874e81bb 0x185430685830b72 0x2dc28684030eae 0x1d5c18280210e9a)) (q (w 0x29f444f87f0828f 0x843a68615060a 0x62c3ab8147016e 0x2b8205bc0210e9a) (w 0x227c3a8851f069a 0x139418289cd07c6 0x1d543ab86150316 0x1d3423e874b016e)))) (q (q (q (w 0x2d320a3c02110ca 0x73c3aa41b78b36 0x843a68757016e 0x292444f8a42843b) (w 0xd345fa874505fe 0x1d2c0a3821d0ea2 0x843a6861508fa 0x1d2405b87550eae)) (q (w 0x843a686150a1e 0x51e05b87550eae 0x62c21e848301b9 0x185405b8755028e) (w 0x863ab80210e9a 0x2de30b84830a1d 0x1441181ad0e45 0x3c44e382ed0c56))) (q (q (w 0xe9440f86870db2 0x1f3457a86750ce2 0x2b1426385e30cc6 0x845f4802117e2) (w 0x3c641a802081bb 0x11ca0a3c10d0d6d 0x87651c80f908fe 0xfcc51f84790d6d)) (q (w 0x1410e871108fe 0x3743a584ef06ba 0x16c405b874d07b2 0x339210ec0f1093a) (w 0x10cc0be86f7053a 0x1bda11ac0b70e9a 0x3d435b817d0b92 0x220c11a8be1054e))))) (q (q (q (q (w 0x60c10e80b70e9a 0x11040be86f6848f 0x17c4144856b0b9a 0x160c2aa8247118a) (w 0x1c244c988d50ea2 0x842f187290992 0x3c42548711093a 0x392123c0b70e9a)) (q (w 0xb8c05040e581e6 0xeac0c182a70246 0x1d144e1874a8143 0x49403688ed1706) (w 0x5f405080e70256 0x39435b85c90dee 0x91c1d286a9026e 0x1c440c184a5093e))) (q (q (w 0x3c405b874d0952 0x15c1b2881c81cb 0x1fac0958061072a 0x27c11a86b701ce) (w 0x10cc19f8a4f1036 0x17dc39480e517c2 0x12a438881830042 0x3c424e80b70e9a)) (q (w 0x8d443a409f843a 0x12a43888a4f1036 0x3c424e80b70e9a 0x1425f83c281cb) (w 0x1d140728be10ff6 0x8404f80f91442 0x12a43888247093e 0x87407880b70e9a)))) (q (q (q (w 0x37606e874a813f 0x37423f8a3f013d 0x12742548711048e 0x2dc3a685b101e2) (w 0x1d54566874e813f 0x37649d874e816f 0x8763aa80e58042 0x9145664235813e)) (q (w 0xa1e06e8754848f 0x2ad214fca510e21 0xb944d884cd05d6 0x1d22160cb1911aa) (w 0x105c02f42fb846a 0x1202fc2350e92 0xdf4500852d0562 0x178c2f08b3b068e))) (q (q (w 0x36c34b84bf082e 0x23b43a28c3101b2 0x4944e8812b00e6 0x48a06cc5f7111e) (w 0x29c5f086b701ea 0x26cc06680c30876 0x25c06c8755052a 0x33c0c087450b8a)) (q (w 0x1cc618886511da 0x1ca4095812500c2 0x27442fb888f097e 0x13d40c3888c81b3) (w 0x45459d834707f2 0xa4047429589de 0xfb40c383218196 0xa7404f801b06d6)))))))) (q (q (q (q (q (w 0x13a421d8d2c8673 0x16c0c381730196 0xa7419c837100a2 0x27c3a4801b09ea) (w 0x17c3884365868e 0x17dc447821880bf 0x32c6188ae086d7 0xbf43a28187123a)) (q (w 0xdc4028821913a2 0x129c1b2833905ce 0x6c388817b06d6 0x27c3a484f5053a) (w 0x354a0bdc3470042 0x25c44280c300a2 0x354c19040c38036 0x4dc0b543218036))) (q (q (w 0x32c21d8d2d0fd6 0x30c190805100b6 0x13d414e817b031a 0x1ca404f87490036) (w 0x16c1904051868e 0x2cbc00d826d02e6 0x60c25f837509ea 0x17fc173805f02e2)) (q (w 0x16141a3853f0baa 0x843a880510eaa 0x4540a5405185f6 0x974167831504ee) (w 0xc2202fc18d06da 0x1cc02f874b111e 0x18641c188e300c2 0x13dc39485b1082e)))) (q (q (q (w 0xefc24e84f50bee 0x8d43a48021068e 0x12a4388849f00a2 0x2dbc550405f81e2) (w 0x2b145f8846b103e 0x27e2fb874b111e 0x13e433a86e30b49 0x220c35b40c3880a)) (q (w 0x51c0a5417b991a 0x5ec13b82a9012a 0xe0c030818d0e52 0x17c04f836d0186) (w 0x178c254849f0e22 0x13d4078849d077e 0x14429c82350e92 0x2a8a028c3470042))) (q (q (w 0x179c05d405f81ea 0x30e5738460813f 0x562078c4ef17c1 0x51e04c8729118a) (w 0x4d40aa823702d5 0x32e4064804d0516 0x3d407986b7014e 0x26439489ef028e)) (q (w 0x5561888baa828f 0x3e417e84d90b31 0x171c1d2416b8322 0x26ac2c684cb02f7) (w 0x24ec0d787230cee 0x3f45c186270cbe 0x8de2f1883f0202 0x9c328850302fd))))) (q (q (q (q (w 0x16fc1c086750836 0x251c26584630b8e 0x178c1f589ab0b1a 0x261c58f428b80e6) (w 0x1a2c17687cd08c6 0xa8c69842fb8436 0x4ac14582fb170a 0xfac41f823700e6)) (q (w 0x40407e81030bc6 0xfac002823701de 0x251c2df42378042 0x24ec118428b8b1a) (w 0xbee2f1883f0546 0xe12184c34d1a1d 0x1fba18ac161081e 0x178c2ff87cd07ce))) (q (q (w 0xce647681268643 0xd96088810b0dad 0xd44df84e51611 0x185c0c884b71a4a) (w 0xc74187898886d7 0xbf42c18c69061f 0x2c2421b84bf11aa 0x185c0c88735106e)) (q (w 0x14f401c43798f4e 0xf6434d86eb0b2a 0x6940d189bf0cf2 0x7e45ac82d10276) (w 0x9b4149828911be 0x9642c1830f0656 0x12fc3e688d505ce 0x1d2c03d84b714ba)))) (w 0x1e9c30b819117ca 0x1cd441b836b06f2 0x9dc7a50056 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,52),(3,220453289377796),(4,39881302521181483182778978484463239301),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,126457260597391),(15,62127776047145),(16,11275321384),(20,7674638256168252850309),(21,123707339964488),(23,3854123345765153851548425721618572),(24,40135731363845),(25,17047003262),(26,77380661380305079072579744),(27,72845676635438720129359913),(28,11953940559863398596612),(29,6510305339),(39,86321394720868),(40,109412682047528),(41,40135865565191),(42,9408852905716066951301),(44,574474001738252496559116836999),(46,16107044936),(47,756691059061342248),(49,9445588749735861485728),(50,508946894765039623),(53,4169401049959085973511),(60,77077876450999073982660765),(70,1085494517279514710),(77,9408924948468644200605),(79,441400596197974035),(80,986374639990210692),(81,80273342496881),(82,8117540262320624508968),(84,283758665985802284),(89,132506252402889),(90,59926940852244),(91,1080956278069231656),(93,549493036447866899),(97,31133160660866022603563017),(98,69822545502228),(99,53331213074449),(104,9408771827179080302737),(105,72846082666534655126405265),(106,56629546967087),(107,436899747228942415),(108,27916972564257096578072440277557313556),(110,92367500484648),(112,7674638256168252833927),(114,11275214888),(116,16040583295),(120,8228229759804418359336),(130,1085478023397187747),(131,423386198628032519),(139,123708817088660),(145,986376289861664908),(156,5172559208745083154613084496306308),(157,557137702884440286079614631989),(158,1085498367180677247),(160,91880170278820815613206537),(161,463924641380319239),(162,92366560927784),(163,4888605470969044681215890041217064),(164,8892321532763677368468),(165,57430950030624209373372557),(166,7584129092),(167,86321528971364),(169,4462595633270683776317297701994550),(170,140754602909879),(171,508963389318750249),(174,8892371098751414640836),(175,454892702778335252),(176,8187912261),(178,123709958053959),(180,2576168109980266115307515287126060),(181,1013430324963811351),(182,67101913865685123478986894),(184,572019281996005446),(186,454903698095939622),(188,277331515718223329419927584784),(189,15053092665431323000910),(199,77380144799411771899355281),(202,36875742730930105991970822),(203,1013428677844238471),(204,1148541613997891741),(205,218259904036963),(212,4021714505178561028102),(215,10773348923201055662084),(217,29140346839060),(218,963874235783757879),(219,140754603090151),(220,11544076420),(222,3210062263487788654633),(227,84023517546402781887266822),(230,17531416839961858464342022),(231,140203907670241),(232,38387527275832034923741200),(234,9408852910117939150934),(241,38387490413872933992087596),(242,8191250689517230866567),(243,38085258954455229361668140),(244,311994743623349224523654709292),(246,69822948237338),(248,436896997912944648),(249,140202833830071),(254,1085491219751608480),(255,62129789771824),(257,463918593932034070),(259,53332622925856),(268,6510329885),(269,220455974060076),(270,16107503656),(272,391853303446970375),(273,140203706269759),(275,12685009052),(276,132506252140713),(277,495452590168531017),(278,102266259734690),(279,3320765255823652986886),(280,3689587533012904771590),(282,13490257960),(283,50779053820368481578975255),(284,932349587209011350),(285,55530505183240),(286,123314012683421475182051360),(287,8043748802220925706402),(288,9408825870374608806038),(289,8523227181),(290,3542193746400837730332),(291,314470925859565401035378360348),(297,30239925592079),(299,7248191508),(301,572013781216280623),(302,66497856775238581174190193),(303,30240126607365),(304,118760409899029),(305,1040449175089963151),(306,9372026980913873797318),(307,9445881515601102094542),(308,1148539958354346064),(311,29319919505393918195081248),(314,8855513638850856026253),(315,544750745008009854327788241032),(316,702623667833872412),(320,77077544396111991228653718),(323,131952670662696),(325,572024230469304367),(328,140202162233491),(329,132503634845858),(330,64987400580583931190517800),(335,756690502996631592),(339,986391683225854100),(340,105016045355165),(347,8043753306917111496837),(348,1013428677172691077),(352,572019282465710135),(362,118754034229289),(364,30240126795781),(365,9445746397715199426687),(366,131951932645510),(367,1148550411634614491),(368,101167352037511),(370,8523726910),(375,12818825270),(377,633898146455076167787547476125),(378,572013781216305193),(379,6530877071554545590414),(380,140200551743650),(381,4685981933919269093382),(385,110621398472192531379150926),(388,572013783363952695),(389,15101288605),(390,127005875363990),(391,77380144857950868393631871),(394,549501282114150408),(395,14647106647829904506884),(397,8302007725048758247519),(400,4685905389770248912958),(401,53332421566486),(408,887298196832829572),(409,896305396087570564),(412,1787959289978093572),(413,255033179546553311831286497284),(417,391857152945356807),(418,112163609419908),(429,98531217821736868141146180),(431,1148545463832142025),(432,131956026753228),(434,963870935705747542),(435,1040442027123286151),(437,77077913344503714076139606),(439,963883583378350214),(440,1035941177416278150),(441,36876406948845091201581102),(444,628946386039603677258310721622),(451,8117364618637226418316),(452,104465954168855),(454,1153022671958966432),(456,508962286787174420),(459,47832446869511),(461,140202833805405),(462,7248584740),(466,224306412503116),(468,923326993851793540),(470,572010484829044791),(471,932334193106534532),(473,69826572509278),(474,986377388634980484),(475,62129789599789),(476,119860593524899),(479,51132458672198),(487,8855337954478413062225),(490,1148550411634221218),(493,56630687965263),(498,38387453479846891496267846),(500,7933005284632488460420),(501,572019280922140745),(503,38387564236884622717698094),(506,1153045214162247885),(507,40135865663495),(509,8855450585157538005193),(510,1787963140617969668),(511,1148531717184946326),(516,1837530776884428881),(521,62129185398829),(522,1080985970789654685),(527,29017540449518823783596048),(529,1787959292192882711),(531,1085487370991116421),(540,8892344075504718643408),(543,8052431076623400620605350066094084),(546,3689754181594427990020),(547,2951807853052924698647),(550,9408924972109419585698),(553,1751949738842415122),(555,122060220784775),(557,105007051874326),(566,67076719632417),(567,1153045214564909213),(582,441403896880578610),(583,3542193739803633352731),(584,3505268729207736336405),(586,3800466180030907998261),(587,1013428127551529107),(588,9445881507353825190033),(592,1080925486911496233),(600,6509994013),(604,67073766473773),(606,17531453764976303055118357),(616,4649011904371877331020),(621,261239018514399273),(622,123710024220758),(630,4169324483266855952406),(641,3557064733),(647,9445818456959041732648),(649,9445818464104860688529),(652,216057591799814),(659,213861857525859),(664,34155881069802362142638084),(666,1153045214363582624),(667,14429905062),(675,8892267504960976068744),(680,9408924972108949561510),(692,508946893221715985),(695,30829748429675369062522886),(704,15906472108),(715,2555860942179922658159066190561298),(718,1085494518219399313),(722,110621398517234025747955790),(725,77077876473537964384174254),(726,67625804152854),(727,596758434119235748101247860910),(731,123709890871459),(734,4169450593401734242312),(737,4686022487208381456452),(739,67077793497165),(740,1085478021853487239),(756,98834371735454046510235724),(764,109412614987874),(768,572010484829118496),(769,572019281593229374),(781,213856219611140),(783,216055242866692),(784,218254266122244),(785,999903581418209422),(786,213858904293420),(787,222652312633348),(788,3318039),(789,224851335888900),(790,31131795439656287464644612),(792,3252489),(794,3285261),(797,510088727061914898414886371472),(799,3186967),(801,3252503),(802,3173083187703512612868),(803,3320765255823988736044),(804,3350807),(806,3318043),(810,3318049),(811,3350817),(813,3219749),(814,3252517),(816,3350821),(817,67076719624269),(819,3252519),(822,3350823),(823,216057927548972),(824,213861052039244),(825,217707194990636),(826,216060075294796),(827,222105241501740),(828,224854020571180),(831,3285297),(833,167681563672652),(834,3187007),(839,3350847),(840,4685981953712760283191),(842,15053052131384536809549),(843,3252549),(844,3318085),(847,3252551),(848,3318087),(850,220458121805900),(851,222657145061452),(852,217709342736460),(854,1787978535861379090),(855,1801489334743490578),(857,69825297080375),(860,1837518131762454546),(861,224307217989731),(862,222108194734179),(867,3318109),(870,3318111),(871,80273342496868),(872,900800198816596040),(873,1143994578694602878),(874,131951194325124),(875,963850593599782998),(877,819735405523927094),(883,1035908187637710950),(886,1008886589873487968),(888,657604719426961424),(890,486444288650321940),(894,55529901039657),(900,572024229798355023),(903,1955562061586669551620),(907,1955562061588078952454),(913,3959857188),(919,140202833838288),(920,70126220897290829648175238),(926,8486502191785355886792),(927,12349530278),(931,3691421716),(937,1013430876867526816),(947,8560329651539981877303),(950,314470623664994976676645617668),(956,1085498367919530129),(961,968375087236694163),(962,55528894382121),(964,62129185398825),(966,508960089106317320),(971,67627347927078),(982,53331481591825),(989,3542193746400837672988),(992,30527516988283608685920260),(993,2555860939762476901350322098241609),(995,62129185398804),(996,463922444504809545),(997,463924093772251215),(998,8523595838),(999,900812294114689044),(1000,6174449693),(1002,963856087936049173),(1003,463909248217432086),(1004,463922444504735766),(1005,314454301432251563378183651334),(1007,69826572509246),(1009,51682885394454),(1010,34088551882774),(1012,3557179421),(1013,12819202210),(1014,60480052568134),(1015,3542202753600629358668),(1022,38387195225429858958237718),(1023,454903698095767557),(1026,30240126828564),(1027,4686022494356817854511),(1029,972890232944042131),(1031,69825498669118),(1033,77380661380308926490812592),(1034,101166009729078),(1035,8523620381),(1038,628941247698974383220416757902),(1039,33854018585810625662386222),(1040,31131979875570177766735876),(1042,56631426015279),(1043,3691421732),(1044,508960090515800137),(1046,572010484829143110),(1047,34088551882790),(1048,463926291520200745),(1049,454892702644117542),(1050,1040476),(1051,8892344054611514245277),(1052,131953610039350),(1053,508960090381426720),(1054,53332622925904),(1055,8188207149),(1056,1153022671489089693),(1057,10133700616),(1058,62128917299217),(1060,549700692219197857197966205078),(1061,53329065590801),(1062,40136872591401),(1064,1148544913472348343),(1065,508960089106333737),(1066,88859848194340626935234600),(1068,56628540219439),(1069,8523296573793340145704),(1071,1040449723772100743),(1072,17114554525),(1073,900799097895395409),(1074,92368641007625),(1075,69825297104947),(1077,4685981958111545188425),(1080,999917878961782916),(1081,1148541614467653830),(1083,30240126844950),(1084,391851654179504150),(1085,40134926139414),(1087,29139205685253),(1088,454903698095988777),(1089,990895282853224595),(1092,6174449684),(1093,66497856833787026402869381),(1096,12282208403),(1098,1085491220020134033),(1099,4868332964281059952614886513688712),(1102,4649007398023202455628),(1103,1013431426019033128),(1104,120960775135253),(1105,68010194893611054185111712),(1106,486444288650149893),(1107,102266460979345),(1108,9445818464106941358256),(1109,40135395975206),(1110,60480052420678),(1111,495452589698629654),(1112,62127306489873),(1113,8892267488468502978696),(1114,572024230469492830),(1117,1040455223477985487),(1118,4685981954812607651913),(1119,1013430327178879174),(1122,103915527094429),(1123,2089185),(1124,60480052568102),(1125,38387490413869084560539692),(1126,30225285519868054475153412),(1127,77378041681410892001181853),(1128,67627347927110),(1129,9445746394416463552672),(1130,8523726942),(1132,9445746394417134674080),(1133,77380144799408473029337248),(1134,8188207205),(1135,40135395975204),(1137,1153022670549524625),(1139,114912388489348),(1141,4685981960860659458085),(1142,218256749289476),(1143,104466222637213),(1144,140200082071718),(1145,123709958054038),(1147,8855401035659521876039),(1148,508946894630821896),(1152,55530236723205),(1153,508966136420106257),(1154,56631627399206),(1157,8855337954475728314409),(1158,1153045212014444709),(1161,1040450275608289415),(1162,508967237811183693),(1163,495452590638030889),(1164,59379735519302),(1165,9445746394417134690449),(1166,4161200147),(1170,1148536666665377993),(1171,29139004432392),(1172,127008090284167),(1173,391843407506776071),(1174,1144034165945630846),(1175,62871559003799854209179781),(1176,1148550408748531872),(1179,7932996253789706584092),(1181,8523751525),(1183,110621361578704934185582662),(1184,66498889973067737440952468),(1185,753723),(1187,69827176046639),(1188,9445818447610508075117),(1189,1153061704957296797),(1190,12282355881),(1191,109406776270856),(1194,463926292795170823),(1195,33853243727977340482420752),(1196,127008492937417),(1198,122060220735638),(1199,123709488234653),(1202,6778658893),(1203,4021845122763840700453),(1204,1148550408748531869),(1205,56631425687559),(1206,59380540940324),(1207,463924644064911433),(1208,463924644199129120),(1209,47831507435527),(1210,1085494518219350182),(1211,9408924972660920287408),(1212,59380540940356),(1215,9445881487010645278889),(1217,96114288681857373186736174),(1218,1751951388109856789),(1219,69824156344390),(1220,1040492),(1221,56631627014151),(1222,319781964573900807),(1223,72846340826363998915141768),(1224,43985364631593),(1225,572024229395554336),(1226,6778396717),(1228,572013783632502857),(1229,108312969494662),(1230,53331213451281),(1231,30239321489415),(1235,127008023060630),(1236,140202162593975),(1237,8523595823),(1238,17114734814),(1239,727939574434689301093657149446),(1240,69826370822199),(1242,77378263010813479612579997),(1243,33853944789827131569438764),(1244,33854018585804027250196524),(1245,69521536635570077278847113),(1246,127558852305022),(1247,981902380337037398),(1249,972895730502393991),(1250,8191210155471317213326),(1251,56631157776391),(1252,544756487405653023816368095368),(1253,55529028624425),(1254,17114734799),(1255,1824027674583752780),(1256,1783495277937418316),(1257,140202162454711),(1258,62129185620016),(1260,62128782958640),(1261,53332622778385),(1262,14429913271),(1264,7674750846158937096327),(1265,118761685901513),(1266,1459217411391135748),(1268,17114734807),(1269,66498484090639526938181777),(1270,1153061708514181295),(1272,6493974569610130817159),(1273,436893149622231072),(1274,436892599463739424),(1276,55531914502217),(1278,255033179546539802133392408580),(1279,56631426162767),(1280,11953940563712092479558),(1281,1044962121640239311),(1282,1148538315999994054),(1284,999917327058444442),(1288,572019282331623504),(1289,130299040931908),(1290,508960090515644448),(1292,8486475169636828758150),(1293,387349703685308436),(1294,508963389319012425),(1295,436891499951816712),(1297,557138912068617926376648736870),(1300,28413077566733106960474116),(1301,62129320009796),(1302,62127306473489),(1303,4169428084752600719433),(1304,77380144848953015792959657),(1307,47834259308599),(1308,53329870954518),(1309,9445881516150320775343),(1311,990910678767476869),(1312,436896997912944662),(1313,1148550411231920273),(1314,3800470679781305139209),(1315,55531511652393),(1316,9445881516150522241214),(1317,8892344075504718577824),(1318,1153061708313141438),(1320,3691421725),(1321,14647165178680061501444),(1322,1153054008107352221),(1323,8892375579258210533540),(1328,122060287959175),(1329,72846340682231216505757705),(1330,127008492937351),(1332,122060287959063),(1334,302088200883787143912926838834),(1335,123709488177287),(1336,28715308972093318854197292),(1340,8302025743848468717728),(1342,1153061706366836926),(1343,62871706577752443885592712),(1344,72845344589573134576918664),(1345,9445746396616225054880),(1346,9999671349),(1347,16040058974),(1350,140200014823574),(1351,123315119578146137243762764),(1354,423386197419933718),(1355,53327656263688),(1356,53327790481416),(1357,38386715538020300621275180),(1358,88859848212345678522023942),(1359,549501282114150470),(1360,3579091732649990471703),(1363,69823398966405338145874054),(1364,69822679785517),(1365,50581092057133),(1367,391858251249369095),(1368,508963389520125993),(1370,4685981950963377193006),(1371,53332622835729),(1372,15089900570890291265540),(1373,8523472967),(1374,53329065574417),(1375,8188059739),(1376,3320801288470640820242),(1378,69826371133527),(1380,778331),(1381,140202833797270),(1382,69826572492892),(1385,423386198426525717),(1387,66497967464711872759152785),(1389,454892702778163205),(1390,56627600588807),(1395,56630687899667),(1396,495452590436966473),(1398,47832446959624),(1399,9445818456959444811977),(1402,6308945939),(1403,132506252288157),(1404,463918595878494230),(1406,51682885427238),(1407,140203236507823),(1408,53328260268040),(1411,118757188837477),(1412,77380144799411770892746909),(1414,53332421533776),(1415,62127776063527),(1417,1801492083522560018),(1419,1040455223679312073),(1420,69826371084375),(1423,38386900045993434027507756),(1424,53881573171255),(1425,53332622811168),(1426,30829305680793252013326340),(1428,463924642588180487),(1429,21762140573662811898560516),(1431,508967237542551600),(1432,1008926177124515936),(1434,436896997912944708),(1436,60480052158502),(1437,122060220711095),(1438,572013781216305199),(1441,572024230469533775),(1442,69824827506767),(1443,1783478785128718412),(1444,8117540284314414530693),(1445,47832917008437),(1449,69825498636350),(1451,1824010627858006032),(1452,454892702644117512),(1453,463904850171043881),(1454,4169455102501000265774),(1457,3557064723),(1460,68010268698601747599925408),(1463,8523489359),(1464,463918595744276548),(1465,43985364615209),(1466,8523710556),(1467,38387158331941710465400836),(1468,283753167957860360),(1469,119988027666791615414214677),(1470,7248535643),(1471,255033179546553315131432206357),(1472,1837530776884404256),(1473,224855966539780),(1474,884795),(1476,15101255830),(1477,15101255863),(1478,391858250309730311),(1479,1765480327390117934),(1480,123616428434603792144596998),(1481,1013428676904329349),(1483,101167352086678),(1485,252556090025577527100190015492),(1486,62129655373895),(1488,29140078370836),(1490,490917101146767368),(1491,7305658333200229924999),(1492,42540184482971909164453014456585420950),(1493,140754602909886),(1494,1783487578738401321),(1495,222855504012178968679329153063),(1496,7248511027),(1497,1148541614803255456),(1498,140754602934455),(1499,123314603001751481291939888),(1500,15089675365617135403014),(1501,140203907670199),(1502,391853304319385607),(1507,8523210791),(1508,237713202851774116047855476780),(1509,1148540514217672758),(1510,1842020079102066708),(1511,131952200777756),(1513,8523653165),(1514,141304357847136),(1515,53331481927712),(1516,10805313564),(1517,9408924967159201022109),(1520,981897982156013608),(1521,6494042131851214160008),(1522,9445557217390704722077),(1523,1153061708514443439),(1524,8523620443),(1526,2210953498543565441169770309369862),(1527,6174449700),(1528,69825498636335),(1529,56631627382820),(1531,539804123523457941504101761078),(1534,17593662578695),(1536,105015642783906),(1538,118478530806414892184436742),(1539,140200082071575),(1540,508963388110798895),(1541,10847144917140509089798),(1543,100066363441206),(1544,1008906931979452512),(1545,572024230469156911),(1548,572019282331172911),(1550,722987208043732522256977526788),(1554,47832447057940),(1556,29319956398883712532529156),(1557,572024230469533743),(1558,495452590436704303),(1560,218257957208073),(1561,279805279438555332391464910852),(1562,77077913376015167102664861),(1566,1044962114592628775),(1567,4685981958111746515017),(1569,77077876473537963310186646),(1570,2048746225472978488259036617703428),(1571,463924642386616327),(1572,91812912341014),(1574,62128917282833),(1577,12752216221),(1578,8117540284860613075076),(1579,31133160660864922755940356),(1581,391853303446970388),(1582,1842020077893984265),(1584,29138400387077),(1586,963883583378350223),(1591,7637857358011517993096),(1593,47831507533831),(1595,29140413947945),(1596,4503165404842680964478750352949393),(1597,238718270792957957),(1598,1144014920800567422),(1600,40134926139412),(1601,1002769818758124531896023425045),(1602,8302025743848468381841),(1603,77380144830941916288123055),(1605,727939572700690847966047551493),(1606,8117414157133615865989),(1608,62127776047141),(1610,3959857172),(1611,8523143429417253658646),(1612,574473998380395573308752715798),(1613,8560329651540653170743),(1616,8191345273908451582099),(1617,423386197420032007),(1618,7637744768020833730696),(1620,360328106927726613),(1624,16949421718934404128692279803545534468),(1625,51683154124822),(1626,69825095983126),(1627,571987392802971689),(1630,120960776175637),(1632,3726584616046985289734),(1633,463901001746030614),(1635,463918594066391081),(1637,4132331908230315040784),(1638,53331213467665),(1639,72846082648514208631947304),(1645,85772041625732),(1646,14905541203348301398060),(1647,122406949338767741249798148),(1648,463926293466570784),(1649,990895282651824268),(1652,29139809861637),(1653,508963389520404559),(1657,572019281995980887),(1659,9445881440274957803575),(1660,224853684822022),(1663,14942295096402295488540),(1664,463918595274473513),(1665,9445746397716005126289),(1666,178676478173188),(1669,60480052453383),(1673,118761685434439),(1674,123709958054086),(1675,218256615055366),(1678,495452590638030895),(1680,8191322686632289894408),(1683,123709488226505),(1684,6789194545579203674132),(1688,34156176033039613593534470),(1690,1837521980522872908),(1692,118478493705750165850341382),(1695,77379554345954532427841693),(1696,1044962120633180246),(1697,51133398310982),(1698,4021822604766240948252),(1701,463914747386470468),(1702,463924642991120452),(1703,6715272442052010745876),(1704,495452588758982663),(1707,69826371051599),(1714,40134791921671),(1715,8191322686632289968160),(1716,66799645494767073151221893),(1717,121509860581509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58424382450be5 0x26445b989bf1576 0xde409d84030856 0x1d2c1b587a70bc6) (w 0x13dc09f819117ca 0xac3d286170e6a 0xa2603b89268277 0x1e9a1b5c4430e02)) (q (w 0x12fc0ea8779150e 0x17c40c9851f0ad6 0x22242ec8701093a 0xdac3ea87e90512) (w 0x1e9a0eac71b0c2e 0x12fc2c188d51766 0x64c2b5851f0ef2 0xa242ec87010be2))) (q (q (w 0x10dc38d86170fd2 0x1e9409d81d5096a 0x6d209dc0050056 0x62c196832f0602) (w 0xa6409d87710c2e 0xf9c0ca41d58f4a 0x3fc2f182e50f9a 0xc1448e87e50f4e)) (q (w 0x1dc400282a105ce 0x163c0ca43018276 0xcbe2f182e50f9a 0xcbc3d384e517b5) (w 0x1f9415d80ff164a 0x209c01182a10e6a 0x9243a380eb0faa 0x4ec3b88005036a)))) (q (q (q (w 0xa6430b83010656 0x28ea15dc7a50e96 0xbca197c61709ca 0xba44fe87a10aae) (w 0xaec19787a71552 0x1f5407581b50492 0xcac41387470046 0xa6430b87350602)) (q (w 0x75400282a10f4a 0x62c09d87710e96 0x1fa452a871a83ab 0x185c39a82a1059e) (w 0x7ac09d87710f4a 0x24ec3cf42bb83aa 0x12cc25d83608603 0xdae17487da865f))) (q (q (w 0x27f21bcc0ef18f5 0x3b400243859362 0xf3621283fa8787 0x24921ebc6171235) (w 0x3cc1d443e388fe 0x22fc1e643ed947e 0xd821f8c4811692 0x2bba1f9ca230b62)) (q (w 0x27921fdc4d50c2e 0xab40a685f5035a 0x94433b86990ada 0x1f9415f8413170a) (w 0xa841fd87bd0ada 0xdd423a800501f2 0x1ddc26a87b30902 0x2e221fdcb8b162e))))) (q (q (q (q (w 0x2a14002442581f2 0x112e5c58777022e 0xfce69383fb07e5 0x13436a43fb8896) (w 0xd8c1f880df072a 0x45c1fd815d134e 0x12041f98431067e 0x10c40c58752809b)) (q (w 0x5c43a3877c81bf 0x56c24d800c82bb 0x37c69388f319b6 0x1df449d877482b7) (w 0x10f4463805d0e8e 0x12041ba815b0a36 0x1425f80e71716 0x231c0ae805c82e3))) (q (q (w 0x140ad851b087a 0x5c426f8d15068e 0x1345c5848106ea 0x10f44af404d81ce) (w 0x28fc537815b8daa 0x13602680f30902 0x56c65084d50029 0x65c693845d0682)) (q (w 0x56e24080df009a 0x2e2c36d8a51002d 0x1422e834102bb 0x120406f804d032e) (w 0x38c24d404d82b6 0x13400a84d508ea 0x13624080df1a4e 0x37e30b82991461)))) (q (q (q (w 0x12d425784970029 0x20d449640e3809a 0x16dc006833310e6 0x12d40718d270022) (w 0x136026849d095e 0x11aa071c1851611 0x17ec0adca951932 0xb920b8c1030ece)) (q (w 0x90c0fa41979536 0x2c8c35441f58346 0x90e077811b0c42 0x25fa1f8c1a31749) (w 0x15ea1f9c2990c26 0x96441743fb878e 0x15b4466443184aa 0x17cc55585f50bce))) (q (q (w 0x9c421885be8897 0x11563c4879e88a3 0x1c8c5c281a707f5 0x60c3ea43fb842e) (w 0xcaa230c7710e8e 0x1dc41828461036a 0x1e9414c8613000a 0x20140d48bf288c3)) (q (w 0x11820d4c5250a66 0x2ada230c7a50b46 0x144c2e887010806 0x13ac4df44798ab6) (w 0x1744454849794fa 0x10ec24b449b8c1a 0x82445981b4892f 0xa640bb832d0656)))))) (q (q (q (q (q (w 0x4a447686e4894f 0x25c41bb837b127e 0x14944bc896d004e 0x173c2b587710bee) (w 0x1e944ed8701092e 0x1e7c30684bf0a0e 0x155c3d08497094e 0x1e3c4ed87010936)) (q (w 0xc1430684bf08f2 0xa6423081d50f3a 0x1dc43d2861303d6 0x63411381b486ef) (w 0x1dc4167832d064e 0x3ac24f8242836b 0x1c0455e884b0816 0x1414002874b036a))) (q (q (w 0x184c30684bf0a0e 0x6d63b8874b133e 0xc140da817700c5 0x184c52640638c26) (w 0x18e18280630f3a 0x1cd41ea80370f41 0xde031874b0ee2 0x166c3d089170f3d)) (q (w 0xddc3a580370b06 0x1c6a01bc7a50ee2 0x18e39a88c50962 0x18c258894b0e35) (w 0x1c6a0dac613000a 0x18c03a892711de 0xa4c14e80050e02 0x1e7417f8735036a)))) (q (q (q (w 0x1e9430989ed0e96 0x6d601b82ff0276 0xfcc002894d00c5 0xdc09d879d036a) (w 0x55c38740378f4a 0xabc0d181a50bba 0x9c460440638566 0x1c6c25488888277)) (q (w 0xb6421f41578f3a 0x6d626489d109f6 0x2bf41d687fd16ed 0x3bc113c4c70206) (w 0x141c3d68b46864f 0x2f346398cf886ef 0x22b4232437b9702 0xf56262858706a6))) (q (q (w 0xfce37b82890009 0xc3e196830f0655 0x23542c1813d07e5 0x4f610c874d0042) (w 0x1d2210cc6170a1d 0x34a21fc711027a 0x34e09287cf02ee 0xe041be807703a1)) (q (w 0x34c073845d066a 0x22fc3ab8347130e 0x13dc24382df09aa 0x227c2d8804d0e92) (w 0x10e20e8c47d1176 0x137c16fc43708fa 0x22ec44f81d117c2 0x227a0e8c0f908fa))))) (q (q (q (q (w 0x1343e780d307ae 0x257c38840d388fa 0x3e4069842b0786 0x227c16f8be081a7) (w 0x1cf2069c4df01a6 0x74406983b109aa 0x137c479804d08fa 0x1402f829e81a7)) (q (w 0x1d1426f847d14c2 0x2c1c3a7405f9716 0x34c3aa847d00be 0x8430b80b680bf) (w 0x138c6428521093a 0x1d2205bc42d0312 0x2922069c23507e6 0x34c38841898c22))) (q (q (w 0x228409341d1816e 0x1d544328237145a 0x6443a48a830c2e 0x17c3a584f7046a) (w 0x74425b80b70dee 0x140a28256816f 0x1d5444f80a501ce 0x1d3a052c219016e)) (q (w 0x40c17640b78aee 0x2a3c227868f08ce 0x32cc55a4145903e 0x8446a8145046e) (w 0x292a0e8c34d0692 0x2ad406987550886 0x74425f8ac9048a 0x17cc1e3818b093a)))) (q (q (q (w 0x13dc01089890bc6 0x29424187490692 0x120e8c05f0e96 0x13dc56482450fd2) (w 0x842f185f3078e 0x1ba464182ae8433 0x8427b85a5000a 0xf1c169821901ba)) (q (w 0x844c485e30be6 0x17c3a5834d0692 0x37605284830e92 0x1d5430b844305b5) (w 0x2b2412280d301ca 0x3740e889ab097e 0x17cc1e3818b0692 0x1d2401089890bc6))) (q (q (w 0x17c3a580a50906 0x110c06940dd89ee 0x12fc266851f048a 0x185c24e802109ee) (w 0xbb434286c081a7 0x11ac09e8103095a 0xf1c0c580d31356 0x3746a184f71312)) (q (w 0x178c2f984830e92 0x17c3a580a50042 0xf6466785ce83a3 0x1d14122829302d6) (w 0x10fc09e82d10b06 0x74446a86b308d6 0x3943aa861701a6 0x15ac39480dd1a86))))))) (q (q (q (q (q (q (w 0x178c2f983c70316 0x120c3a480211312 0x13dc02f874b014a 0x2b24069821c814b) (w 0xf1c0c580a50f9a 0x842f189890be6 0x1202fc05f0e96 0x2bf401382ed0e46)) (q (w 0x30c43438c0b0f1a 0x1aa433a8a290cce 0x2bd45f888bd093e 0x131c2f186630f9a) (w 0x8d43a4805f0e9a 0x2945f4881e814b 0x8d43a4834d069e 0x178c3318bf1158a))) (q (q (w 0x17c3a68abb098e 0x34e12182ae814b 0x1d2406984051541 0x113c0808235000a) (w 0x294416846b0bbe 0x17c3a684c715ea 0x10ec0a340a58042 0x25c55340d38976)) (q (w 0x5cc0ac80570036 0x60c23d884901ce 0x235408a84bf01b2 0xb9c54d82590e8a) (w 0x127c252849d0e92 0x15e3948249118a 0x6d43a280511675 0x19e402b87cd097e)))) (q (q (q (w 0x178c4c984a5074a 0x26242f980b7093e 0x205c38880a50e96 0x17c3a685e3046a) (w 0x130c10340578042 0x36621885fe816f 0x100206ec4e901e1 0x2f84057842f00a2)) (q (w 0x1d2c06e805f0e9a 0xb3c63c4051814a 0x14409b8a0901cb 0x1d54069829d01ba) (w 0x160c173825907de 0x127c27d88d50f9a 0x5f437b89890be6 0x1d2c394805702ee))) (q (q (w 0x205c38885e3014a 0x14602f874d0042 0x60c5048ad701c9 0x2f8414a874480af) (w 0x15c096813703da 0x17c3a680d301ba 0x8d43a480a50e96 0x60c39482d10526)) (q (w 0x1c444ed86f7050e 0x8411a8749102e 0x6ba02bc05f0e9a 0x2744248865d12ce) (w 0x129407780570992 0x1c8c2f982af093a 0x14410b8b850546 0x178c052805f0e9a))))) (q (q (q (q (w 0x27aa010c0050042 0x12fc69040518976 0x17a41ab405793b6 0x29602581cc80bf) (w 0x1e5a069c4431a05 0x3762c2828b161e 0x3964a3824b0f2d 0x3c641780470fc9)) (q (w 0x1aa2096c5d91555 0xbac06c41378b86 0x163c26683e481b3 0x2084594413d96de) (w 0xa8c15281a500c6 0x18e15782b30bba 0x51e1758aa919b9 0x5ae2e785830bfd))) (q (q (w 0x820dac4270729 0x218c1e741d1842a 0x240c2b687a8842b 0x844010421984f6) (w 0x6de30981b68423 0x152c1a381bb10f1 0xe7210ec1030a92 0xf9c4dc4235834e)) (q (w 0x92e2b88a10846f 0x1efa143c4831725 0xa563e287b91456 0xa7e3d8804d0f35) (w 0x1b3c168c9cb0009 0x185c1fa42d38042 0x1341a2847d0daa 0x185c0c58ba885b7)))) (q (q (q (w 0x1d9c0ad82e7097e 0xc2408c873b0aae 0x1b6c11286d50206 0xeac36d82d30dae) (w 0xb6c19f86d107a2 0x26bc002415b8662 0x34041a48a8f0cda 0x2ef415a807b109a)) (q (w 0x28c0ad82290042 0x1b4436783bb066a 0x1b5416d86d7067e 0x56c397874082b7) (w 0x56e19883d10792 0x8401582d10db5 0xd142c0837501be 0x87c05186d50d9e))) (q (q (w 0x1206fc15b0662 0x298c1c0415b9062 0xd1c378884d0042 0xcd436a854f133a) (w 0x1bb4198819f1336 0x1bf4002421f81be 0x87c2ab80210453 0xcd436a808d0da2)) (q (w 0x2862046c3310d9e 0x39c22c8d2901f2 0x59c0b1847a843f 0x824064821f02a2) (w 0x12c400b8547031a 0x37c3768331000a 0xe9c1b883d307a2 0x81a064c6d50536)))))) (q (q (q (q (q (w 0x8c31541639592 0x4a409583a501f6 0x239c06440b7816e 0x1b444ce86f1068a) (w 0x8406f86ed066a 0xe9c378829b0b5e 0x1b441a288e7133a 0x8419882250daa)) (q (w 0x37c37689790ad6 0x32636786e7066a 0x184c1ec80b70da5 0x1bc42e985af02fa) (w 0x184045838b0286 0xa6436d820f0542 0x67c4cd800514ae 0x37c37686e7044a))) (q (q (w 0x32419886d50ab6 0x25e4010856b0aea 0x1b9c2928bf302b6 0x1b5c3678335011a) (w 0x1b3c19a8228811b 0x1b4c64d86da8193 0x1cec2a885570e62 0x3340308381069a)) (q (w 0xa64198819f030e 0x239c36a80c90042 0x1b444ce86f107a6 0xdbc06f86ed066a) (w 0x23422f8345074e 0x40c54c86f0819b 0x83c36d80610116 0xa64066855b020a)))) (q (q (q (w 0xcc40cf899b0daa 0x1bb404680c90042 0x156c010408d81be 0x33621e83cc8193) (w 0x172206fc11506c9 0x184401a4105830e 0x56e07a82b6806b 0x34720b3c48311a5)) (q (w 0x60412e42078b22 0x87e04a8d688413 0x52a0b6c18302d9 0x93c072414b8552) (w 0x8962c683ee81cb 0x18ea114c1871391 0x61c13b425d860e 0x4f61a9813c84ef))) (q (q (w 0xbca017c181005d 0xa3401042b7863e 0xa3e1478020851b 0x820d8c1b10041) (w 0xa5c01042838506 0xa6614c8020852f 0x82168c5570041 0xb3401042d38ab2)) (q (w 0xa6e14d8020859b 0x82142c2850041 0x214010408b8116 0x1fe03f8020810b) (w 0x82041c0830041 0x75c01041d383a6 0x7760ee802083af 0x820edc1db0041))))) (q (q (q (q (w 0x80401040898112 0x81610280208403 0x820ecc1d90041 0x82c010420d841a) (w 0x84e10980208417 0x1592010c20f0041 0x7ac047420f83d6 0x7ae0f582ce811f)) (q (w 0xe4a167c3f11311 0x84a16dc481019a 0x210c23b42df8532 0x22c4c742f38666) (w 0x18417943078192 0x1bc40be847f0732 0x32416d8b31060e 0xccc36a808d0da2))) (q (q (w 0xb6e1d783b50752 0x25dc2e98a130dcd 0x201a179c6d50c26 0x10c461643078b22) (w 0xcc616a86ce8613 0x166c4de83330a91 0x1f02199c6d30daa 0x22045ac8723008e)) (q (w 0xd1603d81a702ea 0x320443d80eb0d9e 0x11fc198436599d2 0x24fa198c3650da2) (w 0x1a7437180b706ae 0x14643d689710352 0x4ac09486f101fe 0x18404585250db6)))) (q (q (q (w 0x83401086e7059a 0x6740cf8d410d9e 0x28c36882db0192 0x1b54198829908be) (w 0x76c16682c2816f 0x1b9c0cfc2fd033b 0x18ac476898b0db6 0x6a607c83a50d52)) (q (w 0x6a420289f30705 0x4a450f80eb02c6 0x6b405b83310256 0xdbe4d686d286cb) (w 0x101428384bf0992 0x3ac61881630d52 0x95a1bec0b70daa 0xe2e05b89f50a5e))) (q (q (w 0x6a21cac2d10665 0xe2c1578163054a 0x6b4198837d024a 0x27441b7436586ca) (w 0xacc0758d211862 0xd9436a8507097e 0x4a21b7c0b717ae 0x3bc0758c310352)) (q (w 0xcc424f82b30d52 0xdbc2028bd706ca 0x2f5c1b28bef016e 0x332a05bc6cf016e) (w 0x7ee0fd81f7132a 0x1c8c0fd81210565 0x2dc0be80a3034e 0xb344ee43318d9e)))))))) (q (q (q (q (q (q (q (w 0xdbe40286db06cb 0xdf619281d31189 0x45417e820b102a 0x1846a782b5059a) (w 0xa740bb84b1002e 0x68436a817d0de2 0xdbe05b833106de 0xbf440a837d0585)) (q (w 0x1d1c36d82cd06fb 0x5c1b7812701f2 0x1bc414e81770962 0xcc436a80b702fa) (w 0xb3408a837c86df 0x13ec46a437d856a 0x152c41a838b8b06 0xcce36a82d10666))) (q (q (w 0x1c2f9848b0d5d 0xcec0e585e71642 0x6ac19986e70a4a 0x3ac077845f104e) (w 0xdf436d88770376 0x1b540be86f1053a 0x46c258801702ee 0x1b3c19880b706de)) (q (w 0x2de1ca86d4800f 0x576003815d0dd9 0x185c0ae84df08dd 0x1b5400386ed08fa) (w 0x178c37585a4800f 0x1b4c5c1834d0692 0x231c09387ff0706 0x39c20180770d9e)))) (q (q (q (w 0x117429186d10de2 0x12dc0c88af7112a 0x1c36b808d0146 0x1b4a0aec6d50c2e) (w 0x117424e883509ca 0x23425f815d01ee 0x1b4c5da8d4e82bb 0x1174076849d106a)) (q (w 0x57423780f7002e 0x3de04686d50c2e 0x57614c82cd0659 0xacc36d81a705fa) (w 0x1b6a198c6d50e8e 0x1b5c17382fd1696 0xcc43674333800e 0xdbe0c586d50c2e))) (q (q (w 0x12fc4c4894911a9 0xa7452180d30da6 0xe5636a86170886 0xe761368b590531) (w 0x12fc46a8583061d 0x185c397851f0da6 0x165458c430f8daa 0x231c12486e30da6)) (q (w 0xd3c4628c450a32 0xe0c1dc834d0692 0xc3c201842b086e 0x28403b839d0656) (w 0x1b3c19983950de2 0x1c36b86d10146 0x185c07380eb01de 0x3b400b81910daa))))) (q (q (q (q (w 0x28e07b848306de 0x127425b87d1002d 0x32c443b40a38146 0x3de0818b4b0676) (w 0xa6419682cd0db6 0x179c11986cf148e 0x2fbc2f985f50bae 0xccc44480ef01d6)) (q (w 0x12c400b86d50306 0x28c37680070dae 0x25a41dc88c4861f 0x172c21985a310c2) (w 0x184c064881305e6 0x492179c6d50532 0x28a40d480e709f6 0x1b442428b3508ba))) (q (q (w 0x14ac29780bb05e6 0x5c046856b0bda 0x127400386d70962 0x184c18784a5093e) (w 0x69c05186ed0daa 0x3ac07b41a9835a 0x17c419886db0bae 0x6a45c2832d059a)) (q (w 0x6ac0d381ad0532 0xccc25880170306 0x1c36b86d50c26 0x3de36780a30dda) (w 0x2342428cbd0661 0x12c400b8183000e 0x1b6a0d4c0a30dda 0xa6419682cd104e)))) (q (q (q (w 0xbce0c186d50c26 0xab466085df1719 0x6a41ba82f30663 0x129419980f70d9e) (w 0x1b54309830f093a 0x1c36b84b1002e 0x201200bc0a30dda 0x19bc34382ed16f6)) (q (w 0x337c34640f78ce6 0x12e417680ef0bbe 0x2fc407b8aa9018a 0x178c26387cd15ea) (w 0x1b5c39180170da6 0x3de05186ed000e 0x19bc08087e30971 0x89c17686870a32))) (q (q (w 0x1f345f885e301de 0x31405441a9898e 0x3dc0d4880505e7 0x131c3e68bf10e46) (w 0x28c37680170da6 0x1f8a07bc0070dae 0x6a6157870f0202 0x3242e6838f03a1)) (q (w 0x6a4073845d090a 0x20d44c4849d0ad6 0x6b411386db059a 0x1b5414c86cf0356) (w 0x2b142c18bf1011a 0x1b5c00b86d3098e 0x68405186ed000e 0x1c0d386ce800f)))))) (q (q (q (q (q (w 0x5e002800781ee 0x24fc2278ab90dd5 0x236573834d0f86 0x28e38f814f0e09) (w 0x2c9207bc65102fd 0x53e025834d0062 0x3bc093801d0561 0x8143c180168353)) (q (w 0xb3416f41d1805a 0xb140d88c00840b 0x191a0d8c2cd0422 0x129426484f90516) (w 0xb3447842df8bc6 0xe1c070430f83b6 0x1a6c2038a008667 0x1a4618862b0d52))) (q (q (w 0xccc00b436f80e6 0x14ec43b438f9122 0xe562ed8103146e 0x4077871705f5) (w 0x325c07c82c8873b 0x8c0d742c983b6 0x19bc1518723055e 0x11c5cd43a78cb6)) (q (w 0x1ffc09382a50c5a 0x5d403d81a702be 0x10c024812682bf 0xeae6b58a3e8753) (w 0xeac50284b30271 0x39c583413987c6 0x26a43b943af8e8e 0x1e4438e80ed0e8e)))) (q (q (q (w 0xa340d881b8876b 0xb4c0ed82130422 0x6e616a87a88363 0x9c40ff82551065) (w 0x9c012880483ff 0xee63378b8e804b 0xeee2b68413170a 0xf8423343c38f52)) (q (w 0x2ee41d243cd88d2 0xf3e5ae85710e46 0xf4600f81e70b71 0x27c21e9ca9f1791) (w 0xa3c04b83d780fe 0xa3e5738c30812f 0x1fb446a882514e1 0x178c29288cb0bfe))) (q (q (w 0x15dc0d5853287c3 0xfbe26389c687cb 0x1c321f9c1d30589 0x8321fac7270512) (w 0xf6c04644018342 0x29144fc89010706 0x1c82213c525069a 0x6444da442d94a2)) (q (w 0x4400680168867 0x46215800d802a 0x4c005800f000d 0x14d446d800c802b) (w 0x11f40c5843991b2 0x10e623e8438887f 0x177c22783791451 0x138c00644598f92))))) (q (q (q (q (w 0x98c13544618a6a 0x54219859f03c2 0x3124010401585fa 0x147425780cc8043) (w 0x32131c4830a42 0x59c13184e109ae 0x7f4230852082cf 0x13c41888c4283fb)) (q (w 0x11a62788bb488c3 0x9061ff82410019 0xd8223cc48b0919 0x38406580990156) (w 0x6245d5800c8157 0x2bc00640e18c22 0x2c00780168313 0x9540e6400b8026))) (q (q (w 0x4e0e587d6801f 0x23e203cc2cd00f1 0x97c3c6406f80de 0x58406141cd804a) (w 0x105c1ea8b710706 0x108c09240c3869a 0x108e2ba85f484bf 0x492058c0b104d5)) (q (w 0x317409543898712 0xa0c69f4481824a 0x27f2246c191065a 0x15b41dd8b85123a) (w 0x76c2a544918542 0x73420b8c32892f 0x20c04480b68937 0x1fc0898ba6816f)))) (q (q (q (w 0x9f2253c36d03ba 0x275420985b9049e 0x1a041ad833d0ada 0x1aa435386970d3e) (w 0x2d1c50a424f882e 0xa1413544a997ae 0x16a40eb8313015a 0x1ae1a8806a8627)) (q (w 0x330a230c11508c1 0xa0416544af94d2 0x7be0f788048503 0x26442df820f1879) (w 0x9ee13d841b1156 0x7fc2b68b9d06e5 0x2ebc260883c83ff 0x186a165c417161e))) (q (q (w 0x1a4c3128527013e 0x7dc13881a5067a 0x1ec16581751156 0xd3c1a68417003e) (w 0x2e142de83d0813f 0x7c41a6809f0ae2 0x105c03d885316e6 0xb2e1508c76813f)) (q (w 0xcc219cc3390ce5 0x7c422c4331834e 0x3e422d43d180f6 0x1b5222dc60b08ea) (w 0xdba23ac07f010a 0x4cc00344d58ada 0x26403f808502a2 0x1e14d8a810976))))))) (q (q (q (q (q (q (w 0x1f9203fc09907ad 0x25465242238446 0xa0c18285aa87af 0x13660c6889689af) (w 0x16c00d83050c45 0x12c438a44e186e2 0x333437944e38ee6 0x61c2718a510e3a)) (q (w 0x16c270830502e6 0x16e1a3801b06e2 0x82423a8bf704ed 0x1bec086811310c2) (w 0xcbc07c8773018e 0x100441344e18016 0x5642ae8267063e 0x1b541b080f5013a))) (q (q (w 0x434089818310c2 0xcbc27088770376 0x135c02d847b01f2 0x10061dd871e84cf) (w 0x10b43f288770392 0x3e413384e314a2 0x16e2fb805b08f6 0x79600d81e506e1)) (q (w 0x21dc12883bb0f25 0x11ec133c0f90fca 0x1c64182818303ca 0x16c3c8876f0962) (w 0x9dc646405b8bee 0x1b54385809d010a 0x11ec07c8113018e 0x218414881e506c2)))) (q (q (q (w 0x1c9419783050306 0x16c3d787990962 0x11d41eb405b8016 0x31c37d8113852e) (w 0xa441ff86d501f2 0x138c17784570306 0x111a1b8c5f70ee6 0x105c07c847b068e)) (q (w 0x93c0e5862a87af 0x112c252849f074a 0x13b43a3882701d6 0xa8406387e510ee) (w 0x117c1eb81cd082e 0x9441e1444787b2 0xffc07c87e510ee 0x2944182844717b2))) (q (q (w 0xf0e02d85f706e2 0x3e406381130e15 0xc1422b83ff0daa 0x12c439281830522) (w 0x44e02d83c30f5e 0x60c182826707fd 0x1e443b784b10e32 0x17dc02d81130f32)) (q (w 0x182c22d82ee80b7 0x17dc02d847d0c2a 0xb3408a82c680b7 0x16c133c2ff0227) (w 0x354200405b800a 0x28e427187e5126e 0xdd4026805d0bee 0x11c420a83b5068e))))) (q (q (q (q (w 0x1344ae80f908fe 0x16c4d4805b06ea 0x3c424d405b800a 0x822163c91d105e) (w 0x1dc37d8313118a 0x11ec1a3836d0706 0xdc427184e1065e 0x25643bd876f082e)) (q (w 0xe0a1b6c00b00b6 0x2e7433e8a150282 0x10c40f3866f07ce 0x15b44ea8b850b72) (w 0x3e41114141882e 0x79e2d3836908f6 0x19f407f80c704f9 0x16fc12683a70462))) (q (q (w 0x183c2b9856d0b06 0xb9c20b82a104d2 0x16c29c8223858e 0x9a657f88c4849b) (w 0xd8407a809d02b2 0xcbc4308361802e 0x29940c183698522 0x2564258824d0e32)) (q (w 0x936005805b03ce 0xd86430829106c1 0x29945e783690e49 0xdb40f3824d0962) (w 0xd82126c00b00b6 0x1c741978bd914ca 0x2c02d81e714a2 0x1352126c24d0ee6)))) (q (q (q (w 0x95c15283bf0946 0x3b43f481271112 0x1dbc30a846f0e2a 0x2b2c07c89590ef6) (w 0x16c23e8d15068e 0x1542244361849a 0x117428d83c911ce 0x11f445d8959096e)) (q (w 0x1c7a02ac05b049a 0x15202dc725075e 0x1d1c073805b030a 0xd84126847d14a2) (w 0x16e30a860a80ab 0x152126cc310701 0x8fa02ac00504ce 0xeac09c83e91016))) (q (q (w 0x4e600583e308fe 0x21da02ac9e900a9 0x26dc5c2423f91da 0x2ac43ba4267842e) (w 0x188a1b0c77b0eee 0xb9c23d87190036 0x330c5ad80f907ae 0x1eca1b4c4b100aa)) (q (w 0xda602a83691396 0x27f436e83fb1285 0x7e407d88ed10b2 0x1e640e28cc300f6) (w 0xb2c1bc83690f7a 0x71602a83610542 0x63423d83ff03c9 0x1c0c07c82e70e3a)))))) (q (q (q (q (q (w 0x8646618b5b14a2 0x1ebc3c887730f56 0x10b20c6c055038a 0x11c409c84e3095e) (w 0x4e602a818d08fe 0x3d404a8269005d 0xa440be86d50df6 0x105c1778d6714ca)) (q (w 0x17dc3bd876f09c6 0x4e44ac805503d6 0x9a4104402f8016 0xcbc0c6c00b14ca) (w 0x1a4c18a833c838b 0xee40e1861b0bce 0x49c3f2887701d6 0xd1c4e5847b01f2))) (q (q (w 0x114403d885316e6 0xb2c2fb8417039a 0x27543c941e580aa 0xcbc0c682151216) (w 0x79c0f284b10e32 0x4e402a8959005e 0xbe02a802f0942 0x79c52881c50e39)) (q (w 0x1e443b9827b0e06 0x4e44ac802f0f5e 0xd1c59d402f80aa 0x60c230413990a6) (w 0x338a0c6c1390e32 0x1b5418f84bb013a 0x60c448824105ba 0x11a408a8a6513a6)))) (q (q (q (w 0x12c40c681390e32 0x27602a802f05fe 0x85416e831f00a1 0x11844c88a6513a6) (w 0x2cec5e78241068e 0x1c9417f8469022a 0x15404e87990962 0x27601789a9005e)) (q (w 0x1ebc3d58ab10f51 0xa0204ec09d00aa 0x45404e802f05fe 0xbe00289e9005e) (w 0x1dd204ec4ed0771 0x9e4392413985aa 0x117429084b70c22 0x5dc07380ed0806))) (q (q (w 0xcd409481271322 0x11f402a884d00f6 0x34541a38acb01f2 0x11ba02ac005005e) (w 0xa843f487190c2a 0x13402a876f000a 0xbc5c5802f08fa 0xfb466d402f89e2)) (q (w 0x16404483cb18aa 0xd8c4d383990726 0x156005833f08fe 0x60454081890195) (w 0x164217800c80b3 0xb1a02cc29b1502 0x6264d882e90b0a 0x1c242c7834b11a1))))) (q (q (q (q (w 0x16341388b2e831b 0x1a6419e85c2838b 0x1e1436f81a5136e 0xa8c5c283fb0e46) (w 0x127c25285e3042e 0x7d40dd853683cb 0x7d64b5810883cf 0x3202cc18100b1)) (q (w 0x61401a861101c6 0x8561428be2806b 0x8ba10cc2730b7d 0xcf2120c34b06a2) (w 0xaa40b74269804e 0x60c08681331106 0x222c3f542798016 0x60c52a82b70656))) (q (q (w 0x21413b42818016 0x2c0c18c8d012a 0x220c0a58150810b 0x2c0c180f30266) (w 0x52e0c1837c81e7 0x60c21d80990665 0x1c8c0fd41518016 0x9a407782b084ef)) (q (w 0x228c2384291867a 0x146c02680f50012 0x76c4dd429b88fa 0x2c03c42a98f06) (w 0xb2e30b843e80f3 0xc7e00582cd106d 0xb12199c1910871 0x2c16681db1802)))) (q (q (q (w 0x233c1468c00867f 0x185c21c43618016 0x4541468b9686c7 0x5a0a5c2cd0296) (w 0x217c0e8436981e6 0x12cc00641d1841a 0xd740da436d8976 0xeac04483410762)) (q (w 0x2bc1978386836b 0x30600582f70182 0x270c4f183ab002d 0xaa217bc47f1122) (w 0x43e23e8475021e 0x8b200dc01b1675 0x2c3f5422d8016 0xd0600588408553))) (q (q (w 0x229a1aec00b1189 0x2c22643718016 0xa4e005829286fb 0x30d21c3c00b11c5) (w 0x2c43843938016 0xbe600582f88733 0x2952114c00b0451 0x2c0a443ab8016)) (q (w 0x5b6005816c8293 0x26a15bc00b056d 0x2c246409b8016 0xec60058432875f) (w 0xb6a0d8c00b0361 0x2c1c742db8016 0x185c0c9838c8017 0xc2e185800c8327))))))))) (q (q (q (q (q (q (q (q (w 0x352a00dc01b02e5 0xaa41944173880a 0xa361a08183051a 0xaa617e81150035) (w 0x3960e080e503f1 0x7063d58b8b0eed 0xeba194cb8b0ef5 0x191a1b0c19106c2)) (q (w 0x1024125438d878a 0x189a1c7c4c3139e 0x9a412643af95ba 0x1a5c3f48503054a) (w 0x1cfa134c4ab0d52 0xefe0ed83b5859a 0xf0e076807b024d 0xf0c5c181a50a05))) (q (q (w 0xf0e25184ab074a 0x2a1e2cc830d79 0x162c6ab400b8132 0x1d1c64a82ec8133) (w 0x26ac3e68a2901de 0x49a176c6a50d16 0x26ac05443c988c6 0xd0a1e5c4cb0f9a)) (q (w 0xe940758cf91862 0x13ec5208b47184a 0xe921a1c103082e 0x1d1c0838cf91482) (w 0x169c30743d78206 0x10c09443e3865e 0xb3405b81b08087 0x18540c58166816f)))) (q (q (q (w 0x336066819887d3 0xa020ccc0bb13f9 0xc92140c2d10532 0x2c02192c18306ba) (w 0xd721f6c07b01da 0x972186c32b061a 0xa7414981350472 0x7f209ac18305fa)) (q (w 0x7f630b843d0906 0xd7211cc17d17f9 0x97622082a71166 0xa4e30b8c870761) (w 0xa9e16681db0419 0xd625b88610069 0x184418880e301c1 0x38e036862681c3))) (q (q (w 0xc4640e83f918c9 0xd04146828306b9 0x59e30a81668507 0x9aa070c4e501c1) (w 0xa1410a80ab04ea 0x60417c89c5045a 0x25e0c08097014e 0xb820c0c4290019)) (q (w 0x766448801703b2 0xa5c0428475043d 0x6a41918c56842b 0x2bd41508103075a) (w 0x2140ec421f898e 0x224410a81d8845b 0x2240418016842b 0x20fc12087168107))))) (q (q (q (q (w 0x105c09d85e30986 0x2bd462b427586a2 0x150a142c4a509f6 0xbac466425584aa) (w 0x1ea40c482c71552 0xabc01187b70f72 0x4da0c4c2a1104e 0x127c4b3852f0d5a)) (q (w 0x20d44c485e3094a 0x1f1209bc8270542 0x6ac09b81418282 0xa8415780eb104e) (w 0xa341138140851b 0x6ac15082af0046 0x1ec20a0c8270312 0x6240a087af1276))) (q (q (w 0x62619387468283 0x89e339856f047d 0x23b4325423f87ee 0xb5c26187e50262) (w 0x8c2f586b305d2 0xabc07580ed104e 0x2aa44fe41318542 0xabc01180eb0262)) (q (w 0xa36150825b104e 0x4a16bc987139d 0x34c424f824101fe 0x27f45c289430ae2) (w 0xa8415780eb039a 0x10c442c8b2e8027 0x209c648801285c3 0xa343e282e1082e)))) (q (q (q (w 0x27f411988ea8027 0x209c157802301d6 0xa4451642338542 0x26240bf85c70ada) (w 0x1a5c12f8a510bc6 0x26c433b86550ce6 0x345c150825b0b0a 0x3544150825b0ce6)) (q (w 0x8ca148c5851362 0x1ec42c2825b1362 0x50415080130f5e 0x5061c783b28027) (w 0x49c1c183a90211 0xa944338c31098e 0x8ce3218417055e 0x1e340be827d176d))) (q (q (w 0x8cc0758c31143e 0x19ec40786030d4e 0x19dc33c86250152 0x9f42e042338ce6) (w 0xd6c322852f018e 0x187c34e867d082e 0x3ac15680230462 0x2c3422942f9855e)) (q (w 0x6bc32c85270bc2 0x9f45868682864f 0x14bc29685c10bc2 0xe0c02480c7066e) (w 0xc9c17c80690f1a 0xab4157802301d6 0x105c11985eb0546 0x162c26485fc85f3)))))) (q (q (q (q (q (w 0x20f425282ec86b7 0xd6c17c84c7117a 0xbe620b82330bd6 0x18ac11889150749) (w 0xabc07582ad0046 0xbe42f1828a8047 0x176441f42f9882e 0x105c17c8c91055a)) (q (w 0x1864141872485f3 0x67a1c7c2cd102e 0xe3c3bd419f822a 0xbe600982f9071f) (w 0x12c430c82830e4d 0x4c1d6c77d059a 0x1a41c142f985f2 0x130c01143f986a2))) (q (q (w 0x17ac15188b50e12 0x16141db80dd0466 0x8e1c7841707f2 0xeb2119c14b0e4d) (w 0x4e00982f90046 0x1ec4011c93b0f51 0x4e00982f98f5e 0x7141c7c13109b5)) (q (w 0x9ec37d43ad8026 0x1ddc30c84e3070e 0x4c1ba81eb075a 0x454060830c84f7) (w 0x1112186c2fd02ee 0x2a40ff8387873a 0x1e3441487cd093e 0xc5420b801f038a)))) (q (q (q (w 0x214c55d85e300f6 0x7fc1c38646873b 0xc5455d839d0986 0x9ec15a85e3003e) (w 0x1ec3c6841710a6 0x1ee20e2c013038a 0x1c9c1a0826d16b2 0x1df40f58a510c32)) (q (w 0x7fe0e2801300f6 0x141c4ed830d0e19 0xd1c20b8b3b097e 0x1e9a13dc01310a6) (w 0x1864393827b013e 0x1efc0ff82b50962 0xe3a0e2c013038a 0x9ee3bd81ff996e))) (q (q (w 0x21ec07583450f6d 0x9aa186cce91902 0x20d405681e10716 0x2b617e832b06ba) (w 0x6943d284c70ed9 0x30446f80f9022a 0x5f438580ad04da 0x1c945e7827b061a)) (q (w 0x1ef43e288170c32 0x9d2056c013038a 0x105c42983b30496 0x4c0568ab10f72) (w 0x20d40f280a8838b 0x12fc46a87cd0b22 0x14e408a81e70036 0x6e3bd82fd06ea))))) (q (q (q (q (w 0x23dc263898708b1 0xfb45e7801b0f4a 0x7143e2818d05ea 0x4e0098375015a) (w 0x4a407583450f51 0x304a00dcce91902 0xbe2056c27116f2 0x88c3b840138026)) (q (w 0x63650a84bf005e 0x127c50a8bd70685 0x118c66641c59076 0x77404b40c7818e) (w 0x25e441820908ea 0x31c37d831306ba 0x138c3bb818310c2 0x4c1ba818d038a))) (q (q (w 0x20ec24e8a15097e 0x71625f8222831b 0x11d405383d909b1 0x127c4418209049e) (w 0x714414849d094a 0x734189829706ba 0x1e843b8871b0e02 0x5dc2588375005e)) (q (w 0x2aac04e40a782fa 0x105c15082c70206 0x218404b409d9286 0xc4c1ae83e3012f) (w 0x138c3bb86fb060a 0x17dc25f84fb013a 0x29c0be817706ea 0xf5a04ec013031a)))) (q (q (q (w 0x716414849f094a 0x25c104807f1795 0x1bec14b831306ba 0x12740e284e30eee) (w 0xdd4053809d1052 0x6340be81770026 0x56c06f8a8c80ff 0x22740ed886107b2)) (q (w 0xbc2fb87a10e36 0x1c1c166822c812f 0x25c063830f0e42 0xdd4009802f090a) (w 0x28545eb807f0962 0x25e41d849f093a 0x1c1c04ec2cd0429 0x4c18780a78e42))) (q (q (w 0x25c0be807f0962 0x35942d6846c80ff 0x944592814f020e 0x2d2c15f80ef01d6) (w 0x25e15087470206 0x25c3bd830f0025 0xbc03f87bd0f4a 0x2144197407f8026)) (q (w 0x32541308942818f 0x105c22884da81bf 0x41c04f8770820f 0xad404f879e831b) (w 0xcd416a80df031a 0xbc24285f70f1a 0x1fc1ba807b0026 0x9bc0758c28813f))))))) (q (q (q (q (q (q (w 0x33a46408bd718e6 0x250c1e38266831b 0x40c0de8323170a 0x71603d81f11396) (w 0xe941a781a51721 0x129424f83831452 0x1ec0f884fb09fe 0x31c22e41a5831a)) (q (w 0xcd4231812701ce 0x12fc27e8b730706 0x23c06540c780f6 0x2bc088816d0052) (w 0xa618284f301a2 0xdb40ad800b0019 0x31c28084030052 0x1c2c0e2877b034a))) (q (q (w 0x21840c6817702fa 0x27c3de87a50e4a 0xbc242807f07da 0x8c2005c3750026) (w 0x28741db87ed0bba 0x127c44e834b0b0e 0xfe45eb8a151076 0xee41fe4029882e)) (q (w 0xa844a18aab0ce6 0x3244248823080ff 0xa8417081cd104e 0x5f4380809d0ee2) (w 0x1c6c20b83f90052 0x16b2014c4b10f4a 0xa3c06184a9023e 0x105c51783830982)))) (q (q (q (w 0x13142cb408f869a 0xe5419188af104a 0x1dec0818b4b092a 0x23c392870b013a) (w 0xa41a68ae7199a 0x4c01785f70962 0x42401840298016 0x134c414408f8006)) (q (w 0x23c19e83a1094a 0x19e432086cb0d36 0xcd406f81070cde 0x1ac3c6813b0696) (w 0x105c429801f05aa 0xf4200fc07b0f4a 0x6344c8840d09fa 0x2c014801f069a))) (q (q (w 0x4c01784850bee 0x146469c400b86ea 0xa843a3810307ee 0xa61878772803f) (w 0x1eac017879d003e 0x103c22784d080d7 0xe0c51b846b080e 0x48443b8251029e)) (q (w 0x1d1c0818b4b01d6 0x1ebc2fb806b0052 0x1eac009802f0f3a 0x101c4c8406b8016) (w 0xf0c3e8409f8692 0x12140dc806a815f 0x2c009802f06ea 0x113c54f83a480d7))))) (q (q (q (q (w 0x28dc67c85ad143a 0xfdc0818c25072a 0x3b41c440c3869a 0x31c04e871c818f) (w 0x30c3b982cd05fe 0x1e741a688b10e06 0xf4a061c7af005e 0x16b450e844f107e)) (q (w 0x2d2c1ca8a370fb2 0x2be2063c34d0206 0x17c2065c5df180e 0x22bc2d683830b66) (w 0x32c157811b0242 0x31c3b9834d059a 0x30c3d7802f0f3a 0x1ae005801300d6))) (q (q (w 0xc457c844f0889 0x2c0dc806a8187 0xdd4009802f090a 0x250418c82c48017) (w 0x1ae0768a1a8027 0xb6406c82fb044d 0x31e2f1883f07ee 0x1c7a068c4250249)) (q (w 0x2354201856d0636 0x251c2c6828b1832 0x2e2c38a41078bc6 0x262419f88388223) (w 0x44425b894105c6 0x31c0e080d101ce 0x1ac5ec847d06ea 0xae400440c789ee)))) (q (q (q (w 0x257c1cc82dd0013 0x22ec25b84df1252 0x2f6406387bf0e4e 0x11f427b837500d6) (w 0x94037817e80d7 0x14c33b82270caa 0x3645548a51192a 0x1945ab40258bc6)) (q (w 0xaf459281470096 0x3bc075811b10ee 0xa842f180d9004a 0xae414d402594a2) (w 0x137c494839905ba 0x943df8727096e 0x5dc23e84f714a2 0x251c4ec87ee80cb))) (q (q (w 0xc8411280a911aa 0x1f4464a85710946 0x1be2f180ed1312 0x5fc25f81651161) (w 0x19dc05486550f9a 0x28b407b40c789ee 0x37c49d8335074e 0x20fc0378107018e)) (q (w 0x1ac03281770bc6 0x1df2063c47d09ee 0x1940e080c7033e 0x82a032c06b09ee) (w 0x76c1668297021e 0x19418087a680d7 0x1c840cf871480cb 0x3460a58776818f)))))) (q (q (q (q (q (w 0x2132032c0650015 0x37e22e83351a26 0xdaa07bcc950671 0x21dc15e88270386) (w 0xde407b80eb0236 0x280c13241078542 0x213410787b3068e 0x17cc24e845d066a)) (q (w 0x1ec1ba812701ce 0x3e426e88f2821f 0x11f416a85e3021e 0xb543dc80650016) (w 0x43e005806508fa 0x12b40fb82ab08f1 0x188436380390096 0x19cc33b86970336))) (q (q (w 0x20fc2f980eb00f6 0x1152088c07b062a 0x1502032c065021e 0xaba052c53f014a) (w 0xdbc1c1410f8bba 0xecc3f7824116de 0x26242b685e30b8e 0x2b2408fc0eb0b0a)) (q (w 0x5961d98a1b0277 0x18fc047c08f035d 0xac4328864f0cb6 0x106c2ee835102fe) (w 0x1bc06e882501aa 0x20fc3ef82910152 0x5944c4856d0bc6 0x4ee1d9813b192a)))) (q (q (q (w 0x12dc22e83350529 0x39c076872708fa 0x11cc201894e82cb 0x5b626f847d12be) (w 0x1d1c3be82ef0225 0x4ec3d3853902ca 0x44e032800b09ee 0x47a09dcc950151)) (q (w 0x20fc056813b157e 0x1f7c1d982f50bc6 0x2e84031411f80f6 0x44c08f87a702ca) (w 0x19429c800b09ee 0x1882031c00b118e 0xf22032c6671916 0x1aa417682691862))) (q (q (w 0xabc2b882a5048a 0xfac41a89891276 0x1efc089c0c50796 0x47e3a38c9509ee) (w 0x44e64a84f70225 0x47c08983bf0ef9 0x15a445541138e8e 0x2bc3398bad02fe)) (q (w 0x3f40328653013e 0x2e8462d8973024e 0x13dc089807b1902 0x354054409f992a) (w 0x2be64a87df018a 0x287443584d10f91 0x15c46a185dd0bbe 0xd3412b8889055e))))) (q (q (q (q (w 0x18c00584f7013e 0x7e012801e813f 0x111435483170701 0xf2c08082fa804b) (w 0x44e2f1883f196a 0x30aa08fc3150049 0xbec35486730ae2 0x178c41f80691862)) (q (w 0xc54123811e8277 0x178c00f81130276 0x1af423c401f87d6 0x47c0888c830546) (w 0x3ac07680ef0be6 0x1ec18a80ad07d6 0x2df41b941118bc6 0x4442b683450a62))) (q (q (w 0x7c03d80ad062a 0x178c07580ed01de 0x101c1c1401f87d6 0x44611d82450692) (w 0x12b40888c310d85 0x237419b85f50bca 0x7c3dc814d0ada 0x3ac076800b09ee)) (q (w 0x47a00fc063013e 0x30fc4cc898706de 0x1ee41a685e307d6 0x17d448c82448223) (w 0x14942b68ceb13f2 0x341401c411f869a 0x7c08f81108277 0x27c07780ed01d6)))) (q (q (q (w 0x7e031800b09ee 0x18e38a82890df5 0x27e39082890e0d 0x7e00f88c70015) (w 0x1aa088c11d0275 0x140c3bd870b0342 0x1ae1ba8a510512 0x5bc0998a65002d)) (q (w 0xc441780f905ce 0x89c2b784df0032 0x1f143de805301b2 0xb740094053805e) (w 0x64423e84b71226 0x1dec16681db06c2 0x4e035872506ea 0x6442f18c9500a5))) (q (q (w 0x4c554806b0e4a 0x4e01787c50f7a 0x257c45d80090731 0x4c073847d096e) (w 0x1ac392819109be 0x7c00587bd06ea 0x4e65b81068013 0x2a43e6823705c9)) (q (w 0x1ae0af87b680a7 0x41e09380f902d9 0x2423e82d50f6d 0x1dea004c01f0016) (w 0x1ef43a3811d877e 0x5fc208837e823f 0x2c7c32a813b82c2 0x16c3e2814705d2)))))))) (q (q (q (q (q (q (w 0x1a46b284bf0972 0x53c592846b0b5a 0x2d2c43b82e704a2 0x3bc27b82a10206) (w 0x47408f80ed01d6 0x243d2800b0f7a 0x1b841fd405b803e 0x8840de8cf91286)) (q (w 0x2e84035411d98b6 0x6fc0ca411f823a 0x133446f81f90556 0x3ac03d89ab128e) (w 0x320c36f414d8bc6 0x14c5c283fb078e 0x5342f1811d0be6 0x1f120a6c07b059e))) (q (q (w 0x13dc08f814d118e 0x2c00487a500b6 0x1dc0834009803e 0x19dc12f865502fe) (w 0x294412d87250ce6 0x31464a84f70542 0xca402dc02f0f8a 0xaac23c8244820f)) (q (w 0xf1c2928bf31a9a 0xcd441a89890f6e 0x1c9423e84b708ba 0x13dc08380e701da) (w 0x2c3d2802f0f8a 0xb92083c009003e 0x314465864701aa 0xd3409e8999130e)))) (q (q (q (w 0x1fa4392411f992a 0x1dec16680790196 0xf82065c61519ee 0x942ef89431556) (w 0x3b41478ab9048a 0x47c35483a501de 0xd3409e8999130e 0x32c3e2402595ce)) (q (w 0x2c27b8107004a 0xaa2065c009003e 0xdd402d877b09be 0x16e64081770a72) (w 0x16c3d28cc700d5 0x4543bd405b9742 0x59423e82f501be 0x12dc0738539005e))) (q (q (w 0x1ae02d80ed0e4a 0xf6c1de81110185 0x34040128991084e 0x1ac3d288f7198e) (w 0x13dc1ba805b01de 0x2c00f80090196 0x2e0ed82c48013 0x7e0be841900ad)) (q (w 0x1e8202bc077152d 0x1e9a02dc7bf005e 0xbc3be4037806e 0x744102406b8ee2) (w 0x76c1688299059a 0x32e15b832a8187 0x37e2cd82d10439 0x41e0768ba102bd))))) (q (q (q (q (w 0x65a0afc0310ed9 0x264c2d285950986 0xc9a0b2c5e317ae 0x20d407780eb09fe) (w 0xa842f18747104e 0xe8c181416d9552 0x5920c8c6ad1626 0x2aa41d386e302da)) (q (w 0x97a0cac5e301b2 0xfdc37186e50a32 0x178c06c8aa902ca 0x3ee07d813682cb) (w 0xe0c4e78b6f0b49 0x1bac090804b130e 0x51c33c8747044e 0xc43f2887705d2))) (q (q (w 0x3640ca816501f6 0x1eac3bb80319552 0x178c01840fb8bc6 0x15d424483208063) (w 0x2e144a182e90d66 0x65616c823e826f 0x2dd41d284890b49 0xe0c1c0852916de)) (q (w 0x21dc02585e1130e 0x3ac08d82270322 0x5fc03b874701de 0x19cc3758651032a) (w 0x4dc33c866f0436 0x36455482a10f52 0x16c40188a510bc6 0x2b044b340318012)))) (q (q (q (w 0x250c0b180eb0323 0xa8c64a8723170a 0x5a0b1c5e31326 0xdb40678195810a) (w 0xfc253859d0c8a 0x49409587ff0df6 0x33e3b8877500ae 0x65e37289d10b49)) (q (w 0x33341b6859d0df5 0x4a401e804902a6 0x3ac0cb8c310c42 0xd7406780e701de) (w 0x264c0b180530492 0x2f4c0c185e317ae 0x33e3b885b10eea 0x21400b810d01e5))) (q (q (w 0x1bec253859d06da 0x138c3b980cf02fa 0x16c407d80310ee2 0x34439040318012) (w 0xb40ec40cf8f42 0xa641668205041a 0x76c16880c30e36 0xb640b82b5019e)) (q (w 0xb43d580c30f39 0x592016c0090062 0xc603d82cf0026 0x69c440872300a5) (w 0x1dd4068c07b059e 0xb400485b10062 0x1dcc009801a8063 0xb403d82cf0062)))))) (q (q (q (q (w 0x251c5e381f88027 0x7944a1401b8bc6 0x1ec00d82cf00a6 0xc406887a88063) (w 0x2415a80318b62 0x10e2009c02d0026 0x13dc30b802d97b2 0x242d882ba81e7)) (q (w 0x2452880f301f7 0xb2c00441538026 0x1744074829282c7 0x58c3b840e98c2e) (w 0x27a0a9c01302a6 0xc7c16680c30326 0x4c00480fb0532 0x185c1d5401382a6))) (q (q (w 0x149c4c285e082cb 0x32544a183fb0db2 0x178c06880530546 0x16c403d801b059e) (w 0x54c15a80130012 0x1954034813a8027 0x35940a784cd1792 0x21dc0af81470c4e)) (q (w 0x36407780eb196a 0x1d1c55481031696 0x178c0c480d194a2 0x12cc04283688277) (w 0x75c192820100b2 0x3e4188854d03ba 0x57c2c186fb05ce 0xa640c189db0f9a)))) (w 0x1dcc16884c7158a 0xdd409d877709c6 0x117c2fb80090b62 0x13b8026)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,52),(3,596749062287473792348726927400),(4,16106725429),(5,1040435979876753448),(6,14631420108),(7,33549831559837081724575750),(8,1085491219885859020),(9,572013233541029941),(10,42540184497828096108800291201292148789),(11,9798992004),(13,69822142816264),(15,968327251097690120),(16,574457377015624067203062890518),(17,123153826062432),(18,4685936918266242474037),(20,9408879932257539113000),(21,123707339964488),(22,9445818456958974033948),(23,2089175),(24,596754803467384113755178049577),(25,17047003262),(26,1148550411231936669),(27,117656200806486),(28,11953940559863398596612),(29,6510305339),(33,39034810449927),(38,15101255881),(39,86321394720868),(40,7564011834922329342097),(41,38387527302836038689734700),(42,70126220915313475971522600),(43,53331213058065),(44,8892312514568165326888),(45,126452293746774),(46,16107044936),(47,21103786600415719838211137743304056838),(49,6715317483541883174965),(50,982955220793479184595938246662),(53,100064014549046),(55,314470925675052904509121855517),(60,9408920465209780576296),(63,4648993867980652003332),(65,110510717607976),(66,990878239416164392),(68,110510113595432),(69,110510650499112),(70,2555860939762476887834575279562756),(71,397495997264963559268617771619573051990022),(75,30831187460376647055089704),(76,69826572378191),(77,1148550408748613789),(78,1080964526420140072),(79,8486204914619946442805),(80,986374639990210692),(81,80820815757328),(82,272377942098461814094416937000),(83,72544035503366466462515216),(84,283758665985802284),(85,4868318109604165922084120947654791),(86,4686022496002326732808),(87,38387564200834382806032404),(88,8781505959783715618951),(89,132506252402889),(90,59926940852244),(91,8523301086194027184168),(93,549493036447866899),(96,1080961227885297809),(97,1085494518219202600),(98,69822545502228),(99,7932802569315694215196),(100,132506789158952),(101,5192893615759983971019189491335325),(102,1148541614668980381),(103,8485961688351009734684),(104,21103969164386584936631728723647176744),(105,9445818456959444811921),(106,56629546967087),(107,436899747228942415),(108,572024226576769071),(110,572019281995890735),(111,9408924972101499543592),(112,1148550411231617181),(113,1823967745830625286),(114,572013780679335944),(116,596757225156500127324503777407),(120,34088551882759),(121,132506252402716),(123,16624685581762737821777924),(125,1013427569674494005),(130,132504641216647),(131,3726571095352498528285),(135,6644211732),(136,30226355552635812078329860),(137,38387564146800533126422568),(139,123708817088660),(142,4132462525814386630697),(143,4685936913317500461076),(145,986376289861664908),(150,67626139557933),(152,572010482949873717),(154,1085468127389786262),(155,4685927911066920509495),(156,972877578694467625),(157,67706561085275296728784936),(158,69825901289551),(160,15054367191822651678817),(161,463924641380319239),(162,172882053839377762447931434243574162997294),(164,1085488468354900116),(165,118209782194216),(166,2576143349063712635911377818820629),(168,8892321548156504514695),(170,140754602909879),(171,8265105201109815173140),(173,981903479848280197),(174,9445818437715373588520),(176,8187912261),(177,123709487128629),(178,132506252148893),(179,140202833682592),(180,2576168109980266115307515287126060),(181,633898146602546530435076145214),(182,2576118589658500907473217436057633),(184,8560329651541592694839),(185,463924093235306564),(186,454903698095939622),(188,277331515718223329419927584784),(189,15053092665431323000910),(192,981899631423725713),(196,4685909891718528278568),(198,3579060203602965766176),(199,77380144799411771899355281),(200,18112780196223498898240553390142955538),(201,8892344054611514359953),(202,8117274537847780589608),(203,980486899010303955421402611788),(204,166074910855755261218143567635769282887684),(206,1040435979809374248),(210,252569087896829481850264526889),(212,29140413759493),(215,10773348923201055662084),(216,8523301086746266107944),(217,29140346839060),(218,72845750593605681642774568),(219,17114734823),(227,84023517546402781887266822),(231,140203907670241),(233,100617059360808),(234,1013427571419430952),(235,127005338427432),(236,828762947287285800),(237,127005875298344),(241,38387490413872933992087596),(244,311994743623349224523654709292),(245,12416630825),(246,69822948237338),(247,2029380561430907093001),(249,140202833830071),(250,84024144933895957916082194),(253,33853649452743827013107720),(254,132506252288160),(255,572010482681421865),(257,463918593932034070),(259,572013784303329327),(262,8560118009300832780328),(264,8560118003803140194344),(265,8560118009300832550952),(268,508967236401487889),(271,38387195238940658176024629),(274,4685981962510329921594),(275,2068949397241713069117247093522436),(276,8117504227476090486920),(277,495452590168531017),(279,3320765255823652986886),(280,3689587533012904771590),(281,9371914363978106863644),(282,59380406329385),(284,53327790481415),(286,123314012683421475182051360),(288,31133160611323677587709973),(289,1967626491485306554722645574828038),(290,3542193746400837730332),(294,1787969188938678290),(297,30239925592079),(298,499956190064197679),(299,7248191508),(301,572013781216280623),(302,596753295040488973341908148360),(303,1787959292192882708),(305,1153045214564786336),(307,4132521081956934975547),(315,33853649430225828876255240),(316,999920077984997523),(320,633898146418133122449557987368),(321,140749837672488),(322,255044967975413760896666968068),(323,123708548292741),(325,572024230469304367),(326,572013784034893877),(331,11879456808),(332,16174686248),(335,1144032511308595272),(339,8560329682332280979496),(347,8892375605647831933085),(352,572019282465710135),(356,69822255308792517060386856),(358,12416639016),(359,571986292754423816),(360,132506789404712),(361,128108608430120),(362,118754034229289),(363,14942434710190102749254),(365,7932757550916841308200),(366,131951932645510),(367,314470925711986946496147177516),(370,8523726910),(375,12818825270),(377,38385719323756232459010068),(378,572013781216305193),(379,118210990366877),(381,4685981933919269093382),(387,572024229798363183),(388,463924641380343855),(389,123708884222109),(391,140203236188200),(399,1085491217536622632),(400,4685905389770248912958),(401,53332421566486),(402,855785096082735261),(408,3726634157843184787497),(409,1153054010859249821),(413,255033179546553311831286497284),(416,140749837828253),(429,572024230469443663),(430,12685000861),(431,1148545463832142025),(433,132506252402848),(434,14429904936),(435,1040442027123286151),(437,314455812589526081664652034054),(438,14832746653),(440,12483698833),(443,14610258203375944597521),(445,4169401057654526517280),(446,1148550411634450633),(450,2576138397604274149631861108916228),(454,32946549349750620708782124),(455,4685909874126207959081),(456,508962286787174420),(457,9408924972658101452957),(458,463925193283657781),(459,47832446869511),(461,140202833805405),(466,224306412503116),(468,4764893191),(469,140753663099037),(471,14942326593008760406020),(472,9445746380120866013341),(473,69826572509278),(474,12282282024),(476,567488191557648428),(477,4649088468862265368622),(479,15503646760),(482,21103563486483044266036441504916348949),(484,427889798120898568),(485,4685882870120965390380),(486,47834259382294),(487,2292182183344911842926694295027718),(490,508963389251969103),(493,56630687965263),(496,38387195256956705952972844),(498,55531914305581),(500,17114603721),(502,436889299586457629),(503,572013784035155975),(504,490921499461754888),(505,855785096552505384),(506,9371648630159615533109),(508,56630218137607),(509,13429734139950069620777),(516,1837530776884428881),(521,62129185398829),(527,29017540449518823783596048),(529,6778749005),(531,38085295852459622738239542),(534,1035913683047735349),(536,61026586763311),(546,3689754181594427990020),(554,963832448436052009),(556,255044061059634071797563301929),(572,53882311630898),(576,1842020078497988625),(583,3542193739803633352731),(584,2555863415642555314466191093104644),(586,3800466180030907998261),(587,1071984270166646824),(588,9445881507353825190033),(595,1040449721154461736),(600,6509994013),(604,67073766473773),(606,17531453764976303055118357),(616,4649011904371877331020),(625,1008906382558543925),(641,3557064733),(652,216057591799814),(695,30829748429675369062522886),(715,2555860942179922658159066190561298),(718,1085494518219399313),(726,67625804152854),(739,67077793497165),(764,109412614987874),(768,572010484829118496),(781,213856219611140),(784,218254266122244),(786,213858904293420),(787,222652312633348),(788,3318039),(789,224851335888900),(792,3252489),(794,3285261),(799,3186967),(801,3252503),(802,3173083187703512612868),(804,3350807),(806,3318043),(811,3350817),(813,3219749),(814,3252517),(816,3350821),(817,67076719624269),(822,3350823),(823,216057927548972),(824,213861052039244),(825,217707194990636),(827,222105241501740),(828,224854020571180),(831,3285297),(840,4685981953712760283191),(842,15053052131384536809549),(844,3318085),(847,3252551),(848,3318087),(852,217709342736460),(860,1837518131762454546),(861,224307217989731),(870,3318111),(890,486444288650321940),(900,572024229798355023),(907,1955562061588078952454),(913,3959857188),(931,3691421716),(961,968375087236694163),(962,55528894382121),(964,62129185398825),(971,67627347927078),(982,53331481591825),(989,3542193746400837672988),(995,62129185398804),(997,463924093772251215),(998,8523595838),(1000,6174449693),(1002,963856087936049173),(1004,463922444504735766),(1007,69826572509246),(1012,3557179421),(1026,30240126828564),(1031,69825498669118),(1039,33854018585810625662386222),(1040,31131979875570177766735876),(1042,56631426015279),(1043,3691421732),(1048,463926291520200745),(1049,454892702644117542),(1050,1040476),(1052,131953610039350),(1055,8188207149),(1058,62128917299217),(1066,88859848194340626935234600),(1069,8523296573793340145704),(1072,17114554525),(1083,30240126844950),(1087,29139205685253),(1089,990895282853224595),(1092,6174449684),(1096,12282208403),(1102,4649007398023202455628),(1106,486444288650149893),(1111,495452589698629654),(1114,572024230469492830),(1124,60480052568102),(1130,8523726942),(1134,8188207205),(1135,40135395975204),(1142,218256749289476),(1143,104466222637213),(1154,56631627399206),(1158,1153045212014444709),(1171,29139004432392),(1173,391843407506776071),(1175,62871559003799854209179781),(1176,1148550408748531872),(1181,8523751525),(1185,753723),(1187,69827176046639),(1194,463926292795170823),(1195,33853243727977340482420752),(1196,127008492937417),(1198,122060220735638),(1202,6778658893),(1204,1148550408748531869),(1205,56631425687559),(1206,59380540940324),(1207,463924644064911433),(1209,47831507435527),(1210,1085494518219350182),(1217,96114288681857373186736174),(1220,1040492),(1221,56631627014151),(1222,319781964573900807),(1224,43985364631593),(1228,572013783632502857),(1237,8523595823),(1240,69826370822199),(1243,33853944789827131569438764),(1251,56631157776391),(1253,55529028624425),(1254,17114734799),(1255,1824027674583752780),(1256,1783495277937418316),(1264,7674750846158937096327),(1278,255033179546539802133392408580),(1279,56631426162767),(1280,11953940563712092479558),(1301,62129320009796),(1307,47834259308599),(1313,1148550411231920273),(1315,55531511652393),(1320,3691421725),(1321,14647165178680061501444),(1334,302088200883787143912926838834),(1340,8302025743848468717728),(1343,62871706577752443885592712),(1358,88859848212345678522023942),(1364,69822679785517),(1365,50581092057133),(1367,391858251249369095),(1370,4685981950963377193006),(1372,15089900570890291265540),(1373,8523472967),(1374,53329065574417),(1378,69826371133527),(1382,69826572492892),(1385,423386198426525717),(1389,454892702778163205),(1390,56627600588807),(1395,56630687899667),(1396,495452590436966473),(1398,47832446959624),(1402,6308945939),(1404,463918595878494230),(1415,62127776063527),(1423,38386900045993434027507756),(1424,53881573171255),(1426,30829305680793252013326340),(1429,21762140573662811898560516),(1436,60480052158502),(1438,572013781216305199),(1441,572024230469533775),(1442,69824827506767),(1445,47832917008437),(1449,69825498636350),(1454,4169455102501000265774),(1457,3557064723),(1460,68010268698601747599925408),(1466,8523710556),(1467,38387158331941710465400836),(1470,7248535643),(1471,255033179546553315131432206357),(1472,1837530776884404256),(1473,224855966539780),(1474,884795),(1496,7248511027),(1501,140203907670199),(1507,8523210791),(1513,8523653165),(1514,141304357847136),(1515,53331481927712),(1516,10805313564),(1523,1153061708514443439),(1524,8523620443),(1526,2210953498543565441169770309369862),(1528,69825498636335),(1538,118478530806414892184436742),(1539,140200082071575),(1543,100066363441206),(1544,1008906931979452512),(1550,722987208043732522256977526788),(1554,47832447057940),(1557,572024230469533743),(1560,218257957208073),(1571,463924642386616327),(1574,62128917282833),(1577,12752216221),(1579,31133160660864922755940356),(1584,29138400387077),(1591,7637857358011517993096),(1593,47831507533831),(1598,1144014920800567422),(1600,40134926139412),(1608,62127776047141),(1610,3959857172),(1617,423386197420032007),(1620,360328106927726613),(1626,69825095983126),(1627,571987392802971689),(1648,463926293466570784),(1653,508963389520404559),(1657,572019281995980887),(1660,224853684822022),(1663,14942295096402295488540),(1664,463918595274473513),(1669,60480052453383),(1690,1837521980522872908),(1697,51133398310982),(1698,4021822604766240948252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508842 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13dc2d885e301a1 0x31464a805281a3 0x10dc050800c828f 0x3a414084430856) (w 0x39c0768715096e 0x28614c861705a2 0x18c41a849d01a5 0xf241c14063827e)) (q (w 0x63c20186fb00ee 0x18c38a84b701d2 0x2840a389ab097e 0x1ddc16886170532) (w 0x242d8813b01a2 0x131c16440638026 0xc92050c71d0e42 0x28416682fd07e6))) (q (q (w 0x1eaa050c299059a 0xbf41668bf10016 0x51c07680a08017 0x4c15a85b10016) (w 0x832050c0630012 0x27c16881db121a 0xa6418f82cd0326 0x35144a140d18c2e)) (q (w 0x34405040d3970a 0xc2031c00900c6 0x51a018c5b1023a 0x47403d801b029a) (w 0x4c031803109ee 0x652009c0090b62 0x129c2ce836d1106 0x24c43d387270e1a)))) (q (q (q (w 0x30c3d340318532 0x1dc00f40639776 0xadc0eb820c803f 0x60c00f803106ba) (w 0xb4401780330e4e 0x29442d880370532 0xcca018c06300d6 0xc43d880778c2e)) (q (w 0x18c0358a510e4e 0xc62d88037005e 0x7c3dc81a704ed 0x1ec2d88037005e) (w 0x58c3d840318062 0x16c401b802f0062 0xc6009805b0012 0x18e3ce802f0f61))) (q (q (w 0xa9a050c2d50f3d 0x1efc04b877d0066 0x1c9c065832c8277 0x1df45a58a5105ce) (w 0x1ec430b80d10316 0x1efc16882990276 0x1c8416683408197 0x12c414c86130eee)) (q (w 0x25a204bc7ab012e 0xb4427182990726 0x166c06f84970012 0xc4004809705a2) (w 0xec42168776812f 0x2f9c14c830501a2 0x25c0e784e50c22 0xc400980090196))))) (q (q (q (q (w 0x1c1c0a88016812f 0x341b6815b1122 0x1ddc390817d02aa 0xfb40c68613139a) (w 0x16c43df87ab023a 0x1ee40d381fa8197 0x6940be894301a3 0x16c43d8811d031a)) (q (w 0x121406581b700f6 0x4c018845f06ea 0x290a065c009012e 0x384006809f096a) (w 0x1efc3bb89cd03e6 0x37e08387b8813f 0x52409a80f518f9 0x37c39384b7002a))) (q (q (w 0x73c1ba877d0c2e 0x16c408e80cb013e 0x25c22f80130012 0xa845bf40138062) (w 0x96c5548747002b 0x123a018cc950542 0x26c40f683c70b1e 0xc400a8b851286)) (q (w 0x96c5548a51051a 0xfe404740318542 0x273c5ba840d0aea 0x197417287cd03c6) (w 0x19dc33980a90c52 0x49a047c0c5192a 0x19cc3148c3103ea 0xac42ee83070cee)))) (q (q (q (w 0x43c183409796c6 0xc42f18097011e 0x23e00980c5192a 0x189c3e6835105ad) (w 0x32a204bc6770152 0x27e2068bd702c2 0x235406a84c30481 0x178c04f859105ca)) (q (w 0x127c0c882668197 0xa8c3918b851286 0x1aa4222824c81bf 0x2f4c2f9849f0482) (w 0x27c07580ef0e12 0x32c06f80970bc6 0x27c07580ef0e12 0x4c018808f0bc6))) (q (q (w 0x1dca047c0090b62 0x23c3ce809786ca 0xb2018c0130062 0x23e30b84f714a2) (w 0x15ac0b584370021 0x163c267848716fa 0x19dc17287cd0d9a 0x4627b85e30152)) (q (w 0x1644172810f1049 0x31464a86170022 0xb2008c08f0532 0x3ec30b801101da) (w 0x4c004803109ee 0xb61b187b08023 0xc601784b10465 0x1ec418f819307e9)))))) (q (q (q (q (q (w 0x1d1c03582cd0062 0x16c401b802f0532 0x15ec24f85ee8063 0x23245eb86dd0482) (w 0x46c47687970a8a 0x27f419d81c90862 0x23e15080eb01de 0x10140b983f917d9)) (q (w 0x2e144a183c701be 0xa84075808f0e46 0xe941ef8a00811f 0x90467c853f0d36) (w 0x179425281ab0286 0x12e455588270baa 0x1aa047c2a1011e 0x1dc3d8808f0296))) (q (q (w 0xbc01880ed0e4e 0x242d88011006e 0xd4401c40118026 0x23e34c86270063) (w 0x8ac3ec858f0485 0x266457384c707de 0xe204fc11f004a 0x197c30d869900d2)) (q (w 0x11c00740698cb2 0x177c574854315f2 0xd340d782b10bba 0xe0401382b2801f) (w 0x95a013c34d00e6 0x1a40078047816a 0x32543a38427004e 0x27c2d88ae7069a)))) (q (q (q (w 0x113c4b78596801f 0x28dc3ec88af01aa 0xd340818b4b072a 0x9542cb402795ce) (w 0x22bc2ed844f07ce 0x2b9c1a687d915f2 0x44428c8c0480d3 0x3bc01380690202)) (q (w 0xd342d8809f001e 0x3e00980090022 0x460d181b311bd 0x1c5c15785dd12d5) (w 0x4403d812701ca 0x1ec02b80d08023 0x4464a8037005e 0xdc017802d0b62))) (q (q (w 0x16c40088c8102ee 0x4600780130012 0x208433b8175011d 0x9e07580ef00f6) (w 0x1b7c30d86990061 0x250c3c283fb0db2 0x3bc2d880270546 0x9e03d80e501d6)) (q (w 0x176401c853d1305 0x1464156869b0d0e 0x2b740fb896d19f2 0x9c10b81a307e2) (w 0x1ec07282f501de 0x9042028990804f 0x250c252849f01be 0x1ec400f80d101d6))))) (q (q (q (q (w 0xdc017872700ee 0x9c076807b0b62 0x3c00980090022 0x116426380248023) (w 0x26441ed8d01077a 0x350c444401f869a 0x116464084fd09a2 0x26441ed8d01077a)) (q (w 0x442012c01f069a 0x1a401280ef011a 0x26441ed83bd003e 0x3c008834d1a02) (w 0x2600485b10026 0x20ca007c52507c9 0x462f18947178e 0xa94000801d038d))) (q (q (w 0x3b415982af035e 0xa9400e86448003 0x4e01f82af0566 0x170200fc1090351) (w 0xfc09540258812 0x107410c4027824a 0xc60018108805b 0x18c4095802700f9)) (q (w 0x2da01cc9d109fa 0xbc3cf403f8f06 0xc00f40578f72 0x7e061876e8007) (w 0x1eaa02cc08b00b1 0x1dca034c7950166 0x15400640738186 0x1564ac84ef09d2)))) (q (q (q (w 0x15203dc8610199 0x10d40c0408d85a6 0x23c1b68228811f 0x254043812318de) (w 0x61c44882dd002e 0x7bc576408786ce 0x249a04ac10310ee 0x163c1ab409f80ea)) (q (w 0x19dc35080a5153a 0x241205ac66f0cca 0x262c1d481270082 0x3f407140b5816a) (w 0x2de092812b004e 0x84a061c02f053d 0x2244192808303a6 0x5a065c2cd05fa))) (q (q (w 0xb340ec40cd925e 0xa7408280cc81a3 0x20405540cd830e 0x1dba040c92f002e) (w 0x2ae3c783650e8e 0x386390808d0e35 0x1543b882cd0505 0x32a071c2d301c2)) (q (w 0x1dc430c80e58532 0x13dc070805501c6 0x1d1c06782d30bee 0x2ae00480ab0962) (w 0x203c11282df16e9 0xc207ac2e50f9a 0xe401381250c86 0x235401684fd13a2))))))) (q (q (q (q (q (q (w 0x2a42c6828b0b8e 0x31464a85e301ea 0xb6063871a804f 0xb6a018c93b02d9) (w 0x3404284e904f2 0x174003859d06da 0x1bfc02081290062 0xf407f823910ee)) (q (w 0x1e5438c82270306 0x4c455484b10f1e 0x4a2003c5e301b2 0x3fc43b80410062) (w 0x434274816e8063 0x1c1c16d80590266 0xe623f8975036a 0x1c04045825d00b1))) (q (q (w 0x384018805d0072 0x6ec020812902ee 0x3fc11c82e710ee 0x12c4113803d01e2) (w 0x178c06c81311552 0x2ac07380ef000e 0x52c3b740078012 0x186407140318f1e)) (q (w 0x240168031019e 0x15407287708073 0xb4018803905a6 0x13dc0048007019e) (w 0xbca003c5f70962 0x294c391403d992a 0x44c05486a91276 0x178c331883f06b6)))) (q (q (q (w 0x131c3e6803d01de 0x2b4c300405597e2 0x51202cc4c71576 0x15402c881f0076) (w 0x2b143e68663007a 0x1c0c484c717e2 0xbc3cd40078bc6 0xbc38d403b8f1e)) (q (w 0x3c411340558e4e 0x23743cf40858772 0x104c3cf40ab8bce 0x107413980be818f) (w 0x564380809102fa 0x924129835d00a2 0x60c05580c7010a 0xa841af800d06da))) (q (q (w 0x218402d803b05a6 0xdc25880550f4e 0x1d1c07380ef011a 0x24003803b00b6) (w 0xb340ed803e80a3 0xfc18787a6807f 0xec02d805100d6 0x1fa01fc0070012)) (q (w 0xe5c651812909f6 0x3ac43b8251164a 0x1d1c5a5810301de 0xc3c3b740518542) (w 0x33e202dc7950f36 0x2e045c184810472 0x184c02e80a702fa 0x34416680190506))))) (q (q (q (q (w 0x12c439087770f7e 0xc3c271401980a2 0x23c53f40918e4e 0x2e02045c2970116) (w 0x22c37d817d0902 0x60c006837d00ba 0xb4c3be886106be 0xcc1668210814f)) (q (w 0x76c4488083061e 0x29e16980a70067 0x2e045c182390c55 0x22c02e86fb02fa) (w 0x60c1af800d06fa 0xcc169877d10c2 0xb4c05380ef01d6 0x12c4028805b0122))) (q (q (w 0x1c01f801909ee 0x1f407b40078012 0x362928adb0286 0x5412f817d0f26) (w 0x96c312862f0ce6 0x6655481310542 0x2aa4150825b0019 0xce22080cc801b)) (q (w 0xfe05187050e3e 0x5040be805d001a 0x19e433b862f04be 0x12c400a86250ce6) (w 0x4c455482a104b6 0x149402b400d8032 0x50c31540198612 0x12e464885d50812)))) (q (q (q (w 0x124402b40518542 0x1fc24f882700a2 0x6607580ef0032 0x33e4590849f0d71) (w 0xc240a1801500fe 0xbc3dc852507ca 0x3bc0758019006e 0x3600682a10e8e)) (q (w 0x12c400cc0310e31 0x340134051801a 0xb0c2fc8476804f 0x11fc17e82cd0a4a) (w 0x1c6c271871f022a 0x149418380b480fb 0x32403e80e50eea 0x31464a802700ba))) (q (q (w 0x178c00684b109ee 0x9e004800700a2 0x35427e80490085 0x6bc39180a901ba) (w 0x27442b6865f0c42 0x20fc2e38989139e 0x178c2c287df116a 0x203c21183a48087)) (q (w 0x294054867903c6 0x1c243ba8525060e 0x32407240498bc6 0x250c25280de8117) (w 0x22c3ba8bd30092 0x3ac021805d00fa 0x12c427b802701de 0x1442f18709001a)))))) (q (q (q (q (q (w 0x2272013c009000e 0x211402b849f19c2 0x1c040be87ad189a 0x1e9c01b8613013a) (w 0x1ac166814b0506 0x24006802700aa 0xe92006c0070962 0x87c01e8cf917d2)) (q (w 0x2fc426387cd0cc6 0x9e2f183ef0e12 0x13ec252822f1849 0xc8c24a807f098a) (w 0x7240e582a10352 0x10e013810310ee 0x4940958c611705 0x129469a40499702))) (q (q (w 0x124c57a812e80a3 0x1f6260844f0bca 0x14403e8b5d0049 0x1894326867b04fa) (w 0xaba012c6790cee 0x162427f8b0f1672 0xf5425880251112 0x34024817d192a)) (q (w 0x15cc12b4025800e 0x176c6234025804a 0x33e455c812906aa 0x3ac0778b811706) (w 0x13ec142846a8093 0x1a5462b407d8646 0x3bc68588af19f2 0x12408d832301d6)))) (q (q (q (w 0x16245ae85f48123 0xc8c03e89430122 0x9407780490236 0x96003800d07aa) (w 0x12626283db0a0d 0xac423185dd1539 0x1ac4210801d0a0e 0x19c433684811706)) (q (w 0x4ac252849f00a2 0x24602481250202 0x740bc8bb10561 0x1eb41d2406d80da) (w 0x7a40368b831656 0x141428484c108c6 0x325401380490122 0x49407e81010256))) (q (q (w 0x26dc12b406d8086 0x2440d682b28123 0x127c25280510c56 0x14fc2c9866e8123) (w 0x1f2c42a85db0cca 0x271c57a809106a6 0x1b464a804309f6 0x27fc06b4043808e)) (q (w 0x10e021888880db 0x3bc67c8b830471 0x244028823c8123 0x311c09440918f5a) (w 0x33e455c8b830bb6 0x129424f805118ae 0x14602480eb01de 0x13044ab83c10be9))))) (q (q (q (q (w 0x24402885050a12 0x8c2024c0430092 0x17cc15585ad06aa 0x15d462b40518406) (w 0x3bc02881e90bea 0x17ca04ec94301d6 0x1b404e40a5825a 0x1f405280510a4a)) (q (w 0x3bc024811b0646 0x2401280270086 0x1ba003c007001a 0x1d1c009400d94a2) (w 0x1e9a009c12b024a 0xec061879d07d2 0x94023800c804b 0xa1c0688770801b))) (q (q (w 0xb401c8031009a 0x16c401285f70e8e 0x360048007001a 0x1b8431f86610001) (w 0x1e52000c57b0db2 0x1e8200fc78f003e 0x7543ce403180d2 0x1cc21e8b688073)) (q (w 0x96446a84bf003e 0xf1c24e84a30642 0x29444c48835028e 0xe402e8031004a) (w 0x10f414c80e88087 0x1d1c016801f00e6 0xc401c804305a2 0x4c0bb800d00ba)))) (q (q (q (w 0x360048007004a 0x1e72009c0f30f1d 0xc2a00fc7ab011a 0x12dc241811714f2) (w 0x1c6c018c185005b 0x1e4a021c01f009a 0x2401280431276 0x4e00987908087)) (q (w 0xe4009804d003d 0x24003804300ba 0x3600680e701da 0x196c3248003035d) (w 0x177434e86a30562 0x2aec1d4882506ae 0x11c3a380af007a 0x944c4856d0fbe))) (q (q (w 0x12ac1f080008007 0x1d1c41a89890946 0x82000cc95008e 0x2b6c07b88ed00c2) (w 0x1e4406482990f52 0x68464a86730542 0x1dc38c4013900a 0x96c009401f809a)) (q (w 0x7c1b287730542 0x185c1954013808e 0x400940218532 0x6001805d0072) (w 0xbc01d80b30f61 0xc02e80390002 0xa8459e83848003 0x4e02687a88007)))))))) (q (q (q (q (q (q (q (w 0x1f54017c28701a1 0x64009879d0ee2 0x20fc4c4856d0006 0x3b407785e30b0a) (w 0x24003800101d6 0x4dc00a4003801a 0x1ea404b800f040e 0xc02e8039003e)) (q (w 0x3400080ed004a 0x3042000c0070012 0xb340ce81b10112 0x1eac3c8877305fa) (w 0x216c1da876e8007 0x6743d9400d8f2a 0x7409380f90eea 0x1aa4173865d035e))) (q (q (w 0x12ac5a285e302d2 0x20d44c4893b0bbe 0x1d1c1e587e90a06 0x1c82007c047192a) (w 0x1dd200ac777005e 0x663a38015077e 0x49c08080fd0c41 0x170413e80b70172)) (q (w 0x19cc31289650cf6 0x2d0c61582450cee 0x11c2b68acd114a 0xf2c00c85e3192a) (w 0x3c0238c950e8e 0x3e3a38003001a 0x663d580290f61 0x1dd43d9830f0f71)))) (q (q (q (w 0x1d1c00782570ada 0x2e0058772801f 0x98a00ec02b0edd 0x740158617181e) (w 0x51c4d584bf0016 0x2e007805d0e8e 0x7e0158c0f03f9 0x2c00c8025803a)) (q (w 0x2e3a3800f00ba 0xc16981710581 0x2dda001c7ab0f22 0x20a007cb4b0d22) (w 0xb340ce81b10216 0x54016871505fa 0x3c006801597b2 0x3b407780e70006))) (q (q (w 0x2400380010016 0x15c467f865e8007 0x20fc41385f1035e 0x1fc557848b0bae) (w 0x21dc1288b250776 0x361508b4b0206 0x3400c801500b5 0x3b407780e70006)) (q (w 0x1c000800b01d6 0x15d44c440038012 0xadc0b2400d8f52 0x1e5438c82d10042) (w 0x4a40bb800d03fa 0x21dc2b78b1f0082 0xba41758b7705ce 0x3bc5a581031552))))) (q (q (q (q (w 0x392006c00b01da 0x1e4438e877305a2 0x7c02e400f8f56 0x1740078015803a) (w 0x9fc05e817e801f 0x18d433f86570126 0xf7425686c50d92 0x2142f880d3078e)) (q (w 0x122c2eb846b0972 0x1fc557804b0252 0x9445928041008a 0x2d2c081800d10ee) (w 0xc02e800f0542 0x2c07780ed01d6 0xe00080070012 0x2aa417481a90331))) (q (q (w 0x2d2c0818395167a 0x3072005c5e30542 0x209423185dd0352 0x197467c8679015e) (w 0x15b435483a505f6 0x20fc4c485c71a16 0x1f7c67985850766 0x36005813d0bc6)) (q (w 0x1c741f084ab0fa1 0xa6406480cb0f52 0x3402e87910ee6 0x2c0238c950796) (w 0x3402e800b004a 0x1dcc045871c801f 0x3b400ac0150f22 0x2c006805d001e)))) (q (q (q (w 0x12b41cf80d28017 0x33e434386c905e2 0x1fc23c87470a32 0x6a443b81cb0392) (w 0x2d2c081839514a2 0x1344233400d8542 0x128c2558c07079a 0x3e3f487d10bbe)) (q (w 0x3a00cc7c70f51 0x1ee441c800f859a 0x862d882570ada 0x1e6c3b780790e31) (w 0x1df403d8714804b 0x59c01787268053 0x96012802917b2 0x342d880190042))) (q (q (w 0x743c840198016 0x1ec400787728043 0x3e02e8021003e 0xbbc5ec8bd502b9) (w 0x3c00f87b10ee6 0x3400c805d0042 0x11e43dd400f8016 0x28ac4b685f50556)) (q (w 0x1ea42928ceb0ada 0x17200cc5b1004a 0x3c0768019002a 0x4001800b001a) (w 0x5ea000c0070012 0x4041ac400399f2 0x132c2278cb508ca 0x139401a40078746)))))) (q (q (q (q (q (w 0x120c050400b8e32 0x1e4a006c04d0002 0x343c7847d05aa 0x1c72006c0010012) (w 0xcc380400f85ee 0x1dc40ab8abd1122 0x140c38e40158f3a 0x1dcc3d482f7034e)) (q (w 0x2af416a803e8033 0x5423f80190962 0x17c2a2401580ba 0x9443d080670b8e) (w 0x2a4043801b0b1a 0x2af41ad80f50e02 0x178c3ce877102ae 0x542d88c95008e))) (q (q (w 0x1dcc037800e8033 0x36c0578a6c801f 0x18840928357054a 0x130c4e884fd0d3e) (w 0x1c403388d50b8e 0x2a400d858d0516 0xe4464a804701ea 0x6400785e306b6)) (q (w 0x14a007c047002a 0x2f4c3918677075e 0x563cf81a70022 0x443e687230151) (w 0x257438f84bf034e 0xfa00cc11505ee 0x6e5e982cf00ea 0x6623f80190271)))) (q (q (q (w 0x3bc02e80150036 0x5600780eb01da 0x115200dc0a901e9 0x3b400a883f0032) (w 0x1ea2007c5e3001e 0x5665b89cb071e 0x272c1c780130f39 0xe32007c00f196e)) (q (w 0x1c24418896d101e 0x2f4c39180530152 0x4e2f181a70022 0x340008009001d) (w 0x4e0098792801f 0x4c00cc7890f25 0x3c3c881ff0f22 0x3e0008009001a))) (q (q (w 0x120c16a802b0ee9 0x189c03880648027 0x19cc3ef86bb0176 0x325401e86770cf2) (w 0x7e2f1883f12e6 0x133403a85c7083d 0x26ac056858d0516 0x20fc64a83cb003e)) (q (w 0xc438f401f8bc6 0xb5400f80e701da 0x4e24184f70026 0x32dc55482e90979) (w 0x4e0098b4b012a 0x11e200fc391003d 0x34c2b88cf3078a 0x13dc1518943170a))))) (q (q (q (q (w 0x72010c0ed0132 0x59200ec013012a 0x3b438c802b03d6 0x3c0098799003a) (w 0x7a009c0090002 0x2ad200ec4f7012a 0x19c001401f8132 0xf2c00f80ad0b1a)) (q (w 0x178c41f87890042 0xdac41340038132 0xc1508b4b1256 0x3c009801d01d6) (w 0x14a001c0090002 0x4437a857507c2 0x51a009cc95008e 0x4c3d48bf1004e))) (q (q (w 0x2540238c950796 0x19cc4aa86208027 0x445e9872300a6 0x3ac07787a9034e) (w 0x207c34f80068023 0x9c02c8663032e 0x178c5f88ac5098e 0x1c00a8010800f)) (q (w 0x4601180078026 0x11ac1e785b51319 0x46c0908b850646 0x2d4c01e801b15ea) (w 0x2fc456284c703fe 0x178c41f801106f6 0x3c00180070132 0x1aa001c0010012)))) (q (q (q (w 0x15c01b82f71396 0x1e01d84b100aa 0x18c003878900ad 0xc0008009001a) (w 0x3624182d4800f 0x126438f809f0e09 0x1ee43db861100f6 0xcc2006c00d0906)) (q (w 0x3e11a8a47078e 0x1e6c0d385030015 0x4001800d0f32 0x2400687930012) (w 0x1f42005c0030002 0x1ee403d871f0736 0x424182d50906 0x64005400d8006))) (q (q (w 0x2e004800d0002 0x2006c8ef0135 0x3e0048007001e 0x31cc310840b06ed) (w 0x5f443f80eb0122 0x12c401f8075157a 0x2402e800f0f52 0x3e00580070002)) (q (w 0x5c2d181df0161 0x34448835d063a 0xc141d5815b03d6 0x1c644308613139a) (w 0x1e4424287990962 0x4004800f0f36 0xc003800b08be 0x3e0478080801b))))))) (q (q (w 0x22440078c5306e1 0x1ee2008c861060a 0x12c438f40138f12 0x278408c80c0802b) (w 0x44027808f001e 0x5f4051870510c2 0x16c422f837b02ee 0x1ea400a80130962)) (w 0xc005800d0f12 0x3400c8001000e 0x280090002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h28 h30 h33 h44 h52 h53 h58 h59 h62 h64 h76 h79 h96 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508842 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1023,Z2009,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z174,(R Z1206 u32 32),Z2254,Z3550⟩,⟨(R u12 Z521 12),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u79 Z805 79),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2804 u114 114) u126 126),Z4084⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1062 85),Z2034,Z3321⟩,⟨(R Z296 u69 69),(R u57 Z1239 57),Z2333,Z3649⟩,⟨(R u12 Z576 12),(R u96 Z1647 96),Z2486,Z3954⟩,⟨Z883,(R u37 Z1875 37),Z2840,Z4126⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1109 85),Z2056,Z3424⟩,⟨Z382,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2383,Z3742⟩,⟨(R (R Z692 u30 30) u142 142),(R u106 Z1753 106),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4016⟩,⟨Z943,(R u37 Z1908 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4155⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2181,Z3496⟩,⟨(R u65 Z437 65),(R u96 Z1529 96),Z2416,Z3817⟩,⟨(R u79 Z759 79),Z1798,(R (R Z2697 u114 114) u124 124),(R Z4041 u90 90)⟩,⟨Z980,(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1035,Z2019,(R (R Z3259 u123 123) u125 125)⟩,⟨Z183,(R u96 Z1217 96),(R u37 Z2278 37),Z3609⟩,⟨(R Z538 u15 15),Z1592,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3913⟩,⟨(R u79 Z812 79),Z1852,Z2813,Z4094⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1068 85),Z2044,Z3326⟩,⟨Z332,(R u57 Z1251 57),(R u62 Z2345 62),Z3665⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 Z1655 96),Z2547,Z3982⟩,⟨Z899,(R u101 Z1890 101),Z2850,(R Z4133 u114 114)⟩⟩,⟨⟨(R u1 Z103 1),Z1129,Z2060,Z3430⟩,⟨Z403,(R (R Z1391 u89 89) u123 123),Z2390,Z3749⟩,⟨Z706,Z1770,(R (R Z2641 u113 113) u123 123),Z4022⟩,⟨Z954,(R u101 Z1932 101),Z2906,Z954⟩⟩,⟨⟨(R u12 Z150 12),(R u85 Z1171 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3503⟩,⟨(R u12 Z460 12),Z1566,(R u79 Z2421 79),Z3824⟩,⟨(R u79 Z768 79),Z1808,(R u101 (R u85 Z2742 85) 101),(R Z4046 u90 90)⟩,⟨Z985,(R u37 Z1974 37),(R u57 Z3117 57),Z985⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,Z2024,Z3298⟩,⟨Z247,(R u96 Z1222 96),(R u37 Z2287 37),Z3613⟩,⟨(R u79 Z555 79),(R u79 Z1598 79),Z2473,Z3943⟩,⟨(R u96 Z819 96),Z1864,Z2824,Z4105⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1080 21),Z2048,Z3353⟩,⟨(R u79 Z343 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,Z3689⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3992⟩,⟨Z921,(R u101 Z1895 101),Z2859,Z4140⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R u57 Z2080 57),Z3470⟩,⟨(R u1 Z408 1),Z1447,(R Z2406 u15 15),Z3765⟩,⟨Z719,Z1775,(R Z2645 u123 123),Z4027⟩,⟨Z962,(R u101 Z1936 101),Z2910,Z962⟩⟩,⟨⟨(R u12 Z155 12),Z1189,(R (R Z2217 u105 105) u123 123),Z3519⟩,⟨(R Z484 u42 42),(R (R Z1577 u15 15) u32 32),(R u79 Z2427 79),Z3868⟩,⟨(R u79 Z774 79),Z1814,(R u62 Z2767 62),Z4055⟩,⟨Z1001,(R u101 Z1987 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z1001⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1050 21),Z2029,(R (R Z3311 u124 124) u126 126)⟩,⟨Z288,(R u96 Z1226 96),(R u101 Z2317 101),Z3639⟩,⟨(R Z562 u76 76),(R u96 Z1636 96),Z2482,Z3949⟩,⟨(R u21 (R u1 Z847 1) 21),Z1868,(R Z2832 u53 53),Z4110⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1105 85),Z2052,Z3417⟩,⟨Z370,Z1358,Z2370,Z3701⟩,⟨Z651,Z1728,Z2594,(R Z4002 u114 114)⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 (R Z1904 u69 69) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4147 u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),(R u106 Z2158 106),Z3488⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),(R u79 Z2412 79),Z3810⟩,⟨Z723,(R Z1788 u33 33),Z2683,(R Z4034 u90 90)⟩,⟨Z970,Z1958,(R u57 Z2925 57),Z970⟩⟩,⟨⟨Z160,Z1198,(R Z2221 u123 123),Z3525⟩,⟨Z512,(R u96 Z1583 96),Z2437,(R Z3901 u90 90)⟩,⟨(R u12 Z788 12),Z1825,(R u62 Z2773 62),Z4060⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z3227,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1028,Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z177,(R u96 Z1213 96),(R u106 Z2260 106),Z3551⟩,⟨(R u12 Z522 12),(R u96 Z1588 96),(R (R Z2457 u44 44) u176 176),Z3909⟩,⟨(R u96 (R u79 Z806 79) 96),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2806,Z4086⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1064 85),Z2035,Z3322⟩,⟨(R Z298 u69 69),(R u57 Z1242 57),(R u62 Z2339 62),Z3651⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 Z1650 96),Z2487,Z3956⟩,⟨Z894,(R u37 Z1879 37),Z2841,Z4128⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),Z2057,Z3425⟩,⟨Z400,(R Z1388 u89 89),Z2385,Z3745⟩,⟨Z701,(R u106 Z1756 106),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4017 u90 90)⟩,⟨Z944,(R u37 Z1910 37),Z2891,Z4161⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1167 85),Z2188,Z3498⟩,⟨(R u65 Z443 65),(R u96 Z1540 96),(R u79 Z2417 79),Z3820⟩,⟨(R u79 Z761 79),Z1799,(R Z2698 u124 124),(R (R Z4042 u90 90) u114 114)⟩,⟨Z982,(R u37 Z1970 37),(R u62 (R u57 Z3106 57) 62),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1036,Z2020,(R (R Z3260 u123 123) u125 125)⟩,⟨Z186,Z1218,(R u37 Z2281 37),Z3610⟩,⟨(R u79 Z550 79),(R u79 Z1595 79),Z2462,Z3914⟩,⟨(R u96 (R u79 Z813 79) 96),Z1857,Z2814,Z4096⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1073 85),Z2045,Z3327⟩,⟨Z333,Z1296,(R u62 Z2349 62),Z3666⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u96 Z1656 96),Z2548,(R Z3983 u90 90)⟩,⟨Z901,(R u101 Z1891 101),Z2855,Z4134⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),Z2062,Z3445⟩,⟨Z404,(R (R Z1393 u89 89) u123 123),Z2394,Z3752⟩,⟨Z714,Z1771,(R (R Z2642 u113 113) u123 123),Z4024⟩,⟨Z956,(R u101 Z1933 101),Z2907,Z956⟩⟩,⟨⟨Z151,Z1180,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u12 Z462 12),Z1571,(R u79 Z2424 79),Z3825⟩,⟨(R u79 Z771 79),Z1809,Z2753,(R Z4049 u90 90)⟩,⟨Z989,(R Z1983 u167 167),(R u57 Z3118 57),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1040,Z2025,(R u96 Z3299 96)⟩,⟨(R Z272 u5 5),(R u96 Z1223 96),(R Z2299 u173 173),Z3632⟩,⟨(R u79 Z556 79),(R u79 Z1599 79),Z2475,(R Z3944 u90 90)⟩,⟨(R u96 Z823 96),Z1865,Z2825,(R Z4106 u114 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1083 21),Z2049,Z3359⟩,⟨(R u79 Z344 79),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u106 Z2362 106),Z3691⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3994⟩,⟨(R (R Z931 u90 90) u114 114),(R u101 Z1896 101),Z2862,(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1141 21),(R (R Z2086 u33 33) u42 42),Z3471⟩,⟨(R u1 Z414 1),(R u21 Z1458 21),(R Z2408 u15 15),Z3769⟩,⟨Z720,Z1782,(R (R Z2646 u113 113) u123 123),Z4029⟩,⟨Z967,(R u101 Z1938 101),Z2911,Z967⟩⟩,⟨⟨(R u12 Z156 12),Z1192,(R Z2218 u105 105),Z3521⟩,⟨(R u106 Z492 106),(R (R Z1578 u15 15) u32 32),(R u79 Z2428 79),Z3896⟩,⟨(R u79 Z775 79),Z1817,(R u62 Z2768 62),Z4056⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1988 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2030,Z3317⟩,⟨Z290,Z1227,(R (R Z2325 u105 105) u125 125),Z3641⟩,⟨(R u12 Z566 12),(R u96 Z1640 96),Z2483,Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),Z1869,Z2837,Z4113⟩⟩,⟨⟨Z87,(R u85 Z1106 85),Z2053,Z3418⟩,⟨(R Z375 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2373 106),Z3703⟩,⟨Z654,(R (R Z1734 u33 33) u42 42),Z2610,Z4004⟩,⟨Z936,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4149⟩⟩,⟨⟨(R u65 Z129 65),(R Z1154 u151 151),(R u122 (R u106 Z2160 106) 122),Z3489⟩,⟨(R u1 Z421 1),(R u85 Z1481 85),Z2413,Z3811⟩,⟨(R u79 Z751 79),(R Z1791 u33 33),Z2692,(R Z4037 u90 90)⟩,⟨Z971,(R u37 Z1959 37),(R u57 Z2926 57),Z971⟩⟩,⟨⟨(R u12 Z161 12),Z1201,(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨(R u12 Z515 12),(R u96 Z1584 96),Z2439,Z3902⟩,⟨(R u12 Z790 12),Z1831,(R Z2776 u53 53),Z4061⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z3231,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1029,Z2016,Z3245⟩,⟨Z179,Z1214,(R (R Z2274 u76 76) u124 124),Z3606⟩,⟨Z528,(R u96 (R u79 Z1589 79) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3910 u114 114)⟩,⟨(R u79 Z807 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2811,(R Z4088 u114 114)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1065 85),Z2042,Z3323⟩,⟨Z300,(R u57 Z1245 57),(R u62 Z2343 62),Z3661⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 Z1653 96),(R u57 Z2490 57),Z3957⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,Z4129⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1112 85),Z2058,Z3427⟩,⟨Z401,(R (R Z1389 u89 89) u123 123),Z2387,Z3746⟩,⟨Z702,(R Z1761 u114 114),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4018⟩,⟨Z945,(R u37 Z1911 37),Z2893,Z4164⟩⟩,⟨⟨Z148,(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1551 u90 90) u126 126),(R u79 Z2418 79),Z3821⟩,⟨(R u79 Z764 79),Z1800,(R (R Z2699 u114 114) u124 124),(R Z4043 u90 90)⟩,⟨Z983,(R u37 Z1971 37),(R u62 (R u57 Z3111 57) 62),Z983⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1037,Z2022,(R Z3261 u125 125)⟩,⟨(R Z188 u76 76),(R u96 Z1219 96),(R u37 Z2284 37),Z3611⟩,⟨(R u79 Z551 79),(R u79 Z1596 79),Z2466,Z3917⟩,⟨(R u96 Z817 96),Z1861,Z2815,Z4102⟩⟩,⟨⟨(R u65 Z64 65),(R u85 (R Z1075 u69 69) 85),Z2046,Z3328⟩,⟨(R u79 Z334 79),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2351 u42 42),Z3668⟩,⟨Z618,(R u96 Z1657 96),Z2551,(R Z3984 u90 90)⟩,⟨Z903,(R u101 Z1892 101),Z2856,Z4136⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),Z2063,Z3447⟩,⟨Z405,(R u96 Z1425 96),Z2399,Z3755⟩,⟨Z715,Z1773,(R Z2643 u113 113),Z4025⟩,⟨Z957,(R u101 Z1934 101),Z2908,Z957⟩⟩,⟨⟨(R u12 Z152 12),Z1182,Z2203,Z3506⟩,⟨(R u12 Z471 12),(R (R Z1574 u15 15) u32 32),Z2425,Z3854⟩,⟨(R u79 Z772 79),Z1811,(R u62 Z2764 62),Z4052⟩,⟨Z990,(R u101 Z1985 101),(R u62 Z3166 62),Z990⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1041,Z2026,(R u96 Z3300 96)⟩,⟨Z284,Z1224,(R u101 Z2304 101),Z3633⟩,⟨(R u79 Z557 79),(R u96 Z1633 96),Z2476,Z3945⟩,⟨(R u21 (R u1 Z836 1) 21),Z1866,(R Z2829 u53 53),Z4107⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),Z2050,Z3376⟩,⟨(R u79 Z346 79),Z1341,(R u106 Z2366 106),Z3694⟩,⟨(R u79 Z647 79),Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3998⟩,⟨(R Z932 u114 114),(R u101 Z1898 101),Z2863,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),(R u122 (R u106 Z2155 106) 122),Z3473⟩,⟨(R u1 Z415 1),(R u21 Z1461 21),Z2409,Z3773⟩,⟨Z721,Z1785,Z2679,Z4030⟩,⟨Z968,(R u101 Z1940 101),(R u57 Z2923 57),Z968⟩⟩,⟨⟨(R u12 Z158 12),Z1194,(R (R Z2219 u105 105) u123 123),Z3522⟩,⟨(R u106 Z503 106),(R u96 Z1580 96),Z2429,Z3899⟩,⟨(R u79 Z776 79),Z1818,(R u62 Z2770 62),(R Z4057 u114 114)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1060 85),Z2031,Z3318⟩,⟨Z291,(R u96 Z1228 96),Z2329,Z3644⟩,⟨(R u12 Z567 12),(R u96 Z1643 96),Z2484,Z3952⟩,⟨(R u85 (R u65 Z862 65) 85),Z1870,Z2838,Z4124⟩⟩,⟨⟨Z88,(R u85 Z1107 85),Z2054,Z3420⟩,⟨(R Z376 u136 136),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2379 u126 126),Z3704⟩,⟨(R Z669 u69 69),(R (R Z1737 u33 33) u42 42),Z2613,Z4008⟩,⟨Z941,(R u37 Z1906 37),(R (R Z2882 u52 52) u184 184),Z4150⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),(R u106 (R Z2165 u105 105) 106),Z3491⟩,⟨(R Z429 u137 137),(R u85 Z1487 85),Z2414,Z3813⟩,⟨(R u79 Z752 79),Z1796,(R (R Z2694 u114 114) u124 124),(R Z4038 u90 90)⟩,⟨Z972,(R u37 Z1960 37),(R u57 Z2927 57),Z972⟩⟩,⟨⟨Z164,(R Z1203 u32 32),(R u106 Z2250 106),Z3546⟩,⟨(R u12 Z516 12),(R u96 (R u79 Z1585 79) 96),Z2444,Z3905⟩,⟨(R u12 Z795 12),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2795,Z4064⟩,⟨Z1018,(R u101 Z1999 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1031,Z2017,(R (R Z3258 u123 123) u125 125)⟩,⟨Z180,(R u96 Z1216 96),Z2276,Z3608⟩,⟨Z532,(R u79 Z1591 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u96 (R u79 Z811 79) 96),Z1850,Z2812,Z4090⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1066 85),Z2043,Z3325⟩,⟨(R u79 Z331 79),(R u57 Z1248 57),Z2344,Z3663⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 Z1654 96),(R (R Z2511 u33 33) u53 53),Z3960⟩,⟨Z898,(R u101 Z1889 101),Z2849,Z4132⟩⟩,⟨⟨(R u1 Z102 1),Z1128,Z2059,Z3428⟩,⟨Z402,(R (R Z1390 u89 89) u123 123),Z2388,Z3747⟩,⟨Z705,Z1765,Z2639,Z4021⟩,⟨Z946,(R u37 Z1913 37),Z2903,Z946⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3501⟩,⟨Z459,Z1553,Z2420,Z3823⟩,⟨(R u79 Z765 79),Z1801,(R u101 (R u85 Z2736 85) 101),(R Z4045 u90 90)⟩,⟨Z984,(R u37 Z1972 37),(R u62 (R u57 Z3112 57) 62),Z984⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1038,Z2023,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z191 u76 76),Z1220,(R u37 Z2285 37),Z3612⟩,⟨Z554,Z1597,Z2472,Z3942⟩,⟨Z818,Z1862,Z2823,Z4104⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1077 21),Z2047,Z3351⟩,⟨(R u79 Z335 79),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u106 Z2356 106),Z3670⟩,⟨(R (R Z639 u5 5) u15 15),(R u96 Z1658 96),Z2560,Z3986⟩,⟨Z906,(R u101 Z1894 101),Z2858,Z4137⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R u57 Z2076 57),Z3469⟩,⟨Z406,(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z2404 u15 15),Z3756⟩,⟨Z718,Z1774,(R (R Z2644 u113 113) u123 123),(R Z4026 u114 114)⟩,⟨Z959,(R u101 Z1935 101),Z2909,Z959⟩⟩,⟨⟨Z154,Z1188,Z2205,Z3517⟩,⟨(R u12 Z473 12),(R (R Z1576 u15 15) u32 32),(R u79 Z2426 79),Z3866⟩,⟨(R u79 Z773 79),Z1813,Z2765,Z4053⟩,⟨Z992,(R u101 Z1986 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z992⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1046 21),Z2028,(R u96 Z3310 96)⟩,⟨Z287,(R u96 Z1225 96),(R u101 Z2311 101),Z3635⟩,⟨Z558,(R u96 Z1634 96),Z2478,Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),Z1867,(R Z2830 u53 53),Z4109⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1104 85),Z2051,Z3415⟩,⟨(R Z349 u69 69),Z1352,(R u106 Z2368 106),Z3697⟩,⟨(R u79 Z648 79),Z1724,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4000⟩,⟨(R (R Z933 u90 90) u114 114),(R u101 Z1901 101),Z2869,(R Z4144 u114 114)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1143 21),(R u106 Z2156 106),Z3475⟩,⟨(R u1 Z417 1),(R (R Z1470 u30 30) u157 157),Z2411,Z3774⟩,⟨Z722,(R Z1787 u33 33),Z2680,Z4033⟩,⟨Z969,Z1957,(R u57 Z2924 57),Z969⟩⟩,⟨⟨(R u12 Z159 12),Z1195,(R (R Z2220 u105 105) u123 123),Z3524⟩,⟨(R (R Z506 u76 76) u90 90),(R u96 (R u79 Z1582 79) 96),Z2435,Z3900⟩,⟨Z777,Z1819,(R u62 Z2771 62),Z4058⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1996 101),Z3211,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1061 85),Z2033,Z3319⟩,⟨Z293,Z1231,(R u62 Z2332 62),Z3645⟩,⟨(R u12 Z570 12),(R u96 Z1645 96),Z2485,(R Z3953 u114 114)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),Z2839,(R Z4125 u114 114)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1108 85),Z2055,Z3422⟩,⟨(R Z377 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3706⟩,⟨Z671,(R u106 Z1749 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4010⟩,⟨Z942,(R u37 Z1907 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4153⟩⟩,⟨⟨Z139,(R u85 Z1157 85),Z2170,Z3495⟩,⟨(R u65 Z434 65),(R (R Z1496 u89 89) u125 125),(R u79 Z2415 79),Z3816⟩,⟨(R u79 Z754 79),Z1797,(R (R Z2695 u114 114) u124 124),(R Z4040 u90 90)⟩,⟨Z979,(R u37 Z1961 37),(R u57 Z2928 57),Z979⟩⟩,⟨⟨Z173,(R Z1204 u32 32),(R u106 Z2251 106),Z3548⟩,⟨(R u12 Z520 12),(R u96 Z1586 96),Z2450,Z3906⟩,⟨(R (R Z801 u15 15) u32 32),(R (R Z1840 u44 44) u164 164),(R (R Z2801 u114 114) u126 126),Z4080⟩,⟨Z1022,(R u101 Z2000 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
