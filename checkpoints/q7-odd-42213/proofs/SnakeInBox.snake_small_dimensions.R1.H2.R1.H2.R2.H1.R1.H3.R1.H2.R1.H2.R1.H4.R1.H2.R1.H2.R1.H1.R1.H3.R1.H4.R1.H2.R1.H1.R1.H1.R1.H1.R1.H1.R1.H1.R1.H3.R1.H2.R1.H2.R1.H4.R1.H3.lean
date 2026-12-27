import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301697636) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 1035941177349128326) (lf 62129789829168)) (node (lf 84122371432581) (lf 1532077) (lf 7583965261) (lf 3195163)) (node (lf 10268876933) (lf 132503030833297) (lf 6510321741) (lf 3252619)) (node (lf 12684845197) (lf 1548349) (lf 60480052543558) (lf 16644333688))) (node (node (lf 873787397950718084) (lf 88858040197222780681601030) (lf 1679555) (lf 6577340466)) (node (lf 96217938927759) (lf 11879686309) (lf 1008921229322190992) (lf 3195179)) (node (lf 87421443301523) (lf 32988906012708) (lf 123710025195735) (lf 15771762704)) (node (lf 122606218076311) (lf 516143) (lf 136904835915945) (lf 117659824472116))) (node (node (lf 7231862348606289805445) (lf 22542605918217) (lf 14832771277) (lf 7248511036)) (node (lf 114908697059465) (lf 7449468967) (lf 51682885648454) (lf 3342663)) (node (lf 6715326495144419672198) (lf 105015777091751) (lf 141302345490653) (lf 131951596797976)) (node (lf 1297089471455625232) (lf 565315) (lf 7584194661) (lf 131953610063926))) (node (node (lf 7305658333200028598407) (lf 128104447385737) (lf 14027448519) (lf 3293443)) (node (lf 10134659219) (lf 62125695688745) (lf 136354476007638) (lf 3318163)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 106993846205060452603936802) (lf 11275624488)) (node (lf 1368227) (lf 125357547602052) (lf 7584211047) (lf 16643981379)))) (node (node (node (node (lf 548871) (lf 15435915366) (lf 548871) (lf 548871)) (lf 8412490009117514285188) (lf 5436399625) (lf 141303419363537)) (node (lf 756683911430455428) (lf 1925295) (lf 6510223377) (lf 3326241)) (node (lf 810731505810817156) (lf 1080961229026328720) (lf 15101305051) (lf 10604380176)) (node (lf 14832279693) (lf 4094074925) (lf 128108608413863) (lf 13087604776))) (node (node (lf 4630585349) (lf 127005338443943) (lf 1925327) (lf 2039929)) (node (lf 113811198828687) (lf 12684992677) (lf 679955) (lf 3326251)) (node (lf 100615985504407) (lf 12685090997) (lf 123710025097375) (lf 10939990040)) (node (lf 105014031999119) (lf 105015642808479) (lf 136905372803241) (lf 12080472116))) (node (node (lf 4764803079) (lf 26391030841352) (lf 13758931085) (lf 770110)) (node (lf 7674566190327676371080) (lf 11879702695) (lf 122610110881991) (lf 3260747)) (node (lf 18143619768341) (lf 104465954168998) (lf 141302345474265) (lf 12080889908)) (node (lf 88521357598865) (lf 1614019) (lf 7584194605) (lf 15033172035))) (node (node (lf 2751537159) (lf 8560118009301034123428) (lf 14966972615) (lf 3211529)) (node (lf 1220629) (lf 3288702993) (lf 1794139) (lf 3309923)) (node (lf 7969822190145161560200) (lf 1116994424628641944) (lf 55531981545509) (lf 548899)) (node (lf 29139809902597) (lf 5302181895) (lf 7449927727) (lf 126458199326806)))) (node (node (node (node (lf 1204357) (lf 16107044971) (lf 1204357) (lf 1204357)) (lf 25841275035655) (lf 5369282568) (lf 9445818464107210014896)) (node (lf 11611021453) (lf 1417261) (lf 132506252353743) (lf 3260709)) (node (lf 30238247673863) (lf 3959873587) (lf 53332690034775) (lf 100065222246416)) (node (lf 990879889287708812) (lf 12685107381) (lf 1071984270166769830) (lf 126455112319016))) (node (node (lf 9463472261) (lf 100617059360903) (lf 1679437) (lf 16711884985)) (node (lf 26940249612297) (lf 15906218125) (lf 5570600981) (lf 3326257)) (node (lf 118209782161559) (lf 1499191) (lf 1008928926708908190) (lf 10201096216)) (node (lf 8191075032088930599054) (lf 4228358177) (lf 1117024664621449384) (lf 12214362166))) (node (node (lf 10134560903) (lf 92919941079177) (lf 5436465223) (lf 17249009888)) (node (lf 1204243) (lf 12819226791) (lf 999917878962077846) (lf 3211601)) (node (lf 17593863946260) (lf 101717107974313) (lf 141302345375905) (lf 14362591318)) (node (lf 15100813465) (lf 6778626117) (lf 132507057823949) (lf 15435874371))) (node (node (lf 22541666230281) (lf 8560118009301034107016) (lf 16040714383) (lf 3277077)) (node (lf 29138736029701) (lf 62125695639569) (lf 14967087323) (lf 3244397)) (node (lf 12550660251) (lf 4094124083) (lf 55531914428452) (lf 15033720928)) (node (lf 55528894275589) (lf 56630687948871) (lf 1080995317913600174) (lf 136353804124246)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 56627600613383) (lf 647235) (lf 9445818463007429755056)) (node (lf 13758734477) (lf 4094009381) (lf 123709085556881) (lf 3227943)) (node (lf 47832446984199) (lf 1482805) (lf 6510338127) (lf 123154966773776)) (node (lf 105014166282391) (lf 4228341815) (lf 136904835916005) (lf 136350717116456))) (node (node (lf 10000375941) (lf 8486322024707362447522) (lf 6241755205) (lf 7315628093)) (node (lf 1771031555610981269512) (lf 4228259887) (lf 5503483924) (lf 3350935)) (node (lf 100615985488007) (lf 34088551858214) (lf 53332622934096) (lf 125354526933016)) (node (lf 1318945) (lf 4161241120) (lf 876643) (lf 125356540198966))) (node (node (lf 13355835527) (lf 101716705222821) (lf 7449731143) (lf 3195139)) (node (lf 1812127763) (lf 16040583343) (lf 136904298930391) (lf 3342673)) (node (lf 101715631349911) (lf 136901614297257) (lf 9445746397716005126304) (lf 1294443)) (node (lf 319523) (lf 6778626117) (lf 1080994218402152620) (lf 1597547))) (node (node (lf 79790579942186610048679940) (lf 483375) (lf 7583965263) (lf 3227927)) (node (lf 10182836929063844724740) (lf 132503030849705) (lf 1810525) (lf 3244399)) (node (lf 981886983952621714) (lf 12819341499) (lf 1892455) (lf 1335403)) (node (lf 99517413531813) (lf 118211393151111) (lf 62129856946225) (lf 15772418144))))) (node (node (node (node (node (lf 155653) (lf 15772450916) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 1035945575395639430) (lf 62129789599792)) (node (lf 92918464454789) (lf 1925293) (lf 62128917192781) (lf 3277083)) (node (lf 12147957909) (lf 132503030800529) (lf 794717) (lf 3187075)) (node (lf 14832328845) (lf 4094124085) (lf 60480052543526) (lf 98967321215016))) (node (node (lf 1089541) (lf 88859811084653856798556166) (lf 1925325) (lf 2040037)) (node (lf 113810124972175) (lf 12685025453) (lf 1080978823360118928) (lf 3244331)) (node (lf 100615582834835) (lf 32988906012692) (lf 123710025195679) (lf 131951059927056)) (node (lf 105014032031887) (lf 4228341815) (lf 136905372803301) (lf 123157382692916))) (node (node (lf 1105927) (lf 26940786663433) (lf 15906513101) (lf 7449862207)) (node (lf 114908697043081) (lf 4228243471) (lf 51682885648406) (lf 3162443)) (node (lf 7895918115861830975622) (lf 105015777091735) (lf 141302345490649) (lf 136349643374616)) (node (lf 10805829785) (lf 581699) (lf 62129722662989) (lf 136351656640566))) (node (node (lf 1122313) (lf 101716705222793) (lf 14966989007) (lf 3318163)) (node (lf 10403094675) (lf 7583703087) (lf 123159866687640) (lf 3342687)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 1876069) (lf 12080021539)) (node (lf 1351717) (lf 1630279) (lf 7584211023) (lf 16644595832)))) (node (node (node (node (lf 548883) (lf 15772467302) (lf 548883) (lf 548883)) (lf 8412526040113556504708) (lf 5369282628) (lf 141303419314353)) (node (lf 756688309476966532) (lf 1532067) (lf 7583965201) (lf 3178789)) (node (lf 1237015) (lf 3691421747) (lf 15101305037) (lf 10939924496)) (node (lf 14832607381) (lf 499765) (lf 131407143297191) (lf 117659019165736))) (node (node (lf 2483200005) (lf 100616656707719) (lf 1794243) (lf 17249018073)) (node (lf 927837190414786694) (lf 11611185293) (lf 6107619411) (lf 3178801)) (node (lf 118208171548823) (lf 101716973625493) (lf 122610245099679) (lf 92369177608216)) (node (lf 122608365592727) (lf 105015844192430) (lf 1080992019110461608) (lf 15772057652))) (node (node (lf 2617434119) (lf 26391030824968) (lf 15906611405) (lf 7382745150)) (node (lf 7674638256168252850316) (lf 12819243183) (lf 119311441649815) (lf 3293515)) (node (lf 13745439023113) (lf 104465954168982) (lf 141302345474257) (lf 12215107638)) (node (lf 123705863954585) (lf 1630403) (lf 7315693645) (lf 15033983072))) (node (node (lf 22541666164741) (lf 8560081976655523119240) (lf 16040714439) (lf 3244303)) (node (lf 29138736029715) (lf 7583703085) (lf 6376104027) (lf 3342691)) (node (lf 155037179535378) (lf 1116994424494424216) (lf 59930162274341) (lf 1335363)) (node (lf 55528894308389) (lf 6912925767) (lf 110620845065368920025317422) (lf 14362173526)))) (node (node (node (node (lf 1335429) (lf 16108052592) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 5369266184) (lf 8892402629997261095088)) (node (lf 13758505101) (lf 3288703013) (lf 123709085573265) (lf 3309861)) (node (lf 47830433718279) (lf 3691405331) (lf 6510338139) (lf 9664225296)) (node (lf 990895282853200020) (lf 12685058221) (lf 127558852591782) (lf 11275165736))) (node (node (lf 10000343173) (lf 127005875364007) (lf 5436448837) (lf 141303956185273)) (node (lf 44532435656713) (lf 8707709976289488437388) (lf 6241689621) (lf 3227955)) (node (lf 100615985488019) (lf 34638307680295) (lf 1843297) (lf 13087473688)) (node (lf 8191210140627843104918) (lf 4228259873) (lf 1925227) (lf 13087719478))) (node (node (lf 11208302727) (lf 101716705222823) (lf 6376005711) (lf 17248944352)) (node (lf 1543675923) (lf 11745419407) (lf 122060287959190) (lf 3244369)) (node (lf 13745371906056) (lf 101717107974297) (lf 9445746397716005191888) (lf 15033679968)) (node (lf 15100813457) (lf 827461) (lf 132507057823917) (lf 15436636262))) (node (node (lf 1677860873) (lf 385069) (lf 8781650092566125265038) (lf 3293461)) (node (lf 1677893637) (lf 7583703057) (lf 14832853147) (lf 3309933)) (node (lf 14698143899) (lf 4228341811) (lf 59380406452260) (lf 15301640227)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 1076488969238724782) (lf 125359358771296)))) (node (node (node (lf 1597575) (lf 56628540203047) (lf 745551) (lf 811091)) (node (lf 918828891648401540) (lf 3020201997) (lf 132505178579089) (lf 3309863)) (node (lf 10256632912558071889926) (lf 33538661834773) (lf 6376087639) (lf 125353990062096)) (node (lf 122606352326807) (lf 516155) (lf 128108608659625) (lf 100067638165556))) (node (node (lf 13221601413) (lf 8486285992611741450374) (lf 7315497029) (lf 884828)) (node (lf 97316511015053) (lf 7449485359) (lf 6174572564) (lf 3211591)) (node (lf 118208171532423) (lf 34088551858198) (lf 53332622934048) (lf 126454038577176)) (node (lf 2214797329) (lf 4161142816) (lf 1941739) (lf 126456051843126))) (node (node (lf 11208417415) (lf 97318121808009) (lf 7449862223) (lf 3227907)) (node (lf 3422740499) (lf 16040452239) (lf 123709622509721) (lf 3211615)) (node (lf 119307280490633) (lf 136901614297241) (lf 9445746397715736690848) (lf 1925278)) (node (lf 417827) (lf 6778560517) (lf 1080994218401956012) (lf 1925315))) (node (node (lf 84122371432583) (lf 876603) (lf 62128917192783) (lf 3277079)) (node (lf 10268876947) (lf 132503030849681) (lf 6510321755) (lf 3285391)) (node (lf 10403094669) (lf 12685107355) (lf 61029808365607) (lf 1925283)) (node (lf 125905692598437) (lf 127007486173319) (lf 62129856716849) (lf 131956428636256))))) (node (node (node (node (node (lf 548869) (lf 131956697071716) (lf 548869) (lf 548869)) (lf 125905692565637) (lf 5436399685) (lf 62129655382064)) (node (lf 92919001325701) (lf 1433763) (lf 53331750395921) (lf 3326235)) (node (lf 99516071190661) (lf 797232803100295312) (lf 6510321741) (lf 3219847)) (node (lf 14832607387) (lf 499771) (lf 56631426072614) (lf 100066832859176))) (node (node (lf 1409359877) (lf 88859811120685952352403462) (lf 1695939) (lf 2039989)) (node (lf 96217938911367) (lf 11879686285) (lf 712787) (lf 3260715)) (node (lf 118207768879251) (lf 29140413874196) (lf 123710025162959) (lf 136349106503696)) (node (lf 122606218076303) (lf 4228309039) (lf 132506789388457) (lf 125356405981236))) (node (node (lf 1543577607) (lf 26391030841380) (lf 14832738501) (lf 901214)) (node (lf 114910844559501) (lf 7449600047) (lf 47834259308566) (lf 3195211)) (node (lf 7896026202252887867526) (lf 101717107859607) (lf 141302345490641) (lf 1335454)) (node (lf 10805829777) (lf 680003) (lf 62129722662957) (lf 14362001475))) (node (node (lf 22541666164743) (lf 128105521225897) (lf 16040730831) (lf 3326211)) (node (lf 10403111059) (lf 3288703017) (lf 136354006220952) (lf 3162467)) (node (lf 7969822190145161576596) (lf 833265998702641304) (lf 59930162520133) (lf 12080930868)) (node (lf 29140078370853) (lf 5839118407) (lf 7584210991) (lf 123159664394326)))) (node (node (node (node (lf 9518817198302440767492) (lf 131956831289446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 43985163288584) (lf 132506789224625)) (node (lf 9731940485) (lf 1925307) (lf 62128917192721) (lf 3195173)) (node (lf 30238247673875) (lf 3959857203) (lf 123160135155916) (lf 92368640737296)) (node (lf 14832607373) (lf 499757) (lf 130857454854342) (lf 123156577386536))) (node (node (lf 4630683653) (lf 127005875314855) (lf 1925339) (lf 17249018041)) (node (lf 927837191354310790) (lf 12684992653) (lf 5839151123) (lf 3211569)) (node (lf 100615582834823) (lf 12685058213) (lf 122609976598687) (lf 98966247473176)) (node (lf 122608365592719) (lf 105015844126878) (lf 1117020816129425576) (lf 131953475846196))) (node (node (lf 4764917767) (lf 97318121824421) (lf 8707854109071898083468) (lf 141303956250849)) (node (lf 7674638256168252850312) (lf 11879702671) (lf 122609976533143) (lf 3342667)) (node (lf 18143619768329) (lf 101167352037526) (lf 123709890896033) (lf 1294403)) (node (lf 123705863954577) (lf 1613893) (lf 7315693613) (lf 15301640259))) (node (node (lf 1677795333) (lf 8560118005452542083208) (lf 13893165199) (lf 3178773)) (node (lf 1677893651) (lf 3288670225) (lf 6241869907) (lf 3178861)) (node (lf 155037179789339) (lf 1531963) (lf 59380406698052) (lf 14362001443)) (node (lf 55528088969221) (lf 5839052807) (lf 132507192058063) (lf 15772336214)))) (node (node (node (node (lf 1597573) (lf 16643981419) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 630851) (lf 9445818464107209818288)) (node (lf 11610988677) (lf 4094042157) (lf 132505178595473) (lf 3326245)) (node (lf 47832447000599) (lf 3959840787) (lf 53332690001999) (lf 13087408144)) (node (lf 990895282853200012) (lf 103916332548268) (lf 130857387475110) (lf 15771959336))) (node (node (lf 11074084997) (lf 127005875298439) (lf 6241787981) (lf 141303956054201)) (node (lf 44533509398537) (lf 1433647) (lf 6174687300) (lf 3277107)) (node (lf 118208171532435) (lf 30239992635415) (lf 53332690051105) (lf 117657945423896)) (node (lf 8191210140627843104910) (lf 4094042145) (lf 893035) (lf 117659958689846))) (node (node (lf 13355786375) (lf 97318121824393) (lf 7449747535) (lf 3162371)) (node (lf 3422724115) (lf 16040452263) (lf 118761685827734) (lf 3260753)) (node (lf 17593863946248) (lf 136901614297269) (lf 8302034753247350751392) (lf 15302115428)) (node (lf 123705863905425) (lf 565253) (lf 132507057627309) (lf 876611))) (node (node (lf 2751602697) (lf 483373) (lf 1712209) (lf 3326229)) (node (lf 3556974613) (lf 91882494582086001678942224) (lf 14967070875) (lf 3342701)) (node (lf 12550627475) (lf 4228341787) (lf 15638241477) (lf 15302156388)) (node (lf 88255274378863047984037892) (lf 98531217821735768159698950) (lf 1974385) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 56628003266567) (lf 12175328519692063703106) (lf 811059)) (node (lf 1216014783430647814) (lf 7315234853) (lf 132506252353681) (lf 3326247)) (node (lf 10256777027746147745798) (lf 29140480991253) (lf 6376054863) (lf 126453501706256)) (node (lf 87421577519247) (lf 4228309039) (lf 136905372803303) (lf 12080144436))) (node (node (lf 11074183301) (lf 1384489) (lf 7315628109) (lf 884796)) (node (lf 114908697059469) (lf 4228243495) (lf 1761367) (lf 3227975)) (node (lf 118209782210711) (lf 30239925518358) (lf 53332622835744) (lf 10201423896)) (node (lf 6509830169) (lf 4026925088) (lf 1958123) (lf 12214689846))) (node (node (lf 13355901063) (lf 128104984289445) (lf 7449731087) (lf 3252619)) (node (lf 5570224147) (lf 1450033) (lf 136903762043033) (lf 3277151)) (node (lf 119309428007061) (lf 101716973658265) (lf 9445746396616225063072) (lf 16107421808)) (node (lf 811043) (lf 125907840311429) (lf 1067481769849749676) (lf 16107044931))) (node (node (lf 92918464454791) (lf 10994736881380318609442) (lf 53331750412305) (lf 3293463)) (node (lf 99516071190675) (lf 97318390276241) (lf 6510321755) (lf 3309935)) (node (lf 12684845205) (lf 12819325083) (lf 56631493189671) (lf 16107044899)) (node (lf 99517145063557) (lf 127008023044231) (lf 62129722499121) (lf 136354475212896))))) (node (node (node (node (node (lf 155655) (lf 136354743648356) (lf 155655) (lf 155655)) (lf 6641602578041397330052) (lf 4765294601) (lf 132507192107185)) (node (lf 92919001391241) (lf 1532079) (lf 7584096337) (lf 3211553)) (node (lf 12147925125) (lf 1080961229026328744) (lf 761933) (lf 83572547584016)) (node (lf 12684796045) (lf 4094124085) (lf 60480052314150) (lf 11274838056))) (node (node (lf 2483101701) (lf 100617059377319) (lf 1794255) (lf 1876149)) (node (lf 113810124955783) (lf 15906250925) (lf 745555) (lf 3309867)) (node (lf 87421443301511) (lf 32988905898004) (lf 123710025162911) (lf 10604445720)) (node (lf 122608365592731) (lf 105015911309471) (lf 136904835899561) (lf 126455917625396))) (node (node (lf 2617319431) (lf 22542538801160) (lf 15906480325) (lf 901182)) (node (lf 6493974569610265067656) (lf 4058562945784431820814) (lf 51682885550102) (lf 3244363)) (node (lf 1253401) (lf 855785096552431766) (lf 123709890961617) (lf 11275583528)) (node (lf 15100813471) (lf 811075) (lf 7584194637) (lf 14362894422))) (node (node (lf 1677795335) (lf 6789194545579406164104) (lf 14027448463) (lf 3350935)) (node (lf 84672462880915) (lf 62125695672361) (lf 136354476007576) (lf 3228003)) (node (lf 7969822190145161576584) (lf 1116994424628740264) (lf 59930162520101) (lf 12215148598)) (node (lf 55528357437477) (lf 6912860231) (lf 7449927759) (lf 125358687682646)))) (node (node (node (node (lf 1106053) (lf 136354877866086) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 4698177544) (lf 9445818464107210014928)) (node (lf 95117487743109) (lf 1053944579064430754) (lf 101553901350691461298487312) (lf 3227941)) (node (lf 47830433718291) (lf 3557187603) (lf 1826911) (lf 98965710602256)) (node (lf 846764701211852940) (lf 4094074925) (lf 130857454854310) (lf 125355600674856))) (node (node (lf 4630814725) (lf 127004935774343) (lf 1053962173398220994) (lf 16712016089)) (node (lf 1187857) (lf 15906349229) (lf 6241804309) (lf 3309873)) (node (lf 118207768879239) (lf 846777897163456660) (lf 1008928926708973774) (lf 100065759117336)) (node (lf 7010483411371519295630) (lf 4228358193) (lf 1117024664621465768) (lf 136351522422836))) (node (node (lf 4765048839) (lf 101716168335525) (lf 1695823) (lf 17249009904)) (node (lf 7674638256168252833928) (lf 16040468655) (lf 122060287959238) (lf 3178833)) (node (lf 18143619751945) (lf 104465886920854) (lf 141302345441489) (lf 1597598)) (node (lf 10805780625) (lf 630853) (lf 110016382146554406048989228) (lf 15302418532))) (node (node (lf 2751537157) (lf 8560118009301034123400) (lf 16040845519) (lf 3227925)) (node (lf 3556941843) (lf 7583703081) (lf 6376087635) (lf 3195245)) (node (lf 10671579283) (lf 4228358203) (lf 59380406698020) (lf 14362632278)) (node (lf 55528894341157) (lf 6912794631) (lf 132507192058031) (lf 131955757547606)))) (node (node (node (node (lf 1204359) (lf 16644923512) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 745549) (lf 9445818464106941382832)) (node (lf 13758472325) (lf 7315267629) (lf 132506252353741) (lf 3211559)) (node (lf 47832446984211) (lf 92484965266054652776169490) (lf 6510338135) (lf 117657408552976)) (node (lf 990895282853150860) (lf 1564735) (lf 132506789404901) (lf 131952670539816))) (node (node (lf 13221568645) (lf 6715398561535624495238) (lf 7315529805) (lf 1153058409375531192)) (node (lf 44533509529617) (lf 3288719399) (lf 6174687252) (lf 3309875)) (node (lf 118209782145171) (lf 34638307581975) (lf 53332689952801) (lf 123155503644696)) (node (lf 8191210140627843072142) (lf 4161241136) (lf 909419) (lf 123157516910646))) (node (node (lf 11208351879) (lf 128104984289447) (lf 6375989319) (lf 3187075)) (node (lf 5570207763) (lf 12819226767) (lf 122060220711062) (lf 3293521)) (node (lf 17593863929864) (lf 101717107875993) (lf 9445746397716005191840) (lf 15436333158)) (node (lf 303139) (lf 6778560517) (lf 130307497500845) (lf 1925187))) (node (node (lf 2751668233) (lf 876589) (lf 6510223439) (lf 3211543)) (node (lf 3556941829) (lf 97318524493969) (lf 122060556427418) (lf 3211631)) (node (lf 14698111123) (lf 279256166205636634) (lf 1062977070777794724) (lf 15436374118)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 62129856946257) (lf 15033262176)))) (node (node (node (lf 1597587) (lf 56628540137479) (lf 1695949) (lf 679987)) (node (lf 87420906365063) (lf 7315365933) (lf 1080987069898670284) (lf 3162411)) (node (lf 10256777044238822162438) (lf 33538661720085) (lf 12913153249393756520526) (lf 9664552976)) (node (lf 105014032031895) (lf 516151) (lf 132506789404841) (lf 13087703092))) (node (node (lf 13221666949) (lf 26940786663461) (lf 14027432133) (lf 753724)) (node (lf 97316511015049) (lf 3154436111) (lf 52232641372183) (lf 3293511)) (node (lf 118209782145159) (lf 34088551759894) (lf 53332488618016) (lf 15771828248)) (node (lf 6509830161) (lf 1597507) (lf 1941613) (lf 15772074038))) (node (node (lf 13356032135) (lf 101716168319113) (lf 4058707078566841466894) (lf 3260675)) (node (lf 3025491222364862709779) (lf 3288719401) (lf 136904298930329) (lf 3293535)) (node (lf 119309428007049) (lf 136901614280873) (lf 6913040483) (lf 16644292728)) (node (lf 1351843) (lf 112163408068740) (lf 1957999) (lf 16107724912))) (node (node (lf 92919001325703) (lf 1433773) (lf 6510223437) (lf 3326231)) (node (lf 12147925139) (lf 132503030833321) (lf 761947) (lf 3342703)) (node (lf 14832328853) (lf 104466222637210) (lf 61029808136231) (lf 16107462768)) (node (lf 125906229469349) (lf 963883583311200390) (lf 62129789829200) (lf 126459138850916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba40dc3eb0981 0x207608382030726 0x207e08381fd065d 0x63a410c4a50985) (w 0x15ca154c2a90556 0x11ca155c5c107a6 0x5e429481b700ba 0x5e614382cb059e)) (q (w 0xc8a411c4490135 0x209e185882581ea 0x20a6032806b0019 0x9f41d2820f0671) (w 0x197434586a303ea 0x3432a865b0cae 0x20b62f086469057 0x20be2948523085d))) (q (q (w 0xcea418c61f0985 0x129425b48338616 0x5bc07f818e906b 0x4840938020906f) (w 0x20ee0e581669073 0x1b1241ec55f0b01 0xd843cc483f8e0a 0x186c2b8484186ba)) (q (w 0x211629384d29087 0x1eba423c4a50971 0x2106420878306c6 0x7e40ff8803051d) (w 0xe7c324484983be 0x213611780609097 0x46a340c7050d01 0x70c0d7484f8cee)))) (q (q (q (w 0x214e33b811c90a3 0xc9242ac10302c1 0x9c01288578616 0xb0c15f833890b3) (w 0xb0e1cf83ba857f 0xeea42dc1c30361 0x198c33e485d872e 0x1a9c37086ca8cc7)) (q (w 0xd3233ec27d083a 0x1174322485f8456 0x21861cb834a88bb 0x1aa613e86670d51) (w 0x15c2431c22b068d 0x1c0433c48658c3a 0x219e0e1875e8cf3 0x21a63c183570f35))) (q (q (w 0x21a41ae83530f09 0x19fe333867e90d3 0x82435c2a1051d 0x1f0a3f1c7810fc6) (w 0xd1a436c35706c6 0x170439c486f844e 0x7440e1875290e3 0x21d629384d090e7)) (q (w 0x8243bc5270e8d 0x187c25c487981f6 0x1a9e353827c90f7 0x17ca43ec4f30aad) (w 0x5dc27b487f88d6 0x1d143a7802082ef 0x4ac09781250e9f 0x1f1c41c87509103))))) (q (q (q (q (w 0x1d9a41cc8810ede 0xcfa440c1e1069a 0xe7c1dc4883873e 0x221e1858322910b) (w 0xc8243cc10110f1 0x7ac18588898716 0x1e2c446c7b51117 0x18943d0836306b6)) (q (w 0x6da447c6230fce 0xe2c31f48918256 0x1cb41aa872e9127 0xd6c1b0879a912b) (w 0xe7c19c4895912a 0xc8244cc30b112f 0x4040b4489b83d6 0x227e27a852e913b))) (q (q (w 0x22860db81af08d2 0xc8a451c5170981 0x20fc37b48a58c3e 0x22a62f588a7883a) (w 0x1c1a455c5171095 0x1c0432d48ad80ea 0x22c600686a3115f 0x107400688af0d8d)) (q (w 0x22ce1858320915f 0xce245ac61d0671 0x7ac2b848b78616 0x6c41be83aa9173) (w 0x199c33248bb836e 0x12d430d856c8ccb 0x22f600080f88ccf 0x1c9a45fc13d0e4d)))) (q (q (q (w 0x7ac12248c18266 0x231625284c09187 0x224a463c4870a79 0x189439688c98a06) (w 0x1ee42e087c09197 0x233e243853e919b 0xa9c30748d1837a 0x183c2ee88d38c2e)) (q (w 0x235e1c583bc91ab 0x104246cc2ef0491 0x237603b88db890e 0xe2c46fc5c90c79) (w 0x238e2fc863c91c3 0x1042472c52b09a5 0x16fc31e48e780ee 0x23ae243860491d3))) (q (q (w 0x12d2476c3d30975 0xce430f88ef87a6 0x188c3d248f1873e 0x197432d800c91e7) (w 0x23de31187e691eb 0x83412348f983d6 0x185c22185dc91f7 0xf4c20744438c22)) (q (w 0x23f60de81568bbb 0x177247fc1710365 0x143c269490180ee 0x241603b840e9207) (w 0x2412483c3d30f49 0x1aa437f490987c6 0x243608581509217 0x18ea487c3d30f71)))))) (q (q (q (q (q (w 0x189448349118876 0x244e28188930c46 0x224c48989090f05 0x187c25a49158a06) (w 0x8b43cd839f0672 0x224c489820d122a 0x232e46586250a06 0x9f2489c3970c8d)) (q (w 0x224c3c148b19162 0x245e243840a922b 0x1072351c6a304f9 0xe4414746c78d8e) (w 0xf4c20543918726 0x22a48dc4871233 0x13e40cb491d806a 0x248604882b2923f))) (q (q (w 0x20a2491c08d032d 0x12d232dc65d0cb6 0x1954006465d8a02 0x1dc12346558cae) (w 0x20a607a81568caf 0x55a492c3e31145 0x1294492492780ee 0x24a625288a2924b)) (q (w 0x131a495c1150989 0x4440aa492d8216 0x24c60b9842e925f 0xffa499c5170a75) (w 0xe6c48549358796 0x191432482c50bd6 0x24de185833c9217 0x14f249cc1eb048d)))) (q (q (q (w 0x1c0c345493b8bf6 0x24fe30f84c4927b 0x18ea4a0c07702a9 0x3c40ab49438b82) (w 0x251e1c588e8928b 0x32a4a4c05f1269 0xc04065494b8122 0x253e03b8938929b)) (q (w 0x127a4a8c16f01cd 0x254e06380cd0126 0xeb24aac0810191 0x1f020bac16f02ea) (w 0x1c6a4abc84b1236 0x236c031807512a6 0x1d724a9c533100a 0x25660e1891b9236))) (q (q (w 0x25664ac88990f71 0x83449288990f69 0x2576106889892b7 0x21e643c81c302c9) (w 0x21e24afc0e30361 0x70c0db48798256 0x133423483fe92c3 0x20fc36d49638796)) (q (w 0x2344aa483f883a 0xdee1bd839492ab 0xef24b2c2d30155 0x21e43a4496785da) (w 0x17c1e581e10c5a 0x232446584dd0c4a 0x21e449287a090f3 0xaac3f348799192))))) (q (q (q (q (w 0x189443c49258fde 0x24a44ad87a090f3 0x189431b84dd07c6 0x17c0f0823706c6) (w 0x256e43c88cb0b12 0x1e8449288f90f15 0x23e626e83e31252 0x23e2492c5e50c89)) (q (w 0x10a420f846111aa 0x188c31284dd07fe 0xf2c116835b0c6e 0x232c2c5858900be) (w 0x189447c496990f2 0xffc23086170c46 0x22421ffc3cb09ba 0x254c4ab891b0a1e))) (q (q (w 0x250c3d2489192b2 0x224448dc7ad11f3 0x223c1fb89150a06 0x189431184431252) (w 0xf8c10683ff0c6e 0x17c168850305a6 0x9fc14482c90452 0x232c43c896912b6)) (q (w 0x24c21ffc5890b16 0x20bc0db81b308da 0x4a41a548798796 0x18742b7488f86b6) (w 0xb4c0564891864a 0x232e03b8248815b 0x1602498c4cf0f41 0x15624a9c4c50c36)))) (q (q (q (w 0x284066495789f2 0x256e2f0864492b3 0x25a613f82810759 0x9f40fb893d0d3d) (w 0x25ae29084ce927b 0x161a4b6c13709a9 0x157c2c1496f8bc2 0x17402f834c92e3)) (q (w 0x25d60f1832e92e7 0x19f24bbc46b0be1 0x16124bcc5e70bd2 0x13e42a9497b8c36) (w 0x25fe029816692fb 0x16024c0c5e112e1 0x178430049838bc2 0x1eac4178748930b))) (q (q (w 0x241c25c482f8f3e 0x4c44404987894a 0x1244292855a9313 0x2636285855c9317) (w 0x263e29085090aad 0x16524c8c5c10c79 0x17042b9499387c6 0x265e2c4834c932b)) (q (w 0xcc0b2499989aa 0x167431b499b82ce 0x40c197499d8c9a 0x26862458412933f) (w 0x131a4d1c3e30b25 0x5c41bf49a587d6 0xcc01a832e86ff 0x25d60748974934f))))))) (q (q (q (q (q (q (w 0x13124d4c3eb0fdd 0xb2c43549ab87d6 0x26b602a859290d7 0x324d7c5950b5d) (w 0x1d420946658cca 0x26ce094875a9363 0xd324dac0530699 0xfac2c349b7846a)) (q (w 0x26ee05081b69373 0xd324dec2d50691 0x180a4dfc34b05a2 0x1c8a4e0c48b0bc2) (w 0x6da4e1c2ef05da 0xea44e2c34705a6 0x27262458604938f 0x16124e5c49d019d))) (q (q (w 0x273e1f589cd8abe 0x1d7a4e8c2a1060d 0x28c23949d38252 0x14c02b80c693ab) (w 0x2626198898893af 0x1024ecc50f0aad 0x4a40b249db879a 0x208e01d882293bb)) (q (w 0x2592056c0570159 0x78411c496580ae 0x17ce2de85f28473 0xf7a200c3cb0801) (w 0xf241f043df8792 0x8de0f0823687c3 0x100a11dc1e10475 0x16f42f844038796)))) (q (q (q (w 0x176e2dd85da8be3 0x8222ecc5bb0bb1 0x77c103420983be 0x82e0ef820a840f) (w 0x21aa43fc5bd10fd 0x16f44bb486b83be 0x173e2da85ce92ef 0x892110c1d90441)) (q (w 0x764111422583b2 0xc5e0ed83168447 0x7ca1fac3c307e9 0x16dc2f541f383ae) (w 0x15862dc85608bd7 0x7da0fac1d703e9 0x73c4aa41f783ae 0x21e60e3887892ab))) (q (q (w 0x25e222ec51d08b9 0xb340bc49798b6e 0x20ae0eb882a82f3 0x32330c6610019) (w 0x197c00646598cb2 0x197e34f827c801b 0x9f234fc6a104f9 0x1acc18b427d8d4a)) (q (w 0x1a9635a83168d43 0x107218bc6b7062d 0x1b1420e46b38d86 0x1ade364841c8d6b) (w 0x1072361c6cb0839 0x1b9c2b0441d8d9a 0x1b2637585608d8b 0x1582365c6e90ac1))))) (q (q (q (q (w 0x1c0c32f45618dca 0x1ace38186b28cbf 0x1a322b0c7030ac1 0x1c14377468d8e0a) (w 0x196638286588d9b 0x1ad234fc7050d3d 0x1c0433746b58e0a 0x1a3e380868e8cdf)) (q (w 0x1af234cc7010d31 0x1c0435046bd8e02 0x1b1638086c48d43 0x1b52348c6fb0d21) (w 0x1bec00646d58df6 0x9f637d827c801b 0x19ca35bc6fb0d6d 0x1b8435f46738dc2))) (q (q (w 0x1b5e37086d68d7f 0x198236fc6e10dbd 0x1b8436146618dc2 0x1a5635c86948d87) (w 0x1a72342c6b90d09 0x1ae433a469d8d72 0x1a2635c86888ceb 0x82358c6b90d61)) (q (w 0x109401046b98fb6 0xf261e48020884b 0x82370c7d90041 0xf2c01043bf877e) (w 0x108621080208797 0x82215c42b0041 0x1f3c01046e58f12 0x1ba63ef80208dcf)))) (q (q (q (w 0x82375c7c70041 0x1f4c01046ef8f66 0x1c0639980208df7 0x82381c7cb0041) (w 0x1c5401047058f3e 0x7e00f842e8043 0x10ba00ac015085d 0x1dec35c401b8036)) (q (w 0x1ae63bc86e0885f 0x1b221dfc76b077d 0x77436546c983ba 0x15860ee85608d97) (w 0x1b92362c1dd0d89 0x1dd437346e18ec2 0x1b9e3bf86e88dcb 0x1bba374c76f0dd5))) (q (q (w 0x1ddc37d46eb8ece 0x1bee39487008ddf 0x1c12380c7710e05 0x1c2c01047038eca) (w 0x5e600b81788043 0xc82382c1eb1121 0x1c560f5870b90ca 0x1cce187830d1161)) (q (w 0x1e26193832303d2 0x1f8a104c0350411 0x205c00a801b003e 0x4b409187e28f3f) (w 0x1f1e11685928f67 0x1f2e2e884970c1d 0x1f3e17985c11391 0x23d23e9c3eb0f4d)))))) (q (q (q (q (q (w 0x130c26384ad07da 0x1eb42f087a68987 0x1f6e17983ba8fb3 0xd323efc22d0b1d) (w 0x191a448c13f13ae 0x129c45749d78bbe 0x121c20949df8952 0x278e0f1857093c3)) (q (w 0x12d4074861b065e 0x21ec19149e58976 0x84c10c88b090f7 0x27a609e834a93cf) (w 0x19224f5c10d11e9 0x120c20e49ed8a26 0x3640b549ef88f6 0x27ce10b897093e3))) (q (q (w 0x27d60aa83370491 0xef24fbc5b10b1d 0x16dc30049f985de 0x75c12249fb8b6a) (w 0x4d407341d983b2 0x27fe07f816f13fb 0x19ea500c08d0dca 0x12c08fc11f001a)) (q (w 0x55412480f301da 0xcea501c1d902ae 0x129c25b4a058292 0x4340768150940f) (w 0x282e189833a9413 0x3a425c4a0d821a 0x284627d84b4941f 0x284e27d85130a75)))) (q (q (q (w 0xcea50ac5690c41 0x25d42b84a178c3e 0x196c3514a198972 0x161232dc39d13ea) (w 0x1dc1254a1b842e 0x287e2af8982943b 0x104c125856b0c09 0x33a510c077090e)) (q (w 0xf4c2094a23811a 0x17fa513c077144b 0x27aa514c5b50b6e 0x17042b649eb8222) (w 0xf041e387cd1457 0x28be281853e945b 0x18ea518c5b50c79 0xaca519c5c10a06))) (q (q (w 0x41c0cb82030896 0x1b94500828f002a 0x28c050817302e2 0x1dd40db81b3013e) (w 0x276a500c9ff1006 0x12d44e886e501d2 0x2ec166809f096e 0x19450081b713be)) (q (w 0x4f40e2806300d6 0x1ee43aa8a0313fe 0x14ec28785f5047a 0x76423d848d0e36) (w 0xef41c0853f0906 0x196a05dc3bb072e 0xe141c680bb1412 0x6f451983bd0776))))) (q (q (q (q (w 0x27ec0ec8a2d0a06 0xc4431040bb85de 0x11ee29684d083b3 0x2ec3f382ef1441) (w 0xae415d86468177 0xf141e084b48907 0x5540258246891b 0xb42b9465b80ca)) (q (w 0x276e35986ce93a3 0x27ee1e183c11209 0x1a8a500c5b90add 0x28261b98a038d42) (w 0xcfa510c61d0b09 0x18ea51ac2b9056e 0x1df433e4a378b6a 0x191c2ef86150fba))) (q (q (w 0xb741d783850ca2 0x16fc2e582950906 0x14cc31f85130c76 0x114c23a8a370176) (w 0xa5432040bb8a7e 0x172c1ec86668efb 0x28ee1c2863e9473 0x14ea05dc1bd0175)) (q (w 0x2ee05d8a3d837a 0x25c251fc04d0b09 0x55a520c2bb056e 0x15ba521c06b01e6) (w 0xf644ef4a458abe 0x291e24684b70976 0x292622b845b0b01 0x15b251fc04b147d)))) (q (q (q (w 0x7b44e84a4b8abe 0x1b1c07688f493a3 0x293e2db8644949b 0x15b2528c39b0c91) (w 0x140420e4a53887a 0x4443328a5589f6 0x28fa52bc155021a 0x17342b94a598abe)) (q (w 0x14f422a864494b7 0x280252fc51914bb 0xa5431e4a018b6a 0xe6c1dc4a618b9a) (w 0x29962b3862094c7 0x104a533c6390ae5 0x140c05d4a698912 0x29ae01582468177))) (q (q (w 0x29b607680dd096d 0x198434781f70cb5 0x29b451d86a70d46 0x1f343b988010632) (w 0xb7c4a081bd1486 0x1b9232dc1bd05ca 0x29b600a801f0036 0x196a3bec2970ef9)) (q (w 0x92a05dc0bb0a06 0xeea32dc1ed00d6 0xe5c3244a6f8742 0x29ce09e834e94e3) (w 0x199a53ac50f09a1 0x29d253bc433086e 0x27405c4a7587c6 0x16d402589de813b)))))))) (q (q (q (q (q (q (q (w 0x554124848d096a 0x104c53b84770cce 0x92c0eb815701e6 0x140c05d807707a6) (w 0x29e628c86488173 0x29ee2da85b90ad9 0x32a05cc1bd0171 0x244a53ec0a3092a)) (q (w 0x8341a74a7f8bbe 0x9243dc810b1503 0x27d61cb89f502aa 0x83412282991279) (w 0x4f44fa834f00d6 0xe7c1d087b90eaa 0xef41dd839706de 0x200405d8319037a))) (q (q (w 0x18ea05cc0b90ee6 0x1bcc2e740bb886e 0x27d614f893d8d86 0x1b1a541c6ff0bd5) (w 0xe344584a858d7a 0x277c52b84b49163 0x11fc207804d023e 0x290c51383d308ee)) (q (w 0x1dc0aa815701a6 0x1f9c3f587c50eda 0xe1453140b98172 0xb7c17286a68edb) (w 0x17bc119858e94af 0x5400d86e88467 0x2e2531c7ed003e 0x129c25a40b9837a)))) (q (q (q (w 0x2a261eb840e950f 0x161247dc1e311f5 0x85c2af89f308b2 0x42c1f184d09517) (w 0x2a3e04680ca951b 0x296a548c4530a75 0x210c25a4a5b83ce 0x2a4e10882489087)) (q (w 0x1b0a05cc6250171 0x1b1a54ac5190a26 0x284254bc5190a26 0x140c2464a11894e) (w 0x2a6e11f85709533 0xd3254ec55f1435 0x118424f4a9f841a 0x2a8e281853a9543))) (q (q (w 0x14f2552c4850a7d 0xe0431f4aa78912 0x32a555c9e51553 0xe341de4aad85f6) (w 0x163416a8236955f 0x24c0cb4ab18b26 0xbec05080ca9567 0x2ade23285f0956b)) (q (w 0xeea55cc69503e5 0x172c2b64abb9482 0x1a3c0f94abd87a2 0x2a46548853e957f) (w 0x2b061ce821b0671 0x19844f5821f0679 0x1602561c6a70d46 0x102a562c45508a2))))) (q (q (q (q (w 0xef2563c3c30782 0x89c1a44ac985d2 0x2b3614e81f29597 0x12ea567c5330ca1) (w 0x18f2568c3db01e6 0x1744b14ad38716 0x197c37685ce92c7 0x2b5e085834695ab)) (q (w 0x6cc0d882d70155 0x32256cc4270a46 0x17043004adb8312 0x2b7e1e98aaa95bb) (w 0x136c570c12b1089 0x2b962df857695c7 0x134a4d6c0531359 0x162c11d4ae78262))) (q (q (w 0x5a216ac05f05aa 0x4c426a4ae98102 0x134c234840095d7 0x49c0b34aed89aa) (w 0x2bc603d81c915df 0x5a2579c0510dc1 0x206a57ac16500a2 0x404370497b92f6)) (q (w 0xffc2c74af781f6 0xea444743ff8b1a 0x2bee1f5892895f3 0x2bf623b86750839) (w 0x2bfe080808102c1 0x1b824dec2d91379 0x1b82580c1330272 0x11d430a4b0381fe)))) (q (q (q (w 0x16641ff4b058b7e 0x43c08986648b33 0x130e363841d0986 0x178c1f2845d08bd) (w 0x117e34786c688bb 0xfac2084b0783e6 0x2c2e1e985709613 0xb2411d4b0d8abe)) (q (w 0x2c0e0838b02961f 0x66e0cd81a10321 0x6861c6877d0779 0x2c4627584ef096d) (w 0x2c4e1e283c31255 0xf041e280f50971 0x2c5e1cf833a962b 0x227258cc38b1321))) (q (q (w 0x6f40a84b1b810a 0xf041e1840e963b 0x2c860e88556963f 0x1882471c8e30c8d) (w 0xf1c1e28b238616 0xf041e18916964b 0xf1c1e0856c922f 0x2ca60e98554964f)) (q (w 0xcba595c0a9036d 0x228a0ffc35d03fe 0x1f22451c3c50786 0x18c2074b2d9532) (w 0x18c23a840c965f 0x4ac29381630aaa 0xf041e181d10e9a 0xf041e28a0f09b6)))))) (q (q (q (q (q (w 0x2cc60e5874c881b 0x2cce1e283c30989 0x2cd61e083c3165d 0x1e1c1ae8b230f39) (w 0x123a59bc3c7078a 0x3e42fa86710daa 0x2c00284190c9e 0x1d41b38319082a)) (q (w 0x103c5638b37047a 0x51c31483c10786 0x102a59bc7b10a66 0x58459b855908ea) (w 0xf041e18847166a 0x130442380e90a1e 0x42c1e083c50786 0x10343e28b311666))) (q (q (w 0x13e4246440d965a 0x2cde126858e9663 0x6da206cb310819 0x13143e2446788ce) (w 0x2cae2948b2a9673 0x1cc43138b150f39 0x53c31c88849677 0x123425c840f0ada)) (q (w 0xf1c1e083c50786 0x10343988b3b0f9a 0x70c3a6440d8f62 0x65c0188162967b) (w 0x124c2ad4b3f8202 0x134c23484d49683 0x211626c88449687 0x2d160e4808702c1)))) (q (q (q (w 0xeea5a3c6250f39 0x2c945a34b4985da 0x2d1e287884a964b 0x10343f08b250f61) (w 0x11d427c8554881b 0x133c02e84d28f63 0x2d2e2858556964b 0x20b25a6c38b104d)) (q (w 0x136426a4b4f873e 0x2d461fe859300b6 0x2c5a5a9c1c70aad 0xf0c4c14b558616) (w 0x7440b44983878e 0x2d66039815496af 0xf041e28a0f02c5 0x2d7623a853896b7))) (q (q (w 0x21f25afc4970aa9 0x7442ae44f589ea 0x49407e80e690fb 0x2d8e085816296c3) (w 0x2d961e083c5141d 0x237a5b3c39f076d 0x71c2aa48df871a 0x4545aa4b698a16)) (q (w 0xbcc245860296d7 0x2dbe15785da96db 0x180a5b8c50909ed 0x4ac2694b7385de) (w 0x126c04980ce96eb 0x2de6046818e96ef 0x12d25bdc401099d 0xe5c1a74b7d8a06))))) (q (q (q (q (w 0x12240e7871296ff 0x2d6c1e083c30816 0x2d6a389c40d0262 0x4c438987c903a2) (w 0x58a389cb35081a 0x1314074810b167a 0xf041e283c30972 0x1c4e38987c5166a)) (q (w 0x2ce259ac1d102c9 0xf141e1810b0262 0x15625adc40d1673 0x136c5964b8188ea) (w 0x1d424747138e26 0xd5c32787870bea 0x18c23a81610ab2 0x19ec36a8b1f158e))) (q (q (w 0x1304074850f0236 0x74425c8b31098a 0x1c4c3e289290f92 0x241e284190786) (w 0xcc420a83c10016 0x188c2068b5b028e 0x105653883468013 0x58220cc05f0801)) (q (w 0x2cf45ad8063141e 0x1b561e083c5163e 0x1e1c389c38b0e29 0x10341e086d506ae) (w 0xd3236ac0090f9a 0x2ce44df4b2d845a 0x15c40f1832f0722 0xf043eb876b16ca)))) (q (q (q (w 0xd4c00487cd078e 0x2620686d50f3a 0xeda36ac05515d5 0x1552575c39705ba) (w 0x7440b04b318a1e 0x1b5e36b869a9673 0x17f4135859f0fb9 0x9ae206822d05ba)) (q (w 0x28241dc83711405 0xcc400587d50ed2 0x2459d400b881a 0x1da64c187dc8bfb) (w 0x2994005814f081d 0x15c42c0829d0582 0x17f43e689cd164e 0x12e458a83c70786))) (q (q (w 0x2439883c50782 0x53c13583bc8017 0x27ec58f878700c6 0x15b40f18639158e) (w 0x12e424683c70ae2 0x2439883c50782 0x1f32005c00b0fa2 0x2c543ce800b0c4e)) (q (w 0x1cc2005c0090e62 0xee2135c00913f6 0x27c42645fd8716 0x24c0c847d587fa) (w 0xbe4137484d8a16 0x129426249838452 0x10f4275841c93f7 0xe8c1d2867c9407))))))) (q (q (q (q (q (q (w 0x161416082209413 0x6fc3844ac78b02 0x2cf60de87269677 0x2d6e07780f70cc9) (w 0x1bea5b2c5030c7d 0x1cfc00a801b003e 0x257e070895e9707 0x20c608a88310675)) (q (w 0xc8a5c2c379051d 0xe3c31f47338e66 0x2e262708164970f 0x2e2e09884db09a1) (w 0x2b525c6c59b0f8d 0x18f421e8a65053a 0x13c2624ad58c7e 0x22225c7c119067a))) (q (q (w 0x26aa0edc1d703b6 0xfac2c24889894a 0x2e4e27c863e9723 0x75c3138b0b0ee5) (w 0x4fc42f41d783ba 0x12740ea80cc83bb 0x217e03881568ee7 0x102a3eac07d0fa9)) (q (w 0x145c3224b958876 0x2e662e7863c972f 0x20d25cdc35d1689 0x122429f4b9d8a06) (w 0x163c2358934973f 0x4b403f81609743 0x75c0ed87629747 0x76e100857683af)))) (q (q (q (w 0x14e23b1c4e102c5 0x118c2ae4ba58a2e 0x2ea621a8604974f 0x2eae11683570699) (w 0x2eb60ea849d0ab5 0x1b2a004c0090e61 0xf1c36246cb878e 0x1b261e386c88d8b)) (q (w 0x222b0c3c70ac1 0x2c5400447319626 0x1f5609d87d49627 0x21324c1c59f1305) (w 0x16d4501484d83a6 0x2c561ab8ba29407 0x2bb251cc5071471 0x109c0bc4aed802e))) (q (q (w 0x2e8e0dd8b4882f3 0x29da22ec51d08b9 0x141c05d4a77886a 0x117623c845c975f) (w 0x22b245cc55f1171 0x7c419248ad80ee 0x2ece25288ee9763 0x29525dac2170679)) (q (w 0x75c47784b916b6 0x12b408784c4976f 0x13942ab4bb987d6 0xdbc1b883389777) (w 0xae445a8582977b 0xfac2c048b58576 0x2f0608a8152977f 0x882536c80314d9))))) (q (q (q (q (w 0x8ac1364bc3808e 0xfc44574bc580fe 0x75c41084c1021e 0xf442e1856c915f) (w 0xc4c19e4bc78c36 0x244425a4bc9822e 0xb44584bcb8a0e 0x75c25b84b50c7e)) (q (w 0x195433680f89163 0xa4c0fb4bcd83ae 0x2ba60828ae8979f 0x2f4609280fd02c9) (w 0x2f325d3cba70aad 0x2f4e08a81170232 0x12dc25d83d513bd 0x2f560eb86390b8e))) (q (q (w 0x2f5e24b850b0ab1 0x13b627684ef0a71 0x2f6615b82c10c05 0x2b225edc38d0c7d) (w 0xab45c24ac98376 0x216c0c8819305ae 0x12c08e42ad8366 0x13425c2c33b0672)) (q (w 0x13425eec05b00be 0x6c25efc05100aa 0x147433e4be1839a 0x20925f1c1d70a36) (w 0x124c00a4825861a 0x10d429d4be58932 0x75c4854be78a7a 0x25e60eb89789217)))) (q (q (q (w 0x279a3c4c1d70f11 0x75c32a49e783ae 0x360eb800c8cab 0x277a32cc1d70cb1) (w 0x75c33249df83ae 0x23d60eb88f48ccb 0x1a9a330c1d70cc1 0x75c35446a783ae)) (q (w 0x1a8e0eb86a28d53 0x1a7a32fc1d70cbd 0x75c13e469f83ae 0x291e0eb8a4684fb) (w 0x19f208fc1d7023d 0x75c52b467d83ae 0x29360eb8a4c94af 0x2b0a4f5c1d713d5))) (q (q (w 0x75c2614ac383ae 0x28260eb8a088987 0x2b52399c1d70e65 0x75c5ad4ad583ae) (w 0x16842d387fe83af 0x3ec08087e296b7 0x198434d822297d3 0x2fb633086a697d7)) (q (w 0x163a5f7c3ef0b09 0x1e2a5f8c22d0b36 0x184a5f9c7e703d6 0x19843494bf58be6) (w 0x21c0b34bf783ea 0x1a8c34c822097f3 0x2ff6243860297f7 0x1ecc3f1807f02cd)))))) (q (q (q (q (q (w 0x6c38047b39636 0x2ffe3fc801f002a 0xc82600c6650839 0x18741c5839b15aa) (w 0x4dc2694ad58c36 0x30160f583249807 0x301e137803504d1 0xac615882af032d)) (q (w 0x58a604c353137d 0x2fda605c12f17be 0x2fde19083230056 0x17fa606c2050aed) (w 0x303e2f1864508a6 0xf4c25c831f0ae5 0x8742f485869823 0x1b1c0eb86c507da))) (q (q (w 0x130210ec67d083a 0x1b22609c51d07ca 0x30561f583ed03ae 0x1cca427c659109d) (w 0xc9c08980270526 0xc82399c15102ae 0xff42c941ef83de 0x34c5e64c17845e)) (q (w 0x145428886c69833 0x307615d85ea9837 0x300260fc3590695 0x277c25c4c21879e) (w 0x308e3eb85b31472 0x16524c9c20d1325 0x8342ca4c25845a 0x239c4c988ca984f)))) (q (q (q (w 0x8342c74c298b7a 0x30b60988baa9857 0x92a617c5771005 0x97459b4c3183d6) (w 0x17c2c6425d8b7a 0x165259bc5bd0b1e 0x30ce2de823512e6 0x165261ac1030e7d)) (q (w 0x4c41a64c37926a 0x30ee07d81649873 0x30f60b380e102d1 0x30fe091812d085d) (w 0x2ff2620c217116d 0x25e43234c438bc2 0x18fc31d829f070e 0x31163eb84b5079e))) (q (q (w 0x1d6a623c5e115b9 0x14340cb4c49827a 0x313607a81529897 0x26e2627c3490f7d) (w 0x1f5c2d98be30426 0x2f524dcc5e10c8a 0x92c10c87ab063e 0x2e0c03b88cb0c4e)) (q (w 0xdbc4dc8a6309b6 0x156c2ac84f90c7e 0x172423a850f08a6 0x261430186450b8e) (w 0x10a421185e1105a 0x200c3eb85b3085a 0x19f24dcc7951026 0x4ac3ad4bd58b92))))) (q (q (q (q (w 0x314e10b824898a3 0xd1a62ac3870d4d 0x1cfa62bc7bf1892 0x13c47a49b39366) (w 0x16f42c64c598d8e 0x3176465879498b7 0x16f42c7820d045a 0x3186293875a98bf)) (q (w 0x24aa631c20d1195 0x582632c33d0c3e 0x30fc1a54c678202 0x3f4082842e987f) (w 0x17402c896098d3 0x16c02b896098d7 0x31be1e9880298db 0x183a4bfc05b12fd))) (q (q (w 0xffc3fc864d093a 0x24d2638c5bb0b7a 0x13e43ad85550a4e 0xdac1c581d50c7e) (w 0xc1424e84290f56 0x31ce1448283060e 0x31d621484bd1269 0xd4c63bcc5f0e7d)) (q (w 0xc1c63882dd18e6 0x2cdc11b8283060a 0x31ce2de858f0512 0x1cfc0ea813102cd) (w 0x24d41248c5f00c6 0x2cdc106823718e6 0x1e5416e84290b1e 0xa2414183050b7a)))) (q (q (q (w 0x17402c88ba98e7 0x1fb426d8c7698f3 0x163c59b823718ea 0xb742de8c5b18e6) (w 0xf4c6174b378512 0x78c617c5bb079a 0x183c23a82450816 0x1e5416e85bb0ca2)) (q (w 0xc141838c71166e 0xa2410683e30506 0x2cde62d85bd0b1e 0x58c08080fb0795) (w 0x5d40734c5b839e 0xf2c07d834f02eb 0x1dec0988c5b0102 0x16241448283060a))) (q (q (w 0x1eaa2c4c3fd166e 0x200c16e80b91862 0x156c0e6875a98e3 0x1dc63887f918c2) (w 0xc143ca85890e7e 0x2cdc2cb860d0c16 0x12f41448283060e 0x136c480873e8b13)) (q (w 0x31c603b8c7098e7 0x11fc23b89df16f9 0x103c205806900de 0x162463987f907a6) (w 0x1e543eb85b307c6 0xc1c59b85971006 0x27922c4c2890506 0xedc1e983810a06))))))))) (q (q (q (q (q (q (q (q (w 0x1eac1a9834b072e 0x1cfc098824503d6 0x12f440182dd18e2 0x10bc056895496fb) (w 0x136c5c5896d0a4e 0x8d430683050852 0x16541068b7d0ff2 0xc1c2cb85bd0b12)) (q (w 0x1e5459b82890506 0x2b4465873e815b 0x16f42c48595041a 0x3002056c79505ba) (w 0x114c1e8851b021e 0x241402184c1098a 0xf8c49a84a511ce 0x196c124820d0b2a))) (q (q (w 0x16cc21485bd00ee 0x1fb43ca82dd0fae 0x2cdc2cb8803015a 0xf461448283060e) (w 0x13122c4c5dd1005 0x114c600465b909e 0x102c069843509d6 0x12e425a84c1098a)) (q (w 0x1f5c2d984a507a6 0x24d4021858900de 0x200c3ca842907c6 0x35453245898fda) (w 0xe0431e8bcd12ab 0xf4c25c80e9065e 0x1a43d584a506a6 0x9240f1802703d6)))) (q (q (q (w 0x16242ca820d048a 0x2b43f683d10e7e 0x1e5416e87d70b7a 0xc1c59b85971006) (w 0x2f32056c2890506 0xc4c58b43d18fae 0xf424b6c1170b13 0x129425c896d0e26)) (q (w 0x1dc037806907a6 0x136c28187f887a3 0xc140e7810302c6 0x1eac47882890506) (w 0x8dc122805b03d6 0xf443f68595041a 0x16f403180770e7e 0x200c05687bf05ba))) (q (q (w 0xa0c1838b370b2e 0x9221e8c7950512 0x16f41e888f1984e 0x16221e8c79505ba) (w 0x1f5c25c8bcd1832 0x103c034806f120a 0x2b43df879507a6 0x165c40183d107c6)) (q (w 0x2cdc1448283060e 0x15c412088968b13 0x25b61e9861f0c36 0x103c4b687130b11) (w 0x1efc1e983d107c6 0x2cdc2cb8803015a 0x1e541448283060e 0xf461f18918815b))))) (q (q (q (q (w 0xf2a2c4c5bd0fbd 0x6cc2c680e3020e 0x6e4085832f0eb6 0x2d9c1dd833f0702) (w 0x94c12683ab073e 0x1dec2de820d045e 0x2b416e828d0512 0x285c49547138662)) (q (w 0x1c4c2c74919822a 0x30ac45b47138b7a 0xe7c38987ab0b7a 0xff448c87ec8e27) (w 0x3fc08183cb0e7e 0xcbc1f1877b103e 0x9742ca838b0f56 0xe0413282570b7a))) (q (q (w 0xb740568713076e 0x136449a425d873e 0x97462487be8e27 0x1efc2c48265165a) (w 0x24d23bdc0ad04ba 0x1654132877b1866 0x9743df822d0b12 0x97605684290b7a)) (q (w 0x105612e850f0829 0x10543bdc84b0f7d 0x258c28780ad04ca 0x17c2c7805f04ba) (w 0x2d1c12e44158b7a 0x1624132899892db 0x24d4264896d0f7e 0x2b42148963082a)))) (q (q (q (w 0x16f4612425d84ba 0x10544b687be882b 0x1c82056c25d015a 0x202a12ec8130606) (w 0xe7c05684c9905a 0xc0c416881292db 0x2666056880b0e42 0x285e1ab8129068d)) (q (w 0x2cde2f083eb12a5 0x313a5bec0ad1016 0x78c12c83210616 0x208c04683de84b3) (w 0x18fc07484f9032e 0x15dc1e68395108e 0xef41cb81b904b2 0xa34141838b076e))) (q (q (w 0xc6416e85bb0846 0x1574181864e984b 0x65c26d8823018a 0x13e407487f90e7e) (w 0x18fc43d8b6501ea 0x9642bb83cd072a 0xedc1de83970372 0xb742dd828d0506)) (q (w 0x30943f6838b0632 0xe7c3df40c58c52 0x309604f840084b3 0x1efc627ca730eb5) (w 0xe2c1db839716ce 0x24341a74c7185ba 0x1efc1cb83b101ea 0x17145fd4c73873e)))))) (q (q (q (q (q (w 0x17844c2811312e2 0x1c84181881316fa 0x1cfc63983bd0376 0xe843df875b142e) (w 0xb742d9839b073e 0xe5c056880b047a 0x31ce1c583b696fb 0x1fb45bec2dd16fa)) (q (w 0x316062880318e2 0xd22638c1fd085d 0x2bac5b387bf06a2 0x2bae06287ab05ba) (w 0x10ba63ac6271005 0xd3440f81330272 0x17a45f14c7786a2 0x1efc1cf884b0c8e))) (q (q (w 0x1f5c2d9875b18ee 0xcfa63bc0ad1016 0x28e463b4c7b897e 0xe043d5838d070a) (w 0x31f608589aa98ef 0x31d43f68c7715d5 0x15ba575c0c50f56 0x58263fc299053e)) (q (w 0x32061ae81030256 0x1c840dd873f0eb6 0x6e44b688130606 0x1eac16e839f0776) (w 0x774638826c9907 0xd441a6813706a2 0x3143d58c830f7e 0x31241a64c7195d6)))) (q (q (q (w 0x1f40dd87209893 0x3fc081842f0e7e 0xeec1c089a7065e 0x31243df839f076e) (w 0x2bac638826304b6 0x31616e80c50f56 0x200a0d3c1a70325 0xe40c942638c46)) (q (w 0x224c21784f9032a 0x4cc09c8199033e 0xd341ca87ab075a 0xa0c1ac86250692) (w 0x1eaa0ccc28d0512 0x6643df8625169a 0x2d9a0ccc0c5102e 0x4a41d64aeb8716))) (q (q (w 0xa341448349069a 0x2bac3d54c4986c6 0x31243df82dd0c4a 0x31440b81990e7e) (w 0x66610b88c2818b 0x664624c6250f55 0xc3418789e698e3 0x321646487aa9907)) (q (w 0x1fb25aec4f916b9 0x2b440584dd15f6 0x32265138802990f 0x200c247855f1589) (w 0x10cc47a85770da6 0x8640f1802f079a 0x239c124824b081e 0x1f5c2dd80771772))))) (q (q (q (q (w 0x2b440583eb05ba 0x322e31387aa8da7 0x78c06980db064a 0xf4c61788f51006) (w 0x1044205806900de 0x1b1c35a86d1091e 0x304c2608bcb0a36 0x16cc1f584a513f6)) (q (w 0x3236056880b0fae 0x1a7c35a84ff17b5 0x123c32386d10736 0x104c1f3857f175e) (w 0x84c0f18c2f081e 0x1cfc03b82490496 0x16cc64687ed09b6 0x202c3fc82dd0fae))) (q (q (w 0x2c945bd4c8d815a 0x2b42148c61164b 0xe2c0f4832096f7 0xd4c51f884f0f56) (w 0x187c30d84ad068e 0x212c26083970f7e 0x202c3eb8649098e 0x22ea647c73f015a)) (q (w 0x5940b18353017e 0x18fc1c587ab0206 0x323c287855509f2 0x1d6c0e48307093a) (w 0xa0c182873f0f2a 0x85c44b4c8f8512 0x4a44d587bf0c3e 0x1d6c39f8c8f0216)))) (q (q (q (w 0x2dec3f683eb0da6 0x1fe464680ad1016 0xc1405783070bea 0x3143ca82890506) (w 0x85c51088968da7 0x32361c6867c9443 0x864069802b023d 0x924125815502ae)) (q (w 0x323e0de807718a6 0x1eaa648c3d31171 0xedc1a683530716 0x323c39f8c5116fe) (w 0x1b4c3eb82dd097a 0x2b440580c50f2a 0x214e32c885296ff 0x1a40378c938626))) (q (q (w 0xe7c629833f112e 0x323c5bf87bf042e 0x202c3ca87d7097a 0xb7436980c5015a) (w 0x323e0f4824a96ff 0x213c1a9806f0f56 0x32563df87d70e7e 0x55c125802b0985)) (q (w 0x32540de807717ce 0x19141cb85e7068e 0x19240858a3f0f7e 0x288430d84ab095a) (w 0x145c1f5881b098e 0x16cc3698b7f0fda 0x2b440582dd0fae 0xd3a062c0c50f2a))))))) (q (q (q (q (q (q (w 0xfac4bd46d38216 0x2dfe07d842e92f7 0x325607d81211689 0x18ea64bc68f0d45) (w 0xe2c6454c9989fe 0x327616e83b71937 0x1fb464fc3eb1189 0x1eac03b8c309943)) (q (w 0xb741ad83550e7e 0x168c40187951947 0x3141448283060e 0x7344ab8bb2994b) (w 0x12f4650850f0eb6 0x200c306860b060a 0xa2414183070b46 0x1836056880b018a))) (q (q (w 0x24b4455834d0f7d 0x2b440583eb0a2e 0x1efc652860d0ff2 0x183630687f91156) (w 0x2e403b88290f55 0x30e439f492d837a 0x200c3ca8ca3125a 0xa2414183070b46)) (q (w 0x24b630687ed018a 0xb744968c710f7d 0x200c3ca80ad1016 0xa2414183070b46) (w 0x4c41a3492d818a 0x6641d687bf06b6 0x18945d687ab0a4e 0x2b440582dd051a)))) (q (q (q (w 0x168c40183050f2a 0x182c49687f909b2 0x3141448283060e 0x30c20ccc60d0fda) (w 0x1dc2d1880305ba 0xc1c3ca81990e7e 0x312406282890506 0x200c16e8c468333)) (q (w 0x6642d488130b4e 0x666056880b018a 0x18361cb839f18ad 0xeea496c13d09ad) (w 0x100463c89578372 0x2b416e84290512 0x2eb626b839f0662 0x2eb462bc50f0c91))) (q (q (w 0x85c19f4bad873e 0x25b40dd825c98e3 0x1cfc63887950776 0xb745d6810b0256) (w 0x1d6c1cf80ad1016 0x2b464d85ac84bb 0x66416e83b7018a 0x6641cb8c4e8333)) (q (w 0xeb20ccc25d0f7e 0x9941a68349027a 0x31414682890332 0x22220ccc25d0f7e) (w 0x2f2c4bc425d8216 0xe341c286470a36 0xd3c1cb83b70c92 0xb743eb84a518fa))))) (q (q (q (q (w 0x6643f680ad1016 0x25b61cb8c7284cb 0x2b5a5d6c0ef109d 0x26641834ad7872e) (w 0xa0c1448309015e 0xc2613287bf073e 0x200c5be8c7716cd 0x1fb406282dd0b4a)) (q (w 0xc2413287bf0332 0x288463d8648818b 0x1e54184c217073e 0x202c13287bf018a) (w 0x3160cc87ed015a 0x66602982550475 0x15da12ac6a90dfd 0x1572132c257049a))) (q (q (w 0x58c56d85770c16 0x1dc0f1873f03aa 0xc141248245093a 0x15c1ef82650f2a) (w 0x108c141800f00b6 0x66410682dd0b76 0x182e14480ad018a 0xef431f81b9123d)) (q (w 0xe541ef803f0716 0x31d413288230f56 0x200c305823b0606 0x108c14682890506) (w 0x2b406282dd0b76 0x273c5bd87ec8c17 0x834056880b0c16 0x25f425a460b818a)))) (q (q (q (w 0x256c1e6850f0c9e 0x200c30d847504ca 0x17844b885830c06 0xa0c3058813060e) (w 0x83416e85bb0512 0x2b44058629018a 0x3d44d9834a8c17 0xe2c1db887b072e)) (q (w 0x1eac1e688990f7e 0x16ec4018c7504ca 0x314129820d05ba 0x208e16e88d684cb) (w 0x247e26d83eb0fd9 0x1efc074890d0695 0xe5c1cf87ab065e 0xef41dd88230702))) (q (q (w 0x6ec126825305ba 0x182c4e6891f0e7e 0x178440983030e42 0x314106826512e2) (w 0x3172132c0ad1016 0x99416e80c5041a 0x13043218c9c84cb 0x27342c384a51006)) (q (w 0x1cfc26d891f0fda 0x314106860b04ca 0x9963fc80ad1016 0x182e13286271909) (w 0x19a40df81bd00f1 0x11fc32c83bd0826 0x7c44ef84a90716 0xf4c1f78571176e)))))) (q (q (q (q (q (w 0xb743eb85b3047a 0x27344b884590abe 0x202c305880304ca 0x1e54062820d015a) (w 0x31410682dd1186 0x23b203cc60b1006 0x200c19780e90a06 0x1e43d582650c16)) (q (w 0x936062824d04a6 0x994126838116c9 0x1cfc1a98854849b 0x3140cc81b9037a) (w 0x14ea334c289015a 0xdbc3548a550c86 0x19a41de83bb058a 0x8e4122805b03ce))) (q (q (w 0x1eac12687950476 0x1f5c2d9828900f2 0x27344b8845905ba 0x202c305880304ca) (w 0x1e6062820d015a 0x205a126c1bd1869 0x202a132c0790c4a 0x31410680ad139e)) (q (w 0x1e440b86231006 0x19a646487f88c17 0x18dc30587ed09b2 0x94c12b8079102e) (w 0x94e13287ab018a 0x95e03c8623102d 0x1fe432689811025 0x94c12b88031192)))) (q (q (q (w 0x2b440582650f56 0x1e440b80c5041a 0x168c648880284a7 0x1e440b80ad1016) (w 0xa2414183070f2a 0x30bc25d425784a6 0x183c24e87f90a06 0xc1c18285bb0b7a)) (q (w 0x8ec0078319040e 0x94c05680c50512 0x81e07a82570506 0x205c103864d0cd1) (w 0xa0c129830700f2 0x2bc43ad42078512 0xc1432687f9190e 0xa0c183835b0476))) (q (q (w 0x31414482530472 0x99603c8817015a 0x200c305c5031765 0x137431187f90fda) (w 0x9943078637093a 0x95c103873f06b6 0xc1c18285bb0b7a 0xa2412982390506)) (q (w 0x1e440b80ad018a 0x1e603c88171892 0x188c3d58b191005 0x1e430888130c4a) (w 0x3212056c5bb0b7a 0xf4c42340c58c4a 0x226211cc0f5040f 0x264463a4253842e))))) (q (q (q (q (w 0x189458c87aa84af 0x1fe4326881304cb 0x2b613180ad018a 0x1e52062c3971059) (w 0x204c2d483d31172 0x287a131c80b015a 0x3d443d430587d6 0x189413187aa8cd3)) (q (w 0x204c2d188030b3a 0x170c33e40ad815a 0x99440142638b8a 0x1002056c623015a) (w 0x13440db826580b2 0x205e1e984b88b8b 0x542268c4d10fd9 0x140c56f4823821a))) (q (q (w 0x54c06e86209173 0xf5c47a80eb061e 0x2b342b640dd8826 0x27c217490d8ae2) (w 0x25f60568ace923f 0x10441f183eb09a1 0x305c05588ba89a3 0x1efc08a87ed0eb6)) (q (w 0x42c268880b0b12 0x1c8403981bb02aa 0x15142a8854f093a 0xa242de861308ea) (w 0x134603c85bb0852 0x1cc0aa8a5901b9 0x1a8c34f86ad05ea 0x16cc3b683bd0906)))) (q (q (q (w 0x18f42e6855f0fae 0xf4c43d40dd8716 0x15461c5854581ea 0x28342f48a6117d9) (w 0x16cc1cf86470776 0x2c1a2c4c76d0fae 0x15b42b883e70b9a 0xf4c55584ff0816)) (q (w 0x19c2c487bf06a2 0x1f5c2d98a2500da 0x1eac2af8abd047a 0x53c1f38c228d5b) (w 0x104c205806d00ce 0x7ca4c0c6ad07a6 0x19842e689998d26 0xf4c079856d0ae2))) (q (q (w 0x5540ab80d314b2 0x26ce401855f0fae 0x162424786d7158d 0x1b403980670812) (w 0x26cc2af8ac5157a 0x13fc54345899006 0x13024d9c3d30daf 0x28961f584ab0a36)) (q (w 0x123c36889b30d69 0x260456285890376 0x200c2af8abd0aa2 0x13442cf85a51016) (w 0x1fe43eb85b3047a 0x34c5f644d19026 0xe3402783a10056 0x92c3b6815502ae)))))))) (q (q (q (q (q (q (q (w 0x6ec1de88cb0776 0x1274473872105da 0x1dc3eb85b308ea 0x260632f86ec8b13) (w 0x10f414b85cf0906 0x16cc31f863d077a 0xc3c08f4a618eda 0x209c0a98323150f)) (q (w 0xfbc1f580f507aa 0x1dc3eb88e70826 0x279e4f385849557 0xf540f2861d061e) (w 0x20941938323080a 0x1f5c2d980f50cd2 0x322c3ca838b1556 0x184c05685790b5a))) (q (q (w 0x1cfc3fc87950b12 0x16ec2de881300f2 0x2b3e52b83bc9557 0x1afc1068a571195) (w 0x16f425e83f50b2a 0x2b6e1f1880b0b66 0x2c1e0f382e50495 0x2b6c48584bf0fd9)) (q (w 0x24042d9804d08a2 0x2c1c3b68155144e 0x184c40585971006 0x16f440980790b12) (w 0x322256dc0770b76 0x1e4309880b0b2e 0x204c2c485bb0b7a 0x276c2474b7b8ff2)))) (q (q (q (w 0x26cc482845113b7 0x29dc3eb85b307a6 0x200c56d81bb16f6 0x184c555880b0b2e) (w 0x1fe426887950b12 0x1e42dd85bd12fa 0x2b1a268c73f1026 0x157c52c84bf022a)) (q (w 0x43c076815292fb 0x7b41ed85709557 0x8641f989cc95b7 0x2df628e86c696f7) (w 0x1c825dbc51d0839 0x6f40dd87f9093a 0x16f42c48614982f 0x1b1a2c4c0790b76))) (q (q (w 0x14f427e850508ae 0x23d42c487f90a7e 0x55c02680d3005a 0x239c03b841302aa) (w 0x305c23a87d70b66 0x1e42dd85bd0c2a 0x11d406e86ac8b13 0x200c2cf880b182e)) (q (w 0x18542c487950b4a 0x16ec2de80790c22 0x37639f84d11026 0x1922268c39b0c8d) (w 0x29dc33e858989d6 0x18ec1c283b10bca 0x26443008605181e 0x237c3eb85b30b82))))) (q (q (q (q (w 0x18f42fb8c288d5b 0xbbc32486450762 0x30a260bc0dd0e7e 0x308e06e873f05de) (w 0x18ec1d885f70c8d 0x11d42ac84f90c7e 0x305c2878c231853 0x202a60bc0dd0372)) (q (w 0x6e43568c171372 0x3743ca82ef0bea 0x202c2d88c5e9373 0x17d42b185c1130a) (w 0x31d405680dd0e7e 0xe2c1cf87ab0f7e 0x193c4dc83bd0776 0x1e543fc85f505de))) (q (q (w 0x195a2d8c0ad01ba 0x178c3014657842e 0x1dc20949b988a6 0x27ba611c435182f) (w 0xe6c1d0853f0d52 0xeec509829f0a06 0x1f5c2d981bd077a 0x922617c0dd0e7e)) (q (w 0x85447a4c35857a 0xbbc6174c498d46 0x30be06e87950b62 0x16c461782ef11d5) (w 0x18122d8c0dd0f2a 0xbbc1db48eb85de 0x313e275863a985f 0x317608781130cc9)))) (q (q (q (w 0x317e33e83870c79 0x1052638c5050cf9 0x256c260880b07c6 0x31de2d880dd0956) (w 0x130422e8bc70cf9 0x10545f883e31006 0xe6c63b895b1016 0x3743eb85b30b7a)) (q (w 0xd441a54bc78b62 0x31ee14a867c98ef 0xe843df88df178d 0x23d25e3c0dd1096) (w 0x2f1c3244c7d804a 0x321602e8934978f 0x10a41168415068e 0xe2c1a887aa990f))) (q (q (w 0x2fc440189910c1a 0x16f44ad880b045a 0x2f1c3f680dd0b62 0x1eaa12cc2590c92) (w 0x1cfc06e882704ae 0x10bc074892284af 0x13e430d87d50972 0x1f3c31d8a2b0e42)) (q (w 0x3742d885c107a6 0x1eac0e389ff18ea 0x95e12b83810716 0x1922306c2eb076d) (w 0xa5c2ff425984b2 0x6f42fe47d58c06 0x248e0b583768bfb 0x14fa5e3c40109ad)))))) (q (q (q (q (q (w 0x11c6324c898a02 0x202a645c1150092 0x19941f183f3082a 0x52407680f313f6) (w 0x10562d8873f0fae 0x105441a84f91775 0x147428d8bcb083a 0x17d43eb85b30c9e)) (q (w 0x2b406e82590a1e 0x10560dc87ed094a 0x146c5e58c59067d 0x12943eb85b3073e) (w 0x3b412c8457022a 0x31d262cc73f01e6 0x37412c8c4f0b82 0x129462c892a9937))) (q (q (w 0xdd40b64c598e7e 0x1994506831301be 0x322c014841d0d0a 0x211c41a8bc10a0e) (w 0x454495845718b2 0x1f5c2d984150f7e 0x326c25287f904b2 0x15ca1bac73f0fda)) (q (w 0x1074259869503e6 0x16cc28e88df0c76 0x9642d8823d0fae 0x3742e0873f01e6) (w 0x189c4018a391936 0x23d45be4bc18f56 0x141c08781130052 0x211c41a815102ae)))) (q (q (q (w 0x16cc64d83751782 0x1cfc3f682590fae 0x1a7c34b43758f56 0x13c1118311108f) (w 0x191c19f833b0bca 0xe7c46f8919105a 0x3742d8823d0b66 0x2df63df81150e7e)) (q (w 0x1fb45be84150ff1 0x10d42ff44158e7e 0x1cca5bec5c70c76 0xe2c1de82e301ea) (w 0x1cfc3f687d70b66 0xdd620a837501ba 0x2cb463b80c51015 0x16c406e8351027a))) (q (q (w 0xe7c12b84c8882b 0x3743ad84150f7e 0x102a12bc3750ff2 0x117a1bac45308ae) (w 0x18740fa880b1492 0x1efc191832717e2 0x209c07a866907aa 0x18f427588030b8e)) (q (w 0xe2c46f863f1322 0x1cfc3eb85b30b7a 0x1eac12c85b1047a 0x88a12bc0dd04ae) (w 0x1db4638445f908e 0x16cc0de88df11a2 0x144c06e873f0fae 0x179412b82590a32))))) (q (q (q (q (w 0x10543df839f0c8e 0x96428b87ed0eb6 0x1a9a20ac0dd04ae 0x2a54264c3a10736) (w 0x16cc32188e116fa 0x95c06e82590fae 0x1eac2fe84150f56 0x37639f8257082a)) (q (w 0xd2a12bc965036d 0x105606e825986a6 0x200c17786ad0775 0x202c5d586270f2a) (w 0x4a420a8397105a 0x218220ac0dd0eb6 0x9622d8c0dd06a6 0x17f606e82598252))) (q (q (w 0x9245e588a71839 0x31a4106816100c6 0x15e461984a5069a 0x3741a987d70b66) (w 0x8ec02988548d5b 0x1ab41a680dd0512 0x72c09483530f2a 0x273463a46ad81ba)) (q (w 0x202c1f5834d041a 0x10541a986ad165a 0x192428d851d0c8e 0x3743ad81290b62) (w 0xd2c57083ac882b 0x10543f684db0262 0x374146828906a6 0x171c5d4863a882b)))) (q (q (q (w 0x16cc1db838517c6 0x191c2f288df0fae 0xe142838be28b63 0x16c42fc863d0c76) (w 0x1f5c2d988df0bca 0x9c47a45b18c8e 0x2f2412282490232 0x17ac60e82c1067e)) (q (w 0x16cc36386b50dee 0x12945e546ad8fae 0x116c18486ad0e67 0x212c2d8851b0c8e) (w 0x16c620a87bf073e 0x2e6c0b0807f0155 0x3741ae84290512 0xa2406e88bb0206))) (q (q (w 0x2140fe82668d5b 0x49c19f842f041a 0xd74356810b0242 0x1d6c0e585b10f2a) (w 0x143c1cf80dd00f2 0x16c620a87bf1096 0x37426d89031095 0x10543df85b10fda)) (q (w 0x105462880dc882b 0x37220ac5b10fda 0xf5433245b18206 0x266c5ef842e8d5b) (w 0x37239fc0dd02ce 0x40406e484781f6 0x149c6358b8a90ab 0x2b8606e83970eb6))))))) (q (q (q (q (q (q (w 0x10725cdc09b032d 0x19142f18ba989fe 0xe841cd8be30d52 0x2eae3eb85b3076e) (w 0x1914323839b17c5 0x237c5d582e30bf2 0x18fc21e87d70b66 0x7942644bab8c7a)) (q (w 0xbb403a83b70496 0x1dcc046891e9783 0x1b0c0b78bc10e42 0x13fc6098193032e) (w 0x16cc0af815d094a 0x10f427c80790fae 0x72c1c5863d0c7e 0x37420a87ab0eb6))) (q (q (w 0xe5c54082488ee7 0x309c2d6491f876e 0xecc53085631272 0x184c2aa850f0c92) (w 0xbb4390849d126a 0x211c0b18063123e 0x16ec21485bd085e 0xe2c31f84f900f2)) (q (w 0x1d6c0e58129097a 0x37405684150f56 0x1e22423c7951026 0x1f5c2d9832703ca) (w 0x58c03d8b9a9273 0xedc1d0893901d2 0x13e406e84230506 0x1ec0b149398086)))) (q (q (q (w 0xbb43c4872101d2 0x10c49c82e50906 0x18fc3eb85b3108e 0x1d6c0e581290716) (w 0x1e543b984150f56 0x2cfc40980dd06ae 0x13e41ab87950ee6 0x72c094838b0c7e)) (q (w 0x37420a87ab0eb6 0x1db456747739026 0x1a245e081c1108f 0x13fc609841d0d86) (w 0x51c3eb85b3094a 0x18f431f843d01ba 0x1fe420a87ab0716 0x8345c849398f2a))) (q (q (w 0x2b546438a171016 0x3742d983970742 0x2c22530c75b097a 0x17ac0e080b70162) (w 0x191c1dc83b70576 0x1b0c34486fd14c2 0x129427f8c13083a 0x10f40a387d70b66)) (q (w 0x2eac3b9863d0c7e 0xe543d5838b01ba 0x1fe420a8283051a 0xbb41db40b19272) (w 0xd5c57087210f2a 0x1cfc217864f093a 0x318460185570aaa 0x136c09881d1167e))))) (q (q (q (q (w 0xe5406e80b10fda 0x18fc27c8283051a 0x1fe420a87ab0716 0x12c0eb40b1815a) (w 0xcec323845b1406 0xe7c44c884b110e 0x18fc05887bf0616 0x1eac3eb838b0c7a)) (q (w 0x161a058c7f9082a 0x17f220ac347041a 0x1d6c42587bf14e2 0x19222fec0b10a2e) (w 0x31c239fc0b10a2e 0x18fc27e88e10bc6 0x1cfc1d0838b172e 0x17f43d587d70b66))) (q (q (w 0x1dce058851714a2 0x10bc42a80810ec5 0x6fc390816f013e 0x2c429980dd015a) (w 0x1fe6509867c8ec7 0x2c43eb85b30712 0x12ac40d890a90ab 0x21541de82e50cfa)) (q (w 0x1d8c29e8be708ee 0xe5c1d081b70366 0x14cc29787d70b66 0x294425e842d0852) (w 0x1e543b980b10a2e 0x1c52297c5fd0f56 0x14bc39f45fd87a6 0x372297c0dd0252)))) (q (q (q (w 0x14bc3bd47158386 0x2c428b875b0e2a 0x8344bd880a8a5f 0xd5c25e8a17190e) (w 0x2c428b8a7101ba 0x1d8e45580b08e7f 0x1d8c3df873f0eb5 0x1d4208452f8a5e)) (q (w 0x1d8e0428c668e7f 0x160a3b9c5051549 0x10ba42ac2bd058a 0x1c84029808113fe) (w 0x6fc12681610eb6 0x93605880dd0372 0xd2c1a683970772 0x1fb406e813106a6))) (q (q (w 0x13b420e49398a5e 0x178c21e86c90c42 0x2ff429c86050bc2 0x16cc19081eb090e) (w 0x23d2276c0b10fae 0x83412281e900d2 0x13b4187834f123e 0x1f5c2d986a90d46)) (q (w 0x14bc3f680dd0262 0x1eac52882ef072e 0x912276c3a11272 0x794276491f9502) (w 0x37409882ef123e 0x1eac1cb852f0fda 0xd5c1a544ed9272 0x4c4276879514c3)))))) (q (q (q (q (w 0xe5c29787ed01ba 0x194430844ed9026 0x2b403c85bb0b7a 0x2a022ddc0b10a66) (w 0x23d2538c0dd0262 0x2a063eb806901de 0x14ec29e847714a9 0x29c454082490766)) (q (w 0xe5c29787ed0fae 0x2c452886a30d52 0x16cc1d089390f56 0x187410c8bee94e3) (w 0x202c53883230f12 0x79440185bb0b2e 0x1f5c2d981e903d6 0x1e5449c87ab09da))) (q (q (w 0x2f9c3fc44ed8742 0xecc17285bb94be 0x29441d084ed123e 0x37409887d70b66) (w 0x2c41cb852f0fda 0x3740988a610f2a 0x19241cb852f0fda 0x4040ee842e89db)) (q (w 0x1d6c3908b45192a 0x4c405883b9037e 0x3741ab852f0fda 0x13b6276877a8ff3) (w 0xedc45b823f0641 0x3433d477b8616 0x34c015891f970a 0x20cc45b83210096)))) (q (w 0x32043d5830b110e 0x6fc3ad8721010e 0x51c3eb83b90372 0x1fb41cf80b101ba) (w 0x9398a5e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,548888),(5,67),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(60,1925297),(78,5476443726140886613743508215889926),(86,2040043),(88,1925216),(92,8412530502476195242009),(93,6174679117),(98,12818718823),(110,1925272),(143,25994340335139282386731012),(186,860283196406923411),(187,122060556427411),(188,557135889458790364289495687303),(204,1035925232752582793),(205,8228238736213790589068),(208,6174384160),(211,67405731871198902352076948),(235,1842008535035191302),(236,53881573171255),(237,8707908163811694420101),(238,968375087236718727),(247,454896551270432813),(249,10773132750418941878276),(250,10773348923201055662084),(251,10773348927599370608644),(255,8449455562006065258644),(259,6778707988),(260,1026915284316102793),(261,1026919682631049348),(270,1182075624919913482014584689157125260693569557),(272,10846928735012546469894),(273,10847144907794660253702),(274,10847144912193109417990),(281,1085495069048758447),(283,819750800968704134),(284,55531176108057),(285,1035923583082487942),(294,71032324831073007568076833),(297,56628540252201),(298,1652879341253935148),(299,549707644132933932576710770832),(300,855784546662342809),(302,10134282327),(305,2292182188181463838263381710028846),(306,126457663250575),(309,548905),(318,1806001728584532012),(340,779213455983067284),(341,7584129060),(342,38884422116383384638206446840648482964),(344,1067474069577007252),(351,30239925592079),(353,3691380768),(362,131404995559591),(386,62129320009815),(388,56630687752233),(395,14905230450026009223186),(442,6375989316),(445,103915929829531),(447,104466222637215),(456,1053946228801650850),(479,80273342496835),(484,887298196832829572),(485,896305396087570564),(488,13355491408),(495,13691822212),(496,15302434948),(506,12027736550504854511622),(511,1121527164670107745),(512,126457663250566),(513,126458200121478),(518,1491011),(522,57430765657755213477240902),(524,126457663250599),(526,15053020595190753755202),(528,923326993851793540),(530,932334193106534532),(533,986377388634980484),(535,129202415255684),(545,633898146676450631113330000044),(558,7584014415),(559,262474118076930293647676858374),(563,67103094659984316997820566),(573,7969961827575153287318),(577,401455),(582,753731),(609,2150168177918503742550628370685956),(612,222108462866476),(616,901179),(630,15771353148),(634,9445746396066468855963),(663,1925207),(674,55529364168729),(680,6778429465),(688,213861857525859),(708,6241869886),(716,1121527164602982497),(728,15772065941),(733,262472608247911428357827690528),(738,4665503919507254193337581129949334),(743,13429734148748914294828),(748,131957302001836),(749,131957301805228),(750,6778568712),(757,13503521126143398363182),(760,131957436039342),(761,131407076245678),(766,55529364168745),(773,6778789975),(774,62126568210477),(810,1751936540138848260),(811,463901000940683289),(812,1769950938648330244),(813,1764772678842775185929809761976324),(814,53331817504836),(815,1751958533056086060),(816,1823994134176776196),(817,3318039),(818,1842008532686258180),(819,59380406648900),(820,37387422310425),(823,3252501),(825,3318037),(826,3350805),(828,3252503),(830,262470492037476332793191841836),(831,3350807),(832,3219739),(834,3350811),(836,3350817),(838,3219749),(839,3252517),(840,3285285),(842,3350821),(844,3252519),(846,3350823),(847,1769972931565568044),(848,14646976032994075500562),(849,1783483730447679532),(850,14757656497436332810258),(851,1819512527466643500),(852,1842030525603495980),(854,1842010185175023622),(856,3350833),(857,14352044320389790793794),(858,14499618272979467206722),(859,14794766178158820032578),(860,80273342496875),(862,3252551),(863,3318087),(865,14942340130748496445506),(866,218259904036963),(867,14610298737421724516418),(868,224307217989731),(869,222108194734179),(870,3219821),(873,104465886920727),(874,7969961814377993674887),(875,745540),(879,3318111),(880,756685010740740136),(882,1026900988382969956),(883,1080944183911415920),(884,963850593599782998),(885,819735405523927094),(887,1035908187637710950),(893,684627416702812184),(896,1008886589873487968),(897,810728206269186100),(898,486444288650321940),(901,454900949786730532),(905,9187491977934352736390),(906,15771902111),(920,5839020087),(921,712781),(927,43985163067409),(935,86871217586308),(945,6789163015433339715717),(948,16106971203),(950,483360),(953,53331481591825),(957,279256165937225769),(958,6174416941),(964,2150098844208105591415721020260358),(975,1117012568181407864),(984,8302034751044568457297),(985,5030572427419925521217902697660536),(995,1044962120432017577),(997,77380144857964065217847501),(999,7584129041),(1001,1035926876180766772),(1002,62129789599789),(1004,1080990366486618164),(1005,62126567981073),(1007,1071984270166646953),(1009,1116972980930379896),(1020,1058446529087914044),(1035,6778667028),(1037,56631157776466),(1038,101167217877125),(1039,846777897163497605),(1040,6308945942),(1041,247715573369307155),(1042,32989308690457),(1043,32989040255001),(1044,29139205824520),(1045,144296340263207871467024375518977994047492),(1046,7584145470),(1047,1013432525396541492),(1048,423386197889835033),(1049,34088551882774),(1050,6174728212),(1051,6936791011218947203212),(1052,84122774044758),(1053,68010047175512486482985096),(1054,60480052568134),(1055,12950091770787864870978),(1056,833250051756556328),(1057,55531511775268),(1058,1121520016703086742),(1059,1819512527600820256),(1060,6863004042621361627236),(1061,770103),(1062,1013422626436186257),(1063,19949268380100378662846468),(1064,7010478905023045746830),(1065,25994340200031293565616132),(1066,56631426015279),(1067,30240126828564),(1068,30240126607365),(1069,8191070525740457050254),(1070,12818186272),(1071,184665178586120209),(1072,101167351906367),(1073,7010591510957722353799),(1074,55529901023268),(1075,136350247624824),(1076,833250047327371304),(1077,1053947328648847525),(1078,833258850064728118),(1079,7010591510958125162646),(1080,1026904285508378648),(1081,10805780576),(1082,8302007728899599098006),(1083,1013432526134640680),(1084,70730462401132714161070230),(1085,37387422310420),(1086,9445746396616225063065),(1087,131407076188334),(1088,101166009729078),(1089,3691298838),(1090,4026982432),(1091,32989040254996),(1092,6912925718),(1093,55529028624425),(1094,7896026174210978521129),(1095,1121500773102117017),(1096,532369834232716843631435153543),(1097,753717),(1098,1121498015665127448),(1099,3691397158),(1100,3691421734),(1101,454896551270432809),(1102,7969822190145161461893),(1103,1008928926440472731),(1104,554661822473859659052858130574),(1105,6510272579),(1106,45633759518740),(1107,13540387581146570522690),(1108,2271904730338006202848682145497134),(1109,6510272567),(1110,83572547723273),(1111,144296839291692997547825043323624452308996),(1112,262471096647915052302329856006),(1113,32989040255012),(1114,463901001477644326),(1115,34088551882790),(1116,101167217287265),(1117,67102098387169056237207694),(1118,10182836929063844724743),(1119,968374535400382488),(1120,824242304827154456),(1121,454892702644117542),(1122,6308945990),(1123,62128917299232),(1124,794677),(1125,26391030841369),(1126,1080989267109191734),(1127,62128917282848),(1128,62128917282841),(1129,9445818464106941382829),(1130,633898146676450631113330262220),(1131,3557163040),(1132,62125158744072),(1133,62128917102600),(1134,508960088904769561),(1135,925741),(1136,7583735853),(1137,62126568210481),(1138,986407080079646870),(1139,43985163067417),(1140,1941564),(1141,62129655382057),(1142,6778748948),(1143,6778749010),(1144,8781690619454541864968),(1145,136901278072884),(1146,1787965337157812228),(1147,136903559774294),(1148,1026919678671028276),(1149,91820294217736),(1150,53327991832584),(1151,8191210155471317229718),(1152,55530035159065),(1153,118761685434463),(1154,38487470710809),(1155,125356405727284),(1156,109405970702361),(1157,4132548110152842723372),(1158,88255311515560969450618884),(1159,125356539945014),(1160,6174646341),(1161,1564782),(1162,98967321542696),(1163,7584096323),(1164,391851654649405465),(1165,1080989266974834740),(1166,756695457309204614),(1167,1744450652739608897723787269685252),(1168,8707709976289488437393),(1169,85232590976020790741712914),(1170,7584071727),(1171,22542136057876),(1172,6510272582),(1173,391858252256043033),(1174,999917328065290399),(1175,247715573369208839),(1176,8191327255110284394548),(1177,53332488675360),(1178,117661570228358),(1179,30240126844950),(1180,129203958153271),(1181,4169464113549619372064),(1182,2271899778577775274351287710793772),(1183,47833453846550),(1184,22542136057878),(1185,7584129116),(1186,238708374114467845),(1187,1941557),(1188,117661570228391),(1189,7674638263316085088398),(1190,72845455256526777146785932),(1191,454892702174330905),(1192,87421241950355),(1193,495452589698629654),(1194,4021845116713506611219),(1195,10805035056),(1196,62870636662092569238446216),(1197,7584145502),(1198,11207630901),(1199,8191075032088595030158),(1200,8191210140077684605070),(1201,14966907031),(1202,113260906021007),(1203,32988100558865),(1204,12819210398),(1205,1013430327178879174),(1206,12818227248),(1207,62129319755814),(1208,60480052568102),(1209,109413756493959),(1210,846777897162416149),(1211,131957435981998),(1212,33551491928950896100589612),(1213,56631157776422),(1214,727939876666328871027303718935),(1215,7969822193993922060423),(1216,1643872141999194156),(1217,8892371076208741654664),(1218,62129655570480),(1219,1026919676925870100),(1220,968375087236669593),(1221,77380144799408473029337248),(1222,9445746394416664912032),(1223,9445746396066469306528),(1224,7584129084),(1225,130857386434599),(1226,62129185521700),(1227,8597223179276330131606),(1228,14905203422929881440260),(1229,7969822190145161576581),(1230,9187564043226247266488),(1231,846777897163456665),(1232,62126970511368),(1233,127558852329543),(1234,56631157776406),(1235,846777897163235461),(1236,1080981565830127687),(1237,56630687973398),(1238,127558852092039),(1239,74962256325247207124304038),(1240,43985028849681),(1241,827483),(1242,828762946817564807),(1243,1040432681274491015),(1244,62128782958640),(1245,67102393539577835217404049),(1246,131403989049519),(1247,101167352111254),(1248,62129319575569),(1249,131951059410985),(1250,549702808208366611015939645590),(1251,67102172214685994126139542),(1252,62129655119889),(1253,72846082459336082153635976),(1254,56631627399206),(1255,56631627538470),(1256,486444287844851717),(1257,1116993323170717816),(1258,71939277558301698171330705),(1259,1957950),(1260,9445746396616224669791),(1261,2271892347914856037619194541916176),(1262,65288783485255803959713940),(1263,32039596730626465721270276),(1264,62128917086216),(1265,90716488089668),(1266,6936804533558808641604),(1267,17614360274996717775038350706438455300),(1268,968378385838825631),(1269,14647012062339038109700),(1270,6510305342),(1271,123314603042287727034376258),(1272,155037179535383),(1273,495452590638030889),(1274,2271899778577775274351287710793789),(1275,74962256325246109625942182),(1276,62126433837088),(1277,5839044630),(1278,968361341395042451),(1279,118209647992979),(1280,7181475876),(1281,15053034108739421585474),(1282,2287643990609495269397),(1283,6174760980),(1284,262470492037476332793527459884),(1285,34088551628819),(1286,34088551653395),(1287,9999892548),(1288,6510305348),(1289,6510305312),(1290,454908646972080165),(1291,7010586999661312336025),(1292,56826302738913760794787908),(1293,463924642386993193),(1294,26391030824985),(1295,62129320009798),(1296,56629546901545),(1297,7674638256168252801157),(1298,6912958551),(1299,55530706247705),(1300,7584178256),(1301,62129185767492),(1302,15301746755),(1303,6510215200),(1304,876604),(1305,7584129121),(1306,30239858483222),(1307,876636),(1308,827469),(1309,753723),(1310,53332622934041),(1311,56631425687559),(1312,56631627227183),(1313,22542136057861),(1314,59380540940324),(1315,32040260876464610472935428),(1316,56631426277455),(1317,59380540940356),(1318,2150158270771006118223683948429316),(1319,876638),(1320,770107),(1321,454917444675936324),(1322,15053020599040051101762),(1323,1819512527466668073),(1324,56631627014151),(1325,55529900974121),(1326,53332622827552),(1327,6510207008),(1329,981902380337037398),(1330,490947890223923237),(1331,454914694219014180),(1332,53330877489160),(1333,184668476852469765),(1334,1026940575633997924),(1335,3221610528),(1337,968378385771577503),(1338,972895727079120967),(1339,6778658893),(1340,6510207038),(1341,7181475908),(1342,72845418376549429549342860),(1343,1958079),(1345,15053047628335000698926),(1346,12064648055249806393410),(1347,212945636025596127444004290564),(1348,55530034888709),(1349,463926292258414633),(1350,999917878961037335),(1351,7674638256168252850309),(1352,53332488609824),(1353,216198623388565511),(1354,14942340134597927993410),(1355,14610298741271156064322),(1356,794691),(1357,3726683693039495749671),(1358,463926291654434857),(1359,101167351906343),(1360,1080987069898653895),(1361,6510329888),(1363,53332622442513),(1364,1548380),(1365,47830433685512),(1366,72845455265533976401526924),(1367,3221594144),(1368,8560329690579020873862),(1369,8117490733720645304465),(1370,72845455265533977341075596),(1371,131957436063918),(1372,15089670863666976956420),(1373,463926291117498400),(1374,6778798157),(1375,14646949005897947717636),(1376,56628540227631),(1377,144296838723706290810476723457673614475268),(1378,56631426162767),(1379,88859848212345678522023942),(1380,32988368936977),(1381,855785096552505513),(1382,10773389459995748507652),(1384,55531511422981),(1385,884789),(1387,828762947890700311),(1388,557139212270719285252192338054),(1389,55531914207237),(1390,62129789771824),(1391,101167217287260),(1393,123709487833241),(1394,1044961020786016365),(1395,999917878961954969),(1396,65288783476248604302254213),(1397,3691421744),(1398,1035946675980648595),(1399,65288783381672462371586183),(1400,7969822189595405721735),(1401,6198786132583686111272),(1402,7969822190145161560199),(1403,756688860038086696),(1404,1121496924274548889),(1405,6913007703),(1406,83722024154955344087973954),(1407,6789122479188201316485),(1408,6752265023136403062824),(1409,815243901531111464),(1410,9445818464103182475345),(1411,55528357437448),(1413,6778798116),(1414,6913040420),(1415,1035925232349929606),(1416,6376087572),(1417,548917),(1418,6752269527285920596103),(1419,3691397142),(1420,7584129077),(1421,7969822195093433688197),(1422,53327991848980),(1423,548872),(1424,9445746397716005191833),(1425,53881573138485),(1426,1035949974583173326),(1427,7248584771),(1428,8302034753247350751377),(1429,68009715161149554038136982),(1430,1040432681274646678),(1431,9194487876),(1432,8302025743848535490655),(1433,5839020054),(1434,8302007711854148894868),(1435,62129319895062),(1436,8301863579623441465480),(1437,86871083065377),(1438,86871619936289),(1440,77379554490087314904318097),(1441,118761685901462),(1443,1826871),(1444,34087612186641),(1445,9445746397715736666272),(1446,3691421721),(1447,7584145463),(1448,9187523510829600923783),(1449,9445746397716005191839),(1450,3691421718),(1451,8302007711854148878472),(1452,17593863946257),(1453,1121524411662123108),(1454,121510061416542),(1455,72846082666534655126773920),(1456,968373436022988947),(1457,7969714099905478328343),(1458,794684),(1459,4026982448),(1460,8302034751047790600351),(1461,47832447229977),(1462,7584202769),(1463,131957301805245),(1464,123709958086810),(1465,62129789599785),(1466,999917878961758361),(1467,8892253978219376681096),(1468,6936696432327499325573),(1469,463926292795170823),(1470,7584202829),(1471,1058430035071910020),(1472,9445746397716004733009),(1473,981897982155882520),(1474,84023517582450822507331602),(1475,6174449709),(1476,614085967227482249434072531092),(1477,8302034750497363517593),(1478,1040457421293019305),(1479,391858251249369095),(1481,1810492),(1482,59928753053766),(1483,7382769751),(1484,13429734143799501226028),(1486,6510272532),(1487,53332488224785),(1488,8560329699376254730374),(1489,34087612129297),(1490,53332488675408),(1491,9445746396616225054880),(1492,15053020596840021196866),(1494,163424407639697964630605348868),(1495,663629),(1496,454892702778163205),(1497,6778749015),(1498,463901001544704022),(1499,123314344738327250707513410),(1500,56630687506451),(1501,633900261816965561004399526040),(1502,33539064520742),(1503,60480052543575),(1505,10846928735012546469897),(1506,70124486763719268796407943),(1507,8486502191234995634310),(1508,47832447107091),(1509,671821),(1510,19949194593122984313012228),(1511,10773348927599706152964),(1512,65289927187903518518485139),(1513,26296571794562482562048004),(1514,2292182188181057955849465059819566),(1515,9445818456959444689056),(1516,62127776063527),(1517,753709),(1518,999917878961823879),(1519,999917878961578119),(1520,68010268423848631332905102),(1521,262472003526792244406432153644),(1522,8634089656273022886021),(1523,53332622811168),(1524,1116976830227726456),(1525,252559716987521837668862312452),(1526,262463237744553761983627837444),(1528,1071983720276615337),(1529,8412679160296561352741),(1530,596758434119235748101247860910),(1531,2028404386586195586886435954900998),(1532,65288783422205408773849233),(1533,262460819745340580137078677510),(1534,62129789739056),(1535,1008926177124515936),(1536,262470492037476332790507159556),(1538,454892702778335252),(1539,8560118009301034123397),(1540,824258249356419222),(1541,67103352950413652806238343),(1542,8707908163811694452869),(1543,7584186447),(1544,486444290596642869),(1545,5839142991),(1546,30226798337544528532512789),(1547,43985028849689),(1548,19949194593124084025966596),(1549,119687567288493311217205314),(1550,13503521126143398363185),(1551,1121500773102198934),(1552,262470492037444807593115566084),(1553,418877101106864153),(1554,8486430124841710526607),(1555,130857387474983),(1556,77379554490056522269859873),(1557,130857454854183),(1558,1040449723704877209),(1559,62126568210473),(1560,454892702644117512),(1562,283753167957860360),(1563,8781690628261239111814),(1564,968375087236694169),(1565,7969822190145161576595),(1566,7969822190145161552008),(1567,8670825499740041584772),(1568,463904850171043881),(1569,62129319977008),(1570,71028192346019297426391093),(1571,62129320009776),(1572,17613609726801645310645872814238875652),(1573,67707889597673059963273356),(1574,29138736037896),(1575,7248535643),(1576,129207045922967),(1577,463901001410486280),(1578,14905446626656480772140),(1579,1826878),(1581,534850247008244319655849689222),(1582,15089828501747556081668),(1583,2190762707686417882119095995187244),(1585,91812442480665),(1586,3210048751038498021398),(1590,8191210144476133793927),(1591,15772450885),(1593,4161183792),(1595,855784546662424726),(1596,67102725612504056029503623),(1597,2150158270771006118243477641109550),(1598,14647012043646870560774),(1599,55531914371117),(1601,2150190453584401461496005454520324),(1602,117661570228375),(1604,53331683287072),(1606,262470492037476332793393266734),(1607,238717171281231877),(1608,56631627259945),(1609,212945636062480593548761677828),(1611,1319612968828518444),(1612,884827),(1615,6912983127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c40985971005 0x163c1f1840f11b6 0x83410b880b0b2a 0x104a409c0b10b7a) (w 0x1c84244862718de 0x2c406e8063010e 0xd341268aa291b7 0x2c406e813106a6)) (q (w 0x29c655180b094c3 0x2340cb8b5d019d 0x6e43ad89ff085e 0x16541dd872107fa) (w 0x202c031824300ea 0x16f410682171026 0x2c4276838100f2 0x29843df839f0f2a))) (q (q (w 0x2a062d8852f0fda 0x924034806f10a5 0xce41898a71076a 0x51c3eb8a81067e) (w 0xe7c3ca84ed01ba 0x1fb43d58a610f7e 0x22e405848538a5e 0xe042d881ff1006)) (q (w 0x1eac429835d09da 0xe2c27641ff81ba 0xd5c0ee41ff83fe 0x70c3ad41dd81ba) (w 0x140c1e989e489db 0xee41c086271006 0xd2c1a68397049a 0x14bc3f680dd06a6)))) (q (q (q (w 0x1a45e6424d8162 0x23bc476840f0952 0x135c40183e307a6 0x3740a387d70c4e) (w 0x7fc287852f0fda 0x204c12345b18f56 0x16c4401806f03da 0x1efc28187ab0c4e)) (q (w 0x2c43ca87ab049a 0x90c4ab8160849b 0xe7c06e881300c6 0x16c60468c4a8487) (w 0xa2421780ab0202 0x37421684290846 0x6dc0d9816f0a66 0x143c1cb875b0e2a))) (q (q (w 0xd3a144c0b103fe 0x143c3ad80dd18da 0xe54144442983fe 0xa3414183970852) (w 0x4045bf42898632 0x6fc5a4471581ba 0x25442d8842e9007 0x14cc21684230e2a)) (q (w 0x10b606e81c30162 0xf3c4ef85031889 0x1044205880b00de 0xd0403083e307fa) (w 0x5ec0b085130a32 0x6c406680c708ea 0x1ec021809f0852 0x1e43eb85b3085a))))) (q (q (q (q (w 0x1d6c0e181ff0a1e 0x1c8406e852f0fda 0x1e5412682891006 0xa3414183950162) (w 0x165203cc24d0632 0x90c405871507fa 0xe7c45b8c41041a 0xc6403c87bf06ce)) (q (w 0x14bc3f685bd049a 0x6c203cc0ad0f2a 0x13b40b040ad80b2 0x3741ae810311b6) (w 0x77438a41ff80f2 0x122427c853e83bb 0x26c3908197037e 0xa0c0b08085010e))) (q (q (w 0x26e05880dd0846 0x30fa058c4ed01b9 0x2141c087f9072e 0x77405881610136) (w 0x14bc3f680dd06ae 0xe2c49c409b80f2 0x1eac03c809b0f7e 0x14bc3f68c5103fe)) (q (w 0x3dc47a407981ba 0x19408981528137 0x37602782488163 0x92a0eec1bb0fb5) (w 0x13120ffc02503da 0x1a9a121c82108ae 0x198415e836f0532 0xeec1de82490496)))) (q (q (q (w 0x9360a4814b0226 0x27ea141c3f30989 0x8641f98249008a 0xdcc1b883b68513) (w 0x12943308621062e 0x157c14480ed01e6 0x52431c83bc8513 0xa242468b33164e)) (q (w 0xf6452984b48513 0x9ec3528620851b 0x8fc22d897084f7 0x13fc2b886c7115e) (w 0x12943538a3b0966 0x19842af82df05ca 0x9ec07680f311ea 0x3b407984a5001a))) (q (q (w 0x2a6c4e6423f8abe 0xa3411f83c30782 0xc64252855f16f6 0xee40a48242847f) (w 0x188427f83730d8e 0x23d43538a3b070a 0x3b407984a50cc2 0xd0622c86448487)) (q (w 0x31745db437388ae 0xc64144820687b3 0x37211fc207047e 0x317433284c500ca) (w 0x24141f28ba881bb 0xf4c4778a7714f6 0x129400580dd144e 0x191a144c0ed01e6)))))) (q (q (q (q (q (w 0x132428e8423983a 0x9ee2dc827a8853 0x108a216c6f90845 0xa3435a44238dfe) (w 0x17ac1bb86f70c3a 0x1a14354816b0c8e 0xe1431e416b8846 0x1a8c12385670847)) (q (w 0x1a5c13d82250486 0x44c47a8659001a 0x3b407984a50296 0x28ea121c2df05ca) (w 0x10be36386a309fe 0x123a246c4ff0c7d 0xfb41f286650db2 0x289c1e98a77120a))) (q (q (w 0xbb42fa80ed01e6 0x295a144c00b0512 0x9ec276c24d14a2 0x44c1e18661001a) (w 0x3cc25288210982 0x13ac526452f81da 0x23bc1f68a7714f6 0x3cc2528a2707a6)) (q (w 0x16ce26285b188ae 0x90c006827b0499 0x3b407984a50226 0x29ec20e42439472) (w 0x129406e83d31366 0x16f651c80ed01e6 0xecc1da848d02d5 0x10bc47a806502aa)))) (q (q (q (w 0xbbc17282df1022 0x90c26284570b7a 0x3b407984a51472 0x81c11f82890a5e) (w 0x28ac3ee423f8632 0xa2411f83c1078e 0x13ec363423f840e 0x13045f3853b08a2)) (q (w 0x14fa121c4a50a7a 0x306c52a828994ee 0x3413d82430a2a 0x12940898c5d11ea) (w 0x2a640de8941037a 0x3b40798319047e 0x146c20e423f840e 0x10be4d9841c878f))) (q (q (w 0x1e1c25284c10682 0x1e1c1e343418f26 0x28e41a0851d0f26 0x81c079878718ba) (w 0x19942174341847e 0x10be2e6863c878f 0x115c51c83ed078d 0x12941a08821098a)) (q (w 0x1e4c3c380ed01e6 0x81a11fc23f040e 0x129449587310b62 0x10721a0c1151042) (w 0x199447784eb1472 0x129449584570e62 0x3b407981151042 0x8fc1a08793040e))))) (q (q (q (q (w 0xd0402788828683 0x129411f81151256 0x92c15b8224847f 0x13c1234341848e) (w 0x44c03284c5078f 0x282463f842e89f7 0x9d418b452f8a36 0x1a4c1a0862103ee)) (q (w 0x198436480770d2e 0x43c08a8c5d0cb2 0x9d626083c30226 0xadc34c82e50d45) (w 0xbc12383410496 0x293c52882750052 0x2e622d8c113022a 0x16f627f86b30dda))) (q (q (w 0xc6425c83eb0b61 0x1a9641084a50982 0x89236cc3eb0681 0x2f3c0fb824904e6) (w 0x1a4c64f86f78682 0xf0c32c86970cc2 0x1be618c84a50982 0x43c089866109d9)) (q (w 0x3cc0a586f889db 0x43c08a823f0d4a 0x9d2352c8210226 0x107213ac4c107d6) (w 0x3413d88e708a6 0x43c08a83c118ba 0x15ec31046f9897e 0x16f22bdc3710c8e)))) (q (q (q (w 0xb9451887158a3a 0x92c1e083b505de 0x1be45218029005e 0x12e458880b10872) (w 0x129425b8319047e 0x17fc40846f98d4a 0x1be403b81528e43 0x1d6e1c28b988df3)) (q (w 0x91c1cd857b0771 0x5241268bcf14ae 0x1a4c37b800d04f6 0x52c32c86970cc2) (w 0x129418c81150226 0x1be407680f3047e 0x15ee37c814b163e 0x3743328bcf09f5))) (q (q (w 0x7dc27d40dd8d2a 0x9dc13d8691001a 0x9ee1b8862084ef 0x37413b8c230839) (w 0x8fc07980ed1666 0x15ec26284570632 0x12cc35284eb094a 0x12cc61144fb8df2)) (q (w 0xe7c32347958df2 0x10743dfc5b70f57 0x37426284570f2a 0x3cc076857b1666) (w 0x129418c823f0df2 0x13ee27d86a509d6 0x198434b86930ded 0xf3c20e47958cb2))))))) (q (q (q (q (q (q (w 0x131422b851b0faf 0x3b4599827701ba 0x1f5a13bc4a501e6 0x146c1cf86470b6e) (w 0x129426284571666 0x37435282770faf 0x3cc076857b1666 0x12d418c823f0df2)) (q (w 0x1fda13bc4a509f6 0x2f3c12444fb8aaa 0x101c0a9457b848e 0x1294352c4b9098a) (w 0x1f6e313878e8df3 0xcfa11fc277047e 0x2b4a13bc6470afe 0x13fc26187ed8b6a))) (q (q (w 0x2084103827507ca 0x12e421c84c10786 0x192a3fcc4a5096e 0xed419385b10afe) (w 0x12e441084c10766 0x290c123824b094a 0x1fe41ed8029005e 0x13b22d8c4a50972)) (q (w 0x16c407a80f30f52 0x129426083c31042 0x116433e44ed847e 0x16c61e18645149e) (w 0x10721ecc7a907b1 0x11d422981b909f6 0x1dc47384e502ae 0x51c25e84bf18ba)))) (q (q (q (w 0x2c4437c83c10a1e 0x12dc25c843909f2 0x13ee2768629094a 0xa34177855f0859) (w 0x147426483d9049a 0x198447a8b070a36 0x3b425281130296 0x16cc07a87a90f3a)) (q (w 0x93607a879d094a 0x1072146c661062d 0xc5e28d851d0e66 0x13b412680dd0f52) (w 0x3b411f80f50f3a 0x1c5206ec4a509f6 0x1ea417282ef076a 0x10e42768a43000a))) (q (q (w 0xbc12583db096e 0x8fc25280f30972 0xc9a002c0dd00d6 0xbc1258005076a) (w 0x3cc0358a430972 0x9d2002c4a501ba 0x129425c882107a6 0x3740de8a4281bb)) (q (w 0x1ea40a4824281bb 0x44c06e80f311ea 0x129426083c3021e 0x101c47e40dd9042) (w 0x130406e80f50972 0x8fc0028517094a 0x19842648648800b 0x90e430864881bb))))) (q (q (q (q (w 0x93608a87850216 0x93213ac3b10c91 0x51c11f882106d6 0x16c2126c0050c52) (w 0xf663228649058a 0x3174017838b064d 0x1e1c37c851d083a 0x12dc25c84390f26)) (q (w 0x3d41268b11094a 0x8fe11f80050f06 0x1b22126c38d085d 0xcd42bd442d8d2a) (w 0x1a7437b43358c42 0x18842b086c90d16 0xcd2276c79501b6 0x16f219ac6c90d26))) (q (q (w 0x13ee27f867d070a 0x16c6366875b0d3d 0x13ec1f883410d2e 0x91c15b82e505de) (w 0x10e4014802f0496 0xf541f28c00856f 0x12941ea84ec8b67 0x130464f8407009a)) (q (w 0xcd2276c821094a 0x12941ea86650cc2 0x13408b83eb080e 0x208425284c109da) (w 0x129425c823f0012 0x84c33e4335840e 0x8d42c944ed87e2 0x1c560128a6a8d9b)))) (q (q (q (w 0x1d6e012802b0495 0x1d6c52b86630235 0x212c60c804d01a6 0x8fc0048a4f14a2) (w 0x1294260804d066a 0x276c20943359042 0x1882405c3e50ff3 0x1a5c1a048138b72)) (q (w 0x114422c85fe90a7 0x7941c48326915f 0x92c1d7864891b7 0x24e6014802f064e) (w 0x3724a0c0f71759 0x37625c88db1272 0x1a8c52b838916cd 0x92a49cc8f50cc2))) (q (q (w 0x244274957852e 0x208425284c1009a 0x20ac1d1864893cb 0x45c42b81eb03ca) (w 0x2084260804d0616 0x305431049fb894a 0x24e2526c4a507a6 0x245288899041e)) (q (w 0x1294260804d047e 0x3bc07b8a4f1042 0xf4c3ca4939866a 0x2460c4795805a) (w 0x215c0f489fa94a7 0x1b6620386d893f7 0x7ac18581e51055 0x13fc1c383d894ab)))))) (q (q (q (q (q (w 0x7944f2830f0646 0x12e421c84c103d2 0x3721ecc4a5096e 0x293c1ec8325061e) (w 0x2084260804d0012 0x1340048941094a 0x37641084a50982 0x293c06e893913f5)) (q (w 0x37611f8009066a 0x192219ac09f00c1 0x1b0c36543d986de 0x188449cc3e507d6) (w 0x1b1a4f2c4391283 0x1e524fdc50709fe 0x8923cac3eb080e 0xf941f5841d0d3a))) (q (q (w 0x3dc0f4885694c3 0xf3c1f685b294d7 0xf1e02483c68b67 0x13140258045048d) (w 0x71c5dd43c7878e 0x29de0f0834894e3 0xf6c501830f0cc9 0x12dc25c8705064a)) (q (w 0x115c32d470583d6 0x1c141ed830f0cb7 0x2425284b9064a 0x26e42e7470583d6) (w 0x199416f86ed083a 0x7a446d87890caa 0x2a06191830f064e 0x19f40348a571525)))) (q (q (q (w 0xb7c32f4a938d86 0x12c2e782490dda 0x116c2628b73008a 0x2a04549845708a6) (w 0xc8c518830d0c7a 0x161a540c38b11b6 0x19f4362821312f2 0x9042084a938d8e)) (q (w 0x1042120c6c90b0e 0x13142298a9b808a 0x2c442838a80954b 0x2a062528009096e) (w 0x1a5c42786d90989 0x129418e83c70cb2 0x1b6600480ef01ee 0xf1c47a865b13f5))) (q (q (w 0x2407780f7094a 0x1b6425a8a310cb7 0x2a04252831d0636 0x2b3e0eb83168db3) (w 0x129436c88130012 0xc7c31f4ad59502 0x12942598ad5078e 0x2b5611f80dd1502)) (q (w 0x2b8622b811b0989 0x75c006841d0cf6 0x3bc07b8009094a 0xfb4034840e801b) (w 0x141c17785bc8cf7 0x16f426483b68b7b 0x16f628384eb0d86 0x173c10c83f312dd))))) (q (q (q (q (w 0x1bcc310863d0d8a 0x204c00489fb0d86 0x147428384eb094a 0x196c0f2831f001a) (w 0x2b5425a84eb0a0e 0x8fc54086d91026 0x23ba1f9c4a501ba 0x28041e387050cb6)) (q (w 0x8fc25283f303d6 0x199412043f381ba 0x2a4c08b845308b6 0xe1c4f28621098a) (w 0x2c44191850703ca 0x29ac25b84b910ae 0x12941858b8f1026 0x37411f8009159e))) (q (q (w 0x12941858b8f1026 0xae445b424187e6 0x1984353820f1186 0xc840778387071e) (w 0x2e3c12081eb10ae 0xfcc1858a6b1026 0x90611f8009094a 0x13144d584070ded)) (q (w 0xfce33280db0573 0x131232dc4571549 0x15ee034857b0096 0x196c361869307da) (w 0x1a6c15c465b8002 0x131215cc0d30d26 0x24252884f0f2a 0x196c36182b9005a)))) (q (q (q (w 0x24252802d079e 0x1b6631388008573 0x282a37bc2ed0e0d 0xc4c3104705822e) (w 0x129436586ad0f2b 0xbc01482468d5b 0x1ab2365cbc90cca 0x1992356c6cb042e)) (q (w 0x1c143eb833f042a 0x240168bd3073e 0xa3e03c828e8d97 0xe42221c0790885) (w 0x1e443c439180f2 0x204e03c88d48faf 0x52435c07910d5 0x1e400d401580f2))) (q (q (w 0x7e03c801e8037 0xab243cc07917c9 0x10d4205407980f2 0x2f2438a80f8855b) (w 0x230e0048bcc886b 0x213a46ac29d03ed 0x1ea24b7c00901a6 0x115c2bd46d98db2)) (q (w 0x19b433886b30d22 0x1c00080f90db2 0x3544a0457b8012 0x244b78bcd098a) (w 0x1ad43318ae08ce3 0xac1a086970d36 0x243388003004a 0xfb426246638af6)))))))) (q (q (q (q (q (q (q (w 0xa7c2e746918232 0x25be46a82449283 0x30724f2c665062d 0x1d6c5f1864705ce) (w 0x18845e683110666 0x85410786fd0f2a 0x19d421a86c30d8a 0x129418b850713f6)) (q (w 0x13ac00280090482 0x1c0a173c23d01ba 0x4e41a34333802a 0x1b0c32d86ac886b) (w 0x2412084a5062e 0x37428e851b000a 0x19f2356c507047a 0x1e5651d8bdb0e66))) (q (q (w 0x19da505c6270fe5 0x26aa2d8c11b0b62 0x1ccc331857b1832 0x2425282410a36) (w 0x15ee11e80dd000a 0xb7c17282ef09f5 0xae425a857b0eb6 0x140048241094a)) (q (w 0x1ccc06e851d0a36 0x8f412086d9047a 0x12d42db82e68573 0xe7c36583090c8e) (w 0x14252851d0572 0xae611e824101ba 0xb7c17282ef0b61 0xa415b824b098a)))) (q (q (q (w 0x12e432d8003005e 0xae458884b70a0e 0x1400480dd0482 0x2a4a001c4a5047a) (w 0x70215bc385071a 0xef412582e780ea 0x16f431e82e5053a 0xfcc3108939056e)) (q (w 0xc5c34a869d0d12 0x90432d80030a3a 0x2c4425c80050012 0x12dc2838b9d01ba) (w 0x1b6411e84a50572 0x1a9a001c23d0482 0x1ab425c42b7873a 0xae400184a5096e))) (q (q (w 0xe11e82410db2 0xae612480450989 0xfce2768a410489 0x1882276cbb30005) (w 0x19d42b280f901aa 0x12d41ed83170c76 0x2412080dd094a 0x20d4001823d000a)) (q (w 0xb0415e86468af7 0x2b6c2af83408b63 0x3e400080250056 0xc541f986a68683) (w 0x157c2b785cd0c42 0xfce3058002862b 0x295c22b82110571 0x19b433986b30cbe))))) (q (q (q (q (w 0xae600480f9179a 0x157c18a8a650ad9 0xedc15e8a60862b 0x1a641a0456f848a) (w 0xf4c00143418cde 0x18e4214856e8b7b 0x1bf42b985cd0b82 0x10a6275851d0d86)) (q (w 0xb0412482e70775 0x191c1c2867d14ae 0x79c53284c90c7a 0x35426283150852) (w 0x1c2de84b901a6 0x147436183f3094a 0x13b427580031472 0x1400483170d12))) (q (q (w 0x1a82173c23d01ba 0x15ac310863d070a 0xf6c47a83c70ad2 0x1b1c17383410972) (w 0x129427684eb0a3a 0x14004824101ba 0xb9e11e80031472 0xd4c0f18381133d)) (q (w 0x1ea43de8a011462 0x90400282e70e7a 0x2822173c003047a 0x131422b83d314b6) (w 0x2425281170e0a 0xc1738a39000a 0xc5611e80dd09d6 0x2425283c713c9)))) (q (q (q (w 0xc5411e800501ba 0xd0600183db0af6 0x1406e800913c9 0xf6c2bd8315047a) (w 0x115c29743f38006 0x46410a84c5067e 0x12941a0856907e6 0xb9c51c80050012)) (q (w 0x85611e80dd0006 0x242528a0902d5 0xb9c51c823d000a 0x248c34f416b8006) (w 0xee40e086870d02 0x5ac22b84c5066e 0x7fc38a82df05da 0xf1c30e855f179a))) (q (q (w 0x1400482410ae2 0x8f406e84eb0a06 0x129410a84b9062a 0xc2e085cd05ce) (w 0xae20b5c57b0c72 0x5ac0158a650622 0x28e412080050b9a 0xc5411e80dd09d6)) (q (w 0x129410a84b90af6 0xae20b5c00305ce 0x18f44e88385071a 0xc5410a84b902d6) (w 0x14252857b09d6 0x28e411e824101ba 0xf4c53d40058006 0x1caa001c003000a)))))) (q (q (q (q (q (w 0x2e3a002c003047e 0x6c19940dd8616 0x1dd20ffc01f02d7 0x174c2bb42158c4e) (w 0x9c211fc5a503f6 0x1b82120c3df010a 0x1cba15cc015003e 0x1d22173c79b01ea)) (q (w 0x2b1a18ac72701ea 0x15ac0fa4333947e 0xd4c1a880048683 0x2fdc14983b6878f) (w 0x15f411143f38642 0xe0c1c486a68853 0x1cdc07a87a289db 0x15a62af85708a5f))) (q (q (w 0x15be3d280f50e71 0x15ee00e80130e9d 0x24aa2bec1c31711 0x28406345bd894a) (w 0xf8c5c687d28cb7 0x19b609688628cc7 0x1a0607d81010e01 0x1a2617c82ff051d)) (q (w 0x1882356c1150df1 0xe9c14744298852 0x157c56346cb8752 0x1c560dc8b888db3) (w 0x1e2431ca0b0f45 0x41c37d492382de 0x5bc381493981fe 0x58403c808500fe)))) (q (q (q (w 0x189c487499f8eca 0x27964fd84b493a3 0x88a15cc01b0571 0x28065e48705057a) (w 0xc5a505c22d0691 0xe942144a4198ba 0x1d3a214c33b067a 0x58252dc1290246)) (q (w 0x248a530c07f024e 0x8c33249238242 0x4843c286e11402 0x1a743c381270252) (w 0x2bc4ca880a9403 0x8d43c7808907a6 0x1ccc28d834d0c4e 0x18c3c8832f03c6))) (q (q (w 0xfb45008161134e 0xc5c25289ab098a 0x1e343a381cb0f0e 0x22600280030a2e) (w 0xcfc405c2c10445 0x2243c2839f0c8e 0x129426289ab07da 0xc3c383170d3a)) (q (w 0x103c1e987da8113 0x42c25f816100c6 0x1e343a381cb0112 0x22600180050a2e) (w 0x280460488830f09 0x13144d583ed0446 0x27123edc2b50d3a 0x2d9c1db8785072e))))) (q (q (q (q (w 0x17d424784fb05d2 0xf4c23a85590c9e 0x584031840f0822 0xad43ed810b097e) (w 0xe0431f84f90722 0x1ccc35a86d10112 0x1e1c31484a5062e 0x147428d850f0ec2)) (q (w 0x145c3c687470396 0x202a044c003000a 0xe7c323833f0afe 0x14081808885d3) (w 0x88c34e83168113 0xcfc2bf82c1009e 0x88e25284c50c8e 0x13ee001839f0f0e))) (q (q (w 0xf5425c8025081d 0x129418b86650fb7 0x3082405c0030f0e 0x46440549c587aa) (w 0xe7c38284fb097e 0x14001808910d2 0x21a412187848113 0x224410810b1096)) (q (w 0x2b2a002c003000a 0x207c40e83910d96 0x4cc09c87008113 0x2cb41f587f48487) (w 0x1d4c3b880890486 0x90e28b8005078e 0x25f40858b2d0fe9 0xc5c121869d098a)))) (q (q (q (w 0xc25283c710c6 0x90e28b87c9000a 0x13c32c869705d1 0x16f4506833f01e6) (w 0x1edc1cf81150d5a 0xc3e487370486 0x3cc33242438a2e 0xfb435282e981da)) (q (w 0x13141e183170e5e 0x22437d44fb894a 0x1ab617486a58e52 0x16cc2038aab0d49) (w 0x141f686ad0972 0x13141e183170a36 0x13ec09c8133094a 0x2b32203c4fb078e))) (q (q (w 0x157c2b8856d0056 0x205a352c7390e76 0x1cec3ff86ad85d2 0x189c59689ab07da) (w 0x1420384fb078e 0x129426283c3062e 0x1d541f686ac880f 0xc5c20387270c4e)) (q (w 0x101e25284c50786 0x12e227dc2930779 0xc5c17486ad938a 0x103428e851b094a) (w 0x101c3978113021e 0xf4c34a86a49017 0xc0048739062e 0x3cc58f8a4092fb))))))) (q (q (q (q (q (q (w 0x2cb4313897d0296 0x202c1e384070216 0x296436c497d800a 0x212236cc7390e76) (w 0xe440c9832f02e2 0x8543aa81c7138e 0x29041ed82158c4e 0xf0418b869d0db2)) (q (w 0x25f441a84b909f2 0x90c2878003094a 0x42c5968627097e 0x1440583c7080e) (w 0x1cc400182228487 0x30745b34223873e 0x15cc4ca85790c72 0x12d431387390d4a))) (q (q (w 0xc252802d0056 0x199434a8647022a 0x4641cf8705062e 0x1ccc36186fd0446) (w 0x90c398851d0a36 0x147428d84a50d5a 0x4641cf87050e62 0xd32121c2430446)) (q (w 0x24e41e3822b0272 0x2712203c7270e5e 0x101c37c810f0226 0x12e41e0851d0a36) (w 0x2712203c4a501d2 0xe7c11187050232 0x3a425c83c1080e 0x146c00284a50486)))) (q (q (q (w 0x179432342438a3a 0xf4c26485cf080f 0x12cc5ed87950c76 0x15ce39986c30de6) (w 0x158c31e89831199 0x207c33883810722 0x248c3758023010a 0x1d9c3a587bb14c2)) (q (w 0x21cc1ae81470a1e 0x1ddc04486ee8ce3 0x29fc2ca46a58eae 0x344352822d0692) (w 0x1ddc49186ee8d4b 0x296c59646ad8eae 0x1a9407c80230d5a 0x26ac1f68671162a))) (q (q (w 0xd7428784c507c6 0x145c439851b028e 0x34c45e811a8047 0x15cc25a84f90046) (w 0x147428d8005094a 0xc5c33f86750e66 0x8e12181470012 0x218c3aa81290429)) (q (w 0xf4c4e8835d0c4e 0x19c600e8922842b 0x20d425c84f90429 0x145c28784a50046) (w 0x103a011c243000a 0x8561f684c5008a 0x9b2352c3a910dd 0x8a356c22f0b36))))) (q (q (q (q (w 0x12e2011c2430206 0x12944e287db17a6 0x12fc08c839f0e0a 0x2401182238446) (w 0x146c28e8243028e 0x19e44fd88b08047 0x2944324811b0742 0x1294260804d0786)) (q (w 0x2084069811b9042 0x8c0a384a51826 0x21431386e48487 0x72c1ae816114c2) (w 0x1b6431387548db3 0x51c085884f01a2 0x1b6602683c310c6 0x1b6429987150a79))) (q (q (w 0x12e41ea83d3080a 0x130431484bd0486 0x8c410810b094a 0x90e081800506ba) (w 0x13fc20e80f318b9 0x13041e187330236 0x129425c80d3096a 0xf1c596411b9042)) (q (w 0x46a36cc72f0e76 0x188208dc4a51826 0xf4c62e828d0d92 0x1b6408d810f07aa) (w 0x42c528800507d6 0x1294260804d0786 0x212c12180231042 0x4a44cf40058046)))) (q (q (q (w 0x8e3cd878310d2 0x8c39682e9062d 0xc3ce8215038e 0x1d2428b87a30a1e) (w 0x13e425c80e9000a 0x15ca011c4a5096a 0x1428e851b0f3a 0x1ab43ec42438046)) (q (w 0x1b2c32381fb047e 0x1c0c03f866d072e 0x1d944cf810101f6 0x2fc2146c4f90252) (w 0x20d218bcb8d12ee 0x72c4838243051a 0x1e6c001878310d2 0x1d2428b87a30a1e))) (q (q (w 0x90e01183cd000a 0x10743318c5d0989 0x12941ea83cf120e 0x8c121872d0f3a) (w 0x1e0c3cd851b0a3a 0x7fa011c0050006 0x46a121c5230a52 0x198c483411b8046)) (q (w 0x1e6c01184c10236 0xc0028783094a 0x146c28e82228047 0x143ce80231096) (w 0x3d4283800c800b 0x1425282150972 0x3625284b50a36 0x8e074887302c1)))))) (q (q (q (q (q (w 0x132432385f9076d 0x46e1c5863d11c2 0x8563238c1d076d 0xc9c31e829d03e9) (w 0x23fc14742238716 0xc111428d8d96 0xf4c1ea84b3000a 0x146c21c841d0d2a)) (q (w 0x88e00683c10a3a 0xeda20ac3970829 0x159410e45738906 0xe1c31087330c76) (w 0x18fc41a831b071e 0x88c1e08005094a 0x3628d851d001a 0xc9c14e802f0681))) (q (q (w 0x180210ec38b0c7a 0x23d44fd42238bca 0x12d407780f70637 0x1a3c10e43418972) (w 0x11641a084b313f6 0x2c4c260804d0c8a 0x3dc5f6421d894a 0x12dc5c383d901de)) (q (w 0x134162821d0c7e 0x2c4c41084c10c8a 0x1400184a50c92 0x192a006c00d043b) (w 0x30440f7434192f2 0x1a7c50186210d92 0x1a5c34e82bd0746 0xfac214833d0676)))) (q (q (q (w 0x103418584a5097e 0x10720f7c51d0662 0x45c33289c5055a 0xc0f784c50fb6) (w 0xcc420684a501ba 0x147428d8005001a 0x14744e241ef843a 0x103406e84b50a36)) (q (w 0x7bc25b80ef0662 0x376002800d094a 0x12dc06e8a4d1189 0x129418581ef096a) (w 0x340028331081a 0x20241cb8a0a800b 0x16e42db8bbf0c8e 0xc0028793078e))) (q (q (w 0x3763df8004801b 0x1ea406e800d0f79 0x160c404400d800a 0x16e42db820d045a) (w 0x20041e9856c81bb 0x16d45df8809171a 0x143c985b90b6e 0x1b4c26241ef8006)) (q (w 0x1ef406e81ef07c6 0x16e425286210616 0x140018793001a 0x142db8647072e) (w 0x2144a887e28007 0x5940b084df000b 0x360e88b150252 0x3763af86250e91))))) (q (q (q (q (w 0x72c0b2400d801a 0x18943c041ef8252 0x18943d1421d8eca 0x3600682bd8ffa) (w 0xf1e09c81330fc5 0x7e4214c6cb0695 0xf1c4e38391065e 0x2aa22b2c0890c4a)) (q (w 0x198e0c8818f09f2 0xd24365819f012a 0x1ab609c81330e06 0x8b4364c9ab0f4d) (w 0x874252810b0d5a 0x103a356c003038e 0x1b24089814b138a 0x147428d84a507d6))) (q (q (w 0x2cb43d380ed0f3a 0x145c006872d0d5a 0x87428781c70aca 0x164a006c00301d2) (w 0x163a369c5a11742 0x3406e46d992ee 0x145c00182bd0006 0x74426f8164801b)) (q (w 0x15960e385648e0b 0x26fc1a58391034d 0x14a4291879f0a16 0x71c0448565078e) (w 0x1d0a0d3c21d01ba 0x2a8c0dc81bd1712 0x1d7c3fe8089078e 0x3a410e84bd034e)))) (q (q (q (w 0x2263128003001a 0x159600186ad01b9 0x15943248397183d 0x2243d7800d01d2) (w 0x1f4c494400d8006 0x15942d087c68acb 0x25da2b2c92907c6 0x15943d146ad85b2)) (q (w 0xc04487af001a 0x22600181a6801b 0x274c04488671711 0x24ca044c003097a) (w 0x1ff40de85658a06 0xc0448743034e 0xd341e3875e8113 0x3fc08387e30456))) (q (q (w 0x22631280030112 0x261a0d3c5171041 0x3400187af0c46 0xd443d7400d8112) (w 0x36001800d06b2 0xbe439287cf1031 0x26ac407408985ee 0x224133822905ef)) (q (w 0x7f440f80850722 0x1e0409081270fc6 0x167c17b47158216 0xbde00184a50c9e) (w 0x2eca398c0730e49 0xbdc2ab879589f2 0x1c54272884b0a1e 0x1d7c25284bd038e))))))))) (q (q (q (q (q (q (q (q (w 0x9a23dfc0030216 0x1e0419683910112 0x3840288144865b 0x32123edc32f04da) (w 0x203c2c9858f0bda 0x202e08584bd1112 0x1f6c40c81e30555 0xcfc106832d1016)) (q (w 0x12f425287150f7e 0x1f0c1cf810b0ebe 0x49c3f142ab8006 0xaac3fe432d8242) (w 0xc006810b034e 0x298400281608557 0x14243cf40058206 0x155c5eb84910e2b))) (q (q (w 0x278c13447bf8ab6 0xf4c00187bf05ee 0x155c27c864085ef 0xbdc40c864f0b82) (w 0x1e041c083910112 0x129450c40898006 0x13e447742f787a6 0x83404482f68c83)) (q (w 0x143c19d833f0c3a 0x1d0c27281151096 0x71c1cf84bd000a 0xc3e180030ebe) (w 0x1d0c081857c800b 0x143fe81a7022a 0x343e1875f097a 0x1e7a002c2ab0006)))) (q (q (q (w 0x2e7a044c4930932 0x3fc4a842ab837e 0x15f6294879e85ef 0x201a3edc115034d) (w 0x1f8a405c0030c4e 0x20d65308161010a 0x6da002c0051015 0x484375480b8596)) (q (w 0x213e32686369093 0x189400248638b52 0x219e1f5840a800b 0x21be37281210ea9) (w 0x22c63aa8a6102ca 0x22f60818391065d 0x12da47fc2eb17c5 0x171c5ea49338a06))) (q (q (w 0x260e090870292fb 0x137c58d870514c2 0x1e8c3a48873141e 0x241c00187af094a) (w 0x343cd872d1156 0x1684364499f800a 0x220e08a88828d93 0x163c13782cf18f1)) (q (w 0x143c0e386d30b26 0x12f4441884b041a 0x82a167c79b0e92 0x82e15086d3001e) (w 0x45444482cf0f4d 0x17345f142a18f36 0x2ecc10d856d0a0e 0x26b436942cf8f4e))))) (q (q (q (q (w 0xcec30e8311059e 0xe7c441884b041a 0x454364840d097a 0xc3d7800d0f36) (w 0x45436482a1094a 0x241c006879b133e 0x1400187af0f4a 0x82c13742a1894a)) (q (w 0x142c00f420b84da 0xa843d142cf8a12 0x343cd88ab000a 0x143d78623000a) (w 0x1ec443340058006 0x12f427283d31766 0x2084287875f038e 0x21040018743022a))) (q (q (w 0xc00687c3047a 0x2b2150c00506be 0x16440b9893500ba 0x124430484970f3e) (w 0xb0432340ad838e 0x2b432085548d93 0x71c3df8883041a 0x1d7c25284bd09ca)) (q (w 0x1d0c08a88210a1e 0xa84407859f0006 0x343e1823d1082 0x2b6002835f0006) (w 0x13e425e864f14e1 0x1d7c410850f015a 0x1d0c08a88070ffa 0x343e1823d1082)))) (q (q (q (w 0x2b6001800506be 0x2eca150cbd917d5 0x141af8807015a 0x115430040ad8006) (w 0x69c05647b18c0a 0x8f44208743022a 0xc002835f0f86 0x103a056c627001a)) (q (w 0x1a44174841d07ca 0xdd44184691894a 0x1a4403382e9083a 0x103425984ff0a0e) (w 0x1e6c11e88410e5a 0x2b40028003001a 0x1e945d980ad130e 0x343cd839f015a))) (q (q (w 0x2b43d78623015a 0x6ec5ac40058006 0xfc428e84c0801b 0xfc626f8862815b) (w 0x5aa348c50b0e29 0x15c20b5c509059e 0x157c31084b9063a 0x15c61e98005094a)) (q (w 0x1d0a38ac1291659 0x1f0a38ac7150cd2 0xe2c3af871516aa 0x10740eb84b88e2b) (w 0x212a3dfc4ff0a0e 0x4643df88218a3a 0x42c59687c30f7f 0x18fc2b8880f0e2a)))))) (q (q (q (q (q (w 0xc3f084a507a6 0xc40380050716 0x21b42a287428e2b 0x219e1c58b551063) (w 0x1efe1e984a50f7d 0x20c22b9c3a10ae5 0x1f8431f88670f7e 0x1c5400180050716)) (q (w 0x1b9a38ac003100e 0x137c3828af50242 0x1b9c03f8aee9063 0x21cc58d883101f6) (w 0x20c626f85330eba 0x20c2433c2e30445 0x20c6002838b1322 0xe2c32685450e81))) (q (q (w 0x2c64002486d800a 0x1934418886d1107 0x267e41387c090db 0xd8c44189c78e82) (w 0x141c5886d06b2 0x177c2c8486d8c9a 0x278e62e841c93a3 0x1b92436c86d0e29)) (q (w 0x4a407d883b00fe 0x74458d87551162 0x4e4369483b89be 0x1ffc458c22d165a) (w 0x1d54500c4bd1356 0x3141a54a0b894a 0x42c59687ff018b 0x282e32688051416)))) (q (q (q (w 0x298426f8b1b10dd 0x71c074856f0e0a 0x1ee418583230eaa 0x141c583191416) (w 0x1ee45b587389417 0x21b4505835906c6 0x20d238ac715000a 0x1b2a41ac7811246)) (q (w 0x1f8c3368bc503f6 0x4a441a80fb0202 0x7442a485430f02 0x1ecc07d81ee906b) (w 0x16940e8875f106a 0x2b4c1e68ae48f67 0xf1c100838b0cd2 0x14744e286688403))) (q (q (w 0x2ee42608113106b 0x203c436c3eb1356 0xe2c3f08201165a 0x1444984ff0b4a) (w 0xc25287430ebe 0xc38a864f0f66 0x1ece252886c8403 0xf8c3048b310981)) (q (w 0x1ecc4078b8d17e2 0x1294327875f038e 0x13e41c587e10e2a 0x143a1889309fe) (w 0xd5c25e84e50006 0x5bc3f142018402 0x46408b83f28c13 0xc2c1c5839f16aa))))) (q (q (q (q (w 0x1f842b1823d022f 0x80400180050f86 0x8b436942018e2a 0x1ece3658c1e8da7) (w 0x13fc1c5883512b5 0x4641f948359126 0x3bc173830b073e 0xfce206838b0632)) (q (w 0x1c52436c38b110d 0x2122100c2010c46 0x8043284715824e 0x248e5b287529093) (w 0x4a44648b550f6d 0x42c002838b1246 0x15c43fa49238402 0xd8c3f98b2d1417))) (q (q (w 0x18f2507c0051192 0x286631083210ace 0x28623dfc7bf0c7d 0x12943db87f30616) (w 0x23240024a198716 0x145078a191483 0x248e49188490402 0x1fcc39b85510009)) (q (w 0x80652089230402 0x802491c9730795 0x1d8a100c8490c46 0x13fc33e48498386) (w 0x26042e74a0f8a0e 0x201c586880e9303 0x99c2d2859f03c6 0x8ac1d3868904de)))) (q (q (q (w 0x58407d87e30cda 0x1ff40e887630f02 0x2542526c75f06ae 0x293403f87e301f6) (w 0xd5c3fe81d10ec6 0x20b44074a4d8ebe 0xe5c1d4831714b7 0x58407d87e30cda)) (q (w 0x19b640c83570ec6 0xbcc59689c1101d 0x201c33680870e4a 0x1d7c52688191632) (w 0xd5c3fe89d303a2 0x45a336c0050006 0x1d8e5aa838b0f7e 0x1f8411e866d0f86))) (q (q (w 0xc3a18003000a 0xef2336c0051192 0x1c943dfc1bb05e6 0x1e7c24b84991032) (w 0x15742ab8ba70a46 0xd3a526c14709ca 0x8b418b8a618752 0x13e40e38a4c94e3)) (q (w 0xc25e88930ebe 0x8043fe80050716 0x1446480030cda 0x15c4458873a8cdb) (w 0x15c61ac84bd0e72 0x17ca458c5450e35 0x14a44b189bd0f8e 0x127418185590c2e))))))) (q (q (q (q (q (q (w 0x22c40dd81508c2f 0x42c30b838b01ea 0x218c26f8571000a 0x16a4100862306b2) (w 0xee230bc4f90cda 0x6b406549bd8376 0x12740488559149b 0xbfc1c589bd1162)) (q (w 0x218c26f85710f66 0xe5c27c80050c46 0x8041ac86170696 0x185c1a681e10cda) (w 0x14449866d06b2 0x8f43b1872e8ae3 0xfc230bc40d000a 0x188c3dc43f186c6))) (q (q (w 0xe2c2a281170ec7 0x14336840d047a 0x15c433683f10c2e 0xe2c2a287548ae3) (w 0x188c00287270c2f 0x15c4458c66d07e2 0x1d022b8c8b1038e 0x1ce2458c8311106)) (q (w 0x15c41ac88b11076 0x2d6a41dc66d0c46 0x20c440287b9169e 0xd8c26f86370b4e) (w 0xfca100c66d0402 0x1d043978b551106 0x1cbc4368005047a 0x15c441d80050402)))) (q (q (q (w 0xe2c2a288048403 0x2cb441a87fe87e7 0x2804085810f0226 0xfcc10387cd0c2e) (w 0x141ac80f5094a 0x80433686230ae2 0x1b4c4d6820a87e7 0x82e2d08359045a)) (q (w 0x141c58883133d 0x169c41387628b4f 0xfcc002838b0cda 0x82a100c2010ae2) (w 0x2324505420b8c46 0xc6425e820b000a 0x1fca105c66d000a 0x1410583f39192))) (q (q (w 0x82e100866d0c46 0x29042b18a190009 0x8f408b87b68ae3 0x15c400288c9081a) (w 0x9a208bc20b0402 0x2742100c1df03c2 0x6fc553420b87c6 0xc941c481f48ae3)) (q (w 0x129425a45a78646 0xade1cc82b68c2f 0x2cb2336c6cb069d 0x137c2ad476386b2) (w 0x20c617989c0904f 0xa0a41ac1e914a9 0x16449a41198232 0x20ee24489b08507))))) (q (q (q (q (w 0x220e2ce85a30ffd 0xa3a1e0c3c11389 0x16c2c948b1814a 0x267e2bb880680b7) (w 0x256236cc6d90b25 0x2643cf495985f6 0x26b60c9819702e6 0x25e2105c20d0415)) (q (w 0x26f632486450736 0x6da4e2c6cb111d 0xb3418349d18d96 0x59a166c0cf0192) (w 0x2772500c35b0252 0x1b0c26449dd86b6 0x286610788989417 0x21f2520c06502a9))) (q (q (w 0xe7c3a5487d89be 0x29ee17184ec94ab 0x14ea190c1e50641 0x1ec3f14a7f8762) (w 0x2a4e0f286a69503 0x2a405282db186d 0x2a61648198814b 0x1c520ccc3511659)) (q (w 0xf144ef47158252 0xf0e1e185b2878b 0x98a2d9c5b512f9 0xb4c05242638b6a) (w 0x1e60e18078814b 0x242a45ac21b1169 0x3ec338490b949e 0x25f60dc89d88ce3)))) (q (q (q (w 0x55a4ecc3c10971 0x1d524efc1bb00e6 0x148c2be4aa58252 0x2a9e14f86008afb) (w 0x26ee36589bb0519 0x6ca554c5df184d 0x7a41924aab82e6 0x1c40dd8154958f)) (q (w 0x2b2e040816280e3 0x1562566c1c70ab1 0x202c45d4acf8926 0xbac17186a89017) (w 0xc5e16c831695ab 0xc924c1c1271305 0x11c1124325861e 0x2b862498554844b))) (q (q (w 0xeea572c1e10699 0x29ee26483b914f6 0x10a2577ca9f0491 0x21e40644b0995ca) (w 0x6da0cec173033a 0x33258ac5290146 0x2c6e05181b708c6 0x1684369805d0f8d)) (q (w 0x2c7e165828e8da7 0x2fc2593c2eb0991 0x71c0ce4317862e 0x2c9c1de419d811a) (w 0xf5c4324b278772 0x13b20f8c1f11762 0x9ce53d8b2704e6 0xc9a432c30d0645)))))) (q (q (q (q (q (w 0x231a27dc38909f6 0xee253dc1bd0a2e 0x19c0aa4b27837a 0x214e32c88529663) (w 0x2cc2520c1131481 0x5dc00f4b318226 0x2cfe2ef8b6c9667 0x2d1601d80370191)) (q (w 0x1c323b1c6d30ec5 0x322179c2ef05e6 0x1aa45414b49813e 0x2d66185889a9507) (w 0x2ed25adc23b068d 0x186c2604b5d8616 0x6bc44f81b696f7 0x273a44fc0a11636))) (q (q (w 0x85c4e74b1b841a 0xfac08a8c6496ff 0x22b41254b87842e 0xe8c3534b8d9386) (w 0x269419b8648971f 0xb0433e497b92f6 0xe8416f83ba934b 0x2e6638a834e9723)) (q (w 0x9125cdc2fb051d 0xa8c1834225844a 0x2e8603d8160973f 0x25125d4c06b18b9) (w 0xb142f54bab80d6 0x16dc39045eb8c8a 0x3ac33247218b6a 0x17cc3084bad81e2)))) (q (q (q (w 0x2ed61f589049763 0x26125dbc1cd0ab1 0x7542aa4bb98b7e 0x9de13b89189783) (w 0x2a2248cc115073e 0x25242c74a8980da 0xe841db49498b1a 0xbd432f86aa978b)) (q (w 0x2f261cd867c8d57 0x25ea5e6c39f0f09 0x13cc286497b8a2e 0x65c0c784410a8e) (w 0x74c2ac4bcf819e 0x2044243872097a7 0x2f560f58b0a8e43 0x16d41a98ad30f51))) (q (q (w 0x244e489834a97cb 0x1ef45f281310b6e 0x16e42db858297cb 0x2fae09e875897cf) (w 0x21125f7c5ed0b19 0xebc1244c01827a 0xd3c3c9820d00ee 0x1ea45f5839718ee)) (q (w 0x16d4323863d0fda 0x1fac5f2873d0b6e 0x16dc2c04be58f7a 0x9c1224beb8b72) (w 0x30461078c489807 0x2b8218dc0090635 0x119c2aa4ae18a52 0x4c41a744678a52))))) (q (q (q (q (w 0x305621d85ce9827 0x2dee562845316f5 0x134c26a852d0801 0x30444f5833c9833) (w 0x306e18580eb01e2 0x163c2c6805f046d 0x1b41858a8680bf 0x5440ab8323008a)) (q (w 0x2a1e0e68bba846f 0x1c2260fc2d90755 0xf4c5254c218376 0xf8c2ef89ae9847) (w 0x309e2938558935f 0x2d02619c5270e9d 0x2b8c3a74b418a4a 0x14642f1864a986f))) (q (q (w 0x100e2658402987f 0x132e0aa802502a1 0x2f8a557c2e5155d 0x1a8a622c38d070a) (w 0x291a0d0c1a11476 0x2b440a88157008a 0xc861c78320948f 0x12dc02280290789)) (q (w 0xa60a881570976 0x55402380490b09 0x28ec646458594b2 0x28d41dd4c498c7e) (w 0xc440238bec946b 0xcec19f84cb02aa 0x133a265ca0d146a 0x2d643704a358796)))) (q (q (q (w 0x312e26f899c97db 0x2e5e1ff85df172d 0xb4411d81d112fd 0x137c1f8834b069a) (w 0x6ec4b3497f86b6 0x2c6e58d834c92cf 0x15da431c4d910c5 0xe2c19381e3128e)) (q (w 0x107c21f8bf498a3 0x2f5430d8816887f 0x8062d4820097ab 0x79c52282970489) (w 0x2fd60f08594948b 0x2c6462cc6230ee9 0x642bd4c5d8efe 0x31861cf89d68af7))) (q (q (w 0x74375835b1101 0x163a632c0190026 0x7843bb8c6198c2 0x80416e8aea98cf) (w 0x226410b876106c6 0x31946338b4f0dce 0x1894381857b0256 0x80600c8013003a)) (q (w 0x74375813118c9 0x1b922bdc0190026 0x1b9c2d185a917da 0x64009801d169e) (w 0x167462e4aeb8716 0x1d92575caeb0eee 0x15ec1008aeb0c4a 0xfc44bd87708403)))))))) (q (q (q (q (q (q (w 0x15ee1cf8c410ec2 0x29dc57287150759 0x4c00e86eb06b6 0x15ec14582850032) (w 0x189438182010ede 0x15ee00e80130032 0x164c2c785ed1269 0x7842bd87770b3a)) (q (w 0x317400c87810402 0x1ca43c086250e06 0x80600c8013003a 0x2da22bdc3531311) (w 0xe7c375497b8932 0xab24c4c3971826 0x2e6437542ad8872 0x2bae3a28397073e))) (q (q (w 0x26225b4c0030edd 0x640098b6903c2 0x2b8c3b84989803a 0x20fe41f851e9733) (w 0x2e643a24bed9366 0x1bc03483c49733 0x1b9451c85dd11de 0xcbc1ae86e10c4e)) (q (w 0xe041c587650206 0x116c5cc85030c7e 0x1de40ef86470c92 0x2da43bb8bf507c6) (w 0x262400e80190026 0x262641c84d68eef 0x1ddc2ef8aeb0c8d 0x64009801d03c2)))) (q (q (q (w 0x2bae00182008eef 0xf9e56283e70815 0x7445c8c370ee1 0xce2562c0190026) (w 0x23d415b881701aa 0xfbc36386c3078a 0x1de43b589b3157a 0x2a2c52289cd0abe)) (q (w 0xd74370821715b6 0x189c372855f158a 0x4c00e86e90dd6 0x1ddc3b28aeb0032) (w 0x1d942bd87290402 0x4c57586e90e52 0x20fa2bdc019003a 0x232428384ff0bce))) (q (q (w 0xe2c31f86470c92 0x304c1cb87790ed6 0x4c374877703c2 0x247a4e6c01d0032) (w 0x247e18580ef01ee 0x1baa545c4570cf9 0x7400c801310da 0x226410f891e958b)) (q (w 0x1ddc562876b073e 0x2bac2bd89cd0dd6 0x6400987290402 0x3bc04d4201803a) (w 0x87c1f785868137 0x1dde25484b68af7 0x254a4e6c4610801 0x254e2f0882d15ae))))) (q (q (q (q (w 0xe7c3758a730e89 0x78400c8013003a 0xe8c3234ac5872e 0x2bae07a8bd495af) (w 0x155a5ccc5c70c75 0x2c643814bf58882 0x64009801d0c4a 0x26443724c1398b2)) (q (w 0x6400e80130c4e 0x217e0dd885e9883 0xf4c40b861b1455 0x18ec2598a2a98b3) (w 0x18ea515c5c10c3a 0x22bc2ee4c5d8966 0x1a2c32a86b300ce 0x199c4ca84ff03e6))) (q (q (w 0x1dac1b4823d18ba 0x17040a383190ef2 0x3b40798c131472 0x1de60f089f68ccf) (w 0x157c51584b10c41 0x177c3bc86ef1496 0xd4437082ef15ba 0x17042fa8c590cce)) (q (w 0x741c68c130dca 0x3162258c0190026 0x77c258832f01d2 0x7400986e50702) (w 0x80462086270032 0xe7c4718b6683bf 0x304c00187e28963 0x199e00c801d0026)))) (q (q (q (w 0xdac18b882d0ddd 0x4f4440834f158a 0x12c43ba87450dd6 0x51c0f0838b1322) (w 0x1c0c2fa86670dd2 0x4c609820103be 0x26ea0efc019003a 0x136426741e1827a)) (q (w 0x8342ca86ee862f 0x191c19f85df0bc2 0x135c085813d0dd6 0x1d3c29381df0796) (w 0x136c09588748ccf 0x135a43ac74f0ef3 0x77c1e588af98ae 0x2ffc0de8b831072))) (q (q (w 0x1084212842b0cce 0x14e2333c4bd03be 0x2ffc471c4870a06 0x4f426b850f0a4e) (w 0x10ac1cf86eb0e9e 0x77c21084250796 0x143c46346678cce 0x27de0ef83cb09ae)) (q (w 0x2ffa515c8c717fd 0x143c293864b1276 0x132c085874f09ae 0x1ae41cf83bb05d6) (w 0x10941e5842b077e 0xbae33381df0842 0x2ffa325c5071731 0x4f426b852713ee)))))) (q (q (q (q (q (w 0x10941e5842b0e9e 0x1bac33381df0842 0x136c51542eb85d6 0x10841758b830cce) (w 0x199e0ef842b084a 0x24ee25e83cb1311 0x135426b850f0ccd 0x10ac1758b831072)) (q (w 0x77c21084250796 0x3cc33042eb897a 0x1dc626466781da 0x2c643118a6c9073) (w 0x108421286250e06 0x2efa4c4c1df0856 0xc53149f78bc2 0x108421282eb1457))) (q (q (w 0x26243f181df0856 0x26e42f186449313 0x48c09686e894c7 0x2ce60818b389733) (w 0x2efe040807b0dd1 0x304e03f80850dd1 0x2aea620c0d30675 0x322255dc55f10aa)) (q (w 0xfdc5f74c5788fe 0x31961778bfc98bb 0x133a633c2ef18e5 0x14e2237c58d08de) (w 0x55253ac40b14ea 0x2ac2634c0670096 0xa5c1de405b80b6 0x19c4974c6b853e)))) (q (q (q (w 0x384072818e925f 0x19c60e1867081cb 0xdee0c8837b032d 0x154a636c52109a5) (w 0xcd22a9c4910c9a 0x27c450889f0592 0xa541498326913f 0x2e4454a86a698df)) (q (w 0x118c22081fe98e3 0x125c4174c7589e2 0x5aa63bc5570aba 0x31dc63fc4970922) (w 0x20ba640c4df0396 0x31dc64088270a16 0x16aa63bc1cb09be 0x31dc48d45ab8c46))) (q (q (w 0x126424981fe9903 0x31de63b8748990f 0x702644c12b0e91 0x7fa0e0c69f0d0e) (w 0x5a43168ba709ea 0x65c0c98031012e 0xc608081d109be 0xe0401884f90c75)) (q (w 0x264431187a50b82 0x31da018c6230f4a 0xc427ac7ad0c9a 0x188c64087488063) (w 0x7fa2a0c54109f2 0x2ecc3d046878a16 0x2e9c24b81ff0a42 0x1e9426f864d0aba))))) (q (q (q (q (w 0x15060e885410c46 0x1e942a089430f59 0xe3450745418c46 0x2644640c5e3070a) (w 0x2494645c2ef15ba 0x188c3d2850f0a82 0x1d222a0c79d0f52 0x143d089258a4e)) (q (w 0x13d42a087830f52 0x1506625897e89eb 0x25fe27a84df1641 0x13e448dc6231235) (w 0x494381497f92fe 0x25fe63b897e992b 0x31de269812f1929 0x260e01889830e91))) (q (q (w 0x72c0b280e9130d 0x13d463b87a10e92 0x260c26f86230062 0x13d607d87048063) (w 0x1ea43ce8c8b0c75 0x1e9456e85e50b82 0x21044c1c2ef0c46 0x19343d686290062)) (q (w 0xba44ef403192fe 0x4ec09a8a349083 0x1f64632497f89a6 0xe7c3cd49878f5a) (w 0x124424b81fe946b 0x15742908c8698ef 0x2d043434c958aae 0x1c3c0e98c950a12)))) (q (q (w 0x1a1e31187a50f9e 0x262c5eb816b0aad 0x1d2429381c71317 0x1562343c6870f5a) (w 0x8344a94b419726 0x11b41324c958b0e 0x11b61f7840e84cb 0x24c264dcadb0789)) (q (w 0x17fa498c50f0a2e 0x177c3224c9d890e 0x32860028782993f 0x23d2651cbb30f49) (w 0x1e82652c06d00ce 0x32a626d8ca78006 0xb5c44102d5 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,991319),(2,92915846799412),(4,548888),(5,67),(6,1677901841),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,6789090952340602355733),(20,32039928772019790211653652),(24,1121520014354227252),(45,8560329690579020873879),(47,8781695141205104771240),(56,22541666271249),(60,549711874340248883555130851476),(68,9150598490336890331256),(77,1787965339506745350),(78,5476443726140886613743508215889926),(82,1040449173412110479),(84,126455716831369),(86,56630687973455),(88,391835709247488007),(92,8412530502476195242009),(93,6174679117),(98,828762946817368167),(110,10604183604),(114,846764701010518156),(139,11342266455),(140,463918595878346759),(141,222108932980789),(143,25994340335139282386731012),(181,8302030243599738110004),(186,860283196406923411),(187,122060556427411),(188,557135889458790364289495687303),(204,1040432131384615062),(205,8228238736213790589068),(206,68007944116079295816859781),(208,1783483732729380896),(211,6510272534),(224,262472304688200871703444914192),(235,1842008535035191302),(236,53881573171255),(237,8707908163811694420101),(238,62126567923729),(239,1335409),(240,549710363957796167558135799953),(247,68010047175525681025196180),(248,55528894136325),(249,10773132750418941878276),(250,10773348923201055662084),(251,10773348927599370608644),(255,981897982156111924),(256,1335320),(259,6778707988),(260,1026915284316102793),(261,1044962114592628775),(266,13503521121193985294396),(270,10939727924),(272,10846928735012546469894),(273,62129655119919),(274,727939572700668332718904606729),(281,1085495069048758447),(283,25994340362177373765050388),(284,55531176108057),(285,1035923583082487942),(287,1085493417432424617),(288,574465840714062717782469148825),(289,8302039248048468779060),(294,827437),(297,56628540252201),(298,1652879341253935148),(299,549707644132933932576710770832),(300,855784546662342809),(302,10134282327),(305,279807395833728110513388732462),(306,15436669071),(309,548905),(313,1819516378978623520),(314,6308732961),(315,3800421126440300519446),(317,53881573187643),(318,1806001728584532012),(321,117661570228367),(324,454916894853013536),(326,549700692219197857197966221462),(327,102266259734690),(336,2292164849161604518157858751168516),(340,779213455983067284),(341,6510313489),(342,6241755206),(344,1067474069577007252),(347,1819512527802261548),(348,981897982156013608),(350,123153356161076),(351,30239925592079),(353,3691380768),(358,594274089346039146732810502280),(359,123709890871443),(362,131404995559591),(371,819754098428919829),(372,1842008533156143110),(373,968354193227153521),(377,92368641335345),(379,99516473852051),(386,62129320009815),(388,56630687752233),(394,98966650945557),(395,1121520017173307590),(397,32039965665479349388754948),(400,29140413947945),(402,29139474219027),(406,9150301217023463555192),(409,88859848212345678522023959),(410,59847953106111429574983815),(416,255044061170305523542269575212),(441,647239),(442,6375989316),(445,8117378134933868019852),(447,104466222637215),(456,103915996954786),(479,80273342496835),(480,3911115110478472429574),(481,3911115115426409390098),(482,3911083585281550499844),(483,9150409306713055330424),(484,887298196832829572),(485,896305396087570564),(488,13355491408),(492,6308732987),(495,13691822212),(496,15302434948),(499,56631426146372),(504,1121528813467279513),(505,125359358771253),(506,12027736550504854511622),(511,1121527164670107745),(512,126457663250566),(513,1035947224662728838),(515,7583809583),(518,1491011),(522,55617339886204343890264127),(524,126457663250599),(526,15053020595190753755202),(528,923326993851793540),(529,884795),(530,932334193106534532),(532,6789226072425796722838),(533,986377388634980484),(534,161085299392611),(535,6778486829),(538,7010591510957521100935),(543,596758434119235746451376439470),(545,77380144857964065150337196),(558,7584014415),(559,262474118076930293647676858374),(563,557139516568425717738950090902),(566,56629412298759),(567,8560329700476840435910),(573,7969961827575153287318),(577,401455),(582,745532),(600,7583793207),(609,2150168177918503742550628370685956),(612,222108462866476),(613,262463237892168246970890264598),(616,901179),(630,1819512527668027438),(634,9187491959788853706899),(637,29140078297108),(663,1008905282778824725),(672,75264524615065277639630998),(674,55529364168729),(680,6778429465),(681,75264524615086170844102863),(688,213861857525859),(690,6510272544),(692,56631627382820),(695,1026919681288339477),(696,6510329873),(697,491567),(701,60480052191239),(702,9150598493085333971064),(706,3800484196624749502471),(708,6241869886),(716,1121527164602982497),(723,88255274419400942389723140),(725,1121528264248836264),(728,385063),(729,34156176199688194714189870),(733,262472608247911428357827690528),(734,47833453879321),(738,4665503919507254193337581129949334),(743,13429734148748914294828),(748,131957302001836),(749,131957301805228),(750,6778568712),(757,13503521121195059167295),(760,131957436039342),(761,131407076245678),(766,55529364168745),(772,9150301218121834332280),(773,6778789975),(774,62126568210477),(779,6174728260),(800,14831886418),(805,925773),(810,1751936540138848260),(811,463901000940683289),(812,1769950938648330244),(813,53199193144132843315757192),(814,53331817504836),(815,1751958533056086060),(816,1823994134176776196),(817,87971266199692),(818,1842008532686258180),(819,1823994134646661126),(820,37387422310425),(822,6752283041383941660822),(823,3252501),(824,999920074226868371),(825,3318037),(826,3350805),(828,3252503),(829,47833319546887),(830,262470492037476332793191841836),(831,3350807),(832,1008890439170834528),(834,3350811),(835,77380439947313652381941812),(836,1085469776657326242),(838,3219749),(839,3252517),(840,1117016417478754424),(842,3350821),(844,3252519),(846,3350823),(847,1769972931565568044),(848,14646976032994075500562),(849,1783483730447679532),(850,6789226074075533926550),(851,1819512527466643500),(852,1842030525603495980),(853,277330607474187983474303238160),(854,131957435982015),(856,3350833),(857,14352044320389790793794),(858,14499618272979467206722),(859,14794766178158820032578),(860,80273342496875),(862,3252551),(863,3318087),(865,14942340130748496445506),(866,218259904036963),(867,14610298737421724516418),(868,4161134631),(869,860288145685758111),(870,1044962120432017543),(873,9187518997881305768087),(874,7969961814377993674887),(875,745540),(876,1080991469421314214),(879,3318111),(880,756685010740740136),(882,1026900988382969956),(883,1080944183911415920),(884,963850593599782998),(885,819735405523927094),(887,1035908187637710950),(891,684626311486185496),(892,47830433710100),(893,684627416702812184),(896,1008886589873487968),(897,810728206269186100),(898,9187491959788853706900),(901,454900949786730532),(905,9187491977934352736390),(906,716156463525953590),(912,16107004001),(920,1116971880478351369),(921,712781),(927,43985163067409),(935,86871217586308),(941,26391030702085),(945,1121523315171057833),(948,16106971203),(950,483360),(953,53331481591825),(955,6174179347),(956,1013428126947205273),(957,279256165937225769),(958,6174416941),(964,2150098844208105591415721020260358),(970,14831886423),(975,1117012568181407864),(981,901175),(984,62129655373872),(985,75262384554053699334561942),(991,62126433706001),(995,1044962120432017577),(997,77380144857964065217847501),(999,7584129041),(1001,1035926876180766772),(1002,62129789599789),(1003,8301953676907440758934),(1004,1080990366486618164),(1005,53332152868889),(1007,1071984270166646953),(1009,1116972980930379896),(1014,876597),(1020,18611342114118500549486965647818752008),(1025,53330475032593),(1029,67102098400679855119319182),(1033,77380144857964065150599372),(1035,6778667028),(1037,56631157776466),(1038,101167217877125),(1039,846777897163497605),(1040,5839118391),(1041,247715573369307155),(1042,32989308690457),(1043,77380439947316950446899353),(1044,29139205824520),(1045,144296340263207871467024375518977994047492),(1046,7584145470),(1047,1013432525396541492),(1048,7584145425),(1049,34088551882774),(1050,2150098843603716500108249126813702),(1051,6936791011218947203212),(1052,29139809804310),(1053,53330877685777),(1054,60480052568134),(1055,262472306053458114634320543810),(1056,1842008533156110342),(1057,55531511775268),(1058,1121520016703086742),(1059,1819512527600820256),(1060,6789163014883583901829),(1061,770103),(1062,1013422626436186257),(1063,9187564043776003080376),(1064,7010478905023045746830),(1065,2068969203979667413389927084244996),(1066,56631426015279),(1067,30240126828564),(1068,30240126607365),(1069,8191070525740457050254),(1070,12818186272),(1071,22541666254865),(1072,101167351906367),(1073,9187564039927041032361),(1074,32989308690452),(1075,7584186415),(1076,833250047327371304),(1077,105015844151461),(1078,3691421716),(1079,8412404431376664789092),(1080,1026904285508378648),(1081,10805780576),(1082,68010010345071434842292356),(1083,1013432526134640680),(1084,1013429776952729733),(1085,37387422310420),(1086,9445854485756329459865),(1087,131407076188334),(1088,101166009729078),(1089,1121528814003601508),(1090,4026982432),(1091,32989040254996),(1092,6912925718),(1093,55529028624425),(1094,7896026174210978521129),(1095,1121500773102117017),(1096,532369834232716843631435153543),(1097,753717),(1098,1121498015665127448),(1099,3691397158),(1100,3691421734),(1101,454896551270432809),(1102,7969822190145161461893),(1103,37222724788102937235504225288597864583),(1104,554661822473859659052858130574),(1105,6510272579),(1106,45633759518740),(1107,13540387581146570522690),(1108,2271904730338006202848682145497134),(1109,6510272567),(1110,83572547723273),(1111,118210788769854),(1112,6862963503626974257287),(1113,32989040255012),(1114,56628540219439),(1115,34088551882790),(1116,101167217287265),(1117,67102098387169056237207694),(1118,6789217066326187851929),(1119,968374535400382488),(1120,824242304827154456),(1121,1918569481602930360324),(1122,6308945990),(1123,62128917299232),(1124,794677),(1125,26391030841369),(1126,1080989267109191734),(1127,62128917282848),(1128,62128917282841),(1129,9445818464106941382829),(1130,10773389486384832880644),(1131,3557163040),(1132,62125158744072),(1133,29140078370836),(1134,508960088904769561),(1135,925741),(1136,7583735853),(1137,7584096350),(1138,986407080079646870),(1139,43985163067417),(1140,1941564),(1141,62129655382057),(1142,6778748948),(1143,6778749010),(1144,8781690619454541864968),(1145,136901278072884),(1146,1787965337157812228),(1147,136903559774294),(1148,1026919678671028276),(1149,91820294217736),(1150,53327991832584),(1151,2292174757216165550150445827498030),(1152,55530035159065),(1153,118761685434463),(1154,38487470710809),(1155,125356405727284),(1156,109405970702361),(1157,504459239667384364),(1158,88255311515560969450618884),(1159,125356539945014),(1160,6174646341),(1161,101167351906414),(1162,98967321542696),(1163,7584096323),(1164,56630687752217),(1165,1121528260690935860),(1166,756695457309204614),(1167,212945636320753040922190716934),(1168,8707709976289488437393),(1169,7342632904284024488068),(1170,1013432526134738996),(1171,22542136057876),(1172,6510272582),(1173,391858252256043033),(1174,999917328065290399),(1175,30238717452295),(1176,7969885251531302494260),(1177,6510231572),(1178,117661570228358),(1179,30240126844950),(1180,815235105438089240),(1181,67103315818230876375924868),(1182,2271899778577775274351287710793772),(1183,47833453846550),(1184,13429734148748914294845),(1185,7584129116),(1186,238708374114467845),(1187,1941557),(1188,1071984270166900942),(1189,7674638263316085088398),(1190,72845455256526777146785932),(1191,454892702174330905),(1192,87421241950355),(1193,55617339958263587195772998),(1194,4021845116713506611219),(1195,490917101146767368),(1196,72845455265533977341075592),(1197,7584145502),(1198,11207630901),(1199,8191075032088595030158),(1200,8191210140077684605070),(1201,14966907031),(1202,113260906021007),(1203,32988100501521),(1204,12819210398),(1205,1013430327178879174),(1206,12818227248),(1207,722989929860829607499663720452),(1208,60480052568102),(1209,109413756493959),(1210,846777897162416149),(1211,131957435981998),(1212,33551491928950896100589612),(1213,8302034751047588896913),(1214,9445746396616224137249),(1215,8191327264454925869188),(1216,277331515939669825596911108140),(1217,1121495270845481001),(1218,62129655570480),(1219,8855473082257436475433),(1220,80273342496881),(1221,5192893613644031862410344918155316),(1222,9445746394416664912032),(1223,9445746396066469306528),(1224,7584129084),(1225,130857386434599),(1226,62129185521700),(1227,8597223179276330131606),(1228,14905203422929881440260),(1229,7969822190145161576581),(1230,9187564043226247266488),(1231,74962108724252676436459620),(1232,62126970511368),(1233,127558852329543),(1234,2251609936497372893390938084573223),(1235,846777897163235461),(1236,1080981565830127687),(1237,56630687973398),(1238,5030582337589516297595698359206008),(1239,74962256302693472711598151),(1240,43985028849681),(1241,827483),(1242,828762946817564807),(1243,1040432681274491015),(1244,62128782958640),(1245,549700692145365843807275499665),(1246,3800452667032264523820),(1247,101167352111254),(1248,62129319575569),(1249,131951059410985),(1250,9187302802008038432921),(1251,8855256894083166601269),(1252,62129655119889),(1253,72846082459336082153635976),(1254,126457864577158),(1255,56631627538470),(1256,549700692145365843807275499662),(1257,1116993323170717816),(1258,71939277558301698171330705),(1259,1957950),(1260,32039855003058992589193222),(1261,2271892347914856037619194541916176),(1262,75263602088697212062343316),(1263,1677885457),(1264,62128917086216),(1265,2150158273491163044391430960373764),(1266,14610298733023677939778),(1267,17614360274996717775038350706438455300),(1268,968378385838825631),(1269,14647012062339038109700),(1270,6510305342),(1271,123314603042287727034376258),(1272,155037179535383),(1273,495452590638030889),(1274,2271899778577775274351287710793789),(1275,62129319985239),(1276,62126433837088),(1277,1783483732796751938),(1278,968361341395042451),(1279,118209647992979),(1280,75263602088697212062343304),(1281,15053034108739421585474),(1282,2287643990609495269397),(1283,6174760980),(1284,262470492037476332793527459884),(1285,32039854985043497655459884),(1286,34088551653395),(1287,32039965665502441817620524),(1288,6510305348),(1289,6510305312),(1290,454908646972080165),(1291,7010586999661312336025),(1292,30240126918697),(1293,463924642386993193),(1294,26391030824985),(1295,62129320009798),(1296,56629546901545),(1297,7674638256168252801157),(1298,6912958551),(1299,55530706247705),(1300,7584178256),(1301,981902380337037433),(1302,15301746755),(1303,6510215200),(1304,876604),(1305,7584129121),(1306,100067638239284),(1307,876636),(1308,827469),(1309,753723),(1310,53332622934041),(1311,56631425687559),(1312,391835709717291015),(1313,22542136057861),(1314,463926289976598566),(1315,32040260876464611278397460),(1316,56631426277455),(1317,59380540940356),(1318,552184128711348520985161769100),(1319,876638),(1320,770107),(1321,1918569482702643314692),(1322,12215107647),(1323,1819512527466668073),(1324,56631627014151),(1325,1117019159479066686),(1326,53332622827552),(1327,6510207008),(1328,824254950217605270),(1329,7583948848),(1330,490947890223923237),(1331,454914694219014180),(1332,53330877489160),(1333,30240126869509),(1334,1026940575633997924),(1335,3221610528),(1336,72544072604064735619702934),(1337,968378385771577503),(1338,65289927034734947135520836),(1339,104465954168995),(1340,6510207038),(1341,62128917241881),(1342,72845418376549429549342860),(1343,436900847075975229),(1344,74959046177398833338679416),(1345,277332120402588641210264829996),(1346,12064648055249806393410),(1347,5192910944804581875748040850210961),(1348,55530035027973),(1349,2150170653798176453410861072367660),(1350,999917878961037335),(1351,7674638256168252850309),(1352,53332488609824),(1353,122105418752059091603234853),(1354,14942340134597927993410),(1355,14610298741271156064322),(1356,794691),(1357,43985162919943),(1358,463926291654434857),(1359,101167351906343),(1360,1080987069898653895),(1361,6510329888),(1362,1026921330623307876),(1363,508967235126427693),(1364,127006881472551),(1365,8191340761509778415766),(1366,72845455265533976401526924),(1367,3020234784),(1368,8560329690579020873862),(1369,8117490733720645304465),(1370,72845455265533977341075596),(1371,131957436063918),(1372,15089670863666976956420),(1373,56631627210784),(1374,6778798157),(1375,14646949005897947717636),(1376,56628540227631),(1377,144296838723706290810476723457673614475268),(1378,14429741119),(1379,238718270792957957),(1380,32988368936977),(1381,65287897906426778783719557),(1382,9445746397716005126303),(1383,77379554490089513927573649),(1384,55531511422981),(1385,884789),(1386,1842034377115516977),(1387,7382458423),(1388,557139212270719285252192338054),(1389,55531914207237),(1390,62129789771824),(1391,101167217287260),(1392,68010194893606652984156305),(1393,123709487833241),(1394,101167352012950),(1395,999917878961954969),(1396,65288783476248604302254213),(1397,55528894308377),(1398,1035946675980648595),(1399,6789226060323517440008),(1400,7969822189595405721735),(1401,6198786132583686111272),(1402,7969822190145161560199),(1403,756688860038086696),(1404,1121496924274548889),(1405,6913007703),(1406,83722024154955344087973954),(1407,6789122479188201316485),(1408,6752265023136403062824),(1409,815243901531111464),(1410,9445818464103182475345),(1411,55528357437448),(1412,828762948294140054),(1413,6778798116),(1414,6913040420),(1415,1035925232349929606),(1416,6376087572),(1417,548917),(1418,68009715161141307633746065),(1419,3691397142),(1420,7584129077),(1421,6789226060327208919127),(1422,53327991848980),(1423,860289795288826018),(1424,9445746397716005191833),(1425,53881573138485),(1426,1035949974583173326),(1427,53330475188249),(1428,8302034753247350751377),(1429,68009715161149554038136982),(1430,1040432681274646678),(1431,9194487876),(1432,47830903496711),(1433,999920077381402771),(1434,8302007711854148894868),(1435,62129319895062),(1436,8301863595016805597320),(1437,86871083065377),(1438,86871619936289),(1439,16039944209),(1440,9445746397715199426620),(1441,118761685901462),(1442,7674732831760427630725),(1443,1826871),(1444,62870046294216368882516103),(1445,9445746397715736666272),(1446,3691421721),(1447,7584145463),(1448,9187523510829600923783),(1449,9445746397716005191839),(1450,3691421718),(1451,8302007711854148878472),(1452,454896551404675113),(1453,569509848836932694865106616454),(1454,463901001746030614),(1455,72846082666534655126773920),(1456,968373436022988947),(1457,7969714099905478328343),(1458,794684),(1459,4026982448),(1460,14362632313),(1461,47832447229977),(1462,7584202769),(1463,131957301805245),(1464,123709958086810),(1465,62129789599785),(1466,999917878961758361),(1467,8892253978219376681096),(1468,6936696432327499325573),(1469,463918595811434566),(1470,7584202829),(1471,463926292795285545),(1472,9445746397716004733009),(1473,981897982155882520),(1474,84023517582450822507331602),(1475,463918594066292761),(1476,614085967227482249434072531092),(1477,8302034750497363517593),(1478,1080947483116642340),(1479,14905446627756126617644),(1480,3154452512),(1481,1810492),(1482,59928753053766),(1483,1121523866067017815),(1484,7896030706402270937174),(1485,8892168410377017901201),(1486,6510272532),(1487,1080967826297438376),(1488,55616491349509745386070151),(1489,34087612129297),(1490,53332488675408),(1491,9445746396616225054880),(1492,123615875086324775648419849),(1493,238713322386694149),(1494,15089733919008555704326),(1495,663629),(1496,633898146602654646518249029806),(1497,6778749015),(1498,463918594938707993),(1499,77379554490089513994674321),(1500,130299712036912),(1501,633900261816965561004399526040),(1502,33539064520742),(1503,7895895594564756512854),(1504,68010268698602297355346065),(1505,10846928735012546469897),(1506,4026925103),(1507,8486502191234995634310),(1508,262470492037476332793527386156),(1509,671821),(1510,100066832932904),(1511,537322803057351498137164939400),(1512,65289927187903518518485139),(1513,9445746397716005126289),(1514,55528894308372),(1515,9445818456959444689056),(1516,62127776063527),(1517,753709),(1518,999917878961823879),(1519,999917878961578119),(1520,68010268423848631332905102),(1521,262472003526792244406432153644),(1522,7181353014),(1523,7181492262),(1524,1116976830227726456),(1525,7181492294),(1526,262473817247648639066344882242),(1527,1085495069048955078),(1528,1071983720276615337),(1529,8412679160296561352741),(1530,77379554490087315038904480),(1531,2028404386586195586886435954900998),(1532,65288783422205408773849233),(1533,262460819745340580137078677510),(1534,62129789739056),(1535,1008926177124515936),(1536,1121520016703283359),(1537,216195324652363781),(1538,454892702778335252),(1539,8560118009301034123397),(1540,824258249356419222),(1541,67103352950413652806238343),(1542,8707908163811694452869),(1543,7584186447),(1544,2150098843603716459575852614696964),(1545,7895967656007152246870),(1546,13429734148748914237484),(1547,43985028849689),(1548,8486475169634077294726),(1549,65965089389670053909351535265074847765),(1550,13503521126143398363185),(1551,131404458836150),(1552,86871082541081),(1553,7248601189),(1554,8486430124841710526607),(1555,77379554481079565960872095),(1556,77379554490056522269859873),(1557,130857454854183),(1558,1040449723704877209),(1559,62126568210473),(1560,454892702644117512),(1561,8302039254093500825732),(1562,283753167957860360),(1563,8302003191211621400708),(1564,968375087236694169),(1565,7969822190145161576595),(1566,7969822190145161552008),(1567,62128917176382),(1568,279253416822349843),(1569,62129319977008),(1570,32040039493016631397294126),(1571,62129320009776),(1572,32039928826064088204853294),(1573,9187564043226247004313),(1574,29138736037896),(1575,7248535643),(1576,1044961020785106964),(1577,463901001410486280),(1578,14905446626656480772140),(1579,6510190624),(1580,7584129044),(1581,534850247008244319655849689222),(1582,1085495069049020623),(1583,2190762707686417882119095995187244),(1584,127558852329527),(1585,91812442480665),(1586,62129789739049),(1587,62126568153129),(1588,21442624430087),(1589,7315234848),(1590,1013430327178879126),(1591,29140346839060),(1592,2150175607069490846927850014318624),(1593,4161183792),(1594,1004424226965717044),(1595,8892344073304956895284),(1596,67102725612504056029503623),(1597,2150158270771006118243477641109550),(1598,14647012043646870560774),(1599,8892344074954224336948),(1600,34156250058730329927557166),(1601,2150190453584401461496005454520324),(1602,117661570228375),(1603,8302016732799110881332),(1604,968372886200049716),(1605,34156065568771594695065641),(1606,262470492037476332793393266734),(1607,238717171281231877),(1608,56631627259945),(1609,212945636062480593548761677828),(1610,55617339719571157677695046),(1611,1319612968828518444),(1612,884827),(1613,262473817321381567767473627142),(1614,62129789829217),(1615,1957982),(1616,810706212881858600),(1617,1026919677261701172),(1618,1787965337627672585),(1619,117659824758836),(1620,8302012213254752772148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c178807511e1 0x166c2c64cab8f5a 0x118423289430f4a 0x1184249870f1956) (w 0x1eb427c816b08ca 0x1196213850c82d7 0x11040b58cab893e 0x14fa63fcc7f02d7)) (q (w 0x165c0ed4cad837a 0x16fc1e689070f06 0x18ec20588e712fe 0xf8c644872d0e92) (w 0x76e3b284d3099e 0x63c07d81010855 0x135c0d883fd017a 0x18fc1c087490256))) (q (q (w 0x139c0e784f30eca 0x13e463a816b03b6 0x109c250862908ea 0x5ae63f84410a1a) (w 0x1e820edcc8909a5 0x11d40b58ba5974a 0x5ae63f87a309f2 0x6c263fc7d90c8d)) (q (w 0x32be4e6805d013e 0x32b627c84751959 0x19f407483cf0975 0xde42f48bdb031e) (w 0xe5c1d586470a32 0x6cc49682d7017a 0x1d240958caf10b6 0x7fc27484f31476)))) (q (q (q (w 0x31d43d4879d092a 0x14fc0dc85390882 0x13e423a816b0f4e 0x12821d5ccad0e5a) (w 0x110429983ab08ca 0x31d42a3898a8757 0xeac3d1854b0a9a 0x1c3c3ec8b6c8757)) (q (w 0xeac3d68509190e 0x2a84267416b82d6 0xeac2208c7502d6 0x5ac2a38caa82d7) (w 0x5ae65384410756 0x246a1d5c62311f1 0x5ac3d784f918ee 0x28ba232c7a30a12))) (q (q (w 0x128623281bd08ea 0x2dd20edc4dd03b5 0x1d245d284cf89ba 0x13e423a84a10e5a) (w 0x5ac3d7846518ea 0x6f40ed872c82d7 0x1196295874883b7 0x1286295852d03fd)) (q (w 0x1d22279c1350e05 0x25c22645478ef2 0x1d241d38a728a9b 0x1d9417d8301051e) (w 0xf5401584b885f7 0x29441a0491b83ee 0x19761e7865c8683 0x19224c5c59718b9))))) (q (q (q (q (w 0x116420545eb8bd6 0x28be28c84770c8a 0xfd2550c07b1691 0x2dd620584130092) (w 0x14e20f0c1c503c1 0x288a5d2c51908ee 0x5ac2ab4a238106 0xf1425a416b8ab6)) (q (w 0x6f44424c5d81e6 0x31de09b834c98eb 0x13ca655c5a50c25 0xc444d244f38276) (w 0x2824323833b067e 0x1d224d2c84b0a26 0xf6464644f389e6 0x32363248645058a))) (q (q (w 0x29f2656c0551691 0x27c0654caf8122 0x32ce1cf88029963 0xee01d844907bd) (w 0x2c7a224c45116f5 0x215a58fc3790546 0x25164a280f1004e 0x103c2fd83e311e1)) (q (w 0x9222fdc077182e 0x23c61778b731552 0x134a554c13d1659 0x315c33e4b2d827a) (w 0x1b9e4c486e696f7 0x1dfa366c3fd0d99 0x41c02041df83be 0x5cc2918be08eff)))) (q (q (q (w 0x1e2c46c87ee97c3 0x32d609f89b691b3 0x1eba65bc13d0e8d 0x329c3d74ca99952) (w 0x116c27588a89973 0x192432382bb0bf2 0x2b4c21e8a31076e 0x229a15dc38b0c7e)) (q (w 0x18fc31e8215087a 0x192422d863f09d6 0x49c5d042158c8e 0x28c624e8bd2914f) (w 0x2e8607a86270ec9 0x205a5e9c1490771 0x1a4c32a86670952 0x32ee033806d0d16))) (q (q (w 0xf8c2bf88f10f4d 0x232c03b841116e6 0x15fc3d348f185de 0x1d222fdc5df0bf6) (w 0x314c3cd8cbd925a 0x1a8c1088666997f 0x129c27f8a3b096e 0x1a2c349868f0d66)) (q (w 0x1e743d4829d11aa 0xe6c13d83b68423 0x1584359865f094e 0x1e743d481f70d16) (w 0x7845b3879a84f7 0xa4414c87490a4e 0x84430082c104f6 0x232c3148cb90eca)))))) (q (q (q (q (q (w 0xf3c2ee82ef143a 0x1e8c23c840f07aa 0x1044245870f11ba 0x2ee42bb421180ee) (w 0xf3410885790b5e 0x17d42ee840f0f4a 0x78c03b823d0c52 0x17ea108c2ef143a)) (q (w 0x9ee3008605080a 0x12e22b0c5f711e1 0x1b0435a82e9094e 0x249465f45af8d76) (w 0x11e420285af07ea 0x2ff430187a30902 0xf8c027827b0ac2 0x1ea417788cb0422))) (q (q (w 0x18a465c80030f3a 0x12ea108c72d00ee 0x31b443c427b98ba 0x30742418254880b) (w 0x158614b863c84ab 0x102a2d7c38d076e 0x117422a85cf07ae 0x2e521ebc5b70d86)) (q (w 0xab6156863b086e 0xf5c22a8a9b11e9 0x130425584ad0cfa 0x2f8c37a8645098e) (w 0xf5e35386a90d46 0x1924256c2c50c89 0x17ee0b881b4898f 0x2e62201c05d0805)))) (q (q (q (w 0x14ac26748798262 0x23760e68b14899f 0x32a2478c59717dd 0xfdc2374b158062) (w 0x2a0e2db8a8288df 0x10fa4ddc1c51375 0xf4c421443f888e 0xc960758324888f)) (q (w 0x682421c50f1275 0x2448f41a1946e 0x24ee5278c8c923f 0x9060fd8241047d) (w 0xc525cac4070d4d 0x148c5664315838e 0xe345644acd8a12 0x2e6624884729593))) (q (q (w 0x5bc5dcc0150dcd 0x146c2f54bef82e6 0x22ca37fc6ff083a 0x30761c7863d053a) (w 0x29b262ec4eb0c7d 0xba2646c4970922 0x32a60ab81550222 0x146454b841d194a)) (q (w 0x19941748822997f 0x208e654806d00ce 0x175604c85d50899 0x2f1e00b8137178d) (w 0x33063ff89431019 0x1d043cb89011009 0x204c1cb8cc1105a 0xfdc05485ad069e))))) (q (q (q (q (w 0x189c26b83e308d6 0xdc41b7833a8153 0x24062848b2086e3 0x250a2a0c35b0a81) (w 0x12745564b219916 0x322e588883e955b 0x330e24985250aa9 0x115622a84530c89)) (q (w 0x5bc0c78b1f0369 0xa1c1834cc592be 0x70c55542818502 0xf14652846c860f) (w 0x129c25483e70d8e 0x11b64da8166878b 0xf024f9c5e113e5 0x2dc2663c51b0a3a))) (q (q (w 0x13c42864b7182e6 0x2972286c1950362 0x1744504a5d8a2e 0x11ac05282d9126a) (w 0x24d455840a592ee 0x864032824885b3 0x229e0e488a69143 0x12dc25384a90781)) (q (w 0x141431d49778976 0x29e412a867d0b66 0xcc42068647070a 0xa541cf89ed0906) (w 0x33260de8c750586 0x332e27f850713b5 0x217c0aa804d05d1 0x114420e89db0376)))) (q (q (q (w 0x241451c89b3144e 0x2644666c07707a6 0x1e8405c87eb0f8a 0x3332667c56315d6) (w 0x1a8c46582c115ba 0x23d4667838514ae 0x2e43f587c50cce 0x2c1c2b18aeb0f42)) (q (w 0x2c1e07980ed00ee 0x24142fa804f11b1 0x8f43f587c5199a 0x1e8405c807707a6) (w 0x2366583856315d6 0x1f1446c8c591999 0x2bac3d080b90fd6 0x2af464d48d98ac6))) (q (q (w 0x19fc5c24abd8c36 0x129c254841d1412 0x2ea40ab467f8c3e 0x88c5074b0782a2) (w 0x237c2118c0f1286 0xbbc2e0879d0f52 0x2ea64838bb48447 0x249418b4c9b8ac6)) (q (w 0x1e84483890507c6 0xc5e3d785631936 0x1a1e32684d90d0d 0x1bfc25f82e90df1) (w 0xf8c2c685df0c8a 0x88c3ce87a907da 0x158c48389050f4e 0xf9448243ed9472))))))) (q (q (q (q (q (q (w 0x241c34387a107da 0x1ebc18b87a70b3a 0xc5e11187ad0ac6 0x17ac4bc857f1489) (w 0x1bf436e851f0c8a 0x289c22886c30d6e 0xc2ee8a391366 0x1dc111879d0f52)) (q (w 0x1eb218bc3170a66 0x13e465143ed9306 0x193424e86230ab2 0x1e8c38781cd07da) (w 0x145c03887490a1e 0xfb63cd81151096 0x328225fc93f0675 0x1235bc7a91306))) (q (q (w 0x16cc30040058f52 0xe6c22e895b0a36 0x107c3eb46dd8742 0x24fe1cd8ba28dff) (w 0x18624c1c3011735 0x1c3c24e898311d2 0x1d941b68385127e 0x1eb432680310e5a)) (q (w 0xdb600287830d6e 0x16741b6831711e5 0x1adc3d680310e5a 0x239a18bc0050f06) (w 0xdb63e9872d08ea 0x7dc109829b0139 0x1a4c335824b0492 0x3cc076866711ea)))) (q (q (q (w 0x113c45080770f3a 0x7fc27c8bb302ae 0x1dc0e38acd0ab2 0x206a04ec82f0e92) (w 0x2745eb829b8a1e 0x1e9c3268749038e 0x1adc3d6836d094a 0x1e0c39681bb05da)) (q (w 0x32ba04ec031000a 0x26ec5eb81ff0602 0x113e0e68765159a 0x326c2f987cb0f49) (w 0x90c2948093156a 0x1adc3d6836d0c9a 0x1d2404e870f039a 0x143c1872d0f4e))) (q (q (w 0x24742bb42438062 0x2d145cc80c90c0e 0x28c3d2808d151e 0x4cc0ff8bb30e06) (w 0x2f5c27c84030272 0x90c0b58559089e 0x27438781cd159a 0x1eb4326836d0e92)) (q (w 0x143c180310d6e 0x2ea4396409d862e 0x1e9c00287830062 0x1eb404e85a3062e) (w 0xc439683ed0d6e 0x2632002c0050f06 0x1a1c3d04031838e 0x199c353409d800a))))) (q (q (q (q (w 0x321c1e8896a82d7 0x149c0e6855508ea 0x23e427c87490f4a 0x188c3d287cf0e1e) (w 0x1e8404e87ad09b2 0x6f45514005800a 0x90e287853a813b 0x288a0edc46503b5)) (q (w 0x12243878303038a 0x140c3a4853f08ea 0xc5e00287a303b6 0x13cc26985030485) (w 0xc5c00287a303b6 0x1eb428183aa8487 0x90e00287a30486 0x14ec0de812b0e59))) (q (q (w 0x2c9449884d50a62 0x140c121841f0802 0x32fa18bc0050f46 0x27b40a880ed18ae) (w 0x4ac39681bd147a 0x1e743d48b430216 0x1e8c1cf85030e92 0x90c18b81ff000a)) (q (w 0xfdc4984317801e 0x1cb21b6c0050f46 0x1074269812b1046 0x54218879d0f52) (w 0x14ec287851906da 0x140c3a4824313da 0xc5c00287a3073e 0xd8c09588488487)))) (q (q (q (w 0x1d2412181bd0e5a 0x1e8a121c0050f46 0x306218bc0050a06 0xd643a48aa9027a) (w 0x90e121879b001e 0xdb612184f309a5 0x1cb4387836317f1 0x14ec0dc81bd037e)) (q (w 0x143d18317099a 0x13521b6c36d0a1e 0x90e121836d09e6 0x1e6c3a4813d09a9) (w 0x274396436d968e 0xeae28780050f46 0xc5c002853b0f45 0x2cbc62d43d18a1e))) (q (q (w 0x241c65683e30eca 0x14c4387849b0126 0x6e40ed81bf03fe 0x158c11187ad07a2) (w 0x90c3c180050f46 0xeac1b684cd08d2 0x322426981db91e6 0x14dc638436d8e5a)) (q (w 0x134c08581548757 0x1e8c0ed8077037a 0x90c3c1836d000a 0x90e311890683b7) (w 0x143d185030c2d 0x76e12181db0f42 0x242a121c61d1435 0x1d240948b090522)))))) (q (q (q (q (q (w 0x1e6c44a83e507d6 0x145c455892911c6 0x1e8400287a3028e 0x1e8a1b6c1db09ba) (w 0x2e5a1e8c00514f6 0x1e841e887ad0b3a 0xf4600287a30e5a 0xf96002809d0f45)) (q (w 0x31dc17f8c070e05 0x4f41ac822d0f66 0x1e6a1f6c59d0eca 0x132432344038f56) (w 0x2abc209847f152a 0x1b341f6878300ee 0x16741ff85df0806 0x1ea446783d30f5a))) (q (q (w 0xf943a481bd0f3a 0x143d1872d062e 0x1e6a18bc3d111e6 0x1e8c0de879d1046) (w 0xdb418b43d1800a 0x21fc4e688d2862f 0x24b4317862b12e6 0x4f41a586cb0752)) (q (w 0x1464289841d07a2 0x1d2451c853b0a1e 0x140c27188cf0f5a 0x76c3ce87a90eca) (w 0x1e8c1b6872d037a 0x18c418b87a5000a 0x3262002c62303b6 0x76e37a841d0b9e)))) (q (q (q (w 0x253218bcc6b0c79 0xc3d7436d8122 0xa6455f43d1800a 0x26540798c0f13f6) (w 0x31642e089431322 0xa661e9879d0f52 0x24b21f2c13d14e1 0xa643d243ed8a4e)) (q (w 0xf943d6823d0533 0xf961e887a10e92 0x17721ffc59f0fbd 0x199c264444f9346) (w 0x119630d8647102e 0x32ec23289071219 0xa44227806d00ce 0x177c3a4813d0cda))) (q (q (w 0x1ea43b2856307fe 0x167c116823d0f3a 0xe5c539874887ff 0x2fc42ef844f8c8e) (w 0x8b41f283ff0f4a 0x32f21f2c3d10f42 0x113c2c586450a1e 0x8443d643ff8bbe)) (q (w 0xf441ff87a08423 0x1ebc108878287ff 0x113e0a3800507ca 0x7dc34a845503b5) (w 0x103c14983cf07aa 0xf8c123824911ce 0x165c2c7858d041a 0xffc03b844f0bea))))) (q (q (q (q (w 0x1e0c3ce87a90f4a 0x2dc24743ff87ca 0x13c0aa82490a6e 0x1b3c2f583f5009a) (w 0x1b1c35986fd0d7a 0x26cc48284510d86 0x28e41e98077144e 0x88c2bc879d0f52)) (q (w 0xf441f2878307fe 0xfdc2928b8a816f 0x136c4928ae687cb 0xffe3d180b70e5a) (w 0xffc1e8c3d10f41 0x29d41d5890a87ff 0x1e743d48907145e 0x1e9451c87a50446))) (q (q (w 0x140c3a481290af2 0xeae05b872d07fe 0x1bb432483a10cbd 0x10c457385cf0a1e) (w 0x1ea43d6898b03fe 0x7fe2b180b70e5a 0x2e52227ca7f0c91 0x171c2278a950992)) (q (w 0x32e447283ab03fe 0x28ec5b2879d0f52 0x1d24094863b17b6 0x1cb41ff80050a06) (w 0x1a344b741ff816e 0xfd42ca86bb041a 0x102c037806907c6 0xeae243857913c2)))) (q (q (q (w 0x121c5b985e50b65 0x24b41f182ac88cb 0x143c2898465127a 0x1ea42708ba5089e) (w 0x28ec5b285330f3a 0x140c3a4863b17b6 0x7fc1ff8563000a 0xac25480f883ff)) (q (w 0x19bc476844711de 0x1e9451c844f152e 0x1ea42818b6503fe 0x7fe1ff80b70f3a) (w 0x8b419888691871 0x2dc39681ff0f06 0x303205bc0051972 0x186c48641ff806e))) (q (q (w 0x55c40b806d1976 0x136c2938b2c87ff 0x285c4c3878288cb 0x1f643d38587041a) (w 0x256a234c0b70bea 0x2dc3d384cd8a1e 0x1d244968cb889c3 0x11a2270c4e1000a)) (q (w 0x13841f1882d072e 0x1e9c65c84650f46 0x11963a48005016e 0x308c20586511609) (w 0x11a600287a5120e 0x169411f843f0481 0xe9c365868908d2 0x21fc1f187a70eca)))))))) (q (q (q (q (q (q (q (w 0x2dc09483570d4a 0x24b409483570696 0x31a120c0051972 0x29f4200807b00b2) (w 0x4a44dd80910602 0x122439f44698386 0x135c1f184690e1e 0x1d943d182410f06)) (q (w 0x1eb43a48129016e 0x2b8c0028cb908ca 0x9060028cb90e92 0xbea234c1011595) (w 0xbee05b8303161e 0x6b40af808716b5 0x306417d80cb019e 0x126c0498ab51542))) (q (q (w 0x1e8c0e185710e1e 0x90428785270942 0x4a400280b71972 0x21e23287ad0e92) (w 0x73418a89df0e1d 0x1bfc2008059036e 0x21c39680b709ae 0x1465c8527027a)) (q (w 0x8fc3c142418e92 0x103c17683cd120e 0x8fe0dd80730776 0x243217dc5d31955) (w 0x157c54485dd1976 0x8f417d87a5120e 0x28ec35442fb8f3a 0x11542f48ccb03b6)))) (q (q (q (w 0x24142ee84330c8e 0xbec3c1807711ce 0x8fc387849d0602 0x1ea426b83e310fe) (w 0x32e42fa87a70f3a 0xa441cb87a3000a 0x149c12083a90d96 0x1cb405b87650f46)) (q (w 0x1465c813d010e 0x143c1a0423f8e92 0x1e742738c5709a6 0x1cb40de8a130a66) (w 0xe5c3658291000a 0x1d2465c813d0eca 0x21c05b87a7047e 0x10641a74241800a))) (q (q (w 0x4f405b84d51686 0x1d240028cb909ce 0x904043823f0a66 0x139c48188c6847f) (w 0x21c3968533037a 0x8fc65c813d0f5a 0x3092043c749000a 0x20b41cb81b711ba)) (q (w 0x2db4387892d039a 0x21c3d189250fb2 0x32e409e87ad0f4e 0x1d2400280b7047e) (w 0x141405d8538810f 0x2ee1e78c16816f 0x8fe49e867f11dd 0x12403788c30975))))) (q (q (q (q (w 0xf3c15684a90826 0x1e7411f865d08fe 0x1ea41cf8a7913da 0x140c31f863b053e) (w 0x2692037c0870f36 0x1e6c3ce86c713d6 0x1ea451e8513010e 0x144c3ce893d15a2)) (q (w 0x140c3d48a3d0a32 0x12ec1cf8a04847f 0x315c5e5843b0c3e 0x8fc28180870f36) (w 0x140c31f863b053e 0x1e6c45587a0847f 0x8fc0374241810e 0x90425e87830bea))) (q (q (w 0x28ec33e406f8f46 0xeac32483cf0a6a 0x23ac2ef85e5053e 0xeec243898717fa) (w 0xe7c5b38c3f13da 0x1e6c3ce87a905de 0x1bc3d682230006 0x1ebc04387830f46)) (q (w 0x28e44bc406f800a 0x167c2d287a70f4a 0x194438783030c22 0x1bc3ce8a3b0556) (w 0x1431d85bf0f46 0x18fc31d829f0bbe 0x166c6158bbc8447 0x1f6447c85e50b66)))) (q (q (q (w 0x191c2ef82230f5a 0x1bc3ce863f0c76 0x1e6c3d189ed174a 0x21c51a406f810e) (w 0x1be3d1850300de 0x2b8c0374223962a 0x1ebc00187a10e92 0xad402f423f800a)) (q (w 0x116c1c285971506 0x192410a87a50bbe 0x1ea466686470b5e 0xe7c2fa85330f3a) (w 0x21c11f872d0f36 0x17e03787830f4e 0x1a2c4f58adb1235 0x187c188865f0d46))) (q (q (w 0xcfc14982df0c3a 0x85c32b8c53112e 0x1e743d4807700be 0x1cb43c1879b073e) (w 0xcfa02fc087047e 0xe7c10b8a21151a 0x18ec2118a0e8483 0x1db4497816a8527)) (q (w 0xe7c2d781bb13be 0x105c4d981da85f7 0x2d9a1a0c6e30a3e 0x1ac435482f5070a) (w 0x17a42f382fb0682 0x1ea432386490b5e 0x17d403785330f3a 0xe7c3d3805f047a)))))) (q (q (q (q (q (w 0x1e6c11f872d097a 0x45413b405f810e 0x21c3cd87a104ef 0x1e6c3d3839f00be) (w 0x17e11f872d010e 0x187c0888b1113b1 0xb0c44b833f0292 0x283454182550582)) (q (w 0x22a212ac45b073e 0x9e451d850709fe 0x16bc324845b04aa 0x1e743d4839f0c8e) (w 0x1cb404385f50f36 0x17e02f8579047e 0x51c00287af0422 0x8fe2a3806e8423))) (q (q (w 0x1eb411e859b0531 0x8443c1858d00be 0x84611f872d0bbe 0x1e6c1cf805f18fd) (w 0x844653423f810e 0x1e6c1cf823f0c8e 0x1600287af010e 0x1a8a108c12b02c5)) (q (w 0x2834652814b06e2 0x88c0e58210847f 0x1044031823f0e5a 0x31742e485f701d2) (w 0x1ea441f8c991622 0x179403785330f3a 0x1eb4043879b0bc6 0xab425e864900be)))) (q (q (q (w 0xf443a4800507c6 0x16043879b073e 0x1600280870805 0x2b0a02fc4391221) (w 0xe8c1bb406f821a 0x60455a40878622 0x60605081c5036a 0x1b92108c12710dd)) (q (w 0x5c40b7828f113e 0x8440e2877510a2 0x22ac3dc42238122 0x29b211fc7750d96) (w 0x29b212ac5230a52 0x11ca13cc52d0a56 0x5e406640c38186 0x15406141798926))) (q (q (w 0x1fcc287809c8187 0x1b9214cc09304aa 0x6bc111816f00f6 0x24c13c8255038a) (w 0x23414c87390422 0x1b9407d80e68447 0x1ce4108809f034a 0x88a14cc08d0532)) (q (w 0x1fcc0488299047e 0x24c13c87e704aa 0x5dc0c6837e8447 0x27c536828f0dca) (w 0x2443ba80a30142 0x5de111808d0126 0x1f9c0bc81a70fe5 0x29b4372813b00a2))))) (q (q (q (q (w 0x5cc0b7828f0216 0x5dc0da85fb036e 0x24c04881c50eea 0x1f9a0bbc223011a) (w 0x84409d87390fb6 0x118424980610fe6 0xb4416580c3019a 0x1b2c3dc828f183e)) (q (w 0x275c23940618eea 0x1f9c3ed87f30926 0x22ec108813b0e72 0xe5c030828718f2) (w 0x1863ba86cb0f72 0x14240b9822309ed 0x1b2c3dc87db0fe6 0x29b43ba809102ee))) (q (q (w 0x4ec39c87e70126 0x29b40b981b10422 0x23404981c500c2 0x18604881770446) (w 0xc40386250add 0x1ce43f386f90fce 0x6c40858211026a 0x71403086e502de)) (q (w 0x13da030c223011a 0x29b437280e70312 0x6a4051809f0346 0x234111817700c2) (w 0xb3c1f940618126 0x5de07f80050187 0x116c33e84071279 0x209456986490c8e)))) (q (q (q (w 0x224c28387cd1002 0x28c0bb8b3282f3 0xf842264177835a 0x6541bc828f055e) (w 0x120c4c2cf0932 0x6240c6c7f31192 0x7143ba80ff02ee 0x284051816f00c2)) (q (w 0x5bc03081c50cc6 0x11042318a6c82ef 0x64458f84f10196 0x14320c4c775031e) (w 0x7140d8806104aa 0x69c285818c834f 0x1840d881890316 0x126412a418d838a))) (q (q (w 0x32c03188fd0fe6 0x6340ca8b1f018e 0x3a407d80ff0e72 0x1dd40bb81b10312) (w 0x5de0b78061038a 0x1fca0c4c493059d 0xe040658189164e 0x39439c8cc50322)) (q (w 0x8440d481ab01c2 0x7143ba839702ee 0x2c9a0bbc16f00c2 0x6d20c4c39f0702) (w 0x1fcc16780a30a52 0x1ce43dc81910312 0x714108813301c2 0x6260bb816f00c2))))))) (q (q (q (q (q (q (w 0x30e00280a30185 0x5bc0d780a10722 0x12e20c6c775038a 0x13fc25284c10786) (w 0x1fcc29387e71126 0x6340c880e91192 0x143c0508391000a 0x20040c481b3035e)) (q (w 0x34403081c50eea 0x6ba068c17702de 0x3940ca88370186 0x7140b7817701a2) (w 0x143c47140c380c2 0x42415885d881a3 0x142c24c8aa1089a 0x7141f080d10fe6))) (q (q (w 0xc6406186e500c2 0x118c24f40d18bea 0x1fcc499856f1542 0x7142fa80d104aa) (w 0xc6406186e500c2 0x1754084837a81a3 0x12742858aa107c2 0x201446487f304aa)) (q (w 0x1b9403081c501a2 0xfca068c3190186 0x34425287e70a4e 0x1364054836881a3) (w 0x14427c8bdf0a92 0x189440340e5865e 0x1407287e70006 0x5fc0b8886b1126)))) (q (q (q (w 0x1f40db81b1163e 0x13e43ba8aa100a2 0x124c06580c904aa 0x14242858a6d0146) (w 0x224c00240e5838e 0x13e400188070c4a 0x269c312836882ef 0x6d446e8185027a)) (q (w 0x331437280830102 0x3243ba82550196 0x29b405181c70926 0x5fe03085090a16) (w 0x21141b4864f0151 0x269c0b8819f1306 0x140bf8b1f031e 0x20c0bb87e71126))) (q (q (w 0x13e437280810066 0x124c0658cc50192 0x142453680a300c2 0x1dd40e3850b04aa) (w 0x1c6c054c06101ca 0x52c12340e58376 0x434088883510ae 0x85c45b8b5d0746)) (q (w 0x52e2918b70821b 0xb1a0bbc94513d5 0x2a44523417f8906 0x8ec587865a830b) (w 0x4fc09b86e68313 0x67e0018750831b 0x69e0298051068d 0xe3c31e829d064d))))) (q (q (q (q (w 0x6ae4eb86148353 0x2adc2f884711295 0xe0c41241ad84fe 0x1dc0de88288423) (w 0x2e4427688468447 0xc8c0758bf6847f 0xa1e235871284f3 0xd243e386ad0b1d)) (q (w 0xa6611683590b42 0x17043128ad30009 0xa643dc87c1058f 0x2a5413942998c46) (w 0xd0624c855c85f7 0x121b4caeb0e5d 0x189431187b91632 0x2b8c3a543718f82))) (q (q (w 0xde6312800486ef 0x26221bfc38d0d51 0xd6c4db899b09ea 0xb1c39c8aa503a2) (w 0x1ce21d5c3710c46 0x188c1d584df058e 0xeae1c588a4858f 0x237c36184c918e5)) (q (w 0x20043e683c388ba 0x224c27f850705de 0x134c068875487a3 0x10142aa40d1831a) (w 0xfce293813d031b 0xf443f380d10eaa 0x13e444940d183a6 0x1efc38d80d107a3)))) (q (q (q (w 0xbbc1e140d18716 0x224c3f384ff0a0e 0x20043c780d109b2 0xa643118b190f9a) (w 0x3461bc82c706e2 0x30c2163cae30eb9 0x1b9c040872305da 0x2bd40b4812300c6)) (q (w 0x12e407481d10e0a 0x137c16387ef094a 0x2bac1e9874106b6 0x18943cb8805000a) (w 0xdc414c862301a2 0x1446487fa81a3 0x1214cc0d10c4a 0x88c00242c78172))) (q (q (w 0x4a43a840b98172 0xdc646483788447 0x18940028b190fe5 0xdc406886230532) (w 0xa661c585fc81a3 0x1cda1e1c6230fe6 0x1d8c1c58c2d0a8a 0xf0c3c686230fe6)) (q (w 0x204a1e1c3790f6e 0x100e389841f0922 0x19342ce86230b1a 0x66a202c0d1133a) (w 0x545eb850b012e 0x11320cdc14b038e 0xfc24b850b128e 0x52c0cd80150072)))))) (q (q (q (q (q (w 0x13640a184050bda 0x3c0088c4b133a 0x3443268625000a 0x1f9c57587348287) (w 0x193414384028337 0x164c1f184c4850f 0xd14085819b094a 0x1894002814306b6)) (q (w 0x66e31180d10b3a 0x100e4c78bd70029 0x11061de81550ded 0x1102230c9670e11) (w 0x100c0dc81d3115a 0x13642c9846f12c6 0x14085838b0336 0x3442ce864d0c4a))) (q (q (w 0x50e0a1834506b6 0x66e28585090029 0x66a1b4c3690009 0x258c41385570922) (w 0xa1c31b836902b2 0x50c3dc86251562 0x3442ce864d0c46 0x24d20a1c23d001e)) (q (w 0x164c2f68cb7001e 0x16741ac83450b1e 0x1e2a1b4c0d10286 0x1d8c3c7872b0472) (w 0xda4625899d09b2 0x50c3118625000a 0x13e45a9423981a2 0x1364293838b0c7e)))) (q (q (q (w 0xfc400281450282 0x50c11c87850c4a 0x3c00880d10c9a 0x50e02e82868283) (w 0x5163de811706c9 0x45c02d42398c4a 0x1ef411c899d0286 0x1ed4068859d0c46)) (q (w 0x4d43a541178786 0x50408b8b510dd6 0x45e1e180d10b3a 0xb644b18491104d) (w 0x16c02e83cb024a 0x45c1f88c4b02b2 0x344326859d0ece 0x1bea02dc3c30282))) (q (q (w 0x1b94370811795d6 0x1742f68c85026e 0x50431185930b1e 0x3442ce8625000a) (w 0x1761a2835906b6 0x1d1a09ac8c10df5 0x1b920acc755129e 0x5640998b01129e)) (q (w 0x164c1068235026a 0x26740a184d90da6 0x1894002805d1896 0x1674311814100b6) (w 0x244a02dc3c301a2 0x16c4db84050bbe 0x81c3c7405d8786 0x5e209ac0f50f16))))) (q (q (q (q (w 0xe2c1cb86cb0522 0x5063aa889309fe 0x125c64682551555 0x18c42ae4143838e) (w 0x1d540e381410286 0x174002889309f2 0x344326862500b6 0x4d457583c30c46)) (q (w 0xd6431280050c46 0x2bac3a3413580ba 0x188c09a88450eaa 0xf0c312800500b6) (w 0x1209ac05d06b2 0x188c39c81418532 0x189402d85410e56 0x1741ac80d10786))) (q (q (w 0x2bac3ba4135826a 0xd6409a82010ec2 0x188c312800500ba 0x4d60a287b480bb) (w 0x51c09a88450e95 0x16e02e83c300b6 0x16c43182070f69 0x141738aeb0f0a)) (q (w 0x1740a386230f72 0x16e31283c301a2 0xfc431281410f09 0x1743dc805b0e5e) (w 0x16e06886230786 0xf4c20980691579 0x3461c5837880bb 0x164209acc6910a5)))) (q (q (q (w 0x16a0a0c5ed07ee 0x19f202dc3791192 0x238462f4143975e 0x566025891e828b) (w 0x142d0895d18c1 0xce20bcc05b0c4a 0x566185833b02b2 0x1c1a11ac12f0dcd)) (q (w 0x8e623a849d1362 0x71c11c8b470ab1 0xf4c393863f09f2 0x16c06887370c9a) (w 0x188c39c81790e56 0x2b742f28b208473 0x1d041778331081a 0x16c31187390472))) (q (q (w 0x8e60bc872b0e7a 0x209a12ac39f00b5 0x1fca143c4df17ea 0x1dec00242d98c46) (w 0x5e43c682550c4a 0x1dea068c0d100b6 0x95402d82e78716 0xda6291874686cb)) (q (w 0x2e9c2ab84970572 0x18fc27c81d110fa 0xe2c1b287970c9a 0x5e411c80d109be) (w 0x8d611a84d281a3 0x1e3a068c0d106f1 0x18940028b1918ce 0x5e412a80d10c46))))))))) (q (q (q (q (q (q (q (q (w 0x2644311878e81a3 0x49426942398716 0x4ac23d4235846a 0xe7c173837886cb) (w 0x100e0e48aa08787 0xb9a202c0c30dcd 0x188c3aa4441873e 0x5e4173878a88c7)) (q (w 0x119612a837900b6 0x16a235c1030009 0x119623280d11156 0x40c5748af505d5) (w 0x40e26e836117a2 0x14175cb1908c5 0x1c9c3ae8b3b0206 0x40e06881b908ca))) (q (q (w 0x137402d8b470469 0x6e4234446f88ca 0x1c6a239c46509ba 0x11bc2398b190c46) (w 0x3440df84650256 0x16642ef8c6488df 0x11bc3958b190e72 0x18940688179000a)) (q (w 0x11bc1e1879688df 0x40e0bc805b0206 0x141e1c38b1109 0x40e081805b0c4a) (w 0x10840d280fb13f9 0x24c26984030196 0x4ac15c84690936 0x1c340a084dd099e)))) (q (q (q (w 0xb9c106872b0e8e 0x167423282011132 0xb741dc81bf0372 0x141c580d1076e) (w 0x5e408182550c4a 0x6c5dc40d180b6 0x142c16785090207 0x5e646c87e68283)) (q (w 0xd02081c01f0205 0x1264594425583a6 0x64404684a28683 0x20fa232c00f17de) (w 0x5cc5ff446f88b6 0x11ee283894288e7 0x31644ca838112e9 0x12244c3d31322))) (q (q (w 0x2942c743918722 0x178c2d940a58b26 0x3445a6805a893f 0x306c351405b86f2) (w 0xcc42068321110e 0xd7c00240d18616 0x12861e68c5086bf 0x283c4a144c590f6)) (q (w 0x16c2d58636899f 0xda61b4890089c3 0xa1c41384910571 0x2d3c46287970a1e) (w 0x1e441f584df06d2 0x1502143c1d100b6 0x1e141ad84e104ba 0x16c3c884df050e))))) (q (q (q (q (w 0x266c23686e684bb 0x1d1c1ad812909ea 0x19343cb8b4f0f0a 0x16c3c884df04ba) (w 0x142c12a425d83a2 0x2f8405e8190850f 0x119415c8b0102e6 0x2f6570855512f6)) (q (w 0x13441d088ff0db9 0x13643c5895b0c8e 0x245427c8507017a 0x13342f087930f0e) (w 0x16c3c8864d0f2e 0xea411d43698c4a 0x2c04236c34b069a 0x1e4458080c4899b))) (q (q (w 0x31602d864d0f2e 0xfcc3c583eb12a5 0xcc0c4891509f2 0x31400781070072) (w 0x16c32687910f2e 0xb7436e882c8073 0x13642a780cf0f16 0x7143c380390066)) (q (w 0x16c3c885e1011a 0x17d432981c506d2 0x2bec3c840398f2e 0x11b2062c78d00b6) (w 0x18b4062878b027a 0xe2062c00f00b6 0x65a01cc0c50c9a 0x2840518b9f0282)))) (q (q (q (w 0xfc01b8b45019e 0x30320c4c08d038a 0x142c2ed42a7854e 0x247401981970aee) (w 0x1e3c15382cd072a 0x3c16e8281188e 0x2f2140c797011a 0xcc0a08191034a)) (q (w 0xa0454780cf0146 0x6260e2808d0312 0x2dbc50f85770f1d 0xfc01e819507d6) (w 0xfcc2328bef0f16 0x6242a584930932 0x18d41ad83550c66 0x31432687970072))) (q (q (w 0x714007805b0f22 0x8e4002400f811a 0x1e5c0a08465020e 0x71424e84930932) (w 0xf64c18a8e8073 0x5aa01fc49d0e19 0x1e2a062c21b043e 0x2a3c045416b8006)) (q (w 0x1544e64189819a 0x994048894b018e 0x2d944fa863a80ab 0x14642898503055a) (w 0x8e618b84c88437 0x154a140c7790e8d 0x2c7c06342a78a4a 0x2c7c0d74317836a)))))) (q (q (q (q (q (w 0x14a4167417d82fa 0x38c4af817d032a 0x32401986e101c2 0x38e0e687610196) (w 0x17441d588170f1d 0x6cc29182b9089a 0x28c00280e1059a 0x2c0c37082a3163e)) (q (w 0x1d845a480cf0192 0x61c0c581cd01d2 0x27c57b808a81c3 0x38c028817c859b) (w 0x61c0e687610196 0x2bca028c0e1059a 0x7340608be112be 0x124c24c82b90a46))) (q (q (w 0x27c59986e08183 0xae429180c1062e 0x61c02884990926 0x1460e687610316) (w 0x3062f284830c05 0xe1c186899104f1 0xa744c240e191c2 0x5f66358ad281c7)) (q (w 0x120c3c6270009 0x80c002418b8726 0x7e60fc80048407 0x1213cc3610009) (w 0xd5400242cd903a 0xcbe1978004862f 0x4221aac81f0009 0x41c00241098632)))) (q (q (q (w 0x3fe07f8004820f 0x1207ec0fd0009 0xcac0024105820a 0xca619480048657) (w 0x121aec35d0009 0xd4400241fd83fa 0xd4e1a9800486a3 0xd9a1b0c31906d5)) (q (w 0xc6448a43678632 0xe4e4d3800486d7 0x121cac9ff0009 0x2b7c00243ab96c2) (w 0x1386604800488db 0x14ba271c8b90009 0x24e400244e78632 0x6660cc800489e3))) (q (q (w 0x1217bc2f70009 0x96400244f3917a 0x13d659c800484b3 0x121bdc31906f5) (w 0xc6418a44f78efe 0x162448004862b 0x192218cc2f10495 0x239a237c64708de)) (q (w 0x1042244c45506e6 0x147a286c45506e6 0x26bc2bb452f94c6 0x16fc3018411041a) (w 0x122c12483cd03c6 0x1d44d083191392 0x8f42fa862905e2 0x9244c984108633))))) (q (q (q (q (w 0x326460781448a63 0x4e409986e8828b 0x14e60788ac68a6b 0x313c1b7848318f5) (w 0x191c31e8c0f0c02 0xdfa2a3cb7d0c8a 0x325c46a437f870a 0xd2a2a5c5c10b92)) (q (w 0x2a242e7454f86a6 0x1a9c62786ed0cc2 0xc4415689790cbe 0xcfc19d857f043e) (w 0x192450686470bd2 0x90e1218338843f 0x7941c785610489 0x90e10b82428673))) (q (q (w 0x135626a854309ad 0x255a0c4c49d0311 0x299c223455383ca 0x10ec33f456187a6) (w 0x1fba21dc4b70976 0x10f42e7456f9632 0x15c61c5863f15a6 0x310a2bfca950b75)) (q (w 0x297c33e458b85de 0xe2c13c83928b1b 0x7bc3a845918702 0xd8c0808b568b33) (w 0x137c5ab459d89be 0xd6c44682788b43 0x23dc2ce878b0b42 0x137c2cc459d8202)))) (q (q (q (w 0x9222ccc59d0066 0x2efc38b806305da 0x16643da82170022 0x1fa42ce80850f16) (w 0x1644459459980b6 0xd6c13c87b517e6 0x167404286230b32 0x2c642a087ee8b23)) (q (w 0x1e2c44587b510f2 0x15ba2a0c7e70b22 0x1fc43f3854107e2 0x25c21f8c7f106f2) (w 0x25f22a0c5e1153e 0x188c1f8456f89f2 0x232427143f18fe2 0xfc45b287e48b23))) (q (q (w 0xfc63f883790716 0x22da2ccc3b50489 0x5a2162c2c1058a 0xc4c08e459d88d6) (w 0x90c44b833f009a 0x1a8c5418679042e 0x29045d64243873e 0x26ec38645a1960e)) (q (w 0x16ae3b082911592 0x2c9211cc2390771 0x7342aa45218a42 0x176602486648b77) (w 0xa5c2c6c76d0b19 0x15cc1de850509fa 0xe2c31f8ad3037a 0x2a5425689ec8bb7))))))) (q (q (q (q (q (q (w 0x1bb4379893d0cbe 0x12b631c85cf174a 0x2192027c04f17f5 0x119c20c45eb8706) (w 0x1d1c0e5877914e6 0x19241cb8bcd0262 0x1e64001878b09b6 0x2d94281844e8833)) (q (w 0x1cac31184190f1a 0xfc30744198af2 0x2b4c50785bf1592 0x1e34326837906d6) (w 0x168c1b885df0bce 0x19243cc86450736 0x1e4c3c58003098e 0x12745db403f8f0e))) (q (q (w 0x76c02682ac86d7 0x277c26486a90cce 0xdac3868ac9001a 0xe843cb87870f26) (w 0x113e3a385270736 0x76c21887d709a9 0x16ac3c387930d52 0xe841cb8527089e)) (q (w 0x2f343a3813d0736 0x113c04e878c889f 0x158c32486450bce 0x256c3cb8419007e) (w 0xdbc14f84ac807f 0x2d94281863b016e 0x283c31f409d8c92 0x106607a89de816f)))) (q (q (q (w 0xe2c07a84a10cd1 0x128641280b6889f 0xf6431c8a07093d 0x17942f181450942) (w 0x3d4322864b0352 0xf661cb89e8828b 0x1e1c3c98145030d 0x212c3c241458e56)) (q (w 0x18f42e480b68943 0x5160a28796895b 0x131e0468107032d 0x135600188770f15) (w 0x165c2d5c44f030d 0xfc3c8872b028a 0x6dc1f980aa828b 0x4c436681cb12fe))) (q (q (w 0xe5c5e687470466 0x165c3b0864909aa 0xc3c584db1316 0xfc3c8805b0f32) (w 0x2743c640ab828a 0x158c3c387930156 0x193c12a409d8bea 0x16c0988c6d0572)) (q (w 0x12840ea84db1986 0x5143cb88e30f1a 0x16c3cc809d02d6 0x29ca055c03f0f22) (w 0xe5c3a3852704ae 0x61c1f2813118e6 0xbcc0e8884b0f0a 0x1e340b581450156))))) (q (q (q (q (w 0x1e6404e879711c6 0xfe01f879100b6 0x61a04ecbcd0c8d 0x136c57340ab9192) (w 0x514227872a828b 0x2ac3c6803f0a1e 0x22643c24257830e 0x163c106818704ae)) (q (w 0x95c2ef809c84af 0x24b416a8a72813b 0x191c1cb809d0e8e 0x95c2ef803f0a1e) (w 0x1ec0978160813b 0x10640a2872a84af 0x8d20a2c50f0e1a 0x4c426d81d5031a))) (q (q (w 0x143c4cb84d6831b 0xd8465b809d007e 0xfc2878145031a 0x61c02d809d0b2e) (w 0x274464878c813b 0xaec0c3409d830e 0x15e43c38bcd028b 0x3d40ac409d813a)) (q (w 0x14642d98c9c82b3 0x1e442f087870a26 0x17fc14b869e831b 0x147c24086db0c06) (w 0x136c5e041d5907e 0x1e1c3c981d4846b 0x61a0eac5e1097a 0x1c3411a872b01ea)))) (q (q (q (w 0x2c4428784750916 0xebc05b4235807e 0x8d430185ff052e 0x1e1c3c981d50c8e) (w 0xfc0c6878d0bc2 0x37a0c6c09d0f22 0xcdc0c3816d0136 0x1a8c5fd88f50d06)) (q (w 0xa5c023864704fa 0xf5430e861b0bfe 0x11e44dc85870822 0x106c22b83751492) (w 0xfc3c38793031a 0x37e04e87910bc2 0x1e420b6c4d90a41 0x2ff20c6c39b105a))) (q (q (w 0x7563c885e105c6 0x114c2408235107d 0x12f43c387930182 0x63406f81d50f1a) (w 0x191a060c03f013a 0x1e4406fc5e90742 0x3154461418d813a 0x12a4012814f0cc2)) (q (w 0x11fc5e58c570826 0xa7c4bb893d079e 0x2d9410d863b07de 0x53e28985190a06) (w 0x12a420983ef18f9 0x12ec25a8baf055a 0x75631d8c150b9e 0x1eac2c38bc30821)))))) (q (q (q (q (q (w 0x283c4bc845708a6 0x1a5c0ea850709d6 0xdfc34f86a30dea 0x29ca10dc385071a) (w 0x2f342c38747041a 0x8d62d783970c86 0x24f44c0845b09a1 0x20fc22b823484fb)) (q (w 0x317431f850704fa 0x6340a7821b0c7a 0x158c3c387930182 0x2743c884bd007e) (w 0x1e42060c16b013b 0x1caa0a7c05b1232 0xdc43c6814f04ba 0x2743c580c10f32))) (q (q (w 0x1e3412e878a829f 0x274060879906e2 0x1c3417989c0813b 0x2440288194831b) (w 0x2c0415c89bb02e6 0x2b8405e834107be 0x71c3b08557001e 0x5c0848186817b)) (q (w 0x18d400784cd06d2 0x16c3c8818d017a 0x1d1c0e3809d0bea 0x3043cc83710f1a) (w 0x642007c03f0a1e 0x5cc048819500a2 0x2c041ef82b91376 0x156401c84990926)))) (q (q (q (w 0x1e443b0818d001e 0x1e343a381c700b6 0x143c060879906e2 0x1064386400f807e) (w 0x1e5c3268a3106f2 0x1e1404e872b001e 0xdc43c6850f029e 0x3e01f80c10f32)) (q (w 0xe602d842702d9 0xfe45b804b1065 0x3e0c383d1001d 0xa625d84330051) (w 0x1464338c0f099d 0x170404ec8df0846 0x1e3c3c38793017b 0x3dc0f840c1801e))) (q (q (w 0xac18f8ab8829f 0x111c50884bb083a 0x18fc5d285cb0b9a 0x1e1c3c985030c76) (w 0x5b6007878f07a6 0x6360078a390f1d 0x86e07986671331 0x8d600689df14b2)) (q (w 0x12e40a684a70ff1 0x15a452c821b07fe 0xf120a6c55f07ce 0x86e25c8153004e) (w 0x7cc1e2868f13c9 0x8d40a6821b01e6 0x5b406087870f26 0xa742af83e7031a))))) (q (q (q (q (w 0x1e3c1e98a4b0ad2 0xf1425c414d801e 0x1e4c0a680f5029e 0x157c0c683d30f0e) (w 0x21ea0a6c00f0f1e 0x12bc31f414f8716 0xc7c10dc31d14ca 0xf8c140414f829e)) (q (w 0x1a5448680270bba 0x1cac0a786d7083a 0x292c2b483e7029a 0xf4c3c387930abe) (w 0x5b43c6800f0f1e 0xfd42ee414d831a 0x1aec4868001004e 0x129c20e86b50d2a))) (q (q (w 0x177211ac61b1616 0x5a2140c41308a2 0x136c235833d10d2 0x1cac022804703a2) (w 0x7cc3458cbb0caa 0x8d41408063004e 0x12a4585856d053a 0x1e1c3c9861f0c36)) (q (w 0x3c3c783d3097a 0x5340c6816d0f1a 0x19cc4aa80f8846b 0x15b448686931976) (w 0x205c01583d30f0e 0x3e214fc00f0f1e 0x1cac434839d1882 0x32ec197865f0ce6)))) (q (q (q (w 0x7cc1c0868b0d26 0x159c126863d0846 0x1e1c3c9829f0c3a 0x205c07481e30056) (w 0xa7e007878f046a 0x107434a824d03e5 0xac36b829f0502 0x6341e987870f26)) (q (w 0x3c3c78235102e 0x13400680f88057 0x19bc35e83f5000e 0xef2003c9fb1996) (w 0xfd2026c0b3016a 0x1342ee80070002 0x1af43688b75091e 0x636b89fb0d6a))) (q (q (w 0x1e1b984550815 0x12d401585610002 0x1e1c3c98235102e 0x3c3c783d3097a) (w 0x5340c6816d0182 0x1c2c10d887a8003 0x1e3c1e9838b0c7a 0xcca000c001001e)) (q (w 0x147451c841d0d3a 0x24ac26089ab0a36 0x1e4c12e83eb0e56 0x1e442af84a50f0e) (w 0x1e2c001879900b6 0x3e007878f0002 0x1e341b8816b0f31 0x2b3a000c001001e)))))))) (q (q (q (q (q (q (w 0x143c1b5400f8a52 0x13608a8b368057 0x3061d286c9116d 0x1f8a0a6c661047d) (w 0x5ae000808300fa 0x5b616e82ef018e 0x2df426883a117c5 0x237c2f0882d12b6)) (q (w 0x4fc1188a60831b 0x116c2e58bec83e7 0x2400186470c76 0x260c490421b8e7a) (w 0x200c122870703c6 0x2a0c00084830582 0xe1409e85bf0332 0x18ec32383810716))) (q (q (w 0x145c5b285190e6a 0x15e43a087290436 0xe9c32482910e4e 0xe5c39487270d96) (w 0x1a8406a84b68333 0x1a8c4bc84ef0c42 0x172c2e6838b070a 0x191c31d863f0bd2)) (q (w 0x66439d855f0c92 0xcc41cb873d0012 0x13fc001846e81ab 0x2406a85030a0e) (w 0x51206ac3970e7a 0x7520a2c0090af2 0x18e41bf86a30dea 0x141c49e4199870a)))) (q (q (q (w 0xa4c0cc863f18ba 0x192432385e70bd2 0x1cec39e80090b5e 0xe5c06a8739028a) (w 0x51605e873881ab 0x191c2f082bb030e 0xe5c39e800901aa 0x102c01285d881ab)) (q (w 0x12446141998826 0x96209840b004a 0x2e3a024c39f0575 0x1ed20eac3a5183a) (w 0x256c407421b8006 0xc6c08c86c48463 0x18fc24686c70ace 0x1ccc59188b315a6))) (q (q (w 0x3bc07b84a50716 0x4661c588871042 0x8e41bf848314dd 0x1dcc50986c3083a) (w 0x9c40004235837e 0x245d2867e8473 0x9c609884e084bb 0xa06092812f0fc5)) (q (w 0x1e7a149c3d31075 0x1fc000429f892a 0xab60928c3a80ff 0x137402d812515d9) (w 0xae60948756824b 0x191a136c26d0001 0x14ac5ff42d586de 0x27c30442e38a5a))))) (q (q (q (q (w 0x2a0a179c1b70366 0xcce3d5831d88b6 0xe84203433d8c92 0x896112824a86d3) (w 0x13fc1b5c50708dd 0x1d34001836f8c7e 0x2cf43a943758eb2 0x1c5c0018724874f)) (q (w 0xd3447d84f2878b 0x4031835309c2 0x4a427a81470402 0xc60943e586a6) (w 0x7bc26d84f507ca 0x4a4235895106a6 0x1f8c166842883df 0x13d44a881ef136a))) (q (q (w 0x8041a981290e0a 0x8220f7c46b028e 0x61c279896904a2 0xd4c270834b069a) (w 0x8260f781470402 0x4c41bc819f0ebd 0x67a104c1ef0412 0x8240b0813103de)) (q (w 0x1d7c1a9846b0372 0x7bc104816909be 0x7be1a981b908d6 0x1d4a104c12901b9) (w 0x67c10442519676 0x13ca0cfc1310252 0x4140b0803509c2 0x51c10083530372)))) (q (q (q (w 0x25443804209833e 0xd4c2358161136a 0x67c0f781b90ea6 0x210c32443e58412) (w 0x13841a5839702ea 0x51c100807b1712 0xfce1a9837902c2 0x9444da89510041)) (q (w 0x6fc235816107e6 0x7bc1a981b907ca 0x22ba010c209033e 0x4fc4b9834b072e) (w 0x8344658000833f 0x1d3c07f80e683df 0x7be1a681ef06aa 0x4dc3a7810716f1))) (q (q (w 0x6e41d6837d03de 0xe0400187511842 0xe5c2998375076a 0x31a0f7c0210e4e) (w 0x4dc3a7808d0726 0x7bc4df82d70596 0x6e41cb83750702 0x1d440cf8c210a66)) (q (w 0x31e01087270006 0xb4c55680bd0eb9 0x7be3aa874d0eb2 0x13e40f185990c7d) (w 0xd54263832f0002 0x61c04681ef0722 0x4dc106874f020e 0x67c063834b0692)))))) (q (q (q (q (w 0x1d140dc80030ea2 0x31e01087271842 0x1ba20cfc0030a69 0xc39a41ef8006) (w 0xe4c0ce818e8413 0x2ad43f7419d811a 0x6741c083911322 0x2343f386cb0696)) (q (w 0x1dbc0838187059a 0xb2e0298b4884a3 0x1b2c04882f70dd2 0x94429a834b069a) (w 0x155a128c0030ede 0x50427285230c9e 0x124c24c849d0206 0x18a40dc83c504a2))) (q (q (w 0x8410481bb018e 0xb34491892c84a3 0xe54572834b0d96 0x31c128813d0a4e) (w 0x1c1c0de8718818f 0x6ec0df873684a3 0xc0441687fa837f 0x1c0465a88910fea)) (q (w 0xb3404880d5037a 0x2b941a583970d96 0xe9c0dc813d072a 0x8406381bf04a2) (w 0xd5600187e485af 0x8416b8209037a 0xde43a140c7818e 0x31c15e81bd05af)))) (w 0x50423242bd8042 0x2a3c55684930932 0xdd60508107011a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1376296),(1,991319),(2,101162653884468),(3,647236),(4,548888),(5,67),(6,1677901841),(7,77379554481075164693127313),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,100615582023713),(17,6789090952340602355733),(18,2951785325157102559250),(20,32039928785531688605392916),(21,77380144799410668293988447),(24,9445746394416664912031),(28,136904298946775),(29,1613965),(30,596749969941091719748711989381),(31,34088551882759),(36,56079522652213),(38,508963388580618265),(39,262464748901864310168371920935),(40,34156139378270285716733996),(42,8486398587000874860689),(45,2040039),(46,3911164652823891263529),(47,630853),(48,1026908135946821732),(55,144296838723706290810476723457673614516228),(56,22541666271249),(60,549711874340248883555130851476),(63,84121834545192),(67,32989308706842),(68,9150598490336890331256),(77,1787965339506745350),(78,508966138635132994),(82,594281345077924866472941977759),(84,8412728729034420265060),(85,1876065),(86,56630687973455),(88,391835709247488007),(91,32039412209133736467742764),(92,1026874047126118425),(93,43985632829465),(94,62129521336386),(96,3691421743),(97,8412431450776143954020),(98,2150190453584585946951140925186069),(99,828762944870711329),(104,262461424355864877386193772569),(106,860288144343244824),(110,10604183604),(111,843823),(112,34154589640072521603817478),(113,508963385963290661),(114,68917073748249967790923801),(126,84122639949876),(127,10000425012),(129,131956026753228),(130,84122639835188),(131,10000310324),(132,684629066775560245),(134,32040334546334672830668825),(139,45944568198180356441415721),(140,3911101593081581314072),(141,222108932980789),(143,25994340335139282386731012),(146,136903627317395),(154,138846172930059760117774951260976761077764),(160,131956496638158),(161,262470492148165804434703892524),(162,8412399906884436901912),(165,15101288607),(166,262463237560063796651325702148),(167,490947889284423717),(172,387343656505745429),(181,9150242665829321605160),(182,5030433766649328198130347639971889),(186,860283196406923411),(187,119988322814696793961603095),(188,1026938368556343321),(190,3557138464),(191,495430047025643534),(192,596754201993243226928542113937),(194,32040260898990305996644372),(195,1876020),(196,4888617840696665883006955257184390),(197,12684992564),(198,508965038922063938),(204,15089796977652427563026),(205,123709890871429),(206,37388350930066542796008542340455112756),(207,7896030709700805820537),(208,217709476692000),(211,855785096552194183),(212,3557138452),(213,9445818463005818880062),(214,8855513612460160712849),(223,123155503128593),(224,262472304688200871703444914192),(234,1819512527802261557),(235,1842008535035191302),(236,53881573171255),(237,1010192925890979660409793429548),(238,62126567923729),(239,1966243),(240,67103315912816914985115793),(247,963850593599783033),(248,55528894136325),(249,968374536943952007),(250,10773348923201055662084),(251,10773348927599370608644),(252,95119098552372),(254,92919806599220),(255,8707908163810150654085),(256,1335320),(257,95118829854772),(259,6778707988),(260,117657945710616),(261,1044962114592628775),(264,3959857177),(266,4132548110150963544124),(269,117659958976566),(270,10939727924),(271,2271892350029590692648218087596054),(272,10846928735012546469894),(273,963870935840120918),(274,88859811120687052333850660),(280,1117019159479066718),(281,1085495069048758447),(282,477434892050251793),(283,25994340362177373765050388),(284,8560118009300698333224),(285,1035923583082487942),(287,1819512527131058208),(288,8191327264450965594153),(289,152464945569170314589356067319175274897432),(294,827437),(296,1008889889078648848),(297,56628540252201),(298,9445746396616225038481),(299,64986551926765506207555719),(300,855784545185898548),(302,2150175606163165493669442332491800),(305,279807395833728110513388732462),(306,15436669071),(309,548905),(310,8560118003803140194344),(312,968374536943902772),(313,1819516378978623520),(314,6308732961),(315,463918594536169497),(316,136901614051380),(317,32039928772019792627572742),(318,18611402986109135232007232859446558764),(320,9150553418602596302968),(321,117661570228367),(323,1153045214162165905),(324,454916894853013536),(326,549700692219197857197966221462),(327,102266259734690),(329,55531847098385),(332,6778429481),(333,122602459422802),(335,74962293128650168258928760),(336,2292164849161604518157858751168516),(339,75264524615085071064031439),(340,779213455983067284),(341,6510313489),(342,7969961814928219381907),(344,1067474069577007252),(347,1819512527802261548),(348,1035928529878048870),(349,56079522709557),(350,1008907483882094625),(351,30239925592079),(353,3691380768),(354,61026586763311),(355,8412152194057900466201),(357,62870304553144697360580743),(358,101166680678452),(359,123709890871443),(362,7382474811),(363,83570937200664),(364,136904230862944),(369,8265145765949974241376),(371,34088551882793),(372,1842008533156143110),(373,136899801784373),(377,5030587284512937079934260241006712),(379,87421241942068),(381,279806488991811963850456473632),(386,62129320009815),(387,8191340761509711257750),(388,56630687752233),(394,1013398437045379093),(395,136901614297140),(396,1031390842704961553),(397,32039965665479349388754948),(398,33854018585813373099032620),(400,29140413947945),(402,29139474259987),(404,12685090868),(405,101715899752500),(406,9150301217023463555192),(407,846777896022474804),(409,33853686512874507769069612),(410,59847953106111429574983815),(412,29140078370854),(414,33853686364255720065843244),(416,8302034753247350726801),(424,101717107875892),(425,101717107744820),(426,123159664599136),(430,101716168220724),(431,136901614182452),(432,1116994423688986677),(434,7969961827575153287321),(435,1116994424628641845),(436,925743),(437,32040076413534074504233022),(438,8892267487368991350926),(439,3911142136474082197564),(440,2039905),(441,647239),(442,557126216871565256547921600564),(443,1013428125873414198),(444,2039860),(445,8117342099538973917237),(447,224857241919534),(456,103915527094324),(458,118208171499572),(469,968358592548855860),(479,80273342496835),(480,3911115110478472429574),(481,3691421728),(482,136353804320784),(483,9150409306713055330424),(484,887298196832829572),(485,896305396087570564),(488,1810485),(491,2211045116383301373834179098558508),(492,968375087236636735),(495,13691822212),(496,15302434948),(499,56631426146372),(502,1013428126947401887),(504,117658012811350),(512,126457663250566),(513,7674561691126296838279),(514,72543961608327426376499300),(515,7583809583),(518,1491011),(522,55617339886204343890264127),(524,3556974609),(526,15053020595190753755202),(528,923326993851793540),(529,884795),(530,932334193106534532),(533,986377388634980484),(534,161085299392611),(535,6778486829),(538,7010591510957521100935),(541,18112881605794427857000338027270307860),(543,72846340956972236466946222),(544,3691421737),(545,77380144857964065150337196),(547,6778748964),(548,56630687965263),(551,127558717186073),(554,663631),(558,7584014415),(559,262474118076930293647676858374),(560,711647909988605977),(561,16711401572),(563,557139516568425717738950090902),(564,7969714099905612619909),(565,10268876852),(566,101161848504372),(567,32040076400021075927777342),(569,8265069198705975058528),(573,7584129101),(577,401455),(580,5301936153),(582,745532),(591,34156250072239479542202414),(598,34156065465173959456014382),(600,7583793207),(607,391851654649405462),(609,2150168177918503742550628370685956),(610,1044961011658301460),(611,8117414157132810461236),(612,222108462866476),(613,262463237892168246970890264598),(615,279806489139309349748372521004),(616,901179),(625,101161848545332),(627,1008889885857587221),(630,1819512527668027438),(632,684629065969598488),(634,8301863579623441367092),(635,7231862344207974834228),(637,29140078297108),(646,647176),(663,105785178612838508215844912),(664,8781690554583355826184),(668,238718270792998917),(672,6789226060327880024165),(674,55529364168729),(675,508967238281019458),(677,279807396018051421767414882308),(678,8707854109071898083461),(679,855784544783220788),(680,6778429465),(681,490921499461754888),(690,6510272544),(695,9445746394409080692769),(696,1639371843725336620),(697,491567),(701,60480052191239),(702,9150598493085333971064),(703,8214638362086510350340341054668832),(706,3800484196624749502471),(708,6241869886),(709,62129319977001),(710,262472608100382516162471493664),(712,12348858465),(718,7969822190145161461812),(720,123615875086331373792002073),(723,88255274419400942389723140),(725,15571132441),(727,507949),(728,385063),(729,34156176199688194714189870),(733,68010268698602297355395217),(734,47833453879321),(738,4665503919507254193337581129949334),(746,8892321549808993599661),(749,477434891244838937),(750,6778568712),(757,3959857172),(761,131407076245678),(765,8191210155471317229710),(766,55529364168745),(773,6778789975),(774,62126568210477),(779,6174728260),(800,14831886418),(805,925773),(812,1769950938648330244),(815,1751958533056086060),(816,1823994134176776196),(819,1823994134646661126),(820,37387422310425),(824,999920074226868371),(826,3350805),(828,3252503),(829,47833319546887),(830,262470492037476332793191841836),(832,1008890439170834528),(834,3350811),(839,3252517),(840,1117016417478754424),(844,3252519),(849,1783483730447679532),(851,1819512527466643500),(852,1842030525603495980),(853,277330607474187983474303238160),(860,80273342496875),(863,3318087),(865,14942340130748496445506),(866,218259904036963),(869,860288145685758111),(874,7969961814377993674887),(875,745540),(876,1080991469421314214),(879,3318111),(882,1026900988382969956),(883,131951194325124),(884,963850593599782998),(885,819735405523927094),(887,1035908187637710950),(893,684627416702812184),(896,1008886589873487968),(906,716156463525953590),(912,16107004001),(920,1116971880478351369),(935,86871217586308),(941,26391030702085),(948,16106971203),(950,483360),(955,6174179347),(956,1013428126947205273),(958,6174416941),(964,2150098844208105591415721020260358),(970,14831886423),(975,1117012568181407864),(981,901175),(984,62129655373872),(991,62126433706001),(1002,62129789599789),(1003,8301953676907440758934),(1009,1116972980930379896),(1014,876597),(1029,67102098400679855119319182),(1037,56631157776466),(1040,5839118391),(1041,1842008535169499161),(1044,29139205824520),(1045,144296340263207871467024375518977994047492),(1046,7584145470),(1048,7584145425),(1052,29139809804310),(1054,60480052568134),(1055,262472306053458114634320543810),(1056,1842008533156110342),(1061,770103),(1062,1013422626436186257),(1063,9187564043776003080376),(1065,2068969203979667413389927084244996),(1066,56631426015279),(1067,30240126828564),(1068,30240126607365),(1069,8191070525740457050254),(1070,12818186272),(1071,22541666254865),(1072,101167351906367),(1078,3691421716),(1079,8412404431376664789092),(1080,1026904285508378648),(1081,10805780576),(1082,68010010345071434842292356),(1084,824242854582845526),(1085,37387422310420),(1086,9445854485756329459865),(1088,101166009729078),(1089,1121528814003601508),(1090,4026982432),(1091,32989040254996),(1092,6912925718),(1095,1121500773102117017),(1097,753717),(1099,3691397158),(1100,3691421734),(1101,454896551270432809),(1102,7969822190145161461893),(1105,6510272579),(1107,6789117975588439728263),(1108,2271904730338006202848682145497134),(1109,6510272567),(1112,6862963503626974257287),(1114,56628540219439),(1117,67102098387169056237207694),(1119,968374535400382488),(1123,62128917299232),(1124,794677),(1126,1080989267109191734),(1128,62128917282841),(1131,3557163040),(1132,963825851366187033),(1133,29140078370836),(1134,8301967182756440096913),(1135,925741),(1136,7583735853),(1138,986407080079646870),(1139,43985163067417),(1141,62129655382057),(1142,6778748948),(1143,6778749010),(1144,1085494519158923462),(1146,1787965337157812228),(1147,136903559774294),(1152,9445746397715938082969),(1154,38487470710809),(1156,109405970702361),(1159,125356539945014),(1163,7584096323),(1171,22542136057876),(1172,6510272582),(1174,999917328065290399),(1175,30238717452295),(1179,30240126844950),(1181,3468393252709913346109),(1182,2271899778577775274351287710793772),(1184,13429734148748914294845),(1185,7584129116),(1186,247727118711201797),(1188,1071984270166900942),(1189,7674638263316085088398),(1191,454892702174330905),(1192,87421241950355),(1196,72845455265533977341075592),(1197,7584145502),(1200,8191210140077684605070),(1202,113260906021007),(1206,12818227248),(1208,60480052568102),(1211,477432143270805510),(1212,33551491928950896100589612),(1216,277331515939669825596911108140),(1217,1085469776657268881),(1218,62129655570480),(1220,80273342496881),(1224,7584129084),(1229,7969822190145161576581),(1231,74962108724252676436459620),(1236,1080981565830127687),(1237,56630687973398),(1238,5030582337589516297595698359206008),(1241,827483),(1243,1040432681274491015),(1244,62128782958640),(1245,67102135271651103913197713),(1246,3800452667032264523820),(1249,131951059410985),(1250,9187302802008038432921),(1251,8855256894083166601269),(1252,62129655119889),(1253,72846082459336082153635976),(1255,56631627538470),(1256,549700692145365843807275499662),(1257,1116993323170717816),(1258,71939277558301698171330705),(1261,2271892347914856037619194541916176),(1262,75263602088697212062343316),(1264,62128917086216),(1265,2150158273491163044391430960373764),(1267,17614360274996717775038350706438455300),(1269,14647012062339038109700),(1270,6510305342),(1271,123314603042287727034376258),(1272,155037179535383),(1273,508963389520142377),(1275,62129319985239),(1276,62126433837088),(1277,1783483732796751938),(1280,75263602088697212062343304),(1281,15053034108739421585474),(1284,262470492037476332793527459884),(1285,32039854985043497655459884),(1286,34088551653395),(1287,32039965665502441817620524),(1288,6510305348),(1289,6510305312),(1290,454908646972080165),(1292,30240126918697),(1294,26391030824985),(1296,56629546901545),(1298,6912958551),(1299,55530706247705),(1300,7584178256),(1301,981902380337037433),(1302,15301746755),(1304,9445818456959444811921),(1305,7584129121),(1307,876636),(1308,827469),(1309,753723),(1311,56631425687559),(1313,22542136057861),(1317,59380540940356),(1318,552184128711348520985161769100),(1319,876638),(1320,770107),(1321,1918569482702643314692),(1322,12215107647),(1323,1819512527466668073),(1325,1117019159479066686),(1326,53332153065504),(1327,6510207008),(1329,7583948848),(1332,53330877489160),(1333,30240126869509),(1337,968378385771577503),(1339,104465954168995),(1340,6510207038),(1341,62128917241881),(1342,72845418376549429549342860),(1344,74959046177398833338679416),(1345,33854018585804027250196524),(1346,12064648055249806393410),(1347,5192910944804581875748040850210961),(1349,2150170653798176453410861072367660),(1353,122105418752059091603234853),(1356,794691),(1357,43985162919943),(1358,463926291654434857),(1361,6510329888),(1363,508967235126427693),(1366,72846082454832482526281868),(1367,3020234784),(1369,8117490733720645304465),(1370,72845455265533977341075596),(1373,56631627210784),(1376,56628540227631),(1378,14429741119),(1382,1153045214363517087),(1384,55531511422981),(1385,884789),(1386,1842034377115516977),(1387,7382458423),(1388,557139212270719285252192338054),(1390,62129789771824),(1393,123709487833241),(1395,999917878961954969),(1397,55528894308377),(1398,1035946675980648595),(1399,6789226060323517440008),(1400,7969822189595405721735),(1402,7969822190145161560199),(1404,1121496924274548889),(1405,6913007703),(1406,83722024154955344087973954),(1407,6789122479188201316485),(1412,828762948294140054),(1413,6778798116),(1414,6913040420),(1416,6376087572),(1417,548917),(1419,3691397142),(1420,7584129077),(1421,6789226060327208919127),(1422,53327991848980),(1423,105016045478050),(1429,68009715161149554038136982),(1430,999917878961954975),(1431,9194487876),(1432,47830903496711),(1434,8302007711854148894868),(1438,86871619936289),(1439,16039944209),(1440,9445746397715199426620),(1444,62870046294216368882516103),(1445,9445746397715736666272),(1446,3691421721),(1447,7584145463),(1450,3691421718),(1452,454896551404675113),(1455,72846082666534655126773920),(1457,7969714099905478328343),(1458,794684),(1460,14362632313),(1461,47832447229977),(1462,7584202769),(1465,62129789599785),(1466,12027736550504988786756),(1467,8892253978219376681096),(1469,2150175605558407359385858518384672),(1471,463926292795285545),(1472,9445746397716004733009),(1473,981897982155882520),(1474,84023517582450822507331602),(1475,463918594066292761),(1478,1080947483116642340),(1480,3154452512),(1481,1810492),(1484,72846562295392469364818062),(1486,6510272532),(1488,125905020330005),(1489,34087612129297),(1491,9445746396616225054880),(1493,238713322386694149),(1494,15089733919008555704326),(1495,663629),(1496,633898146602654646518249029806),(1498,463918594938707993),(1501,633900261816965561004399526040),(1506,4026925103),(1507,8486502191234995904659),(1508,262470492037476332793527386156),(1509,671821),(1511,537322803057351498137164939400),(1513,279256163923714069),(1514,55528894308372),(1516,62127776063527),(1517,753709),(1518,999917878961823879),(1522,7181353014),(1523,7181492262),(1524,1116976830227726456),(1525,7181492294),(1534,62129789739056),(1536,1121520016703283359),(1537,216195324652363781),(1538,454892702778335252),(1541,67103352950413652806238343),(1544,2150098843603716459575852614696964),(1547,43985028849689),(1550,3691421741),(1555,77379554481079565960872095),(1556,77379554490056522269859873),(1559,62126568210473),(1560,454892702644117512),(1561,8302039254093500825732),(1562,283753167957860360),(1563,8302003191211621400708),(1564,968375087236694169),(1566,7969822190145161552008),(1567,62128917176382),(1570,32040039493016631397294126),(1572,32039928826064088204853294),(1574,29138736037896),(1575,7248535643),(1576,1044961020785106964),(1579,6510190624),(1582,6376087612),(1585,91812442480665),(1590,1013430327178879126),(1591,29140346839060),(1594,53330340929561),(1595,968375087236694163),(1600,34156250058730329927557166),(1601,2150190453584401461496005454520324),(1605,262472306053440095837630251028),(1607,238717171281231877),(1608,56631627259945),(1609,212945636062480593548761677828),(1610,55617339719571157677695046),(1612,884827),(1615,1957982),(1618,1787965337627672585),(1620,15089733920108537126920),(1624,62870636594538024132509831),(1625,53330005270545),(1632,1080990369707769948),(1635,3911137633424411607046),(1636,477437642104299545),(1637,277330608876338710703568863248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb241ba81890dcd 0x2840998139044e 0x6720c4c3a90692 0xde41e3419d820e) (w 0x62410e8391033a 0x31c0dc82bd01ba 0x8416b40dd8042 0xde43924189818e)) (q (w 0x3740c4c1890376 0x31c0c440dd818e 0x15f40498b488313 0xdb436589bb034e) (w 0x67624e8781013e 0x1b2c16682f70fc5 0x1e040ce834b043b 0xd2c3c0821c8593))) (q (q (w 0x201c0b68adc843b 0xd2c36581870122 0x26dc04f880f0bc2 0xb2440c821d002e) (w 0x6241bc875f0f02 0x6e406382bd01ba 0x37620b851e818f 0x65c28587d71259)) (q (w 0x1bec1c8828d012a 0x6dc02b82d309e2 0x4f41a783950a4e 0xacc05f84f682db) (w 0x65c101844b088a 0x24427886fb1706 0x15c05181730316 0xe540db81b303c2)))) (q (q (q (w 0x2d9205fc13d069e 0x94405f850f04ea 0x3540b681bf0e6e 0x1d0c10482010372) (w 0x2fe01080c7062e 0x5b631d8c9906d5 0x1dd205dc4370175 0x11bc58889b31742)) (q (w 0x19243b5816d0176 0x24b20b6c4bd158a 0x31720c4c0150796 0x2c0cb846f0702) (w 0x142c2108107012e 0x64204bc6490862 0x2b6408381e10122 0x4f428481730856))) (q (q (w 0x2caa0dfc527072a 0x80e0c583910d96 0x8263658b2b0519 0x15242df85ad0c1d) (w 0x24b4269863b07ee 0x2540cb818709f2 0x124408382030412 0x25c0df8189084a)) (q (w 0xcc425e8be50a4e 0x191c2ef813d072a 0x29c1fc8b98812f 0x1b5c23741898a4e) (w 0x125c2ea800b079a 0x5cc00d84310a16 0x6241f680590362 0x177c04b81f3051a))))) (q (q (q (q (w 0x2f94293813d0c8e 0x29ca005c331097a 0xe5c1d9805998c6 0x12f45f2816d0016) (w 0x6e418b81bd0662 0x2fc06383510002 0x26ec0c584c68017 0xb2c3f1409785e6)) (q (w 0x24c55a8391098e 0x237434880970afa 0x65204bc49d069e 0xdb453e81a30d22) (w 0x1b2c1c880910602 0x25a0b6c49d0752 0x25e0b684c7078e 0x28455680930af9))) (q (q (w 0x60624e83910302 0x28c1e385fb0079 0x142c348857d11ba 0x3fc0c94189893a) (w 0x62404b81a382de 0x25e392816d0302 0x7bc0cf809f035d 0x32c20b6c1a3098e)) (q (w 0x6a0bdc1ef02f6 0x7bc09cc13911ba 0x260c0bd81970126 0x12740b6817302e2) (w 0x6520b6c1a3098e 0x244180819702f6 0x131c0d1816d0d96 0xd0c0d8416d893a)))) (q (q (q (w 0xf41e5417b836a 0x1b2c0b781710272 0x28c5cc836d02f6 0x19242ef850f1456) (w 0x142c31f83b10c8e 0xca40b684f90a12 0x2fc0dd8097093a 0x2c0dc80c7062e)) (q (w 0x6ec0638317078a 0x1e0201ec00b017e 0xc5c005803d16d2 0x27c0df400b818e) (w 0x5cc2918bbb02f6 0x309c272403d862e 0xf408182550932 0xf60ef83170282))) (q (q (w 0x13e431d856b01c9 0x41258001120a 0x18c0c3892d07c6 0x139406580c905ba) (w 0x124c0bd855b0306 0xf429480a3001e 0x2fc1a880210372 0x31c18b800b0c9e)) (q (w 0x25e0c3871a807b 0x32660b88eb0ad6 0x19141d885f70c79 0x11d42ac850f0c92) (w 0x6e40a08b8d0192 0xd44000864f0042 0x6ec01e800b0e46 0x3260638317017e)))))) (q (q (q (q (q (w 0x25a072c1b91851 0x14a407288eb0b82 0x193c01e87230192 0xd4400083170016) (w 0x2e05f81bb018e 0x1fec0c380bd0fe5 0x6f400587f70f92 0xe5c02c403d817e)) (q (w 0x400187e50c92 0xc5c00587fd06a2 0x16605f81bd018e 0x16602c83b30c91) (w 0xcac154849b08e5 0xec42df82b30356 0x29f40c5863f0c76 0x25e0dc83010122))) (q (q (w 0x27c00d849b06d9 0x131c0ca870102e6 0xc0453e809709f2 0xe540f0818b0122) (w 0x16428786510ee2 0x840dd8251007a 0x31c18b800b0372 0x1ff41aa80bf037a)) (q (w 0x6f406383170016 0x84393800b817e 0x1d644d9846e807b 0x16651c80030e9a) (w 0xe6c05b8455144d 0x1d6402c83a10762 0x1d5202cc24d0e9a 0xd440008059030e)))) (q (q (q (w 0x31c18b875f167a 0x2e005803d0042 0x8614283ad14ed 0xfdc26b83450b29) (w 0x234201ec5250bda 0x16ac10040598a06 0x210420e40978792 0xfbc13d86d71996)) (q (w 0x10c460b840f08a2 0x804377807707be 0x25c2d285970002 0xefc35c89890dce) (w 0xf8429983c9079a 0x2fe2f9860e812f 0xf8404b80ab0e01 0x31e29382e2812f))) (q (q (w 0x11a2064c05b15d9 0x73c57f4103839e 0x5b609989508273 0xd02008c0110185) (w 0x73400740c38a16 0x5ee2da8980801f 0x22a2010c28b0041 0x16d449e41818b6e)) (q (w 0x6262f2849e8307 0x332a0cfc5b50a95 0x157c2c241a38a06 0x6be1b180008357) (w 0x20dac5a90001 0xbfc00041bf85fa 0x7ce0fc800083bf 0x20fcc5a50001))))) (q (q (q (q (w 0x167c00042038b36 0x8761ac80008413 0x2125c3030001 0x96c000425185f2) (w 0x216042800084ab 0x2041c0830001 0x7f4000407d80fa 0x96e1ab800083fb)) (q (w 0x213ac3510001 0x8a40004227844e 0x8be11780008453 0x2116c22d0001) (w 0x93c00041fb83f6 0x9861308000849f 0x212fc25f0001 0xd74000422b8456))) (q (q (w 0xa161af800084f7 0x2134c2690001 0x9bc000426784ce 0x8ee11e823a8003) (w 0xd82045c23d0115 0x8f41b3426f847a 0xee414a84ca847b 0xc44121428b8776)) (q (w 0xe3c2a9863c8553 0x1bec5a686ea8567 0x1c040638779125a 0x10841e581870156) (w 0x51c10040ab8e9e 0x1b9413d846c857b 0x21d451542c9830e 0xb2428182cb8e02)))) (q (q (q (w 0x109421584210796 0x1ba2164c1470402 0x9216bc003186e 0x7b406b80f915fa) (w 0x111c4d988ed11de 0x35e51c850307a6 0x1ae41df82d70e02 0x7ba0f6c2c9028e)) (q (w 0x8040f686e50156 0x109416588c9028e 0xaf41e584210856 0x6d426f884e83db) (w 0xdc43804201835e 0x1b9c0f687e30402 0x1ba457d8700857b 0x16c37784dd09be))) (q (q (w 0x1b92164c1ed0fc6 0x1bac311838b16b2 0x7b43f1835b04f2 0x23243804279857a) (w 0xb2413c86370c9a 0xde40f687e30dce 0x1f8a13cc1ed0fc6 0xb2e0f682c986f2)) (q (w 0x9e42d182990dc9 0x1f8c15e82cb0dce 0x45e08b81ed83da 0x9bc010813d1101) (w 0xe2c191830b0dd6 0x45c37280ab0c46 0x860f686fb01ea 0x7e404b80f518a1))))))) (q (q (q (q (q (q (w 0x7b437d86e70042 0x7b42a886fa8043 0x1b92010c0210dca 0x1ba407a8623040e) (w 0x25e0f686fb0042 0x1f8a055c02103dd 0xb2404bc0ab012e 0x45e61984d68157)) (q (w 0xf2c2ee8ba10dc9 0x554085811707c6 0x45e0f686fb02ae 0x1d3a0f7c4830d55) (w 0x9340f783bb07b2 0x1b944c486b90eda 0x1cc04b8275030e 0x7b437d811700ee))) (q (q (w 0x1db412681ee84f3 0x1ae413c86eb0586 0x61c37280731312 0x7b437d811700ee) (w 0x141c4bb4073812e 0x45e08881491916 0xcfc18882c10679 0x45c10f82798676)) (q (w 0x212c32385af08b6 0xefc00586eb073e 0x7b437d89890d72 0x1cc29984bd012e) (w 0x61c27186e480e7 0x45e0398701012e 0x45c13a8187058d 0x1cc38084bd012e)))) (q (q (q (w 0x68208bc1ed0df6 0x6860d58abb11ea 0x6f40c280ed1992 0xefc0c386e515a2) (w 0x1bac04b85030d72 0x1bec0398701022e 0xc055407383da 0x9e2076c0730dd2)) (q (w 0x45e1cf87ab049a 0x463aa80110e35 0x92c0c2c1d31395 0x31dc03941ed811a) (w 0x30e201ac03504be 0x20c067407384b6 0x1982047c08f037e 0x202210fc6670eee))) (q (q (w 0x20f212fc81500b6 0x136415342798bce 0xce019808a854f 0x30f40b3812d01d9) (w 0x4b40d380ec825b 0x69e03f80ec825b 0x183215ec0fb01d9 0x1b5415e42c78712)) (q (w 0x266c098816702ca 0x320c0258852857b 0x30140f88153061e 0x7c64a7807703d6) (w 0x49e093812101d9 0x8ea164c22d00e5 0x7f419742cb97ba 0xb4411d4105820a))))) (q (q (q (q (w 0x4de09b8c770696 0x21438081231635 0x16c3fa81af00fe 0x59c03f868085a3) (w 0x77c11c42d782ca 0x273c3f94239836a 0x16c3fa820d0c46 0x6d40ef826885c7)) (q (w 0xbce5a787fa84d3 0x1fd43db82e304d2 0xb62134c1af00b6 0x20b43fd823905a2) (w 0x6bc134888f072e 0x8e63a9805b0fea 0x1fdc3e4811906f1 0x27143db8269828e))) (q (q (w 0x8e63b887530472 0x5bc0b888b10155 0x1fca055c1b3036e 0x1edc4e281fb161a) (w 0x1d4c11c81e304d2 0x8e602d87f50ee2 0x16c3fa8b7f05b1 0xd34029823a84d3)) (q (w 0x21cc0948af902c2 0x3a41ad805b0ea6 0x14e11c82690f6e 0xc3c18681e913cd) (w 0x236c19183270c3a 0x1fd41f587f70f92 0xe2c029823900b6 0x1054416405386f2)))) (q (q (q (w 0xc3fe41e98bc2 0x12c410a405380a6 0x8240004239873e 0xb442b4269845a) (w 0x80c2c9402d805e 0xe140e0402f845a 0x1ae0358c8e8383 0x20f432288551515)) (q (w 0xb462af89790c8e 0x7c00d801501d9 0x6e13281b0802b 0x187c25585390985) (w 0x21404b401f9036 0x164397409780fe 0xd3202cc7b70f82 0x4fe13a822b027e))) (q (q (w 0x1072029c0530fc9 0x12cc0cc41b195aa 0x1a3c378419981de 0x13ec03742e383ea) (w 0xbe604280ec80df 0x3160a480c5067d 0x52171c2e30ae1 0x21644f042fd8146)) (q (w 0x5dc0a8402d805a 0x2b4a0bbc331081a 0x181217fc5eb02f6 0x50e64c87b10286) (w 0x1cda181c1d10b39 0x125c00a430d80a6 0xb424382a0862f 0x25a150c331081a)))))) (q (q (q (q (q (w 0xeea090c1690242 0x1b0c65482b7016a 0xcc4206847d083a 0x6fc06740b5837a) (w 0x2d2067c1c50122 0x8a400040b5890a 0xcd2000c20904a2 0xff4117807d0276)) (q (w 0x6fe0e78ab28277 0x11e403483e90821 0x272418c88708453 0x12a4310422f85e2) (w 0x11645b942b78626 0xbc603b84790822 0x922096c99b0259 0x4c42a743139806))) (q (q (w 0x18f4283817a8633 0xc2c19043298c7e 0x14fc23b81da8657 0x1aa45b283b518ae) (w 0xb7c54c85031476 0x35a19ac5030efa 0xc19a85630172 0x140c51b8331081a)) (q (w 0xe641c580d081af 0x1bc58e40d1873a 0x1be0de830b1582 0xcd603e80830dcd) (w 0x2514443838300dd 0x64076406f837a 0x24da009c01d0026 0x344173401993d6)))) (q (q (q (w 0x15602a892c803b 0x582068c1cf16ed 0x169a173c25b0262 0x33219dc8f501a6) (w 0x3360e28b7705fa 0x2ddc06684950029 0x8ac03940cd8496 0x16dc3d58be480e7)) (q (w 0xcf6163845e85fb 0x21c41680d90541 0x2264025839f0706 0x2742025c30b162e) (w 0x1254051836d0a5a 0x36600981c5027a 0xa86190889b02f5 0x29ca190c131117d))) (q (q (w 0x7140664341845a 0x229c09c80ec8687 0x13741ad82bc868b 0xe418b42bd8262) (w 0xc5e153864d10fa 0xdea1a8c4670b89 0x10fc1ee83010212 0x126c0498ab5089a)) (q (w 0x3640e280150ba2 0x4f406488e50213 0x1c643a985a300b6 0x1fcc5a687b70832) (w 0x32639b84f915d6 0x24c2e88ab5017d 0x2ec205fc1c50936 0x78413f83010ba6))))) (q (q (q (q (w 0x4c06c80bf018e 0x16c00b8136818f 0x5cc00d892c802f 0x18d400b81090a56) (w 0x16c0e2813d018e 0x1edc38c87530b46 0x139c27c8b4d10be 0x1cdc0648aeb0fe6)) (q (w 0x24c526834a802f 0x42400a8bc70936 0x3640e2813d00b6 0x14ac02a81e08037) (w 0x2c2202ac013038a 0x126c04183e10baa 0x15400a80cd0036 0x16c12581c501b2))) (q (q (w 0x6e09e821d036a 0x1c6202ac3d505c5 0x1fec39b801b0832 0x6c43687b68037) (w 0x5c27c875309ce 0x26e441f40178ff6 0x1fdc25e801b92b6 0xbbc02d87f50f92)) (q (w 0x4f42a082d88107 0x1fd45a787b7043a 0x5c041875300b6 0x5e281850709fe) (w 0x70c15e82530f6d 0x20e3a9805b0fea 0x1d4c0e1812b05ad 0x5c26e8083035e)))) (q (q (q (w 0x118439340178a06 0x125c14380310716 0xa9c3268039002a 0x52041c4d909f2) (w 0x1ee2063c4930932 0x20143ff8b4f165a 0x2c64648880c8193 0x16c31180c8819b)) (q (w 0x16c066852709b2 0x1d343ac801a8193 0x32425e875d05de 0x20c064805b0eae) (w 0x5c281850709fe 0x1d745a7874a8107 0xaf402d8ae30eae 0x20c27c831703a2))) (q (q (w 0x29541dc4083802e 0xc42ae81b90716 0x18dc00a821d092e 0x6d4153864d0072) (w 0xe2c4e3403189b2 0x31c20c87108193 0x3245a7872f0072 0x136429385550062)) (q (w 0x1eea01cc1c71802 0x300401c873b169a 0xbac3ae403980b6 0x82018c0310072) (w 0x59c0b4812f0202 0x7440d78125012e 0x5c26c80830062 0x1064392401789f2)))))))) (q (q (q (q (q (q (q (w 0x364200892c8043 0x71c293813d033a 0x165c0ff808a8063 0xc42e9809f030a) (w 0x7841b683010122 0x2d3439287c3093a 0x71c5758419100e 0x1d0c28187fd0a4e)) (q (w 0x1d7c009801704de 0x52c0444031802e 0x156420c80398e4a 0x193c3af8527038e) (w 0x140c3fe84f90062 0x3b2018c0170e86 0x2f1c067808f00fa 0x127400980d903c2))) (q (q (w 0x1f0a03ec1c70a4e 0x8403e8083969a 0x1d0c01885030ffa 0xe2c334407d802e) (w 0xf341e9899e8193 0x5bc0ca82af0192 0x23c048803501da 0x149c0f0822d019e)) (q (w 0x1f409d8209093a 0x140c3fe81c70042 0xc400b874309f2 0x5c3a180830026) (w 0xe2010c0170ebe 0x149c0e385590f7e 0x1d0c28187fd09f2 0x8432788190716)))) (q (q (q (w 0x8600b875f002e 0x1ff40108ae30ebd 0xa0200bc0170a06 0x2f640bf4021810a) (w 0xd32018c3a5057e 0xe3c35140358456 0xf3c0c14039870e 0x12dc25d863b094e)) (q (w 0x20e132892c80fb 0xe42047c013051d 0x4c03c40c98026 0x33600986ca80f3) (w 0x26ea06cc0130519 0x4c0f041098026 0x4be0098b1e824b 0x2aa09bc0131305))) (q (q (w 0x5c31f40138026 0x20c0db40178716 0x59407d80968107 0xe7c0ac40ab82ce) (w 0x20e09e808282d3 0x5fe10984830491 0x1ee20cacaeb0ffd 0x178464a41b595d6)) (q (w 0xa1c2be41e187d6 0x1efc3fe8725150e 0x193c27c88c909ca 0x1d0c00b838b0ebe) (w 0x15f42dd41ff9032 0xe2c0ff863e8427 0x2642eb844c83ff 0x94e151894a8133))))) (q (q (q (q (w 0x99611682030b1d 0x11fc20e8bad124d 0x145c598853d144a 0x1ff213fc1bd14ba) (w 0xf0c3e142819192 0xa3e1d48b2a851b 0x362153c8290e85 0xabe0678959078e)) (q (w 0x18c39881ed093a 0x7fc3a1828d054e 0xa3614081c70a1e 0x155215ec0f50e85) (w 0x5ac05182cf09ca 0xafe08480cf1296 0x1f0c15e81530216 0x143c00b87f116d6))) (q (q (w 0x92c140849d038e 0x1d0c14681bb0e4a 0x7b415742cf83fe 0xb3c5b580630f86) (w 0xa340dd8725093a 0x1d0c00b87f1038e 0x1d7c287828103fe 0x5cc2a6879e851b)) (q (w 0x22c1588191006e 0x28c0c286910066 0xce180894b0122 0x54c0858109033a) (w 0x127422087c3057a 0x71c15381bb0e4a 0x1dc287828103fe 0x1d7c146826f0e86)))) (q (q (q (w 0xf1c0b581ec806f 0x71c15f408b8266 0xc9c14e80548267 0xe2c569887b0a8a) (w 0x5ae0c0864480ab 0x6940c880e900a9 0x15f434880930196 0x92c04581330a52)) (q (w 0xa9c0dd8725093a 0x7fc2fa884b0f86 0x71c01b8743002e 0x532065c75f0502) (w 0x2cc40ab80f101d6 0x12740e380328267 0xce0e3819d1612 0x1c94019810b1899))) (q (q (w 0x1d7c3e181330376 0x1fc440a87e11096 0xa043a1801703fe 0xce065826f006e) (w 0x33c04585230211 0x212c3af87c30686 0x127403b8063006e 0xa043a180330e62)) (q (w 0x8b41a6403383fe 0x204540403784b6 0x22e042832c8103 0x4e2a680990025) (w 0x46203cc17300f1 0x51c3f888150fc2 0x2663e180170066 0x7ec136820314b5)))))) (q (q (q (q (q (w 0x32c10388068197 0x8ac1a38397019a 0x96c0b0802317d2 0x1ff40e880170fe2) (w 0x26401981291192 0x25c0ad816c8197 0x4a405580cb019f 0x1ff40e8809904b6)) (q (w 0xba065c0331192 0x32c3af402f87c6 0x2c3440340cb9032 0x77c13381e303f6) (w 0x2fa41158347019a 0x23243af887302c2 0x32c01b880f04b6 0x2644e980330132))) (q (q (w 0x2fa407340cb8066 0x48c03f875f02de 0xcc04c80cb012e 0x15f403c879e8197) (w 0x2fa40ae89b680f3 0x14c2073c80f0066 0x122c418880f167e 0x2dca091c2ef00ea)) (q (w 0x8c42f0850f1702 0x94c1bd4133901e 0x24c0df8559034a 0x39c03c8499109a) (w 0x1c9400781330af2 0x264094864f0246 0x1ff4065881903a2 0x1d7c1e880331192)))) (q (q (q (w 0x2404044855a80f3 0x48c39282870afa 0x7443af80790c9e 0x206446487fd0066) (w 0x15cc19440798196 0xa8c2ba86128113 0x8140af81970082 0x8ec0768347012a)) (q (w 0x2584053847117d2 0x3642e986710922 0x744094828f0a52 0x1e414c88070ebe) (w 0xcc04c88c90ffa 0xe5c1db40418196 0x32c1c582ed0082 0x4c1e6840e8083))) (q (q (w 0xc1c3cf84970ba2 0x5c3f883eb03a2 0x4a446487fd00f2 0x4e3af80330132) (w 0x5c3f884a50535 0x4c02084668247 0x4a4403807503a2 0xcc176829912da)) (q (w 0x48c46487fd0132 0x2e4c40780cb0ebe 0xc040c240138716 0x19c408480810122) (w 0x1d7c14d80418252 0x1fc40198099094a 0x4c392880f002e 0x24603c88c90ffa))))) (q (q (q (q (w 0x15f4051836d0211 0x142c348875f0252 0x1c9424e80910147 0x1ff403c81d10026) (w 0x4e01980991192 0x1f5c152812f032d 0x23c42e980e70c26 0x4a42bc81d10b2e)) (q (w 0x124420f80990066 0x1e42f688c90ffa 0x36424885550026 0x4c03c85970466) (w 0x4a446487fd03a2 0x164a048c0990066 0xe5c0db828312ca 0x201c2cb8091076e))) (q (q (w 0x1d4009838b1862 0x1c943af812905da 0x32c03c801703a2 0x26401988c90ffa) (w 0x165c64f89488123 0x143c2948c31100e 0x1d7c17680750026 0x32c03c80170e4a)) (q (w 0x242009c8c90ffa 0x4e1c580131726 0x21341bd81a506d9 0x15f4049840317d2) (w 0x74404c875f0082 0x1ff4009849d0066 0x127405180791192 0x1ff403c81d10026)))) (q (q (q (w 0x4e01980991192 0x2612019c3f10e69 0xe6c22e851b0b66 0xbbc4ad882d0742) (w 0x70c09080aa8083 0x1e60e189dc80eb 0x1f92048c60b0fe9 0x23243fa40939192)) (q (w 0x2c6453d82d88133 0x28e00b80930026 0x244065c6230ffd 0x28c019801300b6) (w 0x2a6c4d54091802e 0x145420e8b9d03ae 0x185c40d83cf0a22 0x121c3f684a50a06))) (q (q (w 0xcc186800907d6 0x24604880170146 0x16c40689a91251 0x1fec00980170fde) (w 0x2c6447b40918122 0x782051c0170026 0x2c6406540d9843a 0x18744fb40cb80b6)) (q (w 0x39e07a838b0646 0x32e05180130196 0x2408c82b90f75 0x2ac084c73b1012) (w 0x1cec26f81d1035e 0x40438a412180b6 0x7440d780ab00ea 0x364397874b09be))))))) (q (q (q (q (q (q (w 0x28c0658121169e 0x6a03ac0130122 0x1fa431f850709fe 0x14cc00b87c50fd6) (w 0x1d417780910716 0x20e200dc01300b6 0x141c27f806b13c6 0x1f44404889308ba)) (q (w 0x1d4177801b01ce 0x2bba00dc01300b6 0x1eec500835b00c6 0x74408481190eae) (w 0x244404873b09be 0x4c02d807505de 0x5c00d80330012 0xcc00480750082))) (q (q (w 0x15200dc0170036 0x1ae00d804181ea 0x2ed408780ad0781 0x1ac05884a51112) (w 0x16c406863f09fe 0x1fbc1c580f51022 0x1ae009801b002e 0x42c02d88891019)) (q (w 0x137c3a081af0156 0x25b203ac74103a2 0x3b40968af11386 0x1e409480fb0202) (w 0x4643e0875d06b6 0x137c3a088110fba 0x1ac03a874103a2 0x4c00d80170fde)))) (q (q (q (w 0x17d402a401b8122 0x1ae00d805581ea 0x3c29180bf0029 0x13e438b8a310ea2) (w 0x193402d88930832 0x1ac0bc85a30126 0x1d600d8013002e 0x145c4518a4f04fd)) (q (w 0x2462b9878880f3 0x4c02d80790131 0x1e6299806b00ea 0x127405f8acd0029) (w 0x1d5c38e864d001e 0x16c04c81951106 0x217c5ea801b0026 0x3d41c5863f09f2))) (q (q (w 0x331c40d400f80d6 0x19340154093894a 0x1fdc3ac8a4f0e3e 0x2ed4058810f0126) (w 0x18fc27c800f1112 0x4c07a838b10be 0x1e403580750036 0x1cf40048118801f)) (q (w 0x6c464830d0402 0x5c00780330026 0x1ae31180128057 0xac397821d1635) (w 0x1ac39c88890216 0xcc02d82010e76 0x5c00788c9061a 0x15c2015c01b0026))))) (q (q (q (q (w 0xac2fa806b91b6 0x13fc36186f30036 0x16c39d84a5015a 0x141c39e80090026) (w 0x1d600b800f0066 0x1d4259867b0135 0xac39e800913f6 0x16c39d84a5015a)) (q (w 0x5c00780330026 0x131203ac38b0c7e 0xa6403a40798716 0x148c23140758056) (w 0x15745d38497002a 0x193427c88730aae 0x4c03a84df0036 0x5c00788c9061a))) (q (q (w 0xac1c585fd1126 0x1a8c22f8018801f 0xc2009c331081a 0x117a00bc30b058a) (w 0xbf41618483007e 0x6f45b5839f1132 0x6f444283890706 0x6e5e983228033)) (q (w 0x6c1c1836908bd 0x2c5c44c803f058e 0x643fd87f7073e 0xfc19e40198616) (w 0xe7c0258899002e 0x1d0439e8737090e 0x22d45fe40178032 0x13b463a4019858a)))) (q (q (q (w 0x3c4075892f0cc2 0x1c840378ac1037a 0x6e198840d0616 0xbca015c295154d) (w 0xcea00dc0170036 0x2c5c4f68c3f04c6 0x2b5c351868f073e 0x643ea85ff0af6)) (q (w 0x1cdc243802d0bc2 0x5c00d87410e7a 0x5e198830b081a 0x662f185190c89) (w 0x146435f843916e9 0x29ec463827305f6 0x6f448b848711a2 0x6c3ee85da8037))) (q (q (w 0x1da42ed401b8e42 0x49200dc01b0e42 0x994052850f035a 0x1fcc0e286450406) (w 0x264416e87190bf2 0xe2c46b87bf0c7a 0x1edc3fd822d0ea6 0x327a016c01b002e)) (q (w 0x1aa453182651406 0x23841cd83b30fe6 0xaec31e89910ae6 0x1fd4016838b0c7e) (w 0x1f243fb80170f6e 0x8da00bc01b0ff6 0x1fdc1c5818d01ea 0x14ba016c7fb0f92)))))) (q (q (q (q (q (w 0x46c62e83b30dbe 0xe2c416818d12b6 0x1fdc3e48017005a 0x2f2200bc01b0ff6) (w 0x13f42b988e10032 0xe2c31f82bb0a0a 0x1cdc39e87410012 0x5c46487368033)) (q (w 0x1c8413585da802f 0x30d4203401b802e 0xe2c256402d85c2 0x9ac07a85eb05e2) (w 0x1fdc016c077005a 0x6e00b801b0ff6 0x5c39b858b0032 0x4a00bc01b0e82))) (q (q (w 0x24bc4a280c101c2 0x10b4310401391c2 0xc3c19284a903ea 0x55c033806d023e) (w 0x238407a8b1902a2 0x2da009cb130026 0x15cc1d9839b14c6 0x2c4c470838b0576)) (q (w 0x80c22740138026 0x1fb401680128033 0xc3c4b8833a8027 0x1a640bb8ca50442) (w 0x1b416a86a30d1e 0x55c0a8823700ce 0x3d411b802b0bc2 0xc9a00dc5e106d2)))) (q (q (q (w 0x6a016cc6f01c6 0x160a00dc0130ed2 0x20b2018c581009e 0xc430e83230762) (w 0xda42f084d1169e 0x3d4016403181ea 0x4c2f080310056 0xac016401b8036)) (q (w 0xfbc10c85868057 0xae2f0802a805b 0xb4015838b0f11 0xae13583690bc2) (w 0xbbc2688a931439 0xac07880eb0cc2 0x1784016826b06d2 0x313200dc01b0026))) (q (q (w 0x191c2c18409066e 0x16e45f28a2917d6 0x4e009801b0b6e 0x4c00dc003001d) (w 0x151400c88048027 0x66009880d0716 0x2bac108838b0111 0x4c00c80f511b6)) (q (w 0xae00980408033 0x18fc21e80df02f5 0x236c2f58ad303e2 0x204400e838b0fba) (w 0x4c00c802b01ea 0x6dc18a80788027 0x99429386d905b6 0x1c9c190822d0406))))) (q (q (q (q (w 0x26441cb872f0e72 0x1cd41c582bb0092 0x1d0439d8009002e 0xbc1eb40198026) (w 0x237c39787390b8e 0x264431e85730736 0x1cf400482bb0092 0x641c587410e76)) (q (w 0x2d3c3a040198026 0x31c383402b8026 0x52c5b6838b1682 0x143c39381c70c9e) (w 0x178400b862912b6 0x640098741001e 0x129c1148a088033 0xadc310882b170a))) (q (q (w 0x17ac01c86790d8a 0x2384004888710ae 0x2c643258a190616 0xc7c05b402d94d6) (w 0x30440348229048e 0x5640ea83a30cc2 0x2864535802d01de 0x64470873d0012)) (q (w 0x1e22016c0130e82 0x17ac47084ad0452 0xe2c0638b40805f 0x149c0d9864f02e6) (w 0x3540e987270642 0x8bc383802d0e5e 0x1d0400b86290e6a 0xc0098019001e)))) (q (q (q (w 0x734041402d801e 0x8bc28787070e4e 0xac39780d512b6 0x4c3a080170e6a) (w 0x3c01685790032 0x2eac09a40138036 0xc944a7807704d6 0xe3c217401783d6)) (q (w 0x120c2d882488033 0xb602a80128057 0xe6c0bd85630369 0x2b4c15d863f087a) (w 0x17d417e801d0716 0xac159826b0026 0x5a00ec02d00ee 0xe6c0bd8c310766))) (q (q (w 0x2b4c15d863f087a 0xac00e83310716 0xb413580770566 0x3c00180130bea) (w 0x85c5f3810c802f 0x7946378a1c803b 0xc8c30e8a3e8057 0x2f940bf838b0f12)) (q (w 0x1dc0a9826b003a 0x3d401680170056 0x276c0dd85a0803b 0x17d45128517083a) (w 0x9ac5da8433003e 0xfac5f588e70892 0x4c00b802d003a 0x354190834e802f))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc1a08726803b 0x2415d8049072e 0xc00b87350e76 0x5a4436401f801e) (w 0xf4c0a78b0a8057 0x12344de827d0abe 0xe2c31f8ad3087a 0x2400985f501be)) (q (w 0x5c00f802d8e7a 0xdec01d8576803f 0x6e4539834b049e 0xef40fc87270642) (w 0x16fc14b80e90e72 0x6a400c80d509f2 0x3074397863f0c7a 0x1cd400f82910712))) (q (q (w 0xc00780170026 0xc841a54019801e 0x85422083970e5e 0x17d4314826f0716) (w 0x6439e80090026 0x1cd40168017001e 0x83400e4013802e 0x4c19583390e5e)) (q (w 0x3c00c80170e6a 0x29ca009c00f0006 0x172c5254017819a 0xe2c048401980be) (w 0x7e0d482fe803b 0xda016c0490f69 0xb43f480130446 0xb600981470012)))) (q (q (q (w 0x51c004804906ed 0xc601680130592 0x96c15d813110c1 0xde00981470012) (w 0xc401b802b0f75 0x240244031805a 0x1fd416487b7028e 0xb601680310026)) (q (w 0x2ac43c80851139 0x1eda018c01304b6 0x6c01640378056 0xdba016c5791192) (w 0x4c0a388c90012 0x6c3f5839f0716 0x25c33887508073 0xe2c31f84f90026))) (q (q (w 0x8c00f403b8036 0x20fc094837304f2 0x4c0a380090ea2 0xe2c2b98b650fd6) (w 0x4a41b981e88047 0xec3a8883f0046 0x1fac0a380090a1e 0x18fc27f850704b6)) (q (w 0x1ed4009838b16ca 0xb400d87e90072 0x68c059840e8047 0x75c259819907de) (w 0x179c0be81a9083a 0x8c322895b137a 0x2431f850709fe 0x1fa43f58013028e))))) (q (q (q (q (w 0x6e00d802d0716 0x4ac293839706a1 0x13e43a5887308de 0x18fc246843d09b6) (w 0xac1c58ad30f6e 0xb400981470012 0x1fb4464801b097a 0xb9c03986808047)) (q (w 0x8c439803109b6 0xb6009801b097a 0xb401180cf0025 0x21cc01884db0ea6) (w 0x12f446480130046 0x2d543a5401b8036 0xda011c10b0256 0x2f12016c8c9097a))) (q (q (w 0xca2018c01b05be 0x27e41cd82e50532 0x6c01883b9077a 0x283c5318328806f) (w 0x10f4237839b0766 0xa64246863d0c7e 0x6c00981470012 0xcc45f280398062)) (q (w 0x5a01bc4bd006e 0xb9400bc245041a 0xe2c01b829103ca 0x232400d802d0ea6) (w 0x8f40118164805b 0x136c007801b0c52 0x8e009802d03a2 0x51c004802f00d5)))) (q (q (q (w 0x1bb419381eb0026 0x2f9446d80310cbe 0x6c2f584bd0662 0x8fc1b986c2805f) (w 0x10f42598039081e 0x123431e863f0566 0x2f9429981470012 0xbc03184bd0662)) (q (w 0x4c40b1801b0716 0x8c00981d109b6 0xbf400e4023805a 0x6c0a3800911b6) (w 0x3b402180e9097a 0x4c01180fb0202 0x8e1fb8364803b 0x3c00e802b0435))) (q (q (w 0x14a015c00f0006 0xb6009801d1192 0xc6c34d83e70449 0x12cc30e80470cc2) (w 0xacc19c80ef01ee 0x7c15081e505ca 0xa6431e83310652 0x141c2b9846f0736)) (q (w 0x241c5863f09fe 0x14cc3f5801b028e 0x7401680130056 0xbbc53185b2803f) (w 0x15cc237839b003e 0x18f431f84ff0a0e 0x2401685330716 0x1fac00d8013028e)))))) (q (q (q (q (q (w 0x1ec0764013803a 0x3c00180128037 0x4e2878240801f 0x19dc17283130cb1) (w 0xc4406d811d0486 0x17a444b833f07de 0x1eac2f382171442 0x61a00ec39f0012)) (q (w 0x3c1bc401f801e 0x2564068829e8057 0x216c45d880b02e6 0xccc425402d8392) (w 0x60a017cb910eda 0xc631d8bdb0176 0x4e1cf80130c91 0xd1200ec2fd0039))) (q (q (w 0xaac388839508d6 0xde007812b0a06 0x18ec3238a3b0311 0x1abc17a40398a06) (w 0x2d4174866713de 0x14ec29f85190052 0x120c14a81110a06 0xb0c509828b0772)) (q (w 0xa60de839f05fa 0xee31d89410c7d 0xb3201fc00f0315 0x3c1974041801e) (w 0x11e00780fc8087 0x7da024c00f01f1 0x3c064404b801e 0x14e0078394809f)))) (q (q (q (w 0x294a02ac00f0755 0x3c17b4067801e 0x1ae007825880d3 0x13da036c00f09e9) (w 0x3c07f406f801e 0x1d6007835280e7 0x1203cc00f08d5 0x3c0834005801e)) (q (w 0x20e007819e80f7 0x9ea044c00f0509 0x3c0124091801e 0x24e00781fc804b) (w 0x9d2005c00f0015 0x3c0f94097801e 0x26e00782708133 0xc0a051c00f0209))) (q (q (w 0x3c09f40a5801e 0x2b600780d68157 0x6a007c00f0631 0x6e03c81630206) (w 0x179c44b85af0551 0xc1cf87ab0bd2 0x9f2058c21717ce 0x76c1bf863d091a)) (q (w 0xe141c6831c8167 0x2d610a86490c8e 0x17b405383fb1731 0x1b7c06e40a78a52) (w 0x16bc31d86a702f6 0x1ee03d80ec8177 0x187c0a48bcb1915 0x275205fc897067e))))) (q (q (q (q (w 0x30c10986910bda 0x203c392850f093a 0x1d7c038884b07c6 0x13942de8115170e) (w 0x2ea038c1470fe2 0x5aa05dc5071476 0x30628384ff107e 0x2ebc03e84a90049)) (q (w 0x2cc2838bcb00be 0x191c32485af0bce 0x105c2838030804b 0x16bc05986488063) (w 0x107427f803a80bf 0x27c458b403b8dea 0xc441c280870d0a 0x2dca03ec67d083a))) (q (q (w 0x502043c4790bc6 0x156c2ab83c50926 0x193c00681c70a1e 0x51c27285f51096) (w 0x363f8875f022a 0x744052802102c9 0x8604884db00f2 0x2d2059c02b1031)) (q (w 0x15fc26440c3875e 0x8d40f783bb0742 0x315c3b6824d14be 0x32e05180ec8193) (w 0x140c126825d11dd 0xbf43aa874b1472 0x98422140cf803e 0x10c0b0809904aa)))) (q (q (q (w 0xe042ef80e90386 0x191c3288a790876 0x140c5ed863b0c7e 0x4ac1cf840d05fa) (w 0x34600f8091019e 0x24406885911009 0x34c02440d1803e 0x12d408b867507b6)) (q (w 0x10ec12e8979083a 0x28ec3238a3914f2 0x27b42818bdb0c76 0x7c17e8739073e) (w 0x1cba024c40d01a2 0xde3978091006e 0x19a024c0cf0092 0x1d6c19f8249008a))) (q (q (w 0x2d453c843b041e 0x140c5ed863b015a 0x7600e839f05fa 0x172033c049081a) (w 0x23bc49d8b910a6e 0x18fc51c80071892 0x10344878a110a06 0x124033801f0f72)) (q (w 0x28e4237404985fa 0x19e1cf805d9366 0x1edc00f87f30fee 0x1262068049015b) (w 0x10341cf89ed0071 0xdc3a540398092 0x2dd42e18a84806f 0x121c043858b11d6))))))) (q (q (q (q (q (q (w 0x1ee401b890f1422 0xbf4024840d0072 0xde20680ad003e 0x1ee201cc5010511) (w 0x2e40de80290192 0x12600f82fd081a 0x21e3f980670f6d 0xdc17e840d0092)) (q (w 0xa402c4049803e 0x17d40a3840d0172 0xbf40248087003e 0xde00f840d006e) (w 0x584392806314d1 0x14c03c81c3068a 0x4ac048880707a6 0x1263af801f0e86))) (q (q (w 0x1b0c1c28a570775 0x192451c88850a32 0xe7c4f68815081a 0x12400f87c3100e) (w 0x2f3c0b8813680b3 0x13c076808d031e 0x143c01680a1013e 0x4ac040801b1096)) (q (w 0x6e43af805300f2 0x124659872500b2 0x28cc40c87430f86 0x7c01b87fd100e) (w 0x28e4411841c8037 0x140c29d8519037a 0x6f44f68815081a 0x7c40387c3073e)))) (q (q (q (w 0x6e01b801b0ffa 0x25c19080d50695 0x5d402780ca805b 0x4c4007809b00f2) (w 0xb60558097005a 0x10c1be8099011d 0x28c076804700aa 0x11e0058aa2806f)) (q (w 0x2abc31f838516f5 0x2402385190a06 0xb40058a131722 0x3b402080cc805b) (w 0x25c09e80530696 0x16443aa40478156 0x2e404b8047003e 0x6c1988be5005a))) (q (q (w 0x13c01b402d803e 0x26c00780750156 0x3b2024c737006f 0x73c09c825702ea) (w 0x3c098807500f2 0xbb438c80558136 0x3c1cb80490776 0x1d4a024c00b0e6e)) (q (w 0x79c00b4059808e 0x12e200bc29105ca 0x54425480db142a 0x914032866711ea) (w 0x122405b40878492 0x21e1068087075e 0x1a8c3248397069e 0x1d4c09e80170d4e))))) (q (q (q (q (w 0x290c3e487f314a2 0x7c024800b1722 0x24b41e98908802f 0x143c3a9801f0fe6) (w 0x1641988be5002e 0x5e00d802d0092 0x1c92016c0370e85 0x1d0c40380550526)) (q (w 0x1d7a016c01f005a 0x1ff401680b9008e 0x5e00f801b002e 0x7c04885910fcd) (w 0x72016c7e50037 0x1cd401685031286 0x1f943f887e70f8a 0xa200ec01f002e))) (q (q (w 0x1f943e2801d0172 0x1cd200ec01f002e 0x2f6c2c6401b8036 0x2e4401c8a130a06) (w 0x1fac3f387c50036 0x6e00f87e50016 0x6c05c80970b21 0x1f9c3f2801d0f6a)) (q (w 0x1ea00bc01f002e 0xac00b401b80e6 0x760238754802f 0x22ac00b40298f72) (w 0x1f0c0058564805b 0xb601680170006 0xde04b822b0869 0x1ff2016c02b0059)))) (q (q (q (w 0xc00b40398056 0x9200bc02d0072 0x20043e686470bd2 0xbe2012c01f073e) (w 0x1e405282ad15ea 0x5c26d809103a2 0xcfc03c8b62805b 0xeec12481b900c6)) (q (w 0xb405a82df041e 0x1ce41cf84db004a 0x1f9c40087cd002e 0x2ec02f4025803e) (w 0x212c3d580df08b6 0x20043e68533073e 0xeea016c01f002e 0x14cc24182c1017e))) (q (q (w 0x212c22d839f002e 0x28ec54140398f56 0xb429980390182 0xe7c2d788010f9a) (w 0x5c3d5884b08b6 0x201a012c01f004a 0x143c573402d8056 0xe5c00b84db0c92)) (q (w 0x1ee439c8049801e 0x15600f87e7004a 0x7c01280290fcd 0x1434018803a8053) (w 0xa455780770d52 0x1f34005876d01be 0x15401287b91002 0x30c50e4031803e)))))) (q (q (q (q (q (w 0xca4351868f0096 0xa45218aaf1722 0x20043e6800b0eda 0x15401880250f72) (w 0x7c0168003003e 0x59c4cd81a6804b 0x2440e5812b055a 0xab417c402989b6)) (q (w 0x1e40e880a51816 0x143c016c4db0122 0xc61cf80170c92 0xc841a5839700b9) (w 0x24400485330e96 0xc45f280170052 0x14cc02e4029804a 0x1fac0128031802e))) (q (q (w 0x1fac018403b873e 0x943a8812910c2 0xa401d821b0122 0x11464940298012) (w 0x9241228897004e 0x45c16f8027841e 0x241cf8013016a 0xc2009c02505fa)) (q (w 0x1b5c20e403185fa 0x1aa44878a39000e 0x93401883a10736 0xb2a01dc01f05fa) (w 0x192405a850f0af2 0x3c04d834d072e 0x2c09880751722 0x4c01d801709b6)))) (q (q (q (w 0xbf4004801709b6 0x9a007c0250052 0x2d40178117076a 0x241cf80b10472) (w 0x9401482fd049a 0xc41cb806a8027 0x3c009821b0ea2 0x19a007c0250012)) (q (w 0x1cf400480170a66 0x1c9a009c00f004a 0x1cd4009872f008e 0xf40cd4027801e) (w 0x6c0768095032e 0x15c047804f0476 0x6dc1a5817105a6 0x71c02981b314e6))) (q (q (w 0x35439383210a4e 0x1d0401380130e5e 0x3e00b800f0e6a 0x4e0158021002d) (w 0x8c3488b5f0029 0x136c6368a9d101e 0x4ac0e585270056 0xac3af877907c6)) (q (w 0x2cc0098025002e 0x5603c8b348027 0x136c3e1813100ea 0x4e009802b002e) (w 0xcc009802b0e85 0x3140d0400f801e 0x16242af80f303b2 0x1f405a8c8b094e))))) (q (q (q (q (w 0x5c29980391472 0x191c2db864908b6 0x28342d78331081a 0x4e1cf800f004a) (w 0x1744d980071415 0x5c299840d121e 0x7c51c824d17ca 0xe84003867c8043)) (q (w 0x1741e989b3000f 0x93400b85330e9a 0x1db402380279472 0x2f9401280210016) (w 0x13fc10f40298026 0xbe51c81ab05a2 0x2d41cb808714e5 0x1a9c3518027005e))) (q (q (w 0x2c3b68b911486 0x934014826b0042 0x4c5f28025001e 0x18c16e82688043) (w 0x42c00581550776 0x8b41a48397069a 0x26cc1684027812e 0x1f1401387e90032)) (q (w 0x934005876d0fd6 0x1ed4012800f11b2 0x1a007c0210026 0x1744d983d31472) (w 0x9343e0800b0eda 0x1f7400b85330026 0x1e012800f1022 0x22c00a400f8006)))) (q (q (q (w 0x1b2009c091014a 0xfac444810b165e 0x1c01283d3002e 0x1b403481a68033) (w 0x8604880a3065a 0x1fc2a1867101d9 0x17bc0008443010a 0x7c12880910412)) (q (w 0x400c880e8003 0x13c01f863f09f2 0x5c00980210702 0x3c3af87430122) (w 0xe7c13b80068003 0xcfc10586468027 0x4c4078209097e 0x1c009c39f022a))) (q (q (w 0x400780970f86 0x1c00780128033 0x24c1e340018002 0xdc00d80430696) (w 0x13c11383488027 0xd400d40138026 0xfc0208043078e 0x1f0c00980cd0132)) (q (w 0x3c00c875f0002 0x26b405380ec8003 0x65c0b8808f012a 0x1e40e586710326) (w 0x60415a8641009e 0x19243d5850f0a36 0x20843af839f002e 0x203c01284a51472)))))))) (q (q (q (q (q (q (w 0x43a187c30612 0x4e00787e1000e 0xf14176885d0695 0x20200cc00b097a) (w 0x1e40b0801902da 0x1d43af81cb0252 0x1c00b87430026 0x1d7a009c00f0002)) (q (w 0x1c400b4019801e 0x3c3e18001097a 0x198200dc0070026 0x86089810f1486) (w 0x5540a880650ccd 0x93426480218042 0x1552013c025000e 0x143c272849d0f2a))) (q (q (w 0x9c5d186490e4a 0x6c00c800b038e 0x20543f08013028e 0x9400b8001001e) (w 0x60158007097a 0x2062007c8890ead 0xac00080070006 0xee2003cb4f0003)) (q (w 0x5c324863f0ade 0x6601680168027 0x1d543ff80230945 0x23ac0e085c1015e) (w 0x6e4072855b1696 0x143c00c82ef0776 0x19242db85e5071a 0x14cc5a786470026)))) (q (q (q (w 0x136c1cf80010bea 0x17d4327801f002e 0x179464040138002 0x191c31e863b0033) (w 0x1f9c3f5801b8b82 0x4004839f0026 0x6431e4013803e 0x2f94466863b0a8e)) (q (w 0x2400cc0010bea 0x1cf400d4023803e 0x8c1cf80130e72 0x4e00f80090002) (w 0x2400080bd0fcd 0x7c009833117ca 0x6c02481448037 0x4009833117ca))) (q (q (w 0x1ffa004c01f0012 0x1e00f87b9000e 0x1ba004c02b0011 0xcd41e684050126) (w 0x445ba813b00c2 0x17dc66087550e36 0x147c62785890b82 0x8e41bf86c10dc6)) (q (w 0x7742db85e50bc6 0xe7c5a786490c8e 0x42fa80170a66 0x4600f840d0012) (w 0x4e00f840d0031 0x1c6c06380a90ab1 0x147c2e084e90eaa 0x6e407286e311d6))))) (q (q (q (q (w 0x179461782c306fe 0x774531850f0b6e 0x4417786490c8e 0x5c2998013073e) (w 0x42fa864f0012 0x7c00e4011803e 0x4c2e080508027 0x4516876d11be)) (q (w 0x441988be50016 0x20c50e4013803e 0x451681431486 0x237c1c28b91003e) (w 0x400982ef077a 0xcc45f2800b0012 0x272004c02b0022 0x42e087eb0f8a))) (q (q (w 0x2600f80090fce 0x16c00340038006 0x1e00f8003100e 0x4604480910e85) (w 0x4e00483050001 0x1200cc9850f75 0x400188070022 0x214437401b803e)) (q (w 0x744052801515ea 0x5c39c84df00f2 0x7600f80030022 0x2140858127001d) (w 0x5c26f80a5002a 0x16c00180110012 0x3c009873a801f 0x3e00d805b003a)))) (q (q (q (w 0x12f400b800d0f85 0x3c00080030012 0x402687fe801b 0x4600f800900b6) (w 0x31140d885e515b9 0x4c12f8001070a 0x212c28d851d0006 0x4423d89910012)) (q (w 0xc143dd40118002 0x2400080110f72 0x3402d800f081a 0x178c267400d803e) (w 0x2b74007c38d0bca 0x108c20688151322 0x400185c105de 0x62008c00d000e))) (q (q (w 0x1c00085c105de 0x46008805b001a 0x264456e825f001d 0x1704211801113e6) (w 0x400682ef000e 0x12003c40d0006 0xc4038007012e 0xeea002c01f0002)) (q (w 0x1417780070016 0x843a140018002 0x41cb84c900d6 0x2054003800b049a) (w 0x2400288070fc2 0xac00f80030ebe 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h28 h32 h36 h42 h44 h52 h58 h59 h62 h63 h64 h78 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4142,(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,(R Z1814 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z178,(R u85 Z1062 85),(R u36 Z2023 36),Z3443⟩,⟨(R u78 Z496 78),Z1224,(R u42 Z2340 42),Z3854⟩,⟨(R u78 Z705 78),Z1500,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4012⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z957,(R u101 Z1890 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z334,(R u85 Z1103 85),(R Z2059 u100 100),Z3519⟩,⟨Z539,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2409,Z3913⟩,⟨Z763,(R u63 (R u32 Z1562 32) 63),Z2682,Z4040⟩⟩,⟨⟨Z87,Z992,(R u101 Z1933 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z386,(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3651⟩,⟨Z559,Z1372,Z2464,Z3936⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 (R u1 Z1666 1) 37),(R u62 Z2764 62),Z4061⟩⟩,⟨⟨Z139,Z1031,(R u101 Z1985 101),Z3325⟩,⟨(R u65 Z434 65),Z1189,(R (R Z2270 u100 100) u106 106),Z3756⟩,⟨Z612,Z1436,Z2511,Z3982⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1762 u100 100) u106 106),(R u63 Z2811 63),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4148,(R u1 Z11 1),(R u1 Z11 1)⟩,Z932,(R u36 Z1825 36),Z2893⟩,⟨(R Z190 u100 100),(R u85 Z1068 85),(R u36 Z2029 36),Z3475⟩,⟨(R Z509 u106 106),(R Z1232 u96 96),(R u78 Z2359 78),(R Z3897 u15 15)⟩,⟨(R u78 Z715 78),(R u32 Z1511 32),Z2630,Z4021⟩⟩,⟨⟨(R u1 Z39 1),Z969,(R u101 Z1896 101),Z3052⟩,⟨Z346,(R u85 Z1107 85),(R u57 (R u42 Z2074 42) 57),Z3525⟩,⟨Z544,(R u122 Z1327 122),Z2417,Z3921⟩,⟨Z767,Z1596,Z2691,Z4044⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z401,(R u85 Z1156 85),Z2201,Z3666⟩,⟨Z566,(R (R Z1389 u89 89) u123 123),Z2473,(R Z3964 u15 15)⟩,⟨Z808,(R u101 (R u65 Z1692 65) 101),(R u62 Z2768 62),Z4085⟩⟩,⟨⟨(R u36 Z151 36),Z1037,(R u101 Z1995 101),Z3352⟩,⟨Z459,(R u32 Z1196 32),Z2276,Z3773⟩,⟨Z617,(R Z1445 u96 96),Z2551,Z3989⟩,⟨Z897,(R u36 Z1772 36),(R u63 Z2824 63),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2907⟩,⟨(R u78 Z287 78),Z1076,Z2045,Z3493⟩,⟨Z520,(R u57 Z1248 57),Z2383,Z3902⟩,⟨(R u78 Z719 78),(R u78 Z1532 78),(R Z2643 u113 113),Z4027⟩⟩,⟨⟨(R u65 Z62 65),Z979,Z1905,(R u122 Z3094 122)⟩,⟨Z370,(R u85 Z1112 85),(R u42 Z2126 42),Z3551⟩,⟨Z548,Z1341,(R Z2432 u127 127),Z3926⟩,⟨Z772,(R u32 Z1609 32),(R Z2699 u100 100),Z4051⟩⟩,⟨⟨(R u65 Z116 65),Z1018,(R u37 Z1959 37),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨Z406,(R u85 Z1166 85),(R Z2218 u105 105),Z3690⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1422,Z2481,(R Z3971 u15 15)⟩,⟨(R u78 Z816 78),(R u36 Z1724 36),Z2791,Z4089⟩⟩,⟨⟨Z158,Z1041,(R u101 Z2000 101),Z3417⟩,⟨Z473,Z1201,(R u101 Z2304 101),Z3813⟩,⟨(R u78 Z647 78),(R u21 Z1452 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4000⟩,⟨Z903,Z1782,(R Z2856 u127 127),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,Z946,(R u37 Z1878 37),Z2911⟩,⟨(R u78 Z293 78),(R u21 Z1081 21),Z2052,Z3501⟩,⟨Z532,Z1288,(R u63 Z2390 63),Z3909⟩,⟨Z756,(R u32 Z1554 32),Z2675,Z4031⟩⟩,⟨⟨(R u65 Z66 65),Z984,(R u37 Z1910 37),(R u62 Z3178 62)⟩,⟨(R Z374 u136 136),(R u21 Z1131 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3613⟩,⟨Z555,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3932⟩,⟨Z777,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z4057⟩⟩,⟨⟨(R u65 Z127 65),Z1026,(R u37 Z1970 37),Z3319⟩,⟨(R u1 Z417 1),(R u85 Z1170 85),Z2255,Z3696⟩,⟨Z597,Z1429,Z2485,(R Z3975 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1729 42),(R Z2801 u126 126),Z4093⟩⟩,⟨⟨Z162,(R u21 Z1050 21),(R u36 Z2017 36),Z3425⟩,⟨(R Z480 u14 14),Z1215,Z2329,Z3821⟩,⟨(R Z670 u69 69),(R u85 Z1475 85),Z2594,Z4007⟩,⟨Z920,Z1809,Z2863,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4143,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R Z1815 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z179,(R u85 Z1064 85),Z2025,Z3446⟩,⟨(R u78 Z497 78),Z1227,(R u62 (R u42 Z2341 42) 62),Z3866⟩,⟨(R u78 Z706 78),(R u32 Z1501 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4017⟩⟩,⟨⟨Z35,Z959,(R u101 Z1892 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z335,(R u85 Z1104 85),(R Z2060 u100 100),Z3521⟩,⟨Z541,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2412,Z3914⟩,⟨Z764,(R u63 Z1566 63),Z2684,Z4041⟩⟩,⟨⟨Z88,Z995,(R u101 Z1934 101),(R u63 Z3231 63)⟩,⟨Z392,(R u21 Z1143 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3661⟩,⟨Z560,Z1373,Z2467,Z3937⟩,⟨(R u78 Z804 78),(R u37 (R u1 Z1672 1) 37),Z2765,Z4062⟩⟩,⟨⟨Z141,Z1032,(R u101 Z1986 101),Z3326⟩,⟨(R u65 Z437 65),(R u32 Z1191 32),(R (R Z2271 u100 100) u106 106),Z3757⟩,⟨Z613,Z1440,Z2541,Z3983⟩,⟨Z883,Z1765,(R u63 Z2814 63),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4149,(R u1 Z16 1),(R u1 Z16 1)⟩,Z934,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2903⟩,⟨(R Z191 u100 100),(R u85 Z1069 85),(R u36 Z2030 36),Z3488⟩,⟨Z512,(R u57 Z1239 57),(R u78 Z2370 78),Z3899⟩,⟨(R u78 Z716 78),(R u62 (R u32 Z1513 32) 62),Z2639,Z4024⟩⟩,⟨⟨(R u1 Z43 1),Z970,(R u101 Z1898 101),(R u122 Z3090 122)⟩,⟨(R Z349 u69 69),(R u85 Z1108 85),(R u57 Z2076 57),Z3545⟩,⟨Z545,Z1328,Z2421,Z3922⟩,⟨Z769,(R (R Z1601 u96 96) u127 127),(R Z2696 u100 100),Z4045⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z403,(R u85 Z1157 85),Z2205,Z3668⟩,⟨Z567,(R (R Z1390 u89 89) u123 123),Z2475,(R Z3965 u15 15)⟩,⟨Z810,(R u101 (R u65 Z1698 65) 101),(R u62 Z2770 62),Z4086⟩⟩,⟨⟨Z155,Z1038,(R u101 Z1996 101),Z3385⟩,⟨Z462,(R u32 Z1197 32),(R u37 Z2278 37),Z3774⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1446 u96 96),Z2560,Z3991⟩,⟨Z898,(R u36 Z1773 36),Z2829,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2908⟩,⟨(R u78 Z288 78),(R u21 Z1077 21),Z2046,Z3495⟩,⟨Z521,(R u57 Z1251 57),(R u63 Z2385 63),Z3904⟩,⟨(R u78 Z720 78),(R u78 Z1543 78),(R (R Z2644 u113 113) u123 123),Z4028⟩⟩,⟨⟨(R u65 Z63 65),Z980,(R u37 Z1906 37),Z3096⟩,⟨Z371,Z1128,(R u42 Z2135 42),Z3557⟩,⟨Z550,Z1352,Z2435,Z3927⟩,⟨Z773,(R u32 Z1614 32),Z2700,Z4052⟩⟩,⟨⟨(R u65 Z117 65),Z1020,(R u37 Z1960 37),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨(R u1 Z408 1),(R u85 Z1167 85),(R (R Z2219 u105 105) u123 123),Z3691⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1423,Z2482,(R Z3972 u15 15)⟩,⟨(R u78 Z818 78),(R u42 (R u36 Z1726 36) 42),Z2792,Z4090⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1044 21),Z2009,Z3418⟩,⟨(R u42 Z474 42),(R u32 Z1202 32),(R u101 Z2311 101),Z3816⟩,⟨(R u78 Z648 78),(R u21 Z1458 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4001⟩,⟨Z904,Z1785,(R Z2858 u127 127),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z954,(R u37 Z1879 37),(R u57 Z2926 57)⟩,⟨(R Z296 u69 69),(R u21 Z1082 21),Z2053,Z3505⟩,⟨(R Z533 u15 15),Z1294,(R u63 Z2394 63),Z3910⟩,⟨Z757,(R u63 (R u32 Z1557 32) 63),Z2677,Z4034⟩⟩,⟨⟨(R u65 Z68 65),Z985,(R u37 Z1911 37),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z382,(R u21 Z1133 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3644⟩,⟨Z556,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3933⟩,⟨(R u32 Z794 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4058⟩⟩,⟨⟨(R u65 Z128 65),Z1027,(R u37 Z1972 37),Z3321⟩,⟨(R u1 Z420 1),(R u85 Z1171 85),Z2256,Z3752⟩,⟨Z606,Z1430,Z2486,(R Z3976 u15 15)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 Z1732 42),(R Z2803 u126 126),Z4094⟩⟩,⟨⟨Z172,(R u21 Z1057 21),Z2019,Z3427⟩,⟨(R u78 Z486 78),Z1218,(R u42 Z2330 42),Z3823⟩,⟨(R u78 Z702 78),(R u85 Z1481 85),Z2607,Z4008⟩,⟨Z922,Z1810,Z2869,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4144,(R u1 Z7 1),(R u1 Z7 1)⟩,Z928,(R u36 Z1819 36),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z181,(R u85 Z1065 85),Z2026,Z3449⟩,⟨Z499,(R Z1229 u96 96),(R u62 Z2343 62),Z3868⟩,⟨(R u78 Z707 78),(R u62 (R u32 Z1504 32) 62),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4018⟩⟩,⟨⟨(R u1 Z37 1),Z962,(R u101 Z1894 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z343,(R u85 Z1105 85),(R u57 (R u42 Z2067 42) 57),Z3522⟩,⟨Z542,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2413,Z3915⟩,⟨Z765,(R u63 Z1571 63),Z2686,Z4042⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z395,(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3663⟩,⟨Z562,Z1375,Z2469,(R Z3962 u15 15)⟩,⟨(R u78 Z805 78),(R u37 (R u1 Z1677 1) 37),Z2766,Z4083⟩⟩,⟨⟨Z149,Z1033,(R u101 Z1987 101),Z3327⟩,⟨(R u65 Z443 65),(R u32 Z1193 32),(R (R Z2273 u100 100) u106 106),Z3765⟩,⟨Z614,(R Z1441 u96 96),Z2547,Z3984⟩,⟨Z894,(R u36 Z1770 36),(R u63 Z2815 63),Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2904⟩,⟨(R u78 Z284 78),(R u85 Z1073 85),Z2031,Z3489⟩,⟨Z515,(R u57 Z1242 57),(R (R Z2376 u106 106) u126 126),Z3900⟩,⟨(R u78 Z717 78),(R u62 (R u32 Z1515 32) 62),(R (R Z2641 u113 113) u123 123),Z4025⟩⟩,⟨⟨(R u1 Z44 1),Z971,(R u101 Z1901 101),(R u122 Z3091 122)⟩,⟨(R Z352 u69 69),(R u85 Z1110 85),(R u57 Z2080 57),Z3546⟩,⟨Z546,(R u122 Z1332 122),Z2426,Z3923⟩,⟨Z770,(R (R Z1603 u96 96) u127 127),(R Z2697 u100 100),Z4046⟩⟩,⟨⟨(R u1 Z103 1),Z1016,Z1957,Z3307⟩,⟨Z404,(R u85 Z1158 85),Z2214,Z3670⟩,⟨Z570,(R (R Z1391 u89 89) u123 123),Z2476,(R Z3967 u15 15)⟩,⟨Z812,Z1712,(R u62 Z2771 62),Z4087⟩⟩,⟨⟨(R u36 Z156 36),Z1039,(R u101 Z1997 101),Z3412⟩,⟨(R u42 Z463 42),(R u32 Z1199 32),(R u37 Z2281 37),Z3810⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1447,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3997⟩,⟨Z899,(R u36 Z1774 36),Z2838,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u37 Z1874 37),Z2909⟩,⟨(R u78 Z290 78),(R u21 Z1078 21),Z2047,Z3496⟩,⟨Z522,(R u57 Z1254 57),Z2387,Z3905⟩,⟨(R u78 Z721 78),(R (R Z1548 u96 96) u126 126),(R (R Z2646 u113 113) u123 123),Z4029⟩⟩,⟨⟨(R u65 Z64 65),Z982,(R u37 Z1907 37),Z3097⟩,⟨Z372,Z1129,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3559⟩,⟨Z551,Z1355,Z2439,Z3930⟩,⟨Z774,(R u32 Z1620 32),(R u37 (R u21 Z2710 21) 37),Z4055⟩⟩,⟨⟨(R u65 Z118 65),Z1021,(R u37 Z1961 37),Z3317⟩,⟨(R u1 Z414 1),(R u85 Z1168 85),(R (R Z2220 u105 105) u123 123),Z3692⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1424,Z2483,(R Z3973 u15 15)⟩,⟨Z821,(R u42 (R u36 Z1727 36) 42),Z2795,Z4091⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1046 21),Z2011,Z3420⟩,⟨(R u42 Z475 42),Z1205,(R u101 Z2317 101),Z3817⟩,⟨(R u78 Z650 78),(R u21 Z1461 21),(R u122 Z2581 122),Z4002⟩,⟨Z906,Z1791,Z2859,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z955,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1083 21),Z2057,Z3506⟩,⟨(R Z534 u15 15),Z1296,(R u63 Z2399 63),Z3911⟩,⟨Z761,(R u32 Z1558 32),Z2678,Z4036⟩⟩,⟨⟨(R u65 Z69 65),Z989,(R u37 Z1913 37),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z383,(R u21 Z1140 21),Z2170,Z3645⟩,⟨Z557,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3934⟩,⟨(R u32 Z796 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4059⟩⟩,⟨⟨(R u65 Z129 65),Z1028,(R u37 Z1974 37),Z3322⟩,⟨(R u1 Z421 1),Z1182,Z2259,Z3754⟩,⟨Z607,Z1434,Z2487,(R Z3977 u15 15)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,(R Z2804 u126 126),Z4095⟩⟩,⟨⟨Z173,(R u21 (R Z1059 u5 5) 21),Z2020,Z3428⟩,⟨Z488,Z1220,(R u62 Z2332 62),Z3824⟩,⟨(R u78 Z703 78),(R u85 Z1487 85),Z2610,Z4009⟩,⟨Z923,Z1811,Z2875,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4145,(R u1 Z9 1),(R u1 Z9 1)⟩,Z930,(R u36 Z1822 36),Z2889⟩,⟨Z184,(R u85 Z1066 85),(R u36 Z2028 36),Z3470⟩,⟨(R u78 Z502 78),(R Z1230 u96 96),(R u62 (R u42 Z2346 42) 62),Z3895⟩,⟨(R u78 Z714 78),(R u62 Z1507 62),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4020⟩⟩,⟨⟨(R u1 Z38 1),Z967,(R u101 Z1895 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z344,(R u85 Z1106 85),(R u57 (R u42 Z2070 42) 57),Z3524⟩,⟨Z543,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2415,(R Z3919 u15 15)⟩,⟨Z766,Z1591,Z2688,Z4043⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z400,(R Z1154 u151 151),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3665⟩,⟨Z565,(R Z1388 u89 89),Z2472,(R Z3963 u15 15)⟩,⟨(R u78 Z807 78),(R u37 (R u1 Z1678 1) 37),(R u62 Z2767 62),Z4084⟩⟩,⟨⟨(R u36 Z150 36),Z1036,(R u101 Z1988 101),Z3328⟩,⟨(R (R Z455 u89 89) u105 105),Z1195,(R (R Z2275 u100 100) u106 106),Z3769⟩,⟨Z616,(R Z1442 u96 96),Z2548,Z3986⟩,⟨Z896,(R u36 Z1771 36),(R u63 Z2823 63),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2906⟩,⟨Z285,(R u85 (R Z1075 u69 69) 85),Z2035,Z3491⟩,⟨Z516,(R u57 Z1245 57),Z2382,Z3901⟩,⟨(R u78 Z718 78),(R u62 Z1518 62),(R (R Z2642 u113 113) u123 123),Z4026⟩⟩,⟨⟨(R u1 Z45 1),Z972,(R u101 (R Z1904 u69 69) 101),(R u122 Z3092 122)⟩,⟨Z353,(R u85 Z1111 85),(R u42 Z2124 42),Z3550⟩,⟨Z547,(R Z1335 u89 89),(R Z2429 u127 127),Z3924⟩,⟨Z771,(R u32 Z1608 32),(R Z2698 u100 100),Z4047⟩⟩,⟨⟨(R u1 Z104 1),Z1017,Z1958,(R (R (R Z3312 u96 96) u126 126) u127 127)⟩,⟨Z405,(R u85 Z1159 85),(R (R Z2217 u105 105) u123 123),Z3689⟩,⟨Z576,(R (R Z1393 u89 89) u123 123),Z2478,(R Z3968 u15 15)⟩,⟨(R u78 Z814 78),(R u42 (R u36 Z1723 36) 42),Z2776,Z4088⟩⟩,⟨⟨(R u36 Z157 36),Z1040,(R u101 Z1998 101),Z3415⟩,⟨(R u42 Z469 42),(R u32 Z1200 32),(R u37 Z2287 37),Z3811⟩,⟨(R u78 Z645 78),(R u21 Z1449 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3998⟩,⟨Z901,(R u36 Z1775 36),Z2839,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u37 Z1875 37),Z2910⟩,⟨(R u78 Z291 78),(R u21 Z1080 21),Z2051,Z3500⟩,⟨Z528,Z1256,(R u63 Z2388 63),Z3908⟩,⟨(R u78 Z723 78),Z1553,Z2674,Z4030⟩⟩,⟨⟨(R u65 Z65 65),Z983,(R u37 Z1908 37),(R Z3103 u123 123)⟩,⟨Z373,(R u21 Z1130 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3560⟩,⟨Z554,Z1358,Z2444,Z3931⟩,⟨Z775,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4056⟩⟩,⟨⟨(R u65 Z126 65),Z1022,(R u37 Z1969 37),Z3318⟩,⟨(R u1 Z415 1),(R u85 Z1169 85),(R (R Z2222 u105 105) u123 123),Z3694⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1428,Z2484,(R Z3974 u15 15)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1728 36),Z2798,Z4092⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1048 21),(R u36 Z2016 36),Z3424⟩,⟨(R u42 Z479 42),Z1214,(R (R Z2325 u105 105) u125 125),Z3820⟩,⟨(R u78 Z651 78),(R (R Z1470 u61 61) u157 157),(R Z2590 u113 113),Z4004⟩,⟨Z908,Z1808,Z2862,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z956,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨Z331,(R u21 Z1085 21),(R Z2058 u100 100),Z3517⟩,⟨(R Z538 u15 15),Z1305,(R Z2404 u15 15),Z3912⟩,⟨Z762,(R u63 (R u32 Z1560 32) 63),Z2680,Z4037⟩⟩,⟨⟨(R u65 Z70 65),Z990,(R u101 Z1932 101),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z385,(R u21 Z1141 21),Z2188,Z3649⟩,⟨Z558,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3935⟩,⟨(R u32 Z797 32),Z1659,Z2753,Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1029,(R Z1983 u167 167),Z3323⟩,⟨(R Z429 u137 137),(R u32 Z1187 32),Z2268,Z3755⟩,⟨Z611,Z1435,(R u57 Z2490 57),(R Z3978 u15 15)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1760 u100 100) u106 106),Z2806,Z4096⟩⟩,⟨⟨Z175,(R u85 Z1060 85),(R u36 Z2022 36),Z3430⟩,⟨(R u78 Z491 78),Z1221,(R u62 (R u42 Z2335 42) 62),Z3825⟩,⟨(R u78 Z704 78),(R (R Z1496 u89 89) u125 125),Z2613,Z4010⟩,⟨Z924,(R Z1813 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
