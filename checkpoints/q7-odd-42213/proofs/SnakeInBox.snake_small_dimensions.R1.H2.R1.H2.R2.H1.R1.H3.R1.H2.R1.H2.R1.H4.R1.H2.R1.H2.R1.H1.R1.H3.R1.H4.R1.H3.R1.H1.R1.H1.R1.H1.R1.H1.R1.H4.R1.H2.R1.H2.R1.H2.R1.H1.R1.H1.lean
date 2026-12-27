import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2747170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939924496) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 12396644407632502292496) (lf 1144045712696787118)) (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (lf 3557187603) (lf 8255152219) (lf 2089087)) (node (node (lf 1761431) (lf 15436021862) (lf 1761431) (lf 1761431)) (lf 1564859) (lf 140202833862871) (lf 3326245)) (node (lf 55528357437477) (lf 15638143113) (lf 131407277777063) (lf 3424599))) (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 14698586323) (lf 1007667)) (node (node (lf 113811198713999) (lf 15033172035) (lf 113811198713999) (lf 113811198713999)) (lf 99517816152213) (lf 51133398294557) (lf 1153061709118423230)) (node (lf 1286173) (lf 680003) (lf 193520556818524) (lf 3309867)) (node (lf 99517413499013) (lf 1794253) (lf 66527500738601) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 1597603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 117112149942421) (lf 25233924200)) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 104465954128038) (lf 139103322218715) (lf 3350935)) (node (lf 8117414157133615939724) (lf 14295801989) (lf 6913040483) (lf 3350935)) (node (lf 11342766215) (lf 14027432077) (lf 1941613) (lf 3441009))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 3288703017) (lf 119311441748119) (lf 1711436586065690716)) (node (node (lf 117110136348821) (lf 139652339056726) (lf 117110136348821) (lf 117110136348821)) (lf 16845856923) (lf 9298167940976811278492) (lf 3293463)) (node (lf 10805813393) (lf 15503909063) (lf 130307766132933) (lf 3162443)) (node (lf 10920940892388331929608) (lf 6375989263) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 116557896908816) (lf 548883) (lf 548883)) (lf 1433763) (lf 15101206733) (lf 7449944113)) (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 14967087323) (lf 69826438225983)) (node (node (lf 2293782) (lf 1925240) (lf 2293782) (lf 2293782)) (lf 17114325167) (lf 17114603743) (lf 3309863)) (node (lf 29140078338053) (lf 1044953874094915720) (lf 1044962122311188646) (lf 3178845))) (node (node (node (lf 2483134469) (lf 125354795368476) (lf 2483134469) (lf 2483134469)) (lf 12684992653) (lf 14698569875) (lf 1666398938913718322)) (node (node (lf 927837190414786694) (lf 15435874371) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996881045) (lf 53332555767837) (lf 17249059068)) (node (lf 156136825397260) (lf 1728707) (lf 141302345490649) (lf 3227955)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 15638257833) (lf 3539301))) (node (node (node (lf 4764803079) (lf 15033172003) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 990910679573217428) (lf 8389615675)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 104465551376534) (lf 139103053766813) (lf 3547567)) (node (lf 14966595739) (lf 125907840311429) (lf 1876069) (lf 3473729)) (node (lf 15503581351) (lf 15906611405) (lf 8389501005) (lf 3539313))) (node (node (node (lf 2751537159) (lf 11274838056) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 999917878962176150) (lf 208915598770268)) (node (node (lf 954862087519248530) (lf 15772418144) (lf 954862087519248530) (lf 954862087519248530)) (lf 139100906021021) (lf 53332690001999) (lf 3473689)) (node (lf 123156108116112) (lf 118211393151111) (lf 1062977070778040484) (lf 3293515)) (node (lf 101716168335497) (lf 14966972615) (lf 8523735119) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 9664552976) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 1008921229322190992) (lf 7047094321)) (node (node (lf 112710479093893) (lf 15772057652) (lf 112710479093893) (lf 112710479093893)) (lf 12550824083) (lf 14698569883) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 17047576702) (lf 1269787) (lf 1269787)) (lf 21475344432) (lf 140202699579599) (lf 3424553)) (node (lf 88255274378863047984037892) (lf 630851) (lf 7047274597) (lf 3318163))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 186923151433810) (lf 1859795)) (node (node (lf 10035389090457605750796) (lf 1597547) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 846776247694688404) (lf 68725718556749) (lf 3187075)) (node (lf 121506840682651) (lf 46734412128261) (lf 141302345375905) (lf 3391797)) (node (lf 56628003282983) (lf 7315529805) (lf 893035) (lf 3457383))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 1761367) (lf 16980599003)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 4228341811) (lf 139103322218701) (lf 3293449)) (node (lf 14966546583) (lf 56630687948871) (lf 59930162274341) (lf 3178821)) (node (lf 1384489) (lf 1695823) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 123156577386536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318524493969) (lf 123709622509781) (lf 141304224653533)) (node (node (lf 5838659603) (lf 126459138850916) (lf 5838659603) (lf 5838659603)) (lf 139100905906333) (lf 69825364418639) (lf 3326235)) (node (lf 417827) (lf 14027382981) (lf 1892455) (lf 3375445)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 69826438291503) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 7315234829) (lf 5704933395) (lf 1657385142991847472)) (node (node (lf 9731956871) (lf 14227767363) (lf 9731956871) (lf 9731956871)) (lf 20669964338) (lf 53332555817045) (lf 140204578824383)) (node (lf 14698127515) (lf 2621488) (lf 9371954918371161194702) (lf 3162411)) (node (lf 125905692598437) (lf 745539) (lf 7047274537) (lf 3473761))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 121510599237843) (lf 25233924200)) (node (node (lf 7674638256168252850316) (lf 16912449603) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416508055) (lf 105181121531399715726983244) (lf 3260675)) (node (lf 121506572181645) (lf 14295867589) (lf 9445746397716005126304) (lf 3522869)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 1941739) (lf 3342701))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 3288719401) (lf 1540282755446358038) (lf 16846119099)) (node (node (lf 117108525670547) (lf 14362173526) (lf 117108525670547) (lf 117108525670547)) (lf 12685107355) (lf 121510330736797) (lf 3293453)) (node (lf 999903581619568790) (lf 12027736546106338197510) (lf 13134568226422339960868) (lf 3211591)) (node (lf 26940786647049) (lf 6375989319) (lf 130307497500845) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 97318457376912) (lf 123159866687700) (lf 1153060609606910140)) (node (node (lf 14429642899) (lf 138553766936676) (lf 14429642899) (lf 14429642899)) (lf 1564735) (lf 123710025195735) (lf 3522845)) (node (lf 1466531) (lf 14564253833) (lf 13208364209916567371814) (lf 3490133)) (node (lf 385069) (lf 6510223437) (lf 140203773255855) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 92368640737296) (lf 155653) (lf 155653)) (lf 1433773) (lf 15101206735) (lf 7449976937)) (node (node (lf 42333143965709) (lf 13087703092) (lf 42333143965709) (lf 42333143965709)) (lf 3959840787) (lf 6241869851) (lf 69827243663455)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 17114325179) (lf 15101321431) (lf 3211559)) (node (lf 29139809902597) (lf 1044953874766020804) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 12684992677) (lf 14295916691) (lf 811091)) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (lf 103916265447589) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 156132597514252) (lf 811075) (lf 1585320401457348688) (lf 3326251)) (node (lf 125906229502117) (lf 1695939) (lf 8121032745) (lf 3391845))) (node (node (node (lf 1105927) (lf 14227767331) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 121510599237781) (lf 2056315)) (node (node (lf 5570224147) (lf 123159530176596) (lf 5570224147) (lf 5570224147)) (lf 104465954128022) (lf 123709890977949) (lf 3416479)) (node (lf 8117414155484147122316) (lf 15369543813) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 15503532199) (lf 14832738501) (lf 8389501029) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 17046683683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702993) (lf 122610110881991) (lf 208915598884972)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 9224227824150620029082) (lf 1826911) (lf 3375385)) (node (lf 15100813469) (lf 14430036103) (lf 130307766132901) (lf 3195211)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 8523735143) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 14027432081) (lf 7449747505)) (node (node (lf 112709673787525) (lf 125356405981236) (lf 112709673787525) (lf 112709673787525)) (lf 12148170899) (lf 16846135515) (lf 1720444884832075870)) (node (node (lf 18790662152) (lf 16912449643) (lf 18790662152) (lf 18790662152)) (lf 2089151) (lf 140202699612375) (lf 3326247)) (node (lf 55528894341157) (lf 1044953874766020744) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 4630618117) (lf 126454307012636) (lf 4630618117) (lf 4630618117)) (lf 15906349229) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 846777897163571364) (lf 68725987057741) (lf 17249059040)) (node (lf 88521223397525) (lf 1859779) (lf 141302345490593) (lf 3277107)) (node (lf 8412526037914533249156) (lf 1679437) (lf 15638241449) (lf 3359079))) (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 972894631594852500) (lf 8523833435)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 12416622761) (lf 123709890928845) (lf 3383707)) (node (lf 10805764239) (lf 125908377182341) (lf 59930162520101) (lf 3506497)) (node (lf 127005338427527) (lf 14832738445) (lf 8389500973) (lf 3359091))) (node (node (node (lf 1140924421) (lf 13087604776) (lf 1140924421) (lf 1140924421)) (lf 401449) (lf 972895731106496662) (lf 141304224768237)) (node (node (lf 954862087049461892) (lf 15033368672) (lf 954862087049461892) (lf 954862087049461892)) (lf 103915996946589) (lf 69825498701911) (lf 3490073)) (node (lf 1335331) (lf 127007486173319) (lf 1044961022799544484) (lf 3342667)) (node (lf 128105521160359) (lf 16040714439) (lf 8523735087) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 15771762704) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 1728595) (lf 1657385143260479568)) (node (node (lf 112711552966797) (lf 12080578612) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 16846119067) (lf 14093884496544365527102)) (node (node (lf 1270064576834265106) (lf 16912449656) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 2621502) (lf 14967038159) (lf 3457321)) (node (lf 88255274414894044026257412) (lf 647235) (lf 66527500755045) (lf 3375457))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 186922681647172) (lf 1859763)) (node (node (lf 6493974569610265067656) (lf 1925315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846777897163456660) (lf 51132995575837) (lf 3195139)) (node (lf 103914386186389) (lf 55531042021381) (lf 9445746397716005191888) (lf 3424565)) (node (lf 56627600613383) (lf 6241755205) (lf 909419) (lf 3506535))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 52232641470535) (lf 16980598971)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 4228341787) (lf 123709890863261) (lf 3326217)) (node (lf 14966546575) (lf 47834057990151) (lf 13134568226422340206660) (lf 3227973)) (node (lf 26940786663461) (lf 5436465223) (lf 110016824868412175078228012) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 125355600674856) (lf 92918464454791) (lf 92918464454791)) (lf 97318390276241) (lf 14564384981) (lf 141304224653501)) (node (node (lf 5838659591) (lf 15301697636) (lf 5838659591) (lf 5838659591)) (lf 851282596235411612) (lf 12913153249393756520526) (lf 3391773)) (node (lf 811043) (lf 14564253893) (lf 61029808365639) (lf 3391829)) (node (lf 8560118005452542083208) (lf 8781650092566125265038) (lf 140203773452495) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 6107619411) (lf 1657384043480219696)) (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 169328347856932) (lf 68725987057755) (lf 140203773386943)) (node (lf 120409073885339) (lf 1597507) (lf 1843297) (lf 3195179)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 66527500754985) (lf 3490145))) (node (node (node (lf 11074183301) (lf 548899) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 119311307530437) (lf 25233924200)) (node (node (lf 7674638256168252850312) (lf 16913031292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819259543) (lf 105181121531399715726917660) (lf 3293443)) (node (lf 6936696433977169445004) (lf 15369609413) (lf 9445746397715736690848) (lf 3211583)) (node (lf 11745435815) (lf 14027432133) (lf 1958123) (lf 3285391))) (node (node (node (lf 13355835527) (lf 983075) (lf 13355835527) (lf 13355835527)) (lf 3288719377) (lf 1540278906820018198) (lf 9372081034554964132026)) (node (node (lf 117110136283283) (lf 15772336214) (lf 117110136283283) (lf 117110136283283)) (lf 16845873339) (lf 139103053717661) (lf 3326221)) (node (lf 999903581619568782) (lf 14430101703) (lf 128108474425509) (lf 3227975)) (node (lf 57727649128457) (lf 7449731143) (lf 139104127393965) (lf 3473785))) (node (node (node (lf 9731907717) (lf 11275272232) (lf 9731907717) (lf 9731907717)) (lf 97318323159184) (lf 1794139) (lf 1153060609606779068)) (node (node (lf 14429642899) (lf 139653278580836) (lf 14429642899) (lf 14429642899)) (lf 8523341883) (lf 140202833862875) (lf 3178789)) (node (lf 1859747) (lf 14027366537) (lf 13208337187768711561254) (lf 3539285)) (node (lf 483373) (lf 53331750395921) (lf 1144045712696983758) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 98965710602256) (lf 155655) (lf 155655)) (lf 1417379) (lf 14027448465) (lf 7449976913)) (node (node (lf 42333143932933) (lf 116560312827956) (lf 42333143932933) (lf 42333143932933)) (lf 11289668610479358230546) (lf 6376087635) (lf 69827243663423)) (node (node (lf 18790662152) (lf 139653412798566) (lf 18790662152) (lf 18790662152)) (lf 17114325179) (lf 140202833862863) (lf 3227943)) (node (lf 55528894308389) (lf 972891882010476680) (lf 1071984270166999238) (lf 3490135))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 14698602707) (lf 811059)) (node (node (lf 13892706439) (lf 15301640259) (lf 13892706439) (lf 13892706439)) (lf 103916265447573) (lf 53332555767885) (lf 1148555359906676926)) (node (lf 156136825397274) (lf 1614019) (lf 193520556818512) (lf 3522863)) (node (lf 125906229436549) (lf 1794255) (lf 15638257893) (lf 3424613))) (node (node (node (lf 1543577607) (lf 14228414548) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 121510330671253) (lf 8523849851)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 101167016493206) (lf 139103053766869) (lf 3449251)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 15504023779) (lf 3408193)) (node (lf 127004935774343) (lf 15906480325) (lf 7315693645) (lf 3482023))) (node (node (node (lf 1122313) (lf 17046986878) (lf 1122313) (lf 1122313)) (lf 401453) (lf 122609976533143) (lf 208915598884956)) (node (node (lf 810733704834072708) (lf 126458870415456) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916399665309) (lf 53332690034775) (lf 3408153)) (node (lf 15100813457) (lf 15503777927) (lf 130307497435301) (lf 3244363)) (node (lf 101716168335525) (lf 14966989007) (lf 7449927759) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 123709085556881) (lf 7315726385)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 1532083) (lf 16846151899) (lf 1720444884832075838)) (node (node (lf 18790662152) (lf 16913358972) (lf 18790662152) (lf 18790662152)) (lf 17114325167) (lf 14967070935) (lf 3375401)) (node (lf 55528894275589) (lf 1044953874766004360) (lf 1071983720075411622) (lf 3342685))) (node (node (node (lf 4630814725) (lf 15771861020) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 1744981) (lf 2056403)) (node (node (lf 26939175837705) (lf 876611) (lf 26939175837705) (lf 26939175837705)) (lf 846777897163571348) (lf 53332555702301) (lf 17249042656)) (node (lf 88521223397517) (lf 1613893) (lf 141302345474209) (lf 3309875)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 128108541542568) (lf 3408231))) (node (node (node (lf 4764917767) (lf 15301640227) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 990909030104334484) (lf 8523833403)) (node (node (lf 12013723795) (lf 14228062292) (lf 12013723795) (lf 12013723795)) (lf 12416614568) (lf 139103322218709) (lf 3178761)) (node (lf 12819112087) (lf 8412670172895966150788) (lf 55531981545509) (lf 3522881)) (node (lf 15503515783) (lf 15906480269) (lf 7315497005) (lf 3391859))) (node (node (node (lf 2751537157) (lf 116559507521576) (lf 2751537157) (lf 2751537157)) (lf 3288670225) (lf 999917878962077846) (lf 141304224768221)) (node (node (lf 954862087519248516) (lf 138553498501216) (lf 954862087519248516) (lf 954862087519248516)) (lf 139100905971885) (lf 69825498701903) (lf 3522841)) (node (lf 303139) (lf 127008023044231) (lf 1062975421309026468) (lf 3211601)) (node (lf 6789194545579406164104) (lf 13893165199) (lf 7449731119) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 9664659472) (lf 1204359) (lf 1204359)) (lf 3020201997) (lf 5839167571) (lf 1657385143260479536)) (node (node (lf 918820095555379332) (lf 138550545711156) (lf 918820095555379332) (lf 918820095555379332)) (lf 169328347856932) (lf 9224371956933029675162) (lf 141304358887647)) (node (node (lf 10537361555) (lf 17046683768) (lf 10537361555) (lf 10537361555)) (lf 21475344432) (lf 17114587351) (lf 3506473)) (node (lf 99517413531813) (lf 745551) (lf 57731273498665) (lf 3408225))) (node (node (node (lf 10000375941) (lf 11275624488) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 1531274456545771588) (lf 1728691)) (node (node (lf 7674566190327676371080) (lf 983107) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819308711) (lf 68725718556701) (lf 3227907)) (node (lf 88521223348365) (lf 11953868503918561476612) (lf 8302034753247350751392) (lf 3473717)) (node (lf 10846892702916925472774) (lf 7315497029) (lf 876643) (lf 3539303))) (node (node (node (lf 13355786375) (lf 1925155) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 52232641372183) (lf 17114816731)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254906427) (lf 139103322218653) (lf 3178765)) (node (lf 855771900466610318) (lf 56630687883271) (lf 13134568226422340206628) (lf 3293509)) (node (lf 22542605918217) (lf 6376005711) (lf 139104127590605) (lf 3408249))) (node (node (node (lf 9731907719) (lf 126455112319016) (lf 9731907719) (lf 9731907719)) (lf 97318457409704) (lf 15101272279) (lf 139104127525053)) (node (node (lf 1252047976952643590) (lf 15772450916) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1135011022429913260) (lf 12913288357932669026382) (lf 3440925)) (node (lf 1351843) (lf 14564335815) (lf 56631493189671) (lf 3424597)) (node (lf 8560118009301034123400) (lf 1712209) (lf 140203773452463) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 5839151123) (lf 1007715)) (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (lf 20669964324) (lf 53332555816989) (lf 1153061709118554334)) (node (lf 12550627475) (lf 565315) (lf 53332690051153) (lf 3244331)) (node (lf 125906229469349) (lf 1695949) (lf 8121032805) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1597475) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 119311307530389) (lf 3080313)) (node (node (lf 7674638256168252833928) (lf 17046683715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12013854871) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 8117288054694580748428) (lf 13758931077) (lf 9445746396616225063072) (lf 3277119)) (node (lf 96218610196615) (lf 14832771277) (lf 1925347) (lf 3375473))) (node (node (node (lf 11208417415) (lf 1335416) (lf 11208417415) (lf 11208417415)) (lf 401455) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 99516339626117) (lf 14362280022) (lf 99516339626117) (lf 99516339626117)) (lf 16845889723) (lf 139103053652125) (lf 3457297)) (node (lf 999903581619536014) (lf 15503843527) (lf 130307497681093) (lf 3293511)) (node (lf 10920940892388331929636) (lf 5302181903) (lf 1067481769849749676) (lf 3506553))) (node (node (node (lf 11342520453) (lf 138549740404776) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 6376104027) (lf 1139548160517701820)) (node (node (lf 1237127) (lf 15435915366) (lf 1237127) (lf 1237127)) (lf 8523341871) (lf 15101321435) (lf 3227941)) (node (lf 1351717) (lf 15637979273) (lf 13208364209916567142438) (lf 3359063)) (node (lf 876591) (lf 5436448785) (lf 1144045712696983726) (lf 3506559))))) (node (node (node (node (node (lf 548871) (lf 13087408144) (lf 548871) (lf 548871)) (lf 1532077) (lf 123709085573265) (lf 7449976881)) (node (node (lf 9887797121270329483268) (lf 117659824472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482931) (lf 8255168603) (lf 69827243532351)) (node (node (lf 18790662152) (lf 983147) (lf 18790662152) (lf 18790662152)) (lf 1564847) (lf 15101321423) (lf 3260711)) (node (lf 55528088969221) (lf 1044949476048404616) (lf 1071984270166999206) (lf 3539287))) (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 14430134419) (lf 679987)) (node (node (lf 13892968591) (lf 15302418532) (lf 13892968591) (lf 13892968591)) (lf 101716973625493) (lf 68725987057749) (lf 141304359002337)) (node (lf 1279072873654468620) (lf 1630403) (lf 193520556802128) (lf 3195187)) (node (lf 6641602578041397330052) (lf 1794243) (lf 128108608659625) (lf 3457381))) (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 990910679573217476) (lf 8389615707)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 104465954029718) (lf 121510733455517) (lf 3514795)) (node (lf 10805797015) (lf 117111747289221) (lf 8634112179769926238370) (lf 3440961)) (node (lf 11745419399) (lf 13758931085) (lf 7315693613) (lf 3506545))) (node (node (node (lf 1140924423) (lf 98967321215016) (lf 1140924423) (lf 1140924423)) (lf 3288702993) (lf 999917878962176198) (lf 1711436586065690716)) (node (node (lf 954848892909928580) (lf 15033262176) (lf 954848892909928580) (lf 954848892909928580)) (lf 139100906021045) (lf 69825498701915) (lf 3424537)) (node (lf 123705863938193) (lf 127008023109831) (lf 1062977070778040516) (lf 3260747)) (node (lf 101716705222823) (lf 16040730831) (lf 7449927727) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 15101206673) (lf 7315529777)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 1466515) (lf 14967070875) (lf 1720444884831944766)) (node (node (lf 2293768) (lf 17046683755) (lf 2293768) (lf 2293768)) (lf 21475344432) (lf 17114587355) (lf 3408169)) (node (lf 88253503491431971867082756) (lf 647245) (lf 1908841) (lf 3211615))) (node (node (node (lf 10000343173) (lf 10469965852) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 1531274456545771588) (lf 2056371)) (node (node (lf 44533509398537) (lf 1925187) (lf 44533509398537) (lf 44533509398537)) (lf 828761849185206420) (lf 68725987057693) (lf 3162371)) (node (lf 103914654638235) (lf 55531042086981) (lf 141302345441441) (lf 3375413)) (node (lf 1368103) (lf 6241787981) (lf 1925227) (lf 3424615))) (node (node (node (lf 4765048839) (lf 15302156388) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 990910679573102740) (lf 17114833147)) (node (node (lf 14161207443) (lf 138552693194836) (lf 14161207443) (lf 14161207443)) (lf 1531963) (lf 123709890928797) (lf 3211529)) (node (lf 14966595735) (lf 1630279) (lf 57731139018789) (lf 3547567)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 68726792429645) (lf 3424627))) (node (node (node (lf 2751602697) (lf 117659019165736) (lf 2751602697) (lf 2751602697)) (lf 401425) (lf 999917328870719638) (lf 141304224768189)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 139100905971869) (lf 69825364451415) (lf 3244315)) (node (lf 319523) (lf 8486466157489704943750) (lf 1062977070777794724) (lf 3293521)) (node (lf 8560118009301034123428) (lf 16040845519) (lf 69826438291535) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 139647641436176) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 6107603027) (lf 1657385143260282928)) (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328347856932) (lf 1810525) (lf 141304358887615)) (node (node (lf 12550643867) (lf 139654889193596) (lf 12550643867) (lf 12550643867)) (lf 21475344432) (lf 17114587343) (lf 3522857)) (node (lf 95119098552453) (lf 876623) (lf 8121032807) (lf 3440993))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 186923151433796) (lf 137454121795762)) (node (node (lf 7674638247921714299016) (lf 1597560) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819308695) (lf 68725718491165) (lf 3252619)) (node (lf 103914654638229) (lf 11953940561512599404548) (lf 9445746397716005191840) (lf 3506485)) (node (lf 10847144904496058220550) (lf 5167947789) (lf 1007723) (lf 3309933))) (node (node (node (lf 10134610055) (lf 1335403) (lf 10134610055) (lf 10134610055)) (lf 3288719401) (lf 1540282755446358086) (lf 17114816699)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 12819341499) (lf 139103053717709) (lf 3244301)) (node (lf 999887088542466190) (lf 12027664488512300269574) (lf 13134550210374361710628) (lf 3342661)) (node (lf 26940786663433) (lf 7449747535) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 11342520455) (lf 11275165736) (lf 11342520455) (lf 11342520455)) (lf 97318457409680) (lf 15101272277) (lf 1153060609606910172)) (node (node (lf 1237139) (lf 15301804132) (lf 1237139) (lf 1237139)) (lf 1135011022429847708) (lf 12913288357382577635406) (lf 3490077)) (node (lf 1368227) (lf 15638143175) (lf 13208364209916567371846) (lf 3473749)) (node (lf 8560118009301034107016) (lf 6510223439) (lf 131407143362735) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686285) (lf 14430150867) (lf 1007699)) (node (node (lf 13892722831) (lf 14362894422) (lf 13892722831) (lf 13892722831)) (lf 101716973740197) (lf 68725718605909) (lf 1153061709118554302)) (node (lf 981886983818403986) (lf 581699) (lf 1585320401457348688) (lf 3260715)) (node (lf 125905424130181) (lf 1679555) (lf 7047258153) (lf 3539297))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122137102) (lf 121510330785941) (lf 25233924200)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 12819161239) (lf 123709890978005) (lf 3326211)) (node (lf 8117414157133615939732) (lf 15369674949) (lf 1859683) (lf 3326271)) (node (lf 127005338443943) (lf 15906513101) (lf 2056427) (lf 3408241))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 119311441748167) (lf 68727732019293)) (node (node (lf 117108525670533) (lf 138552827412566) (lf 117108525670533) (lf 117108525670533)) (lf 12550824091) (lf 8265136760400524181660) (lf 3277079)) (node (lf 999903581216882830) (lf 13893165191) (lf 130307497681061) (lf 3342663)) (node (lf 10920940888539839889416) (lf 7449862223) (lf 1135037413930401964) (lf 3539321))) (node (node (node (lf 11342585993) (lf 139649252048936) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 6241869907) (lf 1153060608667254972)) (node (node (lf 14429642887) (lf 15772467302) (lf 14429642887) (lf 14429642887)) (lf 1432213954964701230) (lf 123710025162959) (lf 3309861)) (node (lf 29140078370853) (lf 15638143185) (lf 13208364209366475784230) (lf 3408215)) (node (lf 876603) (lf 6510223377) (lf 1076488969238724782) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24661a884e908ad 0x1b9c48dc7d90f2d 0x68417582b2923b 0xa1c161491f81ba) (w 0x248e322868e9243 0x1a3a492c41508b1 0x16a41c349278c3e 0x24ae3f487a29253)) (q (w 0x1df422e492d8f7e 0x119a497c6e30d96 0x1fd43be49318a22 0x24d63f487e69267) (w 0x148433089378f2a 0x24ee2e784ab1273 0x1a3249ec6330b0d 0x26c05b493f8bc6))) (q (q (w 0x1a724a0c3a9012e 0x13f41d449438c5a 0x189c22c49458a0e 0x25263168448928f) (w 0x193c33b494b8cee 0x253e20a8430929b 0x1f944a8c7f50fe5 0x13fc1ad846c92a7)) (q (w 0x255e1a0844a92ab 0x256e316895981c6 0x184c33089350f7d 0x257e313829892bb) (w 0x2586147828d023d 0x15da383c7bb0e0d 0x1fa437949638a82 0x1f4a4b2c7950de7)))) (q (q (q (w 0x18f44b3c7f30fea 0x1df43fa877092d3 0x1ccc3ec86f492d7 0x1d1214ac2950252) (w 0x1f8c3b1496d8fd2 0x25c6327867a92df 0x1fcc4b9c7f50f25 0x10ca4bbc52512eb)) (q (w 0x25e620a845712d6 0x1f2e36587cb0c51 0x18624bdc7d90e65 0x1f143c1497d8b2e) (w 0xc2c163497f8f62 0x260e18582c29303 0x1e544c2c7e90ee5 0x26262d58566930f))) (q (q (w 0x262e36287d70c79 0x16224b9c9730ef9 0x263e1b0898d8386 0x1e6a4c8c3610b11) (w 0x26563a589938f3a 0x25b439849978a4a 0x266e1b0846a9333 0x1bd44cec7d90ee9)) (q (w 0x1a2a37ac129086a 0xce4223499f8c3e 0x268e14389829343 0x1d0a4d2c36308d9) (w 0x1a9c4b849a78fea 0x26a619c844e92e3 0x125c4d5c5c10cf9 0x9fc34582fe935b))))) (q (q (q (q (w 0x1fd43de49af8c42 0x1b824d9c7ab1363 0x1b1c37b46bd8d7a 0x18f436387dc8dc3) (w 0x1e4c29246f78f36 0x1c843c88768936b 0xb124dbc2010736 0xa2c15649b98382)) (q (w 0xd8c00f49bb81b6 0x26fe0ca82b2937b 0x1c8e10086c10e45 0x270639887e90fa9) (w 0x107c22449c38c7a 0x271e3128556938b 0x8324e4c2ef0cf5 0xbe418b49cb8ca6))) (q (q (w 0x273e26d8448939b 0x1cc24e8c21b0419 0x22dc00f49d38fd2 0x1e7439b48b790ba) (w 0xa6c4ebc77913ab 0x1dda4edc43313b3 0x10cc4eec7a70f8a 0x261c29349df8aae)) (q (w 0x278e1b1846a93c3 0xab24f2c1c30b15 0x6ec16349e785de 0xc0e181820c93d3) (w 0xc5c4d3c9a70fe5 0x27b64cc831893d7 0x26f24f7c79d0ef1 0x18d423549bd864e)))) (q (q (q (w 0x5d40bb81f293e3 0x27d62e0867e93e7 0x1d1c4fbc7d90fad 0xc5c4fdc63b13f3) (w 0x27fe4c287d493fb 0x280e31e8a018866 0x140c2364a05882a 0x28263fa87aa940f)) (q (w 0xb12505c64b0d1d 0x194424a4a0d8c6a 0x1cdc3708122941f 0x189c2194a11853a) (w 0x1c8639082009427 0x1fca50ac4cd12e1 0x7140fa47f39362 0x27fc31c49b18b52))) (q (q (w 0x2866185815c942f 0x116250dc9a7127d 0x12bc0944a1d924e 0x5dc0bc82c4943f) (w 0x279e14389e69443 0x1faa4bdc97b0fd5 0x25ec3324a238fb2 0x9ac4f6829c92f7)) (q (w 0x170c3344a25830a 0x28a62578664944f 0x198a515c26b0631 0x25b43f34a2d92a6) (w 0x1c3e3f4870e92db 0x5541f4848f0a31 0xcfc2b5448f82ba 0x1e063ec8780945f)))))) (q (q (q (q (q (w 0x1a72518c4570ff2 0x1f4435a4a338c9e 0x28de005871d146b 0x159c2b582270bbd) (w 0x88411381f69473 0xbb41064a3b8bbe 0x28fe3ec8710947b 0xb9c51e4a418f82)) (q (w 0x2c51a8764947b 0x264c2924a358736 0x29163e887649487 0xaba523c61d0aa9) (w 0x13ac22b4a49850e 0x46426484949497 0x293e2ea8566949b 0xa4614886530c6d))) (q (q (w 0x832528c08f0169 0x155a529c2e905e2 0x1b0435f4a55830a 0x1b0614580d48d7f) (w 0x1e8c21786230aa5 0x8323d1c6c30ee6 0xabc15683010446 0x18da52bc2871242)) (q (w 0xcb42b34a59851a 0x1e542904a5b885e 0x1e163ce878494bb 0x1a3a52fc0d713cd) (w 0x6140ee4a618c86 0x2996146820c94c7 0x14824f3c0dd13cd 0x1b2e3be86cb0f26)))) (q (q (q (w 0x1914330477d88ae 0x29a6328863694cf 0x149a535c4a90861 0x261c2904937926e) (w 0x29763618a5c94db 0x266614c89990625 0x29763328a5d0fcd 0x832537c26b062d)) (q (w 0x25b43314a718cae 0x198a53ac31914e7 0x1b243764a778b96 0x9ac2e18a748ddb) (w 0x29ee077810c94f3 0x198253ec3ff0a49 0x26743f54a7f8b86 0x199430f84309503))) (q (q (w 0x1b1c3f587791507 0x1b1e39987370d8a 0x1ad635b86b50015 0x189c36287750861) (w 0x1b1c33282990fd6 0x1b164b58a4a8d6f 0x10c2387c70f0ee5 0x562399c29b0c4e)) (q (w 0x1bc0864775822e 0x2a1607781088ef3 0xc5a543c3b50cc1 0x29941614a8984aa) (w 0xaaa532c1770392 0x246c3884a8b850e 0x246e16e86368e23 0x83238bc6c90e2d))))) (q (q (q (q (w 0x1b2439c4a8d837e 0x28de51b82008d93 0x2a2a547c5c10cc1 0xcb42b54a918346) (w 0x1b1c14c4a9382fa 0x2a5635b86210d8f 0x129c54a4a9790ce 0x1c7638e82009533)) (q (w 0x198454dca810861 0x10c430f8660953b 0x2a8630e8552953f 0x8323b2c7650735) (w 0x19a2172c2eb05ca 0x187c3324aa392da 0x1dcc3f3842f154b 0x1f143e14aa78d86))) (q (q (w 0x186c3ccc7990f87 0x46424a4aa98a4e 0x2ab632a850f1557 0x1940874aaf884a) (w 0xa4621382909563 0x2ace39887e90dc9 0x2f255aca130535 0x88c1564ab782c2)) (q (w 0x2aee08b82e29573 0x1a3a55ec5d70ad1 0x26143724abf8c42 0x1ac4357800a9583) (w 0x1ac608a81588d5f 0x1dcc36187450631 0x1c4e3e287128ee7 0x12a42904ac38dd2)))) (q (q (q (w 0x2b1e077845c958b 0x138c564c30b0d49 0x29c62df8a709597 0x10c4560cac10211) (w 0x5b40b8829a959b 0x2b4617c8312959f 0x1b9a569c1190751 0x2b563a386e78fb2)) (q (w 0x2b6618b8ad78212 0x2b6e08c828d05c5 0x1a7a53dc06514f5 0x29b45354add8c9e) (w 0x257c5354a6d8952 0x2b86032810c95bf 0x2b8e36187310531 0x432572c34b0ad5))) (q (q (w 0x1992573c31915aa 0x1f9c574c2990c42 0xc4a361c6c30e62 0x275414c47318e8a) (w 0x14923f3c1090dd6 0xb0a4eac45d12e6 0x13ac43f4aeb84fa 0xa3c31b4aed90de)) (q (w 0x45406a4aef8846 0x108c1478af181b2 0x1fbc39b8ae895e7 0x1fd63fa870c95eb) (w 0x105425489e114d5 0x2bde20f846893c3 0xb7e17082df0c6d 0xb861cd896f0f1d))))))) (q (q (q (q (q (q (w 0xb6417a44f789ee 0x2a612580a885eb 0x1e6c3ce874b0631 0x1fcc30a479b8a4e) (w 0x25be2f582590d16 0x5740ac83ed15a5 0x14d2569c327128a 0x1dcc2194af98a06)) (q (w 0x15ac1e2856895f7 0x2b5e56b831895fb 0x107c2254aff84d6 0x1b1e25a86c69603) (w 0x155235bc4b50d6d 0x2c1614d8b038c4a 0x1d3c3ec87390f4a 0x1a4a39cc7f10fd6))) (q (q (w 0x15da349c5770c3a 0x2c2622d8b078c46 0x2ea585c4b5129d 0x178c3454b0d813a) (w 0x2c4625a8430961f 0x2c4e34587f30c31 0x162258ac7d90ff1 0x288c3d24b178a8a)) (q (w 0x109427c84669633 0x2c76213846a9637 0x25ac2184b1f81f6 0x1424350496b924a) (w 0x2c8e37681069643 0x191425a8a9b0cc9 0x15f44bf845a9537 0x2c9e06e88b6964b)))) (q (q (q (w 0x2ca602f80610589 0x26da595c3eb0c01 0x161a596c5ef0be2 0x1f643e04b2f8a8a) (w 0x2cc63d786150f83 0x28341618249039d 0x2cc42bc4b338c6a 0x2cd649686149663)) (q (w 0x14f259bc61d0aed 0x2a043334b398812 0x199e19785cf086a 0x154a3d2c7d90f49) (w 0x2c543d749dd93ba 0x2c4e3228b12962b 0x251644188911289 0x1ec2154c2a90ad9))) (q (q (w 0x130c29b47b18f8a 0x1fd43d54b3b89f2 0x1fd62e186628f57 0x2cf62f0834f0b19) (w 0x94a3d3c7c50f4d 0x7241604253813a 0x288e51187d6967f 0x2d0e31c8b418cca)) (q (w 0x24cc3e94b458c8a 0x2d264b38638968f 0x2d2e31c8b4708b1 0x2d244914b4d882a) (w 0x2d462388af6969f 0x27fe31c89ff0861 0x27425a9c2250179 0x1542c449d18486))))) (q (q (q (q (w 0x2d5e31982aa96ab 0x2a5acc3cd012d 0x140423646bf8d7e 0x2d7604e815c96b7) (w 0xc0a5afc0990175 0x69415743038612 0x1a7c12682c096c3 0xb125b1c64f0612)) (q (w 0x2d9614389210492 0x2d9e18a89a70d21 0x2da63298b650419 0x2c425b5c5410af1) (w 0x2db620a8a17942e 0xaba5b7c3650715 0x1f043eb4ab99572 0x1f5e28084688f83))) (q (q (w 0x2dc60d782f9058d 0x1a925b9c5e30c29 0x2dde17c8b758bc2 0xb023a6c74f0e99) (w 0xc0c4904b7985f2 0x2df62a0857a96f7 0x9d25bfc6430cf9 0x2d9452b4b818436)) (q (w 0x2e0e322866494af 0x28f25c2c09f07e5 0x2a6a5b1c28716c6 0x2c543484b87882a) (w 0x1ebe3ec87ae9713 0x24025c5c4cd0891 0x10544b54b8d8b32 0x28b6516892292d7)))) (q (q (q (w 0xc5a5c7c6450d19 0x1d4a5c8c63d13f2 0x291619b839b148a 0x19dc5c9c62b0ad9) (w 0x83418286a0972b 0x272c33d4b9794e2 0x2a602c80a89733 0x17ea32dc5bf0cb5)) (q (w 0xc9c1b745fb8b76 0x17fe2dd85fe86df 0x151a2fec5bb0bf9 0xca421545478656) (w 0xd36192834c8857 0x73a4aac47512a9 0x16ec30041cf82ee 0x17762dc85dc8c03))) (q (q (w 0x6a22efc5b90bbd 0x5d40d341a982ea 0x6ae0ba81aa834f 0x27420d6c1750359) (w 0x16ec59549d182ea 0x174e2d885d29657 0x6d20dbc16f036d 0x5bc0dc41b582de)) (q (w 0xa160b882848373 0xd5a19bc31d066d 0xc7c1ac4357863e 0x63e0b6818e86b3) (w 0x150a19ac31d0669 0x5b40c845438b6a 0x64e0b681928323 0x28ea4d8c0771361)))))) (q (q (q (q (q (w 0x58c5694a3b8b72 0x199e258866695a7 0x2502596c5b31659 0x1aec00549418032) (w 0x1ace359800a8d77 0x802005c6b90015 0x1c6c10046b98e32 0x80638f82008e33)) (q (w 0xa1211fc725047d 0x1cac142471b8e52 0x1c9639382848e3f 0xe6a142c72d0509) (w 0x1d8c1cd47278ec2 0x1cae3b3839a8e53 0xe6a396c7690735 0x1e842a1439b8ed6))) (q (q (w 0x1d863e686288a87 0x1d82314c7cf0c51 0x1f1436e47618fd2 0x18a63ec86288dbb) (w 0x1be2375c79d0dd5 0x1d3c11f46f98e9e 0x1ae63f086b8847f 0x1aca393c7e10e4d)) (q (w 0x1f8c38c46b38fc6 0x1c963f187248e33 0x1bf2394c7e30e51 0x1f4438246fd8fa2) (w 0x1d3e3e887528e0b 0x1c6a3a9c7d10eb5 0x1f442a1471b8fa2 0x2e3dd800a8a87)))) (q (q (q (w 0x1caa100c7bb0401 0x1e44368472b8f76 0x1b663c886d88da3 0x1d723aac7910ea9) (w 0x1e443b7475b8f22 0x1aee3c886ba8ebb 0x1cfa396c7910e59 0x1d04380473f8e82)) (q (w 0x1bc63a086f08e03 0x1b4a385c7410e15 0x1d0436d46d38e82 0x1d06459801e8db7) (w 0x7a1d1c3a3003d 0xc9400f43298652 0x1d8e41e801e864b 0x7a3b3c8b1003d))) (q (q (w 0xc9c00f431b8636 0xcae195801e864f 0x7a1cfc39f003d 0x21ac00f43a7874e) (w 0x1dae453801e8ed3 0x7a3b7c89b003d 0x22fc00f47919176 0x1e8644f801e8f3b)) (q (w 0x7a3ddc8ab003d 0x220c00f47c59146 0x1f3e403801e8f9b 0xea200fc823003d) (w 0x21041d4401d803a 0x4e00983a88fa3 0x1f4200cc0190751 0x21643a043a990b2))))) (q (q (q (q (w 0x151e0bd85468e83 0x1d9a3b1c16b0ec5 0x20fc18d476790ae 0xcae0bd832a8637) (w 0x1da22a1c1730a85 0x213c3b54769906a 0x1dbe422876e8ed7 0x1e723c8c8610f21)) (q (w 0x211c3d0479d90ca 0x1eee42987ba8f43 0x1f323e2c84b0f89 0x20043e747cd9072) (w 0x7e40d801e8f9f 0x25023e8ca65058d 0x189414d47d9801a 0x1f8e0c28b048fc3))) (q (q (w 0xc623f4c5c10ad9 0x271c14b480193f6 0xd041944807830a 0x1334224844f0846) (w 0xa0413f8a369037 0x274c49588069047 0x6400e88b6900f 0x155241ec9090026)) (q (w 0xc6430e87451256 0x167c0c285c314f2 0x216636187449083 0x19ea435c4b50632) (w 0x226e2ee88838456 0x112422783c50c5a 0x9da44fc4cd1296 0xbdc15642778486)))) (q (q (q (w 0x228e31786571572 0x229e31d89c10531 0x22ae31d89f90625 0x27f2458c5e31119) (w 0x66c15748b384de 0x222a45fc2871177 0x167447d49418b3a 0x271e2ce88f89297)) (q (w 0x19da4fec59d1189 0x27e431e489b9136 0x18e43e0861a93f3 0x29960e18586946f) (w 0xffc0f18a410c35 0x1552520c26d00de 0x148253cc7350f4e 0x9ac4204b05892e))) (q (q (w 0x2e6e01d82aa9083 0x28d25cec7510669 0x2aa25cfc419082e 0xc625d0c5c507f2) (w 0x2e8e08786e70e8e 0x2e7a5d2c2270bb9 0x284c14c4ba780d2 0x272a509c9d3130a)) (q (w 0x272e33f867b0442 0x18525d4c64f0d41 0x2eb62e08bab8bc2 0x2ebe0be81af03b9) (w 0xe6a505c4e71415 0x184a5d8c3f707f2 0x1b7c07a4bb38b8a 0x26b430d46df8016)))))))) (q (q (q (q (q (q (q (w 0x1d3451549ad8a4e 0x19045dbc7df176b 0x2eee46689fd1773 0x14925dec2891575) (w 0x18525dfc6190d12 0x7725e0c5b10b66 0xb8a5e1c16f02da 0x83408a828b0ca2)) (q (w 0x27c04e88b7107a 0x224047808d0132 0x242442e80bd0176 0x14342128a4c978b) (w 0x1bb43e44a4d8ca2 0x35607c80d4978f 0x35c08a828b084e 0x1ec03a88b69793))) (q (q (w 0x2f165e483f5178a 0x2efa5e5c7c90c29 0x43a5dfc79f0f92 0x1b45d34bcd8dda) (w 0x12a40878bcf8862 0x1cb43db85d297a3 0x1294276839a8f6f 0x2f4e5d885270a4a)) (q (w 0x2f5632087130fb5 0x23da3e0c7c10c81 0x14825ebc5a30b3e 0x2f6e24c8bd989ce) (w 0x149c30d849713e9 0x2f7e3a6831897bb 0x10c25f0cbd71001 0x2f964e58be3892e)))) (q (q (q (w 0x19ea5f3c5c70c29 0x125c5cc4be98ca6 0x1a2448085210392 0x2f2c484885d0bc6) (w 0x2f4c391820f0b8e 0x241c42d879f17b6 0x4041648bdf116a 0x237417c82fb05fa)) (q (w 0x945d34b99850e 0x9040ee81e117ca 0x5841648bc5035e 0x241c42d885d0202) (w 0xfdc14388b51212 0x2e9e1ff881507f2 0x29865828a610cf5 0x88441e809f0171))) (q (q (w 0x58433d867909ba 0xd844804b05811a 0x18b4321846f127e 0xc04183820d160a) (w 0x138c0808a4d174e 0x20545e8882f14c2 0xfd41ff83f707f2 0x28fc3e1899317ba)) (q (w 0x1d2c4a889850dce 0x1d0c3a287470e92 0x1aac48a8b99062e 0x241c42d885d0a36) (w 0x298646e88b51212 0x2e0404c8b270561 0x5845e48bc502ba 0x2e8a582c3ff102a))))) (q (q (q (q (w 0x2c12593c4a9179e 0x40435282c9049a 0x2c1632782870a2a 0xfdc1fc8b27105e) (w 0x22d4483885b03a2 0x2e0617c8a6111ba 0x58445b809902b9 0xac441780dd01ae)) (q (w 0x149c0be88150952 0x2f344c981dd00de 0x18643e487c70e2e 0x1a9416485e1035e) (w 0xa1c46e85150202 0x2e662528ba08f8f 0x193c17c8b810f8d 0xc2c58247c794c2))) (q (q (w 0x26b41fb8b27105e 0x1d243a587c31326 0x216c0e887c7062e 0x193c46e88b5120e) (w 0x23dc3b98b9914c2 0x1dce5eb8bbb17c2 0x11223e3c49d17b1 0x2c160708a6188e6)) (q (w 0x11a2593c4e30d1d 0x14542398b818202 0x38c18d4ba1883e 0xd7c1c24ba781b6) (w 0x136c07084489777 0x2f2e1ad8930978b 0x26f25e7c4d71341 0x112423380c701c6)))) (q (q (q (w 0x20f4262850b092a 0x21742398bcb179e 0x11225e9c64f083e 0xcac24b8bd981c6) (w 0x11ac27181030a42 0x151c1b08b1f08ce 0x20f25eec41f1212 0x11a45f2c5130a1a)) (q (w 0x107c2398bcf0202 0x2f843b988dd17d7 0x2fb62f185768ee7 0xd844808bef8a82) (w 0xfdc2934bf1869e 0x2e642548bd117e7 0x40c4ad88b69733 0x2f7458f846b0c6e))) (q (q (w 0x2f4c48a8bf1050e 0x2e64466841f08e6 0x22d4483885b17ae 0x2614373899311ee) (w 0x1d143a3874b1412 0x237441783190e86 0x1dce3b982ef17c2 0x1e724adc0890179)) (q (w 0x2e6648880130032 0x2f46044807b0179 0x2f25afc07516bd 0x22403d8013080a) (w 0x26404680b297a7 0x2f861fc852697bb 0x2fd62d885b30c25 0x5b40b985551099)))))) (q (q (q (q (q (w 0x2136081879c82db 0x1dca5fbc0ff1349 0x170c2a9477384d6 0xc7419188a51172) (w 0x2fee253852697f3 0x16c42db86631215 0x2ffe32287f497fb 0x2ee2600c935144d)) (q (w 0x16dc3304c0397ae 0x301e3078526980b 0x19924f1c0ff13c5 0x2d7c45b4c098c92) (w 0x289c4894c0b97a2 0x1a243518914981b 0x138c356831705f2 0x264c30a85210bc2))) (q (q (w 0x1fb43f7874d0f86 0x170c28d8c0d0fe2 0x3fc45b4c0d9226 0x2f5c60640ff81f2) (w 0x9ac3b98c0311ee 0x2c1620f8b04981b 0x129c25788cd105e 0x23744898c0d092e)) (q (w 0x1a323b9c7731806 0x10ba606c235046e 0xac2607c321063a 0xd842334c11850e) (w 0x107c23984689827 0x94e1838252982b 0x155260bc30b1751 0x1c6c38e4c198b6a)))) (q (q (q (w 0x93451e4c1b85a2 0x305260ec1770b76 0x3ec3c84c1f8202 0x16c46024c218206) (w 0xeb45508660980b 0x1342bd4c238b9e 0x8dc1198b6a984b 0x30a6036810e984f)) (q (w 0x1554615c7a70fb5 0x2e7a616c5410c7e 0x303c2188437065e 0x30be1ef8576981f) (w 0x1d5c19a4c3187b2 0x12e0258c249867 0xcd2612c6ed0fbd 0x15042a94c35875a))) (q (q (w 0xac4317867a986f 0x16dc2d9868a9873 0xbec326868e9877 0x30fe1dc8552987b) (w 0x1612620cc250c81 0x15040254c4386c2 0x14941eb868a988b 0x16c460c4c4789da)) (q (w 0x31262e886629833 0x1f2a625c2fb0625 0x198a2a5c65f0a96 0xfc192465f9542) (w 0x17445238c489543 0x313e0e482c8989b 0x10c2628c0db0ed5 0x643b540c38186))))) (q (q (q (q (w 0x19a2629c013003a 0x1ab43504c558426 0x61c03681e298af 0x107c239899a830f) (w 0x316e375810898b3 0x1c4e374871303c1 0x2b0e0878ac303c5 0x78a62ec61d188d)) (q (w 0x5d45504bd597aa 0x317e08082c89543 0x318607784e308d9 0x1e8a631c63508d1) (w 0x154a3d1c3ad0762 0x1a32632c5b10b6a 0x1ec43ed4c678c9a 0x6bc1644c698c7e))) (q (q (w 0x31b600e832698d7 0x31be12b82610e41 0x7400980190f41 0x25443474c7191b6) (w 0x5846054c738e86 0x31d639e82fe9817 0xc4a639cc730625 0x43a63bc6e70e8e)) (q (w 0x194c33e4ad595aa 0x3fc5f2846c98f3 0x2c6658c855298f7 0x173e2e783ad0cc2) (w 0x304e239841f1825 0x52e05e814b016d 0x2a8256acad5062d 0x18ac2c34c7d8032)))) (q (q (q (w 0x29ce539831298ff 0x320627684e70e59 0x320e27684e70ec9 0x2e66488801d1731) (w 0x1482642c7cb0ee1 0x4044c14995932a 0x186a644c287190f 0xfac3524c8b8b86)) (q (w 0x323e2538520991b 0x14821fdc3fb0a4d 0x5d41554c91895e 0x24742924c9382f2) (w 0x18c42c44c95821e 0x5f45204c9788de 0x384071801e9933 0xd6c1b18c6c9937))) (q (q (w 0x327606d832698db 0x2562291c7990a45 0x191c3304959883e 0x172c5518318993f) (w 0x32864b683189547 0xd6c651c51308cd 0x326e06d8c9a994b 0xc9c0bc8a690751)) (q (w 0x16f42a34ca78656 0xe2c01983828a8f 0xd361a683829953 0x10c2655c0db0895) (w 0xab24c3c521130e 0x93c2ff4b9b9736 0x32be5d48a33195b 0x286e3228a1b062d))))))) (q (q (q (q (q (q (w 0x13b4641875306ad 0x32ce21383289963 0x25d629089750d15 0x2cfa65ac6450d15) (w 0xb941564b3f860e 0xf9c3004cb781c2 0x32ee16588729973 0x149a65ec6f70a41)) (q (w 0x33061fa8cbf8dee 0x1492661cc27062d 0x13c1ab4c319862 0x331e03281f0998b) (w 0x30c41eb83d30aed 0x98e13183189863 0x119a664c1bb0581 0x2a945884ccb8a16))) (q (q (w 0x333e3ea863c999b 0xccc21b4cd1930a 0x1a942f0857899a7 0x335633286430c3a) (w 0x18e25a1c61f1685 0x33663cb8cd793ee 0x264c3ee4cdb8a42 0x337e19f81a899bb)) (q (w 0x14ea670c0ef058d 0x19144ae4ce38806 0x4e404b4ce58bc6 0x2ec10f80350796) (w 0xfa41b74035816a 0x87e20a89fe8273 0x2d524ffc4cd089d 0x2c643344b5580a6)))) (q (q (q (w 0x25cc22c4b198b86 0x167443949738a42 0x9342c181ce99cf 0xffc30d4ce980c2) (w 0x9bc1ff8aa899d7 0x33be2f1869099db 0x33c630c87990a4d 0x33ce52e861f12e5)) (q (w 0xe1a66fc34119bd 0x1d4419b4cf587ea 0x24dc3344cf78d5e 0x33e62eb867c926f) (w 0x33ee07b80fd0ed1 0x1da267ec41f08d5 0x337c2274cff81ae 0x38c06d876899bf))) (q (q (w 0x340e58a85789a03 0xb1a66cc59d19b1 0x17a43454d05835e 0x11744bf85769a0f) (w 0x342637e876492ff 0x492685c41f088d 0xcfc2234d0d8222 0x11dc66f4d0f88ee)) (q (w 0x271623889c499bf 0x2c264998a091611 0x10ca688c4cd0cfd 0x24cc22d49dd93ba) (w 0x2a461758a909a27 0x33f268ac0dd16c1 0x16442aa4d178206 0x37467f4d198a82))))) (q (q (q (q (w 0x53c0a8813c99ff 0x25ce20d897282a3 0x1a3262acc550631 0x10c24b4c64512d2) (w 0x18f2242c47d090a 0x30ac31c4b47968e 0xc741908a029a37 0x347e2a286369a3b)) (q (w 0x112262dcc5b0e6d 0x422690c447007a 0x12a421b4d238dda 0x349e4eb82989a4b) (w 0x113a694c25102b9 0x154a695c0df0682 0x14d2615c63b1856 0x103c29a4d2d82ca))) (q (q (w 0x34c65a3845a9a5f 0x34ce2f9835d0b09 0x292a69ac5a10aad 0x2d1e190831f168e) (w 0x34d269bc33f0895 0x34d6191831d030a 0x113269cc227034d 0x142435145658aca)) (q (w 0x34f626d867c9a77 0x6421a6cca90699 0xcfc2b74d3f8dfa 0x350e36482989a83) (w 0x11aa6a2c6c90f51 0x1cbc14c4d4786b6 0xf0c2254d498f96 0x17c2344d4b8892)))) (q (q (q (w 0xf142ee4d4d88ce 0xda61b4846c9a9f 0x24b62a9892d0c25 0x10ca6a8c1630a6d) (w 0x14ca6a9c31d0642 0x32b43504d558a0e 0xcfc2b34d578d3a 0x107c2398bce9ab3)) (q (w 0x194c249811e9ab7 0x35761b283888927 0xd942a281c50b11 0x269628189a49abf) (w 0x3586281847517ed 0x18f26b1c4090a69 0xcfc2274d658fba 0x35a621184489acf))) (q (q (w 0x177a6b5c9f90631 0x108c69b4d6d845a 0x35c62a2856a9adf 0x14d26b9cd230f0d) (w 0x13e45074d758a0e 0x35e669384329aef 0x35ee1f283e70d45 0x14d26bec08f0281)) (q (w 0x36062698d7f82c6 0x18626c1c22b0bbd 0xbe40ac4d8584d6 0x362604780bc9b0f) (w 0xe126c5c35d0715 0x7140f94d8d87ca 0x36461b285849b1f 0xc8c18e85930aa5)))))) (q (q (q (q (q (w 0x342e19f8d0a9b27 0x159a6cac42508d1 0x34e6318856b1a72 0x344e31d8d130fa5) (w 0x344a6cbc30b0591 0x1f42689c321063e 0x3666457883f0606 0xb226cdc3f50a71)) (q (w 0xbe4342876104fa 0xb02342c3230642 0x13342234d9d8616 0x1334353894c9b3f) (w 0x368e0e182c49b43 0x1a726d2c27d0531 0xc7c5f64da78a02 0x8940d34bed8646))) (q (q (w 0xd94147831a9b53 0x7944c6819f0592 0x159c1138d99059a 0x36662a285a50ad6) (w 0xb326d5c27d052d 0x36ac16182c903ca 0x36ae149856b02fa 0xb242f081af0afd)) (q (w 0xc7c31586330d4a 0xb34682457f8646 0x36ac2c785ab0af6 0xc2c6cc88a90afe) (w 0xc8c52588bd067e 0x115c27180ef0526 0x227418f832108b6 0x341623b88a08aff)))) (q (q (q (w 0x1b2468e88990afe 0x1f4c4998a090fbe 0x954400457f8c7a 0xc6c0cb81f11b33) (w 0xd941bc820d0b3a 0xa3c49e85890bea 0xc2c1648633051a 0x16a44508a4b117a)) (q (w 0x22bc41f81c308ee 0x116c0778d1d1132 0xc7c19087d31266 0x1f544958d3510d2) (w 0xb5418943798c7a 0x1c0c38c827f0ec2 0x155c11d818b036a 0x22a42c98b7d0aee))) (q (q (w 0x15fc4528d3506f2 0x1f4c3a6892b1412 0xc7c31e87df0faa 0x1c456883b0642) (w 0xde644e8323063a 0x190c3418ac91179 0xc4a2bfc5e109c6 0x24456883b1836)) (q (w 0xc5c34282fe8d07 0x1c1c39d81b504c2 0x1a0c0fd871f0e4a 0x8ec0d78009000e) (w 0x15dc2bd857f0ec2 0x3bc1918321063e 0x13ac6828898800f 0xb2c4c188bd0866))))) (q (q (q (q (w 0x3bc003859b10d2 0x24cc504845b08ae 0x1f543e9874d130a 0xc8418f863d0fbe) (w 0x2204143889d063a 0x281444c400786f2 0x2d1c450847703f7 0x7ea2bfc89d063a)) (q (w 0xb8a0fdc89d063a 0x834538831b023a 0x28bc0d181a50546 0x22bc41f85450b4a) (w 0x2fe2341c30b050e 0x155c0be8c11147a 0x24ac34188a50b42 0x7ec5d3863d0faa))) (q (q (w 0xb2c0e481cd10d2 0x22f418582c31b2e 0x22bc41f80ef0afe 0x22041438323063a) (w 0x34c400388a906f2 0x1e44e8321063e 0x1a0fdc2cb0559 0x674524400788e6)) (q (w 0x261421943798596 0x1c50188988aff 0x1902003c31d0642 0x743b746838b3a) (w 0x1a1646580190026 0x32ca383c3051779 0x1c96236846906da 0x20ee0ce82890555)))) (q (q (q (w 0xe6a501c4151a61 0x24e25a3c3b908fa 0x69a5d3c4a70c8a 0x8ec0da4bbd807e) (w 0x26325fcc5770af6 0x170c6154c1b8a8a 0x2e162028b849857 0x129c659c64512e9)) (q (w 0x8345298c789a0b 0x108c06d86c098f3 0x13042128d769a63 0x18b43538b209a6b) (w 0x100c20480189aef 0x18b4154867c9b57 0xc0c56e42a98c62 0x8ac16b820c9b5b))) (q (q (w 0x7b26d7c67b0cee 0xa626d8c03b005e 0x109466548239046 0x28a63228a289997) (w 0x1e40cb827303e1 0x36d62ec856c9b67 0x268260dc5a71835 0xfc42ff49a18996)) (q (w 0xf4c1ac4db784a2 0x36ee62081089b73 0x1a3a6decd731249 0x2f0a314c6290ff2) (w 0x11625e1c71704d6 0x12bc52e4d739ae6 0x370607e87629b7f 0x2b5263bcc770211))))))))) (q (q (q (q (q (q (q (q (w 0x2da56ac06f04d2 0x2c3a09ac0bb026a 0x2d126e1c63912ce 0x38c45d4dc5892e) (w 0x26e608189b89177 0x2f0e31d8bc30fbd 0x11cc4ac4dc78b1e 0x371e6e3885a92b3)) (q (w 0x181c16182f91721 0x2144084857901de 0x28242d5816d0b52 0x1f543e986ed1256) (w 0x5cc0b786410fbe 0x216c165858f050e 0x5b46e3883282db 0x8342a3891a82db))) (q (q (w 0x21540b58195033a 0x2146612810e82df 0x7dc032891b8c7a 0xc0410682ab043a) (w 0x21540b580cb02de 0x70c4908b6502da 0x216c1658287058a 0x83410e8b9a82df)) (q (w 0x66c01781f70602 0x24840e0816f0ec6 0x21540b582c516ca 0x5b6165816d050e) (w 0x5be0cd802f03e5 0x309608486eb1ac9 0x216c0b68d6581de 0x371e12181ee82db)))) (q (q (q (w 0x6ec6e4c307058d 0x210c23b84489b97 0x12bc25a84131092 0x19145c18761092e) (w 0x28f4172885f1032 0x5cc42a816b02e2 0x3dc6e0416b926a 0x5ac0dd8307058e)) (q (w 0x1f5415682af0336 0x5b416582870c7a 0x22fc3b1416b90b6 0x218c4c180f701fa) (w 0x5b4165828702d6 0x1a942718b4a82d7 0x5c60e48b2e82db 0x2f0a0b9c0ef1b75))) (q (q (w 0x5ac419885b0b46 0x1d8e080846e82d7 0x267c22c481989c6 0x210e037810e9067) (w 0x2af2424c635055d 0x11cc69b48558346 0x9bc400485f883e 0x267e2a28c4290c7)) (q (w 0x15a2597cb890af1 0x18b42374a8f951e 0x138c5874b898d4a 0x19142758b0e9787) (w 0x1914275868a9b83 0x373e253894e9b9b 0x5ac41b89d3159d 0x20de19f844c82d7))))) (q (q (q (q (w 0x2b3e0e283650b11 0x17720b5c16b199d 0x2f826e8c3cd045a 0x5ac42d4dd3894a) (w 0x216e316844c82d7 0x2c324e1c9c3052d 0x13ac2904b0d84e2 0x375e1d784bc9bab)) (q (w 0x311c1e9861f1495 0x376e1468aba9bb3 0x20ca6eec3f50a49 0x10c26efc45d167a) (w 0x15144c749d793ae 0x298620f8a60931f 0x18ea6f0c3c90bbd 0x2c545874de38b2e))) (q (q (w 0x150e1918542962b 0x342a6b6c3cd1ad9 0xb2c45f4d0b88e6 0x2df62c98b7c917f) (w 0x31126f2c59316d5 0x16c45a34c458b26 0x263e2d3898e968f 0x2fba40dc4771035)) (q (w 0x193c4514bef8b22 0x379e2c98c2c9147 0x173a3dbc5b10f6d 0x167461545cf875e) (w 0x31361088c4c9857 0x9ea551c2651545 0x3b213cc2790406 0x1e8a074c0e9001e)))) (q (q (q (w 0xebc61140ed875e 0x21ec03f881484f7 0x21ec03b88b68f47 0x2c760628b1c9847) (w 0x37a624c84a50735 0x159252ac54114a9 0x19ec33f8c390c5a 0x38417784db0acb)) (q (w 0x31f600e8c7c9bd7 0x18b41138d4f0899 0xbbc4e48c390cfe 0x5124e4c4db01c2) (w 0x284c3ea4c399ba2 0x63414d4dd18c7e 0x33de0b58cf69bdb 0x18da6f7c6a71465))) (q (q (w 0xf1433f4df18a8e 0x37d6207853c9be7 0x37de20e80f108b5 0x1a2a6fcc30b0d41) (w 0x62c31088230bd6 0x37ee0b5829d0532 0x189c3328a811621 0x23d46294dfd8c42)) (q (w 0x37fe327863698a7 0x1162700c0470369 0x139420d8e0381e2 0xcd43a887270d5e) (w 0x168443f475182d6 0x18e466e85269c0b 0x3c41a88a349c0f 0x28d60b5892508ae)))))) (q (q (q (q (q (w 0x3826394878f09e9 0x3272705c8bd121e 0xdcc2244c9d81c6 0x11ba706cc9d089a) (w 0x127c2174e0f884a 0x5ac35f8cf70736 0x12c4543842e9c23 0x162a543c935130a)) (q (w 0x17d43524e138bea 0x291e52387f49c2b 0x19f2672c5c319c9 0x8ec30c4e1789aa) (w 0x187c683423b8466 0x386e2388d9e9c33 0x1b2470ec92b0fc5 0x387e31f87df0faa))) (q (q (w 0x184c30c82130f6d 0x1ad403481909c43 0x7ea711c16b0dfa 0x2d0431e41fb850e) (w 0x14402a846c9683 0x2c6e1b08b1a9c4b 0x389e32584ef0d15 0xd620abc16502ad)) (q (w 0x13c44db4e298ebe 0xc42715c16b09de 0xa62716c7f10e9a 0x101c0094e2f84fe) (w 0x1a9c60b440d881a 0x226c2eb86769c63 0x38d6318844c9c67 0x38de29283af0a41)))) (q (q (q (w 0x1aba596c16b1659 0x5ac00546af82d6 0x1ace0b586b28017 0x1afa5cfc16b173d) (w 0x5ac35a46bf82d6 0x1aee0b586ba8d6b 0x1c8a390c16b0e41 0x5ac38e472382d6)) (q (w 0x1ae60b586b88e3b 0x80238cc16b0e31 0x5ac607420182d6 0x1b7e0b586de981f) (w 0x31ba4dbc16b136d 0x5ac4114c6f82d6 0x208e395878a82d7 0x16944cf4dd79bae))) (q (q (w 0x38e635d8720933f 0x38ee35d87090369 0x15140e185a70b0d 0x18bc0dd82c49c7b) (w 0x2cba71fc67d18f2 0x2cbe2a085e30b22 0x390603886af0d99 0x390e14d8ded030a)) (q (w 0x940c886bb0dfd 0x76614d8e4303b2 0x390e38e87050369 0x39162728499130d) (w 0x7400980190f89 0x1afc1cd4e4791d2 0x109c07d84689c93 0x50c0a481449c97))))) (q (q (q (q (w 0x5261e18df28287 0xe126f9c1850535 0x352c690802f077a 0x18bc33b4e4d8672) (w 0x8b411581449c9f 0x2a360bb8a8c9ca3 0x17a434583d50c25 0x1f6c3e187d312a2)) (q (w 0x80c10582f29ca7 0x94108816a9cab 0x424087829d01e6 0x8061008c749caf) (w 0x162263ac2cb1515 0x1d920e2c1c506da 0x2ba272cc4e909ca 0x2ba649a89d3096a))) (q (q (w 0x22ea72dc3030d49 0x70c2c648bb8596 0x1b244c287329cbb 0x3562399c7df0faa) (w 0x16f42dc8e5f8b4a 0x18dc06587409cc3 0x16f42df8b9b055a 0x1d943a983589cc7)) (q (w 0x399e322893e9ccb 0x3562734c2870c6d 0x34ea6acc5bd0b72 0x172c4db4e6b8b76) (w 0x35662d58d589cdb 0x16f42df841f0c6d 0x782738c2871cdf 0x1afc7144e7380de)))) (q (q (q (w 0xb241a78ac69c53 0x299273ac58d158f 0x1d82532c5bb0b7a 0x16fc5654e77883a) (w 0x31c1934e798b76 0x107c70d4e7b807a 0x133420f8d209c37 0x16f42dd8e5c9cfb)) (q (w 0x16fc28086a49cbb 0x14243524e7f8b76 0x3a0e14382c09d03 0x369a742c0fd0e81) (w 0x26da6d3c5bb0b7e 0x37f46424e87847a 0x11b2642cb11096a 0x3bc1644e898202))) (q (q (w 0x9d2746c2f91d17 0x20044844e8f83a2 0x3a4e37e871c9d23 0x3a56323849f0cc1) (w 0xc2c5904e97986a 0x16ec17c8d3a9643 0x338617c8ce09a77 0x26da74cca0511b5)) (q (w 0x1eac5b54e9b8bce 0x191433147ab94c6 0x1d46016875094c7 0xc6274ec17d0539) (w 0x17144db4995932a 0x28c45874e9f8b8e 0x3a8620984309463 0x69a751c74d177d))))))) (q (q (q (q (q (q (w 0x9fc14b4ea58076 0x13b42f7868a9d4f 0x311422a8bf89d53 0x3dc5784eab8a82) (w 0x42a578c423051e 0xd545be4ead81e2 0x13c41cd4eaf8366 0x3ace17d8c669d63)) (q (w 0x3ad62e280ed0c35 0x115a57cc47515f1 0x1b7a75bc3d31c32 0x168c4004eb98186) (w 0x21e643c826b1212 0x2ec275dc5a31771 0x138c60f4ebd8e46 0x3afe135861a983f))) (q (q (w 0x16ec2df830b1d01 0x3a02761c9111d83 0x244417c85bb0b7e 0x191c23e86609d03) (w 0x3b1e356869e9d8b 0x1484292849b1761 0x3c407986be9d93 0x3b3632486629d97)) (q (w 0x2992767c3f7136d 0x3b4e47f8ed18b52 0xd3c72e4ed58bc6 0x23fa72ec45711fe) (w 0x29962c7859714ca 0x3a4643c89091d22 0x242269dc6a71a75 0x2482532c87914ca)))) (q (q (q (w 0x16f42df8aef1d0a 0x3cc72185789d0b 0x178c58788330c3a 0x16bc17d8ed31daf) (w 0x2544504893303a2 0x242443c863d0fa6 0x34ec4888ed394ca 0x249c76b8e5c9db3)) (q (w 0x24cc0e885af187a 0x1f4c53289511412 0x3b0c48488790c7a 0x2434132825d1db2) (w 0x3b5e16589209cbb 0x1141408dfb1c45 0x43c453829d004e 0x22bc2d78dd10212))) (q (q (w 0x25443ef86c90dda 0x232c484863b0fa6 0x140c76b889116a2 0x299417d871d0202) (w 0x16bc17c8d3b1222 0x34ee12e826510f2 0x254443c8ed50d21 0x242453286410fa6)) (q (w 0x369e3538da69bf7 0x369c4888d3b1bf5 0x23a47488e5d11b6 0x29dc7694d3b921a) (w 0x1f5449a864505fa 0x34ec74089090c7a 0x248c7614dfb91d2 0x18f43e989511bf6))))) (q (q (q (q (w 0x37ee4848d3b11d2 0x23d2711c645161d 0x2c3c47f8e3d0fea 0x1f543e9893512a2) (w 0x299443c85bb0c72 0x39fc48886451212 0x37ec46d88e905f2 0x2d3c7614dfb9a76)) (q (w 0x29944848d3b11d2 0x3b4443c4b4f9bf6 0x37ee13283109a77 0x163c2cb8c4311fd) (w 0x397648485bd0b76 0x184a740cbb10a49 0x1c2c5d886190426 0x8e40278e43036a))) (q (q (w 0x192c32685790aee 0x23fc58785e30c3a 0x74445785af1a76 0x1f4c4a88a0910f2) (w 0x299432087db0f86 0x2812761c909169e 0xd3c1c28ed3865a 0x10b420a847908ae)) (q (w 0x236c4848b4f0a36 0x15dc02787509dab 0x379c2a08b6b0aa6 0x23d448488af0b5e) (w 0x2004305860f1ab2 0x24ac46d8ed51196 0x1f4c50489330faa 0x1fc1fb83f51c6e)))) (q (q (q (w 0x149443c83ff1026 0x2d3c32087dd1326 0x99440047519212 0x14543a848139212) (w 0x24443528ed111fe 0x21e42dd85bf1d86 0x1d341898a6505f2 0x299448486410fbe)) (q (w 0x3cc01386be8ea3 0x424532c10f01e2 0x16bc27884ef0736 0x2d3e1d98751115e) (w 0x2d3c48886a71cd5 0x1a725a7c90d11d2 0x1a762dd85bf0d4e 0x281410f8ad1169d))) (q (q (w 0x19043ef86ed0e9a 0xee43094b4f9212 0xc641328e2b075e 0x16bc34482fd05f6) (w 0x1f0c3ef874d115e 0x1d4448486410fb6 0x39ae23b85349ab3 0x3b0e45785af1cad)) (q (w 0xb2c14388bb1d09 0xbf418c8ec31122 0x1bb43a6887905f2 0x242432087df0d92) (w 0x1d44271869d1222 0x24345a788cb0626 0x19043ef874d11d2 0xb40b5469d9212)))))) (q (q (q (q (q (w 0x9944488a13053a 0xbe474882fd1dae 0x244443c88af0b5e 0x398a5a7c90d1b4e) (w 0x26e616582871372 0x1b243a68b4f0625 0x43c02280ef0faa 0x18e43ef86ed0212)) (q (w 0x23a434e88db1212 0x392c6a68740969f 0x232c238841f1cfa 0x138c34e88db169e) (w 0x1a76474890d0ea2 0x1d062758e791221 0xbbc2098a6b1059 0x16fc14389b90c6e))) (q (q (w 0x1d0446d88790b7a 0x38bc39049b98ea2 0x204c30c8c8104ba 0x22bc2d7851d094a) (w 0x1f0c3ef86c90ea2 0x204e48486410fb6 0x1ccc1fc802d173d 0x204c2938431086e)) (q (w 0x22bc2d784ed0bc6 0x1d4469d88ff1326 0x42408780450fba 0x1f544c289b91122) (w 0x242432087df0dda 0x204e12e89b68e67 0x16fc3998ac91221 0x24343a884e30b76)))) (q (q (q (w 0x1d043a847338d3a 0x39c446d490d8d3a 0x243639988cb121a 0x1d063a8874111b5) (w 0x1f7c3648da51cdd 0x22443a089090c82 0x1a7439988cb121a 0x232c1968e988d3b)) (q (w 0x23d473085671cba 0x163c2cb859d11fe 0x16f42dc869d0e67 0x103c29c469d9212) (w 0x23d61d7861a8e83 0x184a486c26300e1 0x24d42e48661075e 0x26e63ed87c30faa))) (q (q (w 0x242434e8d591689 0x2d3c3528910969f 0x16ec2df831305f2 0x1f7c3a6875109c6) (w 0x16fe48488db0c82 0xbe446dc5e312d1 0x368c76b891111fe 0xb2c14381011d82)) (q (w 0x23a434e88791212 0x170c30948798b7e 0x25a623a853691ff 0x138c3548b83092e) (w 0x16fc474865d0ea2 0x18ec3ea89350d02 0x23a40b189090d3a 0x21e444886b7105a))))) (q (q (q (q (w 0x2d4235bc69d0c8a 0x1d44271882d8202 0x16fc35b88cb11d2 0xc4c4fd89088d6f) (w 0x1adc4888e7f05f2 0x1a8a2dfc8e90b7e 0x21e648886b78d5a 0x224617e82fb0e41)) (q (w 0x1a2453b89b91902 0x1d4445785af0c8a 0x21e43ea89350d3a 0x1d4427185bb05f2) (w 0x16fc320851b0cba 0x1d3418989090d3a 0x1ccc48486410fbe 0x16be48485bd0b72))) (q (q (w 0x2a1a2dccb37127d 0xf6c1cd45bb882a 0x16fe0d7857c8b7b 0x2c3c34ec61d0af1) (w 0x126c4db47338bc6 0xfee25583fa8ea3 0x15e243cc3f71bd1 0xe12457c239047a)) (q (w 0x261456f48cb87ea 0xf6c30c48e98d92 0x1acc3ac8db906b2 0x249422b80f101e6) (w 0x366c30d4909882a 0x12ec32e85c30d52 0x121427887270f12 0x1e74135890909c6)))) (q (q (q (w 0x35c67f87c50ece 0xc7424b812101ba 0x10cc19984310766 0x6043904911882a) (w 0x24cc48449fb8e5a 0xc742b88a878fa6 0x261420a84330666 0x1f6c3e1826b0faa)) (q (w 0x3cc0854adf8c7e 0x361c5c84b4f80d2 0x7825a8c4e3018e 0x34ee1ac8049009e) (w 0x1d6469d8ecb1405 0x13c46a6c7290736 0xecc18e87df0e2e 0x2f0420a84310866))) (q (q (w 0x261424287db0f86 0x5626acc63f0faa 0x2e4433e82f90926 0x35644188b6d122e) (w 0x9ac56f84e316a2 0xccc21884970ae2 0x1f544c284150866 0x13c468344938c7e)) (q (w 0x3b2c33e839b0c86 0x2db42508dbb10fa 0x124c43b887f103a 0xc7424b87d312a2) (w 0x10cc19984310766 0x18fc3ea8985082a 0x24242428d4c8927 0x2f0430a861b07ae)))))))) (q (q (q (q (q (q (q (w 0x24cc3ef871704d6 0xc743ed87c30fa6 0x105421884330766 0x2b7e31f87d5130a) (w 0x13c42f48eb70c25 0x12846dd8ecb0736 0x2b7c43b887f103a 0x24cc48884930b82)) (q (w 0x1f6c3e187d312a2 0xecc18e82a50ae2 0x105421983330862 0x124e31f87d5130a) (w 0x37406b81630f89 0xbe463581dc9223 0x9ac56f8b910aa2 0x10cc19987df0e2e))) (q (q (w 0x18fc3ea8985082a 0x13c4137890895bf 0x3b2c0b2839b1006 0x21c440e8dbb0942) (w 0x244456f887710fe 0x1f0c3e989330926 0xc7414385710fb6 0x10cc19984310766)) (q (w 0x18fc3ea8985082a 0x3b2c69d845a8927 0x2446394839b0eb2 0x12142e1861507be) (w 0x9ac4b889090f22 0x35c67f87c50ece 0xecc18e849701ba 0x105421983330862)))) (q (q (q (w 0xf7c1ea861895bf 0x2446242891116a3 0x9ac5e08c6b9212 0x10c421983b3063a) (w 0x2db443e4d07882a 0x341c438881d12e2 0x1c5c199849315be 0x1f0c3e989330fbe)) (q (w 0x10cc15285710fb6 0x261420a8431092e 0x341a249c63f0faa 0x124c4398adf9852) (w 0x26143ef87170dda 0x1f0c3e989330faa 0x124e2b8863f0fb6 0x18fc3ed87c3150d))) (q (q (w 0x1f4c49987171222 0x10c421983b3063a 0x2f043ea8985082a 0x1f7c13587db0f86) (w 0x105421983330c7e 0x244631f87d5130a 0xbe445980991005 0x2db61358b90950f)) (q (w 0xb2403182f9150e 0xa1c2498365039a 0x115c18f89088927 0x171c7154a87882a) (w 0x1a2430c861501da 0x3b65e082fb05fa 0x7408a84290d81 0x2f404f8769011e))))) (q (q (q (q (w 0x10c2078bd10176 0x22cc0b186bf1006 0x21fc27780ed0736 0x1f5475a887710d2) (w 0x1f4c4998a8716a2 0x16bc31f87db0f86 0x170c7628e0881db 0x3b43408def10fa)) (q (w 0x3ad454384e316a2 0x1f4c49987d5126a 0x21a431f87db0f86 0xb8a076c87110ee) (w 0x7408a86590602 0x27c3b482e5041a 0x20d41438099013a 0x2ec046808f0b5e))) (q (q (w 0x103c0b380bd17a2 0x196613784299006 0x10cc1d9831d18d5 0x31ae5e084150862) (w 0x116a683c5091c61 0x3c42428b511cca 0x24cc0768a87000a 0xc743ed87c30fa6)) (q (w 0x10cc19984310766 0x18fc3ea8985082a 0x2444438865910ee 0x1b401681e281db) (w 0x3b4439826b18d6 0x1f7c38b84150866 0x1f4c49987d5130a 0x15c431f87db0f86)))) (q (q (q (w 0x9bc5a88a8681db 0x1acc1cd86cf00e2 0x9c25084b30d7e 0x10c421980f101e6) (w 0x21dc40e8dbb021e 0x1f7c376841510d2 0x1f4c49987d5130a 0x196631f87db0f86)) (q (w 0x1c5c37680ed15be 0x24cc3ea89850fbe 0x18fc3ed87c30fa6 0xf6422d40ed8ae2) (w 0x124e24980ec9223 0x9ac0f0802718d5 0x1f4c49987df0e2e 0x105421987db0f86))) (q (q (w 0x2a1e31f87d5130a 0x7345438cff0cb1 0x15c414382c5035e 0x10a2076c49301da) (w 0x2db443886591166 0x15c414382c905f2 0x10a62d280ed0b02 0x116a249c6a71751)) (q (w 0x2a1e76586bf06aa 0x57402c824b039d 0x2b7e0b18d970616 0xa1614282d10621) (w 0x2db61978c3f085d 0x1f2a61fcd971061 0x7fe2db81ff0e3e 0xa1425d84810f95)))))) (q (q (q (q (q (w 0x24cc54386bb0f1a 0x30640ea8b6a8e3f 0x1e243938d3b8b66 0x116c24283d90976) (w 0x1c7c0788ead124a 0x24ac3ef86ed0e9a 0xecc18e82931266 0x105421983330862)) (q (w 0x3abc2a087d5130a 0x1c7e31f87d31412 0x30be51a8351185d 0x1f2c2db8d4d8736) (w 0x105454386bb050a 0x379a142ca091266 0x6c40ea89b70ba2 0x7740c08b2c8ba3))) (q (q (w 0x30642e8418196d6 0x1f2c141818103aa 0x6062a08a090c8a 0x13d43c78d3b0e51) (w 0x249422d83d90302 0x127c14280f11d5a 0x1c5c376874d082a 0x24cc3ea892b0fbe)) (q (w 0x1f4c5048eaf0a82 0x7fc6a641818c7e 0x36ec0788ecb0016 0x3abc0c0871f0942) (w 0x1f4c50489330a82 0x10c41d9831d0526 0x261420a84330666 0x32d20c0c63f0faa)))) (q (q (q (w 0x13c422b81d587b6 0x7fc61787648507 0x24cc20a800b0d6a 0x1e2c25d41ff9412) (w 0x60463542858e56 0x1f4c49987df0e2e 0x10cc19987db0f86 0x18fc3ea8985082a)) (q (w 0xfb404c836e8303 0x60227ac3870176 0x1e3425d418184d6 0x116c22b8ecb090a) (w 0xecc18e87d31266 0x261420a84310866 0x365c59545d18faa 0xe1c05d82510b06))) (q (q (w 0x3b6143842901da 0x115a214c1650a79 0x37a238fc5251b72 0x9ac5e08c6b1232) (w 0x1f7c38b8dbb1d96 0x1f6c3e187d31266 0x10cc199831d0862 0x18fc3ea8985082a)) (q (w 0x3cc0ff41818302 0x1f4c2508dbb01e2 0x10c421983b3063a 0x18fc3ea8985082a) (w 0x1cae369807083ff 0xd4471385c30509 0x28245f785e316e6 0x1f6c3e187d312a2))))) (q (q (q (q (w 0x19467a861a8f17 0x116c08585c3069e 0x2b7c71880ef10fa 0x16b43c5887f0a12) (w 0x15c42a081ff103a 0x1f7c37685490526 0x1f6c3e187d31266 0x10c41d9831d065a)) (q (w 0x105421988770666 0xa1c31f87d5130a 0xd620ffc18110e2 0x1d4c22d810b0092) (w 0x2d441cd87651d96 0x1bb40ff8909090a 0x1f0c3e989330fbe 0x10c41d9831d0fb6))) (q (q (w 0x261420a84330666 0x60443b863f0faa 0x16b455884f483ff 0x1bb42a484510ae2) (w 0x103c12a832d0fbe 0x1f544c284150866 0x9bc40181650c7e 0x33ec55880ec89eb)) (q (w 0x13d443a865917a2 0x9bc401840f02ca 0x152443881ff04aa 0x10cc19687df0dda) (w 0x18fc3ea8985082a 0x246438f40ed8302 0x1ad43af839b1cb2 0x36ec07880f31d96)))) (q (q (q (w 0x60443b80ed0932 0x10cc18e83b30666 0x1f544c284150862 0x1f744c987d31266) (w 0x191c5a040ed8c7e 0x1bc0f14181893e 0x1e241ec872683ff 0xecc24284bb0ba2)) (q (w 0x261420a84310866 0x3b2c6f444bb8faa 0x10c42748dbb09eb 0x18fc3ea8985082a) (w 0x3cc0788cf68ba3 0x190c3454659863e 0xc7467b471f8cfa 0x98444883128f13))) (q (q (w 0x1e361d98cf68f17 0x33da3c7ca77136d 0x2b7e0878909804e 0x3b45a680f101e6) (w 0xecc3ef86ed10d2 0x261420a84310866 0x30be5dc863f0faa 0xecc43480ed19ed)) (q (w 0x261420a84310866 0x3cc078863f0faa 0x9c0874c6b9772 0x1f7c3768c6b19eb) (w 0x1f544c284150866 0x9c5224c6b8c7e 0x34ee22d810b07b2 0x1f7c3768cf50ba1))))))) (q (q (q (q (q (q (w 0x1f544c284150866 0x31ac69d45d18c7e 0x21a40768c2f090a 0x24cc3ef86ed10ee) (w 0x10c421983b30fa6 0x18fc3ea8985082a 0x121469d40ed9772 0x10c421983b3124a)) (q (w 0x260c44b4c2f882a 0x34ee0c2829c98d7 0x35362d885b70cc5 0x22544448d07112d) (w 0x37a41e985249ab3 0x366e0c5829c9b0f 0x1a3c34884810b79 0x9f445345bd9122))) (q (q (w 0x1aec2de4da79306 0xccc6cd8ecb0b7b 0x2b7c07980f10766 0x1bb41668da710fe) (w 0x21a44a887df0d92 0x10c421983b310ee 0x115c3ea898510ce 0x18fc3e98933082a)) (q (w 0x2d3407980f101de 0x36ea718cbb901da 0x3bc6d34e5d9d96 0xf64278845b10fe) (w 0x24cc1998e5d0736 0xecc43b88690fa6 0x121420a84310866 0x18fc3ea89851c62)))) (q (q (q (w 0x2ee40768867059a 0x13c4532839a9cc3 0x30bc0778da710fe 0x1f7c37682cd1cc2) (w 0x21dc43487d31266 0x105421884330766 0x2ee44338e31090a 0x3b431f87d5130a)) (q (w 0x17d41868adc81db 0x23fe1ed88fe94cb 0x369e0ae8db70d49 0x15cc3e54e318616) (w 0xe542408e2706b2 0x9ac5e0457392a2 0x18fc3ed87c31cc3 0x16f635f85bc9cc7))) (q (q (w 0x2dc63998b7119dd 0x2da2737c6bf1bd1 0x7342c44b698b5e 0xf4c1ed86129ce3) (w 0x39f60bf829c9cf3 0x1a3c1ed864b0735 0x2640314e7f8d22 0x238c68388fa9d0b)) (q (w 0x3a663a783369d23 0x127c3b24ead8e3a 0x1e342194eaf8962 0x1884330478d8862) (w 0x5741f886a49d6b 0xa141dc88f49d6f 0x36a601b8da891eb 0x11f447a4ec18ada))))) (q (q (q (q (w 0x1d5437f48f596a2 0x18ac2b346ff866e 0x3b162fa8dee9d87 0x832768c5d7034d) (w 0x16bc3ec420d8b5e 0x1f462d787d08fb3 0x294a52bc5af14ad 0x16bc1724a538b5e)) (q (w 0x28e62d78a3885cb 0x2742569c5af15a5 0x16bc18149d18b5e 0x28f62d78a3c8607) (w 0x2d8a5cbc5af172d 0x16bc5bd4b638b5e 0x4e2d7801296f7 0x624e5c5af1395))) (q (q (w 0x16bc00e40198b5e 0x2f4e2d78bd2803b 0x31b265bc5af196d 0x16bc6d74c6d8b5e) (w 0x36b62d78dac9b5f 0x31e26d5c5af1b55 0x16bc2064c798b5e 0x31f62d78c7c881b)) (q (w 0x396a71fc5af1c7d 0x16bc5464e5b8b5e 0x2a361d685268b5f 0xb1a76ac0130f99) (w 0xf647044ed781fa 0x177276dc45b1db3 0x51433e83cd1ca2 0x19ea76ec64f05de)))) (q (q (q (w 0xefc44d4edf8d56 0x3b8e2d483829dc3 0x3b5600e80191da9 0x3b960bc8175055d) (w 0x1da2773c7c30c29 0x1552774c013003a 0x12c5fc4eeb8a82 0x2fe604480408097)) (q (w 0xa5a776c04908b5 0xb2c0764eef8c42 0x35c62d38d709de3 0x1992779c0f70ed5) (w 0x1bfc0c84ef59dde 0x3bde0e185fe8dff 0x7ca77cc2311479 0x36dc0ae4efb837a))) (q (q (w 0x3bfe2eb86789dfb 0x174270ac30d1c29 0x261420a8433063a 0x2d42780c6390faa) (w 0x16ac2b74f0384de 0x3c1e0ce8d709e0b 0x3322784c0ef1405 0xb944df4f0b8606)) (q (w 0x260a4dfc3090606 0xa1c6dd8f0d81de 0x12c47044f0f9de2 0x3822788c47d094e) (w 0x22042e84f1388fa 0x3c4c10f4f159e1e 0x1e4206895a9e27 0x45408c80990f9a)))))) (q (q (q (q (q (w 0xc2c402815902ba 0x116c12a826f01de 0x1f0c78983d916a2 0x18e43e987db1266) (w 0x2204271841502c6 0x3c544448bb910ce 0x87c25a881f0962 0x3c3c78a8d591e1e)) (q (w 0x1036132819080f3 0x10cc25dccf50975 0x200412e8e5692b7 0x1f7c36486ed1142) (w 0x395e03c8f010c7e 0x832780c2810531 0x51409f808d022e 0x1bec0c84f0f94a6))) (q (q (w 0x198c3578551042e 0x229c14e8621005a 0x2ee407980f11ba2 0x280c36489351ba3) (w 0xf6431c87df0faa 0x146c03c847d1c12 0x347410f84b11cae 0x26146a9895a9e2b)) (q (w 0x18fc3ef87d50dda 0x395c28d84151e2a 0x3c5612d880092b7 0x48c10a816b010e) (w 0x1ad436b86ef0226 0x3c4717829d005a 0x38241ec845b01e6 0x26144998d530866)))) (q (q (q (w 0x1f543e986c90df2 0x11f420a863f0fbe 0x12cc03c8e570a36 0x21f203cc21f12b6) (w 0x67463a495b9a0e 0xc1c180820c9caf 0x23ec1638a910603 0x24142be8963035e)) (q (w 0xf7c22d80ef1b46 0x3c5e143886507b2 0x1f4c4998a091c16 0x105444b8ef10c72) (w 0x12c45dc887f08fa 0x87c25a8831094e 0x37444884f1980f2 0x129c45e84151e26))) (q (q (w 0x1f7c364821f0962 0x1f4c49987d5126a 0x244678c80790c72 0x3c5c14283b30865) (w 0x87c23e84150242 0x244445e8bb910fe 0x395a6e8cef100f2 0x15f447d81b51df2)) (q (w 0x1acc48287031d56 0x3cc07880271b46 0x43c1ec83df01de 0x12cc78984331b76) (w 0xa1c7788dd11062 0x21945dc887f082a 0x1f7c3768911122e 0x282449987d5130a))))) (q (q (q (q (w 0x22f42e8863f0fa6 0x12ea6e8c21f00f2 0x17443ef86ed1222 0x10542198079117a) (w 0x12ee31f87d5130a 0xc3c10a80ad010d 0xb2408982f90246 0x1ad40e186d70dde)) (q (w 0xa742bb8027120a 0x9f4312827f021e 0x3cc07884bb0532 0xf641ef845b01de) (w 0x225c21983b31e26 0x24cc50485d11ba2 0x1bb436486f9130a 0x1f7c3ea87d30e9a))) (q (q (w 0x87c23e84150c7e 0x1e445e8bb910fe 0x3b2c67a843280f3 0x115c18f8d87082a) (w 0x1bb44c289331326 0x1f7c3ea87d30fba 0x105466d8639169a 0x19446540ad80f2)) (q (w 0x365a10ac10f0a4a 0x65463a430f84fa 0x6f405180628977 0x6f6728867c80c7) (w 0x268a2e8c17d0aa9 0x1b5e03c8b4d01de 0x1d7c1cd8db911fd 0x1f0c1998ecb146a)))) (q (q (q (w 0xc7c5a6804d0fb6 0x18e43e9893308ae 0xefc1c348cb882a 0x384430e85ba91ff) (w 0x841a88de50af2 0x1a943e6888d0bc2 0xc2c0d781c10386 0x18bc14785091302)) (q (w 0x28246ac8c6b08ae 0x3cc07889851266 0x2d343ea87d301de 0x1b5c44088890c7e) (w 0x3b40568079082a 0x10cc4658ade81db 0x356410f84b1093e 0xc7c0268ef101e2))) (q (q (w 0x1bb44c2893308ae 0x2d343ef87d50fa6 0x1e420a80ed0c7e 0xa3c3e640ad815a) (w 0x16ee3c2845681db 0xb2236bc18b052d 0x97418848cb8c66 0x1c8478a80709223)) (q (w 0x1acc35d8d9b0d9e 0xa74087802d1212 0xecc078829904fe 0x1bb45dc84310866) (w 0x26146a987df0d92 0x24cc22b804d0faa 0x2d3420a863f0fa6 0x3ba2056c079015a)))))))))) (q (q (q (q (w 0xccc72449a38032 0x361e67a8a3495bf 0x10cc21883b3093e 0xa1c6d1890501e6) (w 0x21fc07788971de2 0x1f4c49984151772 0x1f7c37687d5130a 0x1e445e8b4d0c7e)) (q (w 0x170471f4dd1815a 0x23ec0be81951bce 0x21941778e570556 0xaae1438da3120a) (w 0xaac41884a11b0d 0x10cc21884970766 0x368c4828dd1122e 0x105444b8ef1050e))) (q (q (w 0x2b445e8bb910fe 0x1e45a680f301de 0x1f544c287df0dda 0xaae31f87d31266) (w 0x2e426c3c5e70c31 0x366c3908c27115e 0x1894504878d0d76 0x1f544c2829904fe)) (q (w 0x3cc3ef86c901e2 0x1f4c15588bd169a 0x1e420a80ad0c7e 0x261420a843319ea) (w 0x18fc3ef86ed0faa 0x38a41e886009ba3 0x23ec2c583070666 0x306c0e185a90592)))) (q (q (q (w 0xa6413e8dd1120a 0x115c1a782ab0866 0x3c436489851266 0x1f543e980ef01e6) (w 0x105431f8b4d0fbe 0x22f45dc887f00f2 0xa1c6d14079815a 0x1eec2d4898c815b)) (q (w 0x15e02b81588557 0x8326d1c1c11dad 0xc044f44dd185c6 0x38461768de7947a) (w 0x38fe07b80fd0f89 0x3972155c32b0555 0xc741d9839b19ea 0x1bb420a821f0866))) (q (q (w 0x18e43ea89850fbe 0x397603c84f109de 0xc02755c5eb0d19 0x28f463a8ee9832a) (w 0x18e420a8a009de3 0x3be63258b0e9403 0x2142789c6ed19e9 0x1acc2de86cf121a)) (q (w 0xc7c4a887df0e9a 0x24cc20a8457009a 0x9c42845bd8fa6 0x2d3410f83b30b7a) (w 0x2ee403c86391cba 0x39745a680f11402 0xf3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14563614787),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(26,66800826099900788803485832),(37,886453928013460644046087454743),(43,8191210140627507470471),(49,7305698876042572267655),(60,544993836008136789),(84,113260906021007),(86,1040432681140428950),(97,1531274456545288211),(106,7933045805483725848723),(116,116560313417877),(118,810746348211044404),(127,118207634505848),(154,62870636581021727692275848),(156,1035950524204638342),(161,8228238752157111845004),(164,1153060606586691772),(165,7674638251220450508936),(168,8228238735114278961292),(171,8302034716959037333646),(181,762603103169222970812621963268),(182,5172633490888915223055179520294934),(183,70124486754712069675851909),(184,1071984270167023791),(185,10134429800),(192,68727597654101),(195,10920940921525859852293),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(211,810742502202318980),(212,1026915284316102788),(213,1026919682362613892),(214,1026919682631049348),(218,1324083581899038726),(219,1324114368224616454),(220,1324114368627269638),(222,626473225859542497703018864788),(226,8560329705974398263431),(231,1035923583082487942),(234,14093884498192559104071),(236,51176616607989859662019131847187963910),(253,103366241099924),(255,10920940892388331913233),(256,4649056922773817245740),(262,102266259734690),(266,106395803275655029040357470),(285,1657381842846081063),(287,130870278536229392593764366),(297,1071953480082833553),(305,21475205137),(315,105015240130704),(316,11879645328),(317,114861087508177387602452557),(321,115465033918169381509677135),(322,2515281263158786803703400460992540),(328,1139534964968611987),(330,3394439627833014984716),(340,626468994951359375908892221589),(341,7305671841799350550630),(367,124258908332187),(368,12950091770787864870978),(370,851279847053607069),(378,1135011022027194523),(384,12819202210),(385,140200551743650),(391,140198873841715),(397,80273342496835),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(410,1459212463857246212),(411,1459221259950268420),(422,70126110225840185393381574),(427,1468220762757849094),(428,1468229558850871302),(436,8191327264457945694343),(439,1035945575865442438),(444,125906229469332),(461,15053020595190753755202),(463,923326993851793540),(465,932334193106534532),(467,986377388634980484),(468,119860593524899),(509,1585335794821341201),(518,10773348925949834731524),(532,9445746396616225063057),(533,981902380739747986),(578,186923352809557),(583,628941247698974383220416757902),(585,1148557008301703358),(605,103366241132713),(634,2150175606465433851069546549665796),(635,311992929939422362203222278210),(657,1661881595122647120),(673,218259904036963),(675,15436906723),(677,1022576255403432186992226877477),(690,633901773121805020831254225044),(697,68628007662391953244709155911043006470),(703,229253879316548),(727,1040433780048076967),(732,945894393560854487196821405758),(733,1932095923027591238),(735,13208620918393929523270),(743,37783433336941040001228877),(744,13134824933800324931682),(745,13429788191944442740780),(750,130307430383788),(751,138554371571884),(765,139654017630414),(766,139654017630382),(767,131407076245678),(768,139654017433774),(788,38387896219722907459764274),(812,30226355566147163803279364),(813,1144052860663316666),(815,114861087508179586827198532),(819,4612235513112969232461),(833,25233924197),(834,981901280825409620),(841,7748766872050519959116362566647870),(846,13208422760010325221414),(855,1751936540138848260),(856,8191210140627708854419),(857,1769950938648330244),(858,1787965337157812228),(859,9408974515554886598846),(860,1751958533056086060),(861,1823994134176776196),(862,3318039),(863,1842008532686258180),(864,7748447747163028619411),(865,229256563753013),(866,12581251468754743345222),(867,562996686222671901),(868,3547445),(869,188572754493532),(872,3318025),(873,3350793),(875,1387164214124494893),(876,3318029),(877,3350797),(878,3481873),(879,3173137230899041058820),(880,3514653),(883,3449113),(885,3514649),(886,3547417),(888,3350811),(889,3416349),(890,3394583760615424368652),(891,2891897),(892,3547421),(894,3252517),(895,30225949706237499448532996),(896,3350821),(898,3252519),(899,9408965480865357799581),(901,3350823),(903,2793769),(904,2892073),(905,10367538570177045381128),(907,3547433),(908,1769972931565568044),(909,1787960941393371154),(910,1783483730447679532),(911,945862663279975253389777682526),(912,1819512527466643500),(913,1842030525603495980),(914,69823657410009289765077124),(915,14352044320389790793794),(916,14499618272979467206722),(917,15089616805076205092868),(918,14942340130748496445506),(920,3407934),(921,115465624213968196417077286),(924,14056905430107817418788),(927,3350847),(928,9445746397716004733073),(934,3547457),(935,3252549),(936,20771337609745775615891122542405337132),(937,3252551),(938,3318085),(941,3318087),(942,3318097),(944,1878068121400131634),(945,122060220809414),(946,14610298737421724516418),(947,80273342496875),(948,756685010740740136),(949,1026900988382969956),(951,954843394345042004),(953,1026920227353051177),(954,8191210155471317213334),(956,153934379532305),(958,3579091739247999860806),(960,3449175),(962,3514711),(964,3689691126247949647876),(965,14906410433264178569257),(966,841829452995864776645932007428),(967,63140865403073369862351659342768848942),(968,1134987379439861884),(972,3023201),(973,53332488618032),(974,1143994578694602878),(976,963850593599782998),(977,75324599894032),(978,3449189),(979,3481957),(981,272378244514577812723161440294),(983,3449191),(984,3481959),(987,307042076661112988414421516332),(989,1035908187637710950),(992,24764162152),(993,3481969),(994,1008886589873487968),(995,1585336894333083677),(997,1860053722890649650),(998,810728206269186100),(999,657604719426961424),(1000,1040435979876663446),(1003,9408852906269715611798),(1004,4422080338314117699579800034803847),(1008,169331434889252),(1009,107605761626497342771732521),(1011,3557179414),(1012,1031448572636463213),(1017,3137905),(1018,208915598884965),(1024,8121024560),(1027,15385052987364913618985),(1033,262470492037476332793191866412),(1036,118211594469471),(1037,9335065928322052685958),(1041,12876304794493026664514),(1046,123709958054101),(1049,115465033918161135642271766),(1051,1031445275242807444),(1053,8449455565305607004329),(1054,119860593524856),(1056,68726255165481),(1057,18790817809),(1060,950360688592978068),(1062,9371914346387263750270),(1066,9335097462319832539309),(1068,176480005619765),(1069,1130524467044843668),(1071,125908511531156),(1073,8121024529),(1077,562996686222655517),(1084,123314344747336099095519298),(1089,9445872513899875238061),(1096,1819524075560099884),(1101,9445872513899271258316),(1103,77380587534781988810170516),(1105,9408969982265559056532),(1107,66527433236530),(1109,8121024574),(1111,13208337187768711503919),(1112,1035926878865449012),(1113,66527433310225),(1115,80273342496888),(1117,959366238378991749),(1119,99517144924293),(1125,124807321796758),(1133,572025880273805374),(1140,15976758422209103831069),(1146,61147003087371706902721048117766389788),(1151,8744801638765108428936),(1156,30225949706249592599814150),(1160,21475344431),(1164,12618036870511105556559),(1165,991240),(1166,2892057),(1167,828761848849604741),(1168,104465954152598),(1169,1720444885033271358),(1170,1540282755446382614),(1171,1720444882952806462),(1172,8523332619641111781512),(1173,3416421),(1174,33249445004552116728627268),(1175,1265563178176659478),(1176,9408812373322977894598),(1177,3383639),(1178,3416445),(1179,563009333559525456),(1180,4612235516962065334364),(1181,4612235513113774637133),(1182,1071984270166614182),(1183,1720444884832018494),(1184,1026919679208005684),(1185,1153061708313116883),(1186,1013432525396541492),(1187,1540282755446104086),(1188,1130524467246309524),(1189,1144039658134380649),(1190,1153061709319864540),(1191,186923151450197),(1192,3383679),(1193,3137917),(1194,123709488226454),(1195,972894631594459269),(1196,118211795656837),(1197,1148541611312906280),(1198,37783433363966486458892368),(1199,20670210101),(1200,119858781192347),(1201,13208364209916567396422),(1202,2892061),(1203,3137913),(1204,9445746397716005183648),(1205,423388948346871830),(1206,3121473),(1207,38387896264764402096791593),(1208,1148557008301686972),(1209,3579091739248268337174),(1210,4686022494356415168604),(1211,210562987049040),(1212,423386199433461828),(1213,169882936098908),(1214,13577348634285194215472),(1215,272378244514564324466885181462),(1216,140200081932438),(1217,140200082030742),(1218,3416405),(1219,436900847076155474),(1220,1062975421309026473),(1221,3448953),(1222,1044962122311188649),(1223,127008962699433),(1224,1044962122311327910),(1225,3514721),(1226,53332622934064),(1227,176478126587984),(1228,4161183794),(1229,1040450275608510614),(1230,3449173),(1231,130857387729111),(1232,1013428677710069965),(1233,981897982156013608),(1234,1013428677843796103),(1235,3137857),(1236,990910679573176468),(1237,1139548159443697773),(1238,7464798320405253933122178593194032),(1239,945882303675396962261567692846),(1240,1040432680804884615),(1241,3023207),(1242,226505905651792),(1243,262470492037476332793191841836),(1244,13909408048608015351885),(1245,959370087072440467),(1246,968383332164452484),(1247,631407153032647602318920097940),(1248,3088693),(1249,66524010659876),(1250,1013430876867567764),(1251,1135032458745421929),(1252,9445872501803636400285),(1253,77380587498732848208527522),(1254,21476401200),(1255,9335025395928627650708),(1256,105015844151461),(1257,3416373),(1258,3579091736498750930966),(1259,169880721203282),(1260,187470289715236),(1261,3136315825087020679204),(1262,32644834507279763442909252),(1263,31435797993682746101760036),(1264,436896998315655197),(1265,118761685926023),(1266,1071984270166769833),(1267,1139511872942481541),(1268,855785096015585430),(1269,25703202864),(1270,2531376),(1271,3514709),(1272,972895730301034646),(1273,1044936279962443912),(1274,1153060607593250925),(1275,3449209),(1276,2629753),(1277,17614319690372888063741565640026431525),(1278,1026937271394050132),(1279,9335065929974743072916),(1281,544983389372465174),(1282,66526292648004),(1283,1013428677844189334),(1284,3383655),(1285,1720444883154198590),(1286,116010826121366),(1287,9335052421375286984858),(1288,238710573406306316),(1289,229253879201845),(1290,1148557008301629628),(1291,4612231011162609303581),(1292,1148539961508806798),(1293,572025879065509936),(1294,115465033918152339079282710),(1295,1279091020159754252),(1296,12349366422),(1297,3121529),(1298,6778429481),(1299,208915598712924),(1300,1711437685778554909),(1301,2621481),(1302,4686036011753105244222),(1303,1044961022799683748),(1304,38387896242240905932324934),(1305,1153061709319880926),(1306,3813571725788028250200155760373684982306095108),(1307,544994935519707184),(1308,9298203974172413624516),(1309,76171071437359852419358856),(1310,1139514621721690274),(1311,3449129),(1312,3984965147611575386129),(1313,235851754487888),(1314,262473514794756239832709087236),(1315,114861087508179586827198500),(1316,101167217803412),(1317,12618144956902162448454),(1318,139102919516317),(1319,9335097462319832735940),(1320,62871706505693199774892168),(1321,1139514621251829917),(1322,107598235332395619655786537),(1323,828761848111349908),(1324,137454121795771),(1325,841870561897736548819600580690),(1326,563017030140936284),(1327,1139511872942481555),(1328,120960709206164),(1329,208915733127276),(1330,1153061709319823535),(1331,1711437685778645084),(1332,1139534965237235890),(1333,1531277205324840989),(1334,436900846606368797),(1335,21475344425),(1336,1148555905367113890),(1337,68727664902206),(1338,68727664902192),(1339,208915598884909),(1340,11400574283493642354724),(1341,18791719049),(1342,193520556818449),(1343,1711436586065633372),(1344,3121493),(1345,1711554783766872149),(1346,2293911),(1347,1012738319093439253098075930628),(1348,21476286526),(1349,103366442524836),(1350,1585320401323008069),(1351,940904556004053346858570825820),(1352,1031425481885720733),(1353,1044961022798503973),(1354,68725651447861),(1355,6641584539998488272936),(1356,68725986992181),(1357,572025877857714205),(1358,4612235516961729716306),(1359,14021056788619290443861),(1360,108312969494662),(1361,8389361709),(1362,208915598639187),(1363,1878069770264944708),(1364,3984965147614998298672),(1365,9224371956933029675165),(1366,1148538865957093533),(1367,1148538865957134493),(1368,2293897),(1369,2531609),(1370,12545173125541533229092),(1371,7674638254518985392264),(1372,828761849185280148),(1373,9224227824150620029085),(1374,9335097462319832473764),(1375,1720444882952634419),(1376,2793494),(1377,468400752277356552),(1378,1585320401457291293),(1379,103370500236973927715029079),(1380,140204511707358),(1381,140204511707231),(1382,50583239802902),(1383,1044962122310951047),(1384,2621631),(1385,8301953676907440742550),(1386,4161085457),(1387,393238),(1388,4161142806),(1389,9224358429639392583837),(1390,1153061709319880894),(1391,17614319690375003757757909580850020358),(1392,18791604246),(1393,27984830514),(1394,8560320698775009263749),(1395,3221405704),(1396,1878069769794920477),(1397,104465953898547),(1398,9371909852130196578344),(1399,137454121820307),(1400,14295474323),(1401,117108525678739),(1402,235303877705781),(1403,999917878962200726),(1404,1013430876867526816),(1405,46734747664432),(1406,1044961022799618212),(1407,335894),(1408,972895731307806868),(1409,13134568226422339821604),(1410,990910129817165981),(1411,13208364209916567248966),(1412,124825649627337670324174870),(1413,1531292598621872157),(1414,7674633757517434462344),(1415,1720444884832018526),(1416,1531292598487629853),(1417,38388006954236043609112624),(1418,1616862093402497118),(1419,1044962122512515238),(1420,4612154448320549060676),(1421,1040455223679320279),(1422,972895730300788883),(1423,118761685827731),(1424,140754603163873),(1425,29058318344),(1426,272378244514514778272773226518),(1427,1720497661725851710),(1428,109413756452999),(1429,139654017376430),(1430,314470321470415540720478142508),(1431,4685936921015491215398),(1432,33249445004553216239992870),(1433,69521019982594984262156422),(1434,1607845547359404080),(1435,13208422760010325221446),(1436,9445746396616225038496),(1437,77379554476576516559077533),(1438,1040455769877504071),(1439,127005942497455),(1440,68727665008732),(1441,563016480854868051),(1442,572025880273813596),(1443,15053034108739421585474),(1444,25703686248),(1445,4464580491881843671062),(1446,4464580491881843695638),(1447,153937466695687),(1448,1657381843852976176),(1449,62870636653088118829883528),(1450,1044962122310688903),(1451,1022420481855627428),(1452,1067447680156934276),(1453,9408852906269715513494),(1454,8191210148874247389329),(1455,936845490254913671),(1456,8449437547608159715461),(1457,77380661434328480975593634),(1458,101167217893526),(1459,572017632124321840),(1460,76473819184912146277613718),(1461,13208364209916567396390),(1462,881516070503235683983752314957),(1463,8560329700476370092167),(1464,945894395663963468229256208478),(1465,13577375654783514107952),(1466,1148555358832672879),(1467,1148555358832025663),(1468,101167016493119),(1469,9408668239440653861014),(1470,13208413748962578186278),(1471,1139540462862303355),(1472,122060287959250),(1473,208915733127260),(1474,1071978770998018193),(1475,572025877991956509),(1476,77077802650529023699435670),(1477,9335065929974743187604),(1478,126451891118121),(1479,1720444885033402430),(1480,8120680496),(1481,1130533264211607716),(1482,77380587570812985120686244),(1483,9445881505701738938530),(1484,1144034165945630846),(1485,846777897163571333),(1486,1747442840008957956),(1487,262468981064678267941168398340),(1488,17114521813),(1489,393224),(1490,130307430383781),(1491,4686036004055785652309),(1492,1153061709319749822),(1493,1657456061760471088),(1494,1657456070417514544),(1495,10921224683490514436137),(1496,15053020599039849799746),(1497,13577299091390624038989),(1498,3547177),(1499,3088425),(1500,8121024553),(1501,7969930302377627287687),(1502,887308094182588581),(1503,130568674459802366024081456),(1504,202317321011248),(1505,1720497661725851751),(1506,9335025395928627847325),(1507,3023129),(1508,118209647976595),(1509,1148536666665402575),(1510,3547144),(1511,1139529467276443853),(1512,7674638256169058181253),(1513,65893984233300869403254917),(1514,4464580466589988847624),(1515,15301681193),(1516,8117540287063797440645),(1517,1585336894333083733),(1518,53199119357155448965890183),(1519,3547184),(1520,193520556802125),(1521,186931808477266),(1522,122609976574072),(1523,13577299091390623776813),(1524,1153060607593251003),(1525,139102651064440),(1526,1612358492567167043),(1527,1612358492500041798),(1528,108206793851747159132405861),(1529,193520556802127),(1530,202317321011280),(1531,122060287959175),(1532,59243416400319521383055493),(1533,1585335794821406800),(1534,25503432811),(1535,208915733127269),(1536,229256563826780),(1537,15301812265),(1538,208915598762076),(1539,1585326998728441905),(1540,208915598639163),(1541,7674638254519052542072),(1542,1720444884831576111),(1543,841831266974935055394060419076),(1544,103366241058964),(1545,127008492937429),(1546,122060220833942),(1547,140754603188446),(1548,1603340298196131876),(1549,127008962560169),(1550,1139542110049312935),(1551,14430150751),(1552,1135025313731870844),(1553,657600871001948200),(1554,991254),(1555,13208337187768912715823),(1556,18790817797),(1557,563016480653590596),(1558,4464598511778985189412),(1559,6937425968304303876752357196316694),(1560,108211847831768195333365839),(1561,1837514832556367876),(1562,1459212464192790532),(1563,13134568226422474448964),(1564,71637267518359673010102420),(1565,210015244607582),(1566,210015244501051),(1567,6567788573550718205980),(1568,18858582120),(1569,1071984270166999255),(1570,13208413748962577801223),(1571,14094897809210108289103),(1572,1711436586065633325),(1573,21475876923),(1574,114861087508177387602190381),(1575,1040435979474034838),(1576,68916630846242718391238756),(1577,1026940575633997924),(1578,1711543788650594349),(1579,9408974522151956365502),(1580,127008023158934),(1581,2531350),(1582,14094897809208564785231),(1583,118210252128422),(1584,972895730300346391),(1585,999917878961922198),(1586,1603340298196131908),(1587,1720444884026376251),(1588,24093073512),(1589,6789212564924643917876),(1590,8043748802220791185540),(1591,1819512527466668073),(1592,981902380337037398),(1593,69827176415294),(1594,103366241099940),(1595,507926),(1596,76473265944715673285705885),(1597,7969961825925885624440),(1598,981897982156251301),(1599,1130534363924848806),(1600,122408425186410819356295234),(1601,119688342092277903713206338),(1602,4612235511463701790749),(1603,140202162454706),(1604,140202162454709),(1605,13577366645385034596400),(1606,9408965499558397796542),(1607,1585335794821480533),(1608,1585335794821480477),(1609,103366442524835),(1610,53332622835720),(1611,70126220933327874010955926),(1612,6087911990265022586897),(1613,959366236432547868),(1614,7859209291242790887558),(1615,1711436585126035547),(1616,3121200),(1617,972895731106570438),(1618,118761685926095),(1619,626461136084909589234153734276),(1620,1044953874766020741),(1621,7969952822025031950483),(1622,131407076245695),(1623,9445881522747927675086),(1624,2576128492272047038839695990079494),(1625,4686036005155297280092),(1626,1720444885033402462),(1627,64382089111547529435299997),(1628,139654017458350),(1629,1026922432013565992),(1630,66526963810396),(1631,66526963794000),(1632,114907086069852),(1633,108210667240147478123102255),(1634,1468220762757849127),(1635,8560081976655523119113),(1636,855785096216961193),(1637,1148538315999994054),(1638,14021056788618216644637),(1639,3407993),(1640,2793593),(1641,1531279404817883141),(1642,63145591533838133689800915741594845222),(1643,28253823080),(1644,23690420325),(1645,544992736026804316),(1646,3088737),(1647,68010194880076613185478804),(1648,101166210342935),(1649,9445746397715736682656),(1650,38388006927213896558936144),(1651,1026913082138239016),(1652,131404995559591),(1653,13577290084191100600337),(1654,486445940870971409),(1655,1720444883556876350),(1656,4058752123909836505136),(1657,4612122919274464075798),(1658,18791047173),(1659,30225949706249592599789572),(1660,9335178527112722612397),(1661,92369111253032),(1662,972895731307823254),(1663,6678478045741919027240),(1664,7859128219301800099880),(1665,14130701413602044952614),(1666,4686036005155297280085),(1667,17114833121),(1668,10810269458237556883522),(1669,125908847091925),(1670,156141053771805),(1671,1031448024491663570),(1672,9445872506202488479932),(1673,544992735355494422),(1674,8449437547608159789189),(1675,972895731307823239),(1676,1603340847884836900),(1677,23958855784),(1678,8120868931),(1679,1126026915805282482),(1680,990910679573217413),(1681,3547158),(1682,1531277205324726301),(1683,22884556850),(1684,8818543570815791923350),(1685,990910679572783237),(1686,8302034753247350751377),(1687,8302034753247350358161),(1688,959366236768223379),(1689,1148545463832297679),(1690,1139534415481462938),(1691,1031443076219551892),(1692,70126147096801536703266948),(1693,169331569106985),(1694,9335178530960543547549),(1695,14647165178680061501444),(1696,1062977070777933988),(1697,29058572338),(1698,2924853),(1699,972895731106570390),(1700,549493036112322610),(1701,972894631594926228),(1702,25502392427),(1703,130307430326444),(1704,9445746397716005191837),(1705,22817710147),(1706,9445746396616225063119),(1707,9445881521098660233422),(1708,810717210481524788),(1709,139102651064525),(1710,8560329700475564785799),(1711,1044962122512277639),(1712,15101255815),(1713,8302034753247350726816),(1714,1237113),(1715,1031445275444158612),(1716,990910679572709523),(1717,991280),(1718,16913375373),(1719,1031443076219043987),(1720,1040457421158686884),(1721,51682885648406),(1722,8302025743848535875744),(1723,1148557008301613246),(1724,382851052867067954),(1725,1153061706366836926),(1726,66498484090639526938230929),(1727,8302034753247350751389),(1728,8302034751047790600349),(1729,138554371571901),(1730,1657385142991847465),(1731,13577272069241694453807),(1732,62871706577752443885592712),(1733,8560329700476370673800),(1734,8228220748206714683528),(1735,70126220762165797121491079),(1736,1071984270166999175),(1737,13134626775416653520963),(1738,999919528296767638),(1739,140199679279254),(1740,11879260264),(1741,169331569106989),(1742,140200082030758),(1743,9335065929974743187652),(1744,1148557009039925461),(1745,104465954054279),(1746,20670996533),(1747,77078245408419437501218966),(1748,98967322140813),(1749,123709689569415),(1750,9445881522748464136354),(1751,77380587633858430155210914),(1752,6789194545579406041221),(1753,8560068465856640852101),(1754,8449626711987856973988),(1755,16040902799),(1756,1468229559052197894),(1757,8121024534),(1758,51682885672982),(1759,563017030140936221),(1760,14093884498193163231319),(1761,4686022500404198957150),(1762,995365345026842728),(1763,70124745022643199228035236),(1764,101166815166614),(1765,101166815191190),(1766,14093884498193632993367),(1767,1531292599292977237),(1768,619027450555899340452879679642),(1769,193520556744781),(1770,1585336894333091927),(1771,20605184100368234344513846969725632540),(1772,945892588104301574292467490895),(1773,1126004373065261213),(1774,193528073035870),(1775,7748727289405614060789395989651478),(1776,138554371711148),(1777,25233924199),(1778,13208413752811003355174),(1779,626454788412596275554473492630),(1780,123314344747336099095494722),(1781,9445872502353392214173),(1782,1387164214124494853),(1783,1148557009174143198),(1784,1126026365982359730),(1785,1387164214124494889),(1786,9445746396616224669841),(1787,188022327394323),(1788,140754603163870),(1789,21475344429),(1790,563000536660860957),(1791,1148557008368713906),(1792,1324083581899038729),(1793,1540282755446358035),(1794,9371702663459204046949),(1795,544992736026787920),(1796,311992929976338370547801489474),(1797,76771438557433324471173196),(1798,66498779337645340180627590),(1799,999919528229519510),(1800,76471531788647006091886742),(1801,9408884439712303276198),(1802,1148555359436914863),(1803,9335178530961348853917),(1804,1720444882952806479),(1805,1139534415213011140),(1806,126041880375620437686001705),(1807,4464598511778850578473),(1808,61147003097275227364555517762478899266),(1809,1720444885033345118),(1810,999917878961578119),(1811,1720444884026613847),(1812,30830486412040401280090116),(1813,2576128491667288936085707345477676),(1814,25568985136),(1815,20670013493),(1816,9408965503957450621078),(1817,9445872513898734256301),(1818,1022438075987951764),(1819,193520556818509),(1820,262463237744553761983627837444),(1821,19948973304261589440970756),(1822,130857387729065),(1823,123155436830816),(1824,19948751844240868136501252),(1825,32038674249289998237229062),(1826,436899197473169490),(1827,1008926177124515936),(1828,262470492037476332790507159556),(1829,122060287959187),(1830,7969952822025636069509),(1831,1153060608667254963),(1832,8744747577974843482260),(1833,13909417055807135875151),(1834,103915929854108),(1835,125906699329705),(1836,119687567288493311217205314),(1837,9408965508355497230498),(1839,1062976521022226645),(1840,202317321011241),(1841,66527634980905),(1842,262474119257666047147430658054),(1843,1720444885033345086),(1844,137454121795765),(1845,8302034753247149424800),(1846,2535571103424878000936832075251758),(1847,2150175606465360032561454028734468),(1848,1044962122311188615),(1849,10920940892388331929617),(1850,6937173413731375992848760355668055),(1851,15385134050510213890067),(1852,1657384043480211527),(1853,7342691439533838475398),(1854,169328347815977),(1855,8276168942867201469388755357417534),(1856,123323420585954960468557890),(1857,104465954152614),(1858,7305658333200229924999),(1859,2251609936497372893390938420232236),(1860,122060287959238),(1861,104465551376407),(1862,97867675459607),(1863,97318457409577),(1864,1139536058506838112),(1865,1319612968828518444),(1866,1711436585126027349),(1867,940932357460450251106844975108),(1868,1787984032748314628),(1869,2251609940426824538008949281472556),(1870,20670881845),(1871,269902968825080357342314709038),(1872,186931137445973),(1873,97020982965496406425985072),(1874,810742502202318997),(1875,169328750534692),(1876,14093884496543895789647),(1877,1720444884831682607),(1878,262473514278206863475046973444),(1879,119688268305299409180672066),(1880,1010197459362780703868869771330),(1881,210015244632123),(1882,1711436585126035507),(1883,77078245372382394145046678),(1884,841827035181132546334219354116),(1885,991273),(1886,262472608100405034161413668908),(1887,1657384043480219689),(1888,71335072983970160288530573),(1889,1130533264413204676),(1890,9408979015306290380975),(1891,9408974522152895905982),(1892,123323420671528301392281666),(1893,1842020080779714564),(1894,208915598770235),(1895,2150175605558518084890695901233196),(1896,76473302878739515617616004),(1897,108310016221269),(1898,981897982156111924),(1899,104465954029703),(1900,311992929976338370547667230786),(1901,465527215438950561632823577518010874216470),(1902,631425893006340754539971584148),(1903,9372085537604164616380),(1904,77380587633867778487451857),(1905,8523368653935823323305),(1906,101167217795220),(1907,1914090322020597808),(1908,860287045972828322),(1909,13134568226422474448932),(1910,12617964804666367746055),(1911,169333045501988),(1912,9334912788343341523106),(1913,1026903737162039396),(1914,14020912673430140526628),(1915,1076473572317536423),(1916,1720444883556876379),(1917,70124486727690471777304711),(1918,8818579617206003564694),(1919,9445872513899338105005),(1920,20669964307),(1921,1657381843852976145),(1922,1062975419295539364),(1923,1040457421158785193),(1924,680110070025592902),(1925,77075810203988687486001314),(1926,140200082030615),(1927,626464157218677832465591206033),(1928,311998672742916423160309596226),(1929,29058703365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2747170,get4 s2747170 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2747170 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87e60d8b2b1c79 0xc422dec217052d 0x29dc448868d0c0e 0x13c439686450cc6) (w 0xc043ba820c90a3 0x28066068310921b 0x6f272ec5eb0c29 0xb24183830114a6)) (q (w 0x34a20dec62b0c66 0x26342c38b2b060e 0x3c5638287649a53 0xecc016854d19ed) (w 0x42278bc4330536 0x15e447e4f1981e2 0x16d42d981af0386 0xbe47458dba9e37))) (q (q (w 0x239c683890f0d1a 0x3c6c13e89510b66 0x198c48587d31412 0x21dc2da84150ec2) (w 0x18e43ea89351772 0x3a2e03c85b10b6e 0x243c6dd80ef1b2d 0x3c6c13e8e8b09d6)) (q (w 0x2ee443b87d31412 0x16dc31c87d50ec2 0x3a2e03c85b5082a 0x1a2c0778d97121d) (w 0x9f478d8e8b169a 0x1f4c3b08a0912a2 0x16dc20a86390faa 0x1e443b85b50b66)))) (q (q (q (w 0xc0466440799772 0xa1c1568ab905ca 0x3f407b88b6969b 0x3a2e59585869993) (w 0xb040dd82e503f5 0x26fe1438915137e 0x17fa78ec3091b5d 0x18dc352842b074a)) (q (w 0x3c863cc86189e3f 0x2d3603c885d1699 0xa12791c0f30d75 0xb9425d42858766) (w 0x332416383070602 0x35c06e88b70382 0x12ee03c885d169a 0x379a5a6c6451909))) (q (q (w 0x2d3448982ad1572 0x332405689010a82 0xde447b885d050e 0x1e44178415117e) (w 0x15e47008106969b 0x1d0c3a38a090dce 0x1f247008b22820f 0x22442e386151662)) (q (w 0x178c2a08107062a 0x41e3b2872d0e0a 0x12cc19780830de9 0x13bc27881068107) (w 0x12841a881069663 0x20c598896b12fe 0x178c2d588f70a82 0x240412a8271102a))))) (q (q (q (q (w 0x6ec59f816f1b62 0x33245cd8a3d0462 0x22d414381d101de 0x105454d891310ba) (w 0x27a46e8410780f2 0x654063830116d2 0x38445cd8c7501ce 0x2174143842d020e)) (q (w 0x10544178a9b1226 0x41e25d8b4d00f2 0x22dc0e08cc90589 0xa1c4df80d701ba) (w 0x128603c810710ba 0x260c03c88bf1991 0x1fbc66a44bb850e 0x1dc44f784e31412))) (q (q (w 0x244c25a8b1112d6 0x1e442e8415147a 0x6ec0e189011736 0x39c18582c1035e) (w 0xa1c21680ef018a 0x12ec4c18079105e 0x1e408389150942 0x36dc0ad4107850e)) (q (w 0x12ee2718df88943 0x41e03c81071125 0x90c61180c5058d 0x16ac0b781ef03e6) (w 0x6ec0ce837903a2 0x244c47b8e57147a 0x66455e416f90ba 0x41c1658892917f)))) (q (q (q (w 0x130c41e410780f2 0x8345388706937f 0x38542fa8c7e8e0f 0xc520dfc1bf0b52) (w 0x141c41e425b84b6 0x19dc1df85389537 0x193c35385091136 0x2cc6287883c9623)) (q (w 0x2f72553c32d154d 0x178c59b407380e6 0x2d362eb820c966f 0x2f7641784a91599) (w 0x363a63fcabd0419 0x2d5c63f4c858b52 0x7dc1208a3d1076 0xb9438341f783e6))) (q (q (w 0x15a41e285de8483 0x1ad472c47078ad6 0x31fe3a687c89077 0x7de0ce89f303ed) (w 0x3bea4f9cb230f0d 0x1dc6424b2380ee 0x335617e8922990b 0xacc14481950419)) (q (w 0x9cc0394289855a 0x363e3bf8a8680e7 0x13a41fb835113a9 0x36c62e48e6c93ab) (w 0x379e26184d30039 0x380630d83d70c29 0x20f428b85f90d49 0x226a708c635155a)))))) (q (q (q (q (q (w 0x13546a84e6d8812 0x2c961aa8b249aa3 0x1e143d887fd0d25 0x13c42f784570f06) (w 0x134c4df45ef86a2 0x13ec282883c8d27 0x1e0e28b8b308a0b 0x2d1a3c2c35f0031)) (q (w 0x249414084f1150e 0x1dfc3b8818d0a96 0x15fc21989df13ba 0x198a2a5c541082a) (w 0x1b2449a829d0aa2 0x39923d8c7870efe 0x249422d84f10092 0x1054372877f0216))) (q (q (w 0x280617e8a00937f 0xa746cd818d02d6 0x1d143fb877b0d92 0x3c42598c4331426) (w 0x1f0c22d89251cf2 0xa6439787351266 0x249473c8e089df7 0x1fb449987c308b6)) (q (w 0x3bea704c4150fca 0x105470486630c42 0x41c54a849f0962 0xe6c2f686149c13) (w 0x62c0b58ecb04ba 0x1ce436487c3031a 0x17b607987f10fda 0x1ad4132825d0e39)))) (q (q (q (w 0x178419987c30c2a 0xa6435289dd0e6a 0x3b3431086430c3a 0xc2c28485ed0cc6) (w 0x127c70480f101e6 0x146c20a8a950962 0x170c0838079116a 0x244c47b86a90d02)) (q (w 0x97472e473580f2 0x26dc1a984569cbb 0x9fc72e816b1c56 0x152c4df43538532) (w 0x105432286671426 0x2a1c758454b893e 0x199e20a89bf124a 0x3a2a543c34f08ad))) (q (q (w 0x3ac60e1898d167e 0xe241c683e306dd 0x25fa788c32d1df7 0x199a4bfc4f106a2) (w 0x3b2c1cd46679266 0x26dc3648e2e9e4b 0x17bc107825d0ffe 0xbe41808a1b1cce)) (q (w 0x2a5424f84b1082a 0x1dec1408d428bdf 0x67c1a1856e9e4f 0x3cae6648f298b56) (w 0x1e445a8e090b82 0xcec1c34e0981de 0x308c02d80a50032 0x6fc486405b916e))))) (q (q (q (q (w 0x2b4c1f685d906de 0x1f41a18f29070e 0x21740e8805b001a 0x45408c815d0b56) (w 0x14240b1830b02b2 0x296204883c80b7 0x56408c805b0806 0x16e185850902c6)) (q (w 0x16a0dfc9470531 0x20bc35486811c12 0x146c2288a95096a 0x41c03c89130e6a) (w 0x1bac4f78c2e80b7 0x1cd639787371266 0x17042198a810cc5 0x2a062b58569065a))) (q (q (w 0x9450986e50215 0x38267248c23805a 0x1d143f888511c45 0x1cbc4e986c912a2) (w 0x3cb60168a1290a3 0x15dc75787ad0d6a 0x1ab2797c45509e2 0x24d4334405b80b6)) (q (w 0x2ca659483269e63 0x26da799c7350531 0x10ca79ac4b1093e 0x181454e454d8a9a) (w 0x129c20a86451b9a 0x26144a887950a3e 0x129c20a84310ee2 0xffc2934f3789d6)))) (q (q (q (w 0xc1618287749e73 0xd4a3bac26f1745 0x1ec436487c30316 0x152c3f887ed0e72) (w 0x191420a85c30fea 0xd4e54a849f0962 0x198c3f289350ccd 0x3ca414c85c10502)) (q (w 0x841a988f70e6a 0x191445a80ef1992 0x41c54a849f0962 0x308c1a9454b80f2) (w 0x170c3fa85ed0e72 0x2a5424f84b10c8a 0x17b618382c886a7 0x1ad2333c1c3043e))) (q (q (w 0xb2475781af164a 0x24042f185ef12fe 0x9f431282810cce 0x1cd414e82991846) (w 0x41c54a885d116a 0x1e447b8415122a 0x2a040cf88b68e73 0x15143338365051e)) (q (w 0x16ac48a86451836 0x6bc6818b0e8f63 0x9f431282c91e5e 0x17bc428829d0532) (w 0x3cc3d889010bc6 0x217445a873901e2 0x127c25884150c8a 0x23dc0838915152a))))))) (q (q (q (q (q (q (w 0x24542a5835300f2 0xd4e0838079116a 0x102441e86551641 0x14240b185390806) (w 0x2a5424b84b5105e 0x244c02d88eb06a6 0x41c54c810700f2 0x392202dc0791226)) (q (w 0x18621a9c35506a2 0xb4219454b87fe 0x274c4c2829b0f1a 0x1ce613783168bdf) (w 0x29123d8c5ab1abd 0x10cc2188003094a 0x2b7a428c9850bde 0x265c39c497f865e))) (q (q (w 0x3a4c0c84a8187fe 0x2c963108b3095bf 0x35e2598c28112fe 0x1f9c078897f92fe) (w 0x2e8e08384151662 0x1b943bf8eed0215 0x224463b4d0381e6 0x366c219832f0e5a)) (q (w 0x3cc68189d3130a 0x41c45a84151746 0x1a9c48a84ef09e2 0x357e03c805b11d6) (w 0xa7414084b31c11 0x382645a8299159a 0xa1621982850861 0x1cd47048ac19582)))) (q (q (q (w 0x41c45a865d082a 0x1a9c48a84ef09e2 0x1e46af805b11d6 0x392635d88909c13) (w 0x27bc67accf50f19 0x1b946bc82990e6e 0x35e645a84150bde 0x38240788d5f020e)) (q (w 0x940874e9380f2 0x1e34016829c9ddb 0x1b24797c9850866 0x15dc3da87ad1e77) (w 0x189433389010bc6 0x3c422a8e9304fa 0x22d420a8e0901de 0x23ac3538915020e))) (q (q (w 0x1e46af88f700b6 0xa742068ad69c13 0x10c41d9839b0e02 0x340c39a89850866) (w 0x357c704800101e6 0x1a9c48a84f109de 0x22d40e8841511d6 0x6083807900b6)) (q (w 0x10cc1998f010d7d 0x1b946f489d3130a 0x103645a8109159a 0x37b46afcdd31075) (w 0x1dec4c286c90f2a 0x10c419984f49c13 0x2402749c4150866 0x9f44b18d970386))))) (q (q (q (q (w 0x3a4c3b88e091412 0x115418586a50bc2 0x105420680ef01e2 0x13a408384e3116a) (w 0x427589150c9e 0x26b2206c07900b6 0x26dc118825d14a6 0x1e7c6cd829904fe)) (q (w 0x129428e89d30f86 0x2b3437286e90dda 0x10340798bdd0212 0x41c42e88b5082a) (w 0x245432784e509d2 0x1e402d800109d6 0x2f762f08ac8881b 0x14743e18f3d9c42))) (q (q (w 0x42456686e9094a 0x138c45a865d082a 0x245432784e509d2 0x1e402d800109d6) (w 0x944ec4f3f881a 0x396428e86b50862 0x1efc0878dd31c42 0x105442886e50f2a)) (q (w 0x13a4083805b0cba 0xfac1c5485189ca 0x6ec0e185ff07ce 0x9f44c18d9703d2) (w 0x2b242f085ab10a2 0x3cfc07780f101e6 0x2454327840d11ee 0x428d84eb08f2)))) (q (q (q (w 0x16c228842d09c6 0x25fa000c079116a 0x99418c440d9662 0x26644e988910e8a) (w 0x10cc19986bb0532 0x349c07980f1082a 0x8fa428c1071b7a 0x22441ee81b704ba)) (q (w 0x366c22b8a350e42 0x1aec36487810e06 0xccc3ff87f90d66 0x188413f8b250d16) (w 0x10341c785e910a2 0x3c408381d1082a 0x18a20dbcdbd01e6 0x10c46cd8f171122))) (q (q (w 0x8fe21983330d76 0x1cbc499857308ad 0xccc765875f047e 0x3c420a84330862) (w 0x1a3a11fc64b01e6 0x25446cd8ded1c92 0x8fc3bd87710d92 0x8fe32580f301e2)) (q (w 0x224412e85eb16cd 0x171c53c43dd8e42 0x1aec1ee8d9b0316 0x189413f8b250666) (w 0x3c407981b7047e 0x6de08384151b7a 0x10ca11fc299020d 0x1cdc37589ef19ea)))))) (q (q (q (q (q (w 0x1fda1eec8b5082a 0x240458787ff1e76 0x8fc13e86210cce 0x3bc07880f307ba) (w 0x23dc08384151b7a 0x23ac3538915036e 0x1e445a800100b6 0x37b427a8520847f)) (q (w 0x1dec4c286c90f2a 0x350c3cf440d9d26 0x103620683f70a4a 0x1dfc0c685c51469) (w 0x10542bf89df13ba 0x7040e189011e22 0x260c16481eb03d2 0xc2c206827d0c4a))) (q (q (w 0x1aac6de80ef01e6 0x1e445a84151c8a 0x146c23c8001020e 0x13d62168451047e) (w 0xfd42d58a870715 0x1e54087852500ca 0x1dc44c286ed1266 0x114428d84790ef6)) (q (w 0x24222b9c415085a 0xe0a2bfc0f301e2 0x14941a783f50b56 0x1bb4499879f08ae) (w 0x10542bf810f0dc6 0x114428d8479116a 0xecc19688f7085a 0x10542b984330862)))) (q (q (q (w 0x13d42b9cdbd11ee 0x603c8001047e 0x8fe26084d11079 0xe6a27ac5db1079) (w 0x341c475457f87a2 0x1dc61378cea8c53 0x214624b89d70531 0x4245668bc711e9)) (q (w 0x20545d1826f01e6 0x13c42778539081e 0x22d432e841509c6 0x16c26a81210002) (w 0x6dc03c88eb02c6 0x22d402d8d07122a 0x1c8a47ac07911d6 0x366c717889104b6))) (q (q (w 0x1b9437589d30e96 0x43c0358eca84b7 0xe6c396825b0212 0x13bc27884150106) (w 0x1be468681568107 0x20f4077877b013e 0x13042688acd0862 0x20540b28741092e)) (q (w 0x22d420a84e30106 0x2a41644157905e 0xbcc14682d902be 0x96e18086510cf6) (w 0x341c48a8157036d 0x23ac00088b500b6 0x55e03c88f5020e 0x17a41fb89770d15))))) (q (q (q (q (w 0x391420686211662 0x13ac6de80f3082a 0x1e40ab8107116a 0x365c0dd8ef6836f) (w 0x36f4077840d04fa 0xc2c34f84e30a2e 0x6dc48a864f182e 0x41c00088b500b6)) (q (w 0x1f220abc07902ae 0x24042f1861917be 0xfd41ba826f1836 0x35443a08539102a) (w 0x341c48a816309aa 0x6ec79582c8836f 0x393c1788a530602 0x13f441e85d50cfe))) (q (q (w 0x442e81b70a0e 0x16c26a815711ee 0x3a620dbc07911d6 0xa743b28a131846) (w 0x42439a84b30dca 0x20bc45a8415159a 0x1944719825a86eb 0x14e42018409107a)) (q (w 0x3cba12dc85d0e82 0xc643a2840d93a6 0x59440a826f0a73 0x22d4149841504b6) (w 0x3c407784e30002 0x13c4277837501e6 0x23ac02d8d07122a 0x1e40838157036e)))) (q (q (q (w 0x44c35a86ee84b7 0x43c09481250046 0x9fc3bd86ed0df2 0x96c24b88510862) (w 0x13bc1ba80f101e6 0x55c45a841509e2 0x24540db882f020e 0x1e4475805b1a0e)) (q (w 0xcec7618676836f 0x9414e425b8baa 0x9941ee816b06eb 0xc4c18c810f05fa) (w 0x105420687450dca 0x3cc0788915116a 0x6dc4758d071b7a 0x1e4083815700b6))) (q (q (w 0x13ac60b8914836f 0x6dc2b983dd89c6 0x402d807902ae 0x9942598e2a8003) (w 0x1b8c084405b85fa 0x55e07983551612 0x2b5c5668e2f00b5 0x16e20a873518ee)) (q (w 0x14920dbc2651c85 0x10c2377c6130f32 0xd742c44735894a 0x11640778b708f33) (w 0x21464998a0912a2 0x2ea247ac2310bfd 0x25de327869f07de 0x1f8a4bfc9f31249)))))))) (q (q (q (q (q (q (q (w 0x1dec3bb86c90f4e 0x1f8e12682c68eef 0xe1a4ebc6c90539 0x2aec10649d9880a) (w 0x277e2a7843293bb 0x15aa4f9c0a30419 0x35c251ac5671da2 0x6942b54a8782fa)) (q (w 0x168c6734b258686 0x2dc62d1881c9663 0x21fa5d1ce0511f5 0x168c41a4bdf8b46) (w 0x339e2ce88e29847 0x219a675c5f50b0d 0x168c43a4cf58b46 0xd0c0cf8d709a1b))) (q (q (w 0x28244a887329a4f 0x354674585889a87 0x5740aa84fd12c1 0xb240e489dc9c0b) (w 0x18742ba8a3093bb 0xc7c18e89788aeb 0x1f7c7898cf692f3 0x3a7267bc63d140a)) (q (w 0x2acc14e4e338d92 0x39262cb88f09567 0x284c745c54f0539 0x3a663c3877f0d92) (w 0x33ae10685af19d5 0x2772527c33b149d 0x24c41e49dd8602 0x4fe09f81450232)))) (q (q (q (w 0x832761cabf0535 0x9fc71c4ddb9bb6 0x3bae2ca8eea9da3 0x19f24d3c9a7157d) (w 0x305a77bc6510992 0x101405a4f118a2e 0x1efe3df86149e27 0x103278bc5ff15b9)) (q (w 0x2cd468c4f2b81e2 0x3cbe2718c16966b 0x256a79dc4fd1345 0x100c6aa495b8cba) (w 0x2d412282749aab 0xc043e84275817a 0x3d060378ac29e7f 0xccc0c3870f0865))) (q (q (w 0x22443648d9a8e1f 0x17a42928b670f3e 0x3b2c35d8de91762 0x3cc20a8e45130e) (w 0x2bea7a1cdbd01e2 0x2bee20a8f430666 0xc6418e8a130e89 0x3cc07885398a72)) (q (w 0x1e546148d5e9e87 0x261407980f10dda 0x10542188acd0ef6 0x2d363298b4c9abf) (w 0x3d0e20a8f4315ad 0x19f42eb83011bb5 0x3d1628789a29bb7 0x105418f86c51aa5))))) (q (q (q (q (w 0x3d1e1358f428d8b 0x3b9e2cc85e31dcd 0xc4c29282fb1d9d 0x97413287450f2a) (w 0x3cc0788f43081a 0x261c6de8e45094a 0x1a44bf4e45882a 0x3c46de497f81e6)) (q (w 0xa040788f329d9f 0x3a063918e809e67 0x1b1636284eb1c89 0x21e2722c3b10f6d) (w 0x30a429085251d96 0x1d2c37389930212 0x26da43cc3190e8e 0x2d3433f4f4984fe))) (q (q (w 0x3c5a5a6ca530cf6 0xb5c1794f1792ee 0x3b8677086769e97 0x17b256ac2f915a9) (w 0x1a2430c45ed8392 0x30ec3f98bc09e9b 0x2f062fa81708fe7 0x8341818adb1079)) (q (w 0x294c33e85d70baa 0x2b6e327885d1782 0x20f43c185f31591 0x3d3e32784c909ba) (w 0x21ea74dc5e51d35 0xf3a7a3c8931e8e 0xcec26e840b011e 0x265c18c4f518baa)))) (q (q (q (w 0x224c512887a932f 0xc046278c789ea7 0x3ae08a80ea989f 0x1dea7a3cf531e8d) (w 0x19c421885691c66 0x269c4cc4e33892e 0x34c248842a934f 0x12464d3831081a7)) (q (w 0xa3452c80d305c5 0x2c6e23a8b1a85c7 0x22ea707c50b1c1d 0xb2c05648bb850e) (w 0x29562ca8a54815b 0x2e7a730c5a31cc1 0x165c5b94b9f8642 0x38a618f8e289ea7))) (q (q (w 0xa22484c31f1211 0x3b9452b42899926 0x37f625a8dfc94af 0x3992522c31d1489) (w 0xb2c0b74e65863e 0x36c62d88db082df 0xd4a74fc5b11d3d 0x16cc74d4353863e)) (q (w 0x16562ca87aa9d37 0x39fa3d5c5911669 0x18bc7084b35863e 0x27266f589c89c23) (w 0x1ca484c0491211 0x30ec59a407382c2 0x37ae1868e10966b 0x6f26edca531bb5)))))) (q (q (q (q (q (w 0x16a475841bd82f6 0x357e6af89869c23 0x39fe5d48ec51b5d 0x261a6afc4151abd) (w 0x103c1c54eb1882a 0x3b960bb8a3c9d8b 0x762722ce450c31 0x2544087868b0c42)) (q (w 0x1e7c3c986ed0d92 0x99430886090a4a 0x3c43628afb04de 0x7662758dbd01e6) (w 0x18ac32988bf0419 0x16442b946099bb6 0x294c6d685f51202 0x20bc33b867b0456))) (q (q (w 0xf744c38a6d092e 0x241c000885d082a 0x9f470446c58c9e 0x3c40798e931b2e) (w 0x33aa57dc4e901de 0xa346998aad09ea 0x3d3c42e86330c6a 0x17542fc883c89eb)) (q (w 0x4c408c867d1bb6 0xc2c42e815d02be 0x365a704c64f1592 0x20bc077867d09ea) (w 0x261c5368dbd092e 0x193c000858f082a 0x1c8a27ac9070386 0x9744e98f4f9c5e)))) (q (q (q (w 0x2b5c3728de904ca 0x13a457d8109159a 0x18cc6754acd882a 0x3bc17482f11b2e) (w 0x29b46de84f5105e 0x163c42e8415159a 0x22d400081d9122a 0x30fa174c9070386)) (q (w 0x38cc4f08adb051e 0x18441ae83271992 0x306c69387b10a8a 0x70c17488f71e86) (w 0x1b142c7885d082a 0x22d400081d9122a 0x22466442e9920e 0x20bc0b0815d0166))) (q (q (w 0x1e8c40a89e11b6e 0x95413786111592 0x16442b98f4309c6 0x193c18582e91202) (w 0x74445a81d9122a 0x2ce47589070002 0x3aa0ecc1c31a51 0x8b40f8814100fa)) (q (w 0x385c4ee8221044e 0x7643158633037a 0x3ae0b184d50386 0x284a0a0c2811c51) (w 0x1a4471487f70666 0xb2430082f907a2 0x162c31985e10bda 0x3c4079834f131a))))) (q (q (q (q (w 0x1054492845701de 0x17b20dec1c30ae2 0x3ac0ec8a530c66 0x2d4c0f840eb82c6) (w 0x18cc164830104e6 0x2054207816503b2 0x3ac41780830f46 0x224c42e88b5085a)) (q (w 0x241c000858f03a2 0x20e27181c3122a 0x1b2468181410531 0xa72075c77b130a) (w 0x153c4df814193a6 0x10c421982850966 0x332422d802101d6 0x13bc278808301de))) (q (q (w 0x22d420a8e99037a 0x146c48380010b1e 0x19742b88f470166 0xc9a041c893122a) (w 0xd9466485ed051e 0x23dc60d8d27043e 0x18a47a3885d0106 0x224c7a380b30a36)) (q (w 0x3ae31782c88107 0x35e20dec4fd1535 0x10343fb8b0f0c42 0x10546de8ecf01e6) (w 0x241c0008591116a 0x2054131816a85d3 0x57414e809d1dda 0x1dec11883070d92)))) (q (q (q (w 0x13540b182850c12 0x22d4483865d0242 0x1bd2131c51b10ba 0x1aec2598331010a) (w 0x97417d88911c56 0x20bc29c831304ca 0x10343a286e504c6 0x22d420a80ef01e6)) (q (w 0x23dc48380010b1e 0x21627884ef09c6 0x3ccc042805b1581 0x245417484ef09e2) (w 0x146c45a84150cba 0x18a448380010b22 0x2cc28d80831202 0x21e202dc8931e8e))) (q (q (w 0x20e45a890704d6 0x2f9c2f485e31c51 0x115c1978b351122 0x1e1c3e487ff0866) (w 0x3b2c35d8bb50ef6 0x9ac3878dbd01e2 0x241c4bf84150b3e 0x21648a887b116a)) (q (w 0xcbc5da877b0865 0x9ac3878ecb0736 0x9ac56b84150b3e 0x21ec04284f109de) (w 0x21648a88b5120e 0x332451e819b16ad 0x24040568b3f1c22 0x21400082cb0b22))))))) (q (q (q (q (q (q (w 0x16c143885d120e 0x83432982e2810b 0x2154059ca3d0602 0x98e14385450bda) (w 0x1e3401680271585 0x16645da877b0866 0x1694131428584d6 0xc045ae890c84c7)) (q (w 0x1054078828485d3 0x2b5c2cc85e302ae 0x2c94664428584d6 0x24042a285a504c6) (w 0x11440b7887b050a 0x217445a842d0cba 0x21447b891500b6 0x10242018012810b))) (q (q (w 0x341c04188ea850b 0x1c3c7374083810a 0xcbe20a859f1abe 0xe1478f855d0cf9) (w 0x382400a805309be 0x73c1ce83a507ce 0x23dc13185ff1b6e 0x93460e8ce9065e)) (q (w 0x20c27184e91592 0x11e447580f101e6 0x11441858d071b2e 0x217445a8907085a) (w 0x3bc43d826b0c9e 0x20e042805b050e 0xcbe28b85f31709 0x20e0418aff10f5)))) (q (q (q (w 0xcc651e81951515 0x70c16083090606 0xb2c0b785911202 0x442e865d050e) (w 0x20c02d8085120e 0x20e08c815880b7 0x1d144a889d31d85 0x269c18940858e86)) (q (w 0x8342d28bc082df 0xcce181854505c6 0x24fa23cc09f1e25 0xd7419744df8d3a) (w 0x99412e8722865f 0xa2651e828889eb 0x21c229cc0ef0159 0x3c467b455d8b46))) (q (q (w 0x3f419385888ae7 0x2c9413182b901ee 0x2cc42cb8d0d0a8a 0x163c2168451059a) (w 0x98e02d80791846 0x2af42b38ef718f9 0x151452983330bae 0xa72199cbc10c9e)) (q (w 0x1e42c78a051526 0x1b1631e87df0d92 0x296a387c5a310ed 0x35d23c6c4970ce2) (w 0x18cc16148798806 0xd3c78487d0921b 0x7240b88589049e 0x1f462a280790b1e))))) (q (q (q (q (w 0x165c68685450d89 0x16c03c8b3119ea 0x25fe1b283268d8b 0x10b422887d10165) (w 0x1b1442a82631846 0x2cc42cb8d0d0a8a 0x2ce02d80790b1e 0x1b1647d85931209)) (q (w 0x178416482f90d21 0x3bc2c4858b0c66 0x25445258459069e 0x3caa3e8c4eb1266) (w 0x152420a8c2f01e6 0x26143ef86ed1a3a 0x18f43e989330faa 0x3f43ce49a780b6))) (q (q (w 0x24241e98e92937f 0x43c5258c3b0a4a 0x261449989511326 0x1f7407884a50dda) (w 0x261c3ef87d50fa6 0x105431e8a051b7a 0x8321e9c4eb12f2 0xa624bcca3d17d2)) (q (w 0x424077830f861e 0x3bc0e180ad1282 0x1e41e9894b0212 0x18f43ef86c90dda) (w 0x39221e9c05b0166 0x18ac33d49878b3a 0x30bc079857293bb 0xecc18e88f30ae7)))) (q (q (q (w 0x1bb420a84330862 0x18f43e989330fbe 0x18f43ef86c91d16 0x105403c8cd10866) (w 0x19449449e180b6 0x162c085824f1972 0x280c3ef834f0dda 0xb040778d070c7a)) (q (w 0x25041658287015a 0x3344219832d13c2 0x2cc2c784150386 0x1e44c383d319ce) (w 0x39b41c640ad80b6 0x18cc1468cea87a7 0x29b62ce884e93c3 0xb24199824f043d))) (q (q (w 0x38f41f581c3187e 0x33ac44b421f9836 0x87c13e828d0536 0x5d40be85d50952) (w 0x1f446b885670862 0xcb407786c9130a 0x280c3ef87d50fa6 0x10b4228863d140a)) (q (w 0x151445f81c3082a 0xd3c02d80790b1e 0x87e05680b31836 0x1f7c37688fd0ae5) (w 0xecc18e87d31266 0x18f43ea89850862 0xcce2cb8a05082a 0x2b42a48079043e)))))) (q (q (q (q (q (w 0x239c4d3421f80b6 0x87e056821f1112 0x23924d3c5971119 0x3a746b84a938b2e) (w 0x2b40598a05065a 0x16c31e87df0d92 0x1a0407686669537 0x2a6c6ac8d2706ca)) (q (w 0x306c1a78a0301de 0x2b4059805b0cba 0x15ca076c21f0a36 0x1bb468e80ad0a92) (w 0xecc3e989330fbe 0x18f43ea89850862 0x165c47e8a05082a 0x3b6076805b00f2))) (q (q (w 0x3b402d8ed31e0d 0xb02059c0b3015a 0x19d44bc81bb1b8e 0x15ac2b7817b0ce6) (w 0xbb41658287033a 0x2cc19940ed9cae 0x2b42a4805b00f2 0x2b6037881480b7)) (q (w 0x224a059c1850281 0x50643d88f7144a 0x290a10fc0ef1ae5 0x21418b43339762) (w 0x3c462d829a810b 0x27b473e45738502 0x15cc04286bb1122 0x216036806909d6)))) (q (q (q (w 0x15ce20e80f11ae5 0x5fc35d88910921 0x9ac034806d010a 0x422042c4eb0ae6) (w 0x6340b54491925e 0x115a497cd9b053a 0x1d6c3968db908fe 0x11fc07984588eb7)) (q (w 0x5ba4f6c72d0eb6 0x274c70e4a439122 0x2af651288f69537 0x1efa560c3f713d9) (w 0x6e23dfc59f1536 0x194444d41b9808e 0x39f47138e809537 0x1bb44e989510f3e))) (q (q (w 0xbec17e86e50dc6 0x13ac0428b67021e 0x108441e408584d6 0xd743298acd94b2) (w 0x21740b88585041a 0x159c5178227149e 0x2b6e2d28545067e 0x2f046998acd0419)) (q (w 0x178404289150c9e 0x28bc2b3822715b6 0x15142d28a4f067e 0x233442e88b5120e) (w 0xec4ff408580b6 0xcfc5178477146a 0x14d251ac5450b4a 0x28d44754acd880e))))) (q (q (q (q (w 0x50402d88cd010a 0x131426b89a2810b 0x224c042887a8283 0x28d67908524810b) (w 0x3f456dc0751d09 0x42257dc1cd06ca 0x1b643904aff923a 0x2cd601d844e8db3)) (q (w 0x43a5a9c5c11729 0x220c4a64b5d9882 0x1afc5d848838c9e 0x2f9e2f986a4972b) (w 0x2125f4cb311771 0xbe45754c2f9d76 0x42407783130532 0x1f7c3a686ed0d92))) (q (q (w 0xb3461788670c7a 0xd9456d4085810a 0xf6c7434adb839a 0x1174419841b124e) (w 0x13ac61e8e3708b2 0x1704302871e87b7 0x1c7e17e8b908c0b 0x10a623b840f0851)) (q (w 0x30be4778817099a 0x3cfa61fc4771be9 0x37c0a24c419442 0x27c0ae4c5b8112) (w 0x15142d28a2e99a3 0x17541a2856c99ef 0x348407284489a07 0x34a6328842115de)))) (q (q (q (w 0x1b8c4e98933037d 0x23320dfc1090dca 0x2b445f34d5f80b6 0x5bc48a4be7922a) (w 0x3bc0758d7185f2 0x377a6b9c64f0386 0x424371893312a2 0xf743278d73122a)) (q (w 0x35ce0e189dd0cf6 0x8446bac25d0401 0x131426b883c9af3 0xb246cb8d709b73) (w 0xa6413e8627043e 0x35c6121820c843f 0x3bc56b8d7918ed 0x9fc27589151b2e))) (q (q (w 0x70c14c821f04fa 0x87e0428907053a 0x83417981611619 0xb241468e4f0456) (w 0xc4c05782f9102a 0x125c1fa8d730632 0x1484292806501de 0xf7442e810f0212)) (q (w 0x13ac5f343dd8386 0x19b46dc852109c6 0x36cc45b466d892e 0x20542d48adb19d6) (w 0x18cc146828f07fe 0x70c29286ab1b2e 0x16a40f84be790ba 0x70c11382211ae7))))))))) (q (q (q (q (q (q (q (q (w 0x8741118d729af3 0xa341068d790cfa 0x24543278d971c2a 0x19b45f384e309d6) (w 0x43c084806501de 0x264c3a283dd10ba 0x87c39b89d30dd6 0x23ac0428d5f0386)) (q (w 0x2f3c41e421f9126 0xbca1eec62d0ca2 0xa344c68bcf15a6 0xc0416486330c6a) (w 0xf7433d86770456 0x21740e184771aaa 0x17b459542f3899a 0x27743178587131a))) (q (q (w 0xf4a336c1c30cf6 0xf741a08d2700fa 0x11dc1798d551992 0x16a402d88cd099a) (w 0x2634690897e85e7 0xf4e3198635051e 0x25444e98eab125d 0x26643a187450c42)) (q (w 0xb2447b82f90626 0x70c07780f30cce 0xf4c48a88b5120e 0x217446684cd08ee) (w 0xbe463b43dd80b6 0x11dc1e981c30592 0x2921e9c85d099a 0xe241c6842106ba)))) (q (q (q (w 0x33241a0807d1a42 0x133423b83dd07a6 0x1a9c449805b119a 0x19f401c885a87a7) (w 0x58c06f8c39028a 0x16a41e943dd899a 0x87e042821f05e6 0x1f7c364895f0fa1)) (q (w 0x2342179c63d0fa6 0x42407782f3061e 0x18f43ef86ed0d92 0xbce02d88851186) (w 0xc4a187c4971979 0x331a1e9c1091d1a 0x19de18c810f04aa 0x1d340e1829d02fa))) (q (q (w 0x18f43ef86ed0d92 0x25fe132889090b7 0x24cc18c831313da 0x18f43ef87d30e9a) (w 0x37542928e3707ee 0x27b62b884eb0dee 0x8341468d651b2d 0x143c76a84d71106)) (q (w 0x225c60b8a650a2e 0x220441c888913da 0x70c179885b111e 0x29966d283d285e7) (w 0x20146d983650f99 0x33ac45f894110c6 0x18cc146828f131a 0x2b925f3c8390386))))) (q (q (q (q (w 0x365a61cc545033e 0x1aac42d8d6517ce 0x21410f82f30386 0x162c49e8ac685e7) (w 0x249c34582f90bc2 0x24cc27587d10c3e 0xc9c4c647d192a2 0x4cc2264ac78656)) (q (w 0x9445698155078a 0x18d449e8e4f131a 0x294c18085ed0c66 0x13340e1816305e2) (w 0xa34111820c95a7 0x2b4c72a83d30cee 0x133441c81c30cda 0x1cc40242239a0e))) (q (q (w 0x25041ee88b30f9a 0xb2433382f90602 0x2bcc68388390386 0x25141e28d9e80e7) (w 0x18d433e81d90a52 0x1334039862f0c66 0x2e2a039c1631a0e 0x94429481550266)) (q (w 0x18cc31a893d03b2 0xbc45298301189e 0x70c0b180730ce6 0x1ce68384cd1072) (w 0x14bc0af8d29023d 0xc1c1288e050a56 0xa3c49e898d1656 0x13340e18633051a)))) (q (q (q (w 0x88c03983d31a0e 0x1f7c3a686ed1aca 0x216c44281c30c7a 0xbcc042821f00b6) (w 0x47e0a980b480e7 0x37b408480f11e45 0x1bb43a683d28267 0xc4c4bf831882a7)) (q (w 0x1cc2d4808482ab 0x216013855680e7 0x193c35385091cfd 0x163431982c083b3) (w 0x249c1a785e105f2 0x254422c845d1066 0x103c1c6421f9266 0x45c6be85dc8447))) (q (q (w 0x9cc138820d18f2 0x9c606c88b684a3 0xbc614e82110631 0x227a179c3390379) (w 0x11dc6b343d388ee 0xf4e26683d307bb 0xc92294c26f1ad5 0xd141d48019003a)) (q (w 0x14a440443458696 0x1d3456081548a57 0x254461d89330fbe 0x264c2758e370fa6) (w 0x264c6ea85250fba 0x115a336c4eb0fba 0x2832339c31f0642 0x223c4f6467781fa)))))) (q (q (q (q (q (w 0x2aaa42dc8931102 0x227e26d86510842 0x292a4a2c26b15cd 0xc624bfc31f0642) (w 0x341c432478b8f16 0x2aae17c88aa931b 0x11320ecc4cd03b1 0x176c1064ac18672)) (q (w 0x9bc18c45db9576 0x131426b8ed495a7 0x313e20d845897cf 0x5847874c7989de) (w 0x2cf659e8456998f 0x9ac1378adb1005 0x9ac137880295b7 0x249c59e86909a53))) (q (q (w 0x2cf604c80b4924f 0x357e1dd83e70031 0x359e2628421088d 0x2da6b9c6350581) (w 0x108431b4d7980ca 0x35f60bc817b0752 0x43a6cfc64f1e39 0xf142274da59566)) (q (w 0x36ce327894d1136 0xa726dec62d088d 0x3a942264dc79a8a 0xdac2c64ddf8ada) (w 0x2d8a0e5c5f70396 0x100c299436b8596 0x3d2c2ff86a28bef 0x3140724df59caa)))) (q (q (q (w 0x19ec1528db29c0b 0xea41944db38c9e 0x384625685269c13 0xd212bc257062d) (w 0x74c6f24035813e 0xbf412b41d39dd6 0x6e60dc81dc84af 0x24ac7a985e303a5)) (q (w 0x1f0c3e98a090faa 0xd5449741d38fb6 0x182c039887512c6 0x21a4439887710ce) (w 0x8d43e98a090d92 0x1f7c3a683130632 0x19043ee89930a4a 0x138c3504e159662))) (q (q (w 0x9ac43f8e150c9e 0x1d3418982f90632 0x385659886410fbe 0x307405c814f1b2d) (w 0xa1c6d68c17013a 0x193c4a6889b079a 0x20d443f8a3d1a52 0x9ac1fa82ed04aa)) (q (w 0xc643ee89930a4a 0x2cc432087df0e9a 0x305c43f414f9c2a 0x53c60bc4e304d6) (w 0x19043ef874d0632 0x305c290414f9662 0x264c3ef874d0632 0x125c59886410fba))))) (q (q (q (q (w 0x389c396414f829e 0x305e18c81550c16 0x1d342928e371bb2 0x25fc3ee89930fbe) (w 0x25442758c3b1266 0x53c59886410fa6 0x19ec7888140829f 0x1345254c1d8c9e)) (q (w 0x22444db875b0836 0x724106820f07b6 0xbe42f088751cea 0x194c347868b161e) (w 0x277472e862f0c86 0x125c3028dd90cf6 0x24cc29085251c6e 0x1f6c3e187dd1326))) (q (q (w 0x30f443b883510d2 0xf6e32087d312a2 0x114460e887f15da 0x53e0a78be91662) (w 0x1816587861f10a1 0x190c587807310e9 0x264c29084970cf6 0x18f43e987dd12a2)) (q (w 0x19ea3adc4eb0526 0x72c00c48519b7a 0x11ec0908dd697d3 0x25dc78b89a31caa) (w 0x125c1fb894d0baa 0x14842928e3705f2 0x1f742cb89931156 0x1974039863d10ea)))) (q (q (q (w 0x253643b886900b6 0x17d434f82490b0d 0x163c2cb8d0d0a8a 0x38d468189a28493) (w 0xa94151850f092e 0x2d8c29089771752 0x190417c87dd1326 0x253451e82491156)) (q (w 0x3cbc3278835067e 0x390a124c14f10fe 0x28244a8873305f6 0x5bc0ab825d04ca) (w 0x35ac3e985970bc6 0x21a4433863d0cda 0x55e75d84eb10ee 0x14943e382651d79))) (q (q (w 0x25444c98319187a 0x1f7c3e987dd0e9a 0x165c4f68d0c8e67 0x207411887330c82) (w 0x13ac0ab89c9147a 0x21a441a88770492 0x307443f41579d76 0xf6a124c1571d76)) (q (w 0x72c4d143db89d6 0x15944bc86511a02 0xc3c2a288350cf6 0x293c275875b10ce) (w 0x15142b38cf7044e 0x163c2cb8d0d067e 0x55c1248ebb07b6 0x2ee4438414f829e))))))) (q (q (q (q (q (q (w 0x53e0a7855d02af 0x48a124c35f0711 0x1be4376810f0046 0x63c61a8558861f) (w 0xb441698299061e 0x99430787210626 0x1c043a7880104ba 0xfdc5d8872d0eca)) (q (w 0x38dc2908525093a 0x1d3443b886900b6 0x1f5449587df0d92 0x63e31e87dd1326) (w 0xb4c1878ecb0211 0x12b41cd89b707b7 0x159627284e90dda 0xb4c093830f010d))) (q (q (w 0x2ec44db86db024f 0xc4c2b2852707f2 0x1be43a6887710d2 0x18f43ee89930fbe) (w 0x3842187c4e509d2 0x994187460f87f2 0x63c431880104ba 0x1da20c7c8731662)) (q (w 0xc3e0b08bd116be 0x11640778af31b32 0xfd41fb8dd70836 0x197471b85210a4a) (w 0x207443b886900b6 0x136c0708edc8e03 0xc3c2058bd28e67 0x9546d38aef19f6)))) (q (q (q (w 0x1d34455831905f2 0x218c40181610fbe 0x146c0a786ab0c9e 0x151c039889f0c7a) (w 0x138c0b0873300e6 0x2cc443188030e02 0x264c0c7881d0d56 0x18f43e987dd1266)) (q (w 0x12f20c7c51b029e 0x72470944bd9046 0x1f1e0368eca8eb7 0x25362f2835112c5) (w 0x25444998dd90a49 0x1f744c987d312ef 0x27b661d890e92f3 0x3b2c35f841d08b5))) (q (q (w 0x63e75d818e96bf 0x25e627589790c79 0x39925d4c2610631 0x13622b8459009a) (w 0x268a5e9cd230fbd 0x15b260ec40b080a 0x12742904c358c62 0xf6c4554d0389ca)) (q (w 0x200412e8265136e 0x1f7c37688771762 0x24cc339860f1a06 0x264c29283f70fa6) (w 0xf6e75d86410fba 0x1f6c3e1865d1e79 0x264c30788690c9e 0x22aa6ccc6410fba))))) (q (q (q (q (w 0x97413289b7024e 0x1c9c36a87df0df2 0x19043ee89930c1e 0x366428e81279002) (w 0x138c431886910ee 0x1aac1ed84e91d76 0x152428d814f1a06 0x19043ee8993031e)) (q (w 0x24cc380880287b7 0x14941ff83db0fa6 0x3aec32087dd1326 0x2f4c0778a188dab) (w 0x19047a889a3013e 0x200c0b084e3113e 0x1144576881d10c6 0x3aec36a83db031e))) (q (q (w 0x18dc150883687b7 0x108400c83288543 0x2c9433882a10846 0x1cc52785671a66) (w 0xcfc327854519ee 0x53c2cb86ab1a1a 0x308c2c7818f0a36 0x12745d8418f87b6)) (q (w 0x389a1edc5250a42 0x10146c546d58bc6 0x184c1dc84bc8e03 0x1f0c3ee89930a4e) (w 0xcfc1c3489f8fb6 0x182c4004a198b56 0x7de2d581f695db 0xb2c1768f0b1479)))) (q (q (q (w 0xdd47204bd3850e 0x25443024d03821e 0x362e4af84568c0b 0x1bb40c781d11a05) (w 0x190443187df0d92 0x24cc33980f101e6 0x340e32087d31b76 0x97438581b51bc9)) (q (w 0x282440083db0c16 0x1f744c985250fa6 0x9446c44d998c82 0x2c3428b8a531daa) (w 0x375c0b0847b1b4e 0x19cc4458d99103e 0x148424b83f51c6e 0x1fc29283f71072))) (q (q (w 0x3bc3278863100a 0x223c084830b01e6 0x1f4c49987dd1326 0x74432087df0dda) (w 0x12a6c4c65d00b6 0x115c311841b1e2a 0x4246c48a19069e 0x218c1fb880500fe)) (q (w 0x63c0e88d03111e 0x28243ef86ed00e6 0x38dc3e989330ce6 0x1f744c9852507ea) (w 0x6340424d038c82 0x1cfc4d74085821e 0x182c12e88ab114e 0x1f4c4a8880107b6)))))) (q (q (q (q (q (w 0x19043ee89930a4a 0x4d404c879c8e7f 0x294c66389cb18b6 0x2bcc03f8161161a) (w 0x2c3c4328831102e 0x1aac39f8dd70902 0x3bc4af891907fe 0x146c02d865d1b76)) (q (w 0x19cc3ef86c9031e 0x14941fa8e371266 0x1f744c98521092e 0x19043e9895113da) (w 0x225c4bc8c16935f 0x1d3468189ed135e 0x24cc33989510fbe 0x264c71b85250fa6))) (q (q (w 0xaaa4bcc6410fba 0x94462d81350132 0x294c6638ddb15e6 0x115c58680ef069e) (w 0x20ac20d81611696 0x203c39f807f1bae 0x197432783f707fe 0x24cc339818f00b6)) (q (w 0x14941fa8e370fa6 0x1f744c98521092e 0x223442988fd0c82 0x241209ac07312f2) (w 0x19cc4bc81350cda 0x1cc32087d31266 0x943f0804a826b 0x36ec08784551d96)))) (q (q (q (w 0x39641cd87050557 0x1b2437684e509d2 0x18fc3e98a090fbe 0x13a444f860f0cdb) (w 0x18fc3ee899309ca 0x1b2437682aa8e7f 0x18fc3e98a090fbe 0x2ec439f42ab8e16)) (q (w 0x2b2a155c2ab09ca 0x4d415585e10c9e 0x197402d818f03a2 0x15dc22a81088e7f) (w 0x4d439f85b30b6a 0x1f4c50487df0dda 0x6ec129473f8c82 0x9bc2d58609102e))) (q (q (w 0x30dc30d88fb04aa 0x12b41d983b91062 0x1f0c29384970cda 0xaac2f088650fb6) (w 0x1f54495890f0cba 0x74432087dd1326 0xaac57684eb00b6 0x16c32e873f121e)) (q (w 0x4d4275818f03a2 0x15dc3278b7484a7 0xc7c19188bd0616 0x9742b288aa8557) (w 0x149c44f897d04ca 0x264c3ef84e509d2 0x19043ed87c30fba 0x294c6ed8250863f))))) (q (q (q (q (w 0x136c0b08b0d0176 0x1fc093881f04a3 0x201418f83f50a3a 0x1a942f08db710c6) (w 0x223c41c830b0c9e 0x28241558253112e 0x16c32e86410fa6 0x13ac2718073031e)) (q (w 0x94e09a84e509d2 0x99412e8f49114d 0x264c44f86190c1e 0x18fc3ed87c30fba) (w 0x49c128882a8557 0xaac1fa851d00fe 0x17846db8863101e 0x2414185864f0d4a))) (q (q (w 0x23f444688a910a6 0x13ac27484e504a6 0x1974039813509c6 0x2dea093c18f00b6) (w 0xb2c5b28a210662 0x1f7c376810901de 0x4d60c781270c82 0xbe44f48ee5058d)) (q (w 0x3b7a128c2cb1156 0x2a2c649819516d2 0x94e28d82cb04a2 0x14846dd849701de) (w 0x4d432087dd1326 0x28ba155c127031e 0x3dc4df431f8b56 0x15961808da28663)))) (q (q (q (w 0x2e6406d81950746 0x131426b81fb1516 0x22ec198825304a2 0x13ac09a88650596) (w 0x49e093818f0556 0x4d601280270ab1 0x159a128c6050fa5 0x20aa129c3bf0776)) (q (w 0x4c19442ab8b2e 0x15666d18ef28777 0x6ec0e08c510511 0xb22302c8bb0596) (w 0x1826319890d03ca 0x1bec35788ad0d71 0x9fc14080f30322 0x424178829d046a))) (q (q (w 0x1d346b583130532 0x18f43ef86c90dda 0x19b41ba810e8cdb 0x18f43ef86c90dda) (w 0x19b656882c886eb 0x269c0e8859d06e9 0x261c2c7833f01da 0x28f2076c18f024e)) (q (w 0xb2c63a81ef0486 0xb2c14382c11dd2 0x49c2c78a6d00e6 0x49e0c780ed0386) (w 0x90e67b819d00e5 0x3b60c780ed024e 0xbec6378f190d75 0x1bb43a688ab0632)))))))) (q (q (q (q (q (q (w 0x21fa093c6410fbe 0x10020c7c87317de 0x1ca4448876d1166 0x18642e385c50e5a) (w 0xce479d46b98c2a 0x5941c1853510f2 0x389c35c8d29081e 0x21fc0c785e3069e)) (q (w 0x16b4439894d12b6 0x11dc266887710d2 0x254450480ed10e2 0x19043ed87c30fa6) (w 0x367c6bb418f8b2e 0x3a7443346fb8d4e 0xaa631882a90ada 0x268c694816510f1))) (q (q (w 0xaa42e085d51ea6 0xf746b386fb10fe 0x1f0c0c7833f1a1e 0x19043ef87db0d92) (w 0x21c441a84cd08ee 0x22ba0c7c59701da 0x3aec0c742a98c4a 0x1bee2108aac831f)) (q (w 0xe0a39fc5971771 0xb2202ac38d00aa 0x34345dc47e181fa 0x1aca0c7c18f10ea) (w 0x6d43b087030502 0x37d2343c8af0d0e 0x142444d8163073a 0x1a9c4b888831622)))) (q (q (q (w 0x3d4a407c4cd0c9e 0x390c74f881784ca 0x25345b58e2706aa 0x28244a887c317de) (w 0xbec2f187d30fb6 0x36c144482b85fa 0x38fc3e2889f93d2 0x212c16588bb1b46)) (q (w 0x31140788e38914f 0x2afc50e85f10dae 0x1f7c3648691187a 0x1f4c4a88a091266) (w 0x1f7c3648abf1bda 0x3bc22f8c7d312a2 0x212c45388b3860e 0x254461d85f0914f))) (q (q (w 0x3c40b645f18fa6 0xd5471d416d883a 0x1d824adcb6b12c6 0xbfc20d82d505a2) (w 0x2c35a873d0eca 0x3cc1aa845c8017 0x391c1d5800a85ab 0x1a5428b850f02da)) (q (w 0x23bc17c88e71142 0x5b620e8e028017 0x22840058bdd12b5 0x2142a088af11de) (w 0x24ac37682d502da 0x28242a0894d0faa 0x19043ef87d31266 0x4ce14081328017))))) (q (q (q (q (w 0x1c24099808512b5 0x2dac4b18355036a 0x2a099c541115e 0x178456e86a509c6) (w 0x1f7c36486ed0266 0x282445087d51256 0x23bc32786410fa6 0x7043e2400b85f2)) (q (w 0xa1c45d8aef0582 0xbe400588890596 0x3b4477864f03a2 0x4ce45388888017) (w 0x203a005c00b1155 0x22bc497441d8526 0x42a39ec90f0a82 0x3cc1aa8b7d008e))) (q (q (w 0x1b24376841d0e7a 0x19043e98a090fbe 0x63c2a389870016 0x364c2e08da0883b) (w 0x2f4c6ac473d917a 0x3b426689710cba 0x227c3ce495b931a 0xb2c45d8da30662)) (q (w 0x263420e895b112e 0x151c005873d05f2 0x19043ea892b031e 0x261c455400b930e) (w 0x59c697400b8016 0x1cf62b2879c883b 0x2e00580ed1d21 0xd540c684530d0d)))) (q (q (q (w 0x2fbc5b58c191876 0x1f5449585e31056 0x19043e989511412 0x309c72144538a82) (w 0x18842db86d70d72 0x24fc5b58c6706aa 0x13c427785e317de 0x74407684530be2)) (q (w 0x1f0c4a887df0d92 0x1f4c5048bed0fb6 0x3dc3b344538c82 0xb2c45d82c71b46) (w 0xbe4415888f1e36 0x1f4c5048bed03a2 0x309c0db45f18c82 0x319c1aa85b70d72))) (q (q (w 0x2fbc49f8e2716d6 0x114c2f885e3129a 0x1f0c4a881d101da 0x1f4c5048bed0fb6) (w 0xd5458441b78c82 0x7441ba445381e6 0x2c0c781b70b6f 0x156416345f1930e)) (q (w 0x32ec45d86051166 0x6dc42785f11116 0x63c0e889870016 0x6de12886388017) (w 0x99439485cd1ea5 0x9460da8e430e06 0x15666878631063d 0x15241ba45cd833a)))))) (q (q (q (w 0x3b409981d10be3 0x7442f8800a8267 0x16f47a945f1831e 0x391472e45bd84ca) (w 0x9420fcc1f904ba 0x17346ac460585fa 0x4cc26680ed0cba 0x30ec61e82508267)) (q (w 0xd4422a81f91a86 0x7e64a885e31c4e 0x24fc27882fb0c09 0x187431185b50aea) (w 0x4240fc857d0aee 0x2fb42f184531c4e 0x25443e185f10266 0x1f4c3ed86ed1412))) (w 0x74432e86410fbe 0x2e0c7800b0a92 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,761166618121920597),(3,14563614787),(5,76473044552232449757470807),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(26,66800826311576018872311944),(37,886453928013460644046087454743),(38,6936846558568276579038940627583052),(42,1044953874766004359),(43,8191210140627507470471),(45,16979255381),(49,7305698876042572267655),(57,139103724535895),(60,66527433515093),(65,8191340761509778399382),(66,107604728590813167058591749),(82,1013429776953229432),(84,113260906021007),(86,79172890599433),(89,229254952820777),(97,1531274456545288211),(105,117661972979867),(106,7933045805483725848723),(116,116560313417877),(117,138001461330070),(118,1139527811834060887),(127,118207634505848),(131,6235476935654773530676),(143,67405289009711401925705864),(147,2576165633193640740272285434298372),(154,13134568226422339477509),(156,1035950524204638342),(159,544755883902032456779906056312),(160,9335047913926496157736),(161,8228238752157111845004),(164,1153060606586691772),(165,7674638251220450508936),(167,77380587516760990008942679),(168,8228238735114278961292),(169,29059596454),(170,222122824687722),(171,1008898683628748896),(181,762603103169222970812621963268),(182,188022797295635),(183,69825297104949),(184,1071984270167023791),(185,10134429800),(192,68727597654101),(195,10920940921525859852293),(199,9335088446320591970391),(200,10773348923201055662084),(201,10773348927599370608644),(211,810742502202318980),(212,1026915284316102788),(213,1026919682362613892),(214,1026919682631049348),(218,1324083581899038726),(219,55615273720260400692052055),(220,6004321182859828911059495989575689),(222,123710025072760),(223,51682885410838),(226,8560329705974398263431),(229,1040455772629491847),(231,1035923583082487942),(233,113945944516668457394937897),(234,14093884498192559104071),(236,9408979015306290307234),(251,9335083926778918805640),(253,103366241099924),(255,10920940892388331913233),(256,4649056922773817245740),(262,102266259734690),(266,106395803275655029040357470),(271,1022608294704956338390071697430),(273,8560302678877800636552),(285,1657381842846081063),(287,1139534415615606904),(288,9408654724793481052317),(289,9335092958719332655191),(292,8560262141533351903367),(297,1044961022799651021),(299,175930383654953),(301,9445872504003733717197),(305,1139512421825306709),(312,7859020122464376094840),(314,62870489056614781230874760),(315,105015240130704),(316,11879645328),(317,114861087508177387602452557),(321,115465033918169381509677135),(322,123709689569413),(324,76471347307691621823561876),(328,1139534964968611987),(330,3394439627833014984716),(336,619039238984782305316635582629),(340,13208337187766362595375),(341,1035913684323213340),(362,1540287703718486023),(367,124258908332187),(368,12950091770787864870978),(369,75566202618122521378521275),(370,851279847053607069),(372,67101729398244386383511697),(376,175942530408493),(377,1013432526000660600),(378,1135011022027194523),(384,12819202210),(385,140200551743650),(386,9408839379524223475862),(391,62870636630565721706995752),(397,80273342496835),(399,1031448573777354916),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,140203236384913),(408,139648111247486),(409,129672347174268019105546306),(410,1459212463857246212),(411,1459221259950268420),(418,1031444175731146949),(422,70126110225840185393381574),(425,262474421489161483201370275844),(427,1468220762757849094),(428,1468229558850871302),(436,8191327264457945694343),(437,77380661434328480774168738),(439,1035945575865442438),(442,544990536332124200),(444,125906229469332),(461,15053020595190753755202),(463,923326993851793540),(465,932334193106534532),(467,986377388634980484),(468,119860593524899),(477,65894242622850079749456006),(489,1153060607929000084),(493,123323420585954960468361245),(494,1031448024491663508),(509,1585335794821341201),(518,1032472219045813338982746046470),(526,8302034753247350333585),(532,1153045214430666897),(533,981902380739747986),(553,15237506058024617959431),(572,932333093527847048),(578,186923352809557),(583,628941247698974383220416757902),(584,51682885550102),(585,1148557008301703358),(592,8818579617206003564698),(605,140754603163743),(606,2515281262251981731506388558430236),(623,945894393560854487196821340198),(634,224857241894961),(635,311992929939422362203222278210),(642,1148541615004549240),(657,1661881595122647120),(660,991249),(661,116557897211988),(668,127005741096983),(673,218259904036963),(675,15436906723),(677,13577299091390355341329),(678,12544240888116390019109),(684,8449622216635707629732),(686,1008898683628757088),(690,828756900778885255),(697,6308945939),(703,15053475467550016503874),(714,33249260523574189116170278),(727,1040433780048076967),(731,761174864190693429),(732,945894393560854487196821405758),(733,1932095923027591238),(734,911216960888168195677751754797),(735,13208620918393929523270),(742,8449622216635707728041),(743,37783433336941040001228877),(744,13134824933800324931682),(745,13429788191944442740780),(749,42041906555944420478323907749364383901),(750,130307430383788),(751,138554371571884),(758,127005539819670),(759,8458012418423302872946657760264198),(763,9445746397716005191887),(765,139654017630414),(766,139654017630382),(767,131407076245678),(768,139654017433774),(772,1022421580360491158),(775,193520556679197),(788,140204712067168),(812,30226355566147163803279364),(813,1144052860663316666),(815,114861087508179586827198532),(819,9371986446864402948246),(822,175933807181974),(825,188022797295683),(827,116010826121351),(833,25233924197),(834,981901280825409620),(841,1013431426018943096),(846,13208422760010325221414),(855,1751936540138848260),(856,8191210140627708854419),(857,1769950938648330244),(858,1787965337157812228),(859,9408974515554886598846),(861,1823994134176776196),(862,3318039),(863,1842008532686258180),(864,7748447747163028619411),(865,229256563753013),(866,9371981942711529709673),(867,562996686222671901),(868,3547445),(869,188572754493532),(872,3318025),(873,3350793),(874,1720444883556851799),(876,1211526577771626540),(877,3350797),(878,3481873),(879,3173137230899041058820),(880,3514653),(883,3449113),(885,3514649),(886,3547417),(887,4058770142156972343376),(888,3350811),(889,3416349),(890,3394583760615424368652),(891,2891897),(892,3547421),(893,1148538865957118109),(894,3252517),(895,30225949706237499448532996),(896,8560329700476303057032),(898,3252519),(899,9298203974172413362340),(901,3350823),(903,92367097782377),(904,2892073),(905,10367538570177045381128),(907,3547433),(908,1769972931565568044),(909,1787960941393371154),(910,1783483730447679532),(911,69827108929583),(912,1819512527466643500),(913,1842030525603495980),(914,69823657410009289765077124),(915,14352044320389790793794),(916,14499618272979467206722),(917,15089616805076205092868),(918,14942340130748496445506),(920,3407934),(921,77078356079871732097482909),(922,1531277205324841037),(924,21475344401),(926,628929156891116611354143785086),(927,8121016361),(928,9445746397716004733073),(934,3547457),(935,3252549),(936,20771337609745775615891122542405337132),(937,3252551),(938,3318085),(941,1148545463832068271),(942,3318097),(944,1878068121400131634),(945,122060220809414),(946,14610298737421724516418),(947,80273342496875),(948,756685010740740136),(949,1026900988382969956),(951,954843394345042004),(952,1657384043480358929),(953,1026920227353051177),(954,139272),(955,12581165904211053289513),(956,153934379532305),(958,3579091739247999860806),(960,3449175),(961,140202699489400),(962,119860459266183),(964,3689691126247949647876),(965,1819630179841818665),(966,6896655642894879040927434432749650),(967,63140865403073369862351659342768848942),(968,1134987379439861884),(972,1044962122311262374),(973,53332488618032),(974,1143994578694602878),(976,963850593599782998),(977,75324599894032),(978,3449189),(979,3481957),(981,4058770141607484588068),(983,3449191),(984,127008962322567),(987,307042076661112988414421516332),(989,1035908187637710950),(991,4058770140504751734825),(992,24764162152),(993,3481969),(994,1008886589873487968),(995,15089828501748629823497),(997,1860053722890649650),(998,810728206269186100),(999,657604719426961424),(1000,124830151204883445431672919),(1003,9408852906269715611798),(1004,4422080338314117699579800034803847),(1008,104465551376519),(1009,1076464776895651990),(1011,3557179414),(1012,1031448572636463213),(1017,572015983528230960),(1018,208915598884965),(1024,8121024560),(1027,15385052987364913618985),(1031,77078356088887180642656436),(1033,262470492037476332793191866412),(1035,13577375661930608123949),(1036,118211594469471),(1037,9335065928322052685958),(1041,12876304794493026664514),(1046,123709958054101),(1049,115465033918161135642271766),(1051,1031445275242807444),(1053,2150175607069896720337864199553028),(1054,119860593524856),(1056,68726255165481),(1057,18790817809),(1060,950360688592978068),(1062,9371914346387263750270),(1064,77380587498748243787415740),(1066,9335097462319832539309),(1068,176480005619765),(1069,8523206479812238172212),(1071,125908511531156),(1073,8121024529),(1077,562996686222655517),(1084,1013430876934627488),(1089,1153061709319733421),(1096,1819524075560099884),(1101,9445872513899271258316),(1105,9408969982265559056532),(1107,9335061424723700555872),(1109,8121024574),(1111,13208337187768711503919),(1112,1035926878865449012),(1115,80273342496888),(1117,117110136447109),(1119,9335097462319832473769),(1125,124807321796758),(1133,572025880273805374),(1140,15976758422209103831069),(1146,131407076245551),(1151,8744801638765108428936),(1156,3689691127350883926025),(1158,124807321944214),(1160,21475344431),(1164,12618036870511105556559),(1165,991240),(1166,2892057),(1167,828761848849604741),(1168,104465954152598),(1169,1720444885033271358),(1170,1540282755446382614),(1171,7748727289405614060789395989651518),(1172,8523332619641111781512),(1173,3416421),(1174,33249445004552116728627268),(1175,93091199274969922682601478),(1176,9408812373322977894598),(1177,3383639),(1178,3416445),(1179,563009333559525456),(1180,4612235516962065334364),(1181,4612235513113774637133),(1182,1071984270166614182),(1184,1026919679208005684),(1185,1153061708313116883),(1186,2751643656),(1187,1540282755446104086),(1188,1130524467246309524),(1189,1144039658134380649),(1190,13208337187768913027151),(1191,186923151450197),(1192,3383679),(1193,3137917),(1194,123709488226454),(1195,972894631594459269),(1196,118211795656837),(1198,37783433363966486458892368),(1199,20670210101),(1200,119858781192347),(1201,13208364209916567396422),(1202,2892061),(1203,3137913),(1204,9445746397716005183648),(1205,423388948346871830),(1206,3121473),(1207,38387896264764402096791593),(1208,1148557008301686972),(1209,3579091739248268337174),(1210,4686022494356415168604),(1211,124834577955048839111696463),(1213,169882936098908),(1214,13577348634285194215472),(1215,1540300898059345987),(1216,140200081932438),(1217,140200082030742),(1218,3416405),(1219,126459139006569),(1220,1062975421309026473),(1221,3448953),(1223,127008962699433),(1224,1044962122311327910),(1225,3514721),(1226,53332622934064),(1227,53332622835760),(1228,4161183794),(1229,1040450275608510614),(1230,3449173),(1231,130857387729111),(1232,1013428677710069965),(1233,981897982156013608),(1234,1013428677843796103),(1235,1035926878462746676),(1236,990910679573176468),(1237,1139548159443697773),(1238,7464798320405253933122178593194032),(1240,1040432680804884615),(1241,3023207),(1242,226505905651792),(1243,262470492037476332793191841836),(1244,13909408048608015351885),(1245,959370087072440467),(1246,968383332164452484),(1248,3088693),(1249,66524010659876),(1250,1013430876867567764),(1251,1135032458745421929),(1252,1153060607123431581),(1254,21476401200),(1255,9335025395928627650708),(1256,105015844151461),(1257,3416373),(1258,463924093772226582),(1259,29058572324),(1260,8560221604188903317640),(1261,3136315825087020679204),(1262,1153060608063275196),(1263,12544258903614411128869),(1264,77077581330112742876848290),(1265,118761685926023),(1266,1071984270166769833),(1267,1139511872942481541),(1269,25703202864),(1271,3514709),(1272,972895730301034646),(1273,837764099563708551),(1274,1153060607593250925),(1275,3449209),(1276,2629753),(1277,17614319690372888063741565640026431525),(1278,1026937271394050132),(1279,9335065929974743072916),(1280,1720550988039798831),(1281,544983389372465174),(1282,66526292648004),(1283,1013428677844189334),(1284,3383655),(1285,1720444883154198590),(1286,116010826121366),(1287,9335052421375286984858),(1288,238710573406306316),(1289,229253879201845),(1290,1148557008301629628),(1291,4612231011162609303581),(1292,8449568166842102784136),(1293,572025879065509936),(1295,1279091020159754252),(1296,12349366422),(1297,3121529),(1298,6778429481),(1299,208915598712924),(1300,1711437685778554909),(1301,2621481),(1302,4686036011753105244222),(1303,1044961022799683748),(1304,38387896242240905932324934),(1305,1153061709319880926),(1306,4058752123909970722864),(1307,544994935519707184),(1308,9298203974172413624516),(1309,76171071437359852419358856),(1310,1139514621721690274),(1311,3449129),(1312,3984965147611575386129),(1313,14905541226990418698284),(1314,32040223973969267557703684),(1315,114861087508179586827198500),(1316,101167217803412),(1317,12618144956902162448454),(1318,139102919516317),(1319,1139538264443338957),(1320,62871706505693199774892168),(1321,1139514621251829917),(1322,13134545706772720951337),(1323,101167217688724),(1324,137454121795771),(1325,841870561897736548819600580690),(1326,563017030140936284),(1327,1139511872942481555),(1328,120960709206164),(1329,208915733127276),(1330,1441321224341078069),(1331,1711437685778645084),(1332,1139534965237235890),(1333,1531277205324840989),(1334,125355265302633),(1335,21475344425),(1336,1148555905367113890),(1337,68727664902206),(1338,68727664902192),(1339,208915598884909),(1340,11400574283493642354724),(1341,18791719049),(1342,193520556818449),(1343,1711436586065633372),(1344,53332622688273),(1345,1711554783766872149),(1346,2293911),(1347,1040457421158686757),(1348,21476286526),(1349,103366442524836),(1350,1585320401323008069),(1351,940904556004053346858570825820),(1352,1031425481885720733),(1353,1035951067718557792),(1354,68725651447861),(1355,6641584539998488272936),(1356,68725986992181),(1357,9445872501804106473676),(1358,4612235516961729716306),(1359,14021056788619290443861),(1360,108312969494662),(1361,8389361709),(1362,208915598639187),(1363,1878109354898194517),(1364,3984965147614998298672),(1365,12818784360),(1367,1148538865957134493),(1368,2293897),(1369,18858024996),(1370,12545173125541533229092),(1371,7674638254518985392264),(1372,828761849185280148),(1373,9224227824150620029085),(1374,125352379064361),(1376,990909030104408212),(1377,468400752277356552),(1378,1585320401457291293),(1379,70126220694607953212260484),(1380,140204511707358),(1382,68010268698602297288294545),(1383,1044962122310951047),(1384,2621631),(1385,2621457),(1386,12818128913),(1387,393238),(1388,4161142806),(1389,1040423882966753329),(1391,262473513614020486333089488900),(1392,18791604246),(1393,27984830514),(1394,8560320698775009263749),(1395,3221405704),(1396,1878069769794920477),(1397,104465953898547),(1399,137454121820307),(1400,14295474323),(1402,235303877705781),(1403,999917878962200726),(1404,1013430876867526816),(1405,15503335559),(1406,1044961022799618212),(1407,2891798),(1408,972895731307806868),(1409,13134568226422339821604),(1410,990910129817165981),(1411,13208364209916567248966),(1413,1531292598621872157),(1415,1720444884832018526),(1417,38388006954236043609112624),(1418,1616862093402497118),(1419,1044962122512515238),(1420,4612154448320549060676),(1421,127008694296791),(1422,972895730300788883),(1423,118761685827731),(1424,140754603163873),(1425,8560118008751278293127),(1426,1044961022799421573),(1427,1720497661725851710),(1428,7342632901535245418628),(1429,139654017376430),(1430,314470321470415540720478142508),(1431,4685936921015491215398),(1432,125355600846953),(1433,69521019982594984262156422),(1434,8117540287062857785477),(1435,13208440781555660283974),(1436,9445746396616225038496),(1437,77379554476576516559077533),(1438,7674566190327542120583),(1439,127005942497455),(1440,68727665008732),(1441,563016480854868051),(1442,572025880273813596),(1443,15053034108739421585474),(1444,25703686248),(1446,77380587539282836839481501),(1447,153937466695687),(1448,1657381843852976176),(1449,77380587539282838315892845),(1450,1044962122310688903),(1451,1022420481855627428),(1452,1067447680156934276),(1453,9408852906269715513494),(1454,8121024520),(1455,123625283020393905364451332),(1456,8449437547608159715461),(1457,77380661434328480975593634),(1458,101167217893526),(1459,572017632124321840),(1460,76473819184912146277613718),(1461,13208364209916567396390),(1462,881516070503235683983752314957),(1463,8560329700476370092167),(1464,756690507426242588),(1465,13577375654783514107952),(1467,1148555358832025663),(1468,101167016493119),(1471,1139540462862303355),(1472,122060287959250),(1473,208915733127260),(1474,1071978770998018193),(1475,572025877991956509),(1476,77077802650529023699435670),(1477,9335065929974743187604),(1478,126451891118121),(1479,1720444885033402430),(1480,8120680496),(1481,1130533264211607716),(1482,262472608100405034158728986628),(1483,9445881505701738938530),(1484,1144034165945630846),(1485,846777897163571333),(1486,1747442840008957956),(1487,32039670540121858879045636),(1488,17114521813),(1489,9371972902526926135401),(1490,130307430383781),(1491,4686036004055785652309),(1492,21475205161),(1493,1657456061760471088),(1494,1657456070417514544),(1495,10921224683490514436137),(1496,15053020599039849799746),(1497,13577299091390624038989),(1498,3547177),(1499,3088425),(1500,8121024553),(1501,7969930302377627287687),(1502,887308094182588581),(1503,130568674459802366024081456),(1504,1148545463832322223),(1505,1720497661725851751),(1506,9335025395928627847325),(1507,3023129),(1508,118209647976595),(1509,1148536666665402575),(1510,3547144),(1511,1139529467276443853),(1512,7674638256169058181253),(1514,4464580466589988847624),(1515,15301681193),(1516,8117540287063797440645),(1517,1585336894333083733),(1518,140204511576175),(1519,1144006672785547369),(1520,193520556802125),(1521,186931808477266),(1522,122609976574072),(1523,9335047913926496256052),(1524,8523413695430057648263),(1525,139102651064440),(1526,1612358492567167043),(1527,1612358492500041798),(1528,108206793851747159132405861),(1529,193520556802127),(1530,202317321011280),(1531,122060287959175),(1532,59243416400319521383055493),(1533,1585335794821406800),(1534,25503432811),(1535,208915733127269),(1536,229256563826780),(1537,15301812265),(1538,208915598762076),(1539,1585326998728441905),(1540,208915598639163),(1541,7674638254519052542072),(1542,1720444884831576111),(1543,841831266974935055394060419076),(1544,103366241058964),(1545,127008492937429),(1546,122060220833942),(1549,127008962560169),(1550,981899629007347752),(1551,14430150751),(1552,1135025313731870844),(1553,92369916469353),(1554,991254),(1556,18790817797),(1557,563016480653590596),(1558,4464598511778985189412),(1559,77380624540853523803013136),(1560,108211847831768195333365839),(1561,1837514832556367876),(1562,1062975420302393508),(1563,13134568226422474448964),(1564,8560329707623531487365),(1566,210015244501051),(1567,9445746396616023343249),(1568,127005942448278),(1569,1071984270166999255),(1570,13208413748962577801223),(1571,14094897809210108289103),(1572,1711436586065633325),(1573,21475876923),(1574,114861087508177387602190381),(1575,1540282755714834454),(1577,1026940575633997924),(1578,1711543788650594349),(1579,9408974522151956365502),(1580,127008023158934),(1582,14094897809208564785231),(1583,118210252128422),(1584,972895730300346391),(1585,999917878961922198),(1586,1603340298196131908),(1587,1720444884026376251),(1588,24093073512),(1589,6789212564924643917876),(1590,8043748802220791185540),(1592,981902380337037398),(1593,69827176415294),(1594,103366241099940),(1595,507926),(1596,1540300897656692758),(1597,7969961825925885624440),(1598,981897982156251301),(1599,3023169),(1600,122408425186410819356295234),(1601,119688342092277903713206338),(1602,1040432680335081607),(1603,140202162454706),(1604,140202162454709),(1605,13577366645385034596400),(1606,9408965499558397796542),(1607,1585335794821480533),(1608,1585335794821480477),(1610,53332622835720),(1611,70126220933327874010955926),(1612,6087911990265022586897),(1613,959366236432547868),(1614,7859209291242790887558),(1615,1711436585126035547),(1616,3121200),(1617,972895731106570438),(1618,118761685926095),(1619,626461136084909589234153734276),(1620,1044953874766020741),(1621,7969952822025031950483),(1622,131407076245695),(1623,9445881522747927675086),(1624,2576128492272047038839695990079494),(1625,4686036005155297280092),(1626,1720444885033402462),(1627,64382089111547529435299997),(1628,139654017458350),(1629,1026922432013565992),(1630,66526963810396),(1631,66526963794000),(1632,114907086069852),(1633,108210667240147478123102255),(1634,1468220762757849127),(1636,10134519928),(1637,1148538315999994054),(1638,14021056788618216644637),(1639,3407993),(1640,8191286718314249896081),(1641,1531279404817883141),(1642,1720444885033271343),(1643,28253823080),(1644,23690420325),(1645,544992736026804316),(1646,3088737),(1647,68010194880076613185478804),(1648,101166210342935),(1649,9445746397715736682656),(1650,38388006927213896558936144),(1651,1026943868463816800),(1652,131404995559591),(1653,631419546256495266526410383522),(1654,486445940870971409),(1655,1720444883556876350),(1656,4058752123909836505136),(1657,4612122919274464075798),(1658,810740300024455220),(1659,127008962683044),(1660,9335178527112722612397),(1661,92369111253032),(1662,972895731307823254),(1663,6678478045741919027240),(1664,7859128219301800099880),(1666,4686036005155297280085),(1667,17114833121),(1668,10810269458237556883522),(1669,125908847091925),(1670,1035920281392980070),(1671,1031448024491663570),(1672,9445872506202488479932),(1673,544992735355494422),(1674,8449437547608159789189),(1675,972895731307823239),(1676,1603340847884836900),(1677,23958855784),(1678,8120868931),(1679,1126026915805282482),(1680,990910679573217413),(1681,3547158),(1682,1531277205324726301),(1683,127008962322565),(1684,11275468849),(1685,990910679572783237),(1686,8302034753247350751377),(1688,959366236768223379),(1689,1148545463832297679),(1690,1139534415481462938),(1691,1031443076219551892),(1692,70126147096801536703266948),(1693,169331569106985),(1694,9335178530960543547549),(1695,14647165178680061501444),(1696,1062977070777933988),(1697,15237582619218283315238),(1698,2924853),(1699,972895731106570390),(1700,549493036112322610),(1701,972894631594926228),(1702,25502392427),(1703,130307430326444),(1704,9371990951566763212966),(1705,22817710147),(1706,1153045214430691535),(1707,9445881521098660233422),(1709,139102651064525),(1710,8560329700475564785799),(1711,1076480171736342663),(1712,15101255815),(1713,8302034753247350726816),(1714,1237113),(1715,1139531116745236676),(1716,990910679572709523),(1717,991280),(1718,16913375373),(1719,1031443076219043987),(1720,860289795288826018),(1721,116011228922022),(1722,4649056922773817270316),(1724,7674638247921714298889),(1725,1153061706366836926),(1726,1126017018657079459),(1727,8302034753247350751389),(1728,8302034751047790600349),(1729,138554371571901),(1730,1657385142991847465),(1731,13577272069241694453807),(1733,12618960106785448968245),(1734,8228220748206714683528),(1735,1030089729150913121985339998212),(1736,1071984270166999175),(1738,999919528296767638),(1739,140199679279254),(1741,169331569106989),(1742,140200082030758),(1744,1148557009039925461),(1745,104465954054279),(1746,3557064712),(1747,77078245408419437501218966),(1748,98967322140813),(1749,123709689569415),(1751,77380587633858430155210914),(1752,37782953658532082238308398),(1753,5192928284427833969304281311289525),(1754,8449626711987856973988),(1755,16040902799),(1756,1139532216055480440),(1757,8121024534),(1759,563017030140936221),(1760,14093884498193163231319),(1761,4686022500404198957150),(1762,995365345026842728),(1763,23958298660),(1764,101166815166614),(1765,101166815191190),(1766,14093884498193632993367),(1767,1531292599292977237),(1768,619027450555899340452879679642),(1769,193520556744781),(1770,1585336894333091927),(1773,76473782494107422701142173),(1774,193528073035870),(1775,39216871107069651019518920144064970920),(1776,138554371711148),(1777,25233924199),(1778,13208413752811003355174),(1779,1013431426018943123),(1780,123314344747336099095494722),(1781,77077138486657784109834360),(1782,1387164214124494853),(1783,1148557009174143198),(1784,1126026365982359730),(1785,1387164214124494889),(1787,188022327394323),(1788,140754603163870),(1789,21475344429),(1790,68725181407261),(1791,1148557008368713906),(1792,1657384043480211504),(1794,810733704968315012),(1795,544992736026787920),(1796,65894242622850078675615876),(1797,76771438557433324471173196),(1798,66498779337645340180627590),(1799,1148538315932745878),(1804,1720444882952806479),(1805,1139534415213011140),(1807,4464598511778850578473),(1808,61147003097275227364555517762478899266),(1809,1720444885033345118),(1810,999917878961578119),(1811,1720444884026613847),(1813,2576128491667288936085707345477676),(1814,25568985136),(1815,20670013493),(1816,9408965503957450621078),(1818,1022438075987951764),(1819,193520556818509),(1822,130857387729065),(1824,19948751844240868136501252),(1825,32038674249289998237229062),(1827,1008926177124515936),(1829,122060287959187),(1830,7969952822025636069509),(1831,1153060608667254963),(1832,8744747577974843482260),(1833,13909417055807135875151),(1834,103915929854108),(1835,125906699329705),(1836,119687567288493311217205314),(1837,9408965508355497230498),(1839,1062976521022226645),(1840,202318260559913),(1841,66527634980905),(1842,32040297760945562395926534),(1843,1720444885033345086),(1844,137454121795765),(1845,8302034753247149424800),(1848,1044962122311188615),(1849,10920940892388331929617),(1851,15385134050510213890067),(1852,1657384043480211527),(1853,7342691439533838475398),(1854,169328347815977),(1857,104465954152614),(1860,122060287959238),(1863,97318457409577),(1866,1711436585126027349),(1867,940932357460450251106844975108),(1869,33551491928950896100589612),(1870,20670881845),(1871,32946955232168386186657838),(1872,186931137445973),(1873,97020982965496406425985072),(1875,169328750534692),(1876,14093884496543895789647),(1877,1720444884831682607),(1878,262473514278206863475046973444),(1879,119688268305299409180672066),(1880,436900847076171861),(1881,210015244632123),(1882,1711436585126035507),(1883,77078245372382394145046678),(1884,841827035181132546334219354116),(1885,991273),(1887,1657384043480219689),(1888,71335072983970160288530573),(1890,8560302678877934854280),(1891,9408974522152895905982),(1892,123323420671528301392281666),(1893,1842020080779714564),(1894,208915598770235),(1896,2150098842092411620113823582699524),(1897,108310016221269),(1898,981897982156111924),(1899,104465954029703),(1900,311992929976338370547667230786),(1901,465527215438950561632823577518010874216470),(1904,9445872513899271258321),(1905,8523368653935823323305),(1907,15680304479186335432745),(1911,169333045501988),(1914,14020912673430140526628),(1916,1720444883556876379),(1917,70126184012817578937352326),(1918,8818579617206003564694),(1919,9445872513899338105005),(1920,20669964307),(1921,1657381843852976145),(1922,1062975419295539364),(1926,140200082030615),(1931,9445881522747927412910),(1938,262470492369526738817313333252),(1939,22884556819),(1940,129757741392005),(1942,1878047777414750213),(1944,229256563884124),(1946,2535563671855448907461402672087084),(1947,572025878663061589),(1948,193520556802065),(1952,468400752277356561),(1954,9408843893572164190248),(1956,2150158270771006118239079124811820),(1957,860291444757594268),(1958,111225861345967199717154864),(1959,15090823819257316753452),(1960,1139536613564719249),(1961,13577375661930608123952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2747170 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a099cdab0719 0x203c472400b8b2e 0x241414980ed0016 0xdac44641f98016) (w 0x2414353897103f2 0x23942668853031e 0x24ba0fcc00b01da 0x22ac6dd82fd01e6)) (q (w 0x22a431c87df0d92 0x2c0fc88f111fa 0x6542b287ba83f3 0x28f41448c7501b6) (w 0x3bc45d82cb1b96 0x7e4446810910a6 0x63c31c87df0dda 0x16dc0c741f98016))) (q (q (w 0x2232128c1f90a92 0x63c0fc82510b9a 0x3b400588e5099a 0x4ca128c98703f3) (w 0x108c0cf87bb00ee 0xcfc68785591ace 0x7e42c7825108ee 0x63c00588e5099a)) (q (w 0x9b40ff400b81da 0x55e07681568267 0x2a0c7c2fb1155 0x229c0ab41f980e6) (w 0x3b467381f901da 0x18c42d48ace82af 0x19f45d282b083ff 0x206c5f48a3c84a3)))) (q (q (q (w 0xa1c1528b3e8513 0x20d40ec887e86d7 0x15960e681528ab3 0x108419c828904a1) (w 0x27fc31686350c62 0xa2623b84cd1716 0x20d22bac1cd0fc1 0x28f2144c2891456)) (q (w 0x25c46d98a2106d6 0x42407784cd185e 0x1a9c2b2879c86d7 0x43c037828706d6) (w 0x36c00580ed0ab2 0xdae376815701c6 0x33ec1648adb1399 0x38c68081cd050e))) (q (q (w 0x43c03681268ab3 0x19043ef86ed169e 0xa241b585591cc2 0x1f7c3ed874d0f86) (w 0x11dc0fc800b0c82 0x95c38e412782ae 0x190c3b0818f0e36 0x85c7058a3d0cfa)) (q (w 0x19cc0ec85ed0b82 0x24ac49985530aae 0x1f543e980ef0e9a 0xa1c3208d130fbe) (w 0xe441cc8869114a 0x22b4004831d0646 0x49c41f83930642 0x55c266800b01da))))) (q (q (q (q (w 0x3a0a004c1f90526 0x14e408441278596 0x63e32087df0dda 0x35f2093c1c3024d) (w 0xce440d81770f32 0x27fc316863103fe 0x76623b85a91716 0x2c0fc818f0011)) (q (w 0x65476282768013 0x32144d8836500ee 0x29b41658127158e 0x2cc40ec80db01c6) (w 0x242c7847703f2 0x15b2004c00b02ae 0x2762093c1a50696 0xca45aa8e4706ca))) (q (q (w 0x203415084230842 0x19043ef87170266 0x21c42ae86710cd6 0x5f40ba80ed029e) (w 0xcfc2b38a4f0486 0x7e40d285450b4a 0x3b6004800b19ee 0xca46d583650705)) (q (w 0x337c6878d6701b6 0x69407684cd08ee 0x159c12185d703f2 0x33dc19f85a502ea) (w 0x2600580090a8a 0x18d469e83c504a1 0x2e5e2844f0c5a 0x17fa076c1490bb9)))) (q (q (q (w 0x9342c1814987d6 0x1a8c31680eb08de 0x11d4233414f8d42 0x263c47941578a02) (w 0x16220c7c70f0b3a 0x162a0ecc3610b52 0x21da0fccc970d36 0x23cc0c78e63131e)) (q (w 0x63e46c88fd120e 0xfd41b084751dc5 0x319419688fd17ea 0xd8403f89288487) (w 0x2fd41fa83ff1022 0x3194196824311ce 0x1f6c43b892b0f86 0x236431f8e630faa))) (q (q (w 0x90e47e8907031e 0x90c0c7859d120d 0x90e511863a831f 0x198a128c0e316c1) (w 0x6d213bc7d5126a 0xd5c3af870b1cc2 0x165c2bb8579009e 0x16d42d981fd072e)) (q (w 0x1f6c3e187d31412 0x63e0c789070c7a 0xb0a0fec98b0fd5 0x10c2144c2f90202) (w 0x138c74442a192be 0x11b41b0888c86d7 0xe4e2e086628723 0x2b321cbc4bf0891)))))) (q (q (q (q (q (w 0x30043a243998a0e 0x170c2cf86148a0f 0x15963538cae8ab3 0x13043288d0f1dc1) (w 0x34d40a38d948b07 0x160a2dac4c10a6e 0x23722c1c8cd0842 0x14cc2c1805b0b6a)) (q (w 0x31fc30b45838982 0x16c004852a8b6b 0x16de294880a8a57 0x5942c1852b1b2a) (w 0x51e2608537028e 0x14ac0a38d350b6d 0x130429b81650b06 0x14ae1378a36828f))) (q (q (w 0x103631382810819 0x1d022c1c6d9010d 0x5ec31b45b782ca 0x18416445cd82f2) (w 0x221402d88868bbb 0x2402d876e8be3 0x19ae1ad84668c0b 0x37ca2fbc4ff0bed)) (q (w 0x11d4335467194f2 0x32a4194466b89fe 0xd6c3358bf71c96 0x19ce27f84750806) (w 0x1a1e23a84ff19c5 0x1a16638805b0d09 0x163623386310b19 0x10da34dc4f9028d)))) (q (q (q (w 0x1e7c376810f004e 0x1bea35cc795130a 0xcfc78246d7898e 0x17cc1b385848db3) (w 0x40c07d83248df7 0x124e28084928e07 0x4240878045181d 0x193c355470f99a6)) (q (w 0x7c238dc67f0cfa 0xce0cf856b0066 0x18b43218b2708d1 0x47608e82f68e83) (w 0xe6a16cc2d905ed 0x13ac6ea8e370936 0x1cec17f8645188e 0x2e7a17bc7230e32))) (q (q (w 0x10dc2188045004e 0x15ea17fc109021e 0x311408680470092 0x12607089c4808f) (w 0x356213828f01a9 0x335c3f58d1b0cbd 0x244e287a0821b 0x19040a987de8e77)) (q (w 0x174a0a9c17702f2 0x2eca2e9c7230f72 0x9ac50d475f87f2 0x18841c9856e8f33) (w 0xe4e14e829902fa 0x1ee602d80091185 0x1f860bb817b0b11 0x3b52406c84706c2))))) (q (q (q (q (w 0x17c2407c5110a16 0x1c722f8c8870012 0x39e410883570ea6 0x1732408cd191ea6) (w 0x2d24346482b883e 0x193c415489f8c8a 0xb8617084f2914f 0x19a2279c5011bdd)) (q (w 0x1e2456c44f092e 0x154445648b38b2e 0x144c1d448ad865a 0x23f62ea856c9177) (w 0x24fe0bd81750676 0x2e224adc4d31ac5 0x5744b8c3ed07e2 0x262e20c843092f3))) (q (q (w 0x2ce245dc50d1175 0x5d457e498d8996 0x26be2b485df02f6 0xbe40bb817918bd) (w 0x5d410289ae9363 0x22ec23349af82f6 0x107c2398d5b06b6 0x6c00886050f42)) (q (w 0x1aac44d48bb802e 0xea426286511a16 0x146c6ad88a71176 0x4445b86050f42) (w 0xbfa44dc0170036 0x183c562852707aa 0x215c526801f0952 0x6c00886050f42)))) (q (q (q (w 0x26143ef86ed002e 0x18e43ee89930faa 0x20fc658401f8b2e 0x30c474f48a790ae) (w 0x24ac42b883f1022 0x1f0c3ee89930faa 0x22bc326864b0fb6 0x18742bb804f19de)) (q (w 0x178c50489510d16 0x165c31c87d31a86 0x1d4c39a87649023 0x24fc1d483d106ae) (w 0x15dc0278811109e 0x350c30e861f0c96 0x181442b883f0d16 0x2614008801b002e))) (q (q (w 0x1f4c4a88a090faa 0x7c2f185970c72 0xffc6e98e208e6b 0xea41ad8b850f9e) (w 0x4400d884f127e 0x204632e883f002e 0x1d7c5b5804f114d 0x139c276881117de)) (q (w 0x178c00f873509c6 0x1e8410488650bfa 0x5c00d80110c0a 0x264c3e98a090ae2) (w 0x18e43ed87c30fba 0x1214394401f8b2e 0x13c1ec83570eb2 0x20fc4b1875f16d6))))))) (q (q (q (q (q (q (w 0x129471045fd90ae 0xf4421884850a3a 0x173420984250752 0x20fc2fe884f127e) (w 0x6c00887a10cba 0x9c5ae45fd802e 0xea425283d1148a 0x104c21284310866)) (q (w 0x215c2a4893f0b9a 0x165c31c87d5130a 0x6c00886050f42 0x1cd600f864f002e) (w 0x20462bc8cc50aed 0x20442a08735109d 0x215c41f87650ea6 0x264c29283f71ba6))) (q (q (w 0x7c32785fd0fba 0x1f4c50487db0f86 0x165c31c87d5130a 0x4400d80170c0a) (w 0x26142fe85210932 0x264c3e98a090faa 0x18e43ed87c30fba 0x181400f864f0b2e)) (q (w 0x17f600b801b0022 0x291403885490ee5 0x104c4318433004e 0x11424c864f0b9a) (w 0x37a43698b5d1b76 0x26143ef86ed05fe 0x181400f8dd30faa 0x264c00b801b0022)))) (q (q (q (w 0x215c2cb86390fba 0x7e2fe85e5107e 0x20fc1788e2f1d35 0xbfc24c801f0f9a) (w 0x264c6e985fd0bca 0x1d3437686c9130a 0x18e43ef87d50fba 0x6c00888570b2e)) (q (w 0x28943e6401f802e 0x1dac2d487690ee6 0x214c302880d0b4a 0x5c008801b003e) (w 0x4445b889b108a 0x327a00fc0170036 0x2aac76345fd8936 0x190c32285ff10ca))) (q (q (w 0x17042ef8663073a 0x5ec102833f0ada 0x22dc430851b0412 0x163c00b801b0022) (w 0x8260ba89af0b4a 0x187c19687e90cc1 0x5d42538431086e 0x8243b7473582f6)) (q (w 0x1f544c289350e6a 0x21844d7858f0c72 0x6c00888b7003e 0x3cc43ea401f802e) (w 0x24d454f42098c82 0x1cd631e87d5130a 0x288200fc01f109d 0x16740a947e98596))))) (q (q (q (q (w 0x6c00888b7003e 0x2c0c6f6401f802e 0x20360c689d31256 0x35f244dc26b1585) (w 0x133c07248a78c5a 0x344407688509177 0x165c40040ed899a 0x5c00d8011116e)) (q (w 0x140c203853290a3 0x386c076869b068a 0xac40738471099a 0x440bc801b040a) (w 0xdf40f740ed82ea 0x386c39d82a503da 0x1e840bb8175099a 0x6c00888b70c0a))) (q (q (w 0xb2c157437d802e 0x3b41be840781ce 0x9bc13587cf106a 0x5d40bc885104aa) (w 0x18143d0801f1096 0x4400d8017116e 0x5ec0bb81d881db 0x4445b86050f42)) (q (w 0x54a1bec0170036 0x5c45b837d1846 0x214c0a9c0110036 0x342c3d040ed81da) (w 0x6c00888b70c0a 0x7c42584cd002e 0x35944d8874086fb 0x1f4c4a88d4f0cfa)))) (q (q (q (w 0x386c1be8a6d0c76 0xac40738471099a 0x1e840ba8179040a 0x22dc35388650c0a) (w 0x5c00f884b01da 0x1e821bec0110036 0x6c00886051056 0x9ac41a8407002e)) (q (w 0x54c3dd85971002 0x5e4076837d0cde 0x6c00b88b702ea 0x26bc53640ed8022) (w 0x1fa441a41538b1e 0x42418c80ef04d6 0x18ec3ef86ed0e9a 0x4445b80ed02a6))) (q (q (w 0x285a076c0170036 0xea21bec4b51686 0xea60b1887912b6 0xea2203c1011b2d) (w 0x140423a85cd084a 0x190c322849710ca 0x212c2e187f50cd2 0x19043ea8935003e)) (q (w 0x5c00d8011116e 0x140c0b189688753 0x21943548b83092e 0x2a9c2b645cd8cba) (w 0x256c29a85df092e 0x1f3c0b38475081e 0x213c2e6850115a6 0x1f543a689350752)))))) (q (q (q (q (q (w 0x5d410286410fbe 0x3b400f884b02f6 0x4445b865d108a 0x29ba102c0170036) (w 0x1d3463a87691362 0x2184177863d0fbe 0x22dc0768175040a 0x5d600b801b0022)) (q (w 0x168c42981d91069 0x22dc0bd81770b2e 0x5ee00b801b0022 0x5ec0ba84cf0091) (w 0x126076801f1096 0x112443c8339114d 0x59c2678477089e 0x1f7c3a68ad30f9e))) (q (q (w 0x1e43b780e10c72 0x124423860502a6 0x5c008801b116e 0x126076801f1096) (w 0x116c23e85c91db1 0x189c4a386650cc6 0x24d442b883f0c42 0x1a043e989330faa)) (q (w 0x5e418582c901de 0x22dc30288610c7a 0x6c0bb801f0022 0x1f7c3648299002e) (w 0x22dc02487cd0c7a 0x12600b801b0022 0x59424b86a9187d 0x1d3456987cf1096)))) (q (q (q (w 0x21943ea89351706 0x18f43ef801f0092 0x4445b860510c2 0x32d2076c0170036) (w 0x16dc03c84e30c06 0x198c24b80ed108a 0x219435486451706 0x254456987cf0092)) (q (w 0x1f543e9874d126a 0x7c425863d0fbe 0x4445b860510c2 0x22aa00fc0170036) (w 0x22dc00f87a102f6 0x26c400b801b0022 0x4400b801f0f42 0x103c57c40118036))) (q (q (w 0x7e08082e8802f 0x393c33f85ed14a5 0x3b628a846e8093 0x55a0a9c49f0cc9) (w 0x5d60088329064e 0xca4193847308d5 0x163c51c41798022 0x33644fb8c530c82)) (q (w 0x138c3b78c8f0f2e 0xc94195846f02f2 0x391c3c88329064e 0xe9c1cf83a302ea) (w 0x22dc32e81010022 0x5ee1438dfe82eb 0xca40bd81750f21 0x314a102c0110656))))) (q (q (q (q (w 0xa6c3b487bb150e 0x274c2d185970b3a 0x9f408486e51b76 0xca4192832b0c6e) (w 0x441d3839f0746 0x22dc10287cd0c9e 0x3b407781750f22 0x3b60088329064e)) (q (w 0x4419483271031 0x816396815482eb 0x14945ed83a987ee 0x1f743a689931ba6) (w 0x5e43b7863d0fbe 0x40423785031c8e 0xe9c18d876702ea 0xca41cf83a3064e))) (q (q (w 0x22dc076879d0022 0x1614126860081db 0x1d4c40841758b12 0x314a2e6c76502f3) (w 0x19be2c7859d1472 0x34da34dc08d0275 0x343c267847701ca 0x22dc2d180790ede)) (q (w 0xe8c0768c710652 0x1cee00883a7073e 0x1daa3a0c40f0f9d 0x1cee149873b1082) (w 0x1e5e3c886051079 0xe8c0768c710e76 0x1cee00883a7073e 0x111a3f4c5c31c3d)))) (q (q (q (w 0x1e43b78329064a 0xe8c0768c710b46 0x206600883a7073e 0x8223f4c5a30fd1) (w 0x31c430287910b46 0xe9c1cf83a301da 0x3a742b642098022 0x1fa462982090b82)) (q (w 0x1f7c36487910656 0x206424b83250c0a 0x31c445b85a30c76 0xe9c1cf83a301da) (w 0x3ad414d42098022 0x24d43ef86c9092e 0x1e442d1863b0faa 0xe8c0768c710c0a))) (q (q (w 0x22dc00883a7073e 0x20dc3f4876a9033 0x18143c883291032 0x3b463880790ede) (w 0xe8c1d388b70b46 0x1f3a40cc011073e 0x35b41108f39156e 0x13841bf83810bbe)) (q (w 0x20dc517856d092e 0xcac0be818518a6 0x391c3028329064a 0x264c03c876f0e76) (w 0x3b4638863b0fba 0x441d3839f0746 0x20ae10488b70b46 0x86c1bf8381156d)))))))) (q (q (q (q (q (q (q (w 0x28e427081a7044a 0x170c62988370ada 0x4cc40c87cf0b82 0xca4192832b1056) (w 0x1e4439d81d10526 0x1c5c03c876f0c0a 0x3b4638863b0fbe 0xe9c10488b70b46)) (q (w 0x896008839f0746 0x15b4046821b156d 0x88455b473b9bbe 0xe0439d85df1ada) (w 0x1f3c6298a3906fe 0x110c07288430fd2 0x1f7c3768209044a 0x1e431d87910ede))) (q (q (w 0x74445b86050b46 0x31c419483250656 0xe7c1d183a701da 0x22da104c2930022) (w 0xcac2d58a390c0a 0xe060788e40844b 0x15045ae8109008e 0x1fa627489b68e77)) (q (w 0x149424d825f04ce 0xffc79c83fb0c36 0x12ac24d87e884bf 0x186c7038525046e) (w 0x21439d42678c26 0xfd449487bb0a82 0x1f7c3768327064a 0x1fc3e98a091256)))) (q (q (q (w 0x24d4766825f0f9e 0x264c3ed87c30faa 0x1e442e1863f0fba 0x3b4638859d0c0a) (w 0xe8c1d387670636 0x8243b48011073e 0x186c626826684bf 0x24ac18d876704be)) (q (w 0x1f6c3e187dd1326 0x18fc3ea89351d9a 0x18143c885c30b3a 0xe7c1d180ed18e2) (w 0x97e7238011074e 0xe8c1d38477116e 0x111c133c011073e 0xca419282250ed6))) (q (q (w 0xe8c1d380ed18e2 0x8243b48011073e 0xe7c1d1825e844b 0x104212fc011074e) (w 0xfee1c1838900fe 0x22dc2d5825f0ed5 0xe8c193832507f6 0x8243b48011073e)) (q (w 0xca4192844b1176 0x89600882250526 0x181412fc5ab1471 0x89413388b718a6) (w 0x3b463883250656 0x441cf83a3074e 0x2112c2090ed2 0x1d9c19588b70cde))))) (q (q (q (q (w 0x1a143b78c71064a 0xe8c1cf83a701da 0x89410487690022 0x12bc64d844c8003) (w 0x289c3b54209892e 0x1f5449a8a39044b 0x11dc72383290412 0x18e43b381070ede)) (q (w 0xc9400087cd0cde 0x31c430287910656 0xe8c1d388b701da 0x892133c011073e) (w 0x24d410482670b56 0x11dc31c8e470faa 0x41c3b787910652 0xc9445b86050cde))) (q (q (w 0xe8c0768c710656 0x1d9c00883a7073e 0x314a112c0010f9a 0x18e43ea8c0104be) (w 0x1dbc1128447092e 0x18143378791020e 0xc943b3832b116e 0xe9c0768c710652)) (q (w 0x4008839f0746 0x1bc3a08384820f 0x3842708b5d00ca 0xc9c19283a70896) (w 0x1dbc3b48329073e 0x23d4351422580f2 0x1e7427182f905ee 0x30242908c55062e)))) (q (q (q (w 0x391c356826b1baa 0x31c418d876708ee 0xe7c1d183a701da 0x197408387690022) (w 0x1f4c4a887df0e9a 0x1f3411287dd1326 0x1dbc32e81070002 0xe8c0768c7100f2)) (q (w 0x89600883a7073e 0x97e1fb84e51e49 0x381c290860f1b76 0x20dc7238c9b1852) (w 0x1bb44c982251a1e 0xc6c3b387df0fba 0x1da400087cd0652 0x31c403c876f020e))) (q (q (w 0xc9451c85a501da 0xe8c1d3832b0cba 0x1f5449a8011073e 0x190c73442258c7e) (w 0x24d4112876b14fe 0xca4195863f0faa 0x20f400087cd0022 0x441cf83a3074e)) (q (w 0x82423b8e46844b 0x22dc03c876f088e 0xca41928225092e 0xe8c1d380ed18e2) (w 0x43e68011073e 0xe9c0768c710f2e 0x6008839f0746 0x1da400085a31079)))))) (q (q (q (q (q (w 0xe7c1d183a7020e 0x18845a040018022 0x51e3538146820f 0x2ffa104c40b070d) (w 0x330a112c7d5126a 0x2133c541115e 0x36ac00e82f78026 0x1d459e431b8812)) (q (w 0xe9e2838a2a8657 0xfee334896d1455 0x10464e989351de9 0x2cd2283c4ab0a4d) (w 0x18843fa4605807e 0x1e9c36487ed052e 0xa5e2e18d190f52 0x28e2337c0f91099))) (q (q (w 0x3634236473b8996 0x2e6433789548e83 0x11cc20f89a1097e 0x1dae31e89148ecf) (w 0x85610a8c610211 0x225c06d879d06c6 0x264c3b388ef053a 0x1f7c3ee86ed0d92)) (q (w 0xcfc239817d0ed6 0x234442f803b1a16 0x12241f483448ecf 0x1dae20f872508d6) (w 0x1e5e1f583ef08d9 0x1e9e26c84c70025 0x181426584bf0025 0x1eee01d844a8f53)))) (q (q (q (w 0x1f3e0778ba31b75 0x21fc22887730355 0xfc58047e98ece 0x23443f484730076) (w 0x1eee20f87ba8077 0x13fc1b447e988e2 0x12fc06d8b990f3a 0x6ac223844b0996)) (q (w 0xda6238841f0fd2 0x11c406d89a50f39 0x23bc1b4803f0356 0x1d9c48a87cf0076) (w 0x255463e41ab91a2 0x6ac2248d4b097e 0xec477847106d2 0x234420f89150f9e))) (q (q (w 0x1b1431d403b8ece 0x155c49587d51336 0x266c48286c50a82 0xcb447d841f02fa) (w 0x1d9c239803f0cde 0x112a01fc91511a2 0xe2403b879d163a 0x6ae20f83610b52)) (q (w 0xda648b85c31859 0x1f7437689930429 0x23bc636863b0fbe 0xda470d8d67179e) (w 0x21943dd81ab120a 0x252c47d841f02fa 0x24543b3803b007e 0xee468847311a2))))) (q (q (q (q (w 0x32aa01fc2131ad5 0x1d41c341ab8846 0x172c334421586ca 0x219406d873c86d3) (w 0x170c48b44718596 0xec47088d10012 0x8e410044ff922a 0x243c0ee831705a2)) (q (w 0x1c5c3a6826b02fa 0x24542d1863d0fbe 0x18f43ea893514ee 0x23844688009122e) (w 0xb4631089150076 0x19be18c8d750625 0x67444b827f007e 0x13fc47d82d110fe))) (q (q (w 0x18f43ef874d121e 0x24d43108663122a 0x2448b863d0faa 0x245401d88e111a2) (w 0x32dc1988dca85a3 0x245227fc2cb0336 0x219427f473d9ad6 0x9ac43f44ff850e)) (q (w 0x225c27f873d0ecf 0x23440be82d11386 0xb6469844ff922a 0x11c4198879d03f6) (w 0xb2c0ca819b1b46 0x13fc18982f90ece 0xb444e188970e7a 0x5f431e87df0e9a)))) (q (q (q (w 0x234401d88e10012 0xbd40a2403b922a 0x13e46ca4145827a 0xb4649a839283f7) (w 0xb663ef87d50d92 0x112217ac0610715 0x133c7354331898e 0x108c06d84488727)) (q (w 0x1e7c474879488e3 0x1a41db878889f3 0x43c09484370186 0x1b844f781091852) (w 0xe9427044ff8dd6 0x1fc402473d873a 0x31b41ad80128ecf 0x1f3414885ae8f13))) (q (q (w 0x349c0e288bf03b2 0x250467a89a70a8a 0xef476a41c58b1e 0x222a148c48907ca) (w 0x53429d45af8db2 0x320c77c47978f2e 0x1d4e3ac87530e52 0x6bc1a789f10591)) (q (w 0x17323cec5790aee 0x1c722e6cdd31862 0xd9c651417982f2 0x1eee00680e486cf) (w 0x1f3e08180fb0f99 0x1f323f4c4b507f5 0x18c452d48199952 0x84468c482b88de))))))) (q (q (q (q (q (q (w 0x30da41fc5c71ea6 0x211e2e188458b22 0x2232426c4a71d61 0x213e1a7836117de) (w 0x39ca428c3f709ed 0x1d4c408485384da 0x215e50489510ea7 0x18da432c11902b5)) (q (w 0x3242348879891a 0x33431b40c9818a 0x1124225848b0ed6 0x3362a2841f0192) (w 0x304c1b082910705 0x1dae57f85268523 0xcfc6858291134d 0xa4623989410b1e))) (q (q (w 0x345a007c00f0199 0x122460940cd86da 0x3c06687cd1a42 0x159a007c41f1072) (w 0xd1422383c90b4a 0x151420f800f1daa 0x3e239841f06ce 0x113a066c80f08d1)) (q (w 0x67c18f434586f6 0xdee1fa8e0686cf 0x33020e2c1c50be1 0x2012453c889092e) (w 0x229e453840f0a52 0x3b52457c6451681 0x1a9245dc4031636 0x250c49844a18942)))) (q (q (q (w 0x23d669187f091d3 0xf8e1f383e311d1 0x219a474c06b021d 0x229c449490f9456) (w 0x17042e185ae914f 0x20142e1852a8b5f 0xfd4687840f1116 0x16e2295c597114e)) (q (w 0x16e62f18a0912a2 0x1f7c376888f05fd 0x3b52494c7d5130a 0x224a498c50d0a26) (w 0x14fc3c641c5838a 0x267c458478d8c46 0x3e4000493f8bc2 0xe2c654846d00ea))) (q (q (w 0x342a4a1c8930be2 0x251e44985f117ce 0x188c4a5c51d0861 0x25a66e985cd1c42) (w 0x173430e8c470d16 0xf4410245cd97b6 0xd842a285a502ea 0x1a045ed85cd111a)) (q (w 0x1524228888f1102 0x1f544c287df0e9a 0x1f0c3e989511412 0x1f744c98dd30fb6) (w 0x11cc44281c50c82 0x224c2f884751112 0x349c00049a58cba 0x383c15e8636935f))))) (q (q (q (q (w 0x293c4d8ced5084a 0x15142d285890be6 0x224c2f88361133e 0x193c4d849bf8c9e) (w 0x11ba4d8c8930be2 0xca24e1c635057a 0x70405b856b0072 0xb340f381e503d2)) (q (w 0xe66db86970586 0x80c45f809b039d 0x7a63278e5b07e6 0xc0c24b85d71055) (w 0x93401c8f171b5e 0x18dc213846103d2 0x24a201cc64f1386 0xe20f4c81f0952))) (q (q (w 0x188c1a789b1080a 0x20e40d785790afa 0x1f4c50487d5130a 0x218c4028473110a) (w 0x26fc44681c50c82 0x224c2f88a4f101e 0x17c201cc9a5112e 0xc0a230c8930202)) (q (w 0x283416482cd117e 0x20e4230846f0c6a 0x224c2f88a4f101e 0x20ae01c89a5112e) (w 0x9ac653803310cd 0x125430a80d104aa 0x159c31b878d0b82 0x117c3c485771aae)))) (q (q (q (w 0xd3c1ad836306e6 0x293c40780391056 0x261423988851072 0x1f0c3e98a090faa) (w 0x17c40e286410fb6 0x225c4df888d0c9e 0x1d8a019c893134a 0x14fc2bb834f0a2a)) (q (w 0x19043e98a090c62 0x26fc44681c50be2 0xe644989a5112e 0xe401985ab121d) (w 0x71432087df0e9a 0x126427b40339126 0x2e443058e070a4a 0x3d4440786a505f2))) (q (q (w 0x179443181e9100a 0x267c44b888d0c9e 0x374c01985e1127e 0x221432087dd1326) (w 0x220423a84731112 0x7142f88451111e 0x2aac35240339126 0x264c327852509c6)) (q (w 0xc6201cc6390fba 0x13cc44480390c16 0x1f7c3a6893f112e 0x7142f885e10c72) (w 0x2f2c5f340399126 0x224c2f8841f1a16 0xfdc4b440d18066 0x132440f8ac51c0e)))))) (q (q (q (q (q (w 0x1144447888108f6 0x221401c85490be2 0x1f4c50487d5130a 0x1f6c3e187dd1326) (w 0x26fc44680d10c76 0x125c0e2865d1126 0x381c1fb892888bf 0x125c22f8ed50756)) (q (w 0x714068863b110a 0xcc44985f11796 0x138c7a586a488bf 0x207c1e78ac50452) (w 0xcec7a8840b0cfa 0x264c442864f0baa 0x224c068863b0fba 0xaec31b4229838a))) (q (q (w 0x119c1a785770a7e 0x8a440780cd0d4a 0x17c401c803308be 0x218c40287d31412) (w 0x26fc446863b0c9e 0x2e12114c1c51126 0x20e44078ed50f12 0x10940e28863100a)) (q (w 0xaee44985f10452 0x3d44305ca6b103d 0x221411484130576 0x218c40287d5130a) (w 0x71444980d10c76 0x125c750845e8453 0x18ec3ea8985110a 0xaee0e2889301a2)))) (q (q (q (w 0x1ec7128e4b0001 0x218c40280330be2 0x1eda22fc1c51126 0x18541fc83f7007e) (w 0x11ec433826b1b0a 0xe141c687890b56 0xcc2a488391102 0x18ec3ed87c30072)) (q (w 0x17c4407845f038a 0xdec22fc65d1126 0x2614442842f065a 0x714068863b0faa) (w 0xd3c2bb437b9126 0x1e36209862308ce 0xaec41c8aaf0f11 0x1e341bd84a9103e))) (q (q (w 0x18ec3e98a09101e 0xcc01c89bf111a 0x221444985f1038a 0x158438d482b81a2) (w 0x17e422f894314a6 0x20ac6658ed5080a 0x1e341bd84a9103e 0xe40198839101e)) (q (w 0x1f4c50488850be2 0x18ec43188050a36 0x224c4df888d01a2 0xdee15d8229038a) (w 0x3d442ff8e550cf9 0xaec1bd839d0baa 0x193c43188050452 0x8a60e28893137e))))) (q (q (q (q (w 0x32b42fb878d17c5 0x13cc24986a70a02 0xe401982291112 0x1f544c288850be2) (w 0x34431d87d31412 0x71444989bf111a 0x1694126858881a3 0x17ec30083610a8a)) (q (w 0x264c3e185cc8453 0x1f6c4c28a0912a2 0x18e43ea87d30fba 0xd844a3888d110a) (w 0x1144447888106b6 0xe42a481c50be2 0x197444980d1112e 0x13b41dc8e208577))) (q (q (w 0x381c292861309ce 0x17c21bdc8931102 0x8121b5c89306d6 0xfdc1b5868b0c96) (w 0x264c3e1837b07f2 0x1f743ed874d12a2 0xaec32087df0fa6 0x71444788811112)) (q (w 0x225c01c80330a92 0xaee32e889301a2 0x140c080879d0721 0x1a4434582f90c3a) (w 0x4046318c5e86d7 0x16e42be82f9035e 0x28241a78361111a 0x25441b584e31d12)))) (q (q (q (w 0xaec31c87d31412 0xcc01c80d1112e 0xce0e288930be2 0xe64498e890be1) (w 0x374c068cc8102a9 0x1f7c3ee874d1326 0x11cc31c8889110a 0x223c440803908ea)) (q (w 0x138c44981c50be2 0xdae634884e8577 0x222c0e285f10576 0x17c215dc8930066) (w 0xcc44581c506d6 0x7ac166436b9126 0xb0c62f817506f7 0x11ac28986350c62))) (q (q (w 0x1a4408082f90072 0xdac31d87d312a2 0x17c415d81c50d02 0xea429240399126) (w 0x2db401c84751112 0x223c4408c59110a 0x26143ef874d1116 0x1f744c987d51256)) (q (w 0x1a2c325861f0c3a 0x18ec3e989510202 0x17c415d8033038a 0x74416640399126) (w 0x6bc02782c71c86 0x22346f28577107e 0xbf430e81010072 0x1a443458c3d05f2))))))))) (q (q (q (q (q (q (q (q (w 0x24ac50489510f86 0x18ec3ea87d30fb6 0x222c0e285f1111e 0xe615d88930066) (w 0x22246e98bdb0409 0x1d342f4888f1102 0x18ec3ee89930fbe 0x22c462c8885038a)) (q (w 0x81644985f10072 0xd841028475140d 0x224c2f880391162 0xe644985f10202) (w 0x81644981c51001 0x107c2398d5b0199 0x7c215dc8930be2 0x258c0d786070ba2))) (q (q (w 0xd8444685410af6 0x3342378377069e 0xcc44581c5101e 0x224c2f88039112e) (w 0x219c03f825508c2 0x336137880504d6 0x37421b5c5010ac9 0x2ec529808d025a)) (q (w 0x25c42fc81e9016e 0x109476a83d1080a 0x203c06686a50c6a 0xaec442864f1072) (w 0x28243ea892b08c2 0x219c03f82550fa6 0x2224137880504d6 0x225c44985f10926)))) (q (q (q (w 0x23c55b40cd8072 0x222403f84130c16 0x258c446412d8816 0x1a941a783610bc2) (w 0x334096851508de 0xbe424988891ba6 0x9ac40288671156 0x264c102825504de)) (q (w 0x1f4c3ee89851412 0x222c0e286410faa 0x193c44985f10066 0x225c23082bb110a) (w 0x22423c40338072 0x7e0b0801e8073 0x33614780fb0589 0xcfc21180d90899))) (q (q (w 0x7164d98612825b 0x22520f4c649136d 0xfc44842058066 0x336c24d872d0cc6) (w 0x220423484e30d1e 0x19141d5841f111e 0x1f4c4a887d5126a 0x224c14888890c72)) (q (w 0x1f744a88993188e 0xa4432286390fa6 0x268410288931112 0x224c1488173083e) (w 0xe4600a87ba8577 0xa446dd80ef15ed 0x39ec24a42919126 0x24c414843a9888e))))) (q (q (q (q (w 0x2e2148c4730576 0x19546ab40b98132 0x36bc1278a328577 0x1a9222fc64f0d42) (w 0x24d432f446188c6 0x93c30044639256 0xd043818c5888d7 0x22441dc872c8ac3)) (q (w 0x1a34331866509e2 0x25443f88e27196a 0x1596322872f0d92 0x31401780510edd) (w 0x174627589768b9b 0x87616b821d1ae1 0xf3a195c40b0655 0x16fc62f45f79d82))) (q (q (w 0x11a42368635069e 0x22c1e745bf8202 0x2444c408b868e 0xd9473845fb9172) (w 0x68c6f0844c8c17 0x33dc21180db0ace 0x182c5928791067e 0x2eac621444d8a8a)) (q (w 0x28143ed88df0f86 0x244c13585a30c82 0x17041158e5710fa 0x68c2b58569065a) (w 0x169422688cf0a8a 0xc0c2358586889b 0xa1c17182ad056a 0xab415c86c08cbf)))) (q (q (q (w 0x93c164468f850e 0x197a0b8c1c902e2 0x162416483eb05ae 0x81c00d82870a8a) (w 0x32c21384230c5a 0xad4156465f819e 0x1c1a15ac28705ae 0xb8c49082e70546)) (q (w 0x108c31682070a8a 0x161a16bc0cf084e 0x32c16b82b50cbe 0x29c46a842b58a8a) (w 0x151414382b50c6e 0xb5e103820b0036 0x31449082a70e0d 0xb6c16e82d70d1e))) (q (q (w 0xad431b82df0ca6 0x81e1438545040e 0xad61d28d330cb5 0x21ea13bc2770c81) (w 0xb5e466882f0fd2 0x1f54257893514cd 0x18f45ef8b710aba 0xdc429982d704ee)) (q (w 0x1954354817506e6 0xad400e848b091a 0x32c22686370c86 0x8ac15880d701b6) (w 0x15ac2b483c50b82 0x72410681a310aa 0x6c14385450386 0x1a642354277840e)))))) (q (q (q (q (q (w 0x31406582c90c6e 0x161c2c483eb050e 0xac2062c54504ee 0x9de0d185690456) (w 0x9dc10680f702e1 0x151400d8207018a 0x7341d140c5850e 0x2c94594858902ea)) (q (w 0x81e06282870a8a 0x1e8215ac5450c15 0x31415a876f04c6 0x15141038b250596) (w 0x98e5928326840f 0x161c2c28177039a 0x37420bbc0c50a8a 0x17d418180d3147a))) (q (q (w 0x21541038dff0c9e 0x34e0bb82870a8a 0x28e42b4860b1541 0x18dc21583a10bbe) (w 0x314143854514e2 0x182c19240d381a6 0x68c13b856b007a 0x5de06282870a8a)) (q (w 0x81e24b84e30b6d 0xad419383a302e9 0x5dc06980c50a8a 0x98a069c545164a) (w 0x7240b8858900be 0x314143854501a6 0x2b9419240d38022 0xc9c0d281758ad6)))) (q (q (q (w 0x15142c38585039a 0x98e0698011018a 0x5d60ba81a50001 0x68c13b84410ad5) (w 0x2cac34c83030c6e 0x162402f81710592 0xa1c2a28175039a 0x98c0698011018a)) (q (w 0x5c61b68e7081a7 0xac42b482e70bbd 0xc9401e8aa10692 0x288c533403d8a8a) (w 0x69407642638c7a 0x5dc106803d0ad6 0xa1c2c487e10392 0x15140698171018a))) (q (q (w 0x29a201ec0d306c2 0xd2447e40c5884a 0x15b2069c1a50026 0xf20b8c1a50692) (w 0x25c13a403d8b4a 0x68c17682b0812f 0x974132820082ef 0xad60d18db484ef)) (q (w 0x37606b80dd0001 0xb5e436805b10dd 0x221a16dcdfd0d8d 0xb76442889300f2) (w 0xb7e466805b11b9 0xf341e383c10bed 0x82c32d42e38796 0xa1c166420b9656))))) (q (q (q (q (w 0x268a173c2c9058e 0x27421a4c4bf0996 0x210447b428d851a 0x159c1e48a3886db) (w 0x8d41d889b686e3 0x302418c83130cd2 0x30ac44a43a398aa 0xe8428c43c19116)) (q (w 0x2d3c35a43c5873a 0x195c67543c79852 0x1a9c22f43cb8c56 0x12fc265883c8857) (w 0x11362cb8d0c8883 0x20b222fc5a71871 0x13ec0a3448b8a06 0x123623b89a0828f))) (q (q (w 0xf8a00bc165002d 0x145c4bc43e38a22 0x14662d885d289f7 0xba22aec4091175) (w 0x9a47a042e982c2 0x11e2c980468b0b 0x21f21d1cc050745 0x165c48145938b46)) (q (w 0x42c4848a028b4f 0x10c41d987df0dda 0x105431e87d5130a 0xf64522410b940a) (w 0x280c08589250006 0x42e31e87d31266 0x1e42c78ed305b1 0xf467a45d38c7a)))) (q (q (q (w 0x113402d85930ba6 0x5122c9c0791662 0x169a0a2cd6d1ca2 0x1e402d89c7007a) (w 0x18de6cb86668ba7 0x3cc07885ef04fa 0x70c1a7845b01de 0x15242e988951836)) (q (w 0x1e445c89c70b4e 0x1f4c49987d5082a 0x42a13ec05b0c7a 0xecc2a7840d01e6) (w 0x2ff414e8299140a 0x1e468e8a950302 0x1f5449a87df0d92 0x164c13e805b0c7a))) (q (q (w 0x309429c89868303 0x1e42c981811282 0x12141d9810a881b 0x10544928a050862) (w 0x1f4c49987d5130a 0x42e20685490c7a 0xde41728b2301b9 0x269c0ce8e570596)) (q (w 0xde6008858f0556 0x26ba242c1c30c6d 0x15143058485051e 0x2c2c08580ef06f2) (w 0x1f544c280790b1e 0x6042c9827d0c7a 0x1f5449a8bfd081a 0xc0a085c05b0c7a))))))) (q (q (q (q (q (q (w 0x11f433241818022 0x1404215427d8c8e 0x103602d88c486f3 0x121627585e312e9) (w 0x264229cc64514fd 0xcaa2a7c5450b4a 0x3646b4432b811e 0x16c00488c68b27)) (q (w 0x7561ec81d48ba7 0x67c1a58e350ad5 0x21f4004886c8697 0xe0c1e1834c8bdf) (w 0x18de2cc8b728787 0x125232bc95b0f11 0x343a32dc1190986 0x174232fc421097e))) (q (q (w 0x199e37186ed0f3e 0x822347c10b1225 0x46425042098676 0x14343b144a18caa) (w 0xfdc3b24699884a 0xcec47f85668d83 0x1c1e72c83da8d8f 0x2a3b7c2870589)) (q (w 0x136c17786ab08ee 0x5e2005c0e11392 0x33a423041799d66 0x1e363218df888c3) (w 0x1e4608487c7021d 0x13941cd8bb10a0d 0x3352283cec909d2 0x33d4320479d89d6)))) (q (q (q (w 0x1f1e4d3863a8f77 0x151467b8baf0b0d 0x218c40247e18b4a 0xb7423b8533081e) (w 0x103c696480f88a2 0x1d3456988051057 0x20b623b863b0fbe 0x213e17d8e2d1d99)) (q (w 0x1552393c7271739 0x1874323823d13f6 0x1d3476687f50622 0x9ac2ac83d70fbe) (w 0x1f6c3e18ebf04f6 0x1f5449589350b86 0x167c102863b0b3e 0x8f64498881111e))) (q (q (w 0x9ee30d8bb50f91 0x1c844db87551d2d 0x6c42bc43d7875a 0x8f444541b18bce) (w 0x21560e3820c8ab3 0x22ee30e853f151d 0x3122388c7110265 0x174245fc2611942)) (q (w 0x23f63a1874b1326 0x1df23cdc4af0f35 0x24da47fc4e50836 0x225a484c3f90b92) (w 0x24f4164485b90b6 0x12343d48d38921f 0xcfc2d28a39073a 0x8f4445854519ee))))) (q (q (q (q (w 0x1f32246c47710ce 0x197c305820b15de 0x151471e845f1836 0x89431c47a98b52) (w 0x12343d4888b1282 0x216c444810b110a 0x224c44b8073112a 0x32d425382e0891b)) (q (w 0x24d44a885391d2a 0x26e472987d50fa6 0x19142f085c30c72 0x22544f2888b1282) (w 0xcc1b0898f0b52 0xa444428881111e 0x225c2468893110e 0x86c6bc88048c73))) (q (q (w 0x36a45de813303be 0x298a0efc86702fa 0x77c2b4421b8b82 0x86c4498cf51472) (w 0x24d43ef87170cba 0x224c67a863f0faa 0x32e41f88205073a 0x6bc0e485810c02)) (q (w 0x153c44b86390a8a 0x267c445848d110e 0x77e24688871116 0x11d42ae8b1f1031) (w 0x219c11e81de8437 0xd840fc41df8c72 0xa3c07b8d9683f3 0x365a1f8c1c303be)))) (q (q (q (w 0x70c2d4860b0c66 0x224a246c0fd03be 0x1784487455d9b76 0x1f0c18b861505f2) (w 0x1f7c3ed80ef0e9a 0x25042e186410aba 0x9541108f291116 0x1f340cb807d03e2)) (q (w 0x16a40e183f1091a 0xfc64498033112a 0x138c246c45d110d 0x1d6c72d834f06c2) (w 0x15760ef88390bea 0x138c232834f0919 0x3bc1e58e5b13ca 0x70c2d489e10592))) (q (q (w 0x77c41c83f10606 0x201401b814a88cb 0x95413783f503e2 0x222c2e186150c26) (w 0xf5a0a5c2dd08be 0x154c1fb826504ba 0x170c44486150c26 0xd8429f888b0436)) (q (w 0x17840a581d9131e 0x157410682cf08ca 0x24ac49a89330f86 0x19043ea87d30fb6) (w 0xcc44a8881111e 0xb2407783cb1126 0xc0c0e185a913c2 0x340ef883907e2)))))) (q (q (q (q (q (w 0x22120a5c07d0042 0x117c1a788871406 0x3bc4498c1b131e 0x70c2d489e10592) (w 0x77c41c83f10606 0x1f340678d1e83b3 0xb241e587b103b2 0xc0c0e185a913c2)) (q (w 0x33e0ef883907e2 0x954137876703e1 0x170c0a58615035a 0x1784067888b1282) (w 0x1f6c49987c308ca 0x16a40e1863d0fa6 0xfc44498033112a 0x52e07586a4819f))) (q (q (w 0x6b6067823d10cd 0x7661068a7114b1 0xb3e0678cf51125 0xcfc3f08bad0acd) (w 0xb3c16e826b0b4a 0x1f7c3ed87170f86 0x224c06788670c7a 0x6b60d6888b0a8a)) (q (w 0x3e433800f0ab1 0x1ec10486991da9 0x15146998f39100a 0x169410d888903be) (w 0x33c433823d1116 0x1eec66e8361001a 0x169410d8889094e 0xd8444a823d1116)))) (q (q (q (w 0x33c43388930066 0x1ab2104c885001a 0x3c104421b8c9e 0x1ab2007c0cf035a) (w 0x2222067c51b0066 0x53c067820988ea 0x1f3c0ef88390e4a 0x77c28a81ad001e)) (q (w 0x3e0ef830b035a 0x7544458f351175 0x7942be8de50af2 0xb0c0d782cd03d6) (w 0x29dc17c82fd0592 0x22c43228e671d66 0x1f5449a8881111e 0x18f43e989511412))) (q (q (w 0x269c16e8101111a 0x8142168893001e 0x58c35640cf8c6a 0xc2c28a86a11b4e) (w 0x40431680cf112e 0x207c32e842d05ba 0x3c4d3820506fa 0x11d435640cf9126)) (q (w 0xc2c28a8469029e 0x320410441ad8202 0x29dc4dc889108d2 0x388c3228e6709c6) (w 0x33c0d688971162 0xb7408082050cba 0x1f4c49a8951134e 0x223c216863d0faa))))) (q (q (q (q (w 0x224c007888d1102 0x221c6e2880e819f 0x221414885f1112a 0x138c6e141ad9126) (w 0x2254322888d035a 0xa442f886a9134e 0x6b63408893110a 0x224c6e689670f8d)) (q (w 0x6b444441df9162 0x17c444a888703be 0x3c44988850522 0x58477e41ad819e) (w 0xffc35688050d46 0xe8c70341df9112 0x24d43ef874d1102 0xcc44a863d0faa))) (q (q (w 0x221c27284e91126 0x33c44288971742 0x22043c841eb9112 0x224c31e87df0dda) (w 0x6b444b8ba1110e 0x184a102c0cf110a 0x178463581e50b5e 0x1a84351862f01d6)) (q (w 0xe6c10288670d5a 0x223c0f584ab0a3a 0x18f43ed87c31102 0xc2c4498033112a) (w 0x2e8444384e509d2 0x33c44281ad112e 0x3c44685971112 0x77c40f41eb9126)))) (q (q (q (w 0x264c0f58c910a4a 0xcc44a863d0fba 0x3c444830b1126 0x1f320efc1ad112e) (w 0x201401081610656 0x2bc428383ff0d7e 0x32442928ed5103e 0x145c287816d05aa)) (q (w 0x220444781df09c6 0x1f744c987d31266 0x223401988950c7a 0x22245d088871126) (w 0x22140d68897001e 0x30944494033819e 0x12bc1d1852683bf 0xcc07781de83d7))) (q (q (w 0x77e266842a8067 0x125c6048c550cdd 0x24d43ef874d111e 0x77c44a863d0faa) (w 0x6b444b803309c6 0x224c41c80cf110a 0x30ac1968446840b 0x814687888b0a82)) (q (w 0x138c0ef889508ee 0x22140d688970066 0x3c4468839019e 0x122c44241df9126) (w 0x52a102c033019e 0x15dc2bd85e1035e 0xc2c31189a70297 0x223422e845701de)))))))) (q (q (q (q (q (w 0x224a104c893001e 0x2ac41c2423d934e 0x11dc687833f114e 0xe140328b5c8523) (w 0x8241a7823d08ee 0x221c3e989331412 0x18f40d6889703be 0xcc449800f040a)) (q (w 0x224a167c0cf110a 0xb7644585410782 0xb74196852b059d 0x2214104834f0522) (w 0xcc0d68897019e 0x1f7c376888703be 0x18f43e98a091266 0x223410285f1112a))) (q (q (w 0x225c2848893001e 0x16b20d6c033035a 0x20b20efc385067e 0x1f341a08385114e) (w 0x1164271842301fa 0x116c1a7823d08ee 0x3bc31e87d31266 0x6b4209841f110e)) (q (w 0x3c06788851126 0x1f7c37680ef15c2 0x2cca102c8930c7a 0x826006807d059a) (w 0x1dc02982cd1419 0x3c41c82090f9a 0x33c44281ad0846 0x77c1c54209840a)))) (q (q (q (w 0x18d441c82cd1652 0x36ac1048477001e 0x6b421084230f9a 0x19b20efc0cf110a) (w 0x18d43e681df0382 0x18f43ef874d0846 0x22141028893035a 0xdec16141df819e)) (q (w 0x3bec18982f90592 0x8240ef800d0682 0x1f7c3a6863508ee 0x6b420f800f0c7a) (w 0x81444980cf110a 0xec4330400f8066 0x1182019c4ab0a3e 0x8b45ac40cf8c5e))) (q (q (w 0x77e2108448835b 0x81628481630725 0x195a104c3a50575 0x1841c4422d88ea) (w 0x147328df680c3 0x8f6004840c800b 0x1a341ef8eab136d 0x58419542919246)) (q (w 0xb3e178816a8577 0xe22003c0071169 0x2cdc58742dd8ac2 0xdee451800e8657) (w 0xe4e46f868f119d 0x21d1c4a70861 0x255a1d2c0df01b2 0x191451643c181be))))) (q (q (q (q (w 0xf5e27e865a8797 0x21f8c0f91829 0x107c5fb83f10782 0x12d44bd43c188e6) (w 0x103626589a887e3 0x1c3a215c3d50a4d 0x12bc083445b97e6 0x113403c41078532)) (q (w 0x18f44e0810688bf 0x11861408e76820f 0x2342121c24314c5 0x2092232c8e10216) (w 0xb1a246c8270216 0x1e2228fc05300a2 0x11d407d8b1f03f6 0x103623b840c8a57))) (q (q (w 0x14fe46b810b118d 0xa722accecd136d 0x1e24237455d842e 0x15ee2e988d68ad3) (w 0x1d2a11ec23d11a9 0xc6227fca2b09fe 0x1e44283457d8b6a 0x7622d7c9930b03)) (q (w 0x1b2453241d99782 0x20a2dac74d0dda 0x188457140838a1e 0x28ac2e9ca750e8a) (w 0x188433145f184d6 0x18e6365845c8c03 0x164e69585930001 0x24e232bc16d078d)))) (q (q (q (w 0xa6232dc64709ca 0x1bc3ba46018c02 0x19be57880008cdb 0x141c18c8ecd09e9) (w 0x1b244c987450fe2 0x1efa365c73713a6 0x1dcc007470f8b82 0x1d6e1498a968e4b)) (q (w 0x291a3b3c4af07f5 0x1dce2e1892b126a 0x1dd602d8a990d1d 0x1ea602d8dcf0d1d) (w 0x2b9a13ec27d03d5 0xac2134c06f04d2 0x313a3d8c28b01b6 0x9bc4cb47bb89ca))) (q (w 0x30242e488128f7f 0xe2a3e3c2650cd2 0x1f361c4858b1abe 0x1a122acca770ab1) (w 0x4c00c801d01da 0xcc2076c4d1099a 0x22b43b943318842 0x1a1649a85c308c6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(2,846783027168961058541333479443),(3,1777731),(4,139102516093015),(5,9372085525508798193821),(7,1474612),(8,163),(9,119860593524869),(11,123709823836305),(12,119860593524871),(14,119860593524883),(15,8191322737215798485137),(25,114860939934234693262360653),(26,66800826311576018872311944),(28,7637672708777528328325),(29,139649050722388),(30,15504023733),(31,8121065517),(35,108209191577182775024566279),(36,633901773380108981305634693270),(37,886453928013460644046087454743),(38,6936846558568276579038940627583052),(42,1044953874766004359),(43,8191210140627507470471),(45,16979255381),(48,8560262135484091793543),(49,7305698876042572267655),(57,139103724535895),(60,66527433515093),(65,9408825870374608806038),(66,107604728590813167058591749),(69,71334740884036637108084869),(75,4219246329085584953432720050028676),(82,1013429776953229432),(84,113260906021007),(86,79172890599433),(89,229254952820777),(92,7674638256168252833927),(97,1531274456545288211),(98,1139534965237276850),(100,68312389455026564260602003),(102,118209849376915),(103,631415012194254306317853589671),(104,96718751519599949393788994),(105,76473007717344430653874309),(106,118207835963539),(110,99516339626118),(116,116560313417877),(117,138001461330070),(118,1139534415615705294),(127,118207634505848),(131,563016480384786461),(133,8120885333),(134,4612231013362907783236),(142,9298010288047657279635),(143,67405289009711401925705864),(147,8707894651364685815941),(150,1031445275242373267),(153,1333122667058069521),(154,13134568226422339477509),(156,1035950524204638342),(159,544755883902032456779906056312),(160,9335047913926496157736),(161,8228238752157111845004),(162,76171071383303461140668564),(163,1148557008301678808),(164,131407076188334),(165,7261734054629726982670368962789446),(167,9445881505704490549398),(168,8228238735114278961292),(169,1711436586065551445),(170,222122824687722),(171,1148541614467727558),(181,762603103169222970812621963268),(182,188022797295635),(183,69825297104949),(184,8707894651364148945029),(185,10134429800),(186,574473397570477072627467960454),(187,9335083925129450070164),(188,4259929638372505564529667108889528488354496556),(189,1148557008368713909),(192,17114325164),(195,10920940921525859852293),(199,876630),(200,10773348923201055662084),(201,10773348927599370608644),(211,810742502202318980),(212,1026915284316102788),(213,972894630655205523),(214,130302598029444),(216,13208337187768711372841),(218,1324083581899038726),(219,55615273720260400692052055),(220,6004321182859828911059495989575689),(222,123710025072760),(223,51682885410838),(226,1616852746614145104),(229,1040455772629491847),(231,1035923583082487942),(233,113945944516668457394937897),(234,1720444885033148487),(236,631419546256508799318075211938),(239,990912329042010260),(244,2535605765745977991584529250631724),(245,7708187255893969360900892949757981),(251,9335083926778918805640),(252,77077581330132535361192086),(253,1013430327178879126),(254,3121273),(255,127007754363015),(256,4649056922773817245740),(258,1148541614333493405),(259,1153045209396535389),(260,1153061707776245979),(261,9372081034555299676359),(262,102266259734690),(266,8560329696077518348423),(269,141304358985952),(270,105016045478050),(271,1022608294704956338390071697430),(273,8560302678877800636552),(274,207266465685605),(276,1144045712361316558),(278,557140121105158535093331165341),(285,1657381842846081063),(286,1139536064412590180),(287,1139534415615606904),(288,9408654724793481052317),(289,572025880273846376),(292,8560262141533351903367),(296,8449568153646822473861),(297,1044961022799651021),(299,175930383654953),(301,9445872504003733717197),(303,2150175607069896742861363115909124),(305,572025880273846364),(307,13209309965838315200559),(308,2751643665),(312,7859020122464376094840),(314,62870489056614781230874760),(315,567511831393288241),(316,11879645328),(317,486445939729760297),(318,7708187255893969360903641728827421),(321,115465033918169381509677135),(322,123709689569413),(324,118209849475135),(326,105015374389413),(328,519972560685230347577418159904106148741164),(330,3394439627833014984716),(331,563006585048571940),(336,1531393204271358005),(340,13208337187766362595375),(341,1035913684323213340),(346,8449626711987857039533),(349,112710479126663),(359,792374716341760712723868467204),(360,126041880934135517332611125),(362,1540287703718486023),(363,1139528367697362984),(364,13909889992597787615285),(365,68725181423645),(366,574474001664461023261721116808),(367,139102583947384),(368,262472306053458114634320543810),(369,8449626711986783191181),(370,851279847053607069),(371,104464880287894),(372,8191129076933927813265),(376,175942530408493),(377,1013432526000660600),(378,8560262142081161560199),(379,981897982155833478),(383,102769025321356900939972684),(384,12819202210),(385,140200551743650),(386,9408839379524223475862),(391,62870636630565721706995752),(397,123709689569486),(399,1031448573777354916),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,115465624213968196417077318),(407,140203236384913),(408,986407079945412756),(409,129672347174268019105546306),(410,1459212463857246212),(411,1459221259950268420),(418,8117540287063730061449),(420,8302030245798761267240),(421,70126147137343278460076165),(422,70126110225840185393381574),(425,262474421489161483201370275844),(427,1468220762757849094),(428,1468229558850871302),(435,1031448573777354885),(436,208915598639149),(437,9408979014756534509774),(438,1026889442570706985),(439,1035945575865442438),(440,9298203974172413763780),(442,544990536332124200),(444,9408979012007419895970),(445,9408969982263881269300),(446,563016480854810653),(448,215421515587522926698720968708),(456,98966516703367),(457,138552828133500),(459,8302021240249244074132),(460,8302025743848468381841),(461,15053020595190753755202),(463,923326993851793540),(465,1531292599292960850),(466,117108525670534),(467,68726255484969),(468,340319257460493890709275695937201821098118),(477,65894242622850079749456006),(480,122060220833949),(481,70126110248360382821957830),(482,1144037465621446861),(483,14647975850254233051154),(485,572025879401316414),(489,1153060607929000084),(491,1126023616599310493),(493,123323420585954960468361245),(494,1031448024491663508),(497,9445881502405955821775),(504,1391681012522197021),(509,68726725247017),(515,140202162405542),(518,123709353992340),(520,1878069770264682532),(526,8302034753247350333585),(532,1153045214430666897),(533,1585320401524457551),(544,1013431426489106552),(550,126455112474729),(553,15237506058024617959431),(557,871612556682229075378531172437),(559,1035920281392832597),(560,15385134050510213914643),(561,15385147566807795408964),(562,1144031967324389497),(565,139654017433791),(568,990910679572979859),(572,932333093527847048),(578,4686022490508124454999),(581,15101255893),(582,963886878959804444),(583,628941247698974383220416757902),(584,51682885550102),(585,1148557008301646014),(592,77077507502626042832748701),(605,140754603163743),(606,2515281262251981731506388558430236),(623,945894393560854487196821340198),(633,1148557009174143191),(634,224857241894961),(635,311992929939422362203222278210),(636,1589824000480419869),(637,9408807865323961450646),(639,450410545976516637),(642,1148541615004549240),(643,123323420671528301392224322),(652,37480722248663321169739820),(655,104465953792135),(657,1661881595122647120),(660,991249),(661,1013428127349883027),(668,1711437685778587740),(671,1035945576267456614),(673,218259904036963),(675,15436906723),(677,13577299091390355341329),(678,12544240888116390019109),(679,127008962699430),(684,63140865403073974915611321311773081646),(686,169332105977901),(688,1040449725718372514),(690,765085332285319247030309634092),(692,67103426737417438857805974),(697,6308945939),(698,127006345150599),(701,1139537163924217958),(702,60480387940400),(703,15053475467550016503874),(704,871594417076444190891255021609),(705,262466260059102798556430442500),(706,57177356402705),(710,71939609662750368669941926),(713,990910679572783238),(714,33249260523574189116170278),(723,1135033558257049705),(727,1062237183126392753225720152105),(730,29059498037),(731,1153045214564941969),(732,15237582619218283118654),(733,1932095923027591238),(734,911216960888168195677751754797),(735,886432171481282706970367557735),(742,954846144130785364),(743,37783433336941040001228877),(744,15238595941778422685775),(745,1445724207110856752),(749,42041906555944420478323907749364383901),(750,896320791397974151),(751,138554371571884),(758,127005539819670),(759,6198664521646495924264),(760,68726724927529),(763,4787215711312213236697871265726632),(765,558512880086581315),(766,1711436585126076507),(767,131407076245678),(768,1711537191580958773),(770,990910679572848773),(772,1022421580360491158),(773,127558852821127),(775,193520556679197),(788,140204712067168),(795,13577375654783446548521),(796,3579091739247999762454),(811,119998506430757941472149545),(812,30226355566147163803279364),(813,4612172460519632625751),(815,125909182669013),(819,1265581320789745743),(821,123709488251087),(822,335889),(823,117108525547652),(824,267426484283635804529978843172),(825,1044958823038181538),(827,116010826121351),(833,25233924197),(834,126038486647613026869248101),(835,1153045214095073440),(839,138546787311701),(841,1013431426018943096),(844,14698602694),(845,56825896815999337094086801),(846,13208422760010325221414),(855,1751936540138848260),(856,8191210140627708854419),(857,1769950938648330244),(858,1787965337157812228),(859,9408974515554886598846),(860,194069977014277),(861,1823994134176776196),(862,3318039),(863,1842008532686258180),(864,119687567288490562035482690),(865,229256563753013),(866,9371981942711529709673),(867,8560320698774472671368),(868,3547445),(869,93394131737695571516514370),(872,3318025),(873,3350793),(874,1720444883556851799),(875,140202431127709),(876,1062975420436390052),(877,3350797),(878,3481873),(879,3173137230899041058820),(880,3514653),(883,3449113),(885,3514649),(886,3547417),(887,4058770142156972343376),(888,3350811),(889,3416349),(890,3394583760615424368652),(891,2891897),(892,3547421),(893,9408884439714182652111),(894,3252517),(895,30225949706237499448532996),(896,8560329700476303057032),(897,968382232652865668),(898,3252519),(899,8276203673190378826876190141726749),(901,3350823),(903,8744252142426232586281),(904,1589827845818187793),(905,10367538570177045381128),(907,3547433),(908,1769972931565568044),(909,1139540463131001020),(910,1783483730447679532),(911,69827108929583),(912,1819512527466643500),(913,1842030525603495980),(914,1026874047126208553),(915,262470492258846274375257702404),(916,14499618272979467206722),(917,15089616805076205092868),(918,14942340130748496445506),(920,3407934),(921,77078356079871732097482909),(922,563016481123303509),(924,21475344401),(925,623991905946996030025942868164),(926,1135030266232430748),(927,8121016361),(928,65289927291495658212737160),(934,3547457),(935,3252549),(936,20771337609745775615891122542405337132),(937,34897343597547565584627032956023066920596131119170),(938,3318085),(941,6198669009303070220328),(942,3318097),(943,13577299091390624178253),(944,1878068121400131634),(945,122060220809414),(946,14610298737421724516418),(947,563009333559107613),(948,756685010740740136),(949,53332488618006),(951,101167217819798),(952,1657384043480358929),(953,1878069771070382116),(954,53332153114677),(955,12581165904211053289513),(956,153934379532305),(958,3579091739247999860806),(960,3449175),(961,140202699489400),(962,119860459266183),(964,981902929958592674),(965,1819630179841818665),(966,140754602934395),(967,63140865403073369862351659342768848942),(968,1842126185061433385),(971,5192888661883874720889247201091775),(972,572025879065509929),(973,563003285104361501),(974,14093884498192760496175),(976,963850593599782998),(977,75324599894032),(978,3449189),(979,995412629462950021),(980,186923486994517),(981,4058770141607484588068),(983,3449191),(984,959370086870974611),(987,307042076661112988414421516332),(988,1139533859148005463),(989,1540284404982276118),(991,53332622835729),(992,24764162152),(993,3481969),(994,1008886589873487968),(995,940872212699876090360445288497),(997,1860053722890649650),(998,574474001738252494907701788807),(1000,124830151204883445431672919),(1003,9408852906269715611798),(1004,4422080338314117699579800034803847),(1009,1076464776895651990),(1011,3557179414),(1012,563009332753801245),(1017,572015983528230960),(1018,208915598884965),(1024,8121024560),(1027,15385052987364913618985),(1030,15385071003414905135109),(1032,886463599641382996314285588558),(1035,13577375661930608123949),(1037,9335065928322052685958),(1041,12876304794493026664514),(1045,1013431976714764433),(1049,115465033918161135642271766),(1051,1031445275242807444),(1053,2150175607069896720337864199553028),(1054,119860593524856),(1055,111234310058350045316292653),(1056,68726255165481),(1057,18790817809),(1058,1603340847884836932),(1059,1603350193733673028),(1060,950360688592978068),(1062,563003286044205141),(1063,572025879401029680),(1064,2555846082668395386435645477584962),(1065,1333122667058085905),(1066,837764099899408519),(1067,4605276765218004650449807174307656252156117058),(1068,176480005619765),(1071,125908511531156),(1073,8121024529),(1074,8191340761509778399374),(1077,562996686222655517),(1084,1017936126030790834),(1089,1153061709319733421),(1096,1819524075560099884),(1101,57177356402696),(1103,4686036011203483729982),(1109,8121024574),(1111,69827377963100),(1113,66527366406229),(1115,80273342496888),(1119,563017030408970281),(1125,124807321796758),(1133,572025880273805374),(1140,18790621189),(1146,3121174),(1150,1445725305884565583),(1151,436899747497435206),(1156,68725987049549),(1158,124807321944214),(1160,21475344431),(1164,12618036870511105556559),(1165,991240),(1166,2892057),(1167,828761848849604741),(1168,104465954152598),(1169,1720444885033271358),(1170,1540282755446382614),(1171,7748727289405614060789395989651518),(1173,3416421),(1174,33249445004552116728627268),(1175,93091199274969922682601478),(1177,3383639),(1178,3416445),(1180,4612235516962065334364),(1181,4612235513113774637133),(1186,2751643656),(1188,1130524467246309524),(1189,12544222871518857281617),(1190,13208337187768913027151),(1191,186923151450197),(1192,3383679),(1193,3137917),(1194,123709488226454),(1196,118211795656837),(1197,8302034751047588905117),(1198,37783433363966486458892368),(1199,20670210101),(1200,119858781192347),(1202,2892061),(1205,423388948346871830),(1206,3121473),(1207,38387896264764402096791593),(1209,3579091739248268337174),(1214,13577348634285194215472),(1215,1540300898059345987),(1216,140200081932438),(1217,140200082030742),(1218,3416405),(1219,126459139006569),(1220,1062975421309026473),(1221,186923151433747),(1222,9445746394417000456352),(1225,3514721),(1226,53332622934064),(1228,4161183794),(1229,1040450275608510614),(1230,3449173),(1231,130857387729111),(1233,981897982156013608),(1237,1139548159443697773),(1238,7464798320405253933122178593194032),(1242,226505905651792),(1243,262470492037476332793191841836),(1244,13909408048608015351885),(1245,959370087072440467),(1246,968383332164452484),(1249,999917328065257639),(1251,1135032458745421929),(1252,1153060607123431581),(1255,9335025395928627650708),(1257,3416373),(1258,463924093772226582),(1259,29058572324),(1261,3136315825087020679204),(1262,1153060608063275196),(1263,12544258903614411128869),(1265,118761685926023),(1267,1139511872942481541),(1269,25703202864),(1271,3514709),(1273,837764099563708551),(1274,1153060607593250925),(1275,3449209),(1276,2629753),(1278,1026937271394050132),(1280,1720550988039798831),(1284,3383655),(1285,1720444883154198590),(1287,9335052421375286984858),(1288,238710573406306316),(1289,229253879201845),(1290,1148557008301629628),(1292,8449568166842102784136),(1293,572025879065509936),(1295,1279091020159754252),(1297,3121529),(1298,6778429481),(1299,208915598712924),(1300,1711437685778554909),(1301,2621481),(1303,1044961022799683748),(1304,38387896242240905932324934),(1306,4058752123909970722864),(1308,9298203974172413624516),(1309,76171071437359852419358856),(1310,1139514621721690274),(1311,3449129),(1312,3984965147611575386129),(1313,14905541226990418698284),(1314,32040223973969267557703684),(1316,101167217803412),(1317,12618144956902162448454),(1318,139102919516317),(1319,1139538264443338957),(1320,62871706505693199774892168),(1321,1139514621251829917),(1322,13134545706772720951337),(1323,101167217688724),(1326,563017030140936284),(1327,1139511872942481555),(1328,120960709206164),(1330,1441321224341078069),(1331,1711437685778645084),(1336,1148555905367113890),(1337,68727664902206),(1339,208915598884909),(1341,18791719049),(1342,193520556818449),(1343,1711436586065633372),(1344,53332622688273),(1345,1711554783766872149),(1346,2293911),(1348,21476286526),(1349,103366442524836),(1350,1585320401323008069),(1352,1031425481885720733),(1353,1035951067718557792),(1354,68725651447861),(1356,68725986992181),(1357,9445872501804106473676),(1358,4612235516961729716306),(1361,8389361709),(1362,208915598639187),(1364,3984965147614998298672),(1365,12818784360),(1369,18858024996),(1370,12545173125541533229092),(1372,828761849185280148),(1373,9224227824150620029085),(1374,125352379064361),(1376,990909030104408212),(1378,1585320401457291293),(1380,140204511707358),(1384,2621631),(1385,2621457),(1386,12818128913),(1387,393238),(1388,4161142806),(1391,262473513614020486333089488900),(1396,1878069769794920477),(1397,104465953898547),(1399,137454121820307),(1400,14295474323),(1402,235303877705781),(1404,1013430876867526816),(1405,15503335559),(1408,972895731307806868),(1410,990910129817165981),(1411,13208364209916567248966),(1413,1531292598621872157),(1415,1720444884832018526),(1417,38388006954236043609112624),(1418,1616862093402497118),(1419,1044962122512515238),(1420,4612154448320549060676),(1421,127008694296791),(1422,972895730300788883),(1423,118761685827731),(1424,140754603163873),(1426,1044961022799421573),(1428,7342632901535245418628),(1430,314470321470415540720478142508),(1431,4685936921015491215398),(1432,125355600846953),(1437,77379554476576516559077533),(1438,7674566190327542120583),(1439,127005942497455),(1442,572025880273813596),(1443,15053034108739421585474),(1444,25703686248),(1446,77380587539282836839481501),(1447,153937466695687),(1448,1657381843852976176),(1449,77380587539282838315892845),(1450,1044962122310688903),(1451,1022420481855627428),(1453,9408852906269715513494),(1454,8121024520),(1455,123625283020393905364451332),(1457,77380661434328480975593634),(1458,101167217893526),(1459,572017632124321840),(1460,76473819184912146277613718),(1461,13208364209916567396390),(1463,8560329700476370092167),(1467,1148555358832025663),(1468,101167016493119),(1471,1139540462862303355),(1472,122060287959250),(1473,208915733127260),(1474,1071978770998018193),(1475,572025877991956509),(1478,126451891118121),(1479,1720444885033402430),(1481,1130533264211607716),(1482,262472608100405034158728986628),(1483,9445881505701738938530),(1485,846777897163571333),(1488,17114521813),(1491,4686036004055785652309),(1492,21475205161),(1496,15053020599039849799746),(1498,3547177),(1499,3088425),(1500,8121024553),(1501,7969930302377627287687),(1503,130568674459802366024081456),(1504,1148545463832322223),(1505,1720497661725851751),(1506,9335025395928627847325),(1507,3023129),(1508,118209647976595),(1509,1148536666665402575),(1510,3547144),(1511,1139529467276443853),(1512,7674638256169058181253),(1514,4464580466589988847624),(1515,15301681193),(1516,8117540287063797440645),(1517,1585336894333083733),(1518,140204511576175),(1520,193520556802125),(1522,122609976574072),(1525,139102651064440),(1526,1612358492567167043),(1527,1612358492500041798),(1528,108206793851747159132405861),(1531,122060287959175),(1532,59243416400319521383055493),(1533,1585335794821406800),(1535,208915733127269),(1537,15301812265),(1539,1585326998728441905),(1540,208915598639163),(1541,7674638254519052542072),(1542,1720444884831576111),(1544,103366241058964),(1545,127008492937429),(1546,122060220833942),(1550,981899629007347752),(1551,14430150751),(1552,1135025313731870844),(1554,991254),(1556,18790817797),(1560,108211847831768195333365839),(1561,1837514832556367876),(1562,1062975420302393508),(1566,210015244501051),(1568,127005942448278),(1571,14094897809210108289103),(1573,21475876923),(1579,9408974522151956365502),(1580,127008023158934),(1582,14094897809208564785231),(1583,118210252128422),(1587,1720444884026376251),(1593,69827176415294),(1595,507926),(1596,1540300897656692758),(1597,7969961825925885624440),(1599,3023169),(1600,122408425186410819356295234),(1601,119688342092277903713206338),(1603,140202162454706),(1604,140202162454709),(1605,13577366645385034596400),(1606,9408965499558397796542),(1607,1585335794821480533),(1608,1585335794821480477),(1610,53332622835720),(1611,70126220933327874010955926),(1612,6087911990265022586897),(1614,7859209291242790887558),(1616,3121200),(1618,118761685926095),(1620,1044953874766020741),(1625,4686036005155297280092),(1626,1720444885033402462),(1627,64382089111547529435299997),(1629,1026922432013565992),(1630,66526963810396),(1631,66526963794000),(1636,10134519928),(1637,1148538315999994054),(1638,14021056788618216644637),(1639,3407993),(1640,8191286718314249896081),(1648,101166210342935),(1650,38388006927213896558936144),(1654,486445940870971409),(1655,1720444883556876350),(1656,4058752123909836505136),(1657,4612122919274464075798),(1659,127008962683044),(1660,9335178527112722612397),(1662,972895731307823254),(1663,6678478045741919027240),(1664,7859128219301800099880),(1666,4686036005155297280085),(1667,17114833121),(1668,10810269458237556883522),(1669,125908847091925),(1671,1031448024491663570),(1674,8449437547608159789189),(1676,1603340847884836900),(1678,8120868931),(1680,990910679573217413),(1681,3547158),(1682,1531277205324726301),(1684,11275468849),(1685,990910679572783237),(1686,8302034753247350751377),(1688,959366236768223379),(1689,1148545463832297679),(1691,1031443076219551892),(1693,169331569106985),(1694,9335178530960543547549),(1695,14647165178680061501444),(1696,1062977070777933988),(1697,15237582619218283315238),(1698,2924853),(1699,972895731106570390),(1700,549493036112322610),(1701,972894631594926228),(1702,25502392427),(1704,9371990951566763212966),(1705,22817710147),(1706,1153045214430691535),(1707,9445881521098660233422),(1709,139102651064525),(1710,8560329700475564785799),(1712,15101255815),(1714,1237113),(1717,991280),(1718,16913375373),(1719,1031443076219043987),(1721,116011228922022),(1722,4649056922773817270316),(1725,1153061706366836926),(1727,8302034753247350751389),(1728,8302034751047790600349),(1729,138554371571901),(1730,1657385142991847465),(1731,13577272069241694453807),(1733,12618960106785448968245),(1734,8228220748206714683528),(1735,1030089729150913121985339998212),(1736,1071984270166999175),(1739,140199679279254),(1741,169331569106989),(1742,140200082030758),(1744,1148557009039925461),(1746,3557064712),(1747,77078245408419437501218966),(1748,98967322140813),(1749,123709689569415),(1752,37782953658532082238308398),(1755,16040902799),(1756,1139532216055480440),(1757,8121024534),(1759,563017030140936221),(1760,14093884498193163231319),(1763,23958298660),(1764,101166815166614),(1766,14093884498193632993367),(1769,193520556744781),(1770,1585336894333091927),(1773,76473782494107422701142173),(1774,193528073035870),(1777,25233924199),(1778,13208413752811003355174),(1779,1013431426018943123),(1780,123314344747336099095494722),(1781,77077138486657784109834360),(1784,1126026365982359730),(1789,21475344429),(1791,1148557008368713906),(1792,1657384043480211504),(1794,810733704968315012),(1795,544992736026787920),(1796,65894242622850078675615876),(1798,66498779337645340180627590),(1799,1148538315932745878),(1804,1720444882952806479),(1809,1720444885033345118),(1811,1720444884026613847),(1813,2576128491667288936085707345477676),(1815,20670013493),(1816,9408965503957450621078),(1818,1022438075987951764),(1819,193520556818509),(1824,19948751844240868136501252),(1825,32038674249289998237229062),(1829,122060287959187),(1830,7969952822025636069509),(1835,125906699329705),(1836,119687567288493311217205314),(1837,9408965508355497230498),(1839,1062976521022226645),(1842,32040297760945562395926534),(1843,1720444885033345086),(1844,137454121795765),(1854,169328347815977),(1860,122060287959238),(1863,97318457409577),(1869,33551491928950896100589612),(1871,32946955232168386186657838),(1872,186931137445973),(1873,97020982965496406425985072),(1875,169328750534692),(1876,14093884496543895789647),(1878,262473514278206863475046973444),(1879,119688268305299409180672066),(1881,210015244632123),(1883,77078245372382394145046678),(1884,841827035181132546334219354116),(1885,991273),(1887,1657384043480219689),(1893,1842020080779714564),(1894,208915598770235),(1896,2150098842092411620113823582699524),(1899,104465954029703),(1901,465527215438950561632823577518010874216470),(1907,15680304479186335432745),(1911,169333045501988),(1919,9445872513899338105005),(1920,20669964307),(1921,1657381843852976145),(1926,140200082030615),(1939,22884556819),(1940,129757741392005),(1942,1878047777414750213),(1946,2535563671855448907461402672087084),(1947,572025878663061589),(1948,193520556802065),(1954,9408843893572164190248),(1956,2150158270771006118239079124811820),(1957,860291444757594268),(1958,111225861345967199717154864),(1959,15090823819257316753452),(1960,1139536613564719249),(1961,13577375661930608123952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2747170 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56a3e7cb5516dd 0x1a6a0adc09d061a 0x4540ad824105ca 0x234120469b81ae) (w 0xbda09dc15b0276 0xa1465442f78032 0x1f86235858a850b 0xeea402c4b51539)) (q (w 0xeee20484031b56 0x1f32009c0131c11 0x212202ec05100ba 0x1f365ec80e30c0a) (w 0x134c6f384c305ed 0x7600e82f6901f 0x25ca009c0190025 0x36c200cc4e5093a))) (q (q (w 0x12a422d42f78bd2 0x132426e801c9027 0x131426b801c8993 0x125406383249033) (w 0x3ce2063c4471a42 0x1e5a192c843123a 0x14041b584f307c6 0x12564a98bfe87c7)) (q (w 0x164458c47979c46 0x108c1dd481f8a82 0x197c687838d104b 0xfe442b482d867e) (w 0x164453f895d0fca 0x19142a085e30b86 0x14740e287529073 0x388c75488390956)))) (q (q (q (w 0x170c32285910a82 0x19142538484838b 0x7162f181c4890b 0x1eaa3a9c32d1089) (w 0x62e13285c70316 0x11222e3c4db1a55 0xea632884c50752 0x14e23d5c3a11535)) (q (w 0x1eaa0e2c1c512a6 0x145c7a247ab898a 0x215e5cd800e9073 0x334242dc5171d6d) (w 0x18b422548678a2e 0x100c32f89a29103 0x221643d8b310812 0xbfa443c10b10d9))) (q (q (w 0x207469284a9151a 0x3e43b4488990ee 0x11cc4ac8bf708da 0x14345fb80c681f3) (w 0x356c53089a30ca2 0x504437841f08e6 0x21b441a887d0bde 0x343c4128534818f)) (q (w 0x69a328c65f08ee 0x1764265876908e2 0xe342b38a390062 0x221419f8cf70a8a) (w 0x21ec2c78b31089a 0x153414d41a788ee 0x1f7c36486250c46 0x268a265c7d5130a))))) (q (q (q (q (w 0x1caa2a6ca4d1ea2 0x3a395cbb107fe 0x18446b5403d807a 0x108c560461190f6) (w 0x159c3b48d010792 0xcfc5928a39042a 0x43a10ac5a50a8a 0x1d9400286b5026a)) (q (w 0x198a002c5c30bfa 0x5f400785c11dde 0xcfc67b82150ace 0x1443985a50a8a) (w 0x200c308807910da 0x21a41fc83ff07ee 0x15c41fa865d10ee 0x24ac3ef86c90dda))) (q (q (w 0x1f4c49987d5126a 0x21ea002c87b0c7a 0x151472f4215910e 0x18462e085c310e6) (w 0x352c7268b1d0ed1 0x36344d14825883e 0x278c3b48825005e 0x107c2338b01163a)) (q (w 0xd04381482588e6 0x119c41a8489104a 0x20962398cfd083e 0x20942238d210e05) (w 0x107c239883519fa 0x386070800e904b 0x3c472c80230d69 0x43c6488a1f01e6)))) (q (q (q (w 0x1b943ca86e10212 0x221e25786c315ea 0x1ac4018c1d061d 0x2cf2035c8690d6a) (w 0x2bc401808f02c2 0x1ac72c852507ea 0xeac43b886904aa 0x19407880430742)) (q (w 0x57c095815c80d7 0x222e28989a2815f 0xa2c007488d8912 0xbc47a482988517) (w 0x223e1898319046a 0x224e323849b14b9 0x24d43cf8c070cd1 0x2b5c08486e50dda))) (q (q (w 0x225e3108998912b 0x228e2f58c0d0c31 0x1f7c3a68f4d062d 0x2322453c7db0f86) (w 0x3bba456c90b0012 0xfc18c86630422 0x7c415381f4807f 0x1dec3f88a8283e3)) (q (w 0x97416982008423 0x1d3455183190626 0x3a458c6f9024a 0x68400742eb85d6) (w 0x6560ca800e8343 0x3a157c2af001d 0x248400748bb923e 0xab6156800e921f)))))) (q (q (q (q (q (w 0x3a158c2b1001d 0xa4c07242b38566 0x35e06b800e81cb 0x3a06dc0db001d) (w 0x38c00742a5854a 0xa9e153800e81c7 0x3a0cdc19b001d 0xa1c00742cb8596)) (q (w 0xa7e14f800e850f 0x3a0cec19d001d 0x69400741a38346 0xb3614982cc834b) (w 0x3a151c2a3001d 0xbb400742ef85de 0x2476545800e85db 0x3a48fca57001d))) (q (q (w 0xb94007492193ce 0x24a655c800e85cb 0x3a498ca3d001d 0x2d94007493796c6) (w 0x24fe5ab800e927b 0x3a4a0cbc5001d 0x304400749439792 0x254e65b800e928f)) (q (w 0x3a4abccbb001d 0x2c14007495d9912 0x259e67f800e92c7 0x3a4b4ca91001d) (w 0x34c400749719a2a 0x25664ac800e92e7 0x3a4baca49001d 0x272400749779c1a)))) (q (q (q (w 0x25ee64e800e92f3 0x3a074c29301d1 0x904007498f96d2 0x264672b800e8483) (w 0x1ca4cbca5f001d 0xa4c7a540738526 0x7de0fb800e9343 0x3a399c733001d)) (q (w 0xa4c7024127824e 0x11c6238800e934b 0x3a4d3ce69001d 0x26ec00741ab8356) (w 0x26be1498da89353 0x3a0bdc17b001d 0x5d4007417182e2 0xb8e14982e282eb))) (q (q (w 0x3a15ac2b5001d 0xa4c2fb40d381a6 0x5de0bb800e8bef 0xe4206ec0dd001d) (w 0x94400743918526 0x516149814484a3 0x3a149c76f001d 0x2c007476f9092)) (q (w 0x1ec63d8800e8017 0x3a34dc69b001d 0x1f34007413b8276 0x3e607c800e8f9b) (w 0x2ad2007c1f1001d 0x18f20f8c027004a 0x7fc19442d985b2 0x3cb414e41ff8846))))) (q (q (q (q (w 0x21263ef86c90faa 0x1e8607e80f70f41 0x26c626384d90039 0x1c024d9c74d01a1) (w 0x1a8a380c07f0b52 0x32d210dc6a50436 0x108c1cb49bb9692 0x233402d88d6872f)) (q (w 0x17cc11f8378937f 0x11d41f149c189e6 0xf8a4e2c4930d4e 0xb7c24984751382) (w 0x1a9c1e986a70022 0x18b459043d39226 0x20521f1c4771a6e 0x68c0938065012e))) (q (q (w 0x5f420881e30266 0x1d143a3856d147e 0xfec1358a2b0b82 0x16ac43d83e30a5a) (w 0x18c41dd8a390b1e 0x34dc6b78497099e 0x4432f833f07ba 0x103423b83d30cba)) (q (w 0x2d40408128812f 0x49e515887a8103 0xfb448087530709 0x20bc47b80810e02) (w 0x20456988148103 0x1d3437c87a5024e 0x110433487f10fd6 0x170c23b8535092e)))) (q (q (q (w 0x1d14569408191ee 0x20f2296c68507c7 0xd741b28001072e 0xe341c589010682) (w 0x2054296858f0b22 0x2040b2840d08ee 0x25c47b840d0a0a 0x1a143a2408187a6)) (q (w 0x1fc3d1812717ae 0xe5e47b84770156 0x125c310829908e1 0x274c49a86690cc6) (w 0x1dc45b8ad30e8a 0x14b45eb887b00fa 0x170c23b8397102a 0x77c41e439791ee))) (q (q (w 0xe5c04084030882 0xf4c04b840d08ee 0x24040ff84488103 0x21ec3a2892b108a) (w 0x34ac2e1884115a6 0x24020efc44f065a 0x1a14422858f0f9e 0xeec1f185c31256)) (q (w 0x11242c983310c62 0x113c19681df08e2 0x11dc267841d102a 0x44040840d0a0a) (w 0x2061e9809711ee 0xc6a04bc8591455 0x332417441df8806 0x9bc2e98ad283ff))))))) (q (q (q (q (q (q (w 0x77c58d82088637 0x14f2198c5010a76 0x11d43498b3b014a 0xd940ba40a58d0e) (w 0x6ac2a285a50706 0x112c6b68c34872f 0x22dc0d280e30082 0xafc35243d38356)) (q (w 0x18b423685f30b1a 0xb921f1c36108ce 0x20f209dc13b02b6 0x9c20adc489077a) (w 0x56c22342719a56 0x11cc1c4835b083e 0x107c2398bca8807 0x20f44d08d7a881b))) (q (q (w 0x51c29988830baa 0x112e3538a151b42 0x1d1c49986e70cad 0x1d943c584718e86) (w 0x12b424e84eb0e5a 0x2d3c2b986b48913 0x95c61482fb0e3a 0x23f433383131752)) (q (w 0x2402244c4eb0912 0x11c451544cf807a 0x12743604471916a 0x1e7c29085251c6e) (w 0x11c445a8907176a 0x274c49a86008a0b 0xe4401783268a5b 0xf7421183bb0706)))) (q (q (q (w 0x197c687833f105a 0x34ac06c839e864f 0xe4669089a481b3 0xe7e26084d10f11) (w 0x20ba1ddc05b0d1d 0x2614150448d891a 0x311c4db42a193a6 0x16360348bd48a7b)) (q (w 0x164e2d5819d0add 0x207a24ac4951ccd 0x129c0e245d3865a 0x1484274827c8caf) (w 0x9f64378871103a 0x17c643d85f11225 0x25a270c3bd09c1 0x9646c34667895e))) (q (q (w 0x1a162028bba84b3 0x210a343c5a51ab9 0x4dc41b468f8dda 0x108c2108012826f) (w 0x14c02882c88027 0x17c2ee46c1870e 0x1a7a2eec6c100bf 0x13ac49c469f8606)) (q (w 0x38441746c18c8a 0x1d4e0128eca8e03 0x207e49989511065 0x57a422c0971225) (w 0x1edc30d48599b6e 0x28ac56987a29107 0x19408786eb0e96 0x1d1c37388429343))))) (q (q (q (q (w 0x24042cc889a9383 0x27263d8817d007a 0x24e5cdc11229 0x273642f895901b6) (w 0x24042a285a506e1 0x11041af83d286e3 0x197c0ef8385099a 0xf4e23b89a1067e)) (q (w 0x343c3e686351651 0x77c1e981ab070a 0xcfc00884770cbe 0xa1c59447cd9342) (w 0x27460088015001a 0x38d4211837702e9 0x27444bd8977089e 0x2e324bbc33f0022))) (q (q (w 0x170475f89310396 0x159c1fa8a39003a 0xcfc00883870d8e 0x28ac3a487c31342) (w 0x7740d786768397 0x1d1c51f81cb0b1e 0x22dc43d826b1456 0x944156817d033a)) (q (w 0x108c210843d0ede 0x72e4bb86350c62 0x22544ca85c904bd 0x244c25787670f36) (w 0x158c44d871b00da 0x23ac48388b502fa 0x97e48e826b0b1e 0xf1c3c8860f0e0d)))) (q (q (q (w 0x1d2c07886e71326 0x9ac5158ad70e8e 0x16ac21ec87b055b 0x342c46e8907116a) (w 0x38441787cd11d6 0x3bc49e4563906e 0x9ea33bc93115ae 0x244c33b871b0b82)) (q (w 0x23ac13585990f36 0x28ea13dc0e1105e 0xcfc2c981f7077e 0x21ec13d84ce877f) (w 0x158c1c383f5077e 0xcfc00881cb106e 0x72e4bb87cd1342 0x97c3cd86771225))) (q (q (w 0xfd4417887b04d6 0xe241c280e10b56 0x23744bb81cb089e 0x268419f80111a16) (w 0x35ca0e5c7cd11d6 0x24540ee8303035e 0x26543a384eb147e 0x240413585991456)) (q (w 0x5f40ce868710f6 0x94449488b711ba 0x107c21c843f0ede 0xcfc00886350846) (w 0x125c3e688eb1342 0x33244c1425f8396 0x9444ca84eb122a 0x9ac0e58497050e)))))) (q (q (q (q (q (w 0x273213dc7cd11d6 0x23741dfc47313c6 0x28ea12fc25f04f6 0x16ac2c981f70792) (w 0xcfc0e5825f10f6 0x18445b41cb9342 0x1ec400780e30886 0x177c6c182210562)) (q (w 0x92445b400f8792 0xac43d880e30886 0x3c030c6751b72 0x6742c9831f0c66) (w 0x3e4d0833f0b56 0xcfc03083fb1225 0x3c43d84971342 0xc9440a40618b82))) (q (q (w 0x7de1af8387080a 0x101440a806f1391 0x2e52110c00f10f6 0x2724554806900da) (w 0x290440a80b704aa 0xfb447f89010b32 0x8841c3834f06ba 0x6b40fb8175017e)) (q (w 0x217c6dc84db11ba 0xa9c151855f0bbe 0x1840be81a50346 0x241c45a833f0022) (w 0x23ac24b81cb1342 0x1704007887b07a6 0xa7c51740618792 0x396c35540b78c66)))) (q (q (q (w 0x20520d6c3e907d6 0xfd420285270e22 0x36e433c81ad070e 0x7de4758599092e) (w 0x56c3568d571395 0x25440998815080a 0x149c3cf87930e2e 0x24042cc849707ea)) (q (w 0x24520adc91311d6 0xbe418187430b72 0xdbc2ee83190443 0x19ba124c34f1202) (w 0x9ac124873d06be 0x23740fb815b070e 0xa8c480885f0b32 0x5f40d281a3054e))) (q (q (w 0x159c2b7862b0a8a 0xcfc00880b700c2 0x21ec1e981cb1342 0x178c6594061801e) (w 0x1a1445b40b789d6 0x926211843903ef 0x1c5c0998815134e 0x97e24b85210f3e)) (q (w 0x29c35181ad07e5 0x138c18182410bf2 0xfca0d6c8eb04be 0xfca053c4e3014e) (w 0x4cc40a80a10a2e 0x29c290879f0e2e 0x220453883770bf2 0x2dc48a858f035a))))) (q (q (q (q (w 0x56a050c49711d6 0x169419f837f1102 0x1cf2099c85f11ba 0x1e42050c9130142) (w 0x1d1c272839b0dce 0xc642e4899507ee 0x20bc13587670f36 0x244c09980a11362)) (q (w 0x241c45a833f0022 0x3c43d84971342 0x68c0d2817d1202 0x23741e988eb0ab6) (w 0x16940e582a710be 0x9240b440a180c2 0x3324327817b10b6 0x23ac27589150606))) (q (q (w 0x9ac4ca84db1b72 0xa9c42f88dd0142 0x440d281a30ab6 0x125c0e589a1067e) (w 0x3c43d83d311d6 0x110c0fb40a180c2 0x36e415887b101c6 0x1c0415841338cea)) (q (w 0x4cc4898d830ece 0x17041e48ced102a 0x138c4ca4133892e 0x23ac24b873d1aae) (w 0xbac2fc869e82b7 0x3844d8894705ca 0x1ab405b891502b6 0x23ac48084971226)))) (q (q (q (w 0x24520adc87b04d6 0x265405384eb0bf2 0x34dc498837706fe 0x18c41358497128e) (w 0x2e4c2b6815b1b72 0x21ec2c782870266 0x28419f89a111d6 0xf4c00780610b4a)) (q (w 0x1a1440a40a78022 0x36c2218325116e 0x56c6dc80a701c6 0x4414381331726) (w 0x21ec24b89a1067e 0x1842d2858f001e 0x3e1e988eb0142 0x3c46e841f077d))) (q (q (w 0x20bc165843c801f 0x72c48388b501c2 0x1860078d0b11ba 0x237448388b50559) (w 0x28643d800f1a16 0x29e0d78cc905cd 0x4ce375874b024d 0x29a0adc4e303fd)) (q (w 0x1c5c18b81dd05f2 0x56c22c87870e9a 0x9ac2cc8779102a 0x284209882f0266) (w 0x4468588dd1202 0x6940d1817d10f6 0x18441b86350562 0x2aec42a40a7801e)))))))) (q (q (q (q (q (q (q (w 0x29c07783010592 0xac40d281a3116e 0x18d441784230c5a 0x3c03088370142) (w 0x16bc3a540a78022 0x29c1778a2b1226 0x22d4050882f0266 0x3c68588dd120e)) (q (w 0xf9c00940a190f6 0xd946c883870d8e 0xcfc00885a502ea 0x67418f40a78846) (w 0x20dc71a80a70142 0x3c4d0833f00c2 0xc64110805e80c3 0x21ec00982b504d6))) (q (q (w 0xd3c4bd835f1202 0x18d4318858f0b56 0xf744168385072e 0x11dc32f81df1a1e) (w 0x44007806111d6 0x17c2007c9a1067e 0x1862fb85d50b82 0x112c3a48ee71229)) (q (w 0x170413585f1024e 0x9c400086050ada 0x184009835f07d2 0x343c1ee86310846) (w 0x16944808385001e 0x11dc1c685ab10f6 0x2684475865f03be 0x13344224061867e)))) (q (q (q (w 0x16ac43d8061092e 0x11dc32f81df071a 0x3c4d0833f11d6 0x286333887a80c3) (w 0x29e1c28ccb09c1 0x822050c0a11225 0xe3420184e10d5a 0x268419f847306c2)) (q (w 0x49e2d580610a36 0x29a099c909110d 0x4cc46e8473024e 0x241c45a833f0142) (w 0x18428d800f1342 0x28609084971226 0x2974449825d03d1 0x1ab455184bb132a))) (q (q (w 0xcfc2d58a390c56 0x242428d8907116a 0x21ea053c0611226 0x13641e880a7012e) (w 0x244c050882f1362 0xe2204bc497001e 0x2dc46e847306b6 0xcfc51c85451202)) (q (w 0x125c48980611342 0x13644d88097122a 0x23745f283c08143 0x2842d28901016e) (w 0x125c489806109b2 0x2372050c097122a 0xdc405b8e23183e 0x20bc51487e512a2))))) (q (q (q (q (w 0x125c04b89150142 0x25e4898061067e 0x28649c861f0ef9 0x1ab410d85f5172d) (w 0x245405084e30606 0xd3c489851b0d82 0x29e1668c408143 0x146c1818c5702a2)) (q (w 0x1bb43c98580816f 0x245452587871266 0x21ec3168413016e 0x406f834b106e) (w 0x284257882f025a 0xf342e0834f06ca 0x28e42b382270d8e 0x442a285a519ee))) (q (q (w 0x268448388b5067e 0x342c46e800f1226 0x1e52050c061012e 0x297205bc5070822) (w 0x244c24d864709ca 0x25c68588dd00c2 0x2de3c880b6824f 0x22d405b84110dc9)) (q (w 0x342c46e8913120e 0x21ec0078061012e 0x4ce5598790816f 0x24cc5048b0708ad) (w 0x54627485e506a2 0x4cc283839b0f26 0x22d409380b70956 0x23740308913120e)))) (q (q (q (w 0x166400780971a16 0x2de050890110f6 0xe6c25585c90cd1 0x126c3238664824f) (w 0x24d43c88151024e 0x1e7c3ca87930dda 0x147422c41278b32 0x16640d882590c46)) (q (w 0x28243e186c31e9e 0x1b8c37489d31266 0x141c3c88ecb0dca 0x2dc0bf8183024e) (w 0x3c48388b510f6 0x28448080611226 0x28604b8d0b11ba 0x3c48989d305a1))) (q (q (w 0x2de19f80a10b56 0x43c08487530a0d 0x22d405b86e50f2a 0x342c46e8913120e) (w 0x182205bc09700c2 0x3ca40cc8cc90602 0xcfc00889890db2 0x1b2c14e40a18142)) (q (w 0x1840078907116a 0x25c68588dd1226 0x25e05085c1016e 0x3ac00981370cf5) (w 0x28c183835f091e 0x1aac12d8b4d00c6 0x18428d89a10022 0x7042d5809709b6)))))) (q (q (q (q (q (w 0x18cc5278dea80c7 0x18c3278d971bb6 0x114400880ef0382 0x18e2d5809709b6) (w 0xd3c3cf8ddd1431 0x18c08484910dda 0x4b445b80611342 0x18e010809709b6)) (q (w 0x166403681831135 0x1cc480806310f6 0x3692031c097001e 0x28643d806d0306) (w 0xfd450c834f1b15 0x274c499879f0a4a 0x268437286e30dda 0xc4a051c00f00c2))) (q (q (w 0x120c378811305a6 0x1d14091812907b6 0x1cdc4e986e11326 0x43c0128023053a) (w 0xc48388b50146 0x184031882f0142 0x25940924063801e 0xa72051c5210143)) (q (w 0x1bcc4e981230052 0x940118a10816f 0x44405b86e5021e 0x2b241858db702be) (w 0x3c03980211992 0x13ac48a864f09c6 0x2de04b806100c6 0x44e6cb8635106d)))) (q (q (q (w 0x376c6db81c7015e 0x446648ac90616 0x136c09688b70c9e 0x2dc4178123812e) (w 0x18c27184eb122a 0x8404b806100e6 0x26943a04063801e 0x11cc6dc84db06b6)) (q (w 0x18c46e885f1a16 0x3c4d0833f0042 0x2f1c0824063812e 0x1bc13680ef0c32) (w 0x21ec40a846d0bc6 0xfd420283e51202 0xe142c785a50b56 0x10341ad89150712))) (q (q (w 0xcfc68584731b72 0x2b2205bc0971342 0x18e427589150c9e 0x4a2093c34f07d6) (w 0x183c1cd86db010e 0x1bcc4e9879f1cfa 0xc9408486e50dda 0x241c45a8a1910f6)) (q (w 0x6409380631342 0x125c6dc84db105e 0x2374039890113aa 0x3c0308097016e) (w 0x13ac2f188328033 0x641fa876a810f 0xb3200cc061092e 0x20dc71a8d7306ce))))) (q (q (q (q (w 0xc2c56480df049a 0xcfc0088cc91bb6 0x193c0778019001e 0x49e48a882f012e) (w 0x1d9414e8a2b1a7d 0x152417881270c1e 0x27540318907116a 0x1d2c37289d31202)) (q (w 0x1eec376879f0dd6 0x18408486e31266 0x25c007807301de 0x254404380b711ba) (w 0x18408486e31266 0x2dc46e80731202 0x21e0778097001e 0xe02093c4050039))) (q (q (w 0x43c5158ad301e6 0x237403188b50212 0x4ce3718743016e 0x4de27585e3103d) (w 0xa743078d090321 0x9ac13289d30f3e 0x42456b86e50dda 0x37c126811282b7)) (q (w 0x4456481231bb6 0x24543278019010e 0x1eec0ad882f026e 0x24044ea81331266) (w 0x2dc46e809700e6 0x241c007806100c6 0x183a00cc549116a 0x1c2050c4ad0142)))) (q (q (q (w 0xe6c0a88c950b32 0x3964051849d1762 0x20bc0b480ab0142 0x146c48388b50256) (w 0x79418f40a18222 0x18d46cb82c3059a 0xc2c19f88371c6a 0x286416682c28147)) (q (w 0x136c1f383eb12c2 0x2840518db9098a 0xc2c6db8da702be 0x1844d0864f1592) (w 0x25c00780731202 0x1ad47658133010e 0x18c07886af0d9a 0x237400c80f3116a))) (q (q (w 0xccc3a54087816e 0x2862f181551c4e 0x1aec043891509d6 0x6407980f11d96) (w 0x241c45a813312a2 0x1cc480806100c6 0x25c00780b711ba 0xe6c4af89188033)) (q (w 0x1e7c36487830756 0x5b435f8bb10a4a 0x1cc48082d500c6 0x241c45a8097001e) (w 0x138c03080b711ba 0x2ed403840878032 0x14943df8c950f3e 0xb3448682e28157))))))) (q (q (q (q (q (q (w 0x2ac1fa83cf1432 0x1e0c18584d70baa 0x1eec22b80ef069e 0x28448a80870836) (w 0x25444d08907067e 0x1abc36686bb0d7e 0xb5445a806302da 0x3c03989011266)) (q (w 0x237400c84e3012e 0x1e0a043c061016e 0x2054282882f1ea2 0x72050c4e314fa) (w 0x4847a884bd08f6 0xf6a055c65d085a 0x2ac41781091d96 0x28443d8a1907d2))) (q (q (w 0x18c4d08907116a 0x38dc29086e3012e 0xfdc1fa8a7d102a 0x237404387930a4a) (w 0x18400c84e3016e 0x4c072883680c7 0xfa400a800d0156 0x2d4a00ac4970272)) (q (w 0x9544d786370d56 0x584605809f016a 0xf6c417812d0156 0x5450c887b0f22) (w 0xfdc0318915078a 0x149424b881507ea 0x1ef42908e3714fa 0x138c04386e30f26)))) (q (q (q (w 0x237403989010032 0x18428d8097016e 0x22d448389a1001e 0x264c13e4015867e) (w 0x1f543ee874d126a 0x21f443d863d0fbe 0x1ec000401990d2 0x21f4257801880c3)) (q (w 0x21ca00cc51b0242 0x192424b87f50ca2 0x24d418982011812 0x1f7c3ea81650e9a) (w 0x18f4132825d1a52 0x21ec41a88771ad6 0x341c43e85090d02 0xb940d0894680c7))) (q (q (w 0x18bc06f8983059a 0x73462b8a710ed2 0x207457888350392 0x21ec43780090032) (w 0xc2c173806310e2 0x37942f086b6810f 0x2824004808710ea 0x21ec437863d0fa6)) (q (w 0xc2c17381af00c6 0x260c16680e0810f 0x1364316862f1582 0x35ac03587688143) (w 0x264c06f891b184a 0x21ca035c63d0fba 0x35ac0518235125e 0x1d3443488770626))))) (q (q (q (q (w 0x1ac26c87df0d92 0x2400c881d15e2 0x24cc43a82d51072 0x21bc271863d0fa6) (w 0x18c438887b0a2a 0x90404981428147 0x843b481c705ca 0x269c209845706a6)) (q (w 0x21dc19c8e350146 0xeac18582e7106a 0x1f4c499816d09b2 0x1f744c985210936) (w 0x10b42f784e30c7a 0x2074578806b0142 0x145443780090032 0x21ec03188711072))) (q (q (w 0x8ac05340a190ea 0xd1c0a183cf05ca 0x7240e687690122 0x14941fa806b0142) (w 0x20744c98af109b2 0x2431e80190fba 0x138c28a883910de 0xc2c173887b106a)) (q (w 0xa62035c06310e2 0x17ba048c2cd15d6 0x36c412140a18776 0x32d471384f1089a) (w 0x18f43e9895110d2 0xbec17e85710142 0x1f4c4a88e670bc6 0x1f1a051c0a10c7a)))) (q (q (q (w 0x21dc18c86650c8e 0xe6424b887d10d2 0x1d341e8800902ca 0x18ec3ea89350fbe) (w 0x200a053c48b10de 0x29e05380ab90c6 0x15205bc1df0a69 0x69c5988885067e)) (q (w 0x163c245886f0012 0x21d2053c0a701bf 0x14cc30884e31c46 0x18c43f86a90486) (w 0x1f4c4a883490012 0x28405380df0c76 0x2aa031c48b10de 0x11dc06f8063081e))) (q (q (w 0x30f424d878e80c7 0x21a443b81d51baa 0xcc3e989510f3a 0x264c3ea893509d6) (w 0x18c438863d0fba 0x21d2019c0a10c8a 0x13ac0518525000a 0x28431e87dd1326)) (q (w 0x13ac019845d01e6 0x21c431e87d31266 0x68c120400580c6 0xa1c07082e50562) (w 0xb9c0488873038e 0x2bc403580870ed2 0x3bc76580210616 0xce2288869106a)))))) (q (q (q (q (q (w 0x141a035c1a30561 0x6440e8c250066 0x21a443b800510fe 0x1b2400480a108a2) (w 0x18f43ee89930fbe 0xb9a002c06310e2 0x321c3b18469019e 0xc4c17c85150202)) (q (w 0x18f43ef874d059a 0x14437841f10fe 0x84c625853c8033 0x28046b584ab0936) (w 0x1d343228b830cc6 0x264c3e989510fbe 0x222a019c63d0fba 0x21dc01940878a1a))) (q (q (w 0x64031887110d2 0xfcc04f88028033 0x21bc26c89628123 0x1e2407c40a1800a) (w 0x21bc41a80a1010e 0x258a050c019000a 0x1443780a1098e 0xf5464840198032)) (q (w 0x1f743a6899303d6 0x191c31e8cbf0fbe 0x6440e84af0cca 0x7f4031887110d2) (w 0x5041ad88248033 0x14437801910fa 0xd6c58f876880c7 0x348404380c717ee)))) (q (q (q (w 0x21f42398bcf00c6 0x14437841f0032 0x1fc453b4005885a 0x6632286c90aca) (w 0x21ea031c1df0a65 0x378c43d4005800a 0x21e71187f913ee 0x317c72185bd050d)) (q (w 0x8e431082f9009e 0x2c3c348832b035e 0x25446a187c3187a 0x1f4c3ed86c91412) (w 0x21dc2cb8de30fbe 0x21bc43d80a18bc6 0x1443683bb0147 0x2ae17e8910814f))) (q (q (w 0x29a027c04f1c85 0x259c4a34087810e 0x37fc161855f059a 0x175c43f8181051e) (w 0x58413a40a7884e 0x1da2063c08900f6 0x104c21940a7814e 0x1c428880270ad2)) (q (w 0xd8c7078b5d1346 0x1443688350086 0x223c17740438da6 0x29c2eb80c6819f) (w 0x5cc02180cf0e36 0xfdc43e8bb11ea2 0x323c401849907ea 0x29f46e985210a4a))))) (q (q (q (q (w 0x207422f844d10de 0x1b244c28993158a 0x1f7c3ea87dd0e9a 0x21b443488770c7a) (w 0x21c43f8571000a 0xb5a021c87b0a36 0x29e002883506f2 0x14436837d1039)) (q (w 0x11d429a40c790fa 0x2b4c40181670a02 0x18ec3ef874d018e 0x15c4053887b089a) (w 0x1d345698803081e 0x15c4226863b0fbe 0x21c4043887f10f6 0x42c43d40438086))) (q (q (w 0x21b4021808790de 0x10941eb4043800a 0x32f443d40a78caa 0x33e002886d094e) (w 0x21b206fc10b10dd 0x283a043c005010e 0x268c10684250236 0x1c6c69986950bae)) (q (w 0x2d342a28a4f0d56 0x267c126883514a6 0x21d42d280870a9e 0x21c4562881d0086) (w 0x14aa07cc00510da 0x1f3c1c187690676 0x2c6c23a81df050a 0xd842d28545106a)))) (q (q (q (w 0x21f437b80f88227 0x44c438887b019e 0x10e0218875010e 0x2222067c3610d31) (w 0x21c441a86ab169a 0x1f544c287df0dda 0x21ec31e87dd1326 0xf4437d800510da)) (q (w 0x16942a28a4f1346 0x44c2a7899f049a 0x1d6c01e40cf819e 0x21c4067887d094e) (w 0x33e002886d0226 0x146c39c82f90435 0x228c11d869c81f3 0x1f4c4a88a090bc6))) (q (q (w 0x200a08dc7db0f86 0x138c23a841d1e06 0x21c440e82e10086 0x129c258847d096a) (w 0x1144021886910ee 0x21b431d87db0f86 0x2042091cb45000a 0x1a3438c861d0eb2)) (q (w 0x8cc34e412b98ce 0x188c217412d981a 0x1d645a383b51022 0x4ce38c87230a32) (w 0x11d443883f91901 0x224409985bf0c26 0x21dc09582f91d66 0x261422884e310d2))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c4a88a090faa 0x21b431d87db0f86 0x34a2095c5e3000a 0x13b45a88871002e) (w 0x18ec3ed87c30256 0x205c1098800802f 0x4ae31d87db0f86 0x1edc24382fd0d19)) (q (w 0x4b41ea8f530762 0x178c09580170236 0x1f4c4a88a0910d2 0x152431d87db0f86) (w 0x48c06788750086 0x5e43d80cf089a 0xe241c682530f11 0x1094318856b0062))) (q (q (w 0x2ddc18b40318686 0xfd460e8d2912fa 0x17542fb80d28237 0x1ab46c080c681a7) (w 0xd6c3c48d5701a6 0x1f0c08d83430c62 0x18ec3ef874d0fb6 0x21ec41a80310b1e)) (q (w 0x5c43f862d084a 0x10c27180cf10ea 0x11b453d838481a7 0x1bb43e1811b01a6) (w 0x18ec3ef87db0e9a 0x20d41a180310b1e 0x18b443f804309c6 0x21d400b887b084a)))) (q (q (q (w 0x2fdc1944031819e 0x138c41a84270062 0x10c2718b810086 0x2224254842a8063) (w 0x34e002886d103a 0x200c27b83d10a99 0x129443e844d10c6 0x21dc2938bfb0932)) (q (w 0x264c069845110d2 0x1bb43ea89850fba 0x14436863d0fbe 0x21c443d8017019e) (w 0x5e021803108ea 0x1474067cdd305fd 0x264c43b801707aa 0x1bb43ea89850fba))) (q (q (w 0x14436863d0fbe 0xc423a887110f6 0x21dc17f40178086 0x21b400b80de8063) (w 0x84200bc87b000a 0x3ec23740439162 0x17e472d40d3884e 0x22bc332887f0c86)) (q (w 0x6944a382e505d6 0x1d6c41a8e4b0ed2 0x144368017092e 0xeb417f40df90f6) (w 0x261417f411b886e 0x21dc06741238dda 0x1f7c376852107aa 0x149c31e87d5130a))))) (q (q (q (q (w 0x21b400b84970dee 0x852067c87b000a 0x11d42df412b800a 0x4ac437811310ea) (w 0x138c17c80cf10e2 0x227c3e989bb1412 0x21d42f1863d089a 0x21c4095886f0226)) (q (w 0x21ea099c87b019e 0x268c4aa80ef184a 0x4cc43e84d10982 0x21c4095886f002e) (w 0x259c06f4133819e 0x5c2c780c7101e 0x24d423a850117ee 0x271443e863d0faa))) (q (q (w 0x44c099887f10f6 0x33c438812b10de 0x15bc2e08734818f 0x1da41a181a5018e) (w 0x21f443d8bf71c96 0x4cc43f8501138a 0x5c24b800510da 0x4ac43784750226)) (q (w 0x2072063c0cf10e2 0x37e002886d199a 0x134426089551345 0x37c084887d01de) (w 0x1f7c3768017092e 0x18f43ea8935130a 0x33c438812b10de 0x13543ad887c81bf)))) (q (q (q (w 0x5c24b800510da 0x5e06380cf10e2 0x5e00b80df10f5 0x21f4063c4a70a71) (w 0xf8c2d683c2819f 0x134c261880f0f12 0x11d400b8005106a 0x140423a8d7f0a02)) (q (w 0x186c3e0887a81bf 0x21d443e85910b86 0x77c6948b1b028e 0x11d406f83f5081e) (w 0x307206fc01710e6 0x21f44008d29149a 0x5c5988e07094e 0x1443680df10e2))) (q (q (w 0xd32089c87b07ea 0x5c00283e30b5a 0xc2099c35b073a 0x264c6e987d5130a) (w 0x19043ef86ed0fba 0xc643d800510da 0x1d6461283570095 0x12646f487290e16)) (q (w 0x21dc2a080470062 0x114400b887310d2 0x1f4c50487df0dda 0x19043ee89931ba6) (w 0xf44002886d10f6 0x17cc07c80908063 0x1d34089803110ea 0x5c59886410fbe)))))) (q (q (q (q (q (w 0xd6c06f887110f6 0xbc411882008063 0xbbc52988ab1c5e 0x19043ef86c90e9a) (w 0xc3c05f8e40808f 0x200412a8d2904de 0x4240428b5d008a 0x5c43988690996)) (q (w 0x1f5449587df0dda 0x12e002886d0c82 0x149430983df0e51 0x1264038872b0d9e) (w 0x2d7422d8045026a 0x26143ef86ed1b76 0x1f6c3e187d51256 0x19043ee89931ba6))) (q (q (w 0x2fe33e85c10123 0xc4264804710c6 0x21a441a88770c9e 0x2cc4002886d10e6) (w 0x37c438887b002e 0x17f442840318d02 0x24d42e18bfb191e 0x1f744c98dd30faa)) (q (w 0x132405f40f98c82 0x11c018851110c6 0x2cc407c887d0c9e 0x1a0406f887110f6) (w 0x21cc434883510ee 0x1144002886d002e 0x21cc3b880908063 0x1f6c3e180171662)))) (q (q (q (w 0x21a4002886d0c7a 0x1e243b1404790ee 0x19e426e862d111a 0x1aac41a82ef0cfe) (w 0x2460188a4d0a36 0x21dc02580d11bb9 0x374c3ef874d10d2 0x21b431e87dd1326)) (q (w 0x1704048404b800a 0x5c598804b008e 0x24d4067803110fe 0x14436863d0faa) (w 0xc443f801710e6 0x2cc4121404790f6 0x5c43985c310f6 0x5c598887a8097))) (q (q (w 0xc4025887e8123 0xfd4453404b90fa 0x138c20e85351a52 0x77c57c40bf82c6) (w 0x28c43a8b1b019f 0x21ec31e8163017e 0x11d4048804b09aa 0xc443f804710e2)) (q (w 0xa62018c08708a2 0x10d4313861f07e2 0x2222023caf513de 0xfdc37689851326) (w 0x381c3ef87d50fba 0x1443684a90c82 0x24443d8031103a 0x178c1ec81788097))))) (q (q (q (q (w 0x28441f826717de 0x5c43988770a82 0x1d34048812b10de 0x28243ea892b0fbe) (w 0x1f6c3e187d312a2 0x266c43a408790f6 0x10c404380ef0826 0x11d4002886d0212)) (q (w 0x4ac437804b10e2 0x1f544c287df0dda 0x286048887b0c82 0x5c4398a2710f9) (w 0x21bc1f38132802f 0x3b429940a38256 0x1a9c0a380a303be 0x21fc280801709e6))) (q (q (w 0x12c43884750142 0x1f5449a812b10de 0x5e048887b0c82 0x1404353814700c5) (w 0x2a14236406388ea 0x11d4043887506c2 0x21ec32087df0dda 0x21f4031887f0122)) (q (w 0x2074002886d096a 0x21c400b84970062 0x140c095886f0096 0x12c438812b10de) (w 0x5e2ea801c800b 0x9c2e286bf1865 0x2fba018c5570aaa 0x1aec3c5404b962a)))) (q (q (q (w 0xbf471540879852 0x399c71189b91d66 0x29dc3e989510bc6 0x24632287d5126a) (w 0x178c504895109bd 0xe140178b008143 0x12051c3e50682 0x191c0a940bf9322)) (q (w 0x234402d88e081bf 0x3e61b0815681db 0xcda036c06d1b49 0x12944ed8b2d16d6) (w 0x9840ed81d70eaa 0xa04061841905f6 0xc4c18c878b17b6 0x3694034806d010e))) (q (q (w 0x264c4f7872f1412 0x1bac08489d30e8a 0x1f22036c29d0e6e 0x9ac6c28a351366) (w 0x22440bf806c810f 0xfdc28e872d16ce 0x16642528499010e 0x2036c5e304d6)) (q (w 0x67400240f781ee 0x4ae2d180788227 0x1e2099c01511ed 0x7cc00241358b36) (w 0x356c1d48788826f 0x2f520a0c363083e 0x8d40b541438372 0x1d34364831305e2))))))) (q (q (q (q (q (q (w 0x30946b587df008a 0x20220a3c63d1236 0x54e40588150216 0x55e28585110039) (w 0x22b20adc3bb0bf5 0x4043d041738776 0x5e658583ba82eb 0x25320bfc57b137d)) (q (w 0x3cdc1dd41838b22 0x67623b898c8323 0xeea0d0c4750661 0x21341dd41a3970e) (w 0x6b62cc81b0834f 0x1c9a064c0cb0191 0x6c34d40cb863a 0x4b611b812c8037))) (q (q (w 0x12820d8c5eb05ed 0x126c32d41b98a1e 0x72e3228a008393 0x4ea0e6c3ff0f7d) (w 0x165c0db413b82c2 0x75623b8326836f 0x120ebc2730009 0x6540024197832e)) (q (w 0x76e2d58004832b 0x120f2c5a90009 0x1fc00241e783ce 0x1de03b800480ff) (w 0x120cdc19b0009 0x6ec00241e98596 0x70e0e180048377 0x120ccc1990009)))) (q (q (q (w 0x1f4002419f833e 0x7060e0800480fb 0x120f5c1ef0009 0x7d400241ed83da) (w 0x73e0e881ce800b 0x9e20d4c1d10351 0x7442d641ef83a2 0x7460e882cc83e7)) (q (w 0x16220fac5b10521 0x288c01941f78386 0x76410541fd8c7a 0x41d08aef0846) (w 0xcfc0cf81991472 0x153c2c3839319ee 0x169c2d18b170a8a 0x11aa0ccc9c710c2))) (q (q (w 0x34c16483ef03f2 0x18cc2c580011842 0x67e1c983610b12 0x317c3b1851308d5) (w 0x65c09b41d98726 0x1f40fc8181056e 0x65c54282c8832f 0x19043ef86ed03b2)) (q (w 0x162431886330b16 0x6640cf839306c2 0x1f7c01289d6832f 0x51e31e81471236) (w 0x51a0ccc1c10001 0x20ba0cfc8b91216 0x86a021c9070086 0x1aea0ecc30d0bea))))) (q (q (q (q (w 0xdcc23441ff9316 0x94167420988de 0x42414e810f008a 0x241c52982ef0462) (w 0x1b24376874d10ba 0x8c02d86de8417 0x1be409280c10252 0x43c022882f0952)) (q (w 0x16e376820b0212 0x8c14a86270de9 0x26da011c025004e 0x12ac276851d1146) (w 0x188c33840258c8a 0x6143bb84310c4e 0x1ff43d9832a804f 0x273c4f182708183))) (q (q (w 0x82e20f84db08e6 0x10e41784b50085 0x84673e8d3b1d59 0xb1a04cc099039d) (w 0x15b2109c1c11992 0x249a01bc3cd006e 0xb1c16282f90c66 0x24cc0e1821f01de)) (q (w 0x24431f421592a2 0x1f3c65480008123 0x16942a2822907ce 0xa6a10fc361133e) (w 0x6ac3e242218502 0x21e43c441ab92b2 0x1f1467e8547051e 0xce438185610412)))) (q (q (q (w 0x107c4f1884b0682 0x8a63d38d2a8413 0x8ae0f2836105b9 0x278c4e682090355) (w 0x27ac34641ab883e 0xb1414680048413 0xa3c0cc4005858e 0x20ccc9831302)) (q (w 0x57408a811713e6 0x178c00c411782b2 0x8de08989748467 0x7aa002c005026d) (w 0xb5209bc2c1043a 0x5345ad41eb89d6 0x44031839f08ea 0x2620a6c1a10926))) (q (q (w 0x12fc0ef4099813a 0x68623b853b0a6e 0x38c211cc1951239 0x40c14942438a2a) (w 0x8e2081c1e90382 0x53a11cc1e905da 0x53e28a830b0202 0x72124c4f50735)) (q (w 0xac2041c4fb0106 0x26c00e42538c6a 0x26e05c80bb011e 0x53a05cc26f0a95) (w 0x63c0a342598d5a 0x1f544c28d5308a2 0x17e400b425f8c82 0x4c40978ddb0e36)))))) (q (q (q (q (q (w 0x193c28a8ac9149a 0x1dec372811a802f 0x149c37c82a107aa 0x13e42548ac5024a) (w 0x57c08880170556 0x4041218ac91b6e 0x169c32785150616 0x63c00889871532)) (q (w 0x4be12f8a9308a2 0x3a820a6c6a70299 0xdac031866b092e 0x85c2a886fe84bf) (w 0x212414e8a130962 0x1b243ea8a950a5a 0x97c0cf82178fbe 0x67e32087d5130a))) (q (q (w 0xdac1a182d90b4d 0x2fdc72586730002 0x163c23a85010022 0x4be097819f130e) (w 0x4bc4648899028d 0x20041788d74825f 0x1d343408e2f1156 0x1e446c87df0d92)) (q (w 0x2a64481419f8c7a 0x67c2cb88e502fe 0x341c1c9417f825e 0x14fc2cb863b042e) (w 0x2fe2097c12f02fe 0x38bc100417f8686 0x22ac4008265046a 0x1f7c36488c90d02)))) (q (q (q (w 0x8020cfc12f0c76 0x85e71782990552 0x4bc4638597033d 0xe2c261822c825f) (w 0x103c03f841d02ce 0x30920cfc4750022 0x4bc14381e91e1a 0x24d455283a2825f)) (q (w 0x3332116c4a7130a 0x8740f6425f896a 0x22cc469421d857e 0x1a5c2ed426d91ca) (w 0x162c31989dd0cfa 0x9c6529864f0b12 0xa14213805d0651 0x2c6c1b080f916b6))) (q (q (w 0x207cc1e508ea 0x2f2139c07700fa 0x75e0b0808d03ae 0x7a413ac1c31b39) (w 0x3e213cc12f050e 0x197412c40f98022 0xfc12e8f4e84b3 0x1b243a68d6b0a0e)) (q (w 0x264c3ea89350fbe 0x299213dc63d0fba 0x1bb43a6812f0386 0x9e431e87df0d92) (w 0xc243f18e5a825f 0x5244e142798406 0x9e416382c30d4a 0x9f62718da68293))))) (q (q (q (q (w 0xe32097cebb025d 0x264054428583e6 0x90c27d815d01d6 0x73a146c30b0202) (w 0x17c35282c9049a 0x15142d28a4e80bf 0x1ae175806a851f 0x1f5c5ad862d00bd)) (q (w 0xa560b0828c8523 0x5fe0d2807b02fd 0x2f8200bc01710b1 0x46409d41a58956) (w 0x39945af413b8a1e 0xa6e1fb83f91762 0x238a14fc3370865 0x166c2d088e5007a))) (q (q (w 0xaa61308d6a8547 0x356c0ab814108cd 0x55e2398011083e 0x3052155ca851829) (w 0xab628a812f1aca 0x7b612a806503d9 0xef41a280d91349 0xe241c1805d00fa)) (q (w 0xce4239836118b2 0x44024405d8022 0x36613f89988093 0x9c212ac5e90ddd) (w 0x80c0f283610386 0x5841748da70106 0xc2c08085150c9e 0x31fc05c40838022)))) (q (q (q (w 0x178404188150e72 0x245432785151592 0x19c78086de8407 0x1b24087810911d2) (w 0x178405c87c90dda 0x145404186a5102a 0x245432788b508a2 0x2e624b820305f2)) (q (w 0x17042f180491201 0x1d243e1861b0c32 0x13b428e80d10492 0x22d4355810102de) (w 0x126428d849701b2 0x1a04228818f094a 0x170412a40498172 0x16c0aa867f0e5a))) (q (q (w 0x22d4292879f0e9a 0x366c7a888f680b7 0x1d1400f89d317ca 0x26dc40a8155041e) (w 0x63c1fb83ff0e5a 0x7e00888b508a2 0x13b406882491d45 0x22d4355801f00b6)) (q (w 0x125c02482fb05fa 0x63c25284990a36 0x12605c868108a2 0x2240468303022d) (w 0x2a2405e40898022 0x584205808f0e9a 0x14943d188150f3e 0xb452240b99502)))))))) (q (q (q (q (q (w 0x1d3436482f0822f 0xa746cd81168407 0x30c208bc9d31426 0x1e7c3da87ff18ba) (w 0x26dc08b8730841f 0x95606c84a50932 0x106411089df0a31 0x185c03386df0432)) (q (w 0x1f0c08788e90162 0x274c4c286e70dba 0x2b643a287470e92 0x2e4137873907c2) (w 0x2b2441e88150bc2 0xfdc28a8a4d0106 0x114412a80d907a2 0x124252865d092e))) (q (q (w 0x19e32788b5120e 0x164447b80170485 0x14543278ac91202 0x325a00bc0110202) (w 0x40400b83610386 0x19c00bc2f90a2a 0x19e024858f0a36 0x20e0088ddb11ed)) (q (w 0x70c0fb81f91195 0x20c2c8890106c2 0x193c2c78ad901de 0x19c118825d002e) (w 0x1242c7851b092e 0x294c4fa8616802f 0x1d2411885eb0f86 0x147406882550492)))) (q (q (q (w 0x125c0b780d909da 0x19e00884a50932 0x2f942b486350591 0x29345a6825b0376) (w 0x7da041c0110202 0x24041b081c31196 0x40404188f70b22 0x2454355806705f2)) (q (w 0x163c28d8497002e 0x5e45a89070092 0x2332024c5f30435 0x31ea00bc0170416) (w 0x356c6908be50282 0x2334008841f08e6 0x24042c881328107 0x20bc25480828163))) (q (q (w 0x32200bc017092e 0x356c685801d0a8e 0x107c4d280e51a8e 0x24543cb89008107) (w 0x3fc271851518b2 0x11cc69588f70782 0x12bc466882f012e 0x5c24b8913094e)) (q (w 0x233404b836c802f 0x371c52a40b98cba 0x129c05c40c9830a 0x82c48940b9802e) (w 0x3162068c82f0172 0x107c53084730722 0xcb406440d98242 0x5423988f7088e))))) (q (q (q (q (w 0x107c06880d91202 0x7a064c017092e 0x5bc02d82fb05fa 0x146c24b89150d56) (w 0x126405c8913120e 0x2334254882f094a 0x138c28a801f8192 0x383c15e80c480b7)) (q (w 0xa3c2a786fb003a 0x3161b085450b4a 0x244c00f8901157a 0x1c6a00fc0170172) (w 0x23dc52983df0e1e 0x1a0406281d909ee 0x4445a890708a2 0x19c344808681a3))) (q (q (w 0x241c28d89150d56 0x12a441784a5116a 0x3bc69140678a3a 0x34403340878f92) (w 0x126428d805b003e 0x2334254882f094a 0x125c05c89130192 0x7e00b826b1202)) (q (w 0x9345a680c50d55 0x7c5eb899f0a9e 0x2404254882f0a36 0x2e448980c9119a) (w 0x7e0088497002e 0x294c56b80ef04f1 0x185202dc0110c9e 0x17042f08149010e)))) (q (q (q (w 0x33e438d8e5b0606 0x44327851b00b6 0x161414a881480b7 0x14542cc8571030a) (w 0x19c02d88f680cf 0x20bc0e884970a2a 0x2e448985710952 0x1b448a859904d6)) (q (w 0x5c064801f119a 0x220a00bc907116a 0x1d244e987c31cfa 0x361200fc26b0e8a) (w 0x1d2400f87c30bca 0x1454146401f8b32 0x19e24588cc80b7 0x140c0b18a4d016d))) (q (q (w 0x125c00b88eb00db 0x21e00b88eb08ea 0x23ac35481630149 0x21e0438681002e) (w 0x125c0538163019d 0x5c4758087122a 0x19e25a8066810f 0x21c417801711d6)) (q (w 0x19e0338912814f 0x2c6c259801f1201 0x122c06788cd08f6 0x140c45a853507ea) (w 0x289424b801711d6 0x1974043882f1456 0x23ac336881502ca 0x1f802e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(2,8560118003802200670248),(3,1777731),(4,139102516093015),(5,9372085525508797997108),(7,125908376551476),(8,163),(9,117112150016204),(10,15369674872),(11,968339897092644917),(12,93394205601235259647254594),(13,77077212075463598836686900),(14,14631420108),(15,76472528052405034650345513),(17,3394583744669888356357),(18,34897455101276050540234835538376696902055375618092),(19,32644834507276464907788329),(24,59152755433121045835521140392040931334),(25,114852638899400974812323906),(26,66800826311576018872311944),(27,8449626711987856711813),(28,7637672708777528328325),(29,139649050722388),(30,15504023604),(31,114859760166774358537576493),(33,702630819491938389),(35,4612100396326914007069),(36,9408879932265996083390),(37,4686022490508392906822),(38,6936846558568276579038940627583052),(39,32039153918680209994088487),(42,1044953874766004359),(43,8191210140627507470471),(45,1148544363246387241),(46,574474001738247999557028192296),(47,5172633488472244526774694624542761),(48,80274080735366),(49,1148557008301686999),(51,9298172441271326187549),(53,8449410521610939695156),(54,9335065932173967810717),(57,139103723774005),(59,9195020328),(60,66527433515093),(62,9195003944),(63,9731907624),(64,1148541614333001848),(65,42041500865665711577666221267854852149),(66,107604728590813167058591749),(67,968360239601262645),(68,77077212075463599038013581),(69,71334740884036637108084869),(72,314474553374939051565817454658),(75,138553834774648),(76,1035919733248090153),(77,539804727765020336780639010951),(80,15237582619218283053094),(81,67405584405346450782339205),(82,9445746393863687479416),(83,968342647415218229),(84,113260906021007),(85,21475876911),(86,79172890599433),(87,8191210138977971642510),(88,126458132365417),(89,229254952820777),(95,125906698272808),(96,15790984941429569863750),(97,1531274456545288211),(99,14020097521898190807125),(101,32039855012066195602448388),(102,118209849376915),(103,1013430877068910752),(105,122060220711059),(106,118207835963539),(107,86321663205428),(109,117107988783156),(110,86321663098932),(111,208915598630997),(112,117108525670452),(113,117107988668468),(116,116558702747701),(117,138001461330070),(118,1144053407936053374),(123,10134536324),(124,1148544913673740328),(127,118207634505848),(129,118206560108584),(131,563016480384786461),(133,8120885333),(134,4612231013362907783236),(137,125905154768936),(139,1032474032619023719061099290669),(141,102769025321356900939997262),(142,9298010288047657279635),(143,67405289009711401925705864),(145,130881605035273225669034060),(147,119860794851473),(149,66526292647977),(150,115465624213968196416708655),(151,17114497145),(154,544992185599828009),(155,574461306762596789910957735976),(156,1035950524204638342),(157,77077101404006355901227060),(159,544755883902032456779906056312),(161,6004321187997837674593444545503268),(162,76171071383292465822990389),(163,66527567560757),(165,7261734054629726982670368962789446),(166,140204712927447),(167,17181958359),(168,15237479035876695269455),(169,117661972430864),(170,222122824687722),(171,140204712845525),(173,68177841807427),(181,762603103169222970812621963268),(182,188022797295635),(184,8707894651364148551732),(185,68177841971287),(186,10134519894),(187,9335083923479846879284),(188,186922815889437),(189,1148557008368713780),(191,8449315932274064138292),(192,17114325164),(193,1612345298226176079),(195,10920940921525859852293),(197,495452590638014509),(199,876630),(200,69825498636373),(201,10773348927599370608644),(202,95118829191208),(203,5111741694121737613185561951936552),(204,1148519070116642856),(205,90718635196456),(206,1153045213960839328),(207,70125999572398986744700968),(208,1153045214564884640),(209,69824827531293),(210,193522435891277),(211,53332622893141),(212,1026915284114505769),(213,8265114240753186111540),(214,1612345298024521769),(216,38388006958742391747002426),(218,1324083581899038726),(219,6788973842805157511255),(220,9408875425915441774749),(221,11745419304),(222,123710025072760),(223,51682885410838),(224,11208286248),(225,15503515688),(226,2576175536713918192893777844813890),(228,563009333559517271),(229,1720550988039823407),(230,6510329873),(231,1035923583015108649),(233,113945944516668457394937897),(234,574473397533615127269626576949),(235,7674624743720103247912),(237,15638241320),(239,15101280465),(242,15638257704),(243,101716705206312),(244,12415565864),(245,12618144960201368461319),(246,6789149506826500636681),(247,11879448617),(248,12545173125540526235653),(249,128108541542441),(250,519972560685230348484112524615078029770796),(253,1013430327178879126),(254,4686036011203215237186),(255,122416283436329225825599492),(256,4649056922773817245740),(257,29058572333),(258,1148541614333493405),(259,1153045209396535389),(260,572024230267830320),(261,1139528917520195704),(262,102266259734690),(263,15938558894019246301263),(264,6247244624185179475792076780937220),(265,7010591484566960013352),(266,124830114099704672834740264),(267,7261865247256572302057889572757548),(269,1148548761897386174),(270,472950223541132554774550478888),(271,9371986446866953461906),(273,8560302678877800636552),(274,207266465685605),(276,972894631326097541),(277,69823436044575706111344680),(278,229256563794005),(281,93394205601233060422672450),(283,1031425479670136872),(284,139099831173160),(285,1657381842846081063),(286,1139536064412590180),(287,1139534415615606904),(288,9408623198495906701364),(292,32039854985043497655418929),(296,8449568153646620778548),(297,950362886475251764),(299,175930383654953),(300,140202766688381),(303,1711554783766814749),(305,572025880273846364),(307,13209309965838315200559),(308,2751643665),(310,8486511197878789865557),(313,9799016488),(314,1148544910921973800),(315,567511831393288241),(317,37783396452457892075290677),(318,77078245408401843301826655),(321,115465033918169381509677135),(322,69521647316030670976909353),(323,1466420),(324,118209849475135),(325,12013690932),(328,42373807876993154364377911765996060713),(329,101166211055668),(331,563006585048571940),(333,56826647007792228429851712042479697924),(335,102770648607809941124251652),(336,229254349103157),(337,8264686338307594289193),(338,103916265185332),(339,101715899752500),(340,8120541225),(341,153946527817941),(342,17114521721),(343,828760198978109492),(344,846774597487591476),(345,846777896022474804),(349,112710479126663),(362,1540287703718486023),(365,68725181423645),(367,139102583947384),(370,851275997957562420),(372,8191129076933927813265),(374,139100905906228),(375,139100905775156),(377,1013432526000660600),(378,8560262142081161560199),(383,102769025321356900939972684),(384,12819202210),(386,9408839379524223475862),(397,68726724927505),(402,53332488298513),(407,140203236384913),(410,1459212463857246212),(428,1468229558850871302),(436,208915598639149),(439,1035945575865442438),(442,544990536332124200),(445,9408969982263881269300),(446,563016480854810653),(457,138552828133500),(461,15053020595190753755202),(466,117108525670534),(467,68726255484969),(477,8322211925),(483,14647975850254233051154),(485,572025879401316414),(509,68726725247017),(515,140202162405542),(526,8302034753247350333585),(532,1153045214430666897),(544,1013431426489106552),(553,15237506058024617959431),(560,15385134050510213914643),(561,15385147566807795408964),(562,1144031967324389497),(568,1787995029072699433),(572,932333093527847048),(578,4686036001307006525525),(580,314468810091793610395691065373),(581,15101255893),(582,117661972529180),(585,1148557008301646014),(586,572025879065829438),(636,1589824000480419869),(639,450410545976516637),(643,123323420671528301392224322),(655,104465953792135),(657,1661881595122647120),(660,991249),(662,229256563884085),(668,1711437685778587740),(671,1035945576267456614),(673,218259904036963),(675,15436906723),(684,63140865403073974915611321311773081646),(686,169332105977901),(688,1040449725718372514),(697,6308945939),(698,127006345150599),(701,1139537163924217958),(702,60480387940400),(703,15053475467550016503874),(704,871594417076444190891255021609),(705,262466260059102798556430442500),(710,4464580466589988847623),(714,33249260523574189116170278),(730,29059498037),(731,1153045214564941969),(733,1932095923027591238),(735,886432171481282706970367557735),(739,1139529467276009605),(742,954846144130785364),(743,37783433336941040001228877),(744,15238595941778422685775),(745,887277852981764188),(750,8560226106688616677511),(758,127005539819670),(767,131407076245678),(768,1711537191580958773),(773,127558852821127),(775,193520556679197),(788,140204712067168),(795,13577375654783446548521),(811,2576175536713918192893777442152514),(812,30226355566147163803279364),(822,335889),(825,1044958823038181538),(833,25233924197),(839,29058474001),(841,1013431426018943096),(846,13208422760010325221414),(856,8191210140627708854419),(857,1769950938648330244),(858,1787965337157812228),(860,194069977014277),(861,1823994134176776196),(862,3318039),(865,229256563753013),(866,9371981942711529709673),(868,3547445),(872,3318025),(874,1720444883556851799),(875,140202431127709),(880,3514653),(883,3449113),(885,3514649),(886,3547417),(887,4058770142156972343376),(889,3416349),(894,3252517),(898,3252519),(899,8276203673190378826876190141726749),(905,10367538570177045381128),(907,3547433),(909,1139540463131001020),(910,1783483730447679532),(911,69827108929583),(912,1819512527466643500),(914,1026874047126208553),(916,14499618272979467206722),(918,14942340130748496445506),(921,77078356079871730688172084),(925,623991905946996030025942868164),(927,8121016361),(934,3547457),(935,3252549),(936,20771337609745775615891122542405337132),(942,3318097),(943,13577299091390624178253),(944,1878068121400131634),(946,14610298737421724516418),(953,1878069771070382116),(954,53332153114677),(960,3449175),(961,140202699489400),(962,119860459266183),(964,981902929958592674),(966,140754602934395),(972,572025879065509929),(977,75324599894032),(978,3449189),(980,186923486994517),(981,1153060608130375893),(983,3449191),(988,1139533859148005463),(993,3481969),(997,1860053722890649650),(1000,124830151204883445431672919),(1004,4422080338314117699579800034803847),(1008,76775349875223930735157414),(1011,3557179414),(1012,563009332753801245),(1017,572015983528230960),(1018,208915598884965),(1024,8121024560),(1026,4612235516961259929629),(1027,15385052987364913618985),(1030,15385071003414905135109),(1031,123709890871453),(1033,871612556682229075378531115037),(1036,139103053717710),(1037,9335065928322052685958),(1041,12876304794493026664514),(1045,1013431976714764433),(1053,2150175607069896720337864199553028),(1054,119860593524856),(1055,111234310058350045316292653),(1056,68726255165481),(1057,18790817809),(1058,1134973082969481257),(1059,1603350193733673028),(1060,207263646523397),(1063,572025879401029680),(1064,2555846082668395386435645477584962),(1065,1333122667058085905),(1067,846777896961876020),(1074,8191340761509778399374),(1075,9408771827179080302737),(1077,562996686222655517),(1096,1819524075560099884),(1099,8254898229),(1109,8121024574),(1117,828757449729155124),(1119,563017030408970281),(1133,572025880273805374),(1146,3121174),(1150,1445725305884565583),(1159,104465953898548),(1166,103366442385460),(1167,101165137297460),(1168,1139511871331672116),(1169,1720444885033271358),(1170,1540282755446382614),(1172,828760199582089268),(1173,3416421),(1174,33249445004552116728627268),(1175,93091199274969922682601478),(1176,1139514621251829812),(1177,3383639),(1178,3416445),(1179,77380661434328480975437876),(1181,4612235513113774637133),(1182,101166815035444),(1183,1022420481855488052),(1184,9335025395928627650612),(1185,118208037281844),(1186,2751643656),(1188,1130524467246309524),(1189,12544222871518857281617),(1191,186923151450197),(1192,3383679),(1193,64382089098034530724585524),(1194,123709488226454),(1195,1026922426577354792),(1197,8302034751047588905117),(1198,140202162454580),(1199,20670210101),(1204,1031425481348718644),(1205,423388948346871830),(1206,3121473),(1207,38387896264764402096791593),(1208,8449437545957482864692),(1209,959351393092788276),(1212,1153060607123234868),(1215,1540300898059345987),(1218,3416405),(1219,126459139006569),(1223,76473819184907197804101684),(1225,3514721),(1226,53332622934064),(1227,1139511871331786804),(1230,3449173),(1236,959370087072161844),(1237,1139548159443697773),(1238,7464798320405253933122178593194032),(1242,226505905651792),(1243,262470492037476332793191841836),(1245,4686036011203483730014),(1246,968383332164452484),(1248,21542281233),(1251,1135032458745421929),(1257,3416373),(1258,463924093772226582),(1265,118761685926023),(1269,25703202864),(1271,3514709),(1276,2629753),(1278,1026937271394050132),(1284,3383655),(1285,1720444883154198590),(1289,229253879201845),(1290,1148557008301629628),(1293,572025879065509936),(1298,6778429481),(1299,208915598712924),(1301,2621481),(1304,38387896242240905932324934),(1311,3449129),(1313,14905541226990418698284),(1314,32040223973969267557703684),(1318,139102919516317),(1320,62871706505693199774892168),(1321,1139514621251829917),(1328,120960709206164),(1331,1711437685778645084),(1337,68727664902206),(1339,208915598884909),(1342,193520556818449),(1354,68725651447861),(1356,68725986992181),(1361,8389361709),(1365,12818784360),(1374,125352379064361),(1376,990909030104408212),(1380,140204511707358),(1384,2621631),(1385,2621457),(1386,12818128913),(1387,393238),(1391,262473513614020486333089488900),(1396,1878069769794920477),(1399,137454121820307),(1400,14295474323),(1402,235303877705781),(1405,15503335559),(1417,38388006954236043609112624),(1423,118761685827731),(1431,4685936921015491215398),(1438,7674566190327542120583),(1439,127005942497455),(1442,572025880273813596),(1447,153937466695687),(1454,8121024520),(1459,572017632124321840),(1461,13208364209916567396390),(1468,101167016493119),(1471,1139540462862303355),(1473,208915733127260),(1474,1071978770998018193),(1479,1720444885033402430),(1488,17114521813),(1491,4686036004055785652309),(1498,3547177),(1499,3088425),(1500,8121024553),(1503,130568674459802366024081456),(1504,1148545463832322223),(1505,1720497661725851751),(1510,3547144),(1512,7674638256169058181253),(1515,15301681193),(1518,140204511576175),(1522,122609976574072),(1525,139102651064440),(1526,1612358492567167043),(1527,1612358492500041798),(1528,108206793851747159132405861),(1533,1585335794821406800),(1535,208915733127269),(1537,15301812265),(1540,208915598639163),(1541,7674638254519052542072),(1545,127008492937429),(1554,991254),(1556,18790817797),(1573,21475876923),(1583,118210252128422),(1593,69827176415294),(1595,507926),(1596,1540300897656692758),(1600,122408425186410819356295234),(1601,119688342092277903713206338),(1603,140202162454706),(1605,13577366645385034596400),(1606,9408965499558397796542),(1612,6087911990265022586897),(1616,3121200),(1618,118761685926095),(1626,1720444885033402462),(1636,10134519928),(1639,3407993),(1648,101166210342935),(1650,38388006927213896558936144),(1655,1720444883556876350),(1656,4058752123909836505136),(1657,4612122919274464075798),(1666,4686036005155297280085),(1667,17114833121),(1676,1603340847884836900),(1678,8120868931),(1680,990910679573217413),(1686,8302034753247350751377),(1689,1148545463832297679),(1694,9335178530960543547549),(1696,1062977070777933988),(1697,15237582619218283315238),(1698,2924853),(1699,972895731106570390),(1700,549493036112322610),(1702,25502392427),(1704,9371990951566763212966),(1705,22817710147),(1706,1153045214430691535),(1709,139102651064525),(1712,15101255815),(1714,1237113),(1717,991280),(1730,1657385142991847465),(1735,1030089729150913121985339998212),(1739,140199679279254),(1746,3557064712),(1747,77078245408419437501218966),(1752,37782953658532082238308398),(1755,16040902799),(1757,8121024534),(1759,563017030140936221),(1764,101166815166614),(1766,14093884498193632993367),(1769,193520556744781),(1773,76473782494107422701142173),(1784,1126026365982359730),(1789,21475344429),(1792,1657384043480211504),(1799,1148538315932745878),(1804,1720444882952806479),(1809,1720444885033345118),(1813,2576128491667288936085707345477676),(1815,20670013493),(1819,193520556818509),(1825,32038674249289998237229062),(1829,122060287959187),(1843,1720444885033345086),(1860,122060287959238),(1863,97318457409577),(1869,33551491928950896100589612),(1871,32946955232168386186657838),(1875,169328750534692),(1879,119688268305299409180672066),(1881,210015244632123),(1884,841827035181132546334219354116),(1885,991273),(1893,1842020080779714564),(1894,208915598770235),(1896,2150098842092411620113823582699524),(1899,104465954029703),(1901,465527215438950561632823577518010874216470),(1919,9445872513899338105005),(1920,20669964307),(1939,22884556819),(1946,2535563671855448907461402672087084),(1948,193520556802065),(1960,1139536613564719249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2747170 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d400f80a71225 0x23da00fc01711d6 0x1f45f78041006e 0x26f43c48901067a) (w 0x274c14e817d06c2 0x2b4c3a187451412 0x18c40678165102a 0x11b423481fb069e)) (q (w 0x122c07481011c96 0x21c01bc0110a06 0x7c24b801711d6 0x7e00b88eb08ea) (w 0x7c48a806300cd 0x20bc00b88eb092e 0x15840414017810e 0x11cc53084471a42))) (q (q (w 0x33a00fc011083e 0x2e8448a404183f6 0x240400a88f7038a 0x22d4483801708a2) (w 0x2f94286805c80c7 0x244a02ecc1303ca 0x17602e8beb00c6 0x8c3bd86c902d5)) (q (w 0xbfc132825d008a 0xfdc18c8109021e 0x374c29387450dca 0x17446684f90542) (w 0x8e45a8907002e 0x264c29084e30555 0x19a43f887ef0dda 0x5448988f70b86)))) (q (q (q (w 0x17647580170416 0x5546e98c810a41 0x1bac376874b0f3e 0x26143ca8f3880c7) (w 0x3d400180c300e2 0xe02286d10d7a 0x274c4c281f11d71 0x11400181550e8a)) (q (w 0xe031810f0212 0x1484293841710a1 0x26143cf84311ba6 0x3ae2031c6e50dda) (w 0x19e3ca86b9130a 0x20541fa81d705d1 0x1940338f390a4e 0x18c084810f008a))) (q (q (w 0x5c22881010a2a 0x4448a88b5120e 0x20bc02e88cd0006 0x241c00b84510046) (w 0x3fa001c8eb116a 0x1e246a384670146 0x356c00f84c51032 0x11cc47b88411226)) (q (w 0x4420f8003002a 0x46c79386b4803f 0x149c03484ed1906 0x30a40878dd30a42) (w 0x8e15086e50f2a 0x82c47b88411225 0x7e001801f002a 0x3a3a02eca2509fd))))) (q (q (q (q (w 0x57405d808d049e 0x27c20283f308f2 0x58441e8be50f12 0x2452033ca4d0022) (w 0x23ac45a89070046 0x294c4d54023802e 0x23dc5eb8245004e 0x102c7a880bd016a)) (q (w 0x194044806709ba 0x18c084810f01de 0x241c228851502c2 0x20bc1928815116a) (w 0x193c340801700ba 0x2a6448980030046 0x44475801f119a 0x329411480008007))) (q (q (w 0x11cc20f8af113c6 0x25540fd801c803f 0x44106402388ea 0x17600882e4804f) (w 0x24da031c0111261 0x4440d40678022 0x1c6008895280d3 0xc0203ec011131d)) (q (w 0x4412040838022 0x2260088dda810f 0x19ca04fc01105d1 0x440ea40a38022) (w 0x2d600889bc814f 0x8aa05bc0110439 0x4409b40b98022 0x46008813a8177)))) (q (q (q (w 0xdc0808955047d 0x245201bc00308ea 0xde00180371a0e 0xb4c01583b70b05) (w 0x1b8418981250252 0x2bd4137825d0e8a 0x2a8c435804715d2 0xdc015c913120e)) (q (w 0x122c4668017105e 0x135403640378006 0xdc0018475008f 0x23dc2e9838480db) (w 0x240434981db06b6 0x140407c841d033e 0x59c20780a50d52 0x1d1456988150f46))) (q (q (w 0x5c03689130d86 0xde01b800308ea 0x87c10881ad1201 0x10d431280d5076e) (w 0x38bc14e81110052 0x494094895f0532 0x282437989d3130a 0x1a0451587430e8a)) (q (w 0x3a401b8475120e 0xc24588cd105e 0x53448a4029802e 0x2334417802b0052) (w 0x2af400b80030916 0x5c4224029806e 0xc23a8047006e 0x164467240038052)))))) (q (q (q (q (q (w 0xcb403f8222802f 0x25445e185be8053 0x572015c5e31412 0x15e201bc2b90132) (w 0x1f945048453036a 0x11e3b287050ab2 0x1b61a884f11461 0x1fe1d983af1259)) (q (w 0x1fa04cc8230971 0x13ac04c407f8772 0x290a04cc3bb08fa 0x390a052c07f0e5a) (w 0x1ebc13f8b6b04ce 0x1fe41aa874d0ec2 0x1b5402587ff0fee 0x264052864b08fe))) (q (q (w 0x178c2a0807f0316 0x30430f85ba817b 0x3061a884f10096 0x24ac230803103c5) (w 0x1ffc3fb81b30e2e 0x61432586d50b2a 0x26405e80a504d6 0x15040c5807f0182)) (q (w 0x2c42f1801511ee 0xeec03982df1202 0x237448388b51226 0x11a04cc9150006) (w 0x178c2a086d500fe 0x241c45a89010162 0x170c322800311ba 0x24545ff87e512a2)))) (q (q (q (w 0x1f4421488ea808f 0x205402381e50386 0x1d344a88ad30396 0x21045ff87f10fca) (w 0x197424b809711ee 0x11e00188dd122a 0x224408b81891b1d 0xa7412482811436)) (q (w 0x10541198e2f0532 0x13203fc39b0e5a 0x20543bf85b709c6 0x1054483831b0a5a) (w 0x2a64475800311ba 0x27ac0fa404d919a 0x22446a4827f0492 0x1342e185cb0a86))) (q (q (w 0x127c757872d00fe 0x11c46684150962 0x191424b8907116a 0x237448a865d0d52) (w 0x1962023c0990006 0x284c14e8457005a 0x25c4668415124a 0x24d43c087f511ee)) (q (w 0x6465a87f70ff2 0x11c1c785e909e2 0x22d404c865d0c8a 0xc46e8915120e) (w 0x1ad40c6829c8033 0x1b243c081eb02da 0x11e27587ff0ff2 0x1361fc85230ebd))))) (q (q (q (q (w 0x178c13788970411 0x133423b882a80ff 0x26627184eb11d6 0x100416a823b125d) (w 0x11c36487810f86 0x2cbc3ff87f90ff6 0x1fc40a809919de 0x1ca4396876d1122)) (q (w 0x62c48388b50eca 0x178c16f801511ee 0x30400188dd122a 0x245416f801511ee) (w 0x15f2023c00311ba 0x205403fc26f07fa 0x5447b85c50132 0x103c0de8d2c8133))) (q (q (w 0x133423b807f102a 0xeac04c804d11d6 0x11c00a88f70b8a 0x24542f182df0162) (w 0xc46e80731202 0x390a023c9130032 0xd5413f80b30156 0x62c0258b6b0ec2)) (q (w 0x1ebc00a88f70a82 0x1ffc3fb87f90e9a 0x192c277841b0daa 0x240405885e3008e) (w 0x241c489807305be 0x11e00188dd122a 0x173c025c02d0195 0x150400b88471a32)))) (q (q (q (w 0x25c05888f70b86 0x191432e8907085a 0x253c46640178ae2 0x1e9471184f1002e) (w 0x1f943f58951133a 0x68200bc00311ba 0x23ac0b2819d037a 0x21040f281c30fa2)) (q (w 0xc46e809711ee 0x1b5400b404d8cba 0x2a54466804d1202 0x1d344a88ad3102a) (w 0x2e0c35487f10fca 0x245400c80470cba 0xf3a00bc00311ba 0x211a00cc0930bb2))) (q (q (w 0x1b94495880d0196 0x2b02023c5c30212 0x2754023404d874a 0x20f4305804c808f) (w 0x1a842f9862b0c5a 0x138c18586d70436 0x102c045404d8a36 0x58441e8001028a)) (q (w 0x1b5c578832f15f6 0x73440a8afb074a 0x125c257882f009a 0x79428d86ad002e) (w 0x233400a88f71082 0x237403989131532 0x1fc2026c9010006 0x70c02686690b6a))))))) (q (q (q (q (q (q (w 0x5447b88410b86 0x1cc4898a99119a 0x13600188dd1202 0x114c3a58267125d) (w 0x1b8c37589d31412 0x241c45a81090dca 0x15c4058800311ba 0x2b242f0801511ee)) (q (w 0x6fc489864f09c6 0x20ea039c00311ba 0x24ac3de80850ebe 0x1ed43d68a090dda) (w 0x1154564814b0bc2 0x3cc077854109c6 0xc203fc30b01e2 0x6346d2829d1a8a))) (q (q (w 0x3c4079839b1d96 0x5441fb89b48063 0x99c0428ed08117 0x80c49587611412) (w 0x1e543c9874d0dda 0x47a049c5410f3e 0xe94000813d00f6 0x369c41e82bb011e)) (q (w 0xfd440a816110ce 0x20bc049852514fa 0x11ec240847f093a 0x241c45a84970062) (w 0x5447b8541085a 0x3cc07789130c9e 0x15c4058808b01e2 0x2daa018c00311ba)))) (q (q (q (w 0x26542a981b50c0e 0x1d5c3848335100e 0x99c0428ecb0d76 0x1d34376892b1412) (w 0x14843cf87950f26 0x2c421688b50062 0x5447b85410ae2 0xc46e80f101e6)) (q (w 0x1e0c5ee86ee8063 0xc41d585c507f2 0x2bbc039830b00fe 0x241c45a89130c9e) (w 0x23dc058800311ba 0xc62b880150a8e 0x1a8432188f50cc5 0x1ce2e184e30616))) (q (q (w 0x1cc67984ab008d 0x23742e181c9120e 0x14b43ca40478006 0x6340238ecb0a0e) (w 0x19742e182970d5a 0x2c400a88f70062 0x146c48388b5085a 0xc62b8800311ba)) (q (w 0x13401887751199 0xc600b800311ba 0x11e36b81df0409 0x13600b80310c51) (w 0x31dc56b827f04ed 0xd422040738fce 0x1e8c20781650a6a 0x21042e1831b102a))))) (q (q (q (q (w 0x54040847711ee 0xc447580170a12 0x56200ac04d1226 0x1ca01ac0ef0616) (w 0x15fa026c681120e 0x302c01080a91d96 0x1640e781e70002 0x18bc07582c30496)) (q (w 0x45448388b51b4e 0x3bc185815d006a 0x20f41a1801880e7 0x182c69980270002) (w 0x662d285451782 0xc6c40a81d7013d 0x23dc42085c304e6 0x4640ef80730032))) (q (q (w 0x3bc01a8305022a 0x5c2848163009a 0x127c258803111d6 0x2a5425a882f092e) (w 0x237400a88cd0776 0x70416340038006 0x5e407813e802b 0x3c476586b50e0d)) (q (w 0x36c200cc60f01e6 0x3f4000403189e2 0x1362558750806b 0x66407e80f70331) (w 0x1b54018863680e7 0x1fb44a887c31c46 0x1541b740318fca 0x13b4345407b8706)))) (q (q (q (w 0x15ec481407f8bd2 0x22e6a98898810b 0x23e7178adf0539 0x13e2bb804f0af1) (w 0x13a049c1bb0581 0x85c188825d0c0e 0xdd400140978c4a 0x26614c86210fea)) (q (w 0x235a04fc1470005 0x239a052c905055a 0x23ba054c5b31b9a 0x1c7a055c8d3055a) (w 0x22f2058c003025a 0x23b2059c89d055a 0x157430040bd8f72 0x4240228b5c8183))) (q (q (w 0x11632087df0dda 0x2352061cf0101e9 0xa062c8fb055a 0x2262064c25d0e3e) (w 0x2c7c68e82730172 0x22a4003889d06c2 0x1e0c7809f0006 0xc0ad8173013d)) (q (w 0x20c62f4007800e 0x33e20581268173 0x18f43ef8bb5000d 0x40401140078006) (w 0x35675d800281a3 0x63a053c5a5014d 0x1af406140d982e6 0x80c6dd80450e42)))))) (q (q (q (q (q (w 0x18f43ef86c91c5e 0x165c06480458006 0x1c06c800308a2 0x2cc04f40c38006) (w 0xc22880d90186 0x282405880448167 0x2431e87d312a2 0x11600185970006)) (q (w 0x1f544c2808b013d 0x1c00180450c7a 0x2362003c00301b2 0x116001809f02e6) (w 0x112058c12f01d9 0x1c0588009113a 0x102003c0030166 0x10623a810102c6))) (q (q (w 0x11644e848b1131 0x1c48588b9013d 0x403a809a800f 0x94131409b97a2) (w 0x2e3c4918a0b0362 0x1f6c3e187d312a2 0xab441340258c7a 0x4bc46840b19062)) (q (w 0x30e0ed8d408167 0x2084045801f1139 0xc6a681070066 0x30c2e180c4803f) (w 0x3a9c766817d0b82 0x1f5449a87df0d92 0x80400180b30c7a 0x35ac01f8235003e)))) (q (q (q (w 0x1c54c83131a9a 0x26143ef86c90e9a 0xc31e87d5126a 0x25fc05481fc803f) (w 0x1f4c4a889330a36 0x302019c0030c7a 0x1f5449a87df0d92 0x24d46a6827a8117)) (q (w 0x2a6001863d0faa 0x2a419083230f95 0x8d4100827f0c92 0xc4c6a68d6b007e) (w 0x1b2449a801f0066 0x1f7c3ea87d30e9a 0x7e00380030c7a 0x31e422b80f306b1))) (q (q (w 0xce1ca84ef0836 0x1f5449a86c90131 0xfe001863d0fbe 0xa6204cc8a1013d) (w 0x14b4717808b012e 0x28243ef86c90e9a 0x1f5449a8d4d0fa6 0x1a04bc0030b2e)) (q (w 0x256c011403f807e 0x72c04740238202 0x284c4a8829d0aa2 0x63c3a686c90a5a) (w 0x1f7c3ea87d30116 0x22e001863d1092 0x22c022818f013d 0x262022c007007e))))) (q (q (q (q (w 0x11600f804511ce 0xc6c08680291015 0x122c00185c30b3a 0xcfc39d402988ee) (w 0xa40628545014e 0x2ac003865d03ca 0xfc0018045003e 0x165c04b863a8053)) (q (w 0xc0038029014a 0xa6090803f008a 0xa409782db11a1 0xa602280070006) (w 0x11e245804711c1 0x238454a84970081 0x2c4023812f11a2 0xfc02280ab0052))) (q (q (w 0x3540038003003e 0x13c470c82828007 0x7e3588000800f 0x34f2014c0cf0135) (w 0xac201fc00305de 0x106001867d088a 0x38417782531281 0x76c05d40458006)) (q (w 0x2fc0f482870226 0x36c15740478006 0x299a045c0030516 0x11a047c5c9096e) (w 0x7b45ae40478382 0x1f7c3a681e90632 0x204bc0030c7a 0x7a4128808b008e)))) (q (q (q (w 0x11e0018113050e 0x19043ef874d1456 0x11cc24581aa8117 0x168c04540998006) (w 0x3e001800f008e 0x26b425482ef105d 0x5fa023c0030a4e 0x1d4030408b8006)) (q (w 0x2e14123808680c3 0x2cf400e808d06be 0x58400d80610576 0x22c00040758006) (w 0x6c014807501ba 0x802014c00302c2 0x1d3449a83171812 0x33c43cf87950bce))) (q (q (w 0x2a8c2cc826b17f6 0x1bb42c0408b894e 0x105425384310ef6 0x1e7c0918794811b) (w 0x33c014408d811a 0x26e00182ae8053 0x243a04fc0031175 0xc15840a78006)) (q (w 0x30600182b28153 0x36a061c00301c1 0xc15240c58006 0x35600180e28193) (w 0xa1a06cc003054d 0xc0c940db8006 0x38e00182ee81c3 0x2472072c00305d9)))))))) (q (q (q (q (q (q (q (w 0xc48f40e98006 0x3c6001892081db 0x24a202ec00300b9 0xc03140f38006) (w 0x19e001806680c7 0x24fa07ac0031279 0xc4a140f78006 0x41e001837a81f3)) (q (w 0x1c2084c0030e49 0xc4ab40718006 0x43e0018856821b 0x25a2088c00312b9) (w 0xc4b841158006 0x46e0018972822f 0x1f208fc00312f1 0xc043407d8006))) (q (q (w 0x4860018996810f 0x26a2091c0030e65 0xc0bd41258006 0x4a60018170824f) (w 0xf2096c00302ed 0xc149403d8006 0x2e001800a8267 0x6a06bc00301ad)) (q (w 0xc06e401b8006 0x44e001811281bb 0x7a209bc0030335 0xc0ca413b8006) (w 0x2fe00180be827b 0x8e209fc003046d 0xc08141418006 0x51600182a28207)))) (q (q (q (w 0x42035c00300d5 0xb7c1c940038006 0x2ce05988cc8023 0x2382055c0ab11d5) (w 0x11920a3c8dd025e 0x1a3c3ff4149825e 0x3cd43308db10daa 0xbf417d803114ee)) (q (w 0x1914036826b1436 0x1004589414b882a 0x1d7433085c91c56 0xc453b88911e6a) (w 0x52c3cc82fd05f6 0x2b44161403180da 0x1f7c077874d00db 0x4ec06d863d184a))) (q (q (w 0x45c06b80008297 0x35e09d813f01b6 0xb0407f802f016d 0x244c03181bb01ea) (w 0x2fc08980db0296 0x97a017c13b027e 0x2da0a6c985126a 0x6ec07a82c10b9a)) (q (w 0x2fc08980db001e 0x236a089c13b027e 0x44c03188cf0512 0x3c46388cd0166) (w 0x2fc09d803d01b6 0x25441448e6682a3 0x55606d8b830fca 0x12d40aa8c871229))))) (q (q (q (q (w 0xbc0a58901105e 0x36c08180d702a2 0x18a017c13b007a 0x24206bc0bf0226) (w 0x232446680b30b2e 0x231c01788c11132 0x3c06b88cf007a 0x22ac0dd8ce08123)) (q (w 0x235c2cb80631b76 0x3c1dd80110726 0xbc09d80bf007a 0x8b466740d78122) (w 0x35c017803d04da 0x1e3433241138122 0x27bc48a84e30fde 0x1ea40c881a7094e))) (q (q (w 0x1ab408988dd11d6 0x24406b865d005e 0x202c10389ba8227 0x14a42cb85e3168a) (w 0x42c29f81490d52 0xbc01e800f025e 0x44c06b865d0122 0x37418382128293)) (q (w 0x68c246811700ba 0x4ec09f80db001e 0xbc46e8091017e 0x60410940bf8292) (w 0x36c08a811701ba 0x2fc48a813b027e 0x3b6c4b541158292 0x1a7208bc41501de)))) (q (q (q (w 0xbe40d783150c1a 0x3a6c08b82c3058a 0x199433483690b92 0x1eb43f780df1812) (w 0x5344f787450efe 0x4542468179096a 0x240446e8907017e 0x44c28d8149116a)) (q (w 0x4ec01e80db001e 0xbe04880d7005e 0xba01bc165006d 0x16644668641176e) (w 0xbc01e800f118e 0x1bc38988428123 0x18c409480b4817f 0x11a42368e4b0baa))) (q (q (w 0x140c080847501a2 0x35e75d802e816b 0x1f0c4c9894b008d 0x1d2c321861f130a) (w 0x8245b387450e92 0x16641358091062e 0xbc01e89010bc6 0x291421b404791d6)) (q (w 0x139c6148dd30a3a 0x1b9c4c98bbf041e 0x1d2c3a68d43130a 0x15243a187450e8e) (w 0x6bc515802f0b32 0x36c02382f918be 0x244c0488451031e 0x2404017826b11d6)))))) (q (q (q (q (q (w 0x244c05a80d7007a 0x4c4044404781ae 0x4b474787d88113 0xf9c04480e702d2) (w 0x17fc0068053073a 0x383c069815f039e 0x2b2402f8db7049a 0xc2c203851500b6)) (q (w 0xf406d800f0202 0x11c48a864f005e 0x3bfa029c0d71226 0x124c184818100c6) (w 0x245432780530d4e 0x11e02380d71226 0x7fc20c84b1053d 0x11d401540538d76))) (q (q (w 0x2fb42a480528057 0x9ac2d1858d0286 0x1bf4382874f01c2 0x95c614871d0e42) (w 0x1c5c4c28a091896 0x1f4c154874d0dda 0x152431e87df0faa 0xbc0488451031e)) (q (w 0x14c39f80a480a7 0x11c228802f007a 0x17e650866480a7 0xde017803d006d) (w 0x191447584a700bd 0x214c015870c80bf 0x17c2818037102a 0x40462f82c3035e)))) (q (q (q (w 0x9ac2cc8a1b05f2 0x24401780db0c8a 0xf40298901008e 0x164057806a8057) (w 0xf406d81cf010e 0x96448a4059805e 0x11e02980470056 0x6bc01b88531029)) (q (w 0x28fc088830b080e 0x9ac06d83170e8e 0xbc01e89010b32 0xac48a80470a02) (w 0x14bc148403780a6 0xbe4080814f00b6 0x24540238501006e 0xf406d80530056))) (q (q (w 0x4d448a402b805e 0x2cc017803d120a 0x16644004037801e 0xac01e88d711ba) (w 0xeea023c02f04d6 0x178c3228031090a 0x22d41dd841504d6 0x4ac4808599120e)) (q (w 0xbc01e80470122 0xfdc1fc808c8063 0x22d41dd808b094e 0xc4483803d1202) (w 0x11c048802f0256 0x574125805880a7 0x16618580db0592 0x1bc02c80ef1289))))) (q (q (q (q (w 0x58c0dc802902a6 0xc2c015803d001e 0xdc02988eb0a12 0xbc048812b0062) (w 0x4ac0188043008e 0xbc02380910776 0x4940878000801f 0x31406a80008053)) (q (w 0x4ec08180ed0057 0xbe00781010212 0x354018c1370135 0x7040318028806f) (w 0x50404182c70376 0x3b2014c13b01b6 0xdc00080c501f6 0xf606d813b0206))) (q (q (w 0x170c6fd8ecd0049 0xbe0178098804b 0x6bc0e180a1118d 0x40416182c505f2) (w 0x42431e813b0fa6 0xbc46688c313fa 0x132017c00f01b6 0x29dc625807f05fa)) (q (w 0x237c32280250a72 0x4ec01b81750052 0x1d3449a89510212 0x18ec3ef87d50fa6) (w 0x237446a88d30b3a 0x63c01788c1113a 0x20a012c00f01b6 0x3e41618001013e)))) (q (q (q (w 0x40c09d80db0202 0x1d34080806c805f 0x42431e813b0fbe 0x2021c00f01b6) (w 0x2ee2023c12101e2 0x10e021814b028a 0x244a026c0db0511 0x70c0a089010cae)) (q (w 0x40416181330106 0x23dc47581090276 0x36c0c78043116a 0x52021c00f004a) (w 0x3c4023808302ea 0xe4a00ac13b0282 0x204c4138015018e 0x261449a89930212))) (q (q (w 0x1f7c3ea87dd0dda 0x235446c88d30c7a 0x94216804311ba 0x4dc0604015801e) (w 0x96092800101aa 0x10e09d81bb1b91 0x11e09d81c11dad 0x6ec0e080630049)) (q (w 0x20c16040538276 0x1d92029c0530282 0x265202cce37078e 0x16e27582610912) (w 0x17e17e82fb0e39 0x162035c64d18e5 0x254437389931416 0x1d0c3a3874b11fa))))))) (q (q (q (q (q (q (w 0x15cc035871d04ae 0x16c02f805b09d6 0x241c45a84eb08e2 0x17e31e891280b7) (w 0x3c47b823d11f1 0x1b610a808480d7 0x244c02f81b70fa6 0x4ec029813b08a2)) (q (w 0x14e00a80db09d6 0x1643ac86d50065 0x61c0b685d10d66 0x24cc4a88993169e) (w 0x1f4c3ee86ed0e2e 0x1ac45c805f0fbe 0x2f5c13587f308a2 0x20ba019c00f09d6))) (q (q (w 0xcc004811f00b6 0x5434086ab00a6 0x4ec0db806c8013 0x1a0c3e98ebb08a2) (w 0xeec0358009119a 0x2600a84eb08a2 0x23c2019c2250d05 0x6dc4148071167e)) (q (w 0x23dc0868dbf01b6 0x14e007864509d6 0x1c40dd8b790795 0x36fc06d813b105e) (w 0x13ac02985c30066 0x14e0048645002a 0x1660078ebb11ed 0x26dc2f483f71625)))) (q (q (q (w 0x24ec0e488bf109e 0x25bc45a890704d6 0x2f5c02c85c30066 0x191400a84eb00a6) (w 0x2332029c00f0012 0x180c5d34059974e 0x23dc46280791a0a 0x16202dc00f09d6)) (q (w 0x14c02d85c30066 0x2600a84eb0012 0x2400a80bd11d5 0x3c00488e30066) (w 0x10a004c00911d6 0xdc0388af1006a 0x3c086801581b6 0x1f40e18df0806b))) (q (q (w 0x421380fb019a 0x4ec0818141021e 0x18a029c00f01b6 0x50402980b90376) (w 0xac034405981b6 0x140c23a802280b7 0x3324014402382c6 0x1dc0024029806e)) (q (w 0x47408d40058382 0x94015800101e6 0x4dc6644025806e 0x11c06e80c1014e) (w 0x10c0188cc880bf 0x11c02f80dd00ba 0x14012403181b6 0x36c01b80151992))))) (q (q (q (q (w 0x70c0f28196800b 0x20fc759804e8087 0x24ac2f1854104ce 0x1f4c4a88a090faa) (w 0x13e31d87db0f86 0x271c02780431205 0x40c01e805911f2 0xa12021c00f031e)) (q (w 0x10240008361067a 0x3446b08e4b08da 0x404004850308ea 0x1c5c0f08065001e) (w 0x317c31d81af0fbe 0x2f5c135831705f2 0x27e400780db0086 0x244c51580588087))) (q (q (w 0x19405b40598086 0x3bc07f8105026e 0x18c0dd80f50582 0x17e06d813b00a6) (w 0x11d45f885031d11 0x2f5c3a18a0911ee 0x1643a386e700be 0x3c02180091226)) (q (w 0xd843f082c08087 0x163c4c380a30386 0x4ec06d80090d02 0xbc4144059801e) (w 0x3c01e88c506fa 0x10c02c863b044a 0x29ca01ec00f1806 0x170c322813b009a)))) (q (q (q (w 0x20ba026c00f11ee 0x2334011c7e90046 0x170c02680090916 0x10c01e800f11ee) (w 0x70c55582c0807b 0x1d3402788d70087 0x23742ce863b0fbe 0x36c01e88d911aa)) (q (w 0x2372026c00f0276 0x1342cf826b1002 0xf6007803d11aa 0x1b547598e9f03a5) (w 0x2544133804f0306 0x1f7c3e9874d1412 0x16740b9815b0c76 0xf422885e300d6))) (q (q (w 0x167409d8042809b 0x13404280db00d6 0x2ee2021c03d08a2 0xf4228806b0b3a) (w 0x128c12440438086 0x1c18c808f1706 0x24cc4a888291896 0x1f4c01a874d126a)) (q (w 0x231431e87df0faa 0xf408588a511e6 0x10c019800f0086 0x15c43240079d76) (w 0xa2019c11909fa 0x233448980db0276 0xa601e80070776 0x77c00e833900f5)))))) (q (q (q (q (q (w 0xf422887ab1aaa 0x3c0048477099a 0x36145e687c8806b 0x152021c5e307ea) (w 0x11dc02d853505e6 0x244c266802903e6 0x1c1dd88cd0012 0x10a026c00f007a)) (q (w 0x134021c40f015a 0x240148bd71202 0x9a027c00f000e 0x8bc32980eb038e) (w 0x36c06c80c90082 0x18c0e382c8804f 0x36c01389490cfa 0x2423b805b099a))) (q (q (w 0x18dc34787c8804f 0x2dfa020c26b0b82 0xbe4041820901ca 0xce404a8041004e) (w 0x14c40f7881500aa 0x2c135804f02ca 0x178c00684770d02 0x240401a805b01fa)) (q (w 0x233401481f3099a 0x1c489803d0776 0x2402005c00f0012 0x240038bd70086) (w 0xbd2013c00f0052 0x205456a82c70a3e 0x2c013804d02ca 0x11dc01481f301fa)))) (q (q (q (w 0xf41dd88cd00b6 0x3c00480071226 0x20544e083168017 0x2c2ba8afb05f2) (w 0x233448980db00b6 0x1c135803d0776 0x1252004c0290012 0x2404023800b85f2)) (q (w 0x5466481e5004a 0x197400388f7000a 0x4ec06d80370012 0x2c0184005801e) (w 0x19142288805091a 0x4ec47b80090b86 0x1c00288cd082a 0x3da002c00f007a))) (q (q (w 0x33246a881370176 0x70c0f282c5167e 0x1c34080051202 0x2ffa002c13b01b6) (w 0x1c47b8a2b12da 0x1600780050012 0x1e22783390025 0x2600781610245)) (q (w 0x2e000810715dd 0x4ec06d83090125 0x2e015800a8027 0x26c01581c1012d) (w 0x4ec06d86c50076 0x560078005085a 0x2c0e08d650589 0xdc00a801300e2))))) (q (q (q (q (w 0x4ec06d85710a8e 0x6ec5bc4015801e 0x36c02980630626 0xbc05840258276) (w 0x1d34012891706fa 0x18f403c87df11c2 0x54059812f0d8a 0x5600780050ae2)) (q (w 0x60409e80b701d1 0x70416282c100a2 0x36c01b80710016 0x302005c0130276) (w 0x51a012c0dd00ba 0x2454005813b0222 0x1400a85710a8e 0x4ec0394027801e))) (q (q (w 0xa60028015122a 0x12d40078a2711ed 0x5e44f787ef0776 0x3409b8025105e) (w 0x2cc09d80130052 0x151c00a89150016 0x3c00280270ae2 0x21c02e80168017)) (q (w 0x360028163122a 0x52c48a82751201 0x1400580db0276 0x60c0258d188017) (w 0x2a009c5c3108e 0x2a00ac00f17ae 0x1448a80179d76 0x234c0ab88ec804b)))) (q (q (q (w 0x9e005800f0212 0x2014c0171225 0xe341a083390f0a 0x108403080cf0716) (w 0x151c0f9812715de 0x6007800b0c9e 0x171c01f82270351 0xbe007800b008a)) (q (w 0x1e40c80070891 0x9a40e680ef04f9 0x4018c81502d2 0x193c01788eb0ae2) (w 0x122000c00b0616 0x15d401580070a2e 0x36c18580011202 0x20542e08c988003))) (q (q (w 0x38c004803f0152 0x2c32780150186 0x15c401888ea800f 0x32341b740098016) (w 0x33c2ee83870272 0x108421d800900c2 0x151c0f9812715de 0xc2c32784510ae2)) (q (w 0x2c06d88eb000e 0x6bc05f4009801e 0x9ac00a80ef1b2e 0x2c134800b01b6) (w 0x844c98018805f 0x89c0ee81a90e2a 0x18c054871b02fa 0x3bc6cb85ed035e))))))))) (q (q (q (q (w 0x2c06d826b002a 0xcbc40c8ad7001e 0x15d4015802f102a 0x1c41780091202) (w 0x241c45a80010616 0x9ac01480db11d6 0x2c0128027002e 0x694009829a8003)) (q (w 0x264c0c38b4f1916 0x24ac51f86e70f86 0x1d243a589331412 0x543a187450e8e) (w 0x2c2e181090392 0x23dc45a8a2b001e 0x400b826b120e 0x5c475800f0016))) (q (q (w 0x285406480668003 0x245448980810d4e 0x1e0008017000a 0x1f0c0168e010195) (w 0x1d143a484630ee6 0xfec51584a3096e 0x2042e180c3105e 0x9400b890711ee)) (q (w 0x1c000826b002a 0x14059800f0016 0x1408480aa8003 0x2002c00b001e) (w 0xe9c47b4007885a 0x23ac00283bb094e 0x1c0058025025e 0x8a002c00f0002)))) (q (q (q (w 0x409788f70b86 0x244c003800f0016 0x9409780051a0e 0x294400e4009800e) (w 0x4bc0068003013a 0x7a001c00702c6 0x19b4005400d9992 0x3401c80028027)) (q (w 0x103c185812f01ba 0x58c284801b00c2 0xcc03a4003800e 0x103c00d8c0b0006) (w 0x58c1858509025e 0x4c0a94003800e 0x1232001c0070006 0x442e180030fd2))) (q (w 0x9409788f70012 0x1c000800b000a 0x1e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h10 h12 h16 h28 h30 h32 h44 h56 h58 h59 h64 h79 h91 h100 h120 h122 h123 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2747170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3899,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2033 u36 36),(R Z2856 u120 120)⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3211⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R Z4151 u124 124),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,(R u91 (R u79 Z1591 79) 91),Z2414,Z3496⟩,⟨Z896,(R u100 Z1864 100),Z2627,Z3719⟩⟩,⟨⟨⟨Z35,Z3947,Z35,Z35⟩,(R u85 Z1106 85),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z336,Z4085,Z336,Z336⟩,Z1322,Z2336,(R Z3260 u123 123)⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3524⟩,⟨Z926,(R u101 Z1891 101),Z2662,Z3769⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,(R u85 Z1156 85),Z2152,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u91 Z1389 91) u123 123),Z2358,Z3328⟩,⟨Z721,(R u100 Z1753 100),(R u57 Z2490 57),Z3613⟩,⟨(R u91 Z970 91),(R u101 Z1935 101),Z2753,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1193 32),Z2200,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,(R u85 Z1493 85),Z2379,Z3428⟩,⟨(R u79 Z805 79),(R u100 Z1799 100),Z2579,Z3661⟩,⟨(R Z1014 u28 28),(R u37 Z1973 37),Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1065 85),(R u100 Z2048 100),(R u56 Z2866 56)⟩,⟨⟨Z284,Z4041,Z284,Z284⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3231⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R Z4157 u124 124),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,(R u91 Z1597 91),(R u79 Z2418 79),Z3505⟩,⟨Z900,(R u100 Z1868 100),(R Z2644 u123 123),Z3742⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3953,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1110 85),(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z349 u69 69),Z4089,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1331,Z2342,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R u101 (R u65 Z1703 65) 101),Z2467,Z3557⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),(R u100 Z2683 100),Z3783⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3999,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u91 Z1393 91) u123 123),Z2365,Z3339⟩,⟨(R u79 Z754 79),Z1757,Z2541,Z3617⟩,⟨(R u91 Z980 91),(R u101 Z1939 101),(R u56 Z2767 56),Z3832⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4020,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u32 Z1199 32),(R Z2219 u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z508 u76 76),Z4136,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1536,Z2387,Z3436⟩,⟨(R (R Z829 u76 76) u96 96),Z1809,(R Z2589 u122 122),Z3668⟩,⟨Z1023,(R u101 Z1995 101),(R u56 Z2814 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3912,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R Z2061 u120 120),(R u56 Z2878 56)⟩,⟨⟨Z291,Z4045,Z291,Z291⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2425,Z3510⟩,⟨Z906,(R u37 Z1874 37),(R u56 Z2648 56),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3960,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z377 u16 16),Z4093,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1339 u122 122),Z2346,Z3318⟩,⟨Z701,Z1730,Z2481,Z3564⟩,⟨Z943,(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4003,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1458 21),Z2369,Z3357⟩,⟨(R u79 Z763 79),Z1782,Z2560,Z3632⟩,⟨Z989,Z1958,Z2771,Z3854⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4025,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1214,Z2250,Z3198⟩,⟨⟨(R u12 Z516 12),Z4141,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1546,Z2399,Z3449⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),Z2594,Z3707⟩,⟨Z1038,(R u101 Z2000 101),Z2824,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1086 21),(R u57 Z2074 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4081,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2330,Z3252⟩,⟨(R u79 Z648 79),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2429,Z3517⟩,⟨Z922,(R u37 Z1882 37),(R u56 Z2654 56),Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),Z2144,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z403,Z4099,Z403,Z403⟩,(R u91 Z1375 91),Z2350,Z3323⟩,⟨Z715,(R u100 Z1749 100),Z2485,Z3570⟩,⟨(R Z962 u27 27),(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1189 56),(R (R Z2193 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z492,Z4127,Z492,Z492⟩,(R u85 Z1481 85),Z2373,Z3378⟩,⟨(R u79 Z773 79),(R Z1788 u36 36),(R Z2567 u58 58),Z3644⟩,⟨Z1001,(R u37 Z1969 37),Z2798,Z3861⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2272 u76 76) u124 124),(R Z3206 u122 122)⟩,⟨⟨(R u79 Z551 79),Z4146,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1553,Z2409,Z3458⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1853 100),(R Z2616 u59 59),Z3713⟩,⟨(R u21 Z1044 21),(R u56 Z2025 56),Z2852,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3900,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u100 Z2042 100),(R u56 Z2860 56)⟩,⟨⟨Z262,Z4037,Z262,Z262⟩,(R u57 Z1254 57),(R u37 Z2285 37),Z3225⟩,⟨⟨(R u91 Z558 91),Z4152,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1592 91),(R u79 Z2415 79),Z3500⟩,⟨Z897,(R u100 Z1865 100),Z2639,Z3721⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3948,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1107 85),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z343 79),Z4086,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1325,Z2339,(R Z3262 u123 123)⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R u37 (R u1 Z1678 1) 37),(R (R Z2459 u16 16) u64 64),Z3525⟩,⟨Z927,(R u101 Z1894 101),(R u56 Z2665 56),Z3776⟩⟩,⟨⟨⟨Z88,Z3995,Z88,Z88⟩,(R u85 Z1157 85),Z2156,Z3105⟩,⟨⟨(R u1 Z421 1),Z4115,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u91 Z1390 91) u123 123),Z2359,Z3331⟩,⟨Z722,(R u100 Z1754 100),Z2511,Z3614⟩,⟨(R u91 Z971 91),(R u101 Z1936 101),(R u56 Z2764 56),Z3829⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,(R u32 Z1196 32),Z2201,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,Z1496,Z2382,Z3432⟩,⟨(R u79 Z807 79),(R u100 Z1800 100),Z2580,Z3663⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),(R u56 Z2811 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R u100 Z2050 100),(R u56 Z2869 56)⟩,⟨⟨Z286,Z4042,Z286,Z286⟩,(R u121 Z1271 121),(R u101 Z2310 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4158,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,(R u91 (R u79 Z1598 79) 91),Z2420,Z3506⟩,⟨Z901,(R u100 Z1869 100),(R Z2645 u123 123),Z3746⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3954,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1111 85),Z2112,(R u121 Z2939 121)⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,(R Z1336 u122 122),Z2343,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨Z698,(R u101 (R u65 Z1704 65) 101),Z2471,Z3559⟩,⟨Z933,Z1905,(R u100 Z2689 100),Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R Z2167 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1422 91),Z2366,Z3341⟩,⟨(R u79 Z755 79),Z1758,Z2548,Z3618⟩,⟨Z981,(R u101 Z1940 101),(R u56 Z2768 56),Z3833⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4021,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u56 (R u32 Z1200 32) 56),(R Z2220 u123 123),Z3186⟩,⟨⟨(R Z509 u76 76),(R Z4138 u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1543,Z2388,Z3437⟩,⟨Z830,Z1810,(R Z2591 u122 122),Z3670⟩,⟨Z1024,(R u101 Z1996 101),(R u56 Z2815 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),Z2064,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z293,(R Z4047 u124 124),Z293,Z293⟩,Z1288,(R u101 Z2322 101),(R Z3237 u59 59)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4165 u124 124),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R u79 Z2426 79),Z3512⟩,⟨Z908,(R u37 Z1878 37),Z2649,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z400,Z4094,Z400,Z400⟩,(R Z1340 u122 122),Z2347,Z3319⟩,⟨Z703,Z1732,Z2482,Z3566⟩,⟨Z946,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,Z2181,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1461 21),Z2370,Z3359⟩,⟨(R u79 Z765 79),Z1783,(R Z2562 u58 58),Z3635⟩,⟨Z990,(R u37 Z1959 37),Z2778,Z3858⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,Z1220,(R u100 Z2251 100),Z3199⟩,⟨⟨(R u12 Z521 12),Z4142,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1547 u96 96),(R Z2404 u15 15),Z3452⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1846 100),Z2606,Z3708⟩,⟨Z1039,Z2009,Z2849,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),(R u57 Z2076 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2332,Z3257⟩,⟨Z654,Z1659,Z2435,Z3519⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),Z2656,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),Z2145,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,(R u91 Z1379 91),Z2353,Z3325⟩,⟨Z718,(R u100 Z1750 100),Z2486,Z3608⟩,⟨(R u91 Z967 91),(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1190 32),(R (R Z2194 u44 44) u59 59),Z3155⟩,⟨⟨Z495,Z4128,Z495,Z495⟩,(R u85 Z1482 85),Z2374,Z3380⟩,⟨(R u79 Z774 79),(R u100 Z1796 100),Z2571,Z3645⟩,⟨Z1008,(R u37 Z1970 37),Z2799,Z3862⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4031 u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1234 u96 96) u120 120),Z2276,(R Z3207 u122 122)⟩,⟨⟨(R u91 Z554 91),Z4147,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u32 Z1557 32),Z2411,Z3488⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1857 100),(R Z2618 u59 59),Z3715⟩,⟨(R u21 Z1046 21),Z2026,(R Z2853 u120 120),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1061 85),(R u100 Z2044 100),(R u56 Z2862 56)⟩,⟨⟨Z265,Z4039,Z265,Z265⟩,(R Z1256 u27 27),(R u37 Z2287 37),Z3226⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4153,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,(R u79 Z1595 79),Z2416,Z3501⟩,⟨Z898,(R u100 Z1866 100),(R Z2641 u123 123),Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3950,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z344 79),Z4087,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1326,Z2340,(R Z3263 u123 123)⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3543⟩,⟨Z929,(R u101 Z1895 101),(R u100 Z2676 100),Z3778⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3996,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),Z2161,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u91 Z1391 91) u123 123),Z2361,Z3333⟩,⟨Z723,Z1755,(R u121 Z2516 121),Z3615⟩,⟨Z972,(R u101 Z1937 101),(R u56 Z2765 56),Z3830⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R u56 (R u32 Z1197 32) 56),Z2214,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z506 u76 76),Z4134,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1532,Z2383,Z3433⟩,⟨(R u79 Z812 79),(R u100 Z1801 100),Z2586,Z3665⟩,⟨Z1017,(R u101 Z1986 101),(R u56 Z2812 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2052,(R u56 Z2872 56)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2316 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4159,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u79 Z1599 79),(R u79 Z2421 79),Z3508⟩,⟨Z903,(R u100 Z1870 100),(R Z2646 u123 123),Z3749⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3956,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),Z2117,(R u121 Z2940 121)⟩,⟨⟨Z365,Z4091,Z365,Z365⟩,(R Z1337 u122 122),Z2344,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨Z699,Z1712,Z2477,Z3560⟩,⟨Z934,(R u37 Z1906 37),(R (R Z2695 u120 120) u124 124),Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4001,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R Z2168 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z446 65),(R Z4121 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2367,Z3351⟩,⟨(R u79 Z756 79),Z1763,Z2551,Z3619⟩,⟨(R u91 Z982 91),(R u101 Z1941 101),(R u56 Z2769 56),Z3835⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4023,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u56 Z1201 56),(R Z2221 u123 123),Z3187⟩,⟨⟨(R Z511 u76 76),Z4139,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1544,Z2390,Z3439⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R Z2592 u122 122),Z3690⟩,⟨Z1036,(R u101 Z1997 101),(R u56 Z2816 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3915 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1082 21),(R u57 Z2067 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z295 u69 69),Z4048,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),Z2325,Z3245⟩,⟨⟨(R u79 Z645 79),(R Z4166 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R u79 Z2427 79),Z3514⟩,⟨Z920,(R u37 Z1879 37),Z2651,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),(R (R Z2142 u10 10) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z401,(R Z4097 u124 124),Z401,Z401⟩,(R u91 Z1372 91),Z2348,Z3321⟩,⟨Z708,(R Z1734 u36 36),Z2483,Z3568⟩,⟨(R Z957 u27 27),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2188,(R u121 Z3143 121)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R u21 Z1462 21),Z2371,Z3372⟩,⟨(R u79 Z771 79),Z1785,(R Z2563 u58 58),Z3639⟩,⟨Z992,(R u37 Z1960 37),Z2796,Z3859⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4027,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1230 u96 96) u120 120),(R u100 Z2254 100),Z3204⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4143,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R Z1548 u96 96),(R Z2406 u15 15),Z3454⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1849 100),Z2610,Z3710⟩,⟨Z1040,Z2011,Z2850,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z334 79),Z4083,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2333,(R Z3258 u123 123)⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),Z2437,Z3521⟩,⟨Z924,(R u101 Z1889 101),(R u56 Z2658 56),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),Z2147,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,(R u91 Z1381 91),Z2354,Z3326⟩,⟨Z719,(R u100 Z1751 100),Z2487,Z3610⟩,⟨Z968,(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101),Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨Z502,(R Z4130 u124 124),Z502,Z502⟩,(R u85 Z1488 85),Z2375,Z3395⟩,⟨(R u79 Z775 79),(R u100 Z1797 100),Z2573,Z3649⟩,⟨(R Z1011 u28 28),(R u37 Z1971 37),(R Z2802 u120 120),Z3863⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4032,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1235,(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4148,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,(R u32 Z1562 32),(R u79 Z2412 79),Z3491⟩,⟨Z883,(R u100 Z1860 100),(R Z2619 u59 59),Z3716⟩,⟨(R u21 Z1052 21),(R u56 Z2027 56),(R Z2854 u120 120),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3905,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1062 85),Z2046,(R u56 Z2863 56)⟩,⟨⟨(R Z270 u5 5),Z4040,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2290 37),Z3227⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R Z4156 u124 124),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,(R u91 (R u79 Z1596 79) 91),(R u79 Z2417 79),Z3503⟩,⟨Z899,(R u100 Z1867 100),(R Z2642 u123 123),Z3724⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3951,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z346 79),Z4088,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1328,Z2341,Z3293⟩,⟨(R (R Z695 u16 16) u30 30),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3555⟩,⟨Z930,(R u101 Z1898 101),Z2677,Z3780⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u91 Z1392 91) u123 123),Z2362,Z3337⟩,⟨(R u79 Z751 79),Z1756,Z2537,Z3616⟩,⟨(R u91 Z979 91),(R u101 Z1938 101),(R u56 Z2766 56),Z3831⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4017,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u56 Z1198 56),(R Z2217 u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z507 u76 76),Z4135,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1533,Z2385,Z3434⟩,⟨Z818,Z1808,(R Z2588 u122 122),Z3666⟩,⟨Z1020,(R u101 Z1987 101),(R u56 Z2813 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u100 Z2055 100),(R u56 Z2875 56)⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2317 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4160,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u79 Z2424 79),Z3509⟩,⟨Z904,(R u37 Z1873 37),Z2647,Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3958 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R (R Z2138 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,(R Z1338 u122 122),Z2345,Z3317⟩,⟨Z700,Z1729,Z2480,Z3563⟩,⟨Z936,(R u37 Z1907 37),Z2700,Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R Z2169 u122 122),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1447,Z2368,Z3352⟩,⟨(R u79 Z757 79),Z1765,Z2557,Z3620⟩,⟨Z985,Z1957,Z2770,Z3837⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4024,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u56 (R u32 Z1202 32) 56),(R Z2222 u123 123),Z3188⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1545,Z2394,Z3445⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R Z2593 u122 122),Z3694⟩,⟨Z1037,(R u101 Z1998 101),Z2823,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R u57 Z2070 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2329,Z3246⟩,⟨⟨(R u79 Z647 79),Z4167,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u79 Z2428 79),Z3515⟩,⟨Z921,(R u37 Z1880 37),(R u56 Z2652 56),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z402,(R Z4098 u124 124),Z402,Z402⟩,(R u91 Z1373 91),Z2349,Z3322⟩,⟨Z709,(R Z1735 u36 36),Z2484,Z3569⟩,⟨(R Z960 u27 27),(R u37 Z1912 37),(R u37 (R u21 Z2720 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1187 32),(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,(R u85 Z1475 85),Z2372,Z3375⟩,⟨(R u79 Z772 79),(R Z1787 u36 36),(R Z2565 u58 58),Z3641⟩,⟨Z995,(R u37 Z1961 37),Z2797,Z3860⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4028,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1232 u96 96) u120 120),(R u100 Z2260 100),(R Z3205 u122 122)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4145 u124 124),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R Z1550 u96 96),(R Z2408 u15 15),Z3456⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1852 100),(R Z2615 u59 59),Z3712⟩,⟨Z1041,(R u56 Z2019 56),Z2851,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1105 85),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z335 79),Z4084,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1316,Z2335,(R Z3259 u123 123)⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64),Z3522⟩,⟨Z925,(R u101 Z1890 101),(R u56 Z2660 56),Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1154,Z2150,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,(R u91 Z1384 91),Z2356,Z3327⟩,⟨Z720,(R u100 Z1752 100),Z2488,Z3612⟩,⟨Z969,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1192 56),Z2198,Z3166⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u85 Z1490 85),Z2377,Z3427⟩,⟨(R u79 Z776 79),(R u100 Z1798 100),Z2574,Z3651⟩,⟨(R Z1013 u28 28),(R u37 Z1972 37),(R Z2803 u120 120),Z3864⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4033,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1242 57),(R u37 Z2281 37),(R Z3210 u122 122)⟩,⟨⟨(R u79 Z556 79),Z4149,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1579 u15 15) u27 27),Z2413,Z3495⟩,⟨Z894,(R u100 Z1861 100),(R Z2620 u59 59),Z3718⟩,⟨(R u21 Z1057 21),(R u56 Z2031 56),(R Z2855 u120 120),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
