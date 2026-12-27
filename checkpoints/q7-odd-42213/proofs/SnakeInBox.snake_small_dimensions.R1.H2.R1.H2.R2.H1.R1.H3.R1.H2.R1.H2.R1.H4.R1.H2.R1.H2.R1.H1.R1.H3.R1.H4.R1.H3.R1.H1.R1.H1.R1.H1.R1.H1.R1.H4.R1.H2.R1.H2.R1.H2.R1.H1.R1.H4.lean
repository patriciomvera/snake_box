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
private def s2710618 : Store4 := (node (node (node (node (node (lf 57349) (lf 12027736546106338197510) (lf 8523735143) (lf 57349)) (node (lf 936836693155217544) (lf 6510223437) (lf 140754603163870) (lf 936836693155217544)) (node (lf 1859747) (lf 68725987057749) (lf 3309933) (lf 1859747)) (node (lf 846777897163571364) (lf 9445746396616225063072) (lf 123157382692916) (lf 846777897163571364))) (node (node (lf 2483101701) (lf 972891882010476680) (lf 60480388137040) (lf 2483101701)) (node (lf 5704687645) (lf 14698602707) (lf 3178761) (lf 5704687645)) (node (lf 8412526040113556504708) (lf 139103053766813) (lf 1179755) (lf 8412526040113556504708)) (node (lf 483379) (lf 1062977070778040516) (lf 15436636262) (lf 483379))) (node (node (lf 10134560903) (lf 1679437) (lf 8389615675) (lf 10134560903)) (node (lf 14698127515) (lf 51682885648406) (lf 3260715) (lf 14698127515)) (node (lf 1044928033423917192) (lf 69825498701903) (lf 1376419) (lf 1044928033423917192)) (node (lf 851282596235411612) (lf 1044962122311188646) (lf 139652204838996) (lf 851282596235411612))) (node (node (lf 11342585993) (lf 6376005711) (lf 141304224653533) (lf 11342585993)) (node (lf 122056529363094) (lf 6376104027) (lf 3342663) (lf 122056529363094)) (node (lf 16040452263) (lf 140202699579599) (lf 12080971828) (lf 16040452263)) (node (lf 55531042021381) (lf 876643) (lf 15772450916) (lf 55531042021381)))) (node (node (node (lf 548883) (lf 15503909063) (lf 140203773452463) (lf 548883)) (node (lf 12013756563) (lf 15101206733) (lf 17249059068) (lf 12013756563)) (node (lf 1315106069256880132) (lf 68725987057693) (lf 3187075) (lf 1315106069256880132)) (node (lf 103366442524836) (lf 15504023779) (lf 15772057652) (lf 103366442524836))) (node (node (lf 4630814725) (lf 1044953874766004360) (lf 811091) (lf 4630814725)) (node (lf 5838659591) (lf 6241820741) (lf 3244315) (lf 5838659591)) (node (lf 96218610196615) (lf 123709890863261) (lf 98966515908636) (lf 96218610196615)) (node (lf 12685107355) (lf 1062977070777794724) (lf 1925315) (lf 12685107355))) (node (node (lf 11208417415) (lf 6241755205) (lf 17114833147) (lf 11208417415)) (node (lf 88521223397517) (lf 119311441748119) (lf 3309875) (lf 88521223397517)) (node (lf 1417379) (lf 12913288357932669026382) (lf 1597475) (lf 1417379)) (node (lf 21341651002) (lf 7047274597) (lf 14362173526) (lf 21341651002))) (node (node (lf 112710479126669) (lf 7449862223) (lf 1153060609606910140) (lf 112710479126669)) (node (lf 10805813393) (lf 4501428942933745877018) (lf 3260747) (lf 10805813393)) (node (lf 3959857203) (lf 9371954918371161194702) (lf 14362673238) (lf 3959857203)) (node (lf 15369609413) (lf 1925347) (lf 15772467302) (lf 15369609413)))) (node (node (node (lf 1597573) (lf 127008023044231) (lf 1076488969238724782) (lf 1597573)) (node (lf 434195) (lf 1728595) (lf 3187075) (lf 434195)) (node (lf 99517145063557) (lf 68725718491165) (lf 1376400) (lf 99517145063557)) (node (lf 12349489318) (lf 59930162274341) (lf 14228676692) (lf 12349489318))) (node (node (lf 13221798021) (lf 876623) (lf 2056371) (lf 13221798021)) (node (lf 1237127) (lf 118761551708356) (lf 3326245) (lf 1237127)) (node (lf 127004935774343) (lf 139103053717661) (lf 117658213859356) (lf 127004935774343)) (node (lf 1126003273486450842) (lf 495453140528414790) (lf 17047249022) (lf 1126003273486450842))) (node (node (lf 1122313) (lf 15906513101) (lf 17114816699) (lf 1122313)) (node (lf 990879889489084556) (lf 972895731106496662) (lf 3350935) (lf 990879889489084556)) (node (lf 1532067) (lf 123710025162959) (lf 14362632278) (lf 1532067)) (node (lf 680003) (lf 15638257893) (lf 125359358771296) (lf 680003))) (node (node (lf 13892722831) (lf 14966972615) (lf 2089087) (lf 13892722831)) (node (lf 1335331) (lf 9224371956933029675162) (lf 3277149) (lf 1335331)) (node (lf 12550840499) (lf 6510329948) (lf 1376363) (lf 12550840499)) (node (lf 125908377247941) (lf 7315693645) (lf 16913358972) (lf 125908377247941)))) (node (node (node (lf 1597587) (lf 14564253833) (lf 909421) (lf 1597587)) (node (lf 696349) (lf 5839151123) (lf 3260675) (lf 696349)) (node (lf 125906229502117) (lf 123709890978005) (lf 14362476630) (lf 125906229502117)) (node (lf 11946737814) (lf 486445941139210276) (lf 15033983072) (lf 11946737814))) (node (node (lf 4764803079) (lf 1794253) (lf 137454121795762) (lf 4764803079)) (node (lf 180232) (lf 52232641470535) (lf 3309863) (lf 180232)) (node (lf 8486285992611741450374) (lf 53332690034775) (lf 15771861020) (lf 8486285992611741450374)) (node (lf 103915996946589) (lf 495452590436827174) (lf 126458065109076) (lf 103915996946589))) (node (node (lf 11342520455) (lf 15906480269) (lf 68727664902236) (lf 11342520455)) (node (lf 14966595735) (lf 14564384981) (lf 3342661) (lf 14966595735)) (node (lf 15906218149) (lf 17114603743) (lf 1335403) (lf 15906218149)) (node (lf 1728707) (lf 128108541542568) (lf 138553498501216) (lf 1728707))) (node (node (lf 7674566190327676371080) (lf 16040714383) (lf 69827176546398) (lf 7674566190327676371080)) (node (lf 811043) (lf 53332555816989) (lf 3318163) (lf 811043)) (node (lf 12550824083) (lf 8302034753247350751392) (lf 12080144436) (lf 12550824083)) (node (lf 1630279) (lf 139104127590573) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 155653) (lf 14430101703) (lf 7449927759) (lf 155653)) (node (lf 188435) (lf 15101206735) (lf 140754603065566) (lf 188435)) (node (lf 1351717) (lf 53332555767837) (lf 3342701) (lf 1351717)) (node (lf 103366442524850) (lf 1859683) (lf 125356405981236) (lf 103366442524850))) (node (node (lf 4630585349) (lf 1044949476048404616) (lf 1007715) (lf 4630585349)) (node (lf 10182981059645553131524) (lf 14430134419) (lf 3326221) (lf 10182981059645553131524)) (node (lf 1368103) (lf 123709890928845) (lf 17046831230) (lf 1368103)) (node (lf 483355) (lf 1062977070778040484) (lf 876611) (lf 483355))) (node (node (lf 11208302727) (lf 5436448837) (lf 8523833435) (lf 11208302727)) (node (lf 120409073885339) (lf 47834259308566) (lf 3309867) (lf 120409073885339)) (node (lf 876603) (lf 69825364451415) (lf 12080021539) (lf 876603)) (node (lf 1135011022429913260) (lf 1071984270166769830) (lf 123159664394326) (lf 1135011022429913260))) (node (node (lf 147339658502148) (lf 7449747535) (lf 141304224653501) (lf 147339658502148)) (node (lf 122056529363086) (lf 6241869907) (lf 3162443) (lf 122056529363086)) (node (lf 16040452239) (lf 14967038159) (lf 1376323) (lf 16040452239)) (node (lf 11953868503918561476612) (lf 1007723) (lf 138553766936676) (lf 11953868503918561476612)))) (node (node (node (lf 9518817198302440767492) (lf 14430036103) (lf 131407143362735) (lf 9518817198302440767492)) (node (lf 14161240211) (lf 14027432081) (lf 17249059040) (lf 14161240211)) (node (lf 99517413531813) (lf 68725718556749) (lf 3219847) (lf 99517413531813)) (node (lf 12416606375) (lf 8634112179769926238370) (lf 138550545711156) (lf 12416606375))) (node (node (lf 13221568645) (lf 647245) (lf 67076786634802) (lf 13221568645)) (node (lf 1237139) (lf 50583239802948) (lf 3227941) (lf 1237139)) (node (lf 127005338443943) (lf 139103322218653) (lf 10469531676) (lf 127005338443943)) (node (lf 16845873339) (lf 1892455) (lf 16912449603) (lf 16845873339))) (node (node (lf 13355901063) (lf 7315497029) (lf 16980599003) (lf 13355901063)) (node (lf 103914654638235) (lf 122609976533143) (lf 3326259) (lf 103914654638235)) (node (lf 1532077) (lf 12913288357382577635406) (lf 1335363) (lf 1532077)) (node (lf 1597507) (lf 7047274597) (lf 15772336214) (lf 1597507))) (node (node (lf 918828891648401540) (lf 14027448519) (lf 1153060609606779068) (lf 918828891648401540)) (node (lf 15100813469) (lf 14967087323) (lf 3293515) (lf 15100813469)) (node (lf 3557187603) (lf 1843297) (lf 15033761888) (lf 3557187603)) (node (lf 15369674949) (lf 2056427) (lf 138553901154406) (lf 15369674949)))) (node (node (node (lf 1335431) (lf 8486466157489704943750) (lf 1144045712696787118) (lf 1335431)) (node (lf 696339) (lf 5839167571) (lf 3195139) (lf 696339)) (node (lf 125906229469349) (lf 105180088500219139439820828) (lf 12080775220) (lf 125906229469349)) (node (lf 12349489302) (lf 486445941139456068) (lf 14362001475) (lf 12349489302))) (node (node (lf 882795696314450053) (lf 12175328519692063703106) (lf 1859795) (lf 882795696314450053)) (node (lf 14429642887) (lf 120960574963908) (lf 3211559) (lf 14429642887)) (node (lf 15503581351) (lf 139103053652125) (lf 123155772080156) (lf 15503581351)) (node (lf 103916399665309) (lf 495453140528414758) (lf 117661971955796) (lf 103916399665309))) (node (node (lf 145136138895364) (lf 14832738501) (lf 16846119099) (lf 145136138895364)) (node (lf 990895282853224602) (lf 999917878962077846) (lf 3178821) (lf 990895282853224602)) (node (lf 1053944579064430754) (lf 140202833862871) (lf 15033720928) (lf 1053944579064430754)) (node (lf 811075) (lf 128108608659625) (lf 126458870415456) (lf 811075))) (node (node (lf 11745222791) (lf 16040714439) (lf 8523833455) (lf 11745222791)) (node (lf 303139) (lf 1810525) (lf 3293533) (lf 303139)) (node (lf 12148170899) (lf 6510329936) (lf 1925288) (lf 12148170899)) (node (lf 125907840311429) (lf 8389501005) (lf 17046683755) (lf 125907840311429)))) (node (node (node (lf 873787397950718084) (lf 14027366537) (lf 909393) (lf 873787397950718084)) (node (lf 434181) (lf 14430150867) (lf 3293443) (lf 434181)) (node (lf 125906229436549) (lf 123709890977949) (lf 15033565280) (lf 125906229436549)) (node (lf 12416622761) (lf 130307497681061) (lf 15301640259) (lf 12416622761))) (node (node (lf 2617434119) (lf 1695939) (lf 2056315) (lf 2617434119)) (node (lf 1270046982634954770) (lf 47834326425623) (lf 3326247) (lf 1270046982634954770)) (node (lf 101716168335525) (lf 69825498701915) (lf 138548935098396) (lf 101716168335525)) (node (lf 139100905971885) (lf 131407143297191) (lf 14227955796) (lf 139100905971885))) (node (node (lf 92918464454789) (lf 8707854109071898083468) (lf 8389607532) (lf 92918464454789)) (node (lf 14966546583) (lf 15101272279) (lf 3211591) (lf 14966546583)) (node (lf 15906349229) (lf 140202699612375) (lf 1925283) (lf 15906349229)) (node (lf 1859779) (lf 1925227) (lf 139653010145376) (lf 1859779))) (node (node (lf 936828446616682632) (lf 8781650092566125265038) (lf 141304358887647) (lf 936828446616682632)) (node (lf 1351843) (lf 68725718605909) (lf 3342687) (lf 1351843)) (node (lf 1482805) (lf 9445746397716005191840) (lf 13087703092) (lf 1482805)) (node (lf 56630687948871) (lf 1067481769849749676) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 155655) (lf 15503843527) (lf 8523735119) (lf 155655)) (node (lf 417811) (lf 14027448465) (lf 140204511707358) (lf 417811)) (node (lf 55528894275589) (lf 68725987057741) (lf 3285391) (lf 55528894275589)) (node (lf 101167217918116) (lf 6913040483) (lf 126455917625396) (lf 101167217918116))) (node (node (lf 303109) (lf 1044953874094915720) (lf 1007699) (lf 303109)) (node (lf 1237015) (lf 8043744303020015894674) (lf 3277077) (lf 1237015)) (node (lf 161630826807302) (lf 139103322218709) (lf 10940022812) (lf 161630826807302)) (node (lf 1007675) (lf 1044961022799544484) (lf 1925187) (lf 1007675))) (node (node (lf 13355786375) (lf 6241787981) (lf 8523833403) (lf 13355786375)) (node (lf 1286173) (lf 51682885550102) (lf 3326251) (lf 1286173)) (node (lf 163834346553378) (lf 69825364418639) (lf 12080930868) (lf 163834346553378)) (node (lf 1135011022429847708) (lf 1071983720075411622) (lf 125358687682646) (lf 1135011022429847708))) (node (node (lf 86321394720901) (lf 6375989319) (lf 139104127525053) (lf 86321394720901)) (node (lf 122056529330318) (lf 8255152219) (lf 3195211) (lf 122056529330318)) (node (lf 130853629116558) (lf 17114587351) (lf 1597608) (lf 130853629116558)) (node (lf 11953940561512599404548) (lf 1941739) (lf 139653278580836) (lf 11953940561512599404548)))) (node (node (node (lf 1106053) (lf 15503777927) (lf 140203773255855) (lf 1106053)) (node (lf 945853788618670227) (lf 123709085556881) (lf 17249042656) (lf 945853788618670227)) (node (lf 95119098552453) (lf 51132995575837) (lf 10470162460) (lf 95119098552453)) (node (lf 12416508055) (lf 1876069) (lf 139650057355316) (lf 12416508055))) (node (node (lf 11074117765) (lf 745549) (lf 2056419) (lf 11074117765)) (node (lf 14429642899) (lf 990910679573217476) (lf 3260709) (lf 14429642899)) (node (lf 11342766215) (lf 139103053717709) (lf 13087506460) (lf 11342766215)) (node (lf 12550824091) (lf 61029808365639) (lf 16913031292) (lf 12550824091))) (node (node (lf 13356032135) (lf 7315628109) (lf 16980598971) (lf 13356032135)) (node (lf 121508719730829) (lf 999917878962176198) (lf 3211583) (lf 121508719730829)) (node (lf 1433763) (lf 123710025195735) (lf 1597603) (lf 1433763)) (node (lf 565315) (lf 860263) (lf 138552827412566) (lf 565315))) (node (node (lf 9731956871) (lf 16040730831) (lf 1139548160517701820) (lf 9731956871)) (node (lf 15100813457) (lf 14967070875) (lf 3342667) (lf 15100813457)) (node (lf 11289668610479358230546) (lf 53332690051153) (lf 15302197348) (lf 11289668610479358230546)) (node (lf 14295801989) (lf 1941613) (lf 139653412798566) (lf 14295801989)))) (node (node (node (lf 1597575) (lf 14564253893) (lf 7449976937) (lf 1597575)) (node (lf 237573) (lf 6107603027) (lf 3227907) (lf 237573)) (node (lf 125905424130181) (lf 105181121531399715726917660) (lf 1597584) (lf 125905424130181)) (node (lf 101167016493206) (lf 486445941139456036) (lf 14362894422) (lf 101167016493206))) (node (node (lf 1105927) (lf 1695949) (lf 1859763) (lf 1105927)) (node (lf 1761431) (lf 120960776315076) (lf 3227943) (lf 1761431)) (node (lf 127005338427527) (lf 9298167940976811344076) (lf 125354795368476) (lf 127005338427527)) (node (lf 139100906021045) (lf 468430992672604198) (lf 123159530176596) (lf 139100906021045))) (node (node (lf 92918464454791) (lf 15906480325) (lf 9372081034554964132026) (lf 92918464454791)) (node (lf 990895282853224588) (lf 999917328870719638) (lf 3227973) (lf 990895282853224588)) (node (lf 12684992677) (lf 15101321431) (lf 15302156388) (lf 12684992677)) (node (lf 1614019) (lf 15638257833) (lf 15033262176) (lf 1614019))) (node (node (lf 927837190414786694) (lf 13893165199) (lf 8523833439) (lf 927837190414786694)) (node (lf 319523) (lf 53332555817045) (lf 3342685) (lf 319523)) (node (lf 1532083) (lf 6510313552) (lf 16912810108) (lf 1532083)) (node (lf 125908377182341) (lf 13429788191944845590604) (lf 17047576702) (lf 125908377182341)))) (node (node (node (lf 1089541) (lf 15638143173) (lf 893009) (lf 1089541)) (node (lf 696325) (lf 14698586323) (lf 3326211) (lf 696325)) (node (lf 6641602578041397330052) (lf 139103053766869) (lf 15302000740) (lf 6641602578041397330052)) (node (lf 12416614568) (lf 130307766132933) (lf 15302418532) (lf 12416614568))) (node (node (lf 4764917767) (lf 1794243) (lf 8523849851) (lf 4764917767)) (node (lf 10537361555) (lf 52232641372183) (lf 3195179) (lf 10537361555)) (node (lf 101716168335497) (lf 53332690001999) (lf 139648446742556) (lf 101716168335497)) (node (lf 139100905971869) (lf 1071984270166999238) (lf 15772319828) (lf 139100905971869))) (node (node (lf 9731907717) (lf 1695823) (lf 8389607516) (lf 9731907717)) (node (lf 87971266216078) (lf 15101272277) (lf 3227975) (lf 87971266216078)) (node (lf 15906218125) (lf 14967070935) (lf 16912769148) (lf 15906218125)) (node (lf 1613893) (lf 893035) (lf 126459138850916) (lf 1613893))) (node (node (lf 936836693155233932) (lf 1712209) (lf 1153061709118554334) (lf 936836693155233932)) (node (lf 1368227) (lf 68725718605853) (lf 3162467) (lf 1368227)) (node (lf 3557179428) (lf 9445746397716005126304) (lf 116560312827956) (lf 3557179428)) (node (lf 56630687883271) (lf 1135037413930401964) (lf 56630687883271) (lf 56630687883271))))) (node (node (node (node (lf 548871) (lf 13893165191) (lf 140203773452495) (lf 548871)) (node (lf 14161207443) (lf 123709085573265) (lf 141304359002337) (lf 14161207443)) (node (lf 1315079680977813508) (lf 53332555702301) (lf 3252619) (lf 1315079680977813508)) (node (lf 103366241173668) (lf 106993846205060452603936802) (lf 12080472116) (lf 103366241173668))) (node (node (lf 565253) (lf 1044953874766020744) (lf 1007667) (lf 565253)) (node (lf 5838659603) (lf 1744981) (lf 3326229) (lf 5838659603)) (node (lf 11745435815) (lf 123709890928797) (lf 11275567132) (lf 11745435815)) (node (lf 3959840795) (lf 1062975421309026468) (lf 1597547) (lf 3959840795))) (node (node (lf 11208351879) (lf 7315529805) (lf 8255135803) (lf 11208351879)) (node (lf 50579481247756) (lf 119311441748167) (lf 3277107) (lf 50579481247756)) (node (lf 1433773) (lf 12913153249393756520526) (lf 548899) (lf 1433773)) (node (lf 1040443) (lf 1908841) (lf 126458199326806) (lf 1040443))) (node (node (lf 95118293082253) (lf 7449731143) (lf 1153060609606910172) (lf 95118293082253)) (node (lf 122056126677134) (lf 8255168603) (lf 3244363) (lf 122056126677134)) (node (lf 1466419) (lf 17114587343) (lf 14228455508) (lf 1466419)) (node (lf 14295867589) (lf 1958123) (lf 15435915366) (lf 14295867589)))) (node (node (node (lf 1335429) (lf 127007486173319) (lf 1144045712696983758) (lf 1335429)) (node (lf 237587) (lf 15101206673) (lf 3162371) (lf 237587)) (node (lf 125905692598437) (lf 68725718556701) (lf 1335440) (lf 125905692598437)) (node (lf 12013854871) (lf 59930162520133) (lf 14227767363) (lf 12013854871))) (node (node (lf 13221601413) (lf 745551) (lf 2056403) (lf 13221601413)) (node (lf 14429642899) (lf 120960776315090) (lf 3309861) (lf 14429642899)) (node (lf 15503532199) (lf 121510330736797) (lf 116558702215196) (lf 15503532199)) (node (lf 16845856923) (lf 56631493189671) (lf 17046683715) (lf 16845856923))) (node (node (lf 7305658333200028598407) (lf 14832771277) (lf 17114816731) (lf 7305658333200028598407)) (node (lf 846764701413228684) (lf 999917878962176150) (lf 3277119) (lf 846764701413228684)) (node (lf 1532079) (lf 15101321435) (lf 14228414548) (lf 1532079)) (node (lf 581699) (lf 860261) (lf 139652339056726) (lf 581699))) (node (node (lf 11745239183) (lf 14027448463) (lf 1153060608667254972) (lf 11745239183)) (node (lf 123705863938193) (lf 14698569883) (lf 3178845) (lf 123705863938193)) (node (lf 1482931) (lf 53332622934096) (lf 15436415078) (lf 1482931)) (node (lf 15369543813) (lf 8389501029) (lf 16912449643) (lf 15369543813)))) (node (node (node (lf 1335443) (lf 15638143175) (lf 7449976913) (lf 1335443)) (node (lf 434205) (lf 6107619411) (lf 3252619) (lf 434205)) (node (lf 99517413499013) (lf 105181121517887267174711324) (lf 14228258900) (lf 99517413499013)) (node (lf 12349390998) (lf 468429893160960036) (lf 15033172035) (lf 12349390998))) (node (node (lf 2617319431) (lf 1679555) (lf 1728691) (lf 2617319431)) (node (lf 14429642887) (lf 1761367) (lf 3260711) (lf 14429642887)) (node (lf 15503515783) (lf 1826911) (lf 126454307012636) (lf 15503515783)) (node (lf 139100906021021) (lf 495453140528185382) (lf 125358553464916) (lf 139100906021021))) (node (node (lf 9731907719) (lf 15906611405) (lf 2072701) (lf 9731907719)) (node (lf 10805764239) (lf 123709622509781) (lf 3293509) (lf 10805764239)) (node (lf 11611185293) (lf 15101321423) (lf 15436374118) (lf 11611185293)) (node (lf 1630403) (lf 15638241449) (lf 15772418144) (lf 1630403))) (node (node (lf 720655664502898824) (lf 16040845519) (lf 8523735135) (lf 720655664502898824)) (node (lf 417827) (lf 68725987057755) (lf 3211615) (lf 417827)) (node (lf 1466515) (lf 9445746397716005191888) (lf 17047027838) (lf 1466515)) (node (lf 8412670172895966150788) (lf 139104127590605) (lf 139654889193596) (lf 8412670172895966150788)))) (node (node (node (lf 73733) (lf 1044953874766020804) (lf 860241) (lf 73733)) (node (lf 696373) (lf 14295916691) (lf 3350935) (lf 696373)) (node (lf 8412490009117514285188) (lf 121510733455517) (lf 15436218470) (lf 8412490009117514285188)) (node (lf 1531963) (lf 130307497435301) (lf 15435874371) (lf 1531963))) (node (node (lf 4765048839) (lf 1053962173398220994) (lf 8389615707) (lf 4765048839)) (node (lf 12550643867) (lf 51682885648454) (lf 3244331) (lf 12550643867)) (node (lf 128105521160359) (lf 69825498701911) (lf 1376291) (lf 128105521160359)) (node (lf 139100905906333) (lf 1071984270166999206) (lf 138552693194836) (lf 139100905906333))) (node (node (lf 11342520453) (lf 5436465223) (lf 8389492828) (lf 11342520453)) (node (lf 999887088542466190) (lf 1794139) (lf 3293511) (lf 999887088542466190)) (node (lf 11745419407) (lf 17114587355) (lf 17046986878) (lf 11745419407)) (node (lf 55531042086981) (lf 909419) (lf 15301697636) (lf 55531042086981))) (node (node (lf 936836693155233928) (lf 6510223439) (lf 140754603163886) (lf 936836693155233928)) (node (lf 1466531) (lf 53332555767885) (lf 3309923) (lf 1466531)) (node (lf 103916265447589) (lf 9445746397715736690848) (lf 117659824472116) (lf 103916265447589)) (node (lf 12027664488512300269574) (lf 1957999) (lf 12027664488512300269574) (lf 12027664488512300269574))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e60fd833d057d 0x45e08b81b90311 0x6222fdc16f0325 0xa4c16045fd8222) (w 0x18061ea82228bff 0x1d2301c3610599 0x10d41df460582c6 0x182621782ae8c0f)) (q (w 0x1124233460b88ce 0xd4410182d28c1b 0x12de28284b68c1f 0x1392308c3850761) (w 0x112423546138a16 0x185e09783c08c2b 0x8241e046198412 0x187610482d08c37))) (q (q (w 0xafc30fc42508f1 0x188e0f382ac8c43 0x1852312c20b05a5 0x79c15a4615890e) (w 0x5a423c81c88c4f 0x5640a94629884e 0x130c27c84ea8c57 0x1312316c1450466)) (q (w 0x11aa262c145093e 0xcc4157462f837a 0x18ce10582d08c63 0x60a31ac12f0785) (w 0x49c0cb4637837a 0x18ee21b82d08c73 0x65231ec35505a5 0x112c178463f886e)))) (q (q (q (w 0x130e26181448c83 0x117a31bc16f0c6d 0xcbc313464387de 0x9c417683688c8b) (w 0xe9206ec0e501ba 0x112423e427183d6 0xda6283849485db 0xe841d2815907f9)) (q (w 0x6d40dd81528c8f 0x2c1b484e68c93 0x141c27343698466 0x193621183948c97) (w 0xafa327c16f0309 0xc841784651867e 0xfdc1d046538182 0x5e422684388cab))) (q (q (w 0x6dc0df815282f3 0x127624f849c836f 0xe4a24fc1730119 0x10e232bc2ab0852) (w 0x7741d0465982ea 0x5d40a9465b8556 0x197e21e84588cbb 0x54a330c44b0871)) (q (w 0x29405c466388a2 0x199e1f784588ccb 0xdd2334c0990a51 0x1254005466b84fa) (w 0x2fc0704495892e 0x19b61258458892f 0x3f4099865d0325 0x19c60b781808cdf))))) (q (q (q (q (w 0x1162339c12b02a5 0x27c2b0467587da 0x12fe25f81448cef 0x8ca33cc4230725) (w 0x6cc0a944e789ce 0x109422e41b38372 0x30417841b98556 0x19f6227835f0cf7)) (q (w 0xa8c0bc467f8542 0x1a06074808082f3 0x19a2341c1550305 0x2fc0d84669813e) (w 0x1a1e1fc83a28d0b 0x123e248848f0015 0x162a248c1b30305 0xc0c1b84689813e))) (q (q (w 0x1a3605282c48d17 0x198a347c3370909 0x26429e466387d6 0x199602886648d23) (w 0x14ba349c44908fd 0x14405c4695812e 0x7d60fa83a48d2f 0x34a065c0cb01cd)) (q (w 0xcfc2bb40e7817a 0x5dc21c46998ad2 0x2f4046469b853e 0xa7c34fc1770d3b) (w 0x1a8e14d82ce8d43 0x6b60d781ad0871 0x6be119861309ed 0x6a40e1434b8696)))) (q (q (q (w 0x1d60af80748c27 0xde2352c0a50585 0x27c2e046a786aa 0xe9412a83a28d53) (w 0x1ab60ee82b48d57 0xec2357c29b0561 0x1ace16186b18852 0x11e235ac06f00fd)) (q (w 0xe241e046b78802 0x1aee03380d48d73 0x1af6150834d0599 0x1afe05782a305a1) (w 0x1b06025804d0329 0x64a361c2730825 0xa241c046c5886e 0x1b261f7845a8d8f))) (q (q (w 0x11720b2c06f02c9 0xb5c35146cb887a 0x1a8e0ee839685af 0x16e2366c0bf01a5) (w 0x1141e046cf8802 0x127624e800a8da3 0x1fa369c06f01c9 0x46c0c246d580da)) (q (w 0x1b660b081908daf 0xeca36dc44908fe 0x83411346dd870a 0x1a0e34181848dbf) (w 0x1212370c123032d 0xe141da46e387fe 0x1b9e038827a8dcb 0x1b6e0b786db0c91)))))) (q (q (q (q (q (w 0x1352374c325055d 0x192e0f282330c96 0x1bae0168157023d 0x1d2302c2790c09) (w 0x3ec3754075808e 0x11561f584548dd7 0x84a207c3e7081d 0xf9c208421383ae)) (q (w 0xe2e0ed838a8823 0x7da152c1d90549 0xb6c30741f783aa 0x4e607e81388c1f) (w 0xfea209c3e70825 0xf941fe43fb87ca 0x47e07d811e87fb 0x48208ec0fb0239))) (q (q (w 0xf9c361412181f6 0xfd61ee83f48d87 0x5b207ac0f50249 0x7340f2412581ee) (w 0x7960e781fe82db 0x41a0ffc1cf0401 0x7340f1410781e6 0x8061f0838683c7)) (q (w 0x2a084c0f30211 0x124c00543878936 0x2e24c800a8927 0x51224cc4bd0289) (w 0x131c09241458982 0x12f626481248937 0x8ca092c4cb0249 0x139411944c189c6)))) (q (q (q (w 0x13262748232898f 0x8ca265c4eb0465 0x13fc100423389da 0x80627e820089c7) (w 0x802260c5090981 0x142c24942018a12 0x126628584988927 0x12aa263c50b098d)) (q (w 0x141c25a44ab8a0e 0x135628384d4896b 0x12b226ec50709b9 0x141400544ad8a0a) (w 0x51628281448017 0x135a264c5050991 0x13e426f44d789f2 0x139627c84f289bf))) (q (q (w 0x132a1c3c4f9070d 0x134425844cb89f2 0x12ee26884ba8963 0x128a253c4d1094d) (w 0x134409244a389a2 0x13462d4801a824b 0x6a11dc23b0035 0x75400d41d983b2)) (q (w 0x13a62a4801a83ab 0x6a275c5a70035 0x75c00d41cb8396 0x76e0ed801a83af) (w 0x6a11bc2370035 0x159400d423d847a 0x13ce2ce801a89db 0x6a27cc5910035))))) (q (q (q (q (w 0x16c400d44fd8b5a 0x14162ca801a89ff 0x6a283c5a10035 0x15ec00d45098b32) (w 0x145628a801a8a17 0x8fa00dc52d0035 0x153411f40198032 0x46008823e8a5b)) (q (w 0x14b200ac015047d 0x156c268423f8ab6 0xe2e080838a89a3 0x13aa078c0f109d1) (w 0x152c0e544e98ab2 0x76e08081da8397 0x802271c0f909c5 0x150427640f981f2))) (q (q (w 0x13ae2aa84f28403 0x13f2276c54f09f1 0x157c27f44f38aba 0x13f62a8850489f3) (w 0x142227fc5570a0d 0x151428545058aa6 0x142628785148a0f 0x65a00dc5250035)) (q (w 0xfb41d3450b8cde 0x7b40ec450f88be 0xc9415782b5053e 0xfec0ad846a8a2b) (w 0x152612a842f0a5b 0xc9430582af056a 0x1a0c0e281828a9b 0x18b22b2c43108a2)))) (q (q (q (w 0xe541cb83dd0496 0x164620085848af7 0x5bc2cac1110309 0x16761e785828b33) (w 0x119a2d0c3cf0bc9 0x4bc1df452d8a5a 0x16a626981e28b4f 0xfea2d6c6eb01a9)) (q (w 0x112424045b182b2 0x9fc14082328cdf 0x1bac22184788dd7 0x1bbe1f884208ddb) (w 0x194a378c1710d09 0x194e225835d0542 0x5cc15180ad0119 0x14041fa408d817a))) (q (q (w 0xcec1b841738996 0xfea379c2f50a03 0x113423546f584ae 0x129600584a48def) (w 0xaba280c2f90a01 0xd9416646f985b2 0x1bf605a82ce8df7 0x1bfe14d836505b2)) (q (w 0x188a301c2030c05 0xc741574623865a 0x1c0e20083b08e03 0x1940404705870a) (w 0x4400a84f88e0f 0x17404047098bea 0x15c36a470b80ca 0x4414280808dab))))))) (q (q (q (q (q (q (w 0xdd2386c06500ba 0xf7c210470f8502 0x9a4210471187ba 0x1c5620084208e27) (w 0x189238bc0b709f1 0xc041ba46258166 0x1c6e21e86c88e33 0x18ca38ec3e308b1)) (q (w 0x110422e40b38166 0x1be614d86f88c67 0x1c7e0e881cd0555 0xb32390c16f030d) (w 0x127426c47238412 0x1c960e6802703c6 0x1c9e14d82d9059d 0x1922394c3e10729))) (q (q (w 0x1cae07e83e702c2 0x28a38ec3dd0e39 0xf41da44a5894a 0x1cbe13483b08e5b) (w 0x13640f1473184ca 0xee01d872c8e67 0xe4a396c24303c5 0x23c18b4735870a)) (q (w 0x132424a84f10126 0x10c4235473789ce 0xf7c23c4739830e 0x9341c9473b87c6) (w 0x1cfe10483bc8e7b 0x11e23a0c3850075 0x1d0e1a0837304c6 0x116a394c3dd0e51)))) (q (q (q (w 0xc40ea46798cf2 0x1d1e09981988e8b 0x4400c801509d5 0x1d2e12182aa8e93) (w 0x1d3614d82d90c39 0x1d122d6c5ad0e41 0x2d40cc474581f6 0x1d4608183988e9f)) (q (w 0x195a3a9c437059d 0xe4a32bc243048e 0x75a3aac3dd07c2 0x6f439047578032) (w 0x4400a84fc8eb3 0x7223adc5cb0032 0x10b4242475d899e 0xa5614a82aa8ebf))) (q (q (w 0x1c8e16c829b0e45 0x1ea3b0c3ff08f1 0x132a06bc08101ae 0x1c223b1c3410676) (w 0x1702384c5f50032 0x2d40c9476586ca 0xc041b8476782de 0x1dae18483708ed3)) (q (w 0x60607f80fb0301 0x1d5e101820b0ead 0x11623b6c2430725 0xd8c166476f887e) (w 0x198411f47718406 0x19860ed81d701fe 0x87a1c5c3e90715 0x87a3b9c2270056))))) (q (q (q (q (w 0x10f423c41f783ee 0x1dde0cd856c8eeb 0xdca3bcc71f0b1d 0xfc0f247318e62) (w 0x98c12f83b08ef7 0x59c21542638e62 0x1df609381908e63 0x47a3bfc35b0599)) (q (w 0xc9415a411f83d6 0x1e0e05e82008f03 0x15b2368c0430da1 0x7b408f4785879e) (w 0x123c269816c823f 0x2ac05882008f0f 0x1e2e14d82d08f13 0x4e208fc11f0569))) (q (q (w 0x101423c478d8092 0x1e4614d82ac8f1f 0x120c24086d90cc5 0xb740f582ac8f27) (w 0x47e16e811e855b 0x1e561c283c90729 0x1c7a3cbc3890871 0x7b415a47998602)) (q (w 0x1e7607683788f37 0xef23cfc28f06f1 0x72a3d0c407040a 0xac23d1c0190022) (w 0xe7c15947a583d6 0x1e9e1ac8482873f 0x7da3d4c33108d9 0x7ac1d441f78ee6)))) (q (q (q (w 0x1eb6198879a8f57 0xe823d7c25507f5 0xb6431147b183d6 0x1e642d546238536) (w 0xe2409883c08f33 0xa241bc47b3841a 0xbcc19387788f6b 0x1ede0f582b48ef3)) (q (w 0x1e8e2d280150f45 0xe923dcc15d07f9 0xd5c1bc47bb8712 0x1efe0de80d28f7b) (w 0xde23e0c2090785 0x1f1619487c381d6 0xe4a3e3c0690101 0x1f260e981cd0796))) (q (q (w 0xb3a3c8c1eb0f21 0x169428547cb8542 0xc94243860c8f9b 0x65609781948f9f) (w 0x1c0e0e981cf0e05 0x72a08ec1570239 0x4540cc820d02ee 0x1f340ce813b0c2e)) (q (w 0xf441d283a102b2 0x59c0be47cd8712 0x66409d819c8fa3 0xe9408187d10326) (w 0x48c1dc47d182f6 0x10d4242819907fe 0xee60e981cf085a 0xf5c1da819d0dc1)))))) (q (q (q (q (q (w 0x167c1dc87d1078e 0x19442d781eb0f9a 0xcdc052817b03a6 0x73c0e882c3057e) (w 0xb742cb43b98b26 0xee604f858f0772 0x72c3e6c10d0281 0x1024106821902a6)) (q (w 0x5d40bb86070782 0x19442d78199086a 0x4bc16e83d50b2e 0x27c2c785a50a96) (w 0x73c0e882c3014a 0x694215454b8ac6 0x3d4259849902d2 0x152c2cf83cb0dca))) (q (q (w 0x7440e783b90b36 0x74c00385a30a8e 0x44c32740078b26 0x66c2b143b98336) (w 0x15e40b780a50326 0x7440e782c3000e 0x66c0c140078b26 0x152e16c80068a8f)) (q (w 0x1e62372c1bd030d 0xb6c0cd85970c6e 0x27c2bc80070ac6 0x152c2c780990a56) (w 0x4400c84ec800f 0xb0a2a5c5bd002a 0xb8411947998526 0x3d41da47d1849a)))) (q (q (q (w 0x1f561c486168fa7 0x1b9a3ebc3ef0725 0xa7c24f46e7850a 0xa0c14480148fb3) (w 0x1dfe150877e8fb7 0x1f523e6c05b0f99 0x9e420847d587a6 0x97c0ff47dd82c6)) (q (w 0x3cc07b817c8fbf 0x3de17986ca81e7 0x2ac058859901e1 0x3c60cd816f0326) (w 0x1f8624283370581 0xb52078c0f10a7d 0x1f8e19b853f816a 0x1a1a30fc61f0581))) (q (q (w 0xb643d247e58232 0xe2439f47e78536 0x19d633a83a28e7f 0x1fa6242842f05a9) (w 0x1fae21e833f08f1 0x3c607880f30a85 0xf02079c1eb0565 0x1a922a1c131041a)) (q (w 0x1fbe14887ed83f2 0xfea3f8c2510741 0x1c3a3f9c25902ba 0x10bc159470f85fe) (w 0x1fde19f83708feb 0xc5a3fcc4430855 0x109432847fb848a 0x1a123fec74304be))))) (q (q (q (q (w 0xe2430c468582ea 0x1ffe19886f88c33 0x3bc400c28f0e15 0x138e0e984e29007) (w 0x1ee207cc1d301f1 0xb643c847b984b2 0x20160cd85988f23 0x1d02403c3cb0db9)) (q (w 0xf743e847418796 0x18661e986188fa3 0x1c1228ac2dd0a29 0x11242b247058792) (w 0x5ce1ee81728acb 0x195a3ebc3cf0fad 0xbfc1194657848a 0x10bc1cf480985ea))) (q (q (w 0xcc4235846f0e72 0x1ebc159439f837a 0x1ce4237842f02b2 0x56619881bd0c5e) (w 0x1e1a317c7f301a9 0x121c176473981e2 0xe06147838085db 0x1e1e14c80a70585)) (q (w 0x10e23a4c5e10e91 0x20c39247af8892 0xb023f9c0f10172 0xce414b880b814e) (w 0x78c26984c1091e 0x7ec1b4480d81e2 0x3c42ff82bf014e 0x131c27b834886d3)))) (q (q (q (w 0x203e2d785f3098f 0xaaa408c2a105a9 0x1ce4409c23305f6 0xaaa40ac0f1093a) (w 0xf0a336c30b0cda 0x102424248178812 0x193632686c89033 0x1e3a40dc32b08d9)) (q (w 0x5cc210478f884a 0x151e0b7854682e7 0x116020804505a5 0x11e235ec2090d79) (w 0x37a40ec4430686 0x13840ff40df81da 0xd0c1a2862c903f 0xa1c008482181e2))) (q (q (w 0x121c337428d851a 0xef430280e49047 0x209621982b28c0b 0x209e1b9824506e1) (w 0x123a2bdc0f10af5 0x3c4005448f81e2 0x124e07884928017 0x125224ec0f10939)) (q (w 0x3c41c3449581e2 0x130e07884c2870f 0x12fa262c0f10989 0x3c424c44bf81e2) (w 0x51607881448933 0x1cda316c0f10c59 0x3c4252473781e2 0x3c60788724894b)))))))) (q (q (q (q (q (q (q (w 0x1fec392c4c909e1 0x1cfe1e8873e8ff7 0x12e61c384b901e9 0xe2409783d3077d) (w 0x14c24784a09053 0x4241c384ae80a7 0x12fc25a80f4891f 0x4400a85048943)) (q (w 0xb3a257c5d70032 0x1a52415c2a3015e 0x56c06a4695813e 0x3f4339415d82ba) (w 0x130427783128ce7 0x5f4012848e89df 0x11e41308420891f 0x53c0e0482d880a))) (q (q (w 0x5143ae41c1828e 0x19c60cd8670828b 0x1d7609882110781 0x20be19e833909cd) (w 0x65c0c981270cb9 0x16560cd85948cbb 0x7fa418c3d10f61 0x1ec2419c4e709ba)) (q (w 0x3c23d8c3e907ca 0x1e340c940f18122 0xf5c3d8478d8322 0xfac14d84388f63) (w 0x207a41ac16f07d2 0x7e43464837893a 0x20e61e2868d8332 0x169e1f383e90b4d)))) (q (q (q (w 0x20ee1f383eb0d1d 0x1212351c6a30565 0x20f61f383eb06a6 0x64241fc3590909) (w 0x2c4268484182de 0x210e05a82d289a3 0x211608384ab097d 0x211e21f82fb08b1)) (q (w 0xf9c3d348498e5a 0x212e04f85bc8f4f 0x2032426c43d08b5 0x27c2c4480d8052) (w 0x21460b4817c909f 0xa7c0bb80ab0d39 0x21561a2823290a7 0x206a353c2db0d4d))) (q (q (w 0x16241f283eb037a 0x1314375481b8a72 0xf9c1f5883e90af 0xb8422c483f8bea) (w 0x123423f4859887e 0xdcc17b86ea90b7 0x2a424e485d86e2 0x110422d485f814e)) (q (w 0x218e1ea85a690c3 0x169c2f448658bd2 0x1e9a2d3c3c7079a 0x169c2b947a7890e) (w 0x1a6c26885fa90cf 0xeca1f4c3e907d6 0x187c21180a90942 0x71c43284010d6e))))) (q (q (q (q (w 0x1346433857307b6 0x1e9e2f887a70bea 0x212a432c19b0bf5 0xd54432858905ae) (w 0x1e9c2e58573016a 0x134441f47a78bae 0x10f435b44d18bae 0x20a436485e0907f)) (q (w 0x15cc1f386b70bd2 0x175c41e85f5087a 0x13463d384d10b96 0x12823d3c8630ae5) (w 0xecc425c3b1007e 0x1004211844510d3 0x1e9c2f484458d6e 0x12523d3c86707b6))) (q (q (w 0x139c05380a9013a 0xf6c17a85ff10d7 0x21b62e584d10b4a 0xe4c1d8803f1019) (w 0xf6c3ca83850dba 0x10743d885e10b4a 0x172c43685bd0836 0x15cc13f8371104e)) (q (w 0x17a41b284d106e6 0x1e9c2fa848510c6 0x219c2b983e707d6 0x27c04c881a89a3) (w 0xfac243847c8bc3 0x17842eb447d87ce 0x93421045e18be2 0x11dc0e38821048a)))) (q (q (q (w 0x17a626885a507b6 0x14523d3c2dd06f1 0x24424a87b1806a 0x156e2d2855b0136) (w 0x66c0b7859507d1 0x71c25f855b0b12 0x11f42fa857307b6 0x17842de84d1066e)) (q (w 0x17d21f4c5d70be2 0x14e223ec33f1076 0x15cc2a381bd0132 0x13422adc5f1109e) (w 0x172a23ec3e908fa 0x156c2de847d106a 0x122c198846688fb 0xfac04b84850a72))) (q (q (w 0x134419b83e507ce 0x16f423e858906d6 0xf962f883e90ab6 0x10821f4c28f06f9) (w 0x11f61f98459048a 0x156e1f285e90d95 0xfac2ad84850be9 0x172c268833707ce)) (q (w 0x15cc05a886487d7 0xfbc210455b87d6 0xbcc16d837a8b2b 0x134419b84890d96) (w 0x11c41f585d708ae 0x14e42eb80eb07ca 0x2862ad85890142 0xcdc16bc0b505ad)))))) (q (q (q (q (q (w 0x2842de85d709a2 0x20f42fa40a187d6 0x2862eb83eb0142 0xfae2fa848d0905) (w 0x1d8c29cc1c70985 0x10f423b847d0ab7 0xf9426885a507b6 0x134419b83e707d6)) (q (w 0xf94050836b08ae 0x19b2050c5730b4e 0x48c1db43db8526 0x1adc21183b287cb) (w 0xbdc31643e78802 0x1346133881487d7 0x6405e84530361 0x1c410081b302a6))) (q (q (w 0x15040b7806d00de 0xd6441144538142 0x162639c82aa8ae7 0x217c24e81fd0585) (w 0x5b417082948b4b 0x4e22d3c4d90466 0x664072804702be 0x69c174404781d6)) (q (w 0x77c39e82aa8273 0x50c24d842a82bf 0x68421541a787c6 0xe1c26184410937) (w 0x16f6049809d0526 0x172e26c816d1025 0x175e1b481fb0e5d 0x1dd2023c359008d)))) (q (q (q (w 0xd1415f85e184ce 0x69c2eb84e68bd3 0x175e149800b092a 0x132626484f10629) (w 0x69a278c22f0629 0xbec31941a787c2 0x139a2f8c4e7097e 0x209c1b8825f05ea)) (q (w 0x17d61498373057e 0x20bc404865706e9 0x2c0d385f5067a 0xa4c054885f092a) (w 0x110c25e842a8caf 0x175c0238577038e 0x158c05280a9070e 0xa4c1c2815f0756))) (q (q (w 0x208c2f885748baf 0x8cc24a83430aee 0xb0c19b81fb03fa 0x16940af85d70bfe) (w 0x15c42b18293070a 0x6f419585ac8baf 0xa3c38587828b5b 0x17c60cc80e1026e)) (q (w 0x1dd42bb851106b2 0xa4c15f881f04ce 0x1442336c0eb0ade 0x15d433683370be2) (w 0x2a442f80eb0b5a 0x15bc2b1838d014a 0x264293816f0bae 0x16b60bd809d0126))))) (q (q (q (q (w 0x20dc2f8c0390171 0x16b42ff82c304ca 0x5ec149856b0bae 0x149c2b18093013a) (w 0xaaa2d6c16f0132 0x1274404823303be 0xb0c01c833d0672 0x16b432b80b90bfe)) (q (w 0x27404985630ae2 0x12f22d6c17b0526 0x12f209cc4270272 0x73439c41a18342) (w 0x122406087be8baf 0xde414482830f46 0x195e238800706f6 0x464034845301c9))) (q (q (w 0x114e0b7818701aa 0x11c336c7150aed 0x90c12588370756 0x5bc2b1816d0456) (w 0x1cbe14982bf09b2 0x8bc17286b7106d 0x1dd239ec563062a 0x158c149873d09a2)) (q (w 0x200410044d18ae2 0xf4405e86050e7b 0x11c09b80e10712 0x13442bb819906b2) (w 0x15ac075816f0ada 0xa4c15f81f90a4e 0x15d42b9866c89a3 0xc2c122824d106e)))) (q (q (q (w 0x15ac2b184d10456 0x1cbc1558293057e 0x149c2b584f50526 0x464229806a89a3) (w 0x6f40c380d50236 0x197c2ba832b08a7 0x8b4120824b0692 0x15ac075816f0456)) (q (w 0xaa439c8605866e 0x149c2b184fb0ada 0x2f439e807489f7 0x11c07080e5026e) (w 0x9741a285770332 0x3ac2b885630b4e 0x11e19b85270ad6 0x90418584530ae9))) (q (q (w 0x13ec15582f3008e 0x15ac07584d1066e 0x294293856d0526 0x1d2c1ba404782de) (w 0xcf441780759012 0x217c24a80470bea 0x15c42b182930152 0x264049809d0b5a)) (q (w 0x67c099862a808f 0x4941e083a1074a 0x15bc215838907a2 0x134c0fe82e701f2) (w 0x5b439c85a70c96 0x15042b885630526 0x77413281f90ada 0x15d207cc17b0142))))))) (q (q (q (q (q (q (w 0x1e2432f811b0eb2 0x92c11686050692 0x13dc2f88492824b 0xb0c1328563024a) (w 0xb0c2ff856d01f2 0x2742d682a90526 0x11c04c85270126 0x8cc2f8849c81f3)) (q (w 0xb0c13285710ac6 0xa1c13d412585c2 0x54c1ff8073002a 0x2fc03584210402) (w 0x34c06a80c1017a 0x1c8408d811901d6 0x9141268575037a 0xbcc09282410616))) (q (q (w 0x15042b580f90556 0x24c04e85ad0ada 0x17fc19b80990a4e 0xa4c02382c303f2) (w 0x1d4119406b8142 0xce405c8039093a 0x2742b8856300d6 0xa4c16182650126)) (q (w 0x116a023c0470bfe 0x1632035c3dd07c6 0x1d62c585810ae6 0x3e62c3885f10aa) (w 0x8ca092c3870979 0xd0c1a2843d07b6 0x114e12f83728693 0x11c33b44d19012)))) (q (q (q (w 0x3943ee8484808f 0x7fc1d6842a89a7 0xeb611782e5103a 0xf0227bc6e107cd) (w 0xf8421544fb826e 0x1b402745a787c6 0x17442b985e48b5b 0xc2c17d84e68beb)) (q (w 0x13c611584f08c0b 0x4e425f84470855 0xe1c24a849d0466 0x162209cc00b034e) (w 0x127427a822b09e2 0xe9c016811c8457 0x3fc07e8190823b 0x54e0508152888f))) (q (q (w 0x6da285c0a10a15 0x2840d941b78142 0x162605086468367 0x1b6a315c0a10c91) (w 0x28400846478142 0x5605080148023 0x1c3200cc0a10031 0x28424846498142)) (q (w 0x19b605087568923 0xa3236dc0a10fb5 0x284339428d8142 0x286050865c8ce7) (w 0x65a32ec0110a0d 0x1b64242470d8162 0x98413485948e5f 0x9640ae83fa8e7b))))) (q (q (q (q (w 0x11240de80d508da 0x6400a84fe82bb 0x169411943fb8022 0xaac38f809303be) (w 0xb0a3a5c293013a 0x27c2c6475783f2 0x131c13087128eb3 0x1972389c3ef10b2)) (q (w 0x61232ec019002a 0x143a3c1c0ff01f6 0x64100450f83ba 0x24c2d247a38022) (w 0x1f4a3dfc2930b0a 0x194019403b8076 0x127401c82c28fb7 0xa4c049885f0172))) (q (q (w 0x2036213817c9003 0x8ca409c19b008d 0x1c7c1ba88010486 0xce414982ab004e) (w 0xf4c3dd481b867a 0xb0c05281928f77 0x1c7c40d84c704ca 0x207e409816f0526)) (q (w 0x207c41ac24b08bd 0x13aa40fc2930556 0xb9c22e483b8156 0x27c2c0481f903e) (w 0x77c39e84c6907b 0xa4c155871f1036 0xb0c05487388e7b 0x206c04984c704ca)))) (q (q (q (w 0xa4c15580270e3e 0xa4c15588350e7a 0x206c38f87128e73 0x172a389c739045a) (w 0xa4c0fc87d50f7e 0x217c2e5473d8b06 0x27c389873d0586 0x11c39c822f045a)) (q (w 0xa4c15580270e3e 0x6cc2fe422d903e 0x2c4055812709e6 0x5bc0c984470322) (w 0x264389c53b0b97 0x1a24409822d0aea 0x121c3c9422d845a 0x1a0c299853d01f6))) (q (q (w 0x206c04c8637030a 0x8b419b816f1026 0x1a263ee80e48d07 0x20f238fc4490e5d) (w 0x8b419b881b1046 0x8b634187590d06 0x18aa341c09d1001 0x5bc2a387830e3e)) (q (w 0xc0419b80470e26 0x1c4e409822d0606 0xe6238fc3d70751 0xedc2e9472f87de) (w 0x9a40c88123025e 0x1ce62cb84c704ca 0x5bc11682e10616 0x1cf6389856b1026)))))) (q (q (q (q (q (w 0x18dc299830d0e71 0x8b4170873d0bb2 0x1c4c2b5881302de 0x131c1328798861b) (w 0x49c0d985fd0396 0x111c0c880a50156 0xc2c17081930162 0x5bc409822d008e)) (q (w 0x1ce605287988bfb 0x14ac263819304ca 0x204c0b782e10bfa 0x1c4c116830f0616) (w 0x172e31b85ca8bfb 0x149424386470c29 0x204c2e580990a76 0xbcc18685fd008e))) (q (q (w 0x1bc03b430d845a 0x131e17084c680ef 0xcf42e5c6831011 0x17f61868579045a) (w 0x1c1a263c4c70459 0x1b4283805b051a 0x38407280bd0182 0x99416180a50a26)) (q (w 0xcdc14980eb098e 0x17f42c085610af2 0x8b418785290616 0xc342fe8075061a) (w 0x2fc0a9405b813e 0x6dc06a80d300ce 0x15d2146c81901c3 0x44c338430d8ae6)))) (q (q (q (w 0x17b437083b6898f 0x9a416180a5032a 0x1f4a134c16f04ca 0x9a440745fd870a) (w 0xb84149858d1026 0x8b4180830b0aee 0x17da116c09f00b6 0x204c02d822d0c6e)) (q (w 0x16c3ac805b0d22 0x73c34184d080b7 0x16c1498371057e 0x4a4039804e845b) (w 0x6400a801a80e7 0xa2c3e341298022 0x5560aa846e84d3 0x13462c083b90ba1))) (q (q (w 0x17ea1cac1030729 0x19c602d85ff014a 0x99c2ca84e30b79 0xe1c1b4823304be) (w 0xf40e7809d10be 0x17fc0538293057e 0x205421183da89c7 0x740fd88070766)) (q (w 0x1214283858507fe 0x65c091812d025e 0xafc218817706b2 0x2a405380750326) (w 0x15e42c085ff014a 0x8b402d82930ce2 0x125425f4595808e 0x73c01e809d0b7b))))) (q (q (q (q (w 0x17fc0538633057e 0xbec27146718526 0x204c03a86710616 0x8b6116805b0b2a) (w 0x12ba271c1770a0d 0x27c116459586be 0x19c600a87a2845b 0x4e22e5c5cb06e1)) (q (w 0x18140dc81df070a 0x2741dc84950bca 0x5bc0ca85ed0b5e 0x2a42bb80a50b1a) (w 0x6542f681fb014e 0x2942c6881302de 0x17fc14982bf0aee 0x14f202dc22d00b6))) (q (q (w 0x16c2fb80990c6e 0x27c116858d1026 0x4e60b7819480b7 0x8b60db86cd02a5) (w 0x654302c4350c2d 0x97c119419587aa 0xdcc379882710be 0x97e0e7833f013a)) (q (w 0x13fc341c3d50c2d 0x1a4642f834889ff 0x54a366c12d0e19 0x18e431546e18362) (w 0x2ac05885048e0f 0xe5c04e81068e1b 0x174c3a583850552 0x12c42cc870d0272)))) (q (q (q (w 0x165c1a283430692 0xcfc02384d11026 0x1c3438344d180b6 0x154c383c8050a8e) (w 0x1c4c26885d88e27 0x16c19f80471026 0x24c04e849c89a3 0x73c1a485f10e27)) (q (w 0x1cf602d82930586 0xe3c21580850979 0xaa432586330cbe 0xe3e265843d004e) (w 0x14da25ec1db09fd 0x18dc29b44ff8d06 0x1d6609c86838bd6 0x169401a84bd0156))) (q (q (w 0x166404982930e26 0x18dc29a47838132 0x2ac0ca47938bc6 0x18dc01a84f30bd6) (w 0xe0c1c284ff03fe 0x1e0c270823302be 0x2642cc8793013a 0x16c1a283430526)) (q (w 0xee440981f9039e 0xa4c161873d008e 0x1de40758656832b 0x26404e86910a56) (w 0x654268805b066e 0x1a0c23b861089a3 0x204c15e80990f26 0x204c1dc813909a2))))))))) (q (q (q (q (q (q (q (q (w 0x16c0238195014a 0xf6c149838e832b 0x3d436e438f887a 0xbec435447388e6) (w 0xafc0e7843d07b6 0x16c2ff82930556 0xa4c15f877504ce 0x91438a447780b6)) (q (w 0xc5441b84d1849a 0x138427a83ad09e2 0x27404c8713024a 0xf40e381cf0526) (w 0xa4c04182ab057e 0x65423b805b0bfe 0x65415f85ff04be 0x117218ac05b0526))) (q (q (w 0x166602d843d0552 0x7ec1c287f90e95 0xa4c1dc87590f26 0xba231bc0a50132) (w 0x204c31b42e988e6 0x17fc14982bf0552 0x20c013812500b6 0xf40e781c7008e)) (q (w 0x16c2ff8293057e 0x11e0ca83150b32 0x185c1c181a10855 0x1efc16183d503f2) (w 0xf6c1a486910996 0xd0c2bc8293087a 0x65604e8093068a 0x1c2c04081570241)))) (q (q (q (w 0x18414788290282 0x1644289812f07aa 0x934122842107fe 0x26407581950992) (w 0x15e414982ab0cd2 0x16041a283430ac2 0x55e023805b067e 0x6563ea86c31051)) (q (w 0xd140ab8579071d 0x686023805b0686 0x77c3a585f11065 0x164421042458af2) (w 0x192c3ea82430496 0x7e415e82450b06 0x15841a183450af2 0x1642122c05b008e))) (q (q (w 0x160c21083ff1052 0x3e40ef82430496 0x9c15482450586 0xd0c2b085790526) (w 0x6840ab805b067e 0x13441b440f9808e 0x13d42788837075a 0x264389812509c2)) (q (w 0x11dc041825f013a 0x71c02385790556 0x17fc14982bf007a 0x172a041c05b01f2) (w 0x55e14982bf08a6 0x12cc41b82e90465 0x18140cc41a18926 0x7ec2c2812f07aa))))) (q (q (q (q (w 0x7e405281df0342 0x125425480bb0e26 0xaa404c803d004e 0x20c2b082bf0af2) (w 0x17fc02380a70526 0x2ee02d80f9038e 0x20dc121824b0e29 0x136405d822b02da)) (q (w 0x55c01380990e26 0xf40418599014e 0xa4c07c85ff057e 0x27c023857900b6) (w 0x16e24b8152808f 0x179a041c4b509cd 0x13a41d980ab0272 0x49425b801d01ea))) (q (q (w 0xf841ef8143034e 0x2ee2c385710b46 0x7f42ef87d50bcd 0x41c161872903f2) (w 0x2ec25680010152 0x1b340498571034e 0xf841f182930856 0x11c2c388130ae2)) (q (w 0x4bc1d985e68003 0x11e1f083df0246 0xefa000c09f0001 0x1ee401940bb8d86) (w 0x38a092c3a901f3 0x43c34340e38fba 0x54c33186f0821f 0x119c128837c8287)))) (q (q (q (w 0x112424383590a5a 0x5b61fc815282af 0xff20a1c1b30285 0x6861d283a304aa) (w 0x6240b8810b02a5 0x7ec16241718306 0xfcc31641a7867a 0xc6c194801883bf)) (q (w 0x91620684848457 0x84a128c1f9057d 0x84e112822904d6 0xf5c08a81ef0751) (w 0x4540f780f904bf 0x9ae36081d681f3 0xa4e05580b109e5 0xba618582fb0c59))) (q (q (w 0x185a17dc12f0331 0xf5c3d9430b8d86 0xd263718172862b 0x13da1b4c2050781) (w 0x19ba1c7c2c1014a 0xeb6224847f04ee 0x3721edc27f0e6d 0x46c1d240dd82c6)) (q (w 0xf3c2e8445383de 0x11de20483be88e7 0x11fe0f781150f75 0xf0a05dc0bb0781) (w 0x3741e04497840a 0x5d40c5860702a6 0x62e1e685dc81bb 0x11de0a9867308ed)))))) (q (q (q (q (q (w 0x54a254c1e90ca9 0x104434944ad8d0a 0x12de13f8372896b 0x19c2264c3370cdd) (w 0x115c18644d1869e 0x142c21a80dc861b 0x5b6226816c81bb 0x12b623683f90959)) (q (w 0x6dc235816d08dd 0x12d61d684b482db 0x5561fc81550d0d 0xccc145806904b5) (w 0x1d1a278c3f703d2 0xe240aa816d01ba 0x22c17782a482ab 0x5d432c81b10117))) (q (q (w 0xbbe16d86bc8363 0x4e227ac35b1021 0x73c41b41398336 0x3e602f80f889ef) (w 0x192a0b8c18102e1 0x73c4194181839a 0x168e1ee81de8b33 0x562134c06104d1)) (q (w 0x6dc2564159873e 0x11340878152873f 0x662256c39f085a 0x1d5c30b45cb8862) (w 0xf0c13784128c0b 0x4c40278073044e 0x11340d84073841a 0x1f94137c62b02a6)))) (q (q (q (w 0xf440b783890e8e 0x16e369805a889b 0x18de14482830021 0x192e1b384070dcd) (w 0x91232ac0990a49 0x264293465786ce 0x192e102864a8cb3 0x4e20b8c62b02e1)) (q (w 0x75c1e04139814a 0x11340c680ab0162 0xf342b7838908a6 0xa9c15b819d0f0a) (w 0x11360008541078e 0x196a128c2510781 0x1ef232dc2f308c2 0x10d40c946838506))) (q (q (w 0x7e439c850a8d0b 0x41e381330782 0xa9c15b826f0712 0x19dc3f2844d0a82) (w 0x1e141e6856f0712 0x17b2137c001078e 0x1612285c5e50796 0x662343c5830796)) (q (w 0x2941e08691886a 0xcfc32882c103f2 0x1b0605884f88d7b 0x1b4e31586f702a5) (w 0x1b9e0cd83cf0f25 0x11aa0c5c3cf0315 0xd1427b46f1885a 0x26422b86e68def))))) (q (q (q (q (w 0x4137809f0b3a 0x10d40ba84768dcf 0x1ce61e685848e2b 0x11fc10684e305f5) (w 0x7e43cc80a5013e 0x138e373826f0faa 0x4271809f0e71 0x11943be86d289c7)) (q (w 0xe941d4810108c6 0x6ec0cd816f0226 0xee42714463898e 0x1a72137c26f0dce) (w 0x66409b8201053e 0xb8c15f44658f12 0x138e26f84cb0fbe 0x138c17180a90581))) (q (q (w 0xb743c042e38996 0xa1c1bc469d83d6 0xc7419686708da7 0x1cf614f86308dcf) (w 0x83405880570b59 0x99c316474b826e 0xb04162861f052e 0x99e19f81c7104e)) (q (w 0x1aea1c0c2dd0701 0x19406a41bf837e 0x1aee03880e48c3f 0xf44138475986ae) (w 0x7c41d347798712 0x3a435a41f187ee 0x185c3a386c28f07 0x11ac3788431077e)))) (q (q (q (w 0x10dc15746f1825e 0x11b401787f48f27 0xc94075862f01aa 0x9fc17185388f47) (w 0x1fdc1b9882705c7 0x1ee61d5833f0f67 0x1eee1c4811503e9 0xffc1e186070d19)) (q (w 0xcfc35e842508f2 0xc94195852e8c0f 0xc2e18583be8d1b 0x1af60ed81d70c2d) (w 0x4bc080814d0615 0x1ef601c84f68617 0x1ca3dfc3870a71 0x1ce1ea80b100b2))) (q (q (w 0x8a202ac0550b59 0x16b616e81eb051e 0x1eda2a6c2dd0a99 0xc942a687b785ba) (w 0xad42a4860a8a9b 0xaca2a4c3310c62 0x10bc305c617042a 0x18123e9c3d5085a)) (q (w 0x209442f86058522 0x9040f382330566 0x15241ea87d30a5a 0x32c0aa47d38662) (w 0x65438681630de2 0x1f4c1e987bb1052 0x17542a985330662 0xd0c1a2854d0b2e))))))) (q (q (q (q (q (q (w 0x25c23882b7066e 0x1d8441c40cb8136 0x55621684310876 0x20a40fc83ff0c41) (w 0xa4412841958faa 0x954159882507aa 0x65419884670a5a 0x1534299812f02aa)) (q (w 0x15aa065c0cb012e 0x145a065c0cb0a9a 0x145a0aac0eb07d2 0xd5c1a7854b04d2) (w 0x159c13780eb02aa 0x32c2da852f0d1a 0x1eca065c09704de 0x55619f873b0a56))) (q (q (w 0xcfc413873b05c5 0xeac2a48007032b 0x94619f83730fee 0x181c07d813302d9) (w 0xcc412883d10ef2 0x9560f681d484a3 0xeac04b825102a9 0x1fdc0ca837282ab)) (q (w 0x5540654195867e 0x5542c7819482ab 0x32e1d5826f0196 0x1ce16e80730a29) (w 0x24404d80a90f7d 0xf54185807282ab 0x2e401c82c480e7 0x24404d8155070e)))) (q (q (q (w 0xafa0cac73b0a72 0x1ca128c1cf03a2 0x10cc30b407388e2 0xf5428a8631041a) (w 0x1cc24542e385ba 0x18fa185c0cb08e2 0xd409b84f70d4a 0x1452310c2910756)) (q (w 0x97431046a58a82 0x79c14e86a5002a 0x26c16e82b50dd2 0x11c4245868d0122) (w 0x32c0ce826f012e 0x4dc058863e8c43 0x1a9616e85150dd2 0x8b2185c30b0c41))) (q (q (w 0xa3c0dfc1bf0d6a 0x153c34680510a2e 0x2e404b852f01d6 0x9bc2dd858f02aa) (w 0x32c238848b0616 0x19405e84ec8197 0x15f205ec0d301aa 0x15f2039c26f00e6)) (q (w 0x556065826f0a9a 0x8b62bc85870f71 0x55606581550b02 0x11c424580730ac1) (w 0x19ea039c1550196 0x32e198844b053a 0x5560e781d10ca1 0x1a92185c5730abd))))) (q (q (q (q (w 0x1532310c4870abe 0x19ee29e8533090e 0xb8c0ce86210a99 0x1522171c0730abe) (w 0x121c19882dd0f6e 0x3a414642e385c6 0xe4162851b066e 0x14a146c4490aa6)) (q (w 0x24404d828d0b2e 0xb8c2ed80b90662 0xa3603980970cf6 0x10d421b860b0f25) (w 0x152609783d50332 0xb8c14680a50ad6 0x1cc04b867b0662 0x17042b985b4851b))) (q (q (w 0xa36039826f051a 0xa1419b80cb0e11 0x14c01c86b5058a 0x3a42d780b900a2) (w 0x3740cc42e38a46 0x9a40a382e3014a 0x4bc29180e901c2 0x157c1b582b707aa)) (q (w 0x24404d85770662 0xa3403980970a7a 0xa443ab84fe81bb 0x6c0f682b3104a) (w 0x152405280ab0162 0x25c293401b8756 0x6e04b801b05c7 0x13fe20383670909)))) (q (q (q (w 0x6c18e832d0252 0x59200dc449012e 0x3a407084090256 0xa443f686168253) (w 0x1af40f682b3104a 0xf542a480ab0162 0x1fbc3d7454d8662 0x4c0808199097a)) (q (w 0x153400b80ff001e 0x1e8225ec3ab025e 0x79c3388465086a 0x18c433e821d03da) (w 0x1ef210ec3310566 0xa4416082c3067a 0x2441d580b9043a 0xaca10ec09b097a))) (q (q (w 0x65c21b813704aa 0x111c19886a10326 0x954052821c84ab 0xa3400d84bd033a) (w 0x79c159401b81ba 0x814142827a81bb 0x152c19b840700e2 0xe41348321058a)) (q (w 0x145c02980e90252 0x9bc2a7858f0172 0x75c3e685168253 0x5dc30b8477041a) (w 0x2940cc843502ea 0x26c09783d50252 0x25c297854f0122 0x9bc2e0856704de)))))) (q (q (q (q (q (w 0x181200dc0730036 0x141c0f682b3104a 0x152405280ab0162 0x9bc2be856107aa) (w 0x13fc32e41298036 0x15f4094831d065a 0x6c2c6844904de 0xcb432e407380e6)) (q (w 0xa5c1604129863a 0x3a407041758686 0x1e6036807881c3 0x81614884290d45) (w 0x40411f829d0871 0xcb4257421d81fe 0x83c1e24255863a 0x191a09ac40b026a))) (q (q (w 0x1044241420f8336 0x8fc0ec42698382 0xcb61838374851b 0x7f41c280f10725) (w 0x106c039856f0c22 0x9bc2b68561083a 0x13243c28373104e 0x3640cc40f18aee)) (q (w 0x19bc037872b00fa 0x14b412c816f0d26 0x18ac28884490c1a 0xdcc13e85410aee) (w 0x19bc2bb406f81e2 0x1be037807d866e 0x1bc179807d06e1 0x106c40e84ca80df)))) (q (q (q (w 0x209c03ec7fd0a72 0xcfc39d815506e6 0xeb4373406f80de 0x194206cc44908d6) (w 0x18b42718297007a 0x10ec35b82670a72 0x209c17987fd08d6 0x15c42b1837106e6)) (q (w 0x3642bb8699038e 0xe3a01ec06f056e 0x3ca037c6b7084a 0xdc4179846b085e) (w 0x4d400a40f1867e 0xb7c06287fa826b 0xeb425a86710382 0xbcc13f860d07ee))) (q (q (w 0x1cc1b88373104e 0x15c42b1826f08ae 0x20940f8867084b3 0x19bc0bf835f05e6) (w 0x9643238371075a 0x15dc264854103d6 0x6542b041f1807a 0x215a0cac33f0ac6)) (q (w 0x149c0e383730a02 0x7c419f819502b2 0x15da0acc5630ae2 0x564078815901b2) (w 0xe6201ec56b007a 0xb8c04a81070e5a 0x139c25884d5083a 0xdcc17c827f0dd6))))) (q (q (q (q (w 0x158c137882706e2 0xb8a06cc0c50ae2 0x81416140f1818a 0x41c05c87370072) (w 0x8cc255809510be 0xce419e8307105e 0x31c04a8062820f 0x18b425180638346)) (q (w 0x31e1ba82810dd6 0x15c42b180f1020e 0xcb2078c339067a 0x115c07841598502) (w 0x18c31640f181b2 0x8cc25180f105e6 0x56406c833d0672 0x15b42b885630f0a))) (q (q (w 0x1c2c36a820080c7 0x29435080d981d2 0x9fc3fd82970582 0x209c1b8837304fa) (w 0x15c42b1826f08ae 0xcc40ae40f18a4e 0x3641458648832b 0x3a4269869b0f12)) (q (w 0xf424584490a22 0xe2c03980cb06d6 0xcdc074819500e6 0x149c245851101e2) (w 0x18e1b5803d00c6 0x205a0cac725062d 0x18bc3d441a38266 0x7ec30841f18662)))) (q (q (q (w 0x1ff41b942058806 0x99e39d85f284b3 0xdd212cc33f04b1 0x14403f42e3849a) (w 0x14614280710172 0xc5e14582850ce1 0xcb619c82f906e1 0x2e416280390e6d)) (q (w 0x15c4375809510be 0x9440ac832d08ae 0x2561b9827f06e2 0x158c22484570691) (w 0xdb4063434982b2 0xcdc2b185710692 0xcb42458095067a 0x18c1c6836b007a))) (q (q (w 0x2540788510812b 0x14405280e481e3 0x32c278867100e2 0x149c28880e9066e) (w 0x256078809500c6 0xa7c14e801503b1 0x1e84229846101e6 0xe2403984a90742)) (q (w 0xf34245856f03d6 0xf1c031836b007a 0x1baa01ec0950a82 0x18e1b9837105f2) (w 0x65204ac4011039 0x14a072c421049a 0xdd2078c01f011e 0x1cc40cc40e581ca)))))))) (q (q (q (q (q (q (q (w 0x123a17cc123075e 0x106c0cc880702ce 0x88a0b3c1b7024e 0x18aa1a4c3d703d6) (w 0xe3e0b7819b0efa 0xeb621482b90761 0xa641d7c09b00a5 0x7f412882c10172)) (q (w 0x98c3fd43c5858a 0x102e2148297012e 0xafc14b80970ff5 0x156096805488c3) (w 0x13aa232c41b100d 0x3a40b3861f00aa 0x1a6c29a851d0aaa 0x143202ac4490716))) (q (q (w 0x18402f85090d42 0x119402a834900b2 0x25c3fd82e505f2 0x9bc22b81f90576) (w 0x9fc179827d007a 0x118405380a9014a 0xf1413f882704a2 0x115c137837306e2)) (q (w 0xecc15d82f880ab 0xf8c1ef83e10762 0x1cc1e280a500aa 0x3c414c84a480ab) (w 0xb04162801f0072 0x201a078c2510172 0x18c20d84bb01ea 0x1f1c32e406386e6)))) (q (q (q (w 0x3a416f84d306ce 0x160c03185290ff6 0xdc413e882704a2 0x144c030837304fe) (w 0x3c405480a50892 0x18e22b826f0b0e 0x10a414b80830075 0x18c1a481f9057e)) (q (w 0x9fc289806101e2 0xf413780550b0e 0x9f4413825100e6 0x3a40df403b86e6) (w 0x14f4291806100ab 0x1fec17286b70abe 0x115c20585f9012e 0x209c128803d04de))) (q (q (w 0xdc4179837304fa 0x1f42c6406384ce 0x94401d826700c6 0x14da01dc82706e6) (w 0x147c04b806100aa 0xbcc1b9827d007a 0xec2c2855706e2 0x25c0ca403b80e6)) (q (w 0x56402ac339067a 0xce419e837501ca 0x26c04885a480c7 0xce4375806280fb) (w 0x1a3a031c3ad00fa 0xec03183ff0892 0x2e203ec45704de 0xaf40fe816b075e))))) (q (q (q (q (w 0xf841d683b10b4e 0x1f601d807d07be 0x12b4291812702c9 0x14f439a85e507ae) (w 0x1541838249049a 0xffc2af837505e6 0x9bc2f9845700c6 0x17cc031841b067e)) (q (w 0xf4137845700fa 0x1b8a02ac03b067e 0x74c2d783b10892 0x41c0b94063839e) (w 0xdd407282f302b2 0x1fa03ec339067a 0x31c294808381d2 0x1f413e836d00c2))) (q (q (w 0x12141ff87dd0a26 0x1542c685870892 0xf4137845700c6 0xcf419f833700e6) (w 0x39202ac03b0672 0x20c29b4063812e 0x9f41b68061018e 0xffc3ee851f00c6)) (q (w 0x167c2f68449090a 0xce402a85e70b0a 0xec19b833f067a 0xf4137845700e6) (w 0x1560cd88408077 0xf5c1384047808e 0x66c223838e80c7 0xee01e803b0a8e)))) (q (q (q (w 0xe6203ec0ab0d81 0x14da010c0210046 0x440ec4023879a 0x31e366883a8107) (w 0x3960cd812702e1 0x10d4342813b0331 0x3ec080806281e3 0x8c1988824820f)) (q (w 0x1ce408a8063012e 0xf1c0c581eb08c6 0x3ca0b3c03d0076 0x2c40ec41bf886e) (w 0x6fe0df8198839f 0x3ce079829f039d 0x41c031813b037e 0x25c011833102ce))) (q (q (w 0xf1c0f584630e72 0x6fe01d818b007a 0x6fc1fc81070141 0x25c0118331104a) (w 0xf1c0f584630e72 0x3cc01e803b0316 0x8c1988167020e 0x7ac2318739012e)) (q (w 0xec01e83c70316 0x28441283a08143 0x1ce404b80230662 0xf40c581eb08c6) (w 0x1ca011c03b078e 0x8c01dc12f00aa 0x44c0394023807a 0x1c142bb403d8ef2)))))) (q (q (q (q (q (w 0x79c26840558ada 0x3b410f83790d06 0x1540fc8511051e 0xb7419283d9061a) (w 0xc943db80230ad6 0x19f202ac0230ad6 0x195c2ca40a1853a 0x3ce2248553073e)) (q (w 0x124a02ac0550add 0x3d421584b302d6 0x8d4134410788ea 0x55c1ac852d01d6) (w 0xc9422484870c2a 0x1b740fe84a082af 0x59e0e384010e0a 0x1c1a0b5c63902e1))) (q (q (w 0xe1a0b8c5530336 0x1f820dfc0910136 0x12e2053c299014e 0x73e36e861103fa) (w 0x72414b81a50935 0x2c24a84cf09ce 0x2a40fe82c48017 0x12bc120800a84a3)) (q (w 0x11ec1b3835f014e 0x29e2ed85d50b2e 0x73a133c2991015 0x176c2cb80a70dc6) (w 0x944133809b070a 0x26c0e740a7840a 0xcdc05341cf8122 0x73c1ff8693090a)))) (q (q (q (w 0x29e2ed84490b2e 0x1a6c0c8812d0a09 0x16040cd816f100a 0x8c2ed8449014e) (w 0x73e0b88580814f 0x1cd2134c17b02ad 0xe1400583f10d5a 0x17cc10282dd0122)) (q (w 0xc9413487b10136 0xe2c0c580a70616 0xfb43e7400b80aa 0x1d2134c5af0f92) (w 0xc9430a8457071e 0x5aa03ac30b0046 0x16340cd880500fa 0x9a4185800b00ea))) (q (q (w 0x62c02a838b014e 0x1d6077879e8017 0x2e00580230be9 0x7f408282b9020d) (w 0x1c1436e87290e76 0x1c0c1c2840102ce 0x59c0238586814f 0x1442074047814e)) (q (w 0xedc1f38165057a 0x177c23884a10a3a 0x49c0e384010316 0x7c2028c555036e) (w 0x13ac09680b10b96 0xc9402887a301ce 0x174404b853501d6 0x1540c5800b008e))))) (q (q (q (q (w 0x7f435940518046 0x100402880a78152 0x65a028c18b0016 0x1ddc40280e5018e) (w 0x11c2aa80510b06 0x2e02a818b0016 0x44c156843300c5 0xea438680f0808f)) (q (w 0x1461eb825f0742 0xfdc07980cb095d 0x7ac1cf80510cae 0x14cc19885530892) (w 0x1e0a063c023012e 0x108413e851b00c2 0x12b402883ed0802 0x31c2ed81eb07ae))) (q (q (w 0x154c04b85330662 0xf3401181cf0046 0x31e0b4848e80a3 0x2c02a869d00a1) (w 0x2c0ab85d28017 0x2c2f6817b0046 0x144107858480a3 0x1542f684870c2a)) (q (w 0x8c2e983250aae 0x79c00a40518016 0x14543188781053a 0xb74065c68305ba) (w 0x155c04b853701d6 0x2c01185d3064a 0x2940cd816a81cb 0x1bdc16040e78aae)))) (q (q (q (w 0x1ba401a82910586 0x2e400f808f0a2a 0x3ac06540f185ba 0x39c16e80f10a6e) (w 0x15402880e50b0a 0x2c2e983250aae 0x11c2c240518046 0xc9402a805101ca)) (q (w 0x2e011800b0ba6 0x2a023c0230ad5 0x5c4023405180e6 0x150a011c0510046) (w 0x61a023c43307aa 0x18aa02ac46d0b62 0x79c02a8515026a 0x10bc21b8433053a))) (q (q (w 0xb7419286e90f02 0x8c028800b0a82 0x3f41b4821c80a3 0x10cc02381e70a2a) (w 0xf543748781085e 0x8c005805105ba 0x8c192811e808f 0xf441d0803d07f2)) (q (w 0x11c1c4877903d6 0x9cc208400b8016 0x172c16a81610776 0x8e2408483085e) (w 0xf61a982db0599 0x11e10483d50781 0x179c2ef86190ae1 0x18430040518b92))))))) (q (q (q (q (q (q (w 0x1c4413e85210412 0x17242b8875503ba 0x14202ac5e700a2 0x3d2028c055079e) (w 0xfc0f284e10976 0x8c41e683b10766 0xfe02883e107be 0x1612028c3371085)) (q (w 0xde202ac2d30412 0x1b4a065c34f0632 0x3b41f440e586ae 0x3fc080843881cf) (w 0x136026819881e3 0x3ce2be826f0afd 0x416005826f09d9 0x1c7a050c31f0141))) (q (q (w 0x2bc0ea410783d6 0x7c05c411f816e 0x4d61a98822803f 0x11bc23684490915) (w 0xe94015814082af 0x6a40e2402b822a 0x209c17b823282cf 0x10f43a1833f0fee)) (q (w 0x131424c84cd0392 0xdc01c83b482d7 0xfd201bc7410172 0x1bba01cc4c50a06) (w 0x2c2da41718502 0x4041e041a984de 0xd6c32e41c581fa 0x2c07941c986c2)))) (q (q (q (w 0xa6c07840f38afe 0x6bc1a340f18892 0x73e1a982ec835f 0x7c615a82f308bd) (w 0x7c20fec3cd0001 0x8fa0f8c1dd0722 0xfdc1d3420f86c6 0x8c619487b4843b)) (q (w 0x97e13a82790fd1 0x1b1a107c35d041d 0x3ec35542698646 0x9c61d183fd0202) (w 0x9ce07e80ff0e9d 0x40407d814904e1 0x80c10782cc84e3 0x13f414d82d90c46))) (q (q (w 0x4c00b800f020a 0x1e44245852c841f 0x83c11f831d0896 0x13f41b5862301e2) (w 0x4c00b800f020a 0x1954372854481e3 0x83e07d80ff013e 0x9d61d9877b0761)) (q (w 0x3c6078820f0a9d 0xc0418284c50e65 0x19e4013845f10c2 0x15741f783cf0ab2) (w 0xbdc3b7420f81e2 0x104442d855e84f3 0x116c11a843b087a 0x7ac1d383ed07fa))))) (q (q (q (q (w 0xdac0a681010292 0x3ec13883d10aba 0xc0428781b8829b 0x83c2aa814d0a9e) (w 0x3c42ae810101f6 0x15040cd818481e3 0x13f207dc0fb01fe 0xc641bd410184e6)) (q (w 0x6e61f78678829b 0x28411f82870f4d 0x34c07f819901b6 0xc9c07780d500d2) (w 0x142407e80970a4a 0x154c0a881490386 0x41407d850701e2 0x13b40098017001e))) (q (q (w 0x3c07d8507013e 0xe02069c013002e 0x154c07682f30912 0x34c2af86cb0a12) (w 0x3c082855d01e2 0x1dd206dc013002e 0x39c0008337082a 0x116c17980db0a9e)) (q (w 0x157c244843d0d96 0x3c42a9850901a6 0x5c00781050aba 0x3c00981010026) (w 0xa3c353400f802e 0x34e05a805a8027 0x3c0ec81d70079 0x75c16c82d0807b)))) (q (q (q (w 0x13b206dc00f03b2 0xb5406d83370ed2 0x12bc27981d903ae 0x8f411b823b007a) (w 0x13b201ec0b5001e 0x5bc3d740e785b2 0x3c0ed81d9007a 0x7640eb86fa807b)) (q (w 0x27c07340f1801e 0xf601e850701e2 0x3c0ec81d70fc5 0x3c6265853881cf) (w 0xdcc37980fb84fe 0x12bc06d84ed0e1e 0x39c05a82d506aa 0x75c11e81cb09d2))) (q (q (w 0x3c0ec82370476 0x104a01ec03d09f2 0x36e1e083bd02c2 0x39e27384dd04e9) (w 0xf1c1e785890e91 0x40616e87a481ff 0x13aa0a4c2f30565 0x5242c481518c86)) (q (w 0x3fc00084ed03b2 0x41427981db03aa 0x8ec11e803d0eb6 0x5420e1c00f046e) (w 0x7640a481c307ae 0x3fc00084ed09e6 0x1d6c0ed81d5020a 0x8f411b823b007a)))))) (q (q (q (q (q (w 0x162207fc201001e 0x24424941058fe2 0x694422857a8293 0xb9c1c280030012) (w 0x244042842b0b4e 0x4407f4003870a 0xa2436d80190013 0x1e602b8078810b)) (q (w 0x1c5a0a8c30506e9 0x1f9c2e041c3815a 0xcbc18f80108397 0x142c1c2839683b7) (w 0xa6c081861d0bda 0xc40e181dd0bca 0x58e0b184128063 0x17040e582d90061))) (q (q (w 0x170416c85c10d5e 0x83402b82228063 0x2c1f785f68387 0x72e01885cf0b82) (w 0x44c2c681690289 0x17cc0e585e50aee 0x2c2fb842708b6 0x72e01885cf0b82)) (q (w 0x444248807d0c71 0x15dc0b7855f0336 0x40c0e5817d0b1a 0x151c0b387d8841f) (w 0x444366807d09f2 0x83c2bb819b0216 0x40c0e5817d0b1a 0x170401885cf0016)))) (q (q (q (w 0x34430980d48063 0x3461a687ca80fb 0x144a0b3c3270f4d 0x80c00841cb80c2) (w 0x5e4339420f8cda 0x1d7408780470a0e 0x158439c838908fe 0x160a087c3c70b3a)) (q (w 0x9242774107820e 0x7e431d819882f3 0x8de1d983b10246 0x39e387826301cd) (w 0x1c9c1ae820f05a1 0x8f605a829b0c46 0x8fe05b80af0a0d 0x762124c7730a0d))) (q (q (w 0xf2439a4263808a 0x1c142c2427187de 0xd2a139c1f90412 0x2fc067428784fe) (w 0x33e0e482ce817f 0x18a10dc21b0569 0x43c0794063822a 0x1604179866a821f)) (q (w 0xaf614785128573 0xbbc32e42b98572 0x38c24242e58506 0xfb41f7810681c7) (w 0xb9e0628668820f 0xc2422f841d06e9 0xd741b1865c85db 0x10a41c1865a85f3))))) (w 0x9e0138180860f 0xc2e1ff873f0b21 0x188c0f5820f043d 0x30d85b2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,31435871794175337380298771),(3,1777731),(4,981897982155833478),(5,16980287575),(7,163),(8,119860593524869),(9,1013430876867133585),(10,119860593524871),(12,119860593524883),(13,1139537711398051893),(15,180229),(16,486445941138726917),(17,1153061707239317654),(19,3911160153072420356165),(21,8560320698772056490117),(24,139649050722388),(27,468430992874160135),(28,4575283480920179966010),(29,139103724445783),(30,118207298977924),(31,876630),(34,999917878961578119),(35,1040455773166313638),(38,109413353570439),(40,118761685827679),(41,297247471615131652),(42,67103352950424647720812596),(45,67101729398244386383511697),(49,1031448573777354885),(53,1024107),(55,6788973833459308675159),(57,139103724535895),(58,8302034753247350333585),(59,788217905451991176),(60,936836693155217543),(62,76170444013856571874582668),(65,65894242622850079749456006),(66,123709689569486),(69,117661972979867),(70,118209647976595),(74,69825901322327),(80,140202431127709),(83,495453140528324615),(89,118761685926023),(93,9371990951566763212966),(94,544757697290703330278439436372),(95,846779545021554828),(99,3689646084756466712582),(101,8302021240249244057760),(103,631414709962848949953109344308),(104,1013430327178879126),(105,67103315863271821391667345),(107,936831745352892552),(108,936841092007084177),(109,9371990951566763475142),(110,120960574963917),(111,8302034716959037333646),(112,9335043388883439165585),(113,9408965503957450621082),(114,8302025743848468381841),(115,18279035134983241956705196462479941698),(120,4685950425765985747010),(121,139102583685172),(122,19730325510),(123,14832099453),(124,138553834414213),(125,38387305919406750036492354),(127,9798992004),(128,125909182619858),(130,9298203974172413665476),(131,64381941483544044360278068),(132,160535408844804),(135,139100301369396),(139,828761848849604741),(142,71335072983970160288530573),(143,968382232652865668),(144,1026919682631049348),(146,76170886956403917052772485),(148,9335047913926496256052),(154,140204712927447),(156,127005741096983),(161,9408654724793481052317),(162,8456585274),(164,1769950940997140484),(166,77379554490088964776173728),(168,68725986951245),(169,102266259734690),(170,69825498636355),(171,1139540463131001020),(172,6510190621),(174,77078356079875580388180125),(175,3837377684775725842509),(177,139654017433743),(178,130853629116561),(179,8302034749398522790045),(181,4612163453320042135610),(182,77380587539282836839481501),(184,495453140394188877),(185,2515291169097210980392989583048770),(186,69825095983126),(188,2150173130585465956269839583035420),(192,32040223973969267557703684),(197,15436906601),(202,2515281262251981731506388558430236),(208,9298203974172413362340),(209,1148545463832068271),(211,463924093772226582),(212,139103254085719),(214,124258908332187),(215,262472306053458114634320543810),(216,9224389968032534331579),(217,851279847053607069),(219,1139514621251829917),(220,68726456885316),(223,222655534243846),(224,103915929854108),(225,8560329696077518348423),(226,127558852591779),(228,9408843898519966613556),(229,98967389020212),(231,1148557009174143191),(234,887298196832829572),(235,896305396087570564),(236,950348591616016516),(237,995412629462950021),(239,37782953730596274151374906),(241,1459212463857246212),(242,1468220762757849094),(248,7969952775289411510309),(250,8560320698775009263749),(251,70126110225840185393381574),(254,6912925781),(255,1468229558850871302),(256,92368775725188),(258,468430992874070095),(263,981902929958592674),(265,70126184012817578937352326),(269,990910679573209225),(270,9335083949870273822884),(277,1013431426018943123),(278,8523206479812238172212),(280,8302034751047588905117),(281,15053020595190753755202),(283,65289927034742094766596194),(285,932334193106534532),(286,1139529467410686114),(287,968372886065676340),(290,1148555358832812207),(292,574469467897412983883866095668),(296,56631157776391),(298,9335061429123894853728),(300,69825498636367),(303,9408839394920540323983),(305,549710667370018332317368524932),(307,6308945939),(308,9445746394417000456352),(309,7342632901535245418628),(311,16979255381),(312,68726389776452),(313,7932996266985524076596),(314,98531513050719486512644174),(316,68726725288027),(323,2555846082668395386435645477584962),(326,65894242622850078675615876),(329,138548599619708),(330,50583642480708),(338,981902380739747986),(342,1031448024491663570),(348,121510062096436),(350,123709085351988),(363,123709958054101),(369,59929893929037),(370,69823768085966836678950964),(371,12080291869),(372,37782842991582287959179322),(374,8389402653),(375,127008694296791),(380,1004420928095289396),(381,127005539770518),(387,77682819007702243971194965),(389,8449577158643429531700),(390,626467786025530756280627101858),(394,127008962322567),(395,119860794556561),(406,53332421566493),(421,311992929939422362203222278210),(451,1823994134176776196),(453,15436906723),(458,743153319124181090),(476,15369412777),(493,20605184110272661574522527925131067396),(498,752161617890566214),(499,572014334193680422),(501,309517049934652084348963536954),(509,1035947774888738918),(510,138554371571884),(519,139654017630414),(520,131407076245678),(521,139654017433774),(546,572015433772490846),(550,1139512421825306709),(553,1044961022799421573),(554,1144052860663316666),(569,125359358812256),(571,631419546256495266526410383522),(574,563017031013433421),(575,127008962322565),(583,3689646081457730502662),(584,6789217068525882196125),(586,1787965337157812228),(587,1071984270166843558),(588,26374651962),(590,1842008532686258180),(591,945855437886111891),(595,3350805),(596,1139538264443338957),(597,3252517),(599,1008926177124515936),(600,3350821),(603,6510329935),(607,26575978554),(608,14352044320389790793794),(609,27112849466),(610,27448393786),(611,125906699329705),(613,14942340130748496445506),(617,9408965503957450621078),(619,3318085),(623,3318087),(626,3318109),(627,14610298737421724516418),(630,954843394345042004),(632,1139536613564719249),(634,1148538315932745878),(635,3763487110841554223108),(637,1044962122311188615),(638,963850593599782998),(643,810728206269186100),(645,1144040764491153513),(650,1139534415078375558),(668,27113021546),(671,122060220809414),(685,4685950429615417294914),(690,1148555906038276252),(697,17114833121),(708,9298203974172413624516),(712,1035926878865449012),(716,32040297760945562395926534),(718,125356406022196),(720,139653278580841),(721,4612176960270029570106),(724,1747442840008957956),(726,8560320698225253294216),(734,3911007013088876609540),(741,16845684886),(747,3689691126247949647876),(752,572025878461669447),(756,572025877991931983),(760,4764909575),(765,12349513878),(766,10847153946334090280966),(767,51682885672982),(769,1148536666665402575),(771,8560329672983143260247),(772,138003475005653),(775,123709488226454),(776,495453140528439366),(780,127008962699433),(781,1044962122311327910),(785,139102651064525),(786,122060287959175),(787,120960776315085),(788,1432205160952012851),(789,1139514621721690274),(790,3911115110478942584890),(793,8389361723),(794,1071984270166769833),(795,123709689569413),(798,1013428677844189334),(799,116010826121366),(800,9335052421375286984858),(802,118761551667357),(803,77380661434328480975593634),(805,140203236384913),(806,563009334029361188),(807,12349513892),(809,139102919516317),(812,11275567189),(814,981897982156111924),(815,69827377856604),(816,626461136084909589234153734276),(817,1148555905367113890),(818,1237129),(819,68727664844892),(820,12080873557),(821,14026547292),(824,119860593524904),(826,70126147164337935236415580),(827,12080971861),(828,563009334029361220),(831,1148538865957134493),(832,936835043887775880),(833,1013430876934627488),(835,1035953270701236276),(836,1076486769678221462),(837,53332622876701),(838,1139534415614607388),(839,140204511707231),(840,15235072150),(842,14228357173),(843,1122326),(845,137454121820307),(847,115459258237075),(851,1013430876867526816),(852,139652204838965),(855,118761685950660),(856,495453140528291910),(858,936844940499099784),(859,69827176489054),(860,1044962122512515238),(861,999912927468372113),(863,118761685827731),(865,139654017376430),(866,14161477782),(868,8389607525),(869,8523849820),(871,1035944471051493460),(872,1044962122310688903),(875,1031425481885761669),(876,131403989008559),(877,123709689569415),(878,495453140528439334),(879,8560329700476370092167),(880,75564800503422440938160282),(881,140204511576175),(883,1139532216055480488),(884,1139534415280120018),(885,15053020599039849799746),(886,1010197459510404199903207759938),(889,69825498669141),(890,130307430523052),(892,14765711573),(894,122060287959250),(895,17114521813),(896,1139531116745236690),(897,69825968529475),(903,6510256205),(905,224855832674310),(906,77077581330112742876848290),(908,68725986992208),(909,8523849829),(910,8389484636),(912,12617949348),(913,127008492937429),(919,563007134804508708),(924,126455917649972),(926,1139529467276009619),(927,130857387729111),(929,69827176439887),(930,108312969494662),(931,127005539819670),(933,15503335559),(934,127008023158934),(935,14429864102),(936,743153319124181060),(937,999917878961922198),(940,1013423726350483601),(943,140203706310878),(945,122408425186410819356295234),(946,1004420928631717972),(947,14429913269),(948,68725987065941),(949,68725987065885),(950,3984965149814424215629),(952,118761685926095),(953,1044953874766020741),(954,69827377872990),(955,125356742189156),(956,127008962683044),(959,1148538315999994054),(962,15302197353),(963,5839044627),(965,972895731307823254),(966,1035929081311772840),(967,69825297277007),(968,125908847091925),(970,59380540940324),(971,1126026915805282482),(972,47834460635158),(973,120960776315013),(974,8302034753247350751377),(975,8302034753247350358161),(976,1148545463832297679),(981,1062977070777933988),(982,1139529467276009605),(983,1148557008368713906),(987,125909182677205),(989,8560329707623531487365),(992,1071984270166909094),(993,8302034753247350751389),(994,8302034751047790600349),(1000,15053034108739421585474),(1002,127008962560169),(1003,68726255534148),(1005,7231862353554427674757),(1006,16040902799),(1010,9335097462319832539309),(1011,15369691349),(1013,572025879535558743),(1017,378344154771554310),(1018,138003474981060),(1019,69825498677335),(1023,139102651064477),(1025,123705595404421),(1027,60480052568102),(1028,123314344747336099095494722),(1030,8254824484),(1038,69826371084375),(1040,38387305910397901178683450),(1042,124809335447748),(1043,6510329933),(1044,130857387729065),(1045,122060287959187),(1046,572024230133956687),(1048,1062976521022226645),(1055,69827377815646),(1057,122060287959238),(1059,68726725238869),(1060,97927603561242183510564868),(1061,33249371217576921401868327),(1062,8523849836),(1064,3959857188),(1065,14295474323),(1069,1148556460223742176),(1070,15053106172381042032706),(1072,8389492795),(1076,4058761134958120288314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710618,get4 s2710618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c1a3c0ad01fd 0x3cc113877305a6 0x9e01382aa80af 0xd2607981290f21) (w 0x5cc214836d004d 0x11e4013c70f01ce 0x1bcc07384230e86 0x36c12e80f081cf)) (q (w 0x1614104838907a2 0x15e423886f301ce 0x1c3c1c682b70b0e 0x160416c857d021e) (w 0xd6e22b80f305b6 0x10e21b4c47f01fd 0x197415084f5031e 0xf0420384a90703))) (q (q (w 0x82439f838907a2 0xe021c7c44901e6 0xb521c0c0f30892 0x7620c7c437031e) (w 0x4b403d83a5005e 0x64c0ce813b027a 0x1124242402f8fba 0x10e415182c9005e)) (q (w 0xe041428449031e 0x151409183b703f2 0xe3c2c2810f0a26 0x163407984a90392) (w 0x2d4079402f86b6 0xb5421b8198827b 0x3cc25481c9027a 0x63e017835b0b1a)))) (q (q (q (w 0x224330802b0ac1 0x120421c830705e2 0x82c163820f0762 0xbc0c781f90406) (w 0x15f42a284a90392 0x1124079810f05b2 0xd6c2c6838f0b0a 0x7e41b2853e8057)) (q (w 0x3cc21983830762 0x16341c78585021e 0xf5c2b0402f86b6 0xae017802b0113) (w 0x13c4017c1c90909 0x163422486690a26 0x15f401583ff0616 0xdca015c0f305b2))) (q (q (w 0x160420d84490d1e 0xffc185858d039e 0x180c094418f81e6 0xac079829b0f22) (w 0xdd413f80268253 0xb7c19085290d16 0x3cc15b85870af2 0x4a42be818f071a)) (q (w 0x43c22b838f0b0a 0x13c4334402785e6 0x15f4013865d039f 0x3cc30181290a26) (w 0x1a3c34542c78056 0x15f422484f10a52 0x144c079802f0252 0x73c2be402f8892))))) (q (q (q (q (w 0x98a0e7c5130252 0x724107822100ba 0xa8c15581dd039e 0xae401382c70522) (w 0xac079854505e6 0x9e09485130afa 0x174022882b01fd 0x116289802b01e6)) (q (w 0x11401580890451 0x19ac022c0f30392 0x4a42be82ab03ba 0xb340fc83b08113) (w 0x83a0e7c2910852 0x14a401385450cfe 0x7240e780890606 0xac0c7838f0b0a))) (q (q (w 0x4a42be80f3021e 0x6dc1ce815684c7 0xa14206804500ae 0x14a4131877f0cba) (w 0x7240e780890606 0x3cc0c7802b0a8a 0x4a4289836b0afa 0xbc087838f0b0a)) (q (w 0x7042364045804e 0x8d41fb84f10822 0x144c0178027008a 0x1602013c38f0892) (w 0x9e0798027026a 0xe241e881610781 0xbe20784130412 0xd242c280e70af9)))) (q (q (q (w 0x161c2bc82030412 0xe3408780f3056e 0x115c013858d031e 0xd041268172808b) (w 0xdd41b984210676 0x14407940578af2 0x11e422180f080a3 0x15c140827f00a2)) (q (w 0x161c2bc8581008a 0x63c015838d021e 0x11622b80270b1a 0xd5405a823700a9) (w 0x1d3a028c4790846 0xedc09180b50ea6 0x210c0fc82090b0a 0x16340228051066e))) (q (q (w 0x3cc015818f004e 0x210c0794027821e 0x15f4387855a8057 0xac16d82d90b02) (w 0xcdc07985870af2 0x9c2c180f304e6 0x160c13980f2808b 0x4fc0ce4051804e)) (q (w 0x64c3a780db00ab 0xb441b184370866 0x11c402880b50056 0x3ec1b9402b81e6) (w 0x57c01582db0b02 0x161c2bc874d0afa 0x110c21284230b06 0x9c08780b508f2)))))) (q (q (q (q (q (w 0x201a015c0f3008a 0x108c01585851096 0x43c2c38479038e 0xae02280270b06) (w 0x160438786f301e1 0x15f420285870af2 0x3cc01585910e9a 0x11416d863c808b)) (q (w 0x3cc01585910412 0x33a015c0f3016a 0x3cc14d82d90c46 0x10641ca8140808b) (w 0xe141da86110246 0x85c0fc82090b0a 0x43c0e480cf05aa 0xac2c680270b06))) (q (q (w 0x1584030813d01e6 0x32437040278a26 0x1ec03f81b700ce 0xa1412f840d0cd2) (w 0x121421b82a10cba 0x11242a281c9004e 0x18409e80450afa 0x163407985130ac2)) (q (w 0x1a434040278056 0x9c14580610cd2 0x1142be85130ac2 0x9e015858d027a) (w 0xaca015c0e901a5 0x162a022c1eb053e 0xbcc1b84051804e 0xc8c32e4057866e)))) (q (q (q (w 0xbac02b858106a2 0x15c31382f880af 0x7b411f82ce80af 0xa6c15880570536) (w 0x113c240405785b2 0x7b408f874c80f7 0x22604d814880ff 0x96a03cc28b00f1)) (q (w 0x25c29840c9823a 0x7e41f2874e819f 0x2d416782d3086e 0x16ac005858e81a7) (w 0x3c610684fa81cf 0x5bc0c1818d093d 0x6d40bf81a081f7 0x52c1c481b10bf6))) (q (q (w 0x21c151829f085e 0x10e433180ba821f 0x5c1c4816f021e 0x6ac07d814b029e) (w 0xe240878439035a 0x56c0c340bb82de 0x1d1a07dc1190746 0x2ec07d81530156)) (q (w 0x5e0b78389002e 0xf0406d81370475 0x5bc1c4845304d6 0xe2407840bb802e) (w 0x13b422684fc821f 0x114c0cd8017021e 0x75a05dc3890176 0x3f409b811d88a6))))) (q (q (q (q (w 0x5c1c483bf077a 0x22c31586e081fb 0x2ec3d784490812 0x3f40b783890fca) (w 0xe8c07887448117 0xa9411c83fd0b12 0x5bc1c486630872 0x3ea045c08b002e)) (q (w 0x36a05dc16f0712 0xe2408781d70476 0x114c05d808b002e 0x12c08e408b8712) (w 0x22c09987470782 0x3c00b816f0712 0xe940fa81d48117 0x36c08d80fe81b7))) (q (q (w 0xf04025819881b7 0x5bc1c480db026e 0x22e045800f002e 0xff206dc21109f5) (w 0x7cc0c383a3036a 0x3ee1c481d50e8a 0x3ec1d2811b0079 0x71409980bb02a6)) (q (w 0x36c00b816f0782 0x22c10483890116 0x440f9821c802f 0x7cc1d3403d8236) (w 0xf4400b408b8236 0x3041a780de802f 0x4640dd81868177 0x15f4000857e81b7)))) (q (q (q (w 0x1b0c0a7845481bf 0xc64191867081f7 0x117c123862c81fb 0x1f5c2c5410f8c66) (w 0x114423b41198b06 0xf342b7411d885a 0x4ce19282548253 0xb5a09bc3d30f75)) (q (w 0x3b43ac413d86aa 0x4e07680128293 0xb9201cc3dd0071 0x3a402d414b8512) (w 0x2f607480bc80b7 0x43a01bc3cb006d 0xf342f5410f8e3a 0x27c00b8560829f))) (q (q (w 0x43c28129002f 0x4e609c818a82b7 0x27404985f109ed 0x4e43cc85ff04ca) (w 0x40c5859d0756 0x1f5209cc09f02b6 0x4e40ad879903f2 0x5ce1dc873882bf)) (q (w 0x27c0ad800102be 0x5dc1b4415f8272 0x5cc1c480f105f6 0x41e3815f014a) (w 0x4e609c809f02b6 0x56e21f82e108b9 0x3520afc26f0b6d 0x199a06ac32b037a))))))) (q (q (q (q (q (q (w 0xf4430d4173887a 0x1a403c417f8712 0x9bc00585b880f3 0x63e14183fa831b) (w 0xd540c6c18d0b8d 0x194c0c783788343 0x63e0c6832b01d6 0x63c1a8834d07f5)) (q (w 0x3ac118418f831a 0x6320c7c18f0342 0x17820c7c18f05b6 0x2c2b341a184ca) (w 0xd3c0a641ab8aea 0x87c12981f6829b 0x6c6193879a835b 0x6d6060831b05e1))) (q (q (w 0x70614e83190559 0x30622780c101c5 0x38e227835f0901 0xce411986eb02a1) (w 0xdda0a8c85d067a 0xadc06f82dd057a 0x144c147879c838b 0x13042d441c985ba)) (q (w 0x18b426b8848839f 0x1e320eac2430986 0xe0c33a41d78db2 0x71c0b541f38846) (w 0x7de2bc858702d7 0x141a108c22d0b19 0x70407880fb0d36 0xe2441481370faa)))) (q (q (q (w 0x1c6c2c140fb87aa 0x4e42be856101f6 0x1cc2c582110b02 0xc040d740fb8b1a) (w 0x20b40b988470eea 0x10f41ff83ef08fa 0x162c31a85830b3a 0x9c104861907aa)) (q (w 0x15c2be85790b0e 0x3ee2c680fb0afe 0xb6c0a586bf0491 0x3ee07d85608297) (w 0x4bc0bb80ab0331 0xf5434880f0835f 0x502108c0b1025e 0x844283810d00be))) (q (q (w 0x4361ea812f035e 0xcdc0d7c2c50afd 0x68c24281f90412 0x6ba0d1c0fb0812) (w 0x18d419b82cb03f2 0x664052811d090a 0x43409783d50e2a 0x35a0d7c0fb0a8a)) (q (w 0x9f40a08513005a 0x4dc2c183ef0842 0x9fc0ea402d81be 0xfbc2c084210726) (w 0x8241c185830296 0xffc01680470c32 0x68c0a9819f035e 0x9c2c585790b0e))))) (q (q (q (q (w 0x1c540cc80a5023a 0x1514086812f07aa 0x17c00e800d01f6 0x15fc3cc857c805b) (w 0x1f5430c813703f2 0xf5438a8199014a 0x3ec2a2810d025e 0x141c0438796808f)) (q (w 0x66408e8315008e 0x43409783d50e2a 0x502023c0fb0a8a 0x167401681210396) (w 0x4341ea812f008e 0xb6c2c0402d8ac2 0x160c17481f2808f 0xedc40383b30342))) (q (q (w 0x48c0ce813f0276 0x16440e381990326 0x2d42c285790b0e 0xa9c016873901be) (w 0x1232043c43700a2 0xd9424084d301d6 0x2d421780870b1a 0x14a422b82a701be)) (q (w 0xb439c805105ce 0x8c16d848c810f 0x35e05a8365059e 0x14e41678763008d) (w 0x20fc21e833708fa 0x21c06b858d0b22 0x37c05a805108ae 0x15e42c382a70e72)))) (q (q (q (w 0x712023c02d0b0a 0x3cc2c5857f01ee 0x1ada028c57d00ae 0x10f42c28051066e) (w 0x3cc24487390b16 0x146238857d00ae 0x1602043c5910fd5 0x162c2bf808700a2)) (q (w 0x1462be805701e6 0x3cc2c581f70afd 0x15e023857d00ae 0x146023802d00a1) (w 0x144c24180e90d11 0x43c1ba4087891a 0x9c2c5857901af 0x1bfc2bf8339067a))) (q (q (w 0x1604023857d0b1a 0x4ec083842081bf 0x10c42e583ff0326 0x158424684810906) (w 0x9c2c580df06da 0x11c2be80510b1a 0xb42c283cd0b02 0x1dac043852881bf)) (q (w 0x1604013858b01be 0x21e028858d005a 0x7407480790a0d 0x214c0a8849d0a26) (w 0x9443b5865d0a52 0xcdc1b3835f04ce 0x162c2bc8587010e 0x1bfc2bf8585004e)))))) (q (q (q (q (q (w 0x1442c6802d0b02 0x75a00ec0470afa 0x120c07c8431033a 0xc19b85830902) (w 0x129c051829904ce 0xbb40a881a7091a 0x11c2bc8587079a 0x1614013858b003e)) (q (w 0x35a001c581005a 0xc28340278612 0x7405280b10156 0x11c2be86ff0afe) (w 0x15f200ec0510b1a 0x21e00e8047027a 0xad417986330289 0x162c02882dd0b0e))) (q (q (w 0x15f400e808701e6 0xe1408c4051808e 0x77402840a38b06 0x11c2be81010146) (w 0x161404380f3003a 0x7ac1ec401d805a 0xae40e440518442 0x2c428381ed0442)) (q (w 0xb741608337053e 0x15fc05282c303f2 0x15f400e82910536 0x21e0528697008e) (w 0x28e02f819d0d89 0x164021819d0c7d 0x7414f80a30a0e 0x28e04380470afa)))) (q (q (q (w 0x6741358051044d 0xb7401684370a8a 0xa7c28386db0146 0x11c2be801d053a) (w 0x144096819880a3 0x7414f84370a0e 0x146023857d010e 0x84c0cc80550325)) (q (w 0x28c028800d03da 0xa6c016843705ba 0x21c023857d003a 0x3cc217885a801b) (w 0x11c2be801d0536 0x342c080570b1a 0x160c34386dd07fe 0x48c096850700c6))) (q (q (w 0xa7c219802d0b0a 0xb6023857d003a 0x141c0b580030b19 0x15e42c380a50162) (w 0x3cc2c5857f053e 0x11c2be801d0536 0x10dc0cc800d0b02 0xe2b0802d003a)) (q (w 0xc141b7824708b1 0x7615d842a801b 0xb61ac80eb02cd 0x1e1a023c3cf0b89) (w 0x57a002c0050b32 0x1fc11240518016 0x15e2b2800280ab 0x18e2e681390b7d))))) (q (q (q (q (w 0x175a03fc34f0369 0xc8c3134087806a 0x37e02e87da8147 0x8f2079c1290001) (w 0x2dc1a340f785b2 0x153c09c8550816f 0x14c409c852e81f3 0x1afc068820e81f7)) (q (w 0x28a057c2db015e 0x209c0ca40a385ba 0x41e0d485c28203 0x123a028c0510b89) (w 0x27c2d9410d8122 0x46642980fe821f 0x159c08ec17b0ced 0x48e1f7864c8243))) (q (q (w 0x77a09bc15b004d 0x48a09dc45f0c66 0x4fe1f7867903e2 0x220a0c6d10dbd) (w 0x18dc3b94009802a 0xa0c36d80828297 0x4414640838512 0x8ac18d80088023)) (q (w 0x64004415f8652 0x4600a80108013 0x5619083330011 0x20a00cc35d095d) (w 0xab41148083853e 0xa0b3c1eb0382 0x4e42b3416b8306 0xab404183788307)))) (q (q (q (w 0x19c2041c1c105ba 0x3720cac65309e2 0xe841008257053e 0x7ac22985890386) (w 0x1cba06ec3d10712 0x125401087f3004a 0xfbc13c84e7000a 0xfb4406845a800b)) (q (w 0x3741d081030006 0xf441c481eb0ef2 0x42b380050ada 0xa0413f8511083e) (w 0x9f422b85710ac6 0xe2441840058756 0x861f683ef0ada 0x47a06ec2d90d5d))) (q (q (w 0x1e2c2a080dd03da 0x9740f240dd85b2 0x17bc00585ba823f 0xc04484b2833f) (w 0xf9c037819b01ea 0x63207ac251079a 0x115c07380f50076 0x6fa01dc2b704de)) (q (w 0x14e42c783cd014e 0x2ec00440f58b76 0x1b403c80b10292 0x3b400181bd017a) (w 0x3d2036c0c50d1a 0x1e603985b90d9e 0x121c2e082db0b66 0x31434680ed06fa)))))))) (q (q (q (q (q (q (q (w 0x2ee147806d02f6 0x62c01d819d00dd 0x16cc03985b909e2 0xd3c1aa85c10012) (w 0x2ec19b835906ae 0x1e201dc06d02f6 0x354001406d82f6 0x394004806900da)) (q (w 0x16cc07680c50d1a 0xd3c1ac85c106aa 0x1a3401d879f0076 0xa01dc0c501da) (w 0x614001406d8216 0x1ce08b800280df 0xa03cc1870005 0x44400140bb8312))) (q (q (w 0x3560cd8002817b 0xa07ac16f0005 0x46c001410b8226 0x44e0bd819c8223) (w 0xa08bc1bd0005 0x17ec001411b8376 0x5be0d980028293 0xa0c2c62b0005)) (q (w 0x1b5c00141878c8e 0x23604680028313 0xa0cdc7210005 0x1ddc001419d8922) (w 0x69e3b380028347 0xa0d7c64f0005 0x131c00141438286 0x5760ae80028367)))) (q (q (q (w 0x1f200dc17b0035 0x22c001407d82f6 0xf601e80028117 0xa064c17b0191) (w 0xcbc004400381b6 0xa0c04240db863e 0x10bc2038484810b 0x17320bdc209059a)) (q (w 0x6d62df85d9027a 0x4da0ddc7430c59 0x15ac2938371067a 0xa7400841378ad2) (w 0x1040cc4011853e 0x132020c2230086 0xd9c3af40438096 0x10602180408097))) (q (q (w 0x100c0fd86b1057d 0xa140044043867a 0x158c09b8574809b 0xdac06285750612) (w 0x1b24041856c818b 0x514319844105e6 0x15042b8851101da 0x15cc2ba835908e2)) (q (w 0x4de09c81aa8107 0x20741a285a31099 0x71c09b85630eea 0x10fc09d41998802) (w 0x15d42b1857108ba 0x2c07680e505e6 0x144409e856904ba 0xcdc41f856e81cb))))) (q (q (q (q (w 0x122442683770042 0x3f400580830aee 0x4f42b4813701ca 0x20e14785108043) (w 0xfaa010c2dd0042 0x15c40d087f7038e 0x15ac19f800d0ac6 0x3609b843d0042)) (q (w 0x6641b980050add 0xb140548137067e 0x842b5833f001a 0xc5c42980d8800b) (w 0x149c050800d8a22 0x842b582b7018a 0x1600285770016 0xc1417b81c70375))) (q (q (w 0x1442062c43d0d96 0x1be2038c27b00e2 0x142b4800d063e 0x9c130876a801b) (w 0xc2422e843f06ea 0x15ac2b1800d0a4e 0x80c06e400d8042 0x15a400685750dce)) (q (w 0xa6c16c82af000a 0x15aa002c0050ad2 0xf34222400d86aa 0x1409040218ae2) (w 0x66c08880b6804f 0x142b3809f022e 0xe6c089819a81bb 0x15dc0bb87af0326)))) (q (q (q (w 0x17434040e58546 0x394100405d80ca 0x158c01a871281cb 0x45a07ec0050ace) (w 0x1740724113813e 0x37407e811302ae 0xbd413e85750dd6 0xdc41b987690a22)) (q (w 0x1a2c29380f30ad2 0x142b385630ae2 0x1761b580210756 0x37600286590acd) (w 0x3bc1a982db06f1 0x144414780dd0a22 0x1742b580210aee 0x17609c85688043))) (q (q (w 0x8600285670042 0x39600287690acd 0x3ce002805d0acd 0x54c15080c30c81) (w 0x1e8423d83f90ce2 0xe24254848b02ae 0x5842a081b702da 0xf44079817f0e7e)) (q (w 0x1a2c29380210ade 0x30e00285670ad6 0x87c10081e9015d 0xb6c042814b0282) (w 0xf441c4854105de 0x30c2ba40af8412 0x3cc057856b01ca 0x159a010c0210ade)))))) (q (q (q (q (q (w 0x144200bc005002e 0xcdc16d807580ea 0xc3c2b585270042 0x1b2c00285670602) (w 0x9d421482aa8187 0xe426d87d10496 0x1d8a072c499098a 0x108416d856b0502)) (q (w 0x71c29c80e501a6 0xadc19b85630ae2 0x39620080050ace 0xd042b580130a21) (w 0x15bc010838d01ca 0x5c09480c3002e 0x5e18b85108027 0xf61fb80c90079))) (q (q (w 0xf424687c501b9 0x10cc101820f0902 0xa842a0801703de 0xcdc0098577085e) (w 0x1994110403d8042 0x7bc00b803d05a6 0x5e1508021066e 0xa8c00b862503b1)) (q (w 0x1bf401083370a82 0x65200bc021066e 0x44406f403d84ba 0x3740f7809f0a22) (w 0x802061c0050ace 0xa54049809d010e 0x15c404f834b011a 0xadc00285670ac6)))) (q (q (q (w 0x3741c6836d0502 0x5c16d856b0026 0xbfc1a540878042 0x15c4043837505ea) (w 0x15ac15b80210ac6 0x142b3801305b6 0x1442009c0c3002e 0x98438c8575007a)) (q (w 0x15ac002856701ba 0x4c010801705b6 0x4e002856700ba 0x91200bc0b70045) (w 0x1b2c22e85770876 0x804088819b02de 0xbcc08e85411056 0x8600285670026))) (q (q (w 0xaac121809d0301 0xcc0668078807b 0x1a7c07a82010222 0x4c0028567013e) (w 0xb3c10a820b0432 0xf414880b50a7e 0xdc42b483370682 0x15c43fb83750de6)) (q (w 0x159c00982f3071a 0x15da019c0dd000a 0xaa01ec03306ca 0x3d42a085110006) (w 0x95c04580168007 0x1ec2408335085a 0xf40138003091a 0xcc2bb836b0026))))) (q (q (q (q (w 0x159c02e80dd000a 0x140c14003800a 0x15bc16d80d2802f 0x15ac00b8569015e) (w 0x4a43ba83370006 0x15a4057856f0802 0xae001856b002e 0xac2ba832b0cb1)) (q (w 0x15ac00980050ace 0x840af402b8006 0xd4c312801301ba 0x15dc09a857505b6) (w 0x15ac00b85690056 0xc040b940038006 0xf640d640138aea 0xc6c0af820f02f6))) (q (q (w 0xc00285410652 0xb6c3e1835305b6 0xc5a00bc08306a6 0xc042ba85110ca6) (w 0x159c00b856b06ea 0x1e52010c27d000a 0x13840818275082e 0xdd404f87130336)) (q (w 0x159c1c280370ac6 0xae001856d000a 0xdc01587131011 0x15b42b18571070a) (w 0x142b382b70006 0x101c038402b84ba 0x1e14010802b0ade 0x80c00b856b0006)))) (q (q (q (w 0x8600285670226 0x5428880e902b9 0x8600180270042 0x1c643b48279050d) (w 0x66a015c70f07de 0x11b41f682a90ea2 0xcdc1b08371002a 0x15d422481130042)) (q (w 0x15ac3c280270056 0x158c2b88471002e 0x142b380030ada 0x23406c4015856e) (w 0x194c288809f062e 0x159c00980050ace 0x15dc001856d000a 0x5cc2ba4005802a))) (q (q (w 0xc2b682f30656 0xb6c00680748007 0x15dc00180050ad6 0xe002856b002a) (w 0x3ca002c0850d4d 0x11aa001c0dd0006 0x2082006c4690dea 0x100441f847d038e)) (q (w 0x10fc0bc4013887a 0x5e0d98002802b 0x862e0826f0b9d 0x62013c10b0005) (w 0x1c04107401986c6 0x6c2015c29b0c46 0x4e4073403385ba 0x17609c819e807b))))))) (q (q (q (q (q (q (w 0x81200cc3550031 0xb7413440718792 0x1e6007830c80eb 0x59a03dc1cd039d) (w 0xd7c0604083801e 0xde1c28036810f 0xa036c06d0005 0xf5c001408b87a6)) (q (w 0x2761ea8002811b 0xa030c0610005 0x2f4001405980b2 0x2de06a8002815f) (w 0xa05ec1270005 0x4c400140c18256 0x32609780028187 0xa066c1150005))) (q (q (w 0x4b4001405f80be 0x34e06483c08007 0xdd4130815b01ad 0x3340f7812481ab) (w 0x3661aa85b281af 0x37615b801b0319 0x3fa012c0250211 0xbc13681410ee6)) (q (w 0x82439f83d10712 0x37e0ed879a805f 0x3962e884730371 0x30e10680c30785) (w 0x22c1c480cd03e9 0x2741048054819b 0x9e01381ae80ab 0x39e064808b0d71)))) (q (q (q (w 0x3ce0a683570011 0xdfc1bd83190109 0x1b405d40fd85ba 0x32036c0b70236) (w 0x360c3806d002e 0x8e1b280b50045 0x2dc00784490019 0x1b605b81a6801b)) (q (w 0x8a013c0b7004d 0x2d42694023891a 0x2ee22484710eca 0x14bc05d80e90a2d) (w 0x8e04f8023012e 0x20ac07f88030d29 0xd4c28b82db0c4a 0x1b8a011c09f0046))) (q (q (w 0x43400480a706ce 0x5140748169010e 0x16e42c785bb08e2 0x16dc28b84f10a2e) (w 0x742fe40878892 0x760b481a50172 0x2240a280530966 0xe1404d80370122)) (q (w 0x25c2978471010e 0x16cc2dd85b90b1e 0x43420c80a6810f 0xfbc0a2886102d2) (w 0x21c2df814510c2 0x16e42c785bb08e2 0x8e011809f0b66 0x8a043c08d01ad))))) (q (q (q (q (w 0x8e04f85b9079a 0x3541b8406d80da 0x2f40c2816a814f 0x2e605b80f50322) (w 0x2e40318301014d 0x170c2c985510046 0x32053c06d0002 0x2f40b7400d890e)) (q (w 0x2dc07a80170322 0x218401b85bc802f 0x24c13881e107de 0x164c2e480170b8a) (w 0x18c04c80fb0002 0x1b42e380f9001a 0x5e0118001014e 0x5c01180270315))) (q (q (w 0x3fc0398142802f 0x64402480ab017a 0x8c07a80b70326 0x1ea039c0170a9e) (w 0xa4038843f0622 0x1f5c09186c908be 0xfbc1c283cd0b76 0xdc2db40298b6e)) (q (w 0x3fc0478189092a 0x29402480ab003e 0x3d405b81930322 0x564021832d09ce) (w 0xf34297858f0b76 0x16fc0138028803f 0x14bc00f85b5001a 0x16cc2dc802300e6)))) (q (q (q (w 0x1d3a006c01700da 0x27406480d3086a 0x3fa00bc00d0412 0x20200fc05900be) (w 0x642011c0e900ce 0x3d405b80298192 0x12604f8043801a 0x5c2d9801b0019)) (q (w 0xfbc012401b8092 0x12c4262886110a2 0x6c031802582a2 0x163c2dd80170b66) (w 0x1f200bc0490b6a 0x16c05580ff00ca 0x1d2c325802302be 0x3bc1ac828f00c2))) (q (q (w 0x3c04b852f0a2e 0x12400d800d002e 0x3040b2400d8086 0x1bfc00640178812) (w 0x87c127821a8037 0x79c16c8209044a 0x1260c785d28087 0x1202cc0690011)) (q (w 0x37c07f400581a2 0xa6c42980b30ee2 0x344004405b85b2 0x21a033c2db0c1e) (w 0x3c0a9405f80be 0x1ce00781b680db 0x67203dc00f0a29 0x3c0704081801e)))))) (q (q (q (q (q (w 0x23e00780f6810f 0x152015c00f0055 0x1fc004400f801e 0x1cc05f806c80ab) (w 0x16c29d406d80ee 0x284042802c80e7 0x32404583be805b 0xcc08c40778712)) (q (w 0x216198808680ff 0x14ca045c407092d 0x4041b84093812e 0x29610380da8133) (w 0x22053c0b101fd 0x1dc29a40ab8196 0x6342f540b18a6e 0x14ec00585308167))) (q (q (w 0x14bc01d85168173 0x2ee04f858e8077 0x171a05fc0bd0321 0x1732060c5ed0036) (w 0x181a065c5f70036 0x34615b80b30192 0x3561ef87eb0ba9 0x1a5206bc03b0369)) (q (w 0x6a42ec40df827a 0x17ac024853681c3 0x3be04e87c08093 0x3de1f8876d0841) (w 0x173c29e87ff0b81 0x17743f386ce81f3 0x16c2db40fb8166 0x2c407d80770b8a)))) (q (q (q (w 0x110c375407787fe 0x156c37684208163 0xe60e384c50072 0xe414082e30841) (w 0x16c367403980ee 0x21203bc0b30a6e 0x1734298851902ca 0x1dc06480ef0b66)) (q (w 0x2c41b9407787fe 0x5c4262855b08f2 0x27c01c8077038e 0x3241e14039812e) (w 0x1fa03bc09d0412 0x14c42e185190e96 0x1de03b85b30163 0x2c206bc0d70b69))) (q (q (w 0x122058c0d70e46 0x27c04b803900ee 0x119c03d848a80ef 0x3dc0f1839307da) (w 0x10ec211817d0212 0x9dc23c81330c52 0x6d405880d7066e 0xd425583ff08e2)) (q (w 0x12fc26c8387099a 0x71c26284c30932 0x27c04d809100ee 0xe604b80390092) (w 0xcc428c8017010d 0x179400d85c4802f 0x33402280fe80ef 0x6c00b853080f7))))) (q (q (q (q (w 0x25c04f80f9001a 0xfc01c80c10196 0x7c007858e802f 0x164c10486bf013e) (w 0x1e2003c59f000e 0x1e44179831d0cd6 0x132c2ad84b6801f 0x16e401cc6f30e1e)) (q (w 0xf1c29c818b001e 0x5c2f580970092 0x10c004400f800e 0x10e391836306ba) (w 0xe4024c0e70b6d 0x82402183cf0a72 0x3c0038017078e 0x11cc35f802e8087))) (q (q (w 0x82400d813d05b2 0xbc04f8048805f 0x3c0218209079e 0x3e01f8007002e) (w 0x1c00b80e70b41 0x3c060801b0412 0xe24078807a801f 0x14c42d98331008e)) (q (w 0x5c1e38097013e 0x3c2e685c7000e 0x30c0b1804e800f 0x1a0c149801f041a) (w 0xcc429807f01d6 0x25c05c80c9064e 0x11c406880e105ba 0xadc059809d00c6)))) (q (q (q (w 0x1e84203804a801f 0xa5c05483da802f 0xafc162837106e6 0x34c24081f9066e) (w 0x9040f388250fea 0x28400b80db0012 0x274031803d00ba 0x2e4246809b056e)) (q (w 0xdac15b8063012e 0xbc01680e0805f 0x3c2fb80970172 0xadc06e80b300c6) (w 0x1940364007800e 0x3e074885301fe 0x132017c3630d75 0x17401f40438516))) (q (q (w 0x1b40178058807f 0x18407480430046 0x14bc28b80b50ca6 0x2ec04b85390072) (w 0x1aa2017c03f011e 0xbc04b853d0ffe 0x51c007401b8036 0xe1c28c8035010a)) (q (w 0x24400585930a72 0x14c4429801f0136 0x262007c00b012e 0xcfc017c259012a) (w 0x2ec04b810f0272 0xfc00d8007001e 0x21402186b4801f 0x146403080a101d2))))))))) (q (q (q (q (q (q (w 0x25c05c800b0b9e 0xe400680208073 0x24a007c01b001e 0xb4c05680ff0f5a) (w 0xb6400c802b0c4a 0x1200cc13d0c46 0x37c16d80b501d6 0x642da40058d1a)) (q (w 0x27c0078097000a 0xb740468082800b 0x4408f85fc8033 0x1ba432284b309b6) (w 0xd400c85c50112 0x1cf4019801f01fe 0x16cc298868d05ba 0xea00cc107012e))) (q (q (w 0x41c00c800b012e 0x1c0078005013e 0x163a002c007079a 0x27c2cb8593027a) (w 0x160078005007a 0x142df809700e5 0x16ac04b802e8017 0x2c2e6833f0bde)) (q (w 0x2e04f8007000a 0xb7407e807501e5 0x25c29d80eb0912 0x2c2df85d908e2) (w 0x130a005c09f000a 0x3fc01a8387018e 0x17bc2d585e300be 0x130c029801c801f)))) (q (q (q (w 0xdc04483870966 0x17bc2d5800f070a 0xeac0a780910136 0x3404b853b10a6) (w 0x1400580cb0bee 0x342e04005800e 0x5c0508008800f 0x2e04687aa8013)) (q (w 0x14ac05d805b0b25 0x3e0358097018a 0xfb400583ef00ed 0x1c42888610206) (w 0x27c035800f028a 0x354062400b800a 0x92007c36b02aa 0x74c215401780d6))) (q (q (w 0x5a4220801703a2 0x2c007806b028a 0x4402a400b800a 0xb7405186830c12) (w 0x4fc2f2400f864e 0xb7429e83270f6e 0x3fc08280408023 0xacc0228825086e)) (q (w 0x2a40ff401783d6 0xd0c14b8175057e 0x27c1894019845e 0xfcc26f84e50032) (w 0x1b2c4268539012e 0x3b4055401980d6 0x274064808b051e 0xb7429e85370a1a))))) (q (q (q (q (w 0x3e075800e8037 0x4e400380a30036 0x1a403e401b812e 0x2401180db01d2) (w 0x18432580430a66 0x27404b800d01c6 0x174c2ed848d0a36 0x2622b80190036)) (q (w 0xf3403587030025 0x18404685ac8027 0x4fc016850d0a6a 0x4604b82dd0022) (w 0x88c00b80a501fd 0x5e04681eb00be 0xfbc364801508bd 0x5c2e880e500e2))) (q (q (w 0x28442980610086 0x14cc2cb85db0a36 0x4c00380970022 0x115c00483cd03fa) (w 0x16002800b00d6 0x2609e800f019d 0x3ac05a823100cd 0x14bc2d980d905b6)) (q (w 0x1404f80970012 0x16d402d85328013 0x27c04b80090b86 0x17a2002c0050016) (w 0x197a004c3450f1e 0x9a005c3f30622 0x14037400f800a 0x4e00280f48023)))) (q (q (q (w 0x15a00ac0050291 0x140404017800a 0x6e00281a28033 0x2da00ec005015d) (w 0x2d400a8005800a 0x7600e8010802b 0x7e00280bd032d 0x8600780510bc5)) (q (w 0x6442980a7003d 0x3c00d8013003a 0xe140e388688037 0xa42e3401f8802) (w 0x17242e283cf003e 0x3c0028013002a 0xf3c02e801e8047 0x7e01182b70042))) (q (q (w 0x2cc00980050051 0x7e01182b7003e 0x2c36582fd0c59 0x6c29a81c70012) (w 0x4e42cd85df0b6e 0x1c6c007801f0046 0x5c34d4009803e 0x4c05f400b81fe)) (q (w 0xc40084017800a 0x2415380050026 0x2c00181908023 0x4400b80038032) (w 0x4c1d5838b003a 0x173a005c00f000a 0x342858001002a 0x241d5800b000e)))))) (q (w 0x740014001801e 0x3400b80050026 0x3c004838b0bda 0x1400980010052) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h28 h30 h32 h44 h56 h58 h59 h60 h64 h79 h91 h100 h120 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2710618 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1788 u36 36),(R u56 Z2811 56),(R u1 Z3 1)⟩,⟨(R Z405 u88 88),(R u56 Z2025 56),(R (R Z3260 u95 95) u123 123),(R Z405 u88 88)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2341,Z3816,(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1336 u122 122),Z2487,Z4041,(R Z1336 u122 122)⟩⟩,⟨⟨(R u1 Z38 1),(R u100 Z1866 100),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u1 Z38 1)⟩,⟨(R u10 Z478 10),(R u121 Z2102 121),Z3351,(R u10 Z478 10)⟩,⟨Z934,Z2365,(R Z3912 u8 8),Z934⟩,⟨(R u31 (R u21 Z1458 21) 31),(R Z2588 u122 122),Z4090,(R u31 (R u21 Z1458 21) 31)⟩⟩,⟨⟨(R u65 Z116 65),Z1905,(R u57 Z3112 57),(R u65 Z116 65)⟩,⟨(R u79 Z648 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3522,(R u79 Z648 79)⟩,⟨(R Z1038 u88 88),Z2390,(R Z3982 u20 20),(R Z1038 u88 88)⟩,⟨(R Z1547 u96 96),(R Z2644 u123 123),Z4123,(R Z1547 u96 96)⟩⟩,⟨⟨(R u100 Z186 100),(R u37 Z1960 37),Z3198,(R u100 Z186 100)⟩,⟨(R (R u79 Z773 79) u95 95),(R u37 Z2278 37),Z3651,(R (R u79 Z773 79) u95 95)⟩,⟨(R u85 Z1168 85),Z2425,(R Z4017 u20 20),(R u85 Z1168 85)⟩,⟨Z1732,(R u37 (R u21 Z2719 21) 37),Z4143,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u100 Z1799 100),Z2850,(R u1 Z16 1)⟩,⟨(R u65 Z449 65),(R u100 Z2048 100),(R (R (R Z3312 u96 96) u120 120) u124 124),(R u65 Z449 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z2345,Z3866,(R (R Z906 u20 20) u22 22)⟩,⟨(R (R Z1340 u74 74) u122 122),(R u121 Z2516 121),Z4045,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨(R u1 Z45 1),(R u100 Z1870 100),(R u57 Z2926 57),(R u1 Z45 1)⟩,⟨(R u12 Z521 12),(R u10 Z2135 10),Z3445,(R u12 Z521 12)⟩,⟨Z968,Z2370,Z3944,Z968⟩,⟨(R u85 Z1481 85),(R Z2593 u122 122),Z4094,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1910 37),(R u121 Z3132 121),(R u65 Z128 65)⟩,⟨Z699,Z2200,Z3560,Z699⟩,⟨(R u85 Z1061 85),(R Z2406 u15 15),Z3990,(R u85 Z1061 85)⟩,⟨(R u31 (R (R (R Z1579 u15 15) u23 23) u27 27) 31),(R u56 Z2648 56),Z4127,(R u31 (R (R (R Z1579 u15 15) u23 23) u27 27) 31)⟩⟩,⟨⟨Z288,(R u37 Z1972 37),(R Z3206 u122 122),Z288⟩,⟨(R u79 Z805 79),(R Z2299 u173 173),Z3666,(R u79 Z805 79)⟩,⟨(R u57 Z1242 57),Z2429,(R Z4024 u20 20),(R u57 Z1242 57)⟩,⟨(R u100 Z1750 100),(R u101 (R u85 Z2745 85) 101),Z4149,(R u100 Z1750 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1811,(R Z2855 u120 120),(R u65 Z23 65)⟩,⟨(R u12 (R u10 Z462 10) 12),Z2064,Z3318,(R u12 (R u10 Z462 10) 12)⟩,⟨Z923,Z2349,(R (R Z3900 u8 8) u20 20),Z923⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2560,Z4082,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 Z1880 37),(R u121 Z2941 121),(R u65 Z71 65)⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z2167 u74 74) u122 122),Z3496,(R u91 (R u79 Z555 79) 91)⟩,⟨Z972,Z2374,Z3951,Z972⟩,⟨(R Z1496 u95 95),(R (R Z2615 u59 59) u179 179),Z4102,(R Z1496 u95 95)⟩⟩,⟨⟨Z141,(R u101 Z1934 101),(R u121 Z3144 121),Z141⟩,⟨(R Z719 u74 74),(R Z2220 u123 123),Z3613,(R Z719 u74 74)⟩,⟨(R u85 Z1069 85),Z2413,Z3998,(R u85 Z1069 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u100 Z2676 100),Z4133,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1995 101),Z3211,(R u79 Z335 79)⟩,⟨Z830,Z2325,Z3746,Z830⟩,⟨(R u121 Z1268 121),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z4028 u20 20),(R u121 Z1268 121)⟩,⟨Z1755,(R u56 Z2765 56),Z4159,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1853 100),(R u56 (R u24 Z2863 24) 56),(R u65 Z32 65)⟩,⟨(R u12 (R u10 Z472 10) 12),(R u57 Z2080 57),Z3323,(R u12 (R u10 Z472 10) 12)⟩,⟨Z927,Z2356,(R Z3908 u8 8),Z927⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2567 u58 58) u178 178),Z4086,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u1 Z92 1)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z2181,Z3505,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z985,Z2383,Z3956,Z985⟩,⟨Z1543,(R (R Z2620 u59 59) u179 179),Z4117,Z1543⟩⟩,⟨⟨(R u100 Z177 100),(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u100 Z177 100)⟩,⟨(R u79 Z757 79),(R u100 Z2251 100),Z3641,(R u79 Z757 79)⟩,⟨(R u85 Z1109 85),(R u79 Z2418 79),Z4007,(R u85 Z1109 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z2695 u120 120) u124 124),Z4139,(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z401,(R u101 Z2000 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z401⟩,⟨(R u21 (R u1 Z849 1) 21),Z2333,Z3756,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 Z1280 121),Z2483,Z4036,(R u121 Z1280 121)⟩,⟨Z1765,Z2797,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1796 100),(R u56 Z2812 56),(R u1 Z5 1)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u100 Z2042 100),(R (R Z3262 u95 95) u123 123),(R u10 (R u1 Z408 1) 10)⟩,⟨Z883,Z2342,Z3817,Z883⟩,⟨(R (R Z1337 u74 74) u122 122),Z2488,Z4042,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨(R u1 Z39 1),(R u100 Z1867 100),(R u57 Z2923 57),(R u1 Z39 1)⟩,⟨(R u10 Z484 10),(R u121 Z2106 121),Z3380,(R u10 Z484 10)⟩,⟨Z936,Z2366,(R Z3917 u8 8),Z936⟩,⟨(R u31 (R u21 Z1461 21) 31),(R Z2589 u122 122),Z4091,(R u31 (R u21 Z1461 21) 31)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1906 37),(R u57 Z3117 57),(R u65 Z117 65)⟩,⟨Z654,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3524,Z654⟩,⟨(R u21 Z1057 21),Z2394,Z3983,(R u21 Z1057 21)⟩,⟨(R Z1548 u96 96),(R Z2645 u123 123),Z4124,(R Z1548 u96 96)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u22 22),(R u37 Z1961 37),Z3199,(R (R (R Z270 u5 5) u8 8) u22 22)⟩,⟨(R (R u79 Z774 79) u95 95),(R u37 Z2281 37),Z3661,(R (R u79 Z774 79) u95 95)⟩,⟨(R u85 Z1171 85),(R u79 Z2426 79),(R Z4020 u20 20),(R u85 Z1171 85)⟩,⟨(R Z1734 u36 36),(R u37 (R u21 Z2720 21) 37),Z4146,(R Z1734 u36 36)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z1800 100),Z2851,(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z450 65),(R u100 Z2050 100),(R (R (R Z3315 u96 96) u120 120) u124 124),(R u65 Z450 65)⟩,⟨Z920,Z2346,Z3868,Z920⟩,⟨(R u91 Z1369 91),Z2537,Z4048,(R u91 Z1369 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z65 65)⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3491,(R u91 (R u79 Z550 79) 91)⟩,⟨Z969,Z2371,Z3947,Z969⟩,⟨(R u85 Z1482 85),Z2594,Z4099,(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1911 37),(R u121 Z3137 121),(R u65 Z129 65)⟩,⟨Z700,Z2214,Z3561,Z700⟩,⟨(R u85 Z1062 85),(R Z2408 u15 15),Z3991,(R u85 Z1062 85)⟩,⟨Z1659,(R u60 Z2649 60),Z4128,Z1659⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1985 101),(R Z3207 u122 122),(R Z296 u69 69)⟩,⟨(R u79 Z807 79),(R u101 Z2304 101),Z3668,(R u79 Z807 79)⟩,⟨(R u57 Z1245 57),Z2435,(R Z4025 u20 20),(R u57 Z1245 57)⟩,⟨(R u100 Z1752 100),(R u101 (R u85 Z2746 85) 101),Z4152,(R u100 Z1752 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1817,(R Z2856 u120 120),(R u65 Z26 65)⟩,⟨(R u12 (R u10 Z463 10) 12),(R u57 Z2067 57),Z3319,(R u12 (R u10 Z463 10) 12)⟩,⟨Z924,Z2351,(R Z3901 u8 8),Z924⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2562 u58 58) u178 178),Z4083,(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨(R Z87 u74 74),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),(R Z87 u74 74)⟩,⟨(R u79 Z556 79),(R (R Z2168 u74 74) u122 122),Z3500,(R u79 Z556 79)⟩,⟨(R u91 Z980 91),Z2375,Z3952,(R u91 Z980 91)⟩,⟨Z1532,(R (R Z2616 u59 59) u179 179),Z4114,Z1532⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R u101 Z1936 101),(R u121 Z3150 121),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R Z720 u74 74),(R Z2221 u123 123),Z3632,(R Z720 u74 74)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2414,Z4000,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2677,Z4134,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1996 101),(R u31 Z3226 31),(R u79 Z343 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2329,Z3747,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z4029 u20 20),(R u121 Z1271 121)⟩,⟨Z1757,(R u56 Z2767 56),Z4160,Z1757⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u100 Z1857 100),(R u56 (R u24 Z2869 24) 56),(R (R u65 Z34 65) u69 69)⟩,⟨(R u12 (R u10 Z473 10) 12),(R u121 Z2093 121),Z3325,(R u12 (R u10 Z473 10) 12)⟩,⟨Z929,Z2359,(R Z3909 u8 8),Z929⟩,⟨(R u91 Z1422 91),Z2574,Z4087,(R u91 Z1422 91)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1894 101),Z3105,(R u1 Z102 1)⟩,⟨(R (R Z639 u5 5) u15 15),Z2185,Z3506,(R (R Z639 u5 5) u15 15)⟩,⟨Z1017,Z2385,Z3959,Z1017⟩,⟨Z1544,Z2639,Z4118,Z1544⟩⟩,⟨⟨Z179,Z1957,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z179⟩,⟨(R u79 Z763 79),(R u100 Z2254 100),Z3644,(R u79 Z763 79)⟩,⟨(R u85 Z1111 85),Z2420,Z4008,(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2700,Z4140,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R Z402 u88 88),Z2009,Z3245,(R Z402 u88 88)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2335,Z3757,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1288,Z2484,Z4037,Z1288⟩,⟨Z1782,(R Z2802 u120 120),Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u100 Z1797 100),(R u56 Z2814 56),(R u1 Z9 1)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u100 Z2044 100),(R (R Z3263 u95 95) u123 123),(R u10 (R u1 Z414 1) 10)⟩,⟨Z903,Z2343,Z3823,Z903⟩,⟨(R (R Z1338 u74 74) u122 122),(R u57 Z2490 57),Z4043,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u100 Z1868 100),(R u57 Z2924 57),(R u10 (R u1 Z43 1) 10)⟩,⟨Z512,Z2112,Z3417,Z512⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z2367,Z3942,(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u31 (R u21 Z1462 21) 31),(R Z2591 u122 122),Z4092,(R u31 (R u21 Z1462 21) 31)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1907 37),(R u57 Z3118 57),(R u65 Z118 65)⟩,⟨Z671,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3525,Z671⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u23 23),Z2399,Z3984,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u23 23)⟩,⟨(R Z1550 u96 96),(R Z2646 u123 123),Z4125,(R Z1550 u96 96)⟩⟩,⟨⟨Z284,(R u37 Z1969 37),Z3204,Z284⟩,⟨(R (R u79 Z775 79) u95 95),(R u37 Z2284 37),Z3663,(R (R u79 Z775 79) u95 95)⟩,⟨(R (R Z1180 u88 88) u95 95),(R u79 Z2427 79),(R Z4021 u20 20),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z1735 u36 36),(R u101 (R u85 Z2736 85) 101),Z4147,(R Z1735 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u100 Z1801 100),Z2852,(R u65 Z19 65)⟩,⟨(R Z455 u74 74),Z2052,(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z455 u74 74)⟩,⟨Z921,Z2347,(R Z3896 u8 8),Z921⟩,⟨(R u91 Z1375 91),Z2541,Z4049,(R u91 Z1375 91)⟩⟩,⟨⟨(R u65 Z67 65),(R u37 Z1875 37),(R u121 Z2939 121),(R u65 Z67 65)⟩,⟨(R u79 Z551 79),(R Z2164 u122 122),Z3493,(R u79 Z551 79)⟩,⟨(R u91 Z970 91),Z2372,Z3948,(R u91 Z970 91)⟩,⟨(R u85 Z1490 85),Z2606,Z4100,(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1913 37),(R u121 Z3138 121),(R u65 Z130 65)⟩,⟨Z717,(R Z2217 u123 123),Z3608,Z717⟩,⟨(R u85 Z1065 85),Z2409,Z3992,(R u85 Z1065 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u60 (R u56 Z2652 56) 60),Z4131,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1987 101),(R Z3209 u122 122),(R u79 Z331 79)⟩,⟨(R u79 Z812 79),(R u101 Z2317 101),Z3670,(R u79 Z812 79)⟩,⟨(R Z1256 u27 27),Z2437,(R Z4026 u20 20),(R Z1256 u27 27)⟩,⟨(R u100 Z1753 100),Z2753,Z4153,(R u100 Z1753 100)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u100 Z1846 100),(R u56 Z2860 56),(R u65 Z27 65)⟩,⟨(R u12 (R u10 Z470 10) 12),(R u57 Z2070 57),Z3321,(R u12 (R u10 Z470 10) 12)⟩,⟨Z925,Z2353,(R Z3905 u8 8),Z925⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z2563 u58 58) u178 178),Z4084,(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨Z88,(R u101 Z1889 101),(R u121 Z2943 121),Z88⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R Z2169 u74 74) u122 122),Z3501,(R u91 (R u79 Z557 79) 91)⟩,⟨Z981,Z2376,Z3953,Z981⟩,⟨Z1533,(R (R Z2618 u59 59) u179 179),Z4115,Z1533⟩⟩,⟨⟨Z173,(R u101 Z1937 101),Z3155,Z173⟩,⟨(R Z723 u74 74),(R Z2222 u123 123),Z3635,(R Z723 u74 74)⟩,⟨(R u85 Z1107 85),(R u79 Z2415 79),Z4002,(R u85 Z1107 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u100 Z2683 100),Z4135,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1997 101),(R u31 Z3227 31),(R Z349 u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2330,Z3749,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z4032 u20 20),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1758,(R Z2778 u22 22),Z4161,Z1758⟩⟩⟩,⟨⟨⟨Z35,(R u100 Z1858 100),(R u56 (R u24 Z2875 24) 56),Z35⟩,⟨(R u12 (R u10 Z474 10) 12),(R u121 Z2096 121),Z3327,(R u12 (R u10 Z474 10) 12)⟩,⟨Z930,Z2361,(R Z3910 u8 8),Z930⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z2579,Z4088,(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1898 101),(R u57 Z3106 57),(R u1 Z103 1)⟩,⟨(R u79 Z645 79),Z2188,Z3519,(R u79 Z645 79)⟩,⟨Z1023,Z2387,Z3960,Z1023⟩,⟨Z1545,(R Z2641 u123 123),Z4119,Z1545⟩⟩,⟨⟨(R u100 Z180 100),Z1958,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u100 Z180 100)⟩,⟨(R (R u79 Z771 79) u95 95),(R u100 Z2260 100),Z3645,(R (R u79 Z771 79) u95 95)⟩,⟨(R u85 Z1112 85),(R u79 Z2421 79),Z4014,(R u85 Z1112 85)⟩,⟨Z1712,(R u37 (R u21 Z2710 21) 37),Z4141,Z1712⟩⟩,⟨⟨(R Z403 u88 88),Z2011,(R Z3258 u123 123),(R Z403 u88 88)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2339,Z3765,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2485,Z4039,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1785,(R Z2803 u120 120),Z1785,Z1785⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u100 Z1798 100),Z2849,(R u1 Z11 1)⟩,⟨(R u65 Z447 65),Z2046,Z3293,(R u65 Z447 65)⟩,⟨(R (R Z904 u20 20) u22 22),Z2344,Z3854,(R (R Z904 u20 20) u22 22)⟩,⟨(R (R Z1339 u74 74) u122 122),Z2511,Z4044,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u100 Z1869 100),(R u57 Z2925 57),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u12 Z516 12),Z2117,Z3420,(R u12 Z516 12)⟩,⟨(R u91 Z967 91),Z2368,(R Z3943 u20 20),(R u91 Z967 91)⟩,⟨(R u21 Z1464 21),(R Z2592 u122 122),Z4093,(R u21 Z1464 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1908 37),(R u57 Z3124 57),(R u65 Z126 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z2198,Z3559,(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨(R u85 Z1060 85),(R Z2404 u15 15),Z3989,(R u85 Z1060 85)⟩,⟨(R u32 (R u31 Z1557 31) 32),Z2647,Z4126,(R u32 (R u31 Z1557 31) 32)⟩⟩,⟨⟨Z287,(R u37 Z1970 37),(R Z3205 u122 122),Z287⟩,⟨(R (R u79 Z776 79) u95 95),(R u37 Z2290 37),Z3665,(R (R u79 Z776 79) u95 95)⟩,⟨Z1235,(R u79 Z2428 79),(R Z4023 u20 20),Z1235⟩,⟨(R u100 Z1749 100),(R u101 (R u85 Z2742 85) 101),Z4148,(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1810,(R Z2853 u120 120),(R u65 Z22 65)⟩,⟨(R u12 (R u10 Z460 10) 12),(R u100 Z2055 100),Z3317,(R u12 (R u10 Z460 10) 12)⟩,⟨Z922,Z2348,(R Z3899 u8 8),Z922⟩,⟨(R u91 Z1381 91),Z2547,Z4081,(R u91 Z1381 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u37 Z1879 37),(R u121 Z2940 121),(R u65 Z68 65)⟩,⟨(R u91 Z554 91),(R (R Z2166 u74 74) u122 122),Z3495,(R u91 Z554 91)⟩,⟨(R u91 Z971 91),Z2373,Z3950,(R u91 Z971 91)⟩,⟨(R u85 Z1493 85),Z2610,Z4101,(R u85 Z1493 85)⟩⟩,⟨⟨Z139,(R u101 Z1933 101),(R u121 Z3143 121),Z139⟩,⟨(R Z718 u74 74),(R Z2219 u123 123),Z3610,(R Z718 u74 74)⟩,⟨(R u85 Z1066 85),(R u79 Z2412 79),Z3996,(R u85 Z1066 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u60 (R u56 Z2658 56) 60),Z4132,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1988 101),(R Z3210 u122 122),(R u79 Z334 79)⟩,⟨Z818,(R u101 Z2320 101),Z3742,Z818⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4027 u20 20),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u100 Z1754 100),(R u56 Z2764 56),Z4158,(R u100 Z1754 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z1852 100),(R u56 Z2862 56),(R u65 Z31 65)⟩,⟨(R u12 (R u10 Z471 10) 12),(R u57 Z2076 57),Z3322,(R u12 (R u10 Z471 10) 12)⟩,⟨Z926,Z2354,(R Z3907 u8 8),Z926⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2565 u58 58) u178 178),Z4085,(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1890 101),(R u121 Z2944 121),(R u1 Z91 1)⟩,⟨(R u91 Z558 91),Z2170,Z3503,(R u91 Z558 91)⟩,⟨(R u91 Z982 91),Z2382,Z3954,(R u91 Z982 91)⟩,⟨Z1536,(R (R Z2619 u59 59) u179 179),Z4116,Z1536⟩⟩,⟨⟨(R u100 Z174 100),(R u101 Z1939 101),Z3158,(R u100 Z174 100)⟩,⟨(R u79 Z755 79),Z2250,Z3639,(R u79 Z755 79)⟩,⟨(R u85 Z1108 85),(R u79 Z2417 79),Z4004,(R u85 Z1108 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u100 Z2689 100),Z4136,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R Z400 u88 88),(R u101 Z1998 101),(R u31 Z3231 31),(R Z400 u88 88)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2332,Z3752,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2482,(R Z4033 u20 20),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1763,Z2796,Z4167,Z1763⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u100 Z1865 100),(R u56 (R u24 Z2878 24) 56),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u12 (R u10 Z475 10) 12),(R u121 Z2100 121),Z3328,(R u12 (R u10 Z475 10) 12)⟩,⟨Z932,Z2362,(R Z3911 u8 8),Z932⟩,⟨Z1447,Z2586,Z4089,Z1447⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),(R u1 Z104 1)⟩,⟨(R u79 Z647 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3521,(R u79 Z647 79)⟩,⟨Z1024,Z2388,(R Z3981 u20 20),Z1024⟩,⟨Z1546,(R Z2642 u123 123),Z4122,Z1546⟩⟩,⟨⟨(R u100 Z183 100),(R u37 Z1959 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u100 Z183 100)⟩,⟨(R u79 Z772 79),Z2276,Z3649,(R u79 Z772 79)⟩,⟨(R u85 Z1167 85),(R u79 Z2424 79),Z4016,(R u85 Z1167 85)⟩,⟨Z1729,(R u37 (R u21 Z2716 21) 37),Z4142,Z1729⟩⟩,⟨⟨(R Z404 u88 88),(R u56 Z2019 56),(R (R Z3259 u95 95) u123 123),(R Z404 u88 88)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2340,Z3773,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1325,Z2486,Z4040,Z1325⟩,⟨(R Z1787 u36 36),Z2806,(R Z1787 u36 36),(R Z1787 u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
