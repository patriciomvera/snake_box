import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719399) (lf 6376087635) (lf 3326211)) (node (lf 13892722831) (lf 4228177943) (lf 53332622835744) (lf 3162467)) (node (lf 14429642887) (lf 56630687883271) (lf 132507057627309) (lf 126458065109076)) (node (lf 99517413531813) (lf 1080987069898670224) (lf 141303956054201) (lf 99517413531813))) (node (node (lf 10000343173) (lf 8781505959783715618958) (lf 68725718556749) (lf 3293473)) (node (lf 10134659219) (lf 8254890043) (lf 15637979301) (lf 3195259)) (node (lf 7969822190145161560200) (lf 1679437) (lf 16175194287) (lf 138554572243056)) (node (lf 6912532487) (lf 51132995510293) (lf 2072701) (lf 6912532487))) (node (node (lf 11208302727) (lf 132503030849681) (lf 139103053717709) (lf 3309867)) (node (lf 10182981059645083369476) (lf 68723570810925) (lf 131407143297191) (lf 98966247473176)) (node (lf 990895282853150860) (lf 5436465223) (lf 141303419347121) (lf 990895282853150860)) (node (lf 468400752277356552) (lf 51682885648454) (lf 17249034479) (lf 468400752277356552))) (node (node (lf 84122371432583) (lf 33538661720085) (lf 15101321423) (lf 3195211)) (node (lf 117110136283269) (lf 4228259873) (lf 136904835915945) (lf 1474612)) (node (lf 6509830161) (lf 8781650092566125265038) (lf 2023635) (lf 6509830161)) (node (lf 3288703013) (lf 136904298930391) (lf 17249018097) (lf 3288703013)))) (node (node (node (lf 1106053) (lf 7449468967) (lf 16846135515) (lf 3178773)) (node (lf 2951695233922430500872) (lf 4161060886) (lf 123709622460577) (lf 3342691)) (node (lf 18143619751945) (lf 127007486173319) (lf 139104127393965) (lf 123159664394326)) (node (lf 11342749829) (lf 6107603027) (lf 1121531562716496056) (lf 11342749829))) (node (node (lf 13221601413) (lf 3288719377) (lf 123709890978005) (lf 3260709)) (node (lf 14161240211) (lf 12685107355) (lf 127558517031076) (lf 3342715)) (node (lf 1794203) (lf 6241755205) (lf 131407143362735) (lf 1794203)) (node (lf 127004935774343) (lf 50583239688212) (lf 68727664902204) (lf 127004935774343))) (node (node (lf 11208417415) (lf 132503030800529) (lf 9298167940976811344076) (lf 3178821)) (node (lf 12147925139) (lf 12685058221) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 12819062927) (lf 7449731143) (lf 9445818464107209818288) (lf 12819062927)) (node (lf 6789194545579406164104) (lf 122610110881991) (lf 17248936127) (lf 6789194545579406164104))) (node (node (lf 92918464454789) (lf 32988905898004) (lf 14967070935) (lf 3342667)) (node (lf 1677910023) (lf 4161142816) (lf 136905372803241) (lf 126455917625396)) (node (lf 1843361) (lf 62128917192781) (lf 2056371) (lf 1843361)) (node (lf 3020201997) (lf 123709622493337) (lf 141304224751841) (lf 3020201997)))) (node (node (node (lf 1089541) (lf 11879702671) (lf 9224371956933029675162) (lf 3326229)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 9445746397716005191840) (lf 3342701)) (node (lf 17593863929864) (lf 647245) (lf 62129856897071) (lf 138552827412566)) (node (lf 12148056197) (lf 14430150867) (lf 8389615675) (lf 12148056197))) (node (node (lf 1105927) (lf 3288702993) (lf 14832853205) (lf 3211559)) (node (lf 46730922074131) (lf 9224227824150620029082) (lf 61029808365607) (lf 1179664)) (node (lf 12684845197) (lf 14832771277) (lf 62129856716849) (lf 12684845197)) (node (lf 1384489) (lf 990910679573217476) (lf 139105067180253) (lf 1384489))) (node (node (lf 1122313) (lf 3557187603) (lf 1576312652513886286) (lf 3342661)) (node (lf 12147957909) (lf 1135011022429913260) (lf 62129454243881) (lf 138548666662936)) (node (lf 999903581619568790) (lf 14027448519) (lf 1007699) (lf 999903581619568790)) (node (lf 8560118009301034107016) (lf 8191327264458147414166) (lf 1153058960071049406) (lf 8560118009301034107016))) (node (node (lf 9731940485) (lf 101716973625493) (lf 1827031) (lf 3277149)) (node (lf 5838659591) (lf 14295867589) (lf 68727060930605) (lf 1753174)) (node (lf 10805780625) (lf 132506252353743) (lf 1126035161941164210) (lf 10805780625)) (node (lf 12685025453) (lf 1008925627905638552) (lf 3162371) (lf 12685025453)))) (node (node (node (lf 2483200005) (lf 16040452263) (lf 68725718605909) (lf 3162395)) (node (lf 1543675923) (lf 136351858360472) (lf 1859683) (lf 3309935)) (node (lf 6789122479188201341064) (lf 1695949) (lf 16175194343) (lf 138553498501216)) (node (lf 2751782919) (lf 14430134419) (lf 16980598971) (lf 2751782919))) (node (node (lf 2617434119) (lf 7583703057) (lf 15101305045) (lf 3162411)) (node (lf 46732801155093) (lf 68723570860085) (lf 468430992672604198) (lf 126453501706256)) (node (lf 990879889287708812) (lf 13758931085) (lf 508967238012370992) (lf 990879889287708812)) (node (lf 216195324652584968) (lf 990910679573102740) (lf 1153060609606910140) (lf 216195324652584968))) (node (node (lf 22541666230281) (lf 12148170899) (lf 15101321435) (lf 3260743)) (node (lf 117110136316053) (lf 1564859) (lf 16712016103) (lf 123156577386536)) (node (lf 1318945) (lf 16040714439) (lf 679987) (lf 1318945)) (node (lf 1532077) (lf 9076798001593970114710) (lf 1126035162746568894) (lf 1532077))) (node (node (lf 9731956871) (lf 846776247694688404) (lf 53332690051105) (lf 3277151)) (node (lf 10268893319) (lf 116561924366468) (lf 16175177933) (lf 2031736)) (node (lf 29140078370853) (lf 123709085556881) (lf 2023655) (lf 29140078370853)) (node (lf 15906349229) (lf 1794139) (lf 3252619) (lf 15906349229))))) (node (node (node (node (lf 155653) (lf 4228259887) (lf 8255168603) (lf 3350935)) (node (lf 11745222791) (lf 4161159206) (lf 53332488618016) (lf 3195235)) (node (lf 1253401) (lf 1468229558850871302) (lf 16980484301) (lf 131955623329876)) (node (lf 11611218085) (lf 1080987069898653840) (lf 1153058410315186392) (lf 11611218085))) (node (node (lf 11074084997) (lf 1450033) (lf 12839366271999406669900) (lf 3178789)) (node (lf 12013707411) (lf 4228341787) (lf 15906414757) (lf 3219847)) (node (lf 155037179789339) (lf 5436448837) (lf 132507191861423) (lf 138555109113976)) (node (lf 10847144907794660253702) (lf 50583239802948) (lf 68727731888189) (lf 10847144907794660253702))) (node (node (lf 13355786375) (lf 97318390276241) (lf 14832804045) (lf 3326251)) (node (lf 10268876947) (lf 12685107381) (lf 9076870068535266394310) (lf 1245208)) (node (lf 10805797015) (lf 6376005711) (lf 9445818464107210014928) (lf 10805797015)) (node (lf 101716168335525) (lf 51682885648406) (lf 17249034463) (lf 101716168335525))) (node (node (lf 92918464454791) (lf 32988906012708) (lf 15101321423) (lf 3244363)) (node (lf 1237015) (lf 4094042145) (lf 16712081641) (lf 116560312827956)) (node (lf 1297089471455625232) (lf 1712209) (lf 2023603) (lf 1297089471455625232)) (node (lf 4094042157) (lf 123709622509721) (lf 17249018081) (lf 4094042157)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 14832853147) (lf 3227925)) (node (lf 6493974569610265067656) (lf 101716973658265) (lf 141302345441441) (lf 3178861)) (node (lf 17593863946260) (lf 127008023044231) (lf 1135039063399170220) (lf 126458199326806)) (node (lf 99517413499013) (lf 5704933395) (lf 1153058409375531192) (lf 99517413499013))) (node (node (lf 13221666949) (lf 7583703087) (lf 139103322218715) (lf 3309861)) (node (lf 7748434236364146507923) (lf 12819325107) (lf 129757540286628) (lf 83572547584016)) (node (lf 12550627475) (lf 7315497029) (lf 16040714415) (lf 12550627475)) (node (lf 127005338427527) (lf 117112149942421) (lf 68727664771132) (lf 127005338427527))) (node (node (lf 13355901063) (lf 1466419) (lf 1826911) (lf 3227973)) (node (lf 14295408787) (lf 139100905971885) (lf 9076870067985174806694) (lf 126454038577176)) (node (lf 12819030159) (lf 5302181903) (lf 9445818464106941382832) (lf 12819030159)) (node (lf 8560118009301034123428) (lf 122609976631495) (lf 16846282975) (lf 8560118009301034123428))) (node (node (lf 92919001325701) (lf 101716973740197) (lf 1827035) (lf 3293521)) (node (lf 47830433718279) (lf 4026925088) (lf 1117024664621465768) (lf 131953475846196)) (node (lf 10805780625) (lf 53331750395921) (lf 1859795) (lf 10805780625)) (node (lf 7315234853) (lf 136903762026649) (lf 141304224686305) (lf 7315234853)))) (node (node (node (lf 1409359877) (lf 16040468655) (lf 1810525) (lf 3211543)) (node (lf 7674638256168252850312) (lf 101716906541208) (lf 9445746397716005126304) (lf 3211631)) (node (lf 101715094462613) (lf 745549) (lf 1648379043718676558) (lf 126458870415456)) (node (lf 810742502202318980) (lf 14698586323) (lf 1702428837122097210) (lf 810742502202318980))) (node (node (lf 1543577607) (lf 7583703085) (lf 16980353243) (lf 3227943)) (node (lf 46732801122323) (lf 1548349) (lf 56631493189671) (lf 116557896908816)) (node (lf 12684894357) (lf 15906513101) (lf 62129722499121) (lf 12684894357)) (node (lf 26940786663461) (lf 990910679573217428) (lf 141304224653533) (lf 26940786663461))) (node (node (lf 13745036271623) (lf 483379) (lf 1576312102422495310) (lf 3162439)) (node (lf 14295441557) (lf 1564735) (lf 66527500754985) (lf 98967321215016)) (node (lf 999903581619568782) (lf 14966989007) (lf 1007667) (lf 999903581619568782)) (node (lf 483373) (lf 9076798002144061571222) (lf 1153058960070918334) (lf 483373))) (node (node (lf 95117487743109) (lf 846777897163571364) (lf 1827023) (lf 3342685)) (node (lf 10256777027746147745798) (lf 117111747289221) (lf 1639371844329504812) (lf 1835104)) (node (lf 15100813465) (lf 123709085573265) (lf 2040055) (lf 15100813465)) (node (lf 15906250925) (lf 1117012018962530456) (lf 3187075) (lf 15906250925)))) (node (node (node (lf 4630683653) (lf 12819226767) (lf 53332555767885) (lf 3326235)) (node (lf 3422724115) (lf 1531963) (lf 23757373539) (lf 3342703)) (node (lf 7969714099905612644488) (lf 1794253) (lf 132507192058063) (lf 131956831289446)) (node (lf 6912548903) (lf 14698569875) (lf 2056411) (lf 6912548903))) (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 139103322218701) (lf 3195179)) (node (lf 46732801122309) (lf 4094074925) (lf 495453140528185382) (lf 131951059927056)) (node (lf 990895282853200020) (lf 15906611405) (lf 508966138500743216) (lf 990895282853200020)) (node (lf 468400752277372964) (lf 1761367) (lf 1153060609606779068) (lf 468400752277372964))) (node (node (lf 9739988966106397196292) (lf 12550824083) (lf 123710025162959) (lf 3293511)) (node (lf 12147925125) (lf 1564847) (lf 15638257833) (lf 126455112319016)) (node (lf 2214797329) (lf 13893165199) (lf 67076786634802) (lf 2214797329)) (node (lf 1532079) (lf 123709622509781) (lf 17249050873) (lf 1532079))) (node (node (lf 96216999387271) (lf 846777897163456660) (lf 53332689952801) (lf 3293535)) (node (lf 14429659287) (lf 1630279) (lf 16175177901) (lf 2064508)) (node (lf 29139809902597) (lf 132505178579089) (lf 2023639) (lf 29139809902597)) (node (lf 15906218125) (lf 6376104027) (lf 3260675) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 7449485359) (lf 14967087323) (lf 3178761)) (node (lf 13892968591) (lf 4161159190) (lf 123709890961617) (lf 3228003)) (node (lf 18143619768341) (lf 127008023109831) (lf 16980484269) (lf 136353669906516)) (node (lf 99517145063557) (lf 1728595) (lf 1153058410315186360) (lf 99517145063557))) (node (node (lf 13221568645) (lf 3288719401) (lf 12839492374438441861196) (lf 3195173)) (node (lf 12013723795) (lf 8254906427) (lf 129757943185604) (lf 3277179)) (node (lf 1269907) (lf 6241787981) (lf 16040911055) (lf 1269907)) (node (lf 96218610196615) (lf 50583239802900) (lf 68726792364093) (lf 96218610196615))) (node (node (lf 11208351879) (lf 132503030833321) (lf 16980353237) (lf 3211569)) (node (lf 99516071190675) (lf 139100906021045) (lf 9076870068535266394278) (lf 116558433779736)) (node (lf 12819112087) (lf 7449747535) (lf 9445818464107210014896) (lf 12819112087)) (node (lf 101716705222823) (lf 47834259308566) (lf 17249001711) (lf 101716705222823))) (node (node (lf 92919001325703) (lf 32988906012692) (lf 1843423) (lf 3260747)) (node (lf 1677910035) (lf 4161241136) (lf 16175145129) (lf 117659824472116)) (node (lf 1319065) (lf 62128917192783) (lf 2056419) (lf 1319065)) (node (lf 7315267629) (lf 136903762043033) (lf 17248952545) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 16846151899) (lf 3277077)) (node (lf 7674566190327676371080) (lf 136901614280873) (lf 9445746397716005191888) (lf 3244397)) (node (lf 13745371906056) (lf 117661570228358) (lf 1957999) (lf 131955757547606)) (node (lf 12148121765) (lf 6107619411) (lf 2056315) (lf 12148121765))) (node (node (lf 13221798021) (lf 3288703017) (lf 15101305051) (lf 3326245)) (node (lf 1220629) (lf 12550824091) (lf 129757942939812) (lf 92368640737296)) (node (lf 14698373275) (lf 7315628109) (lf 1080995317645164718) (lf 14698373275)) (node (lf 95668787273862) (lf 121510599237829) (lf 68726725247036) (lf 95668787273862))) (node (node (lf 13356032135) (lf 434227) (lf 53332690034775) (lf 3260741)) (node (lf 117110136283283) (lf 16980091061) (lf 1908841) (lf 131951596797976)) (node (lf 855771900466610318) (lf 7449862223) (lf 9445818463007429755056) (lf 855771900466610318)) (node (lf 8560081976655523119240) (lf 118211661586583) (lf 16846282943) (lf 8560081976655523119240))) (node (node (lf 92919001391241) (lf 101716973740181) (lf 14967038159) (lf 3178845)) (node (lf 5838675991) (lf 1613893) (lf 1941613) (lf 138550545711156)) (node (lf 15100813465) (lf 62128917192721) (lf 1859763) (lf 15100813465)) (node (lf 7315365933) (lf 136904298930329) (lf 141303956250849) (lf 7315365933)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 53332555817045) (lf 3277079)) (node (lf 7674638256168252833928) (lf 136351858458792) (lf 9445746397715736690848) (lf 3260783)) (node (lf 101715631349911) (lf 745551) (lf 1648379043718479918) (lf 131956428636256)) (node (lf 1368103) (lf 14295916691) (lf 2072827) (lf 1368103))) (node (node (lf 2617319431) (lf 3288670225) (lf 123709890928845) (lf 3309863)) (node (lf 29138736029701) (lf 4094124085) (lf 495453140528414790) (lf 117657408552976)) (node (lf 14832607393) (lf 14832738501) (lf 508967238281003088) (lf 14832607393)) (node (lf 57727112241189) (lf 972894631594852500) (lf 141304224653501) (lf 57727112241189))) (node (node (lf 22541666164743) (lf 417811) (lf 123710025195735) (lf 3211591)) (node (lf 99516071190661) (lf 516155) (lf 66528037642281) (lf 1376296)) (node (lf 999903581619536014) (lf 16040730831) (lf 811091) (lf 999903581619536014)) (node (lf 163831125229612) (lf 9076770979996205891734) (lf 1153058959534047422) (lf 163831125229612))) (node (node (lf 11611021453) (lf 846777897163571348) (lf 1843297) (lf 3211615)) (node (lf 10268893331) (lf 13758931077) (lf 1639378441399271468) (lf 1884262)) (node (lf 15100813457) (lf 132505178595473) (lf 16712130791) (lf 15100813457)) (node (lf 15906218149) (lf 1117015867454570648) (lf 3195139) (lf 15906218149)))) (node (node (node (lf 4630814725) (lf 16040583343) (lf 68725987057749) (lf 3211553)) (node (lf 5570207763) (lf 4228358203) (lf 1892579) (lf 3252619)) (node (lf 7969822190145161576596) (lf 1794255) (lf 132507192058031) (lf 136354877866086)) (node (lf 56627600613383) (lf 981902380739747986) (lf 2056379) (lf 56627600613383))) (node (node (lf 4765048839) (lf 97318524493969) (lf 15101305037) (lf 3244331)) (node (lf 10182836929063844724740) (lf 8389107765) (lf 128108608413863) (lf 138548129792016)) (node (lf 990895282853200012) (lf 15906480269) (lf 141303419363565) (lf 990895282853200012)) (node (lf 468396903785332744) (lf 52232641470535) (lf 1139548160517701820) (lf 468396903785332744))) (node (node (lf 9740061023700435124228) (lf 102266662445202) (lf 15101321431) (lf 3342663)) (node (lf 14295408773) (lf 4228358193) (lf 136905372803303) (lf 131952670539816)) (node (lf 53328528744465) (lf 16040845519) (lf 2056439) (lf 53328528744465)) (node (lf 12483674284) (lf 136903762043093) (lf 17249050865) (lf 12483674284))) (node (node (lf 113809185431687) (lf 4228276263) (lf 53332622934096) (lf 3318163)) (node (lf 118207768879239) (lf 56630687948871) (lf 139104396091597) (lf 117661971955796)) (node (lf 1315075283132653572) (lf 132506252353681) (lf 16577781975) (lf 1315075283132653572)) (node (lf 8707709976289488437388) (lf 6241869907) (lf 3293443) (lf 8707709976289488437388))))) (node (node (node (node (lf 141838207991812) (lf 4228243495) (lf 14832853203) (lf 3211529)) (node (lf 927837190414786694) (lf 3355754518) (lf 141302345441489) (lf 3309923)) (node (lf 18143619768329) (lf 118211393151111) (lf 15906480301) (lf 138552693194836)) (node (lf 12148088997) (lf 5839167571) (lf 1153058410315055288) (lf 12148088997))) (node (node (lf 11074117765) (lf 26941189333009) (lf 12839492372788973043788) (lf 3227941)) (node (lf 12013756563) (lf 12819341499) (lf 129757943185572) (lf 3309947)) (node (lf 1532059) (lf 7315529805) (lf 16040911023) (lf 1532059)) (node (lf 127005338443943) (lf 46734747664404) (lf 68727664902236) (lf 127005338443943))) (node (node (lf 13355835527) (lf 132503030833297) (lf 16980353229) (lf 3350935)) (node (lf 117108257235091) (lf 16980091067) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 10403111055) (lf 6375989319) (lf 8892402629997261095088) (lf 10403111055)) (node (lf 101716168319113) (lf 51682885550102) (lf 17248936159) (lf 101716168319113))) (node (node (lf 84122371432581) (lf 29140413874196) (lf 14967070935) (lf 3293515)) (node (lf 47830433718291) (lf 4161241120) (lf 16712016041) (lf 123157382692916)) (node (lf 1319057) (lf 53331750412305) (lf 2056403) (lf 1319057)) (node (lf 4094009381) (lf 136904298930389) (lf 141304224751857) (lf 4094009381)))) (node (node (node (lf 9798992004) (lf 12819243183) (lf 14698569883) (lf 3293461)) (node (lf 7674638247921714299016) (lf 136901614280857) (lf 8302034753247350751392) (lf 3309933)) (node (lf 17593863946248) (lf 126457663250566) (lf 62129856897103) (lf 136353804124246)) (node (lf 11611185285) (lf 5839151123) (lf 8389615707) (lf 11611185285))) (node (node (lf 7231862348606289805445) (lf 26941055115281) (lf 139103053766869) (lf 3162407)) (node (lf 29138736029715) (lf 16845856923) (lf 1892455) (lf 98965710602256)) (node (lf 12684845205) (lf 14027432133) (lf 1974385) (lf 12684845205)) (node (lf 126455515504774) (lf 119311307415701) (lf 141304224768221) (lf 126455515504774))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 53332690001999) (lf 3293509)) (node (lf 10268876933) (lf 16980091053) (lf 66528037642343) (lf 136349643374616)) (node (lf 999887088542466190) (lf 6375989263) (lf 1007715) (lf 999887088542466190)) (node (lf 8560118005452542083208) (lf 9076798002144061571270) (lf 1153058960071049438) (lf 8560118005452542083208))) (node (node (lf 756688309476966532) (lf 103916265447589) (lf 14967038159) (lf 3244381)) (node (lf 5838659603) (lf 178125984538628) (lf 68727060930637) (lf 1736788)) (node (lf 15100813457) (lf 12396716465226540220432) (lf 1728691) (lf 15100813457)) (node (lf 11879686309) (lf 1117015867454570708) (lf 1157563659344281824) (lf 11879686309)))) (node (node (node (lf 4630585349) (lf 11745419407) (lf 68725987057755) (lf 3293463)) (node (lf 1204243) (lf 136351858458776) (lf 9445746396616225063072) (lf 3285391)) (node (lf 101715094462601) (lf 181425459019852) (lf 1648378493358686254) (lf 136354475212896)) (node (lf 3154452519) (lf 14698602707) (lf 16980599003) (lf 3154452519))) (node (node (lf 4764803079) (lf 7583703081) (lf 139103322218709) (lf 3326247)) (node (lf 46730922074117) (lf 8389107771) (lf 495453140528414758) (lf 123154966773776)) (node (lf 846764701211852940) (lf 15906480325) (lf 508967238281003056) (lf 846764701211852940)) (node (lf 57727649128485) (lf 990909030104334484) (lf 1153060609606910172) (lf 57727649128485))) (node (node (lf 22541666164741) (lf 12550840499) (lf 15101321435) (lf 3227975)) (node (lf 117108257235077) (lf 516143) (lf 16175145191) (lf 117659019165736)) (node (lf 999903581216882830) (lf 14966972615) (lf 811059) (lf 999903581216882830)) (node (lf 1433773) (lf 9076798002144061472918) (lf 1153056760510791870) (lf 1433773))) (node (node (lf 13758505101) (lf 828761849185206420) (lf 53332690051153) (lf 3244383)) (node (lf 118207768879251) (lf 14295801989) (lf 16980517101) (lf 1966192)) (node (lf 1351717) (lf 132506252353741) (lf 16712130775) (lf 1351717)) (node (lf 12684992653) (lf 1117015867454554264) (lf 3227907) (lf 12684992653)))) (node (node (node (lf 9463472261) (lf 16040452239) (lf 68725987057741) (lf 3244321)) (node (lf 3025491222364862709779) (lf 4094124083) (lf 15906709701) (lf 3187075)) (node (lf 7969822190145161576584) (lf 14631420108) (lf 16175194319) (lf 138553901154406)) (node (lf 6912598055) (lf 1744981) (lf 16846119099) (lf 6912598055))) (node (node (lf 10134560903) (lf 132503030849705) (lf 16980386013) (lf 3260715)) (node (lf 10182981044251920580612) (lf 8389107757) (lf 127008828350631) (lf 92369177608216)) (node (lf 990895282450497676) (lf 1695823) (lf 132507192107185) (lf 990895282450497676)) (node (lf 468400752277372936) (lf 52232641372183) (lf 1153060608667254972) (lf 468400752277372936))) (node (node (lf 9740061028098481635332) (lf 1482805) (lf 15101321431) (lf 3162443)) (node (lf 14295670933) (lf 4228358177) (lf 132506789404841) (lf 138549740404776)) (node (lf 6509830169) (lf 16040714383) (lf 2023651) (lf 6509830169)) (node (lf 1417261) (lf 119311441764505) (lf 17249050849) (lf 1417261))) (node (node (lf 11745239183) (lf 3422871575) (lf 53332622934048) (lf 3342687)) (node (lf 14429642899) (lf 56630151012359) (lf 139104396091565) (lf 123159530176596)) (node (lf 1315079681447600132) (lf 1080987069898670284) (lf 2039929) (lf 1315079681447600132)) (node (lf 1433647) (lf 8255152219) (lf 3318163) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9617e844f0781 0x42a393c4450b79 0xb2413d47298172 0x9ea0c5c0db0316) (w 0xf0a395c0db030a 0x15441d1472d870e 0x2e4132472f8b4e 0xf3a399c24d0e63)) (q (w 0xa1a39ac57b08da 0x1a39bc4b90aae 0x21a39cc05500ae 0x15b4262473b843e) (w 0x3b4085473d8ac6 0xeac0c382788e7f 0x159c2e743ab8ade 0x154c14247418ac2))) (q (q (w 0x1d1622c831e8e87 0x15641e1474788c6 0xac065800e8e93 0xeca3a5c3b10766) (w 0xa123a6c5b70ace 0x16542db474f849a 0x1d4e1c383a48ea3 0x3ec3aac57b07a5)) (q (w 0x31406a800e8eaf 0x49406481368eb3 0x1d7607c800e8eb7 0x15841eb475f81ea) (w 0x176c3a843d187a2 0x1bac27b86ec87af 0x1be41f586ee8ec3 0xfb437947638d86)))) (q (q (q (w 0xeca3b2c6c30df2 0x1484110476781b2 0x1dae35186608ed3 0x7723b6c5950b75) (w 0xfa4377476f85b6 0x1dce2ed85828ee3 0x1bc23bac4cf0a71 0x16e23bbc6f307c6)) (q (w 0x177c3b647798b2a 0x1df60b2811e8ef7 0x3ca3bfc1650299 0x5940a746138c26) (w 0x1e0e12682668f03 0x1e1620984ed0b79 0x185a3c3c4f70b7d 0x65414145ff8bfe))) (q (q (w 0x190433e86668c2f 0x161a3c4c1d5062e 0x96413a478b8aee 0x1e3e066800e8f1b) (w 0x1e4620982b30b75 0x190e0ea86030c85 0x16ea3c9c3910765 0x11c43ab4795859a)) (q (w 0x1e5e0b2811a8eaf 0x1e6606880d30dc5 0xc7a3cdc4450765 0x1e7e218879d8886) (w 0x1e8622384fd0b7d 0x1e523d1c387074d 0x16123d2c4450b2a 0x16123d3c5730bb6))))) (q (q (q (q (w 0x117c1e847a9851a 0x1eb62cb84108f57 0xe9a3d7c433063d 0x19040ea47b18ab2) (w 0x1ece2b985868c83 0x1e523dac4370ef5 0x4a40a747b7887e 0x101419a831e8f73)) (q (w 0x1ef63cf874a8f77 0x3a3c7c0e10f1d 0xba2063c0d7018e 0x13b425347bf846e) (w 0x1f0e0ac82ea8f83 0x1ad4049811702a9 0xeca08bc15902c2 0xf4c06383b50f76))) (q (q (w 0x159c2ec40c78722 0x12923ddc4710eae 0xdfc3e2c32f0666 0x9742d785708f8f) (w 0x31c08980f70766 0xcdc28540c78722 0x16be2cf85708227 0x1ef23e4c2bd0b55)) (q (w 0xb4c14147bd8722 0x1f3612682828f97 0x16542e747cf8d82 0x1f4e34e85f68fa3) (w 0x12923eac0070c7a 0x7d428547d785da 0x7423ecc4a50952 0x7d628581f303ea)))) (q (q (q (w 0x772095c12b027d 0x13b429d413f8596 0x4fe162813e8fb7 0xc5c00387d30cc5) (w 0x1f7627685a88fa7 0x11f23efc01d0379 0xaf42d447e1883e 0x1f960ca82868fc7)) (q (w 0x10423f3c24d04c5 0x10cc20847e98252 0x140c25347eb8252 0xb1c16781dc8fdb) (w 0x1ebe22387ae859f 0x44a300c6030c01 0x74425481f30a82 0x44e1468187094e))) (q (q (w 0x169a2a0c0ad0751 0x16342d346038f82 0x13b42d347c18ae2 0x1fc602681ac8fdf) (w 0xbba3ebc7d70745 0x197c3f9c5f30c92 0x3243c647f5862e 0x1fde2cb85708f1b)) (q (w 0xbaa3fcc3f10b05 0xd5c18647fb846e 0x1ffe1e485828ffb 0x12f402685750ffa) (w 0x200e20e86029003 0x15141a88501063d 0x3b414448058a96 0x6b40e18802900f)))))) (q (q (q (q (q (w 0x175c2c682150b0a 0x1342ba88010b9e 0x200625f84c1097a 0x150e2a581f30a85) (w 0x175a401c3c90b9d 0xf742c147ff8ffe 0x202e0af82e69013 0x2024371880d857a)) (q (w 0xb4c10a81ad051a 0x203e02685850ffe 0x1b94408c2bd05cd 0x8540d6828d02be) (w 0xc341ab85d705a6 0x203e026880f0b0a 0xd5c2eb82d3100d 0xeec0268195061a))) (q (q (w 0x15d425e84c1101e 0x8340e281ac901f 0x20563fe85d69027 0x20063618801101d) (w 0xbaa407c59d03b9 0x3b41e34817857a 0x206e12682869033 0x1cca40ec4f10b51)) (q (w 0x17dc003481f857a 0x5dc30148218bf2 0xaf413282690aa6 0x2e425f84bd083a) (w 0xbb439746038d86 0x208e25384a909da 0xfc2412c12702a1 0x64a413c39f08ea)))) (q (q (q (w 0xcac2d34829805a 0x20b612c800e9057 0x772417c2750e56 0x2e43c14831834e) (w 0x1f563ea81d49067 0x9ec13a81911059 0x20d619b82f8905b 0x44c25384a9004a)) (q (w 0x1640dc4837830e 0x1b5437b86b1046e 0x77410b820d011e 0xce42b8859d0bc2) (w 0x1bc1cc8259065e 0x61c0c6800f05f2 0x1294253802d02ee 0x1f02037c04d032a))) (q (q (w 0x644007839904b2 0x142a047c4ed009a 0xcdc0d681d70bc2 0x1bc41b808f0952) (w 0x992037c5a1009a 0xaf405c808f8aa6 0x93413241b98f92 0x6e23e4c2bd0f83)) (q (w 0x1bc3708839883a 0x1b0c25f84bd0aea 0x1be400841d073e 0xa0a41dc63d03a9) (w 0x15442d3483d8aae 0x198c18b483f874a 0xb2416181dc8cc7 0x20be146882f1083))))) (q (q (q (q (w 0xe8c421c5510b55 0x176c2f08720908b 0x16544018582908f 0x166c23587e89007) (w 0x212e28384a69093 0x16740e1831f03ba 0x8542e781ad0b36 0x160c2c287ff0792)) (q (w 0x176c37d41c3809a 0x213e01682f8909b 0x15d437d884d1005 0x252401c4c1097a) (w 0x8e4174485182ce 0x1be037880290a7 0x1ac2053c0a704b9 0x14142de480386da))) (q (q (w 0x215e28284a690ab 0x1a41bc8370359 0xf122f9c5f30be2 0xfc42c4485981da) (w 0x1b0c17d885890b7 0x21760378711070e 0x17c600387f30be1 0x1fce20e80b90ea5)) (q (w 0x11fa42fc38710b1 0x107423f48618896 0x219617d885e90c7 0x219e2cd846b0bb1) (w 0x11d42ba828d10b5 0x180c372839f097a 0x1b0c037885d10ca 0x444072873890b7)))) (q (q (q (w 0x18f42fc85f70216 0xbac15f82b703aa 0x57c2f0870d046e 0x216c0d686d703fe) (w 0x21744008865009a 0x6b2400c6c300de 0x15443eb482f905e 0x216e2d685ab09da)) (q (w 0x1c434c0e9021d 0x18f42fc85f70e72 0x216c15f82b703aa 0x69c36b815f083a) (w 0x2c405b882f03fe 0x180c3728801015a 0x12fc25e804d10ca 0x17de42e806f0d86))) (q (q (w 0x17e605c815f0e7d 0x17da301c129063d 0x16542e845f78bb6 0x1bc2fb87f88c7b) (w 0x12f423a8575073e 0x17de05a811080df 0x3a39cc3570fa1 0x156414347f98322)) (q (w 0x20be0768801878a 0x1bc242ec2f70951 0x1b0c0ca82fb105e 0xc141ee87bc90cb) (w 0x3a3dec04d10ca 0x1ef43774865805a 0xaf43ee406f80de 0x1f76092813a8f7b))))))) (q (q (q (q (q (q (w 0xbaa435c35b0619 0x1d4048486d8472 0x9942a985aa90df 0x186634f861890e3) (w 0xee2439c2470121 0x494055487585ee 0x21e616c85d890ef 0x22c049807706fd)) (q (w 0x1ce4376487b82e2 0x16141f2828f061a 0x1342ba884d0b06 0x1ce603784c1097a) (w 0x15c2426c0670119 0xfac2c4487d873a 0x20a641484a490ff 0x12a2440c5030fda))) (q (q (w 0x974005819305f2 0x220418f85970ae2 0x220c1cb831e9107 0x75c0ed80c71102) (w 0x16242c18291035a 0x1342ba83e5060a 0x97c03784bf097a 0x176c3e840c78e72)) (q (w 0x31c18683570e73 0x31e260804d0aea 0x1bea440c1290275 0x5940aa40c7818e) (w 0x2216148887e9107 0x15c2443c39107a5 0x16a2157c2af055a 0x15c2444c4f10582)))) (q (q (q (w 0x55405383cb0b86 0x5360ed80fb029a 0x114c18b876b0ce9 0x170e038884c8797) (w 0x1dae20e82bd10b5 0x21e2168c2a905a1 0x85c043484d8b3a 0x1d7c092814e90b7)) (q (w 0xd441ad85c3001e 0x12fc3b5487986ae 0x21e23b5c0c7097a 0x21e6026830d02d6) (w 0x1074358836d0905 0x223611a82ea9117 0x2002447c41d0905 0x21aa448c88301c6))) (q (q (w 0xb4c448486b809a 0x21ac17d81950f9a 0x45c175486b80de 0x85c10a830d06a2) (w 0x204c36b81ad046e 0x1bf4386887f0522 0x12f4026857510d6 0xaf43b585e100de)) (q (w 0x45e02687fd018e 0xa440d682150f75 0x45c02683e50b12 0x1bc26084bd0aea) (w 0x1b5e1478588822f 0x85c10a81650299 0x16240268291035a 0x12f42ba83e50dae))))) (q (q (q (q (w 0x120a0a6c06f097e 0x85e20e836d02c2 0x1bc36bc28f0dc1 0x85c357476b822e) (w 0x1bac43f86e310f2 0x1bc3b580c70bc2 0x45c0a68575097a 0x85e2b485d8822f)) (q (w 0x1abe3ac87f904ed 0x2c17c85e10fb1 0x12fc10a82170d5e 0xc3418c835710fe) (w 0x1dac08b806f029a 0x13425e84c10b42 0x45c41b80c70aea 0x1342ba876b10fe))) (q (q (w 0x168403784bf097a 0xa442c2400b818e 0x1342ba80c7835a 0x1be005806f097a) (w 0x205208bc3eb0b05 0x85e10a814d8ffe 0x1342ba800b00de 0x31a005c4c1097a)) (q (w 0x1be026814d042a 0x31e02682170359 0x124a0a6c8070f9d 0x1b9210bc41302b2) (w 0x175c169814d0f9a 0x1340ca830d06ae 0x15d425e80c70f52 0xc140e140c78982)))) (q (q (q (w 0x12fc25e8575018e 0x12f4260806f0982 0xd6c301406f8aea 0x31e3a3815502a2) (w 0x123a0a6c337094d 0x2c37941c386a2 0xed2037c06f0bc6 0xccc2a244bd8722)) (q (w 0xf742c444bf8a96 0xf142aa84b48d5f 0x1b961f0878a8dc7 0x24a042c08502a5) (w 0xf9c2c3475980fe 0x13742f685848ed7 0x1274263478b8aea 0x5023ddc57509b2))) (q (q (w 0x149c0ee47cf80ea 0x1ff622d83ce8ff3 0x1ffe1cb8455079d 0x1612403c0590d61) (w 0x11942e9481589b2 0x20562ba8814906f 0x12ea435c5550971 0xdc424a48798336)) (q (w 0x115421684909123 0x47c010811c9127 0x15d426c8588912b 0xf1244cc3ed112f) (w 0x49c158486b90d6 0x221e1ed88868563 0x1bd244dc1270275 0x13b4255489d89a6)))))) (q (q (q (q (q (w 0x228627b85b8913f 0xed2451c043098d 0x15942e848a581b2 0x22a62b68272914f) (w 0x2292455c56d04ed 0x180400348a58722 0x22b622e87548c03 0xeca457c4e30b09)) (q (w 0xd8c29d48b1886e 0x127426148b389da 0x22de24f85b6916b 0x175c2e98521101d) (w 0x22ee2cd831e9173 0x13bc3fa48bd8b9e 0x230626a86f6917f 0x1464426876f1171))) (q (q (w 0x159425548c38af2 0x77416c85d2918b 0x15742eb48c7901e 0xd7c39d45d58baa) (w 0x1cee022885a8baf 0x29a404c5771011 0x15dc35740a7855a 0x1abe1ef88a4855b)) (q (w 0x31a2e1c1710b85 0x17f400340c782d2 0x17d62fa80068bfb 0x752003c5fb000d) (w 0x18ec0ea45fb8c72 0x75631f81d48c73 0xc5a31dc65f062d 0x199418b463f8cc2)))) (q (q (q (w 0x198633383168cbf 0x126a18bc669062d 0x1a2424d46658d0a 0x19a6341849a8ccf) (w 0x126a341c6870935 0x1a942c9449b8d02 0x1a1635485928d03 0x164a343c6a10b25)) (q (w 0x1a7c31745938d4e 0x194e34f86528c5f 0x18ea2fdc69f0bf5 0x1a7c24d463b8d3e) (w 0x189635186248937 0x18e22fac6a30be9 0x1a8c31f46398d46 0x19a635186688c7f))) (q (q (w 0x182a343c6a30d0d 0x1a74313460b8d3a 0x18ce34e86328c4f 0x195a325c69d0c95) (w 0x1a7433246578d3a 0x18a634b86288ccb 0x1932344c6970d29 0x1a5c32c464d8d2e)) (q (w 0x1e34b80068cb3 0x197a0eac69703a9 0x19f4307465f8d2e 0x188633e86208c1f) (w 0x196a327c67d0c9d 0x19f4335465b8cfa 0x19ee33e867a8cd7 0x19822fec67d0bf9))))) (q (q (q (q (w 0x191c31646618cfa 0x186e323861a8c5b 0x184231bc6470c6d 0x139c08946118c8e) (w 0x15ac44f85ac8227 0x191e1dc83b50826 0x19f6128824f0fa9 0x151234ac1f90b75)) (q (w 0xe5400746978a32 0x1f4a34fc7670d3b 0x992350c38b0712 0x16542e946a38f62) (w 0x13b428685368d4b 0x1aa607288208d4f 0xc5a3d8c19b096d 0x3a42dc36506d2))) (q (q (w 0x1e1429d48a58192 0x95c15847858906 0x43c14081be8563 0x232e12987d49193) (w 0x165c23483970fd5 0xe6407f80aa8fd7 0x2ae064812504b2 0x2336330868f09e9)) (q (w 0x394467c2550509 0x234e20a83a291a3 0x15ec46ac4710d49 0x23662bd86a491af) (w 0x16ea46dc467063d 0x1c30648dd8b32 0x23860cd84b891bf 0x238e22280df0765)))) (q (q (q (w 0x236a472c33b0b75 0x66414348e788de 0x23ae1b4848291d3 0x156a354c0e90d51) (w 0x16442d548ed84a6 0x23c62bd85d891df 0x23ce07f8101001d 0x236247ac5dd0fa1)) (q (w 0x155c25c48f78bba 0x80c100828891f3 0x23f60f185ac91f7 0x302477c2b711dd) (w 0x2dc08840c191be 0x14642a548df80ae 0x24061c883b691ff 0x23562bd85dd11a9))) (q (q (w 0x6f2434c05510d1 0x79447e49038032 0x176428c85ee91fb 0x37c1db49058ba6) (w 0x13fc3bc49078722 0xdd404849098596 0x17743b6490b8102 0xc8c193872e921b)) (q (w 0x243e15f87d48e5f 0x1902488c58f0b55 0x1762489c225045a 0xe441ec49158aca) (w 0x24661c483a2922f 0xc7a48dc5990b79 0x1c4048491d8b2e 0x24862cc85b8923f)))))))) (q (q (q (q (q (q (q (w 0x23643e8821d118d 0x159426249099212 0x13742f085190b9e 0x173c2b284c29247) (w 0x248c28c800b124b 0x22e2491c5e109ba 0xb24420892785b6 0x114e1fd84529253)) (q (w 0xeca469c38911a5 0x1de2495c39107ba 0xdac241492d8bb6 0x24be2b4827686d7) (w 0x24c607182fb07b1 0x6b2499c2bf05d5 0x24d626384c30432 0x1f4449bc21d0a59))) (q (q (w 0x2394496493991b2 0x24b61cc800e91cb 0x1d4249dc0770281 0x174249ec4fd0882) (w 0x160a49fc52105b6 0x7724a0c5730bc2 0x1a3a4a1c245047e 0x13cc4a2c2ef0c9e)) (q (w 0x25260d781cc928f 0x252e16b819f0505 0x17f435481a1050d 0xbaa4a6c6411076) (w 0x119c1e742318462 0x130c03784c4929f 0xd64187406f8ae6 0x15dc1f2858692a3)))) (q (q (q (w 0x53c10d808692a7 0x178c3d9408782a2 0x255621b83b88f67 0x12b24abc043061d) (w 0x104451495989da 0x1ece1f687b28083 0x482451c5050b71 0xd5c187495b80ce)) (q (w 0x15dc1cc83d507a6 0x5ac07c811e92bb 0xfc090495f80c2 0x3ec08e4961823a) (w 0x259603a809492c7 0x259e27d818d094d 0xeda4b4c5750b09 0x15a42b785bd0946))) (q (q (w 0x2c262496b84ea 0x1274253400b8986 0x22be2f088ae92db 0x25be06780670231) (w 0x25c626c849d0949 0x16b44b9c2ed09da 0x12740054975908a 0x1a924bbc57509b2)) (q (w 0xf6c3c949798ae6 0x25f621b85be92f7 0x11fa452c0db1149 0xbaa4bfc417089a) (w 0x232a4c0c2bf11fa 0xa2414288d1033e 0xfec20083a49197 0x260e24e85708803))))) (q (q (q (q (w 0x26161d8802b0765 0x9ec13a825910c9 0x261e0af810a90cb 0x17524c4c24d0ab5) (w 0x87c0aa498b8a42 0xfa43b3498d8baa 0x1a060ea86808ecf 0x263e27b85dd0b6d)) (q (w 0x17ac1bec37d0925 0xa2c0c3827a9323 0x15e428c85ce9327 0xa8615088ec932b) (w 0x1d5e1c883df0ead 0x16da0e1c45b0385 0x265e2ca88ed89ee 0x266628f84610ba9))) (q (q (w 0x17524cdc57d07a9 0x11cc2ea499d88ca 0x189c0be499f8a3e 0x268e21f877a9343) (w 0x140c2de49a5859a 0x26a62ca893e934f 0xf524d5c3730929 0xf4a4d6c3d306ae)) (q (w 0x4624d7c57707ba 0x25e24d8c16b00da 0x15d42c149798bb6 0x26d61f388b09367) (w 0x26de1d983350769 0x26ba4dcc3050e69 0x8d417449bb88da 0x15d426e8582937b)))) (q (q (q (w 0x270626c89b2937f 0xee24e1c4d90b05 0x15cc2c149c5886a 0x12c1e949c78bc6) (w 0xc1c1e849c9879e 0xe441ee89c89397 0x4041ec49cd8aee 0xf842f68582939f)) (q (w 0x13dc25349d18aee 0x270e2f189c293a7 0x141c0c949d58aea 0x27660b4849093af) (w 0x276e2b0849f0b05 0x26d64da874d12aa 0x174a4eec0f902a9 0x15cc49bc5cf126e))) (q (q (w 0x5dc056864693bf 0x992323c26304ca 0xc1c1ec49e1815a 0x278e069879a860f) (w 0x1dea4f2c39107be 0x159c4e449e7859a 0x119424949e98aba 0x27b61ca83b293d7)) (q (w 0x1522490c4f71241 0x3f44e549ef841e 0x27c60fd850a9397 0x10424f9c49d0951) (w 0x16da4fac4570b36 0xcbc19983b10ace 0x207615f881c93ef 0x142a4fcc1690929)))))) (q (q (q (q (q (w 0x10b420849fb83f2 0x27f61cb89c88823 0x16224ffc5751305 0x8dc29c4a0189c2) (w 0x281615e82629407 0xbe42da802b04f5 0xab425484a70fda 0xa12503c28d030e)) (q (w 0x1dc04a4a0981c6 0xb34450437b86f6 0xd542a24a0b8b2a 0x17744d44a0d8a9a) (w 0x177448449a98af6 0x148e29185449213 0xf3a507c51f0a95 0x10741d14a11861e))) (q (q (w 0x3641ef87929427 0xe5c23483d28f27 0x285e1cb83d2942b 0x263a3edc7db0b79) (w 0x176c2c3498f8b2a 0x286621b83b08b0f 0x10dc50dc5df0ea1 0x287e06c8276943b)) (q (w 0x28860c380c504ed 0x1cfa1d7c3af0951 0xb641584a238172 0xac60ee880f1082) (w 0x24b2123c2470482 0x15f41e883d30616 0xb5404c87d4925b 0x2896141894b050e)))) (q (q (q (w 0x289e0c3825704e5 0x130a514c3870789 0x15e42644a2b8af2 0x28b61f385828993) (w 0x246a517c0ed0e59 0x180248dc1dd059e 0x2112518c0b30176 0x177c41b4a33883a)) (q (w 0xa1241bc5670ac2 0x7723a4c0ed0e92 0x16dc0fc8a35854e 0x7c0e44a378b76) (w 0x19f4132401f804e 0x15ec1cb894e804f 0x19f607c87968393 0x12aa3cbc3ef0239))) (q (q (w 0x23a40be494f8a0e 0x20ec2fe862701e2 0x100c3424a398c82 0x156c132872d1462) (w 0x16b251dc3870966 0x19042108a3d83d6 0x2cc51885fd062e 0x28ec13282630176)) (q (w 0x12cc2ad8403068e 0x28ee39683871452 0x28ec15d82bd0d01 0xe1c259855b0806) (w 0x14b2340c72d1452 0x98a10fc21f06be 0xf12296c2c1147a 0x28ee0788287007a))))) (q (q (q (q (w 0x44251fc58f0ab5 0x15bc13b4a4180b2 0x29160c688569487 0x18f2523c2d311ad) (w 0x16f2524c5190af2 0xbac20984ed0566 0xdb40b084830a76 0xf9444b4a4b8472)) (q (w 0x270a527c28f149b 0x16224e1c3e10aee 0x17842c24a5189ce 0x29562b383d894a7) (w 0x178c2c24a578bb2 0x158c50f4a598ae6 0x15cc5294a1f90fe 0x296e0b2811894a7))) (q (q (w 0x16a252ec41d0ea5 0x13e417c4a5f89e6 0x298e1ac830c94c3 0x14640374a65898a) (w 0x29a62f588ec94cf 0x2282535c41b11d5 0x11142dd4a6d8bba 0x29c62b383b694df)) (q (w 0x1d62537c59514dd 0x125a539c06d047a 0xc942134a7586a6 0x178426e858494ef) (w 0x137626e8a668b0b 0x213a533c4470b6d 0x16fc25384a5088e 0x27c253cc8a10aca)))) (q (q (q (w 0xe444d7433d867a 0x27c62ee8a48935f 0x16122c3c5730b0d 0x15e449145858af2) (w 0x2e2ba800a9247 0x27da4ddc3911375 0x177450549f78662 0x28861458a209417)) (q (w 0x257250fc28f143d 0x1654472495d801a 0x24e62bd893891cb 0x281a524c2331265) (w 0x15e44824a0789ce 0xe0c18c8380920b 0xe0e2b988ae8703 0x2392457c2591441))) (q (q (w 0x108439748e58bb6 0x24262bd89088e5f 0x4f619a83390279 0x288620a841b062d) (w 0x1f4253dc89d0da9 0x17941be4a7d8bbe 0x165c219879486fb 0x179c27b8a7894ff)) (q (w 0x1a3e335868e8bcf 0xf12427c335109d 0x124253cc38f01ce 0xa7c1414a8187e6) (w 0x20f425b429f853a 0x2a0e1028203107b 0xf0a542c0ed0219 0x19d42284a8781ce))))))) (q (q (q (q (q (q (w 0x10641d1463f8c7e 0x2a2630085f1062e 0x2a2e0778255050d 0x20ae210882b0745) (w 0xe8c2d5801b121d 0x82428b490f874a 0x17cc30480bc8413 0x2a3e1458796951b)) (q (w 0x5fa548c1e102fd 0x3544ad4a938c46 0x132629384c881ab 0x17162e285c10ae1) (w 0x3a4adc5270bb1 0x1fe42654a9581ea 0xdb437b47f98af2 0x29d653a8490952f))) (q (q (w 0x3b407780f11519 0x2a6e21f85bc9533 0x2a762bd845d07b1 0x2a7e1bb843d0925) (w 0x16aa550c3db1431 0x56c1184aa3857e 0x21616d80848463 0x4ec10d81f71469)) (q (w 0x7de0a887810272 0xa14141803901e5 0xfc02183d08437 0x1e0632e8302807f) (w 0xc7a398c24f0e61 0x11fa51ac37906e6 0x1532552c481064a 0x1c3a553c22306c6)))) (q (q (q (w 0x1b1a387c6cf07be 0x1c3e38783dd07d6 0x2aa637e83e50d89 0x18d62fe86350345) (w 0x29dc555c65f0ce1 0x15fc3878aa8955b 0x2abe2f986049553 0x17f4315405d80ba)) (q (w 0x15cc39c4ab182fa 0xbac16a89129567 0x155c25b4ab585ce 0x13942a24ab7850e) (w 0x227e2b6889e9573 0x7e60fd81f90281 0x7ee07e803f0235 0x108e31d866d0845))) (q (q (w 0x2aee496830f07a1 0x98c13280191561 0x6a418584c69563 0x2645464abd8afa) (w 0x113c2268662957f 0xcec199848e9583 0x93407682849587 0x2b1e021830c958b)) (q (w 0xc0a564c4d70989 0x273a565c6630cae 0x66c14149cf8616 0xbe42564acd849a) (w 0x2b4605c810c959f 0x206a569c4f10f11 0x2b5e0768ad58336 0x174256cc19b037d))))) (q (q (q (q (w 0x18043c04adb8af2 0x2b7601582f88f03 0x2b7e143855910b1 0x156a414c829094d) (w 0x2742ad4ae18cca 0x2b9607783c295c7 0x12e02580471105 0x11602480451105)) (q (w 0x2612550c3911541 0x1e22573c4370722 0xaf41724ae985ae 0x2bb60af82e895d7) (w 0x16a309c5f50c25 0x3c4435405b955e 0x189c41d486b8602 0x163c20c85a6955f))) (q (q (w 0x66c47c828295df 0x2bc60cd828891f3 0x255e1ea89570235 0x98a579c6430d35) (w 0x14443c44af582ee 0x2be615e87e695ef 0x24b257dc0b90d45 0x2bf60b680fb112a)) (q (w 0xc3a57fc15f05d5 0x8dc1724b01808e 0x2c16057894c9607 0x93c1314b07816a) (w 0x117c1ed848e9613 0x106448c4b0b8872 0x2c3e2fd868a961b 0x2082211c3250845)))) (q (q (q (w 0x169a588c83b0332 0x216a589c58f07f6 0x2c5623f8481082e 0x39e07380eb0c01) (w 0xafc58bc23305c9 0x197c33884249633 0xdc01a8ade8cbf 0xfd43cd4adf81da)) (q (w 0xa8e15181228f37 0x14ea58dc6390c61 0x2c6c0d14b1d864a 0x3c400a88209637) (w 0x2c7e54581bb037e 0x2a3a590c3871055 0x153c25b4b2381a2 0x2c9e0cd8a8a964b))) (q (q (w 0x20ea1b5c41f06d5 0xfbc08f4b2985aa 0x2cb64d0883a9657 0x98a597c1a110d5) (w 0xb94598c7cd0366 0x1c30a4b33849a 0x10742d540078436 0x18560b089bc8437)) (q (w 0x1e0a4dec0bb1041 0xf40df4b3582ee 0x2ce61818037166f 0x2cee1a683430a71) (w 0x2afa59ec15b10a5 0x1cb41e08b3f8076 0x740e04b41870e 0x2d162ef86a49687)))))) (q (q (q (q (q (w 0xf125a3c5f10745 0x39c3008b498602 0x2d361fd89189697 0x2d3e328831705de) (w 0xc040df80331451 0xffc2ad419d833a 0xc5618a842487ff 0x2cda5a8c46506f9)) (q (w 0x39c30083c500aa 0x244620c8910966f 0x11fc1a084150cc5 0xe1c24083c1154a) (w 0x2d5621e814096a7 0x28825abc2d71195 0x11e4227810b01ce 0x6f25acc387074a))) (q (q (w 0x1541e28b5b807a 0x19b42124b5d81d6 0x1a2c2c88a5e96bf 0x2d7c20c863b0f12) (w 0x15c3fa463b8c76 0x3b41e2810d068e 0xe941d384010652 0x2d7252fca2f070e)) (q (w 0x18b459b86011522 0x2d76259855a966f 0x19fc1e2834708a1 0x2dc05880ed166e) (w 0xfec1c3825f14be 0x2c459b8a21145e 0xd1c12f8a5f016e 0x28bc1c380ed078a)))) (q (q (q (w 0x2d862c9855a96bf 0xd1c2288313169d 0x2cdc33f8a2f078a 0x2dc0588b6381da) (w 0x2d961c3825f14be 0x57c241832305dd 0x2c459b865116ca 0xe8c12f8a5f016e)) (q (w 0x6fa52fc38716be 0x17c25afc1bd1522 0x5c3fa4b65802e 0x2d9e1e2810d068e) (w 0x2d6423c80170221 0x2d661c383a7074a 0x28bc20080ed16cd 0xe1c1d283a70652))) (q (q (w 0x297e52f86d496cf 0x2d8a5b4c1691501 0xe1c5b380b10172 0x2dae52f86e096c7) (w 0x7045b582e304d1 0x15c46f83a7003a 0x2d8e1c38b63016e 0xc8c5b5c15f0905)) (q (w 0x2cdc18b8a210746 0xe1c5ac80b70162 0x2d8c517844d089e 0xe9423c8a22966f) (w 0x2d8c5178b370172 0x2e45b34b37870e 0x297c59b86d316c7 0x1b244d286d094bf))))) (q (q (q (q (w 0xb6c31e4b6d8d82 0x2a025b7c5790a4e 0x2a7c45e4b718bca 0x5cc2bc851908ca) (w 0x17c245ec5e50dea 0xca401d8b7381de 0x1bac2ef899696eb 0x1bda4cbc6e70dda)) (q (w 0x165411b85df11da 0x740e086f30df6 0x104c3968b75002e 0x18ea5bac3870782) (w 0x18ee20c8789056e 0x2d940cd87df0be1 0x1bcc45e86f68fbf 0xcfc1a083491406))) (q (q (w 0x106407787df1596 0xe941d3832916ea 0x1cb41c383c10076 0x2d0a45eca5f0d86) (w 0x263c37d4b43802e 0xd245018b658dee 0x3bc3ef8acb0682 0x105401d83290826)) (q (w 0x1cb41c383c1083a 0xe1c1d283a7117a 0x22f600989028fbf 0x240e00980190381) (w 0x1c52565c5df0f6d 0x2dd6166877b121a 0x1aac366817516a1 0x2d443584b778d92)))) (q (q (q (w 0x1bcc5a8c1730dee 0x240c11a823716ee 0x1e525bbc4131682 0x2de62ca86cd0bba) (w 0x2cfa113c2271075 0x1cb41d183c10036 0x1f7c52f8b3f870e 0x5e415d826896f7)) (q (w 0x2dfe28284aa96fb 0x28aa027c079009d 0x2e0626b8519093a 0x1094338864d05dd) (w 0xbf424d44258652 0x156c17787f50c92 0x126e19484250b46 0x193621084190cc5))) (q (q (w 0x6f2113c22f044d 0x20ec113820100b6 0xae458442279042 0xc561888314845f) (w 0x198e0dd81971075 0xe941d383290be1 0x2c260cd8a248ce3 0x2d1e1888315168d)) (q (w 0x2e0e05d817b0f05 0x2e165c183870ce1 0xaec15a89130cc5 0x2d1a331c24d04c6) (w 0x2c225a3c6010ce6 0x2d1c3c0824d02f2 0xa7c1134b87870e 0x2e1c0dd826303c6))))))))) (q (q (q (q (q (q (q (q (w 0x9345a387810336 0xb5c41d4227870e 0x8d42ad82e5054a 0x2ad458481630d06) (w 0x93433182bd02f2 0x17f41c3861f8c3e 0x2e0c5c282271042 0x89e07880ef14be)) (q (w 0xf041138b410fbd 0x2e1e3968a5f070e 0x2dda5c4c5530b4d 0x2e1c00d83a314be) (w 0x1cb41e082270fbe 0x3bc5c24227870e 0xe1c1e0872d0076 0xa041724b778742))) (q (q (w 0x16c33181bf04c2 0x17f44108b5302c2 0xf0401d80990176 0x2cc25c2c72d070e) (w 0x2d4c12782b505c2 0x2ec2fe88211226 0xe1c1e0803b0132 0x2ddc1d3872d170a)) (q (w 0xc8c23e4b31870e 0xe8c04c80bb0be2 0xf0401d8b31074a 0x297c113872d070e) (w 0x2dde4c786f69663 0x640e0823716c9 0x104c52f8b410026 0x2cc43ef8227083a)))) (q (q (q (w 0x89c5988b7a844f 0x177c2ee8714844f 0x2cc601b8b5a8fbf 0xf1401c80330379) (w 0x11dc32f4b319662 0x2df419488cd0a76 0x2cec1d283a70802 0xcac29d4b41846e)) (q (w 0x197c1968b1c96b7 0xc5a58ecb3b07f6 0x23325adc85b16b6 0xbac23d853b0656) (w 0x28c4598817904c2 0x2d0411b8b3b16b6 0x2cc25b2c44d070e 0x11e451882eb04c2))) (q (q (w 0x2cec5b283a31442 0x2d061c38b41046e 0x1fd25b2c0ef013d 0xca42128b7b889e) (w 0x2e0c1d283a70802 0x2d1c2284425870e 0x199c2ad84030cfe 0x28c433181791612)) (q (w 0x109405988210bfa 0x2e0c1c3824d1476 0x156c1528684968f 0x9343e684bb0cce) (w 0x12ee5a38226854b 0xa9414081b305c9 0x2c241818513078a 0x2d04331817904c2))))) (q (q (q (q (w 0x113434d865d0bfa 0x2cc4108a31089e 0x93451d8b83084a 0xa9611384bb070e) (w 0xcac18b8b3b09e5 0x244c488852d0b5a 0x109634882bd11de 0x2b2225dc4030ab5)) (q (w 0x144e2bc849d0a32 0x16a427986650d19 0x2dcc1e2465d8ab6 0x99420e84210936) (w 0x2e0c1d283a70802 0x126e1c3824d1476 0x20842fe841d0c3d 0x93451d849b0166))) (q (q (w 0xe8a30fcb83070e 0x28c42fe861f084a 0x89c52f849b0166 0x93451d8b83054a) (w 0x2a0436442a5870e 0x126e11b8b1c884b 0x2d7c177864f0c55 0xd1c1e280330072)) (q (w 0x43fa861f8002 0x198e2b284a48c9f 0x8dc24988b30b6d 0x1b9c4cb85950bbe) (w 0x104c225816d0d1b 0x1b041c383a50dce 0x15e42938a7c8d37 0x23b438d813f1167)))) (q (q (q (w 0x1c524cbc5950b76 0x16543ef899711da 0x2b2626b84a4932f 0x21e44cb82371675) (w 0x18fc2258347069a 0x233e07788ce932f 0x180400e80170379 0x265c34d4b099516)) (q (w 0xe9c19484130802 0x1a6e37d8387074a 0x2d7a4cbc01b0f01 0x2d1e0cc8b41806e) (w 0x3c40cc8b410789 0x1a32312c6250bea 0x112c360816d087e 0x14140c9468d8dce))) (q (q (w 0x297c34682269683 0x8dc29d468d854a 0x2dce0cd830296bf 0x19245a38b090ca6) (w 0xc4c5a782ef0c5a 0x1f2c2ea46538036 0x21e425c850d0aae 0x2a641e24b478336)) (q (w 0x89c1c38653169f 0xf12329c01b054a 0x140778a8b16e6 0x19d433c86250cb2) (w 0x89c1c3865308a2 0x17c2329c01b054a 0xd1c30f83c50132 0xe1c00d86530622)))))) (q (q (q (q (q (w 0x297c11382a50d36 0x104c24d8b748c3f 0x89c30f83870746 0x654289449b8d1a) (w 0x126e24d86fa8c3f 0x126a329c49d1591 0x2a3224dc1b10b42 0x22f405e4659917a)) (q (w 0x6c54646759516 0x120c1708b388d1b 0x193c1e282890646 0x195434680f10332) (w 0x2cdc15283870c4a 0x6c4113844d089e 0x189600d83a10936 0x19a633486870ab5))) (q (q (w 0xb5433486550605 0x3bc04d88cf078a 0x16841c38625000a 0x89c24d844d089e) (w 0x9f42ad46258362 0xa84489859305d2 0x1a0c55a867504fb 0x106c51086610c22)) (q (w 0xe1c31283a308f2 0x11342278b37054a 0x6c411385a10936 0x2ad413e8b088c4b) (w 0x2884330864f0d06 0xe941d384790836 0x168415283870c4a 0x6c4113844d089e)))) (q (q (q (w 0x2c2418b427d8936 0x19641d283a70836 0x9f40cd8a8b10d6 0xe1c24d844f089a) (w 0x6c459b82a5044e 0x1834314817e84fb 0x5fe0f5817e8937 0x1fd2312c5130d95)) (q (w 0x18a454846558036 0x2a343068b31033a 0x2cdc1528387017a 0x1a320cecb270362) (w 0x183646782890332 0x16b2314c44d16f5 0xc8c195848305be 0x6c54c860d0c52))) (q (q (w 0x89c1c3841d1426 0x18360d88b37054a 0x14598849b0179 0xf141a3863e8937) (w 0x199425d84508c53 0x65c0ea883b0cf2 0x126c546809b1516 0x75654c83c5068e)) (q (w 0x24442d6832b0c7d 0x23bc30681d5057e 0x2a641e28347033a 0x2cdc15283a30036) (w 0x6760d88227070e 0xa941c38a990c51 0x6c411383fb0c1a 0x20ea0eac19d0842))))) (q (q (q (q (w 0x126e15b85a315c2 0x16440b186211225 0xa0424d865d05ce 0xd1c1e2827f84fe) (w 0x8d411b819b0c76 0x240c45e8225045a 0xe1c0ce842103aa 0x18340d88b37044e)) (q (w 0x58e0b182ea833b 0xafc0eac2d70c81 0x126e4898ab505d2 0x3bc152864f0ce1) (w 0xe9c31f8347078a 0xe942108a5d0802 0xe1c0d88227033a 0x8b411a827e854b))) (q (q (w 0x5c0e081bd044a 0x21e450182a5003a 0xd1c1a1834d078a 0x297420083a70c7e) (w 0x6741c383a50842 0x6760d88b37044e 0xe1c1d286550745 0x1bea0dec44d089e)) (q (w 0x6fa0cec19d04fa 0x9f601c82278066 0x9fe36685e50849 0xa960ce8a5f0d7d) (w 0x28c4212c24d1475 0x168e53587f48977 0xacc13b889f0b59 0x60c27d84a68c1b)))) (q (q (q (w 0x14b4558462189ca 0x2ac40f08b5a8c53 0x93421282631462 0x18ee059819d070e) (w 0x13940c184fb0959 0x61c306827a8c9f 0xc4418984508c1b 0x197616d898a8cb3)) (q (w 0x1de2150c4b10541 0xe1c25d44b18a0a 0x43c56f88208977 0x12ec36080b10d52) (w 0x208407888fa8ccb 0x19a616b88cf05d2 0xc5a33ac9810c81 0xc8c23d8ac10cca))) (q (q (w 0x199600d844d089e 0x1094059824d0c51 0x1b443608629857a 0x1d4c0ce866516d6) (w 0x19d2332c3870746 0x2bd4256467591de 0x16b42d584ed0aa6 0x1a1e33486748d07)) (q (w 0x1956226844f0ca9 0x268234dc071005d 0x154c56082630a5a 0xaf42d685ab0656) (w 0x1bb2435c6df0da6 0x6c25d86690cea 0x19843a983870746 0xc8c23d8ac1062e))))))) (q (q (q (q (q (q (w 0xe1c1d1844d089e 0xe1c32a83a28cd3 0x227e15e85ac8ceb 0x2c842d682df0e85) (w 0x6c3768a991227 0x262e1c383a30656 0x26864c5889f0df5 0x16b416f8a990e85)) (q (w 0xc8c1958b210906 0xa2c3a1c6df0caa 0xe1c1d1801b04be 0xcac4d084829427) (w 0x6743a149a18646 0x1d4c1c383a30036 0x180401b83c48e87 0x57c05880e7021e))) (q (q (w 0x183436840e7870e 0x19d4176832316d6 0x1d4c1c383a3015a 0x244a306c25f0e86) (w 0x244e1c383a30656 0x56454780e30df6 0xe7c0de83230906 0x2b423a857f0776)) (q (w 0x1d0c1c383a30ea6 0x98a306c60d04be 0xb5434047438aa6 0x1d3c143899705ae) (w 0x26c40718681878a 0x1094126889f0d7a 0x19d4195898b0166 0x1994334848302c2)))) (q (q (q (w 0x183443580ad089e 0xe1c1d187530036 0x2a64489460d833a 0xc8c5b584830da2) (w 0x67412f8a130cea 0x1d4c1c383a30036 0x2cc1c386808ccb 0xb8c31d4669849a)) (q (w 0x6f231dc4bb16b6 0xe1c1d186651342 0xc5a0dec60d0ea6 0x6c5b580e70646) (w 0x18363a983870746 0x1e02332c347169d 0x23bc56f890f16ae 0x19d61c383c51546))) (q (q (w 0xa22340c19d0da9 0x182401e85fb05ae 0x199a435c0bd151a 0x156c16b84b30c86) (w 0x156e04d88cf1516 0x2a8c54c83c510d6 0x1a1a487c63f0806 0x114448986770cf6)) (q (w 0xc4c188801b1532 0x199233bc3870746 0x1d4c1c383a30036 0xf446587808ccb) (w 0x19d408782df0512 0xf142ad886b0ceb 0x100c4888aa31532 0x97c0de86650c7e))))) (q (q (q (q (w 0x1d4c1c383a30036 0x2a8c33a455b91de 0x100e31f84031222 0x19d60818665121d) (w 0x97c0de86770ab5 0x136c4f9455b8ea6 0x156e2ad86fa8d0f 0x18a61c386290749)) (q (w 0x2c442c80ed0805 0xe8c00d86c10cca 0x18a433a8387074a 0xe8c00d81bd033a) (w 0x156c4778387074a 0xcac44f86768807 0xe8c1d281bd0806 0x78417241bd870e))) (q (q (w 0x68a201c2631562 0xa1414382d70966 0xaec32043bf877e 0x6f437d455b856a) (w 0x1b2405c86e6837b 0x19d621d831e8ccb 0x1836227844d0c19 0xcac14282e10a75)) (q (w 0xb3413c86550496 0x97c2d1847b1532 0x2b41528187037a 0xe1c1d183a50036) (w 0x12b233bc44d089e 0xc7a435c4e509ee 0x19dc5b648cb8a06 0xe8c176886b0d9a)))) (q (q (q (w 0x6f42d08387030e 0x1bca152c2a504be 0x18340de85951596 0xb545b042a5854a) (w 0x26c46783c5077e 0x26e05e8a99000a 0x233c144803d0d19 0x1954195853b05c2)) (q (w 0xf1436e85a308f6 0x97c0de8a991416 0x113422782a50206 0x1d4c1c383a30036) (w 0xb344c943bf833a 0x1d4c05683bf0b47 0x1a921dfc2a5037a 0x9dc09f856305b6))) (q (q (w 0x55232ac1871326 0x15e416c85d5043e 0x263233bc8c703ba 0x269436c468d85b6) (w 0x16d4255490f833a 0x61c4c986551156 0x2b4225890f0516 0xefc1d283a305da)) (q (w 0xa9615281bd070e 0x1baa1dfc60d0d85 0x2da2255c6cd0172 0xeec1cf843f0bbe) (w 0xefc332857f0896 0x6f41c382a5074a 0x15e416d895a877f 0x176416d82ce8c1b)))))) (q (q (q (q (q (w 0x26a32ac5950abe 0xc5c30586330976 0x113c1c38ac10cc2 0x38c334460b889a) (w 0xa543698797084a 0x15fc1c383bb073e 0x243e0ac8475015a 0x193c34682c703b9)) (q (w 0x165437b85dd1142 0x109431d866901c6 0x120c0ac890f0dc2 0x112c0ce860b0646) (w 0xe8c00d82ed0b42 0x113c0818387074a 0x6f415283bf089a 0xefe28685d4837b))) (q (q (w 0x182e29a822b0a2d 0x1b8231dc68d0ced 0x19642f842a5854a 0x12ec21280b30cfe) (w 0xe8c00d81bd054a 0x1db20dec387074a 0x2dc07342a5859e 0x6f42278a210d86)) (q (w 0x3c008809a81cf 0x59454780f501f2 0x2b42bf83bb0dbe 0xb6c4ee46598206) (w 0x440ee807f001e 0x26c09381250d5a 0x264c28286dd1496 0xb3448685bd0276)))) (q (q (q (w 0x2b40b285950206 0xe7c07386590896 0x11d4209819d070e 0x106c1fd8661083a) (w 0x6f451086110c6e 0x2d64368409b889e 0xb9c150828281cf 0x14d412982d50a2e)) (q (w 0x8ac11984ed0c86 0x2de416687850b7a 0xe1c073859516b2 0x11e423b841d0826) (w 0x113c33086991442 0x39e0de841b07f6 0x54c108873b003d 0x4c403882db010a))) (q (q (w 0x614395802f1082 0x3d407c800f00d6 0xa2c0688165151e 0x185c110401f8dbe) (w 0xb6c03f825305aa 0x8ac35686430a1a 0x8cc29a81dd0446 0x1b7409387851496)) (q (w 0x4ec27681f91326 0x3440b2890d0b7a 0x39c00f8595059a 0x288404d83a705da) (w 0x15fc1c383bb073e 0x11d4209844b033a 0x11e423b841d089e 0x2164361401f837a))))) (q (q (q (q (w 0xfec31f8347070e 0x2c72042c1bd0842 0x1a245a587210c16 0x5a433c867f16e2) (w 0x112c2bf83bb08a2 0xcb438c86d10826 0x2c41fd865f064a 0x197c19483a7016e)) (q (w 0x214368885f068e 0x6f41fd8387073e 0x2c45a58516810b 0xe9c3448205016e) (w 0x19e433f8535163a 0x197c22883250652 0x1f7c42f84ed068e 0xb343ca8b6d0b7a))) (q (q (w 0x6f41fd8413070e 0x2142ca85a1003e 0x168c36a4085803e 0xca41d380ad0df6) (w 0x6741c3863f0842 0x21400f81bd07f6 0x3c0928086803f 0x464035806d00ca)) (q (w 0x59406886810516 0xd1c51480e3067e 0x7e042801f0896 0x1a1a042c2b705cd) (w 0x108431f4087830e 0xd1c0de83fb083a 0x7c370409b90be 0x39e2ef82a4803f)))) (q (q (q (w 0x1bca098c053021d 0x2d92102c1bd083a 0x7441088cf0546 0x93425d8267074e) (w 0x84630d8387084a 0x113c20d8ac11442 0xa8600f81bd07f6 0x1d4151c12703b9)) (q (w 0x11de16781410276 0xca433f8a31074d 0xca61fd863f08a2 0xc5433982110cdd) (w 0xe1c21283fb0652 0x6f410282a10423 0x188c0be4205803e 0xc560598ab08543))) (q (q (w 0xaf459d82331561 0xe7c0b4827e8653 0x104c225857f0776 0xf1407783290136) (w 0x10841fd863f068e 0xe1c212824d037a 0x67400f820508ea 0x7a40f0808884ff)) (q (w 0xca413f8b511562 0x2ec2f9860500be 0xf143e0826301de 0xd1c1a1834f057a) (w 0x674210809b0c7e 0x11d40de83fb0826 0x9341c38425040a 0x11d40de8211003e)))))))) (q (q (q (q (q (q (q (w 0xe9200fc01f040a 0x1b0a04dc387167e 0x26a0dec01f145e 0x74338409b8206) (w 0x8460b28b22840b 0x9fe1d382050f05 0x26400d83230be1 0xec3a9847d0746)) (q (w 0xc8e39683870782 0xeec36f82110dd9 0x11cc18f432981c6 0x1ab403f8883069f) (w 0x4a40ee8a4b05b6 0x140c0fc86dd024e 0x3442de85dd0276 0x1b4c0b28795059a))) (q (q (w 0x15fc10841278b2a 0xca409386e108ea 0xeec071857f08ea 0xc8c209841d073e) (w 0x6740de801f0e5a 0xb840d187cc824f 0x1bea194c5390456 0x14e600f8323083a)) (q (w 0x7c191841316ed 0xd2419445398a72 0x216c5a986310e4a 0x28c441085f51442) (w 0x14e4077827f0176 0x1cb401d8415033a 0xc8c09383870782 0x38c3964127803e)))) (q (q (q (w 0xc8e09281f684ff 0x1b62194c13f0b75 0x15fc1dd839f0422 0x3c23283228423) (w 0x464032806b01c6 0x1a04068841301c6 0xa2c36a453982ca 0x38c0ce82110a72)) (q (w 0x26e370809b0e5a 0x6f2108c46b069d 0x26e00f81270136 0x8121a7c68d01cd) (w 0x94613483a704a2 0x58a29cc38704ca 0x17c0f481e10112 0x19341a0834b1562))) (q (q (w 0x1874126862904c6 0x2ec2fa88210c0e 0x17e15e85390132 0x2261d3820504cd) (w 0x232a0b1c1270de5 0xd3a0f4c46108ae 0x22cc0734205887e 0x40c0ce805e8683)) (q (w 0x1194102403b8076 0x10fc1a0405f8bbe 0xec02f86fa833b 0xe1c1e0816501c6) (w 0x26c00f872d02c6 0xba200fc1bd024e 0x77201dc2d70456 0x68a04dc2cf1136))))) (q (q (q (q (w 0x2a2c4678127840e 0x68e07a832282c7 0x6f637587611571 0x81605880b70c01) (w 0x296a191c84104f1 0xdc42494341815a 0x139427b86628697 0x194007434f91da)) (q (w 0x168e0f3817c8a73 0x18062708a65098d 0xbe256833d005d 0xe92302c1df0f11) (w 0x13844b44607883a 0x185e0c188568c17 0xc7a30dc51d0989 0x215c0ee437986f2))) (q (q (w 0x83409f8a271152 0x1ba30ec1cf03a2 0x129a314c4e10a4e 0x210413d4637906a) (w 0x61c30e465981a2 0x197e01e87808c3b 0x20d2331c5751401 0xae25484a70056)) (q (w 0x19a62af856304ee 0x19be2b985db0f51 0x19ce22782fd078d 0xc7a33bc4ef15a5) (w 0xe8a33cc42d087a 0xd1429b467f870e 0x14ac2ec43458a76 0x1a2617c87d88d03)))) (q (q (q (w 0x1ab621f821d01cd 0x231a369c43f13b1 0x15e453e472b924e 0x95c0ee47618a4a) (w 0x1e5624e84dc8edb 0x1f7e0ee88310c35 0xb3c4a185210379 0x6f629785a1058e)) (q (w 0x23e15e808f0fc5 0x20d60aa821f0bb1 0x1a8a42bc2911131 0xd1c32f46a3803a) (w 0xe1c1e2872d050e 0xd0602883408cbf 0x142a42fc20d035d 0xe744ff489983e6))) (q (q (w 0x108420c87889137 0x243658784f28833 0x21b2412c2d91049 0xacc399486d82b6) (w 0x240128948921f 0x1ca416f8ac49227 0x11944ec49278e66 0x182e148860a9293)) (q (w 0x1f4a300c5750c01 0x282217ec30105fa 0x58442947d3849a 0x48c30c862290a7) (w 0xaec15a817d082a 0xe9400180ef013e 0x934044826504ce 0x8f40ee4089870e)))))) (q (q (q (q (q (w 0xb5c3ea409f8486 0xb540ea40ef85aa 0x75621f80e68247 0x209416784b103b9) (w 0x250c29146198d1a 0x2832291c2c7059e 0x13dc29189211286 0x9fc30c452389ca)) (q (w 0xbb4343427f8422 0xb3c2dd461982ee 0x7560ea86649243 0x21f23c8c79104c9) (w 0xbe243ec0a7024a 0x3c45a4495b8012 0x1d4e3c8875292d3 0x1e461ab83510925))) (q (q (w 0x2b32413c3bb104d 0xd74352498b85a6 0x24d24c6c5950ba2 0x574520499794c6) (w 0x1d4e126875282bb 0xb6c09f84b1118d 0x3c41e144b18d4a 0x12945a084a89343)) (q (w 0x12602484c6934b 0x13124d8c8c10da9 0x15943eb49dd8a4e 0x13dc3c388a10826) (w 0x104c2d987d68f0f 0x1f5e28187788b67 0x168e41985a30e65 0x18663d186190f05)))) (q (q (q (w 0x15e40ee883113b9 0x27ce21985ba93bb 0x77227fc4ff03b9 0x9043ac4a0185b2) (w 0x86410685448483 0x20a40f784a69413 0x284e1068546941b 0x1dba3bfc1250efd)) (q (w 0x138c2f3476f85b2 0x25b626b896c8bcf 0x1202513c1070d91 0x17f42ad436786ce) (w 0x176c2ca87529463 0x29062818a668ea7 0x2e4361816504fe 0x228c463427f8b2a))) (q (q (w 0x1ce44bc821d059e 0x16542b9827f0896 0x43a13fc5db0ea6 0x9fc370473980aa) (w 0x1d4e004899684ff 0xa92451c2f91349 0x143c57b42a5887e 0x29760bc826294b7)) (q (w 0xe7213fc27f0df1 0x3a054c0a9081e 0xf6c573440f80c2 0x298e0b48b0a94bf) (w 0x2b62484c4711211 0x117c57e4a6589a6 0x7de0b281f694cf 0x58a0cfc19f1505))))) (q (q (q (q (w 0x17740de4163800a 0x2a0e3508a88837b 0x25aa3c6c2cd0f19 0xb3406f827b088a) (w 0xec424f858a92d7 0x10dc2db83e70ac2 0x1dae2f4876b0aba 0x68a533c3e314cd)) (q (w 0xb340de40c38186 0x1a944598a368347 0x22ce23284b0837b 0x16ec2df859909fd) (w 0x4a443e44ff859e 0x2a2619a85b690fb 0x1292295c52b063d 0x6ea09ec503027a))) (q (q (w 0x2bcc28b4a8d89a2 0x2a3e09481508a2f 0x290418f84730961 0x176c2b9859514fe) (w 0xb6c340427f84fe 0x19c08d44b188e6 0x9fe13f86f88d03 0x127426c852500dd)) (q (w 0x2a461b9849294ff 0x27723b9c5730ee5 0x134c36e4a9983b6 0x135438a4ab9899e) (w 0xcbc17c4ac98db2 0x133450686969597 0x127427b827f003e 0x157430d46978bba)))) (q (q (q (w 0x4fc2098a0911da 0x129417687870746 0x1a5c2ee84f7093a 0x9fc00f84cd070e) (w 0x26c413f801f14f6 0x277234bc27f003e 0x263a3c3c943100a 0x28261c383a30826)) (q (w 0x1de4506c2b30fcd 0xbb443581770bba 0x21ae27b86971412 0x21ac2ee81a30ef1) (w 0x1e020d1c69709ee 0x2164087844f15be 0x2dc0af8a2f01da 0x7723bcc3870162))) (q (q (w 0x222435c13f11ba 0x1ba2044c387084a 0x1bda46ec6eb099e 0x133c37a4a098346) (w 0x1c52504ca0915a7 0x1b0256cc713099e 0x1a1c0bb878316ce 0x1b0a570c7a305da)) (q (w 0x12bc34b8ae10ef2 0x199430c86e68ef3 0x1b2a30cc6970ef2 0x2242fc84ab099e) (w 0x1b222fcc01f11ba 0x18642fc866516ce 0x9fc0d186970362 0x1a5c59a86868bf3))))))) (q (q (q (q (q (q (w 0x1b8430cc7a305da 0x10cc4c6831e8d0f 0xb1c09d813d0b66 0x27740b2887d05b2) (w 0x127430b839f0af2 0x74c15a8ab0827b 0x1054177891883a7 0x4f220ac6850626)) (q (w 0x12ec33389890b1a 0x7c26683870776 0x12bc2fc827f0d2e 0x4f63708687015a) (w 0x12a434284991311 0xbb42f881770626 0x28842ad83a304c6 0x13341c387251296))) (q (q (w 0x17f412681d3003e 0xc4e04480b30176 0xc4c33384151311 0x2ec25d81d30ca2) (w 0x93421280890166 0x4f446e8ad9070e 0x6c413f801f0b42 0x1bda044c1a30d2e)) (q (w 0x2a640ea413d95a6 0x594071805e83ab 0x2ec0ea824d0cbe 0x22423a86190166) (w 0x1a5c24e8617095e 0x1b8413f801f099a 0x9fc0d1801f027a 0x27740ed82b080bf)))) (q (q (q (w 0x1a5c02f849d0c2e 0x282413f801f099a 0x21da02fc27f003e 0x17a45164089872a) (w 0x165434a87508347 0x1c406e814083ab 0x51c51a808c83b7 0x5ec2fe41478252)) (q (w 0xc4e040815484ff 0x14ea20ac42b0ce9 0x77225dc1eb03c2 0x62442e420f841e) (w 0x5a40a345b3893a 0x11940de414780e2 0x6f62ca85790bbe 0x6760ce81e91439))) (q (q (w 0x1f6a0f4c063009d 0x1f022fcc2b305c6 0x934142810b05be 0x10fc0de461981da) (w 0x3b44c386e7037b 0xa7458d465f8c32 0x1f041038adf03ce 0x1e0c5628287150a)) (q (w 0x1f7233ac0ed049a 0x78417546858196 0x54a343c2bb04d2 0xd541a982210546) (w 0x197e32f86c28547 0x3c4143803d078d 0x2dbc2228920878f 0x13141ac831e8d2b))))) (q (q (q (q (w 0xedc41882f1098e 0x15742b385990b2e 0x26422ccc4db093a 0xbc418f469782de) (w 0x1de601b87808e4b 0x1c43c0c125001d 0x1e6a3edc13b0282 0x3ac39c479b870a)) (q (w 0x165c1c987e88e73 0x5e451c47dd888a 0x21de4f9831e8fd3 0x1a523f4c24d0fd1) (w 0x8f411046958b2a 0x1fa4293807f0db2 0xb7c35b826308ee 0xb54169815902b6))) (q (q (w 0xa1c0ca8ac505ae 0x2ad23f4c24d01da 0x2b7c2fe86350ab6 0xa1c16b87e9021e) (w 0x3b4126819d158a 0x111405780b5095e 0x1bfa0cec65f015a 0x67602f819d037a)) (q (w 0x1d223f4c445131d 0x27c44ca82d30896 0x28c23a4c5dd0b2a 0x7040dd8055040e) (w 0x2b7c31a426184c2 0x1fc16d822091bb 0x11dc29381a7047a 0x113c3bc491982ce)))) (q (q (q (w 0x43c3cd83c3078a 0x3b40af84750776 0x12bc05780b5015a 0xbaa3bcc65f033a) (w 0x57c11b82e904c2 0x98626a80af016a 0x3b456f815f021d 0x1e6c13086348f37)) (q (w 0x9345628287040e 0x1de4382870301da 0x2bc05a84af00be 0x6763a4819d0cbe) (w 0x81e29284731565 0x81c16788e510ed 0x81e2ed859516de 0x110418f419d833a))) (q (q (w 0x6760ce86e084c3 0xf0a130c42f04c1 0x182405f4441871a 0xe3c572465f8be6) (w 0x1de60b384768e93 0x24623cdc0990cbd 0x6743614877888a 0x13b41b18b5e9233)) (q (w 0x23a2490c5b7092e 0x138c4a048e981e2 0x10bc1c983b09313 0x1da603f87689323) (w 0x28da4f9c3930ae1 0x1c92504c59505b6 0x148c476834f0b2e 0x148e22b8994869f)))))) (q (q (q (q (q (w 0x1972476c437131d 0x10dc1a74a2188e6 0xfa41c989e2869f 0xfa40b98a7493c7) (w 0x6ac18484ca9463 0x159c50c4a398a52 0x68e2ae81a29433 0x26d61f384371369)) (q (w 0x22de2cb88b71321 0x25f42dd849f1431 0x10dc2dd81a3086e 0x134437a41a387ce) (w 0x11843b0449f8dee 0x267c5108a0089a3 0x1e2410585368ec3 0x2a2c32f420b919a))) (q (q (w 0x9344748ad70336 0x25f60cd87c1117a 0x1aea500c7490cbd 0x9fc1314a19952e) (w 0x48c3a4824d078e 0x1c6c55c897c84ff 0x17c3d286950dd6 0x1a563f482b30dba)) (q (w 0x1a5415987fb0da9 0x9fc1268a5c8dbb 0x1b8411b82e504ff 0x11ec1df8a028dd7) (w 0xb9416986eb0896 0xefe159823709aa 0x1b0448c897d0d95 0x1b543d283be8d83)))) (q (q (q (w 0xefe53786950dba 0x1c4a1dbc0d9076d 0xb4c2868adb12fa 0x1e9437382e50a6e) (w 0x2b2402f875109da 0x1c5411b85950566 0x11141df86d90fd2 0x8cc09143bf94de)) (q (w 0x109a34ac2eb05ce 0x18408c44279556 0x1b762ee86f68db3 0x220a375c475077e) (w 0x38c18f82110102 0xb4c39383c30a06 0xba415983f9071a 0x1ac411b87fb155a))) (q (q (w 0x120455283650daa 0x292c02f85a108fe 0x5521fcc6eb0b2a 0x1fc0ed87518eba) (w 0x30c3bc82b305b6 0x1ac43fd844501a6 0xfe422581650daa 0xfe637585951496)) (q (w 0xe341e180ed0d85 0x2a943758365155a 0x17c2d0847f0902 0x66c10443f987f2) (w 0x7b434c81bb0a6e 0xa74105866103ce 0xacc2ca878506d2 0x1b7411b87fb05d2))))) (q (q (q (q (w 0xfe4227844d0daa 0x79e23a83bf0b42 0x11d4104c5dd077d 0x9fe13f86e08417) (w 0x13b417285bd059a 0xa7611b8b5f0bf2 0x140c34282110ea1 0x9fc17243f98b6a)) (q (w 0xfe42de82b3059a 0xb6c14e83630b86 0x564358877900fe 0x34c2ca823702c2) (w 0x1b543758475077e 0x57c361844503ce 0x1954414427f83ce 0x183439384eb059a))) (q (q (w 0x1de428684ed03ae 0x1bdc3588a0316be 0x165422280d30daa 0x11d41df857f0bba) (w 0x9fc23d844b02c2 0xb34360429d83ce 0x2d7c2fc84ed0e4e 0x11142ca85dd0d9a)) (q (w 0x9fc23d829d0d7e 0xefc02f81e702be 0x82c4d841e788ea 0x29cc23b41e783ce) (w 0x5c4105c6b101a6 0x104c4c78a970d62 0x79c240847f06c6 0x3e40d281e884ff)))) (q (q (q (w 0xd4403880c3001e 0x8f443d808b06a6 0x1ac4036877900fe 0x11140b080d30416) (w 0x11d413f81590fd2 0x2a9c17540c383ce 0x228420982b30906 0x16544c785dd03d3)) (q (w 0x79c14ec4e509ee 0xefe50485d486a7 0x25aa1fcc2d50c71 0x38c3f2447b8516) (w 0x132a2e1c2210b6b 0x170c0aa45f98aca 0xc7c23b808105b6 0x1f7428682230d62))) (q (q (w 0x59429a853b01a6 0x109c5258321065a 0x120c209829d0dee 0x112c0f3805f0b42) (w 0x1654061844d089e 0x156c34a429d849a 0x1bdc1b4803b0cc2 0x1134227829d06a6)) (q (w 0x16d4151429d8186 0x1fc11e887b02aa 0x11dc03681d705b6 0x111406986b10416) (w 0xa740ac81610fd2 0x112c0f38475049a 0x11ec37040c38186 0x5f2061c0c303ce)))))))))) (q (q (q (w 0xeac1dc420b8032 0xfd406f844511c6 0xa8e06186c2853b 0x11fc1e1838d14ed) (w 0xef45ae432d8902 0x17452585150dc6 0xcb4227844d0b26 0x17cc2fe86930cda)) (q (w 0xb5456f86350bea 0xa1c05a80af05ae 0x3b44c38ac5021e 0x6c402f85a10546) (w 0xa8e126859503ce 0xa8c196c15f0d85 0xb3414e42a38186 0x11d42bf83bb0dc2))) (q (q (w 0x30e15180c303ce 0x263a14ec9190d95 0x7a62ca84f703d2 0xa8e25783530279) (w 0x4f406143bd8186 0x594222809a884f 0x185c2ca860d01a6 0x79c13f844b093a)) (w 0xd4c21380c3099a 0x4dc3bd053a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994192743172843956649988),(5,9187550532977523703905),(15,66527433515093),(19,18135842856281024290144260),(21,1044959372592316565),(23,623994323909180582197724250245),(29,7583686688),(31,999917878961578119),(32,9076843046387410083975),(34,999903582089322631),(36,74357498236005667501695111),(37,999908531435151495),(39,7305658333200229924999),(45,885524789128048197636),(46,1475820599486753849348),(47,16979255381),(55,1121527164670107874),(66,68723637968928),(67,127006747828393),(68,959364587232329875),(71,68726724927508),(77,626462041819669753525013053464),(79,102266461036689),(83,12081062043),(84,117661972979867),(85,14429888659),(96,3099287203109908037636),(97,9335011834545096630359),(99,1013422079700615318),(106,65288783476248604302254213),(115,139103322210478),(119,283750966988161028),(137,77682782190773638266167432),(139,9445854497302006898841),(145,27112497196),(147,10847144917140509089798),(149,8117414171976418877580),(152,144128933447737351),(158,131956831363177),(159,139100905971886),(163,8301732974134400450693),(166,1044959372122824868),(174,436871705521192977),(177,1324114371378741267),(191,1315111018065862660),(197,101167217877125),(206,9335092931777203462169),(207,57181517258799),(209,9445872513349314060476),(220,563000536660877337),(222,16980435169),(225,68010194893611054185111712),(228,120411020517574),(233,2176954518968452923398),(234,140754468700333),(237,8117526762517664243845),(243,9335011860384760733783),(244,9445872508951736360992),(250,623994324093810174514053849224),(251,8191345245317726650516),(252,1067474069577007252),(253,67103352950413652806238343),(258,1842018978516606982),(259,16980582631),(260,76473450430192249098674263),(261,1315075283132653589),(263,105015844151468),(264,1827020),(267,9445746397715198877729),(269,563017030140862524),(271,131957436235919),(275,3837138962656239214599),(279,68723436593188),(280,32988368936977),(288,8892267488468502978696),(291,132503299301521),(296,25692699203084076452052998),(304,139103053717710),(318,468400752277250055),(335,4094124070),(336,1747420847360221188),(337,626462039642881898532454457376),(338,140754468741294),(342,1121523864994226360),(343,1108009767241474203),(344,12148129964),(359,16980091054),(360,1135011022027194523),(382,31133160660864922755940356),(387,74357129229057803783684231),(393,8191286718314249896081),(394,210467942521388942156993044486),(395,224306412503116),(401,815249400767217812),(404,9445872513898734067886),(406,10201341985),(414,138554573168781),(416,828746454142197769),(418,508966138500735024),(421,77380144799411771899764896),(423,9445872508951267549353),(425,76473450380602070897713184),(435,436900846203306001),(437,563003284902903825),(444,1013429776953229457),(445,8892253978219376681096),(446,8892344075504718184593),(448,131956429430928),(449,16712081592),(469,7859263343236157448361),(471,8560307183028324827285),(475,8117526774614708363417),(479,1153060608801489116),(483,51682885386247),(485,427891448395448396),(488,999917878962077846),(491,139104932954332),(508,216058263093292),(511,441403896880578610),(512,52232909922324),(513,18740564052033868079972358),(519,689131017068421252),(520,9224385468831423414426),(522,139103322218702),(524,37782363340203724858834988),(529,3542193746401240424526),(530,47834259169287),(531,76473413563725696289480791),(544,51683154124822),(553,1576312102623821902),(573,1139527815861182617),(589,1819522972827066400),(591,131956831232041),(597,8855247886883912065045),(600,137455463948463),(605,508963937866588197),(606,972895731307806868),(607,9445818464106941358256),(612,1044962120431952038),(616,139103724904655),(622,136905372786914),(639,1153060609002799278),(649,16175128742),(651,4095636594410358423596),(657,9445858998152788189403),(661,131406270922927),(662,563000534513369133),(668,761192459464155268),(672,81919790981188),(673,9445818464106941382829),(685,222105442885678),(706,136905372786872),(707,139104932790456),(716,626473528496969908161036492948),(721,10773281374154447331332),(727,9076816018191502762162),(729,1044962121438535813),(738,1157556511042060466),(746,140753462083774),(747,131401304367238),(755,1139547611097366716),(760,342311506039324676),(761,213856219611140),(763,238708374114467845),(764,9261373541367915528358),(765,213858904293420),(766,222652312633348),(767,3318039),(768,75264155684703894810968198),(769,13826097307),(770,6382978816356022435886),(771,563003285440184340),(773,1153058409308037273),(774,137454457438383),(775,3318037),(776,3350805),(777,3172948079714691497988),(778,53330475032593),(779,1139538264241578153),(780,47832312782868),(781,74357830281905344559308966),(782,9335097437577800917128),(783,16175128615),(784,132506319167657),(786,1085458779862777880),(787,3252517),(788,1121523315976298665),(790,3350821),(791,3186983),(793,3252519),(794,30829305680793252013326340),(795,8560307180278472016004),(796,216057927548972),(797,9445813951707194065046),(798,1153060609338491070),(799,432397797070323788),(800,222105241501740),(801,224854020571180),(803,65289853454939626171441202),(805,3252549),(806,1783494178157273166),(807,132504305901737),(809,132506990731460),(811,3252551),(812,828761848916770969),(813,3318087),(814,140753663410351),(815,3099161102320341663748),(816,222657145061452),(817,1121523315305283753),(818,8264952076524132671509),(819,27381252195),(820,9113736524086650511524),(821,3318097),(823,1139547610493132969),(824,3136315798696392441860),(825,463924093772226582),(826,3763527633344072458260),(827,37783101318059662709833774),(828,15101305038),(829,3318111),(830,972861642084778119),(831,50583374045252),(832,65287897906426778783719557),(833,8560172024453847810101),(834,990909028627644563),(835,29140078297108),(836,76171182117836391183908996),(838,1153043562142892182),(839,2990417),(842,222108932603936),(843,9335137992517187502225),(845,7231862348606625349765),(846,117112149426308),(847,66498890031610683836121220),(848,3136320334185749331972),(849,3136216737647807332357),(850,1153060609338359998),(851,1076490610653593648),(852,218254736023556),(854,139104261775551),(855,968391031027835033),(873,1153060607929073880),(875,136901614051380),(876,55616491349509745386070151),(882,1153058408905760952),(903,977398225181523992),(914,119861063303365),(915,1139548160517644476),(916,382835107532316694),(917,1153056760712118444),(918,51682885672982),(919,68725181653069),(920,382838957635182617),(921,46733271146521),(922,972895731106570438),(923,468430990793293846),(924,391835709717291015),(925,113260906021007),(926,1071984270166614182),(927,47830903496724),(928,140753462083795),(929,67623992074276),(930,123710025089228),(931,15101321420),(932,6308945939),(933,990910679573217414),(934,77380587570808037050065044),(935,4161183766),(937,609138741206458775317888958597),(938,999917878962176150),(939,14430150809),(940,7674638264415596716168),(941,846776246486589580),(943,10268893316),(944,140753663287468),(945,119305065365528),(946,119305065463832),(947,8302025742199402438809),(948,8892186424225972928657),(949,1139547610023633080),(950,99517816225964),(951,1564844),(952,123709622001748),(953,139104932921560),(954,4464621033075656753200),(955,119307280056406),(956,1139531663681945745),(957,139103322210492),(958,972878684850667656),(959,855768051907453070),(960,10402971780),(961,3557064724),(963,42540184515161372906286351990369239209),(964,3320765255823988736044),(965,1121528813870391480),(966,139100570427539),(967,117110136283270),(968,9445746396615621009568),(969,990910129817165977),(970,16712081639),(971,5030592243528567713122289458528404),(972,84122639433780),(973,3099161103420054618116),(974,121510666346702),(975,14832804046),(976,1153060609002676412),(977,47834460618772),(978,140754468642997),(979,139104932921528),(980,9445854497302006636713),(981,1013428677844189334),(982,9335052421375286984858),(983,16980353230),(984,495453140528414761),(985,136904298659993),(986,139103322153148),(987,1153060609606820021),(988,999919524538138766),(989,136904701427878),(990,130300517498933),(991,62126568054816),(992,4026966036),(993,10805018672),(994,127558517137613),(995,8855482114753982767310),(996,8389042196),(997,12818202662),(998,4161183782),(999,8117414164280642797713),(1000,1153060609338491102),(1001,10133946421),(1002,2140029502323630850052),(1003,140754468577468),(1004,9298240004618700030148),(1005,8117414157133011886214),(1006,139103120875733),(1007,609139345669368582630597296297),(1008,563003286044147789),(1009,68727664902197),(1010,11207589910),(1011,4026966052),(1012,16980517077),(1013,16980336855),(1014,1139538264241840292),(1015,130300517498972),(1016,109413085282471),(1017,4612122915425703338009),(1018,405366852517666820),(1019,9335160511064878760114),(1020,8523413684433733386406),(1021,62126433837088),(1022,74357239914028594649227462),(1023,9076811514592278274246),(1024,47833453740054),(1025,79172421296209),(1026,633898146676441616215547707565),(1027,79167588868105),(1028,1153058409375523029),(1029,53330475188249),(1030,563003283896442905),(1031,16845750444),(1032,68723637919776),(1033,101716705206406),(1034,140754200355000),(1035,68723033899040),(1036,51682885550105),(1037,3557081110),(1038,68727664943149),(1039,68725181423641),(1040,218254266122244),(1041,8560307153885360521301),(1042,122058341351574),(1043,977364688533381205),(1044,8707908162161353261224),(1045,563017029335531597),(1046,846777897163325574),(1047,47833453740057),(1048,1040433780048076967),(1049,46732801245209),(1050,619044377436069542497229209750),(1051,139103322136766),(1052,563003285439946777),(1053,217707194990636),(1054,495453140528119846),(1055,563009333223923732),(1056,12685058222),(1057,68725651431484),(1058,563000536661000252),(1059,141303955292272),(1060,14765744338),(1061,1044959372122628260),(1062,135255903944891),(1063,121510263562405),(1064,936845489248239752),(1065,62128917037073),(1066,1139548159443697837),(1067,1121523315909140633),(1068,47834259308569),(1069,1837530776884428881),(1070,1044959372659425413),(1071,126455716831366),(1072,122602056810528),(1073,563003286044188704),(1074,7268863942938726662278),(1075,135255903920318),(1076,22542136057863),(1077,9445872497403442348204),(1078,62126433706001),(1079,7674638263316085088398),(1080,563000534983155732),(1081,72845455256526777146785932),(1082,990910679572709509),(1083,9335092949920286670993),(1084,495453140528185385),(1086,75566940541929766276989083),(1087,9187586561773334364313),(1088,990912327162527892),(1090,9187586561773334241433),(1091,9076811516241478590614),(1092,563017031214342189),(1093,5313225305310689402912),(1094,32988100558865),(1095,563003285440167968),(1096,77380144799411771631329440),(1097,9445746396066469306528),(1098,7969822190145161576581),(1099,136904701575352),(1100,1135039063399170225),(1101,619045283798338812550239895698),(1102,126451958226985),(1103,68726725247029),(1104,1153060609606951100),(1105,626467785914823264191076696196),(1106,12147925126),(1107,1153056760510832830),(1108,1022420481855627428),(1109,1022418282630906004),(1110,1013428677844287638),(1111,99517144965267),(1112,9335065929974743187604),(1113,1153060609338384565),(1114,1108016365787996358),(1115,77380587557297238369304789),(1116,9445840983753674440876),(1117,16846012620),(1118,468396903785209861),(1119,37783101318059662709923844),(1120,131949516365865),(1121,1153054011261960364),(1122,138004548583588),(1123,1153056759436656812),(1124,31434395815928970195705864),(1125,139104127500494),(1126,4575283472122610548780),(1127,5838979091),(1128,4160954387),(1129,53332421550148),(1130,139104395911358),(1131,140754468659390),(1132,1153060607727689918),(1133,122609976590540),(1134,2069021195043428880158714922868740),(1135,382828510462550021),(1136,468430992672604201),(1137,1139529467276443829),(1138,139104932700348),(1139,14967038156),(1140,47832111587335),(1141,508960090381459488),(1142,139104395993301),(1143,8389361723),(1144,1126030763626258622),(1145,14429642884),(1146,1139545961830138078),(1147,1139543211775811774),(1148,468430990793490473),(1149,3288719382),(1150,68725651152941),(1151,9445818460808339390640),(1152,990910129817288852),(1153,468400752277233669),(1154,76171551124778208997392574),(1155,990910129817288885),(1156,139104395911349),(1157,8892262985418631422092),(1158,4132561606655657492524),(1159,103909553512473),(1160,68725584339004),(1161,574473698731854182975574147205),(1162,1108016365452378302),(1163,9076798001594171441302),(1164,1139537711398584407),(1165,1139540462862188716),(1166,139105066926284),(1167,7674638256168252850309),(1168,42540427933785061643122802844414836777),(1169,1121528813870366817),(1170,77380329325404802447556806),(1171,391859900382388246),(1172,9445840983753674432693),(1173,1121517267924459668),(1174,8523395679932774531204),(1175,1130504673687797908),(1176,9076798001593969074199),(1177,68722698330144),(1178,74357498236005667501834374),(1179,77380476935390587122335950),(1180,77380587588827933520355534),(1181,8117490733720645304465),(1182,1153060609002741965),(1183,1153058960071073967),(1184,136905372795096),(1185,132503634845865),(1186,200665972908036),(1187,4132561606656395673604),(1188,140752589652184),(1189,6912622639),(1190,255033179362054345897000714244),(1191,1017926228882333860),(1192,131407076188294),(1193,1153058408234418329),(1194,9335065929974743072916),(1195,40878426359450087458638480498427609236),(1196,127556503502957),(1197,116561924366471),(1198,9187514495383337353363),(1199,972878684850626695),(1200,7969822190145161560199),(1201,7969961814928219381908),(1202,7674638263316085088392),(1203,1085495068713197741),(1204,56630687973383),(1205,139102516609205),(1206,132506990731428),(1207,6789122479188201316485),(1208,136905037242564),(1209,136904700698693),(1210,9187518948946930737212),(1211,136905171460193),(1212,139104932839614),(1213,1013430876867567764),(1215,563003285842878496),(1216,68725651120160),(1217,1126035162276708530),(1218,990910679573217413),(1219,53327991848980),(1220,16712081624),(1221,105010273099817),(1222,1153060609338237118),(1223,16980517084),(1224,1139531116745236676),(1225,846776247090618516),(1226,1153058959735447774),(1227,609138741206458775317888958598),(1228,1153054010859184318),(1229,8523368657784919343254),(1230,140753462108350),(1231,140753663287486),(1232,51682885648391),(1233,16980385980),(1234,76473118397796776538341508),(1235,1139548159443837116),(1236,139104395911343),(1237,77379554490087314904318097),(1238,9076770979996205965462),(1239,1121518367436087446),(1240,131952670613609),(1241,1153058409375654104),(1242,9445872513349314060436),(1243,972894631594926228),(1244,1040450275608510671),(1245,1121514519011123350),(1246,14647097629632178044934),(1247,1153058409979633880),(1248,140754200355032),(1249,136904701649111),(1250,8302007727800557535380),(1251,136904768757976),(1252,9076798002144061571207),(1253,8191327264457945718919),(1254,1121518367436087431),(1255,9076838537839242788999),(1256,1121528813937500375),(1257,1139543212446990500),(1258,136904701649112),(1259,8744680027829260558468),(1260,1153045214564942040),(1261,9445854492353130815685),(1262,8560329705972452130985),(1263,77380476948901386004447438),(1264,81917643235378),(1265,1139534415481446553),(1266,139102651064473),(1267,139103322210485),(1268,1130525566757953671),(1269,1153045214430625952),(1270,990910679572709523),(1271,77380144857966262831538351),(1272,139104396042430),(1273,9224480046622621474994),(1274,1013430877135978650),(1275,9445872495206566863053),(1276,1153045214564909264),(1277,1135039063399170237),(1278,9076798003793396162695),(1279,1126036811544150194),(1280,28412966872728175315566596),(1281,508967238012370985),(1282,68723033915428),(1283,77682819084261787967070377),(1284,140754468700351),(1285,16980517045),(1286,12684009508),(1287,9445818460806795878576),(1288,609136020754362200886062203014),(1289,72846562344937562890952871),(1290,1108005919353659542),(1291,9076798003793396162710),(1292,1080943082923106385),(1293,139104060448988),(1294,139104060448981),(1295,9187523500931043066009),(1297,391859900382445593),(1298,31131684727663347938410500),(1299,8264825944944012353545),(1300,47834460635158),(1301,1071984270166999238),(1302,9445854497302006997205),(1303,51682885672985),(1304,9445746396616023728281),(1305,563003285440069692),(1306,123709689569425),(1307,9445872513898734149806),(1308,9076838540037728886919),(1309,47834259144711),(1310,563000534983090213),(1311,563003835598651442),(1312,140754468946125),(1313,950360688592978068),(1314,1139538264241643693),(1315,140754468659263),(1316,68727060406304),(1317,9335178463333262827537),(1318,1121523315238174873),(1319,1121523315238150297),(1320,1121531561642492073),(1321,136905372795064),(1322,9261373532570748764310),(1323,74357719556396108056346774),(1324,136904768757944),(1325,34156250045217882449068076),(1326,270245118056177705),(1327,1139534415213011077),(1328,1085497816552874116),(1329,123709488275664),(1330,544992182982221832),(1331,1040455223410622617),(1332,1139548160853287132),(1333,508960089911697440),(1334,139105000104124),(1336,1130524467044843668),(1338,9445746396616225054880),(1340,47833453633555),(1341,126455112474729),(1342,1139545961628704990),(1343,16711999695),(1344,5192910944804581875748044407046296),(1345,37782068160772245918105604),(1346,47830433693704),(1347,423386199231766547),(1348,9445872513899808006341),(1349,5838782483),(1350,4169428057811008667684),(1351,999919526551486614),(1352,77379554490089513927573649),(1353,1747425245675167748),(1354,84122774061188),(1357,1139548160517742780),(1358,1013428127752831126),(1359,9445818456959444689056),(1360,1139534415213011140),(1361,68727664771117),(1364,1121515609998917656),(1367,161082346160172),(1368,18135842874295424141901830),(1370,222105375678496),(1371,495453140527923222),(1373,67103352950438941372235908),(1374,8560329705974398263431),(1375,1918569482702643314692),(1376,1783478785128718412),(1377,8744770122914773704864),(1378,47832916992025),(1379,117661570228361),(1381,116562259910788),(1382,56629010014249),(1383,8707908154466382413956),(1384,382835107062530056),(1386,56628405936150),(1387,463918593932075033),(1389,1153058959534121150),(1390,116561924366485),(1391,47830433603591),(1393,549493033964576787),(1396,3320765255824324378668),(1397,68723637919792),(1398,53330475089945),(1399,68726725238869),(1400,56629009915926),(1402,90713736257586),(1404,8389042212),(1405,382843355748802585),(1407,53330340872217),(1408,126457663250575),(1409,62126568210473),(1410,2089231806240791149269436493635588),(1411,255033179472752825838554259477),(1414,68725584339012),(1416,17531121683047830522052612),(1417,68726725271643),(1418,15053106176229332729888),(1419,62126568210477),(1420,68727060545581),(1421,30829748429675369062522886),(1423,119989724911358835788398615),(1426,554003234286264358),(1428,217707530534956),(1429,5030592243528567713122289458528392),(1430,2140029502325107499012),(1431,57181517570055),(1433,34088887427113),(1436,98531291680769657035685929),(1437,508963938873499696),(1438,62126567923729),(1441,468412297619251205),(1442,1139545960756265150),(1443,9445732822038084108329),(1446,52232909922372),(1450,8301958174457740820620),(1455,508966138500743209),(1457,47834460495897),(1463,140754468790447),(1465,12027628455864977121286),(1470,29140078370836),(1471,1139534963693428900),(1472,16175128774),(1473,46732801286149),(1476,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43a13fc55f1319 0x2bc16b828711ba 0x93433a874f016a 0x67415186e901da) (w 0x79c0d8809b0206 0x14e430e409b8186 0x1334361828b115e 0x95c1d58570833b)) (q (w 0x16542bc89dd058a 0x109c043849d148a 0xd4c06184cd03ce 0x21dc358409b8136) (w 0x26c09e816101a6 0xa760f380c30fd2 0xa7448c85b30339 0x26c3f4815f027a))) (q (q (w 0x26e06184cd03ce 0x1bca061c8ed0411 0xacc3e1419d8136 0x8dc2ca877b1242) (w 0x1b5437b86c307d2 0x1b820f3c4371362 0x30c0f386d515ae 0x6742ef87a5033a)) (q (w 0xd8c0ac89ea83cf 0x13b41598b5f05d6 0x10dc50e85df0ef6 0x79c36d871b046e) (w 0x30e06189b1033a 0x79e2ef8a09106d 0x2a1a104c3931091 0x1c944aa429d871e)))) (q (q (q (w 0x177c1f48a3113c6 0x1f0405686c3086e 0xa8e21b877b0566 0x177c51889e3063d) (w 0xb1650e8503086e 0xd3a151c2a30339 0x11ec373434f8bd6 0x26c06182a30d92)) (q (w 0x74a151c6c3058a 0x8cc35341d3849e 0x28742ef8465077e 0x2d441086f71076) (w 0x2cbc4a582d5015e 0x10dc1268ac50c32 0x30c151819d069e 0x10dc4f386e08547))) (q (q (w 0xd3c09e82a3033a 0xc7a061c0c3033a 0x21242ea849306aa 0x79c2328a0902d2) (w 0x10dc50e85030bbe 0x26e04d80c30e26 0x30e2de84a304f1 0x79e2bf829912d5)) (q (w 0xa8e04d82c51231 0x67415182c503cd 0xa8e151819c83cf 0x10439e82130399) (w 0x30a109c83103ba 0x84c00740c3859a 0x84e2b1825904ae 0x67421b85990185))))) (q (q (q (q (w 0xa8c0c380870426 0x79c26d85b30c2e 0xa8c06f809b093a 0x30e20584488137) (w 0xf3a0cec3e1138d 0x161a0f3c39107b6 0x584446421387ca 0xb1628d88b48547)) (q (w 0x2a821a7c4d90985 0x65c58843538e4a 0xef619584f28757 0x2d41d586a9050d) (w 0x130a1dfc24d015e 0x24e2205c4c50fe2 0x10ac4ec44278bbe 0x5a43f58a8088ef))) (q (q (w 0x11ee3ee842b0afe 0x11ee23d877108ed 0x11ea128c55904a1 0x15ec53e447b88b2) (w 0x14e61a8831e8a2b 0x11da2c9c45b1355 0x3ec08f459988aa 0x82621882088b6b)) (q (w 0x170e29283051455 0x4e08780130215 0xc060d08301105d 0x20ea2fac22d1265) (w 0xb9230cc98111de 0x11745a2461d8246 0x16542de46558af6 0x15d424e834e8cdb)))) (q (q (q (w 0x2e040268512869f 0xb061608a5c8d27 0x1a8234cc417062d 0xea41d28033002e) (w 0x25ea00bc10b0222 0x23ec17446a181be 0x94c01a87d48d4f 0xa141448013021e)) (q (w 0x182a360c8d10d4e 0x1e6413a46db8bb6 0x12a236ec25f0566 0x940fa46e389b2) (w 0x154c3de84ac83eb 0xaf4134826502ee 0x17c04d86fe8dcf 0x1bae27b896c8dd3))) (q (q (w 0x29b228ac45d0a29 0x111c4d3473d8b2a 0x2cc05d8006888f 0xd7c52b4007849a) (w 0xd7e0aa857b06b6 0xe923a8c0b31379 0x1d7605983a58716 0xee23b8c351061d)) (q (w 0x1174443477b8872 0x1e6621c89488f0b 0xc32350c4390d41 0xf841e747918f22) (w 0x3ec3d547bd8aee 0x11c41ec47ab87c6 0x2c405b85fc8f87 0x1f7603a81368fab)))))) (q (q (q (q (q (w 0xf023d9c28f0f65 0x1dea3f4c38d1626 0x11544e4477b87d2 0x16743c38a2a8fe3) (w 0x146426f85650b36 0x27ca3c3c5e5132a 0x177c23b482f8b36 0x20c6033840e88ef)) (q (w 0x1e662f283e90f31 0xed241bc5e31291 0x1d32250c27b0942 0x1d361d983b913b6) (w 0x120a424c53d12e1 0xc141624877883e 0x138c27c84a4858b 0x220e11b8a8c90f7))) (q (q (w 0xec2443c23715d5 0x1c92446c7250886 0x24b41ea840506ae 0xf3a1abc57d0722) (w 0xf562be84c306ba 0xd761ac835d07a1 0x1ff2024c0491269 0xbaa202c57d060a)) (q (w 0x8ea0f2c1ed03ca 0x17f432280eb0262 0xb9c10186410c72 0xd0c1b740eb85d6) (w 0x502098c48308fe 0x285a11dc13905a2 0xbb437342d188aa 0x7c3d184cd08ab)))) (q (q (q (w 0x191624e86e28c73 0xeca371c4690e49 0xbdc34d46e78862 0x1dee069877a8ffb) (w 0xe561ca80cd0765 0x2aea457c49d00dd 0x9434e48b588be 0x1dec4b081210766)) (q (w 0x23fa34ec1730872 0x894576477b8bca 0x1074397848291a3 0x23ee17889c491bb) (w 0xc7a47fc0cf0235 0x23cc496491986ea 0x24861bb831e91e7 0xf844e0493386e2))) (q (q (w 0x25561ad8b009293 0x129c254833703e9 0x229c00541f58312 0x2a4157400b8ae6) (w 0xabe12983aa8153 0x54a371c46f0dc5 0x1343c848a78252 0x136424e834f098a)) (q (w 0x13440949618aea 0x15c2409c4c3098a 0x28405183d3081a 0xd5c05285708147) (w 0x28c1d983b50812 0x28e24e857d0722 0x194a052c57d0589 0xc3a162c72509f2))))) (q (q (q (q (w 0xc321abc1c913fa 0x285a1dacb810d26 0x1d0439a440981f6 0x277a206c35506a2) (w 0x15cc4e0858309c6 0x15dc1f284088e6b 0xf741c883ce8813 0x25642d6497b8aee)) (q (w 0x2186209886092b3 0x1ab628a86ad0ca9 0x2a22213c45d084d 0x15ec47a497d866e) (w 0xc7c21984fe91eb 0x23d227fc2cf0f42 0x2923d0c51f08da 0x136c55e40a589ae))) (q (q (w 0xc2c4cd48f5893a 0x26bc050800e9337 0x78c17449a7939a 0x24603c80909357) (w 0x24024d7c59b126d 0x78c360490185ee 0x24f62ee893c83c7 0x174c51b821d0fa1)) (q (w 0x269c495421d8b2a 0x26f61c883dd130a 0xc1a4e2c5dd0439 0x136c30b43078202) (w 0xce417c4617893a 0x34436140298052 0xa4436843398dc2 0x14f444c46df8dbe)))) (q (q (q (w 0x83a44cc4c5039a 0xb020f8c2a703e2 0x1e0a107c81d0aa6 0xa9e2fb80b5002a) (w 0xaa1cdc39b0b5d 0xe5c3fb45af84e2 0x63416582788bef 0x1fde2ce87f88597)) (q (w 0xc7a3fcc18d129d 0x1b1a417c525105e 0x2dfa4a7c6c500be 0x1c9425249d9831a) (w 0x26c64d886f8894b 0x1c9425289d70c89 0xc7a4ebc4d9093a 0x1e2221ac429086a))) (q (q (w 0xb9c2d68203064e 0x80e4c088ef05d6 0x200601b80351001 0x13dc329884f0dd5) (w 0x13140d388408dd7 0x61c01586691326 0x213e26f828b093a 0x1b62457c4d9115d)) (q (w 0x5d41be46d981f2 0x1e162bd878486fb 0x49e1428127050d 0x264e21f85df0439) (w 0x26fa2d9c4db0b65 0x115c23b49bf8bc2 0x1026234840888ef 0x26d2234c43f0d2d))))))) (q (q (q (q (q (q (w 0x17a40d146978bd2 0x1fc61cb87f08347 0x22da206c46d0819 0x11cc1af48b7885e) (w 0x1ff606e87fc86bf 0x1fda1eac30507a9 0x165422347f78aca 0x1f6e0b387da888f)) (q (w 0x255a353c2d70d4d 0x2e43764957935a 0x6d433a46ed8da2 0x2e412682870f06) (w 0x1a0a0dac0ed003e 0xe8615e82ed0742 0x1a0e19e81f90475 0x151c262820d0815))) (q (q (w 0x17942cd85228a8f 0x8c615f82308a47 0x1594407820d0989 0x24cc2a1420d8af2) (w 0x179426685190a46 0xddc48982f88f07 0x13ec32781830a9a 0x75c3c18a7b048a)) (q (w 0x1752327c5e5099a 0x193c23285e50ede 0x1dba3c1c01f073e 0x244e00f839f0c9e) (w 0x774096842d13e9 0x1e0c28f831f0a42 0x193c48988b90ac2 0x179400f8465073e)))) (q (q (q (w 0x12340b683f2825b 0xddc1dd857f0926 0xe7c232812d0bca 0x2812096c12d087a) (w 0x18e21f9c4ad02ee 0x5cc21e8683015a 0x12bc37d81b50d86 0x26c409e80870dc2)) (q (w 0x7c02f812d0afe 0x21c370824d07e6 0x26c409e805f0df6 0x7c09684cd0afe) (w 0x9342128314836b 0x27740ef82c90dc2 0x4e40a082b30552 0xe1c3d180ad02d2))) (q (q (w 0x23042bf89b1099a 0x7c096813d093a 0x6d41768029066a 0xac0fb41b5873e) (w 0xc7c3618129085a 0x209429289dd0306 0x1cb417d80e31456 0xe7c51781690782)) (q (w 0x4f423281b5093a 0x15fc1c384cd1362 0x1ee20fbc01f025a 0xaa6186831f008e) (w 0x1b8412580db0645 0x4943e68283001e 0xc24262814f032a 0x60c154852506b6))))) (q (q (q (q (w 0x31c169876f05b6 0xbec51480e302d2 0x7dc2258579093a 0x13344d8813d036a) (w 0x7c096857f0776 0xaa64528322818f 0x1f3414186e10496 0x60c301815105a6)) (q (w 0x26c4266882513ba 0xc5609e849d0afe 0x93437081870551 0xaa62bf89b10496) (w 0xa1c0b480e30629 0x6a40d385250552 0x31c2638a2b032a 0x15e40da81f70896))) (q (q (w 0x4b44d8813d093a 0x31e00f84cd0afe 0x127404381870c6d 0x9429f81d0825b) (w 0x61c096884f094e 0x6d6145849d010e 0x7de2c783fb0b55 0x44408780e90409)) (q (w 0x10e41f38836840b 0xc563d986e08553 0xc8e2bd845d1391 0x151a065c0cb13d9) (w 0x15f40c881871596 0x135c329896d093a 0xf0627189d086b7 0x66c17d87bb0de9)))) (q (q (q (w 0xe1c1438859032a 0x198a1f9c0ed049a 0x1f5424d43fb851a 0x22d2212c7390e7e) (w 0x5b444a811f0086 0x47e07d87ab07c6 0x224c2c98379092d 0x10f60ba83e106f3)) (q (w 0x1c043b580d30525 0x17a421e870b00be 0x26c380443d887e 0x10fc1bc449b80be) (w 0xd4c380437982ea 0x1c2c3f5849b0e16 0xc6421343538936 0x11a2263c05f0e16))) (q (q (w 0x17c38584c708be 0x116c2ef849288d3 0x10fc51a8469063e 0x1fac02f870b02ea) (w 0x123a234c05f0e16 0x1c741a9837308b6 0x10fc1ed83790bd2 0xd4e234870102ea)) (q (w 0x27c03181a50399 0x16dc163843d0946 0x3c0d182a5116e 0x28d406e85971322) (w 0x125c3d280cb0e9a 0x26c38e85e907ce 0x11a438083530e16 0x124204fc43f02ea)))))) (q (q (q (q (q (w 0xf9c21f8a750e8a 0x1c0424d871d0bd2 0x68a0bac70b00be 0x5d434b81338266) (w 0x1c741f385e913ee 0x1c2c02f87010936 0x5d4099849682eb 0x1c741f3843f0bd2)) (q (w 0x1c2c02f87010936 0x126c380871d0d2e 0x1ef2099c70b00be 0x1b4a0bac9e9061e) (w 0x28420d1c31f08b6 0x159c2ae831913d2 0x2904099845f054b 0x177c09985990346))) (q (q (w 0x1c6c159886c8347 0x10fc19983770b7e 0x1b2c243809f0d72 0x27e09981a307c6) (w 0x27c18f83550a29 0x124c09987eb0266 0x5a422f85df087e 0x594547409f8266)) (q (w 0x103424a413388d6 0x1cd42b381748347 0x11742f183e11382 0xe5c0a189f482eb) (w 0x10342bb831f142e 0x178c1f0845d091a 0x5d618c81748287 0x10b418f840d13f1)))) (q (q (q (w 0xb1e22e85e307c2 0xf8416381430921 0x50e0ba845d0bc6 0x25c20bac4650f0d) (w 0x203a163c3350676 0x66c39b43538a4e 0x1046094841086f3 0x25c221ec30d1269)) (q (w 0x1464005445b866a 0x11ac2e9400b8bc2 0x60c11d44698b36 0x1a0c4b884a70052) (w 0xcc4004495893a 0xe4c2148766892f 0x131e0b586d88947 0xf8c07b83991159))) (q (q (w 0x66c289871e8a7f 0x11144834547832a 0xc5c42d88768ac3 0x15f658a844f089a) (w 0x223a187c30f0ffd 0x8ac576459382be 0x16661f389408b2f 0x24d2301c293112d)) (q (w 0xed2020cac70082 0x13cc577463794fe 0x21ca18bc691062e 0x16542f7463980ea) (w 0x194e01481fc8c9f 0x120a340c0cf0d01 0x24c425c42038406 0x15641c28555050e))))) (q (q (q (q (w 0x12e616b85fa870b 0x17743d089a909fd 0x100400d82ee89ff 0xa5403588fe8d23) (w 0x1a5e53380fb11e6 0x46a369c31d135d 0x118444846d981f6 0x17540f885488e3b)) (q (w 0xc7c230851f06e2 0x13dc450842b0876 0xd2a396c59514d2 0x27c4385434b88c2) (w 0x1cde072894c8e6b 0x1d1624e84d712cd 0x1d362bc859b0ba5 0xebe45483af04f5))) (q (q (w 0x2fc46782d71651 0x5f431586270c1e 0xf1c50046278032 0x18ae2188880878f) (w 0x1b4a157c255055d 0x1164208476b88ce 0x116615386a88823 0x14b42d6832b128d)) (q (w 0x21c42a880bb0746 0x1e0e126841d0436 0x28522fcc5f90bb1 0x219425e47878af6) (w 0x5760ae86ba8f47 0x1aee38580c70e01 0xc9c1b7868f09e5 0xdbe24d870a864f)))) (q (q (q (w 0x142a24dc6e90e11 0x127432284a705e2 0x266a279c19309b2 0x152a347c30b0092) (w 0x122624486e99026 0xbe425381911051 0xc3418c87d90a16 0x131426181d70356)) (q (w 0x4b20ebc49d0816 0xad4398430d89b2 0xe6e1cd831e8817 0xdfa261c3a11089) (w 0x11ac547437f86aa 0x1ece17a831e8e63 0x27fa3dcc4570e99 0x1322203c59f080e))) (q (q (w 0x1a1400744c9834e 0xafc32141db83b6 0x14642b28ada8b3f 0xf942c5468589ba) (w 0x1ef63cf89848b17 0x4da397c72f0f11 0xa4452640c38186 0x281c01281128fff)) (q (w 0x15d43d4812d010e 0x9e2043c4d9093a 0x103a066c259019a 0x1102089c11b0d02) (w 0xf741d8412d889a 0x27ec1d743b18722 0x1274253864505e2 0x18d401a810e881f)))))))) (q (q (q (q (q (q (q (w 0x3b456282d7050e 0x2d4057824d02be 0x3b44c384af0362 0x13840c3840e8883) (w 0x165a3d4c28d07f6 0x57c2be864305ae 0x21616a80848b2f 0x19bc14685850f51)) (q (w 0x1b841fd83f109c2 0x110423a81030776 0x1b3441389be8883 0x2a5408e466f8c16) (w 0x7d416386888f53 0x594056849d092a 0x138412f82bd10e2 0xb1e148839f0b42))) (q (q (w 0x138424e81f50619 0xa4416386e1061b 0x107433785e10d9a 0x1c0a163c5a1073e) (w 0x12fa337c6cd110a 0x11cc16c831f1286 0x1464491800b08d6 0x15d4163866f0bc2)) (q (w 0x110436142c789c2 0x138415686c7097f 0x1b1433183e70d92 0x198e23888f2855b) (w 0x1b143638aa90b66 0x12fe14884bf0522 0x12fc36485e31459 0x13842ba82910d8a)))) (q (q (q (w 0x1cea337c815097f 0x21f40ab815102d6 0x171c2e485c10ebe 0x12744bb81f514fe) (w 0x16842c283e504be 0x221433785e30dfe 0x13842ba84bf055a 0x11c43e81568e77)) (q (w 0x171c2e485c10ebe 0x25dc0fa87bb0c02 0x178c37f8585093a 0x13842ba888507ca) (w 0x19bc2d0825f0e76 0x12fc44b84bf055a 0x1b140da830c808f 0x1b8427085a1097e))) (q (q (w 0x22141564047808e 0x13842ba804702af 0x15d40ab4047897e 0x1c1a0abc4bf09c2) (w 0x11c0ab86c50db6 0x215c0ba86cc808f 0x1c54148858482af 0x1b220abc1570d92)) (q (w 0x1d7c0a841758c16 0x171c2e0887d02ca 0x7d4457830d0b92 0xe7c2708575093a) (w 0x5d43648291008e 0x5d60ab852f0b42 0xaa0dac1690929 0x119424a88c70306))))) (q (q (q (q (w 0xe7c438841302d2 0x1b8415e80470b42 0x1274314857509c2 0x19e40da42ad8bc6) (w 0x138453f82ad015a 0x14bc2d08047073e 0xc320bac15702ea 0xe7c0ba81b5851a)) (q (w 0x55c29785a1008e 0x253c42b870882af 0xe7c0ab86fb00be 0x130c4384157808e) (w 0x13840bac41d057a 0x161418642ad808e 0x11c2d08291073e 0x12560ab82ad0dc2))) (q (q (w 0x1bea003c039000d 0x6d224ac4950db6 0x253c36882c70a5e 0x1b1c0ab8047073e) (w 0xab437041b5892a 0x12544a786d1036a 0x55e0ab8047073e 0x55c023839f010d)) (q (w 0xf2426482ce810f 0x16543b9821d0b76 0x1b4427085750bb6 0x104c0ab8047083a) (w 0xab61f08836836b 0x104c0ab81b50d92 0xb1e4e18156836b 0x93414280070505)))) (q (q (q (w 0x6d415e8871000f 0x55c1dd80870dc2 0x77c59643c9808e 0x191425383370a16) (w 0x2c1318177093a 0xf2416982d705aa 0x21c405d82c70d92 0x13840d885a1057a)) (q (w 0x21c3708047049a 0xaac4bc400b836a 0xf5a023c4670bee 0x11c18f850308b6) (w 0x13842ba8a7f13ba 0x1b4430b849d02ae 0x2e0ab87ff0016 0x2582043c0fd001d))) (q (q (w 0x12742ba86e9090a 0x3f64e0881509b2 0x1a220abc3e713a9 0xa40c8827116aa) (w 0x136424e8971094e 0x29640b482b10a0e 0x2434481b589b2 0x22bc0ce8527132e)) (q (w 0x15d415982bd0dc2 0x136424e86c902ae 0x676368800b0a5e 0x149c18f88410369) (w 0x22bc53f85e30f72 0x14bc0ab82e505a6 0x6d600586bf046e 0x2c0da829314b1)))))) (q (q (q (q (q (w 0x676364819d09b2 0x12740ce84dd0d99 0xa141578288833b 0x253c2f48948836b) (w 0x676364819d02ae 0x11602580450f75 0x3e4069887d02a1 0x106020843d0cfa)) (q (w 0x55400486810bad 0x59402080fb0cc6 0x29fc45785c70b82 0x15d412f849d09b2) (w 0x1b844e088af0b92 0x15fc3b28897051e 0x2cca020c00b033a 0x21c496404b857a))) (q (q (w 0x6763d186e0810f 0x24b2155c1d904b9 0x275a043c08701ee 0x974157c82f0636) (w 0x11bc4bd42c783b2 0xe4c37343c9860a 0x13cc155882e88b7 0xbe450f81170a7a)) (q (w 0x2c2ba8645094e 0x1044bb84d9093a 0x2be43704117801a 0x1a22155c177031a) (w 0x205443f82f91092 0x45c1558193051e 0x12742d0800b0aea 0x45e020897709b2)))) (q (q (q (w 0xaae293876d0b89 0xa3c40a887f073a 0x127400585750326 0xc6c020897709b2) (w 0x17342e580448327 0x974252839d13fe 0x64c0ec8507031a 0x1044bb84d9093a)) (q (w 0x11618d8319001a 0x1140a6c14d0c89 0x2c2ba8997022e 0x25dc26c849d0d86) (w 0x13644bb87530082 0x1040058575093a 0x15d44cb806e808b 0x2ccc47480ee822f))) (q (q (w 0x3543d440ef849a 0x198a0c9c16b12be 0x112237c04507ca 0x2bd43224485949e) (w 0x11c41e883050f66 0x11407d840907ca 0x11bc37082bd049a 0x28ca022c6c3090a)) (q (w 0x1dcc37d44098566 0x1141f284d908df 0x1364022846e890b 0x228c4be89a488df) (w 0x16542ed87a7051e 0xfac08b86fb0012 0x2c24e84d908de 0xc7a08bc485008a))))) (q (q (q (q (w 0x7744728257080e 0xa4c522813f0652 0x16542ed87a70a4e 0x127426c897714fe) (w 0x10400581170da2 0x176c10e400b808a 0x1fc16d81528083 0xac442087dc808b)) (q (w 0x3260648125008a 0x11409b80750561 0x165c15f87fa822f 0x21d2092c15f010a) (w 0x3861ca800f01c2 0x26cc1d9826d0b89 0x54e24e85750b12 0x9b61dc82710c89))) (q (q (w 0x15bc13682f1105d 0x162424e834f02a6 0x9b2138c57509b2 0xc241c988970e4a) (w 0x1312136c0e104e2 0x9b424e84d902a6 0x15d40708271009a 0x29fc392404d8dc2)) (q (w 0x26fc24e84d90fb2 0x13422284310886 0x75c3a98688809b 0x113c57440e1893a) (w 0x11fc52482e90642 0x8dc070897f010a 0x1bc4377815f083a 0x15d437d86f30dee)))) (q (q (q (w 0x13426c86d50016 0x13643b986e107f6 0xf42026c4d9138e 0x9442840498092) (w 0x1914007833d03e6 0x17140c68259094e 0x127403783cd0556 0x1ecc32241538616)) (q (w 0x29fc3c3892d0322 0x54c403810e84db 0x57c024826d01c6 0x1bc37987c70b8e) (w 0x1b5424e85e314fe 0x26cc2ba83fb0016 0x1dcc02686e109b2 0x4ea024c9bf09b2))) (q (q (w 0x77405481690cf2 0x1d142ba851b0a3a 0x40c1f8878b0b5e 0x127426c80490016) (w 0x122407e404d8dc2 0x17b426c849d0aea 0x129c530864480df 0x265c026800904de)) (q (w 0x15d43c5828d00de 0xfc426c849d0dc2 0x136024800b0206 0x1be26c849d0299) (w 0x634135835313fd 0x38418d839d00de 0x12741468997001a 0x16fa054c57509b2))))))) (q (q (q (q (q (q (w 0x1fb4281843b04de 0x16ec294891c81c3 0x16c444d40fd90d6 0x9ac13780fd0856) (w 0x38417c864512e2 0x3400480a9148a 0x13642ba849d132e 0x17c37840a9851a)) (q (w 0x2a40eb86ef01c3 0x1b842ba828d0b02 0x2c08183f109b2 0xfc40268a590092) (w 0x1364024800b0206 0x1241f086f2809b 0xb4c342404d809a 0x149423687d08153))) (q (q (w 0x1341f386f281fb 0x103c186404d8092 0x1b841468049030e 0x1e5437b413b89c2) (w 0x6d42788b88829b 0x49436a4153850a 0x4ec005804d029a 0x4960a685a10a5e)) (q (w 0x4ea0ebc3dd0de1 0x4ee0a685a10a5e 0x29ac330812315d9 0x1b540af82371492) (w 0x13409d800b029a 0xc2c055800e84d7 0xb5c468426d87e2 0x25cc577426f8c82)))) (q (q (q (w 0x9ae026826b11a6 0x40c018826d1269 0x9b43dd427188ea 0x9bc14d81dd0432) (w 0x6341d482710faa 0x25c425382ed005a 0x40c2ba84ed09e2 0x2c0eb84750dc2)) (q (w 0x1b544bb84d9093a 0x1340a681250276 0x4ac007402d8092 0xc40c8833d0676) (w 0x25c43ec87f903ba 0xbb429385f10c8a 0xe8c05680b1016e 0xb42d385510c0e))) (q (q (w 0x1b8400589750566 0x12740a685a10a5e 0xc44026897709b2 0x75c377402d84d6) (w 0x4ac20e802c8257 0xb60268049024a 0x7744728047063d 0x291453f8527027e)) (q (w 0x1b842ba849d12ee 0xb437d84d9009a 0xb437d805f0de2 0x496217831e808f) (w 0x29fc09f832911ca 0x40c2ca83f116de 0x1341dd84750dc2 0x2c02480470256))))) (q (q (q (q (w 0xb601686fb0bb6 0x127400485b30879 0x12615a8b1a808f 0x1363ef825b0735) (w 0xe441ee83c90f79 0x53610386fa8277 0x53401688390015 0x28c3ce80ca83af)) (q (w 0x16cc1ea80a3801e 0x136424e83dd0722 0x96c4ee421991ea 0x14f434485070b8a) (w 0x2bd4253426b893a 0x3c1cc826b04db 0x136447a802d049a 0x1eca135c207093a))) (q (q (w 0x22642608a7f0392 0x191403784a7004a 0x15d44e0826b0312 0x72626c849d040e) (w 0x129c2c0853d03e9 0x1f6c35941f58312 0xbac2d682390826 0x9be276870313f6)) (q (w 0x7d413780a905cd 0x624015806f094e 0xb415e815f040e 0x2c4bb84d9093a) (w 0x188427c804c8153 0x1aca026c49d014a 0x88c11c81c710a2 0xcf4175806f0666)))) (q (q (q (w 0x15d402687030d12 0x1274005815f040e 0x9b447a800f09b2 0x724054826b102a) (w 0x75c12688f50432 0x12740a6802d057a 0x225a026c97709b2 0x40c02682930256)) (q (w 0x75c005802d04be 0x86434780a2809b 0x15d41ee83910276 0x1bfa051c4d9093a) (w 0x2c53f80a3103e 0x270c10386fb005a 0x207c388404d809a 0x2c37e802d040e))) (q (q (w 0x1ba051c157009a 0x934104831f15ea 0x29fc41c86fd057a 0x2c01682070e22) (w 0x13602680a30e12 0x1be27083e7138d 0xb40378a230ddd 0x180a037c04d0016)) (q (w 0x97c005810307ce 0xd6415740a3805a 0x13cc0ec825d0f76 0xb412f82070012) (w 0xeec26c8997001a 0x1f942ba849d009a 0x1bbc05186f312ee 0xb412681b107e6)))))) (q (q (q (q (q (w 0x14bc005804d01da 0x1bc22086f28013 0x2c02680090daa 0x1be0af800a8013) (w 0x1bcc5b182a90ddd 0x134016800b00de 0x3416340098012 0x29fc023843d09e6)) (q (w 0x1f041df883a801b 0x25da023c24d0582 0x15d4381849d001a 0x241dd820704be) (w 0x53401687f309b2 0x18dc026800b0882 0x1c0a006c04d0776 0x1c542f18a2d124e))) (q (q (w 0x15d426c800d0f2a 0x24005804d01da 0xa343704009805a 0x3621c80ca8017) (w 0x12e2016c19b1105 0x115c369404d85aa 0x26f2037c0090ae6 0xbdc25e40a38dc6)) (q (w 0x15242c687ee8153 0x11cc18940cb8b9e 0x22c02187708257 0x4ee4aa807510de) (w 0x3a0a6c79f1201 0x1a84370415785ee 0x37e06f86e0838f 0x72629089ef0ba1)))) (q (q (q (w 0x22520ebc4710e55 0x1df20ecc00f02ca 0x11c407d81d9007e 0x110c17883b8807f) (w 0x34606886e083b3 0x269a0fac2bd10e1 0x13bc2d6420781ba 0xc7423383568433)) (q (w 0x55e07f81568473 0x11fa12cc2590dc1 0x17844cf425d882e 0x1f8c0f0874284d7) (w 0x79615d81e505d6 0x1b82136c2c90dc1 0x9cc37041818302 0x9c613b86e084df))) (q (q (w 0x1b820c5c18b0dc1 0x364370427384ea 0x9d613c86e081b3 0x1b8213bc27b0dc1) (w 0x36c37042798eb6 0x31606286e081b7 0x1b8213dc28b0dc1 0x95c3704185830a)) (q (w 0xa2e16186e084af 0x1b820c3c1870dc1 0x644370418d831a 0xa3612f82928323) (w 0xa52147c25f052d 0xb34370429384be 0xa5e42086e0852b 0x1b82053c25f014d))))) (q (q (q (q (w 0x4fc370429b8d5e 0xaae45486e0827f 0x1b82157c8ab0dc1 0x2ac37042c391c6) (w 0xb1e34f86e08157 0x1b82164c9090dc1 0x24a437042cd920e 0xc263db86e085f3)) (q (w 0x1b82186c7670dc1 0x1e4c37043119416 0x91e12386e08627 0x1b8206ac0d50dc1) (w 0x1e3c370431b8f4a 0xcce12f86648653 0x12aa158c2b10dc1 0x1964370433b84be))) (q (q (w 0xd3e33486e0867b 0x1b821a9c96b0dc1 0x1e3437043579166 0xe5636e86e08727) (w 0x1b8211dc25f0475 0xedc370439b8942 0xe8e12f86ec873b 0x1b821dbc9670dc1)) (q (w 0x229437042cb8596 0xefe41686e08773 0x1a0a1e4c9d90dc1 0x128c37043cd84be) (w 0xd6e1ad86e087ab 0x1b821f3c92f0dc1 0x290c37043f38ac2 0x97e12f869687f7)))) (q (q (q (w 0x1b821d7c3af0dc1 0x1d1437040cd819a 0x64e0c986e0880f 0x1b82064c0c90dc1) (w 0x243804117822e 0x2d0c45f440f8e0a 0x2ec3518268882f 0x33e067869a8857)) (q (w 0x13e42a6832f0959 0x176432785d4865f 0x17c385442f8af2 0x95c2b84431881e) (w 0x1f3c158443b8b3a 0xa2c13a443d852e 0xabc254428b84ae 0x11be1f4869c8883))) (q (q (w 0x3a242c57b122d 0x297c45880a11392 0x1e1422e857b0722 0xadc2cf40a187b6) (w 0x45c02282968913 0x13c4557817e808b 0x5fe20f8218822f 0x86622b842d06f9)) (q (w 0x2a7a1bec0d710e9 0x17c37d442d82d2 0x12561cb841088af 0xf8c004845f04bd) (w 0x12862b1827084bf 0xf620d1c45d0345 0xaec58d44a381f6 0x2bfa0e9c1d30806))))))))) (q (q (q (q (q (q (q (q (w 0x107444f4403846e 0xa8602682a08957 0x2ec00384b98fce 0x1ebc25882ce897f) (w 0x13062ca85b70b72 0x1512261c6d70705 0xb3a0f8c63d03e2 0x13dc0f884c98a42)) (q (w 0x13662ca88a109c6 0x16ac29685911659 0x22612c808889bb 0x126a270c61f0e15) (w 0x6342564437886e 0x157c48a44f389f6 0x12041b58ac08a37 0x17944cc451d9042))) (q (q (w 0x14a60c682748a43 0x151612380711215 0x1022a4c4431275 0x7ac29b40418ae6) (w 0x157e15d823304c6 0x2bea2b0c6610c39 0x115615e80b908aa 0xc5a24ac59b0929)) (q (w 0x2e400345718686 0x16064d582e68aeb 0xf3c24682a50a71 0xe43a742a58ace) (w 0x14b425f40398f9a 0x12fe15e81f5049a 0x30e01483350185 0xcd626581950f99)))) (q (q (q (w 0x9d2265c2950bcd 0x118c54845398a82 0x18c416b83f888c7 0x1404c81270e9e) (w 0x3740a64005849a 0x8601084bc829b 0x2c943a8803d0969 0x16ac438883b0a9e)) (q (w 0x32a01ec2bd11de 0x107441f40cb8826 0xacc21584b887f3 0x3a42f944b983be) (w 0xd4093454181ca 0x18bc2a0881b15a2 0x50201ac5a30c46 0x93401a40c38186))) (q (q (w 0x49e0c386d4806b 0xc7a0c3c2b30ff5 0x263423485419482 0x16162ed85730b2a) (w 0x1b522c8c5eb0e59 0x96413841d183a2 0x200c50c40c5818a 0x91c4b282b08b2f)) (q (w 0x15a413942418482 0x167e52886d484e7 0x1b522d1c4d5003d 0x3dc4ae406580ca) (w 0x11ba2d7c3e50012 0x139c36a446f81a6 0x73e0e786d489cf 0x44407280e900b9))))) (q (q (q (q (w 0x643cd405d8216 0x3a63a7803901cb 0x50206ac0d5001d 0x57c35b41118772) (w 0x58436445b18d56 0x7dc12e45b382b6 0x28cc159853884bb 0x3ec3e145b9883a)) (q (w 0x178c03745bb8af6 0x10c61b7843080df 0x25ba2d8c5b30b61 0x15ec3b545b382e2) (w 0xd2e2f2834a8b7f 0x3f2162c3190589 0x15ec11c40fd8af2 0x33e03380ce8473))) (q (q (w 0x277a18cc16f08c5 0x15ec0eb44638012 0x1706004890483af 0xe521abc5df06ad) (w 0x59c0ed4395857a 0x10be004842e83b7 0x112089c1710225 0x59c21e404582ce)) (q (w 0x7c62ee81f0887b 0x1b52152c55d0549 0x13a436a42918522 0x90e12186d489d3) (w 0x1b52122c2450da9 0x139436a41818302 0x136e26d86d489cb 0x1b5226fc4df0da9)))) (q (q (q (w 0x8fc36a42498492 0x8f611e86d4847f 0x1b520e2c1c50da9 0x1ac36a406d80da) (w 0x1a603486d480d7 0x1b52031c0630da9 0x69436a4185830a 0x69e0d386d4834b)) (q (w 0x1b520d4c1a90da9 0x62436a41838306 0x9ee13d86d48313 0x1b52005c00b0da9) (w 0x73436a41cb8396 0x6b60d881ac839b 0x13aa14cc1b10531 0x6c414644eb8362))) (q (q (w 0x6c60d88292851b 0x78e17481e305cd 0x1622149c1270951 0x15dc1f285c58522) (w 0x27604e865e8b8f 0x109210ac2150359 0x80a212c15f010a 0x7de241834303ee)) (q (w 0x54133420388fe 0x732086c0b5021a 0x2522e4c2450306 0x256039824300d2) (w 0x172e16d8527085d 0x62c1f384b10561 0xe942fe40db81b6 0x8fc0ee43a58faa)))))) (q (q (q (q (q (w 0xc0be423f848a 0x17fc2fd80f30c46 0x99c2ad82b50576 0x15d414281a104ca) (w 0x128a079c24d0506 0x20d40aa856712aa 0x59407d857b08e2 0x2164259881a82fb)) (q (w 0x1bba0d0c55501da 0x82c13242678136 0x82e15c824f045e 0x2c5a117c429063d) (w 0x60c48d424f8576 0x5f215cc5030fda 0x16bc01f86d71316 0x1c5c00487131312))) (q (q (w 0x10a627385c6807f 0x3ec231835d0b9d 0xc7a251c57308e2 0x8e44dd8555911a) (w 0x15522adc3910012 0x12f2236c39108da 0x11b44e4820702ae 0xe4400482390ae6)) (q (w 0x15820abc7170ab6 0x16ac2d6858f09de 0x15bc1cd4207857a 0x23c21cac2b3072a) (w 0x238428685570f96 0x17121cdc19b10f2 0xa6a236c4e70ae6 0x62442e429b85ee)))) (q (q (q (w 0x9c225ec4db093a 0x940104555824e 0x9ec12c85548043 0x74442f81ce84b3) (w 0xc96192863e8aab 0xf0a2adc0d10231 0x1c4a1a3c3c5068e 0x16be0ca819b0a26)) (q (w 0x126a2e2c4e914a5 0x7222e3c7190592 0x1f5c2db813f0662 0x1c4a0e4c59509fa) (w 0x23644ca82d3159a 0x15042ca849b08ce 0x126c3d085950b8e 0x13240f845b78e32))) (q (q (w 0x6ac18587f683e3 0x147c206854a8357 0x137c0d3861a8993 0x171e0cd883c8a97) (w 0x3f410ec4150439 0x12b207ec45d0af6 0x284220ac4e5024e 0x17462bd845d0646)) (q (w 0x17a639284f90829 0x14643bd85430419 0x7740c1884a841b 0x17542ce831f0a4e) (w 0x150e24e85d30e9a 0x141c0c782f51189 0xecc4db822e831f 0x22ec2e9422f8652))))) (q (q (q (q (w 0x15ec22e82f58a42 0x38c3a08a9c8a0f 0x171c14482fb0a1a 0x17ae22e819b168e) (w 0x25b2187c7f1061d 0x129a2f8c18309f6 0x3a2f9c5050306 0x17fe03285f780d6)) (q (w 0x180637e801f0de1 0x4f4300801f0ddd 0x252c16f80f28c03 0xb4c0794603849a) (w 0x40c305c94b02fa 0xb9a30bc3bb049a 0x93c3e680390092 0x1c6c01d817d05a6))) (q (q (w 0xeec12681030c16 0x1bd44a580f28093 0x1240ac883505a6 0x93408180fb08e2) (w 0x1bbc2ca857b0776 0x182e1698574849f 0x1c7c301817d0f82 0x12602483bb0206)) (q (w 0x12425fc41d097d 0x5f2024c3bb0206 0x1f24074817d85a6 0x40c024870715f2) (w 0x185c3894049849e 0x12630080490dfe 0x18ec34681810679 0x3ec0b5855a849f)))) (q (q (q (w 0x165452586b100da 0x7c37886f704f6 0xce408c455b827a 0x120c2cb806d02d6) (w 0x93a08cc27b0206 0x11c407d811902b2 0x156c2f786fb083a 0x4f42bf801f0de2)) (q (w 0x1bcc02486ef04f6 0x1ca415d87368093 0x1ccc0af840b054e 0x93437a86c31296) (w 0x1bcc02486ef0233 0x20d409d876e849f 0x156e238857b07a2 0x3c125818504e9))) (q (q (w 0x38c08082850772 0xdfc04641858156 0x3c028844700e2 0x87c0718101021e) (w 0x15ec2ca85d9106a 0x59c23880ab052a 0x174c2c6821a80e3 0x156a046c2d305be)) (q (w 0xb4c3b781850486 0x292c358807102ce 0x57c37b8595052a 0xbbc5864185827a) (w 0x192c00b83cb016e 0x218c2c986190686 0xec0c286fb083a 0x1b0c378815f14d6))))))) (q (q (q (q (q (q (w 0x15fc1fb801f0dee 0x1bbc09e8049049e 0x27a44a883ce802f 0x15ec2e985d50ace) (w 0x5e00b86f28093 0x61615e841d0405 0x7a2101c37b063d 0x1bea0f4c5dd09ca)) (q (w 0x49c19e421b830a 0xc5c32181ff043f 0x11fc477834304f6 0x107446e89810906) (w 0x14bc0f4821b0df6 0x291c2ba421b802e 0x177439e82b30f82 0x267c18f424f803e))) (q (q (w 0x3cc4c782d30866 0x924036837b0bba 0x93c38586b51296 0x56400f8103002e) (w 0x3ce126821b02c2 0x1ad44af839301a9 0x3cc13d82c907de 0x56400f80170afe)) (q (w 0xc7a06ac21b02c2 0x1bea079c35f0e62 0x35400f8103097e 0x9dc17684088437) (w 0x9ec27281270882 0x13b41768414850b 0x2b41fc83a906ff 0x1bec20e8285850a)))) (q (q (q (w 0x35600b80d50436 0x274c169827f063d 0x5dc0038a410866 0x165426687e70f82) (w 0xacc4c785dd00be 0xb2437840078e7a 0x1e081805f000e 0x1bec20e81750509)) (q (w 0x5c06a84cd000e 0x1b1c0af81e8800f 0x7c00b824f01ab 0x72418f41e9800e) (w 0x17742bd87a10472 0x5c0f480d50437 0x1c00f857f07ee 0x7a6343873681ab))) (q (q (w 0x102c39482a71296 0x614368871f0746 0x12fc3684185849a 0x1c00f818502be) (w 0xdfc577424f81aa 0x237400f83cb161a 0x1074241847f0686 0x1dbc29e88f084ff)) (q (w 0x1054279856503ae 0xa1627284710526 0xea415980ad0185 0x107417680291466) (w 0x9fc061c159050a 0x57c13f42938df6 0x93c14986c70df6 0x1c00b801f01aa))))) (q (q (q (q (w 0x17743d0854081ab 0x115c37882390b2a 0x8e626681750df6 0x15bc2b5802b04e9) (w 0x190c35380e307a6 0xd0c0fb83170566 0x23744c084830896 0x30c20e88ef08fe)) (q (w 0x14bc2bd821b0df6 0xfdc11c8127099a 0xc9c5c440c38afe 0xba411482010506) (w 0xd0c18b864305ae 0x11fc46e89810906 0x1bec196841d11de 0x1c06a80c301c2))) (q (q (w 0xffa003c0170a5e 0x794150401787fa 0x2be400c80c39022 0x1c37740d58f92) (w 0x30e0618af8800f 0x1d1a003c0070de5 0x16542ef89931482 0x7de04f871e81c3)) (q (w 0xf8c3e080ad0db1 0xd5424942018bfe 0x177c2138515087e 0x1ab437d421b88ba) (w 0x802114c0c70de2 0x31c378853f02e6 0xbfc25a4201857a 0x22fc2ab825114b6)))) (q (q (q (w 0x994134842103d6 0x102c0dc8afb011e 0x10ac10086c30172 0x4f415e89110dee) (w 0x13bc52d408f8dea 0x23c114403d807a 0x1654184408f800e 0x15ec1ab42018bbe)) (q (w 0x8e62b782748453 0x5cc0fd85f70241 0x14fc13d83e301a2 0x4040a7424f88ba) (w 0xa5c1dc812f0106 0x1dc03e831e8107 0x1f651a80910126 0x5542b389551539))) (q (q (w 0x9462bd845d106a 0x24c03a807b03b9 0x16fc18784870122 0x15ec031807d063a) (w 0x114034814680f7 0x2ac22e8101001e 0x246080825080fb 0x942049c3b902d2)) (q (w 0x24e0b4809300fa 0x3c33c83730129 0x1ea04ac0750222 0x1dbc16c80950486) (w 0x1ee0b480ab0126 0x47c44a89cb001d 0x14fc13d816d01f6 0x1bc422e84750eee)))))) (q (q (q (q (q (w 0x24c136876e812b 0x1b0c43686b100f6 0x1bc437b808f012a 0x1f52049c007018e) (w 0x43c08586b100a6 0x9441dc80e300fa 0xb4c16f81230122 0x14e0b480c70de2)) (q (w 0x14c59e807b0d61 0x1b0c11486fb057e 0x1bc404982b3049e 0x1c063808f0dee) (w 0x13f418f40538dde 0x164437d407b8fd6 0x23e003805300fb 0x56454f860b0a0d))) (q (q (w 0x179421587c10186 0x117415e80c700a6 0x175a049c08f000e 0x4cc453821901f2) (w 0x179454f85d5063e 0xb4c232852102e6 0x1ccc3e086c70aea 0x23c04980c7057a)) (q (w 0x283a047c00700a6 0x49c197831f06e2 0xa12049c5e509ca 0x60412284fb0ca6) (w 0x3e62f281d6812b 0x14c07c826d0129 0xd2a029c08f000e 0xc7c1b8851f0196)))) (q (q (q (w 0x17940b4842d092a 0x1bc2047c57b08ba 0x1c0298095818e 0x14e13d821e800f) (w 0x2b3a003c0070ddd 0x116408540cb89f6 0xb541198b0481f3 0x9344058aff0f82)) (q (w 0x42e0af82a70076 0xc7a088c9a30df5 0x47e0b581330256 0xf1c0f284790a59) (w 0x2be400c824d0c4e 0x1a44586412b8f92 0x18641a1864b0f12 0x29ac23f8a490906))) (q (q (w 0x51e20e88ef0076 0x2bbc1a2872f0a75 0xbb42b685388303 0x181a10cc4ad094e) (w 0x256210fc41d1086 0xc7a114c84505da 0x1bec3d787eb0572 0x170c23885cb02ea)) (q (w 0x93e00384db093a 0x1c642a1860b0f91 0x172c0ee85f30bde 0x170c07d8471104a) (w 0xeec2bc857f093a 0x136c12786c902ca 0x44331424f800e 0x93c08183f7006a))))) (q (q (q (q (w 0x4600384af0afe 0x5d4127c4570de1 0x1bcc008800709b6 0x1e1c3d984a88023) (w 0x3f62ef80fc84d3 0x21c0c480fb04d1 0xe4558418987c6 0x5040ef84b90073)) (q (w 0xf3425680290476 0xaf405680b302ee 0x1b440b487c915f2 0x15e412680e10cf2) (w 0x62400384db0022 0x136c2e1801108ba 0x1bea0c4c007093a 0x1f340e981ff01ce))) (q (q (w 0xa9c1d482df0826 0x20cc0018001003a 0x93401a881f0e66 0x1c0c484af0172) (w 0xa8401c40018022 0xa411d81df003b 0x5cc20983cd095a 0x10ac4f082290166)) (q (w 0xaf43e486c702ee 0x38437d845515f2 0x31c003857909b6 0x60008011049a) (w 0x263a008c0f91075 0x63c3c040358dd6 0x594407831f02a2 0xb4c23885c10266)))) (q (q (q (w 0xe640d87cd01c6 0x1c01ac0350df5 0x1bcc26f817481c3 0x386000800701c2) (w 0x159410685c31241 0x148c2f2845d132a 0x8a4209879081cf 0x5cc2f286931702)) (q (w 0x2be440f81770d8e 0x31c2c886fb057a 0x426f80e101ce 0x3d42ff4001800e) (w 0x208a070c11d0242 0x9c207ac49d024e 0x152c01581dd04ae 0x137c24e8407024e))) (q (q (w 0x10ec2e581dc81f3 0x1fb418f8467072e 0x127409385f30b86 0x1c00084db0af2) (w 0x136c07a411d8df6 0x1074000800701eb 0x62620e80f48267 0x47637981330239)) (q (w 0xac2099c5791249 0x15e424e84070a96 0x152c2b2860c831f 0x40c741d38af2) (w 0x6241278007023a 0x4763798001000e 0x62622e85df0439 0x6a40318101009d)))))))) (q (q (q (q (q (q (q (w 0x1834158404f8616 0x4740de8006831f 0x5a401581f88353 0xcdc28580f50826) (w 0x136c09384a70952 0x1bec0008007093a 0x3e207ac11d0352 0x15e42898093038a)) (q (w 0x400380f50a46 0x1343044001823a 0x24e00c80bf01d2 0x190a000c0010ddd) (w 0x794115862d0416 0xaf40af8aff0afa 0x3e6002809281eb 0x47631981631041))) (q (q (w 0x58e12682a11409 0x230c099823f1009 0x14642bc8465109a 0x4ce2f2852309be) (w 0xb6c03f823d0441 0x4720d3c527034e 0x43c009883b092e 0x56c118803b010a)) (q (w 0x59408c411d81da 0x2b5416980e3106a 0x11c437a8595159a 0xec41d41198af6) (w 0x1ca446f86a916fa 0x6a605c840b02be 0x2caa08cc1190001 0x29940b280e300a2)))) (q (q (q (w 0x464218894f15aa 0x15fc0d882370352 0xcec0ae41198002 0x20d40b281670d9a) (w 0x15ec23882d301c6 0x1c6c3868acd15aa 0x17c2ca80010232 0x20d40b286c880bf)) (q (w 0x5ec41d84710d52 0xb4c16a80e302f2 0x2b3456a802d0af6 0x1c4c38a849b1296) (w 0x4126859500be 0xbec52a85d280bf 0x2b545a382d301c6 0x1fea08cc57b159a))) (q (q (w 0x1c7c15e8887011a 0x17bc2bd84710232 0x426a857f00be 0x252c477803c82bb) (w 0xaf416089110956 0x57437d870b083a 0x412684d50b46 0xaf43c1403d80be)) (q (w 0xf602f803d0e42 0x38c53283410665 0x1c6456a82370f92 0x17c01e87130e2a) (w 0xf6000857f0362 0xf442b382fb0735 0x94202fc57b07a6 0xb4c071805f0916))))) (q (q (q (q (w 0x11745668ad50232 0x57600084d3007a 0x1c7c3e480ad12c5 0xf8c0d88173013e) (w 0x207c0fb409f8afe 0x40ae809f0d96 0xacc088409f807a 0x5e451280270f92)) (q (w 0x29940168033002a 0x9340cd8ad51296 0x27c35d870d046e 0xf6000803d018e) (w 0x27e2ef81a3084d 0x16f2013c751004d 0x4463d7831f0a12 0x16ec169856b0669))) (q (q (w 0x444292830506be 0x594167882503ba 0xf42bc85cb0fd6 0x44637d80fb0b2a) (w 0x205c2f7808d0de5 0x15fc08885a1110e 0x411b803d0af2 0x6a4361411188e2)) (q (w 0x1bdc37981110002 0x15fc0d88a668223 0x5760008111007a 0x1bec08880fd0079) (w 0x17f4113881a8347 0x2cc16a81230756 0xaf43e488870856 0x9340d182c1046e)))) (q (q (q (w 0x1b320d1c00109aa 0x3f4390815d103e 0x1bc401e81110346 0x1bc201ec0010b46) (w 0x286a088c0010b46 0xf437b415d8a06 0x5641698834807b 0x1ac20d1c7fb1606)) (q (w 0x1654169883502d6 0x215420982188353 0x20d43b7818d0a0a 0xacc0d482e902b2) (w 0x13ac23880fb0346 0x292c11b857b0afe 0x1bec2ca800109aa 0x1ddc02f41a3807a))) (q (q (w 0x68c389847101f6 0x68e00084d50776 0xc142dd856f0595 0x1fac22382b1063e) (w 0x11c42e5813f01a2 0x4fe01e86fb0346 0x57c57682d300e1 0x292c11b86c30d62)) (q (w 0xf409f84d50b2a 0x234a038c6f30002 0x7b446684f5128a 0x68e3ba853706ca) (w 0x68c28684710ba9 0x2bb446f8a6b05a6 0x1c7c2f7815f15fe 0x8dc03887190da2)))))) (q (q (q (q (q (w 0x4fc00084d50afe 0xa1c12a867080e3 0x15c02a81070212 0x198a084c19b14ca) (w 0x172c158818b07ee 0x68e000857f0532 0x11c4038813f007a 0x4fe55f860680e3)) (q (w 0x144400a81170301 0x8dc2e3802d14ca 0x1bd408bc4d51632 0x15ec046841d11de) (w 0x16842bf85ef028e 0x11c4000803d00e2 0x51e0a380708353 0xfe41d48533082d))) (q (q (w 0x2afa0dec4d5083a 0x22f40df82890066 0x13bc1e581970802 0x2d7c23e834d0a2e) (w 0x65e11b841d1406 0xd9430383890379 0x54c13e8abe837b 0x2c640cb81bd1206)) (q (w 0xeec11b88ef011a 0x17bc20e84d50af6 0x401e857f0206 0x6a425780710b42) (w 0xf40d481a3028e 0xadc08b407188e2 0x8dc084408d9606 0x1c603886f28213)))) (q (q (q (w 0x48c0c085a50749 0x1fec17482bf056e 0x237c43482370076 0x17c37a411789aa) (w 0xf8c00084d501f6 0x17a0a3c07108ba 0x183414b405f81f6 0x159c2b7802304ea)) (q (w 0x7ec00788ad0236 0x14fc22e83e301a2 0x1c401e814701f6 0x14a2011c07102da) (w 0xaac015414784da 0x36e06d87b28057 0x2441dc800f0882 0x1254055817705a6))) (q (q (w 0x1b2c368802d011a 0x1c410d857b007a 0x4011829909d6 0xe14084408d8afe) (w 0x1bec08b86f50336 0x426a845d0af6 0x23604680710436 0x3a048c3b9077d)) (q (w 0x18341f381ab0322 0x2ac13682970106 0x42601186c28107 0x1c404680fd0df5) (w 0x9bc0f7886e81fb 0x2a740aa856f0ede 0x1e622e830b00f2 0x3c139818b031d))))) (q (q (q (q (w 0x40403c41538772 0x20c055845d02a6 0x11743588495146a 0xf407e811702b6) (w 0x8c14c808d00e2 0x5a4084857f0002 0x1bdc08886f700e2 0xf620f88ea8047)) (q (w 0x15ec28a835d0311 0x16343338ae280e3 0x183c2e98643017e 0xb4c16a82d71206) (w 0x221c3e481190246 0x8dc2bd824d041e 0x20e2b4814680f3 0x16a011c0230ddd))) (q (q (w 0xb45328a8b002a 0x135411b819b165e 0x5841b6851c80b7 0x299402d8a8b002a) (w 0x8dc0cd8b2f005a 0x4a4022405b89aa 0xc941e1404588d6 0x163c5af83450b5a)) (q (w 0xafc40e84f10aa2 0xa0458f408d846e 0x56c02c88c8817f 0x15c4818a8480b3) (w 0x29e459d830280af 0x66c0cc83ab0e92 0x48c32d82d5046e 0x17f207ec0ed011a)))) (q (q (q (w 0x3f454581bf092e 0x15c076808d0246 0x15c0da84d5046e 0x3b426a8237011a) (w 0xe9c20d82ee80af 0xc059838b0eba 0x23639a86fa8007 0x8c44e89f10df5)) (q (w 0x13b41ad40fd8002 0x14642e0858d0b4e 0x184c32480028213 0xcc0dd8179009a) (w 0x2e0c5328ad50336 0x44646a871e8007 0x1f1401c84f91425 0x1a4c28984d7063e))) (q (q (w 0x219c28d8547014a 0x14644f884710da2 0x8c00080030222 0xe62bd83bb05a6) (w 0x2e40af8b7d0021 0xb5c16a80010072 0x1e840e488da8023 0xe62bd85dd11ee)) (q (w 0x8c07e80110df6 0xcac486401185a6 0x9342558a330582 0x13454940a5857a) (w 0x2e415f8a3c8173 0x29940cd81bb002a 0x28cc1de85ac81fb 0x15c42414117883a))))))) (q (q (q (q (w 0x45c16f88dd08fe 0xb5402686430d16 0x47a026c41d05ae 0x1ae407d824706f6) (w 0x14428981298d96 0x7ac0dd81c1032a 0x260415185ad02b2 0xb4c07e804d057e)) (q (w 0xb5c00880a5083a 0x4011852f05aa 0x2bfc15f804c81fb 0x8c297801101fa) (w 0x1bd423885c081fb 0x134c0268aa30b1a 0x442d0841d01fa 0x416980230a5e))) (q (q (w 0xc0bc87368023 0xb5c16a824d15aa 0x134c0cd81bb002a 0x23437d831114ca) (w 0x4169802308ae 0x6543b440038022 0x7ac12381bb0562 0xafc15185ad0d6a)) (q (w 0xb4c00f804d03be 0xc052841d0022 0x8c29782d505ae 0xd1c270408d8002) (w 0x184405e8099050e 0xcac3fa82ef0ca2 0x16b42a985510036 0x2bfc10f8a331222)))) (q (q (q (w 0x134c02682bf1546 0xc20e80a5011a 0x14bc16a82d70022 0xea2001c0010046) (w 0xa1a008cb431206 0x1c4a00dc2550132 0x17642e0850d0f62 0x2432026c58d0a9e)) (q (w 0x2362d585a90842 0x6ea001c0030de5 0x85c2d540998b5e 0x63413740a585d6) (w 0x104c24683e30532 0x14bc2bf890d0b4e 0xacc15e83770642 0xc7c37d8377014a))) (q (q (w 0x174c2b4858d0b36 0x15ec32a845d1172 0x401185210bca 0x2e43e486fa814b) (w 0x155c00a8a250b22 0x2d1c25b81bb006e 0x146435d8a650336 0x294232899d0a1a)) (w 0x179416982d505ae 0x5600180010046 0x401bc0e71139 0x29637884cd0046)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14228070440),(1,8265096174669039919152),(2,3763374506008939503635),(3,126458065264680),(4,2040039),(5,136901613223976),(6,123709555384467),(8,3837337145229770563589),(9,17593863946245),(10,64077533020062278689882156),(11,53882311630898),(13,2550308883),(14,148568824826228114571734958084),(15,66527433515093),(16,972895731307323525),(17,16107864185),(19,982950083080106754056984248324),(20,14228693133),(21,70125519803913641005326388),(22,62129319518244),(23,623994323909180582197724250245),(26,132506655031420),(27,72846340934459730787377193),(28,1139543211305844788),(29,7583686688),(30,563012082338471968),(31,67707815860217116887875625),(32,139104932839644),(34,120406456541236),(35,37781145733483925388730393),(36,9445768915713873600702),(37,68723637919785),(38,5111776354327586462469474663268393),(39,1040449721154461736),(41,95667779698728),(43,37783396483982539710865433),(44,3837206520499141812241),(45,309521583996816496009446498328),(46,1475883654830077640708),(47,67103352950409801226838057),(49,79723788034088),(50,84121834545192),(52,79723788017704),(53,84121834528808),(54,84122371432488),(55,136905305628891),(56,1139534415280136342),(60,42539799092401318597764998789740175384),(61,1139543212782444750),(62,16175079548),(65,138000320331828),(66,8389091360),(67,8523395679932774555780),(68,959349193935314996),(70,309521886191296826383117172780),(71,1085491219684262013),(72,103366442139700),(73,25389397764957752061501458),(74,123709420413013),(76,72846045241553570681397284),(77,139102516093015),(78,3099426816347825291268),(79,76473413563732299735556256),(80,139103322169557),(81,1121517267924459717),(82,1013426472511938646),(83,12013756469),(84,972895731307413637),(85,14429610036),(95,119989724911367082595393559),(96,3099287203109908037636),(97,562979093164064772),(98,828752501658509364),(99,123703179010133),(100,999887088072663092),(101,72846340875906891807752324),(102,959370085729984564),(103,882795697186939013),(104,10268876852),(106,68723033833504),(108,117108257234996),(109,74356981574026124277620788),(111,14295408692),(112,7969822190145161560104),(114,3099219650765100589062),(115,1085495069049102551),(116,3099332256699643002901),(117,18610956659194675678103867431114129412),(119,26296350424622001954111492),(121,968386082822684822),(122,37783101264014816236077081),(124,252565157411982535481622724629),(132,343044673535470274446204593205080457183284),(133,4169428084750318739481),(134,238718269719232517),(136,8892366589652550778982),(137,7969682573058819375249),(139,110016861775406172570353708),(140,77379443778036095624060969),(142,37783101286532813500391441),(143,918838787857105041),(145,27112497196),(146,1139532216055480524),(147,11073388584),(148,40047658859601077328140557866124902416),(149,37782510923166811989278744),(150,53332421566486),(152,101553901355201108105232400),(153,132506655137832),(157,8486398587000874860689),(158,131956831363177),(159,2535541386516779333806071476174852),(161,16711950551),(163,97868145918004),(166,118211795861637),(171,8265114240753186308192),(174,139103322210509),(177,4611969774343923499012),(186,1044903839536947253),(190,1080990368835772479),(191,563012082338471996),(193,11611185192),(194,76170812822596019779182624),(195,103911432462368),(198,11611185204),(200,11074052148),(201,7969822186296535294004),(206,534855084593248318369779728436),(207,57181517258799),(208,463925193283641369),(210,96218475716648),(211,127005338247208),(214,95668719894569),(216,136351857418281),(218,279247368904425476),(220,563000536660877337),(225,68010194893611054185111712),(227,123709488275508),(229,8560118009300832780328),(230,8560081975006121230376),(231,8560118003803140194344),(232,8560118009300698333224),(233,1085494518688899112),(234,140754468700333),(235,140753663353004),(236,118761551667348),(237,990909028627521670),(241,34087008149526),(242,68723033874464),(243,9076811516241478590662),(244,17114986956724561094761180560468639748),(248,9335160519312356999357),(250,68725651185684),(253,67103352950413652806238343),(256,16980385844),(257,72845824340035836140724360),(258,1842018978986401800),(259,37783101241491870296965164),(260,1794261),(262,77380513806356338425209040),(264,1827020),(265,1139547609352306841),(266,105014568730665),(279,68010047306144916779876404),(280,68722496839697),(284,950362886475251764),(286,97318524297256),(287,132503634845736),(288,8892267480221159063604),(289,97318390079528),(290,132503030833192),(291,132503030603828),(292,132503030603816),(300,689132116713570344),(302,563003285842657312),(303,8523409190178209865781),(304,139103053717710),(307,139096341798996),(309,136905372590270),(310,12684992564),(311,846777896962129972),(313,1130506872912248884),(314,846774597487591476),(315,846777896022474804),(316,846764700742025268),(317,101715093651496),(322,1085485720850038824),(325,102815344263220),(326,101715026550825),(327,136351858229301),(328,136901614051368),(330,16980090932),(331,12685000756),(332,136351858229289),(333,968391028141760564),(334,51682885181459),(335,4094124070),(336,283750968464809988),(337,53330340814865),(338,5192918373956085552022920720220375),(339,29139205824517),(340,16711950549),(342,136904298954967),(343,1022418281489924148),(344,11678351412),(352,562979093835259945),(353,1139529467276443700),(354,1085494518420775117),(355,66498890031595289398247476),(356,139104395911220),(358,990910129817288756),(360,9076811514592278274198),(378,77380329338911752434843838),(380,9445840983753674432564),(382,31133160660864922755940356),(384,56630687506439),(387,9076798001593970188423),(390,8302025742199402209332),(392,16980516916),(393,990910129816936500),(394,136904298405940),(396,1153045214430617745),(397,140754468642868),(401,1013428677844287623),(404,117107988676660),(407,9445818460806594298020),(412,9999646744),(414,828757999954894900),(419,47834259382294),(421,1085491220020060320),(423,9113736524086650372148),(425,139102516609076),(435,436900846203306001),(437,563003284902903825),(439,1139537163924217958),(444,468430990793318422),(445,8892253978219376681096),(446,990910679572750469),(448,131956429430928),(449,16712081592),(450,74357129228999522687541286),(458,38718146905128136527779511311094226996),(461,75566055048614151862140969),(462,8117526774614708133940),(464,8559852246888528388117),(471,70125704383946569150660660),(472,1121517267924459716),(474,132506655047886),(475,1085495068713132084),(480,136905372737751),(483,28412966872742469168177156),(484,1139534963693428788),(485,427891448395448396),(490,1013430326977044532),(491,139104932954332),(499,1130504672546816052),(505,1139528917520515124),(509,950360687451996212),(512,52232909922324),(513,508960088233680921),(514,8523409190731657134287),(515,132506654711860),(518,1153040266292764879),(519,116556286443604),(520,137454054760658),(524,37782363340203724858834988),(529,3542193746401240424526),(530,4612122915425703239705),(532,136903627317288),(534,1153054010859307213),(535,8855509139100526166206),(538,123709890928846),(539,9335047914476721348704),(542,990887585466425396),(544,8560172056894273388596),(553,1576312102623821902),(555,8322211925),(557,120411020501140),(561,9445859002551438655694),(564,140753998930110),(566,136903694426152),(567,123709353820313),(571,139103322202328),(573,9445872500154771120212),(578,999917329072046230),(580,224858516987950),(591,131956831232041),(592,1112490274037334068),(593,77380476948901385064865945),(594,8707908162163903733966),(600,137455463948463),(605,508963937866588197),(606,127007888285736),(608,140754468913388),(609,136905372147764),(611,828746454008995975),(612,77380144830933670420930736),(613,1139547611097366580),(616,139103724904655),(620,1153060609539883249),(621,15638257704),(622,2535528999559530187260511503294468),(623,132506789404712),(626,16175145000),(627,16712015912),(628,136905372803112),(629,1117024664621465641),(633,1085495066699866164),(639,16980517079),(649,16175128742),(661,131406270922927),(673,633899657612350704217367232552),(674,8892262976621531668532),(676,7859236316688711581841),(682,70126183868674899044253736),(687,4169459613795531243565),(688,3320765255824122970156),(702,15053106176229332672544),(704,4161118240),(706,16980582590),(707,139104932790456),(709,9445854489604284416153),(712,16980517089),(713,563003285440167961),(715,131951059804241),(716,1121528813937500373),(719,1121531561642491944),(728,123155504037921),(729,828746454143213701),(730,7969961814928219381896),(731,77380144794854289557946409),(732,53803250067910460447424564),(735,1153053461439013079),(736,9298285040065083850942),(737,1044962122311327951),(738,136905372401704),(739,495453140528119849),(740,8892375573760450822184),(741,1080990919196131503),(744,8486515702584238031054),(746,140753462083774),(755,1139547611097366716),(756,72845824371577529225871400),(757,77379554458500537881444393),(760,132506654711848),(762,68722496970784),(764,74357719596932352993378470),(765,213858904293420),(767,84122438541352),(770,6382978816356022435886),(774,137454457438383),(778,53330475032593),(786,1085458779862777880),(787,26297235827802944074612757),(789,986405429000274068),(794,30829305680793252013326340),(796,8892267487368991350926),(797,9445813951707194065046),(800,222105241501740),(801,224854020571180),(803,65289853454939626171441202),(806,1783494178157273166),(809,71334445664062866655125668),(811,3252551),(813,3318087),(814,140753663410351),(816,222657145061452),(817,127008090284164),(821,3318097),(822,139104060407996),(825,463924093772226582),(826,3763527633344072458260),(827,37783101318059662709833774),(828,15101305038),(829,3318111),(831,50583374045252),(841,16175128711),(842,222108932603936),(844,15053106167432971141196),(850,1153060609338359998),(851,3154378774),(854,16980386007),(861,8486515701484524347494),(864,279247368300470294),(875,136901614051380),(879,9298280511169976664088),(881,122609976647877),(882,1153058408905760952),(903,977398225181523992),(910,9445818456959042052256),(914,119861063303365),(915,1139548160517644476),(921,46733271146521),(924,391835709717291015),(926,16980517052),(927,47830903496724),(933,990910679573217414),(935,4161183766),(936,1787975784867209222),(938,999917878962176150),(939,14430150809),(940,7674638264415596716168),(943,10268893316),(944,140753663287468),(945,119305065365528),(951,1564844),(952,126457864577158),(956,1139531663681945745),(959,855768051907453070),(960,10402971780),(962,123709488275606),(964,3320765255823988736044),(971,5030592243528567713122289458528404),(972,132506252386457),(975,14832804046),(976,139104395911375),(981,123709488152729),(982,9335052421375286984858),(983,16980353230),(986,139103322153148),(991,62126568054816),(992,4026966036),(994,127558517137613),(996,8389042196),(998,4161183782),(1000,1153060609338491102),(1001,10133946421),(1008,563003286044147789),(1011,4026966052),(1012,563009333156831302),(1013,16980336855),(1022,959356890315292805),(1028,1153058409375523029),(1029,53330475188249),(1030,563003283896442905),(1031,16845750444),(1032,68723637919776),(1036,51682885550105),(1037,3557081110),(1038,68727664943149),(1039,68725181423641),(1040,218254266122244),(1045,563017029335531597),(1048,84122438606985),(1051,136904298954968),(1052,563003285439946777),(1053,217707194990636),(1059,141303955292272),(1062,135255903944891),(1065,62128917037073),(1066,1139548159443697837),(1069,1837530776884428881),(1072,122610378350624),(1073,563003286044188704),(1078,62126433706001),(1085,1121528813534683332),(1087,9187586561773334364313),(1091,563012079989465129),(1092,563017031214342189),(1093,5313225305310689402912),(1102,126451958226985),(1116,9445840983753674440876),(1120,131949516365865),(1121,1153054011261960364),(1123,1153056759436656812),(1125,139104127500494),(1131,140754468659390),(1134,563003285440143392),(1139,14967038156),(1140,47832111587335),(1142,139104395993301),(1143,8389361723),(1144,1126030763626258622),(1147,1139543211775811774),(1148,468430990793490473),(1149,1013428677710028948),(1150,68725651152941),(1152,990910129816895621),(1158,4132561606655657492524),(1159,103909553512473),(1164,1085487370991141009),(1167,7674638256168252850309),(1173,1121517267924459668),(1176,9076798001593969074199),(1179,77380476935390587122335950),(1180,77380587588827933520355534),(1182,139104395894989),(1183,1153058960071073967),(1189,6912622639),(1193,1153058408234418329),(1194,15436669071),(1195,4990042280206309504203040901742740),(1197,116561924366471),(1204,56630687973383),(1215,563003285842878496),(1217,1126035162276708530),(1218,990910679573217413),(1219,53327991848980),(1220,16712081624),(1223,16980517084),(1226,1153058959735447774),(1230,140753462108350),(1232,51682885648391),(1244,1040450275608510671),(1250,1139545961830007004),(1251,136904768757976),(1252,9076798002144061571207),(1254,1121518367436087431),(1255,9076838537839242788999),(1257,1139543212446990500),(1266,139102651064473),(1268,1130525566757953671),(1272,139104396042430),(1277,1135039063399170237),(1282,68723033915428),(1286,12684009508),(1294,139104060448981),(1299,8264825944944012353545),(1306,123709689569425),(1308,9076838540037728886919),(1309,47834259144711),(1311,563003835598651442),(1312,140754468946125),(1317,9335178463333262827537),(1323,74357719556396108056346774),(1324,136904768757944),(1329,123709488275664),(1330,544992182982221832),(1333,508960089911697440),(1336,1130524467044843668),(1340,47833453633555),(1345,37782068160772245918105604),(1349,5838782483),(1357,1139548160517742780),(1359,9445818456959444689056),(1364,1121515609998917656),(1370,222105375678496),(1371,495453140527923222),(1377,8744770122914773704864),(1378,47832916992025),(1382,56629010014249),(1386,56628405936150),(1389,1153058959534121150),(1390,116561924366485),(1391,47830433603591),(1397,68723637919792),(1398,53330475089945),(1400,56629009915926),(1404,8389042212),(1407,53330340872217),(1410,2089231806240791149269436493635588),(1411,255033179472752825838554259477),(1436,98531291680769657035685929),(1438,62126567923729),(1446,52232909922372),(1457,47834460495897),(1465,12027628455864977121286),(1472,16175128774),(1473,46732801286149),(1476,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17942bd845d1171 0x6ec0bc82b08173 0x197446186bb0336 0x540ef80b908ca) (w 0xc06385e5014a 0xe011800105a6 0x27c401c8acd0221 0x400180230df6)) (q (w 0xcc1c2813e802b 0x10740088a650336 0x4a405588308067 0xcc08486cb0d72) (w 0x185420e8011036a 0x5642bd802315da 0x5415e85a105d2 0xe6001800105ca))) (q (q (w 0x143417d80e314ad 0x66c2e388f90512 0x34414c40b98af6 0x2640bb827504de) (w 0x2e438985c10ad2 0xacc011857f0072 0xb9400a82bd0b42 0x5623880030002)) (q (w 0xacc01cc73d0045 0x18e204cc00305ca 0x11422481490662 0x1d40688141026e) (w 0x1d636586b90ede 0x2e628986930429 0x15ec011803300ea 0x1bec15e861502b2)))) (q (q (q (w 0xb941598aed0072 0x11c4001800105d2 0x1bec20e8011036a 0xb9415980150072) (w 0x1c62019c0030002 0x9d203ac5b70bba 0xa0c0dd824b02ee 0x34451340bd8336)) (q (w 0x29940cd80bd0512 0x2f405c8712817b 0xaf415982e9002a 0x4172802300ea) (w 0x20c200ac0330006 0xce1bd807704f2 0x112408f82db0879 0x6d402280e30066))) (q (q (w 0xaf4008824701a2 0x1ad404c86fb083a 0x18540ac82b30d8e 0x1c2417482e515da) (w 0xc0118001002a 0xe437d4011803e 0xc17282b3057e 0x93416040118022)) (q (w 0x15ec2f282f4802b 0x11742f28a9f08ba 0xcc05c86f48067 0x56401185e50bd6) (w 0xc000801105d2 0xe62c880228067 0x143428c85c70d75 0x9d204cc0010046))))) (q (q (q (q (w 0x92c0bb86c701a2 0xa2414181bb020e 0x1aea05eca650336 0x17942ea80bd0172) (w 0xe437d8aeb0046 0x7c17282e90566 0x4400080330132 0x4600884650006)) (q (w 0x2019c0350045 0x20ac4864035913a 0x154c2ac80399712 0x6540d6828303fe) (w 0xafc29785130d26 0x65437d829f083a 0xacc01a85130e7a 0x1bcc001802305ca))) (q (q (w 0x292001c0010022 0xe0018011018e 0x4647b8861131d 0x45c17188dd0261) (w 0x19042fd866b0d16 0x1e0201ac41d11de 0x5ac0a885b30062 0x11c435e8185004e)) (q (w 0xb7407180111076 0x2b5416982d505c2 0x89411a8023159a 0x6c45c18003045a) (w 0x1c7a008c57f0002 0x46011801109fe 0x8c00882c90df5 0x1b1c09a87968023)))) (q (q (q (w 0x1f0439980e3015a 0x7c2bf81b115aa 0x1cf44c783110566 0x1c2c37d80230002) (w 0x401180750022 0x89401a4011803e 0x9e20e88fd046a 0x4011852f0006)) (q (w 0x156412980388063 0x11c402640358aa6 0xb4c16a82dd011a 0xe6116857b0b42) (w 0xd2412984190069 0xe42e388f90506 0x1c24116819f0336 0x7c00880310e26))) (q (q (w 0x400180230a5e 0x1cf450682c88023 0x9c22b871f0e16 0xc269852f036e) (w 0x4437980010046 0x8c29780270066 0x637980010006 0x46000807d0045)) (q (w 0x8c0018223011d 0x2001c0010022 0x63778003012a 0xb5c16a82bd008d) (w 0x151403382028007 0x198422783668023 0x48c41d80bf025a 0x18541b582b705ae)))))) (q (q (q (q (q (w 0x5842fa82350546 0x8e3ab8000803f 0x1de2013c0e915f1 0x7a44c34031815a) (w 0xce0af824d1296 0xaec15a82a7160a 0x1b0c085894b02be 0x93437b86f30dea)) (q (w 0x14aa01cc023006b 0x10f41048727066e 0x16541f980df052a 0xb4c2ec8047888a) (w 0x165452586b10af6 0x1dba026c6f70002 0x14d428688f110aa 0x120c209866d09da))) (q (q (w 0x2033c6f70b2a 0xeb41e44047808e 0x11c478876f10aa 0x19c29884b50932) (w 0x38c3aa83d905f6 0x2bb42c082b30d82 0x57c358804d1016 0x1bdc37a86c31496)) (q (w 0x42ca83910af6 0x8c2bf85ef0072 0xe63798471027a 0x3a013c0270f91) (w 0x1b02023c06300d2 0xd642c0848501c6 0x449c87d1009a 0x4f4238815f0af6)))) (q (q (q (w 0xcfc39282cc809b 0x120c240841308a6 0x9d2033c3bb0002 0x97409382b301be) (w 0x190c33d806710b6 0x15a42c6881d0246 0x416982d50ba6 0x1bec01d84710af6)) (q (w 0x4ec31d40678dee 0x1ac4071816707b2 0x2bb442981e30446 0x57c238804d00ce) (w 0x15ec37b86c3006a 0xe42df80010722 0x271201ac6f30046 0x15ec49e87a1024a))) (q (q (w 0x1a43c081388073 0xdec221807700c6 0x247c007404d8492 0xdd4040810101fe) (w 0xb4c026831f01e6 0x16c401382090492 0x1f2406a80ad02b2 0xe41cf80230da2)) (q (w 0x482011c001006a 0x67400781350042 0x36413d89c904b2 0xe442bd83df0626) (w 0x8242f4831e8043 0x8436140278002 0xca010c0010046 0x57c15387c1056a))))) (q (q (q (q (w 0x79415381628047 0xce0af86fb101a 0x8842ec8639101d 0x65428f83750102) (w 0x1d3c40d831f05a6 0x16c40828249009a 0x2d410480c302b2 0xcc38c87c9015a)) (q (w 0xd42bd80010072 0xa12010c0210206 0x732026c00f05ee 0x132031c12709ca) (w 0x15ec0558027060e 0x8401a80010722 0x9e14d800e8043 0x15ec0f3835114c5))) (q (q (w 0xd41ed83910ba2 0x9844c240358002 0xe441ef80871372 0x1f0415981da809b) (w 0x13c0d384450062 0x1b243668a4b0d56 0xc2027c0010b2a 0xa9c02e86b10c1a)) (q (w 0x1bdc2ca815f1496 0xc60008261006a 0x10bc1ec82d30fa5 0x15ec0188525060a) (w 0x4026804f0722 0x21a018c6f3006a 0x401a83df097a 0x231c0ef80f8809b)))) (q (q (q (w 0x2be415e87c10b96 0x12bc000839f0da2 0xcc027c57f0bde 0xc4026857b006a) (w 0x2044082874e8067 0x172c46381df0542 0x1c6457c87c9016a 0x15ec026804f0066)) (q (w 0x15fc01885ef006a 0xc7c28184a48063 0x9844c180a70f5a 0x72a019c49d0b2a) (w 0x7740c184a703e6 0xa3c007898304b6 0xf7c18585270b9a 0x6543aa83d9098a))) (q (q (w 0x15fc3a787cd01c6 0x425e83910af6 0x17bc2a182d3093a 0x133424e85c30066) (w 0xe442bd857f0062 0x17e2018c001006a 0x1d3c40d82d3032a 0x149418283d901c6)) (q (w 0xce00083910af6 0xf6c00084bd0cc5 0xc60008031006a 0xb3400782f3063d) (w 0x273c05582090f3e 0xc401a83910af6 0x90c045404d8002 0x3c1c0806900e6))))))) (q (q (q (q (q (q (w 0x52c3b780ff06c2 0xf642928307028a 0x1494217857b060a 0x401a8391009a) (w 0xc8c202822e809b 0xc4026839107b6 0x772018c001006a 0x15ec0e9884d0be2)) (q (w 0x8601080310a32 0x167411f84e50991 0xe442e8851f0b9e 0xd62f2857b07b6) (w 0x8401a84df01cd 0xe6a010c0010062 0x1bd42bd8ad51262 0x227400083910b2a))) (q (q (w 0x1b32018c6fb0042 0xaf4201403580f2 0x227408c86f4809b 0x16842bf85ef0042) (w 0x35c05440318062 0x41ef8087009f 0x273c0ed405d8062 0x292c57f86b10566)) (q (w 0x165413086c3046e 0xcc1c8857b0df6 0x8400088c100ba 0xc637986f70062) (w 0x15fc2f7804d0069 0x17401885a1073e 0xce01080011182 0x1b34001c0030095)))) (q (q (q (w 0xc402e80210066 0xcc00186c88067 0xc6010805d0062 0x401880390df5) (w 0x3dc027800e8067 0x15ec1ef83d31392 0x189201ac0010722 0x24c00d81950336)) (q (w 0x41cf8af90f92 0xc40108035002a 0xc010401b8066 0xd4a00dc0330036) (w 0x1bec3ab80318532 0x6c01080010afe 0x43ab86c28067 0x37c13985d28073))) (q (q (w 0x2bb457f82d30566 0x40c14c86f7046e 0x42bf85ef0072 0xcc2d0801b0af6) (w 0x15140a640398042 0x10c1bd404f82ce 0x40418383d9063e 0x9a021c04f001e)) (q (w 0xf7c1e989c901ee 0x9e00083910af6 0x13e11a80590c29 0x15ec12381670085) (w 0x10e10480ab0722 0xb4c44e82730b81 0xa8c30a804f0566 0xa6406f80430d62))))) (q (q (q (q (w 0xe42d080010afe 0xcc00d80270d86 0x15fc018401b8042 0x6e00d86f2804f) (w 0x8426680371181 0xde437a40338036 0xca41d98435080a 0xd436186fb0006)) (q (w 0xf6c1c883230042 0x79c17d878501c6 0x400d80a10af6 0xdea00dc4710066) (w 0xb1444e402182e2 0x165452088e68067 0x104c01ac0410bb6 0xe60b285b4806f))) (q (q (w 0x10620980350df1 0xe6148806d0071 0x10e3d0807b07ad 0x1acc3628aa90071) (w 0xe61dd816102be 0x1b3c38780d30765 0x16626d84a6809f 0x104c02ec0a30761)) (q (w 0x8cc00c8b0480cf 0x252c3f387c905aa 0x93415e880d05d6 0xb9c0be86c480d3) (w 0x103c15e800900d2 0x19c20e87030072 0x19e02086fb0df2 0x1b649580ad0f91)))) (q (q (q (w 0x159428087c50a99 0x9ac23485d3063e 0x91440885e105a6 0x13a42bb847103ae) (w 0x104c03685e10072 0xe637c8067083a 0x13ec0c186530959 0x13a4159806d848a)) (q (w 0x202438381d70e66 0x1ce274852f108e 0x1cc36f858b0da1 0xe4274852f108e) (w 0xe602086f900ce 0xe441dd8003009d 0xa341c140418e0a 0x10402e86ee809f))) (q (q (w 0xe601c8413083a 0xe420980350df5 0x11c402f40358df2 0x1061f289888073) (w 0x17e02e83c10dfd 0x123420682a508c5 0xf842f1806f08ba 0x17c004805d0dfe)) (q (w 0x1b2202ec0350826 0x17401b86fb103e 0xf9401f4037806a 0xde01a80370852) (w 0xde01b84130559 0xe4420983230e95 0xdc38b870507b6 0x10b418f403f806a)))))) (q (q (q (q (q (w 0x1760b4834b0bca 0xfc356881f0e45 0xdc01a87170d9e 0xb442ae8410807f) (w 0x1f24391405f872e 0x53c056812f1536 0x1dc44aa81fb13d2 0x17c18f8ac304be)) (q (w 0x1eac07d848f0386 0xfc0b983e308be 0xd401b87170826 0xde2b287c4806b) (w 0xfe4ab83990225 0x1dba02fc1b90e31 0x235c26080678a0a 0x1be4039c5db0aee))) (q (q (w 0x1de273817480eb 0x17a03cc8390df5 0x17e36486ff00e6 0x1b0c377807300f1) (w 0xf741f0805f07ba 0x160a02fc6f9006a 0x15dc2ed807b89ce 0x20602f86f900fb)) (q (w 0x1bd2043c0dd0151 0x1b0c0af800900d2 0x17c03e86fb0dee 0x134361407d8df2) (w 0x1f403a86fb0dee 0x55c27389c6809b 0x1d637c805f009a 0x271c03ec1b90dfd)))) (q (q (q (w 0x178c03d408b89ce 0x1d42bb808b0d92 0x1be401a80810df6 0x55a03ac04d00be) (w 0x1bec03e804d00be 0x1be401a86c900e6 0xa34372404d809a 0x1be403a804d0bc6)) (q (w 0x13421486f8809b 0x16542ed84a280bf 0x3ec01f407587ca 0xa8c05686b902ca) (w 0x1c4c38f82bd03ea 0xe624f8038807f 0xf942bb8075007e 0x454038403f8012))) (q (q (w 0x221c37d4071813e 0x1244a982d300e2 0x2401f845d0bc6 0xe438d403f87ca) (w 0xd401f83e50012 0xd602f86f9009a 0xe60eb890f00d9 0x1bba01fc3c10d91)) (q (w 0xf744c4404980f2 0x179c27b81f0809b 0x124274804d0aee 0x1be401a804f009a) (w 0x138c2f080388093 0xe0c14683c10dfe 0x1be401a8049009a 0x1e843d780428073))))) (q (q (q (q (w 0x10c0ba86d08087 0x13c274804d0d8a 0xd437c8039007e 0xd637c80350082) (w 0x17201cc49d00b1 0x203a01fc4390412 0x14943c485d903fe 0x1a92020c579067e)) (q (w 0xaf455a40438bba 0x3600685fe8093 0x13ec0d7895b0959 0x13627285c90306) (w 0x1bd2027c32f0195 0x1dbc2c240598012 0x1be422285db03aa 0x594070405d8df6))) (q (q (w 0x1304033858480bf 0x17438385730bb6 0xd437c86f108ae 0x34c148805e80bb) (w 0x19e0af806880bf 0x17403380590df1 0x1d8a02cc6f70de6 0x1b0a033c059073e)) (q (w 0x16437c806700be 0x5fc330804880bf 0x11e41034049857a 0x8dc22680150092) (w 0x268407283c28093 0x15841b487e080d3 0x1f243f38069071a 0xc7c19f8049002a)))) (q (q (q (w 0x116c11b82bd03b2 0x17437886c301a6 0xe7c02c80350de6 0x12637b805f00ce) (w 0x12602482a90df1 0x12437c80770ddd 0x3ba02cc6f300ba 0x2ec05982bd002a)) (q (w 0x164377841d03ea 0x17401a86f30de2 0xd437840598092 0x207c02486ee80bf) (w 0xfb4236406780ba 0x12437c86c500d3 0x1b2a036c06700b2 0xc7a034c00900d2))) (q (q (w 0x124c19f8937006e 0x19fa01bc4130c9a 0x2427380370742 0x1f243a8806f0ae6) (w 0x25a40b484650bc6 0x19c0368069070e 0x1be402e805900be 0x19e419f8206806f)) (q (w 0xfb400a88370826 0x3ba034c2370d8a 0x543e480b30176 0xd43788069057a) (w 0x12402c803700ce 0x17201bc6f900ba 0xdc37b4049903e 0xb4c1088042806f)))))))) (q (q (q (q (q (q (q (w 0x15cc37d893d158a 0x10e02f86f9006e 0x10c383857309b1 0x22e2021c6f9006e) (w 0x2064225844f0c0a 0x16618f832105fa 0xb4c16b826b0412 0x57c408808512fe)) (q (w 0x2d405786f30dea 0x2401b85730f92 0x16202ec05f0df2 0xb4c16b826b08d2) (w 0x2144bf80b5015e 0x57c4c385731022 0x10c02e87010dfe 0x2402f80ed006e))) (q (q (w 0x13a42cc40438df2 0x10c37786f9006e 0xdc37c85e10092 0xc7c392887a8087) (w 0x1be41c180368093 0x40c0218059851a 0x1262b280488087 0x1d8c37c8989006d)) (q (w 0xfb44c440438086 0x1be4271817480bb 0xd43788457006e 0x9425640358086) (w 0x60c27d804d009e 0x10b432e88c7048a 0x17b41cf857308ca 0xdc01a86f309d2)))) (q (q (q (w 0x9602186f90012 0xdc37c805d00b1 0x9601a86f3004a 0x9201ac36f0e3d) (w 0x6c36340378036 0x13600d870a8087 0x1c22027c39f0001 0x119401f40598036)) (q (w 0x1761268b06807f 0x24043718307001d 0x17202fc3910e4a 0x9344a582bb056a) (w 0x78416a805c80cf 0x19c17582e70fce 0x9344a5815f0046 0x19e11e87588047))) (q (q (w 0x6c034c2670de1 0x94027806d804a 0x6c378404f8df6 0x3aa038c02500df) (w 0xa9c16a80af01ea 0x79440682bd0cea 0x1d6027807102be 0x1d203bc41f0d31)) (q (w 0x154451d40238046 0x9340b186351112 0x143c211407585ae 0x1742af84bb002e) (w 0x2bc03a84cf0342 0xb5c40d810d09ba 0x3b45b187c905aa 0xaf41268af9158a))))) (q (q (q (q (w 0xfc37b4017804a 0x1bcc012800100bb 0x1c40278023002e 0xe361804f0006) (w 0x97a00bc20d1329 0x92011c00302e6 0x118400b404f809a 0x136c1da85e506e2)) (q (w 0x13c011870b0e1a 0x77c002801c802f 0x5dc00c80390a16 0x1f0405688fb0fce) (w 0xc1f485a1057a 0x11dc4654005849a 0x143888a1d09a2 0x94385800107d2))) (q (q (w 0x5e00b852f0006 0x9400b80230099 0x46a00bc02500b2 0x4cc002400d801a) (w 0x9404d86fb0de6 0x160128001002e 0xbdc0b6875f0019 0x9343e48647015a)) (q (w 0x1aec1f48035057a 0x1bcc1dd8025000a 0x4aa002c003002e 0x189a006c0030206) (w 0x3437d40178976 0x12bc002800d873e 0x9403780250136 0x98c0728264800b)))) (q (q (q (w 0x93407880030206 0xc08183c6803b 0x93413282630032 0x9400280008033) (w 0x9404d800c800b 0x179400b86f6801b 0x40c247849106c6 0x5b43e483e9073e)) (q (w 0x2be421c84650006 0x1c7421a8490802f 0x119400b813d0bca 0xc1f4800502da) (w 0x9404d86fb004a 0x94037800d0de6 0x160128005000e 0x1e1cf80690df5))) (q (q (w 0x3a006c025006e 0x24c04b88310ffa 0x1f9c35a8177098e 0x34c15e87c90546) (w 0xe7c01b80030206 0xf1200bc005002a 0x206c04e81b31672 0x5ec32d844f15aa)) (q (w 0x2814091801901ca 0x40c02582bd0f92 0x93447480150006 0x140d88017000a) (w 0x942bf839f001a 0x3423786f2801b 0x142bf80030362 0xe0128001004a)))))) (q (q (q (q (q (w 0x363158549063d 0x206a00ac39f00d9 0x144c0ca82bd003a 0x1c41cf88c1113a) (w 0x9400180150df6 0xe0128001000a 0x1600389e50df5 0x1be41f586d70b0d)) (q (w 0x1637d80050006 0x10a003c1470561 0x5600286fb0136 0x274c1fa856b0585) (w 0x49c00288ed09ca 0xc37d857f0036 0xa5411c82c2802f 0x11d41fa800301be))) (q (q (w 0x1ad200ec57f0033 0x11ec436831f0632 0x1ed42ef815d0566 0xe7c00e8709086e) (w 0xc04d870d024e 0x5437d8005002e 0xc01340158036 0x9d42b1805e802f)) (q (w 0x1fac22280df07e6 0x5a00dc003019a 0x5600a86fb000a 0x167a00bc0ab001d) (w 0x6a00ec0030016 0xa5437d8003024e 0xc200dc0030df6 0xc00d86fb000a)))) (q (q (q (w 0x6c1ee82c28037 0x6e00186fb0722 0x1c8c00d80050031 0x660018015024e) (w 0x1c8c00c82010e2d 0x1c8a00cc003002a 0x5400c80050062 0x176c18d40058006)) (q (w 0x1600186fb000a 0xe7200ac0030111 0x82425887250f3e 0xf9c1fd84a100a6) (w 0xc06c827b024e 0x90401089188033 0x1d7c00a800f00c2 0x59406c82470022))) (q (q (w 0x1fa2008c0030412 0x844486804105f6 0xdac1da84071702 0xafc15b82d305ae) (w 0x18540b0889d0066 0x44358801f0546 0x1410483bb0a5e 0xb6c56d40118006)) (q (w 0x1e7c14b8a710a4e 0xc104800d0e4a 0x173c041876e801b 0x342398525085e) (w 0x16c35886f50af2 0x23042f786f7003e 0x3642d081650022 0x1400c806f08ea))))) (q (q (q (q (w 0xbdc017400d8006 0x1440b6811b0ebe 0xb453284eb02ee 0xfa406c85a1095e) (w 0xc00286f7046e 0x15bc51c80068023 0x10e4186837d058e 0x3641f488fb063e)) (q (w 0xc2bc849d07aa 0x1bcc3cc80110dea 0x1b0c37c8019001a 0x10f40238066800f) (w 0x119406f84390192 0x8fa006c00302de 0xc09380630516 0x30454581950dee))) (q (q (w 0x4c056805115be 0xe7c0af8987021e 0xc003806f01da 0x122434a40118de6) (w 0xe3c1a3857d0cc2 0x43c0098adf0182 0x57c4c3803b007a 0xe7c00180ed025a)) (q (w 0x44003806f000a 0x71c37840118de6 0x15b41db40158006 0x6e02e80108033) (w 0x361048a350019 0xd1c2598a3f08a1 0xe3c545829d14f2 0x2cf4091867b0182)))) (q (q (q (w 0x4c39f82310602 0x47400180ed02b6 0x21b415982750496 0xe7c06f800d0d62) (w 0x14093800308ea 0x4400d8003002a 0x2dca006c6f9000e 0xe3c5458a79068e)) (q (w 0x20ec07686571042 0x21400987390bea 0x4600280ed0d4e 0x440af803f0de5) (w 0x4c02b86f68027 0x1bc008815f000a 0x1e37c800d000e 0x3600180df028d))) (q (q (w 0x76447389cd002d 0xc003808701be 0x1282008c00707ba 0x49c005801d01be) (w 0x1bc2009c003000e 0x2c2e240118022 0x129a00ac003000e 0x110415782f113f6)) (q (w 0x37c00180050b42 0x3200ac3af002a 0xc00384e30032 0x1d84024893e801b) (w 0x1784104800d0562 0x52006c003000e 0x2c2738013024e 0x2bc2009c003000e))))))) (q (q (q (q (q (w 0xa8c358401581da 0x15cc43f83950326 0xe7c36180d90dae 0x1c00980050006) (w 0x1bcc1548006802f 0x15cc0064017802e 0x1d8c00b400d800e 0x5e003857f073e)) (q (w 0x6603b848905d5 0x16b4241848910b5 0x1efc16b86770032 0x21437b82370ce6) (w 0x3b4002815f12fe 0x440098017001a 0x1415486f2800b 0x1c00486f5000e))) (q (q (w 0x3c0358554800b 0x73c0d2833c800f 0x1e062800700ca 0x3600280010df1) (w 0x51a000c0050001 0x4600183b70ada 0x130a009c6d70425 0x1bdc361800d0006)) (q (w 0x142658706802f 0xac13b40198006 0x2bb411181fc8037 0x15942e982d305f2) (w 0x13ec27983b70052 0x211c23881d7031a 0x1bc42bb800509c6 0x5c001801908ae)))) (q (q (q (w 0x143774019801a 0xbb42b685b8803b 0x75c0c684f3076e 0x744c485e107e2) (w 0x14271810308ea 0x3400b80190006 0x1400d40178dee 0x4c36140198006)) (q (w 0x3437d84570de2 0x1a009c003003a 0x139c00581270012 0x1e3618003001a) (w 0x222c26381870121 0x1b0c00186d70672 0x5c0068013000e 0x139c00c4007803a))) (q (q (w 0x4e00181270016 0x1bec22b80730de1 0x33a00cc01d001a 0x344022819101b6) (w 0x1d7c3bf401b8006 0x1dbc03f801b001e 0x131c048826d052e 0x15cc358800301a2)) (q (w 0x1c0b0800d0dae 0x11c0e840078006 0xa5c1f8823d0156 0x139c009834f0b12) (w 0xc00281270016 0x1e00386c2801f 0xacc007886d0d65 0x1423a81030026))))) (q (q (q (q (w 0x6e0068007002e 0x40c007886d0d79 0x11d400982950566 0x165c2c940138006) (w 0x14bc23a8013001e 0x3400380170206 0x154102400f8036 0x2c41778a830ca2)) (q (w 0xf2c2008b4d016e 0x218c535848306ca 0x640af841d084a 0x1c00b800f0dde) (w 0xc1584007800a 0x4e0018314801f 0x2a00bc00309e5 0x1c37940038006))) (q (q (w 0x3e32e800e8017 0x3c00b8add0021 0x138c2328005085a 0x2c00086f90bda) (w 0x4c37c40018dee 0x296437940058d86 0x3400184e7000e 0x340a1800a8007)) (q (w 0x1c00286f2801f 0x2ada002c00d0afe 0x54169899d0a1a 0x127c0cd86f101da) (w 0x3c00285e30a5e 0x2c00080030012 0x3400486f5001a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h96 h100 h114 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1130 21),(R u37 Z2287 37),Z3327⟩,⟨(R u79 Z335 79),(R u27 Z1358 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3765⟩,⟨(R u79 Z556 79),Z1785,Z2795,Z4117⟩,⟨Z920,(R Z2062 u100 100),Z3097,Z920⟩⟩,⟨⟨(R u65 Z63 65),Z1180,Z2346,Z3473⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),(R u114 Z2583 114),Z3867⟩,⟨Z617,Z1905,(R u127 Z2841 127),Z4163⟩,⟨(R u27 Z956 27),Z2135,Z3158,(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z117 65),Z1218,Z2372,Z3524⟩,⟨(R Z484 u14 14),Z1518,Z2639,Z3923⟩,⟨(R u78 Z723 78),(R u37 Z1959 37),Z2900,(R u78 Z723 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3239 127),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z172,Z1305,(R u127 Z2416 127),Z3663⟩,⟨Z505,(R u32 Z1614 32),Z2682,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u32 Z797 32),Z2009,(R u121 Z2937 121),(R u32 Z797 32)⟩,⟨(R u21 Z1077 21),Z2255,(R u127 Z3295 127),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R u101 Z2310 101),Z3412⟩,⟨(R Z376 u136 136),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2479,Z3774⟩,⟨Z576,Z1810,Z2799,Z4124⟩,⟨(R u114 Z925 114),(R u57 Z2070 57),(R Z3102 u122 122),(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1190 32),Z2356,Z3493⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),(R (R u114 Z2591 114) u122 122),Z3872⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1910 37),Z2851,(R u79 (R u78 Z648 78) 79)⟩,⟨Z972,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190),Z972⟩⟩,⟨⟨(R u65 Z128 65),Z1227,Z2376,Z3632⟩,⟨(R u78 Z491 78),(R u78 Z1543 78),Z2645,Z3931⟩,⟨(R u79 Z764 79),(R u37 Z1970 37),Z2909,(R u79 Z764 79)⟩,⟨Z1036,Z2201,(R u127 Z3246 127),Z1036⟩⟩,⟨⟨Z179,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3670⟩,⟨(R u27 Z520 27),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2691,Z4043⟩,⟨(R u79 (R u78 Z807 78) 79),Z2025,(R u121 Z2941 121),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1082 21),Z2262,Z3302,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1158 85),Z2325,Z3420⟩,⟨Z403,Z1440,Z2484,Z3817⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1873 37),Z2813,Z4131⟩,⟨(R u114 Z929 114),(R u121 Z2093 121),(R u57 Z3112 57),(R u114 Z929 114)⟩⟩,⟨⟨Z88,(R u32 Z1196 32),(R u78 Z2362 78),Z3500⟩,⟨Z463,Z1496,Z2607,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u78 Z705 78),(R u101 Z1933 101),Z2869,(R u78 Z705 78)⟩,⟨Z989,(R Z2164 u122 122),Z3192,Z989⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R (R Z2406 u15 15) u63 63),Z3641⟩,⟨(R u78 Z497 78),(R Z1548 u96 96),Z2654,Z3938⟩,⟨(R u79 Z773 79),(R u101 Z1985 101),(R u57 Z2924 57),(R u79 Z773 79)⟩,⟨Z1041,Z2218,(R u127 Z3259 127),Z1041⟩⟩,⟨⟨(R u78 Z284 78),Z1328,(R u127 (R u79 Z2427 79) 127),Z3746⟩,⟨(R u27 Z532 27),(R u114 Z1755 114),Z2768,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u78 Z814 78),Z2045,(R (R u121 Z2945 121) u122 122),(R u78 Z814 78)⟩,⟨(R u85 Z1104 85),(R Z2271 u100 100),Z3317,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1168 85),Z2335,Z3441⟩,⟨(R u1 Z408 1),(R (R Z1445 u91 91) u96 96),Z2488,Z3824⟩,⟨Z612,(R u101 Z1889 101),(R u127 Z2837 127),Z4139⟩,⟨(R u27 Z944 27),(R u121 Z2106 121),(R u121 Z3138 121),(R u27 Z944 27)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1202 32),(R u78 Z2368 78),Z3517⟩,⟨Z475,Z1507,(R (R Z2618 u59 59) u179 179),Z3911⟩,⟨(R u78 Z719 78),(R u101 Z1938 101),(R (R Z2884 u64 64) u184 184),(R u78 Z719 78)⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z2169 u122 122),(R Z3206 u122 122),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z158,(R u121 Z1271 121),(R u79 Z2412 79),Z3647⟩,⟨Z501,(R u127 (R u79 Z1595 79) 127),(R u114 Z2675 114),Z4025⟩,⟨Z777,(R u101 Z1996 101),(R u57 Z2928 57),Z777⟩,⟨(R u85 Z1062 85),Z2222,(R u127 Z3263 127),(R u85 Z1062 85)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1339 u122 122),Z2439,Z3754⟩,⟨(R u79 Z543 79),(R (R Z1760 u97 97) u100 100),(R u114 Z2791 114),(R (R Z4111 u36 36) u100 100)⟩,⟨Z894,Z2052,(R u127 (R u121 Z3036 121) 127),Z894⟩,⟨(R u85 Z1111 85),Z2276,Z3322,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1131 21),(R u37 Z2290 37),Z3328⟩,⟨(R u79 Z343 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3767⟩,⟨Z565,(R (R Z1788 u33 33) u36 36),(R u114 Z2796 114),Z4120⟩,⟨(R u114 Z922 114),(R Z2063 u100 100),(R Z3099 u122 122),(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z64 65),Z1182,(R Z2351 u14 14),Z3488⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),(R u114 Z2586 114),Z3868⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1906 37),Z2842,Z4165⟩,⟨(R Z959 u17 17),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3168,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),Z1220,(R u78 Z2373 78),Z3525⟩,⟨(R u78 Z486 78),(R u78 Z1532 78),Z2641,(R (R Z3928 u36 36) u100 100)⟩,⟨(R u79 Z751 79),(R u37 Z1960 37),Z2906,(R u79 Z751 79)⟩,⟨Z1017,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3240 127),Z1017⟩⟩,⟨⟨Z173,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3665⟩,⟨Z512,(R u32 Z1620 32),(R u114 Z2684 114),Z4039⟩,⟨(R (R Z799 u14 14) u15 15),Z2011,(R u121 Z2938 121),(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1078 21),Z2256,(R u127 Z3296 127),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),(R u101 Z2311 101),Z3415⟩,⟨Z400,Z1434,Z2480,Z3810⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1811,(R Z2803 u117 117),Z4126⟩,⟨Z926,(R u57 Z2074 57),(R Z3104 u122 122),Z926⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1191 32),Z2358,Z3495⟩,⟨Z455,(R u85 Z1484 85),(R (R u114 Z2592 114) u122 122),Z3895⟩,⟨(R u78 Z650 78),(R u37 Z1911 37),(R u127 Z2852 127),(R u78 Z650 78)⟩,⟨Z981,Z2152,(R (R (R Z3181 u58 58) u64 64) u190 190),Z981⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2382,Z3635⟩,⟨(R u78 Z492 78),Z1544,Z2646,Z3933⟩,⟨(R u79 Z767 79),(R u37 Z1971 37),Z2910,(R u79 Z767 79)⟩,⟨Z1037,Z2207,(R u127 Z3251 127),Z1037⟩⟩,⟨⟨Z181,Z1316,(R u127 (R u79 Z2424 79) 127),Z3694⟩,⟨Z521,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2698 u100 100),Z4046⟩,⟨(R u79 Z808 79),Z2026,(R u121 Z2942 121),(R u79 Z808 79)⟩,⟨(R u21 Z1083 21),Z2265,Z3304,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1159 85),Z2329,Z3424⟩,⟨Z404,(R (R Z1441 u91 91) u96 96),Z2485,Z3820⟩,⟨Z594,(R u37 Z1875 37),(R (R Z2827 u53 53) u63 63),Z4134⟩,⟨(R Z930 u81 81),(R u121 Z2096 121),(R (R Z3129 u53 53) u63 63),(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1197 32),(R u78 Z2365 78),Z3501⟩,⟨Z469,Z1500,Z2610,Z3907⟩,⟨(R u78 Z709 78),(R u101 Z1934 101),Z2875,(R u78 Z709 78)⟩,⟨Z990,(R Z2166 u122 122),Z3198,Z990⟩⟩,⟨⟨Z146,(R u57 (R u27 Z1248 27) 57),(R (R Z2408 u15 15) u63 63),Z3642⟩,⟨(R u78 Z498 78),Z1553,Z2656,Z4017⟩,⟨(R u79 Z774 79),(R u101 Z1986 101),(R u57 Z2925 57),(R u79 Z774 79)⟩,⟨(R u21 Z1046 21),Z2219,(R u127 Z3260 127),(R u21 Z1046 21)⟩⟩,⟨⟨Z285,(R Z1336 u122 122),(R u127 (R u79 Z2428 79) 127),Z3749⟩,⟨(R Z534 u15 15),Z1756,(R (R Z2776 u50 50) u53 53),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u78 Z816 78),Z2046,(R u127 (R u121 Z3026 121) 127),(R u78 Z816 78)⟩,⟨(R u85 Z1106 85),(R Z2273 u100 100),Z3318,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1169 85),Z2340,Z3449⟩,⟨(R u1 Z414 1),Z1447,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3825⟩,⟨Z613,(R u101 Z1891 101),Z2838,Z4150⟩,⟨(R u27 Z945 27),(R u121 Z2109 121),(R u127 (R u121 Z3143 121) 127),(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z103 1),Z1205,Z2369,Z3519⟩,⟨Z479,(R u32 Z1511 32),(R (R Z2619 u59 59) u179 179),Z3914⟩,⟨(R u78 Z720 78),(R u101 Z1939 101),(R (R Z2885 u64 64) u184 184),(R u78 Z720 78)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2170,(R Z3207 u122 122),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R Z163 u36 36),(R u121 Z1280 121),Z2413,Z3649⟩,⟨(R u78 Z502 78),(R u127 (R u79 Z1599 79) 127),(R u114 Z2677 114),Z4027⟩,⟨(R u32 Z794 32),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u32 Z794 32)⟩,⟨(R u85 Z1066 85),Z2250,(R u127 Z3291 127),(R u85 Z1066 85)⟩⟩,⟨⟨Z332,(R Z1340 u122 122),Z2444,Z3755⟩,⟨(R u79 Z545 79),Z1765,(R u114 Z2792 114),(R (R Z4112 u36 36) u100 100)⟩,⟨Z897,Z2053,(R u127 (R u121 Z3037 121) 127),Z897⟩,⟨(R u85 Z1112 85),(R u37 Z2278 37),Z3323,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1133 21),(R u101 Z2304 101),Z3351⟩,⟨(R u79 Z346 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2472,Z3769⟩,⟨Z566,Z1808,(R u114 Z2797 114),Z4121⟩,⟨Z923,Z2064,(R Z3100 u122 122),Z923⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1187 32),(R Z2353 u14 14),Z3489⟩,⟨(R u65 Z446 65),(R u21 Z1462 21),(R (R u114 Z2588 114) u122 122),Z3870⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1907 37),(R u127 Z2849 127),(R u79 (R u78 Z645 78) 79)⟩,⟨Z968,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3178,Z968⟩⟩,⟨⟨(R u65 Z126 65),Z1221,(R u78 Z2374 78),Z3546⟩,⟨Z488,Z1533,Z2642,Z3929⟩,⟨(R u79 Z756 79),(R u37 Z1961 37),Z2907,(R u79 Z756 79)⟩,⟨Z1020,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3242 127),Z1020⟩⟩,⟨⟨Z175,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u127 (R u79 Z2418 79) 127),Z3666⟩,⟨(R u27 Z515 27),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u114 Z2686 114),Z4040⟩,⟨(R u79 (R u78 Z804 78) 79),Z2019,(R u121 Z2939 121),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1080 21),Z2259,(R u127 Z3298 127),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1156 85),(R u101 Z2316 101),Z3417⟩,⟨Z401,Z1435,Z2482,Z3813⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1813 u97 97) u100 100),Z2806,Z4129⟩,⟨(R u114 Z927 114),(R u57 Z2076 57),Z3105,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1193 32),(R u78 Z2359 78),Z3496⟩,⟨Z459,(R u85 Z1490 85),(R (R u114 Z2593 114) u122 122),Z3900⟩,⟨(R u79 Z660 79),(R u37 Z1913 37),(R Z2855 u117 117),(R u79 Z660 79)⟩,⟨(R (R Z983 u81 81) u91 91),Z2154,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),Z2383,Z3637⟩,⟨Z495,(R u78 Z1545 78),Z2647,Z3936⟩,⟨(R u79 Z771 79),(R u37 Z1972 37),Z2911,(R u79 Z771 79)⟩,⟨Z1038,Z2211,(R u127 Z3252 127),Z1038⟩⟩,⟨⟨Z184,Z1317,(R u127 Z2425 127),Z3742⟩,⟨(R u27 Z522 27),Z1712,Z2753,Z4048⟩,⟨(R u79 Z810 79),Z2031,(R u121 Z2943 121),(R u79 Z810 79)⟩,⟨(R u21 Z1085 21),Z2268,Z3307,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1166 85),Z2330,Z3427⟩,⟨Z405,(R (R Z1442 u91 91) u96 96),Z2486,Z3822⟩,⟨Z597,(R u37 Z1879 37),(R (R Z2830 u53 53) u63 63),Z4137⟩,⟨Z936,(R u121 Z2100 121),(R u127 (R u121 Z3132 121) 127),Z936⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1199 32),Z2366,Z3505⟩,⟨Z473,(R u32 Z1501 32),(R (R Z2615 u59 59) u179 179),Z3908⟩,⟨(R u78 Z713 78),(R u101 Z1936 101),(R (R Z2880 u64 64) u184 184),(R u78 Z713 78)⟩,⟨Z993,(R Z2167 u122 122),Z3199,Z993⟩⟩,⟨⟨Z149,(R u57 (R u27 Z1251 27) 57),Z2409,Z3644⟩,⟨Z499,(R u32 (R u27 Z1554 27) 32),Z2665,(R (R Z4022 u36 36) u100 100)⟩,⟨(R u79 Z775 79),(R u101 Z1987 101),(R u57 Z2926 57),(R u79 Z775 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2220,(R u127 Z3261 127),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1337 u122 122),Z2435,Z3752⟩,⟨(R u79 Z539 79),(R u114 Z1757 114),(R (R Z2778 u50 50) u53 53),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u78 Z818 78),Z2047,(R u121 Z3027 121),(R u78 Z818 78)⟩,⟨(R u85 Z1109 85),(R Z2274 u100 100),Z3319,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1170 85),Z2341,Z3470⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),(R u121 (R u114 Z2516 114) 121),Z3854⟩,⟨Z614,(R u101 Z1895 101),Z2839,Z4151⟩,⟨Z946,(R Z2112 u97 97),(R u127 (R u121 Z3144 121) 127),Z946⟩⟩,⟨⟨(R u1 Z104 1),Z1214,(R u78 Z2370 78),Z3521⟩,⟨(R Z480 u14 14),(R u32 Z1513 32),Z2630,Z3916⟩,⟨(R u78 Z721 78),(R u101 Z1941 101),Z2887,(R u78 Z721 78)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2181,(R Z3209 u122 122),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1282 u81 81) u91 91),(R u127 Z2414 127),Z3651⟩,⟨(R u78 Z503 78),(R u32 Z1608 32),Z2678,Z4030⟩,⟨Z795,(R u101 Z1998 101),(R u121 Z2935 121),Z795⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2252,(R u127 Z3292 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z333,(R u27 Z1352 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨Z547,Z1782,Z2793,Z4114⟩,⟨(R (R Z906 u17 17) u50 50),Z2057,(R u121 Z3039 121),(R (R Z906 u17 17) u50 50)⟩,⟨Z1128,(R u37 Z2281 37),Z3325,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1140 21),(R u101 Z2307 101),Z3352⟩,⟨(R Z349 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2478,Z3773⟩,⟨Z570,Z1809,(R u114 Z2798 114),Z4122⟩,⟨(R u114 Z924 114),(R u57 Z2067 57),(R Z3101 u122 122),(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z67 65),Z1188,(R Z2354 u14 14),Z3491⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),(R (R u114 Z2589 114) u122 122),Z3871⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1908 37),(R u127 Z2850 127),(R u79 (R u78 Z647 78) 79)⟩,⟨Z969,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z969⟩⟩,⟨⟨(R u65 Z127 65),Z1224,(R u78 Z2375 78),Z3613⟩,⟨Z489,(R u78 Z1536 78),Z2644,Z3930⟩,⟨(R u79 Z761 79),(R u37 Z1969 37),Z2908,(R u79 Z761 79)⟩,⟨Z1029,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3245 127),Z1029⟩⟩,⟨⟨Z178,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u127 Z2420 127),Z3668⟩,⟨Z516,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u114 Z2688 114),Z4041⟩,⟨(R u79 (R u78 Z805 78) 79),Z2020,(R u121 Z2940 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1081 21),Z2261,Z3301,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1157 85),(R u101 Z2320 101),Z3418⟩,⟨Z402,Z1436,Z2483,Z3816⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1814 u97 97) u100 100),Z2812,Z4130⟩,⟨(R u114 Z928 114),(R u57 Z2080 57),(R u57 Z3111 57),(R u114 Z928 114)⟩⟩,⟨⟨Z87,Z1194,Z2361,Z3498⟩,⟨Z462,(R u85 Z1493 85),Z2594,Z3901⟩,⟨(R u78 Z703 78),(R u101 Z1932 101),Z2859,(R u78 Z703 78)⟩,⟨(R (R Z988 u81 81) u91 91),Z2158,Z3187,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2387,Z3639⟩,⟨(R u78 Z496 78),(R u78 Z1546 78),Z2652,Z3937⟩,⟨(R u79 Z772 79),(R u37 Z1973 37),(R u57 Z2923 57),(R u79 Z772 79)⟩,⟨Z1039,Z2217,(R u127 Z3258 127),Z1039⟩⟩,⟨⟨(R Z191 u100 100),Z1325,(R u79 Z2426 79),Z3745⟩,⟨(R u27 Z528 27),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2767,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u79 Z812 79),(R Z2034 u36 36),(R u121 Z2944 121),(R u79 Z812 79)⟩,⟨(R u85 Z1103 85),(R Z2270 u100 100),(R Z3316 u96 96),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1167 85),Z2332,Z3428⟩,⟨Z406,(R (R Z1443 u91 91) u96 96),Z2487,Z3823⟩,⟨Z599,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2832 u53 53) u63 63),Z4138⟩,⟨(R u27 Z941 27),(R u121 Z2102 121),(R u121 Z3137 121),(R u27 Z941 27)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1200 32),Z2367,Z3506⟩,⟨Z474,(R u32 Z1504 32),(R (R Z2616 u59 59) u179 179),Z3909⟩,⟨(R u78 Z718 78),(R u101 Z1937 101),(R (R Z2881 u64 64) u184 184),(R u78 Z718 78)⟩,⟨Z1002,(R Z2168 u122 122),(R Z3205 u122 122),Z1002⟩⟩,⟨⟨Z155,(R u121 Z1268 121),(R u127 Z2411 127),Z3645⟩,⟨Z500,(R u32 (R u27 Z1558 27) 32),(R u114 Z2674 114),Z4024⟩,⟨(R u79 Z776 79),(R u101 Z1995 101),(R u57 Z2927 57),(R u79 Z776 79)⟩,⟨(R u85 Z1060 85),Z2221,(R u127 Z3262 127),(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1338 u122 122),Z2437,Z3753⟩,⟨Z542,(R u114 Z1758 114),(R u114 Z2790 114),(R (R Z4110 u36 36) u100 100)⟩,⟨Z883,Z2051,(R u121 Z3028 121),Z883⟩,⟨(R u85 Z1110 85),(R Z2275 u100 100),Z3321,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1171 85),Z2343,Z3471⟩,⟨(R Z429 u137 137),(R u21 Z1452 21),(R u114 Z2579 114),Z3866⟩,⟨Z616,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 Z2840 127),Z4152⟩,⟨(R u27 Z954 27),Z2117,(R u121 Z3150 121),(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z116 65),Z1215,(R u78 Z2371 78),Z3522⟩,⟨(R Z481 u14 14),(R u32 Z1515 32),Z2636,Z3922⟩,⟨(R u78 Z722 78),Z1958,Z2889,(R u78 Z722 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2188,(R Z3210 u122 122),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R Z165 u36 36),Z1288,(R u79 Z2415 79),Z3661⟩,⟨(R u78 Z504 78),(R u32 Z1609 32),Z2680,Z4032⟩,⟨(R u32 Z796 32),(R u101 Z2000 101),(R u121 Z2936 121),(R u32 Z796 32)⟩,⟨Z1076,Z2253,(R u127 Z3293 127),Z1076⟩⟩,⟨⟨(R u79 Z334 79),(R u27 Z1355 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u79 Z551 79),Z1784,Z2794,Z4115⟩,⟨(R (R Z908 u17 17) u50 50),(R Z2058 u100 100),Z3052,(R (R Z908 u17 17) u50 50)⟩,⟨Z1129,(R u37 Z2284 37),Z3326,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
