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
private def s2516497 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228259887) (lf 15101321431) (lf 10201563160)) (node (lf 92919001325701) (lf 8389107771) (lf 1925227) (lf 876616)) (node (lf 1253401) (lf 647245) (lf 68727664771132) (lf 1253401)) (node (lf 95119098552453) (lf 132506252353741) (lf 3342663) (lf 95119098552453))) (node (node (lf 2483101701) (lf 26941189333009) (lf 53332622934048) (lf 1335420)) (node (lf 13892968591) (lf 4161241136) (lf 1957999) (lf 15772336214)) (node (lf 7969822190145161560200) (lf 7315529805) (lf 3293443) (lf 7969822190145161560200)) (node (lf 1384489) (lf 50583239688212) (lf 3293535) (lf 1384489))) (node (node (lf 4764917767) (lf 132503030800529) (lf 13060772241828601151522) (lf 589876)) (node (lf 5570207763) (lf 11953868503918561476612) (lf 1974385) (lf 983147)) (node (lf 999887088542466190) (lf 6376005711) (lf 3277079) (lf 999887088542466190)) (node (lf 128105521160329) (lf 6376104027) (lf 3252619) (lf 128105521160329))) (node (node (lf 13745036271621) (lf 4161159190) (lf 1908841) (lf 15033172035)) (node (lf 1237015) (lf 127008023044231) (lf 9445818463007429755056) (lf 1237015)) (node (lf 10805780625) (lf 8781650092566125265038) (lf 3162411) (lf 10805780625)) (node (lf 1053944579064430754) (lf 12839492374438441861196) (lf 9664659472) (lf 1053944579064430754)))) (node (node (node (lf 548871) (lf 7449468967) (lf 1843423) (lf 1335363)) (node (lf 11611021453) (lf 8389107757) (lf 1007723) (lf 1015880)) (node (lf 17593863946260) (lf 745539) (lf 17181819070) (lf 17593863946260)) (node (lf 3154452519) (lf 1080987069898670284) (lf 3260747) (lf 3154452519))) (node (node (lf 4630814725) (lf 62125695672361) (lf 123709890961617) (lf 11274879016)) (node (lf 114908697059469) (lf 1597507) (lf 13503521126143666995278) (lf 126458870415456)) (node (lf 1532059) (lf 14027432133) (lf 3178761) (lf 1532059)) (node (lf 468400752277372964) (lf 51682885648406) (lf 3228003) (lf 468400752277372964))) (node (node (lf 11208351879) (lf 3557187603) (lf 56631493189671) (lf 15435874356)) (node (lf 29138736029715) (lf 47834058006599) (lf 508967238281003088) (lf 16107110512)) (node (lf 1318945) (lf 5302181903) (lf 3244321) (lf 1318945)) (node (lf 8560118005452542083208) (lf 4501428942933745877018) (lf 3342715) (lf 8560118005452542083208))) (node (node (lf 40133852274697) (lf 1515672) (lf 66527500755017) (lf 1925187)) (node (lf 47830433718279) (lf 44535120453701) (lf 811091) (lf 47830433718279)) (node (lf 303139) (lf 62128917192783) (lf 3309867) (lf 303139)) (node (lf 7315267629) (lf 123160135155916) (lf 10200973336) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 1827031) (lf 14362632278)) (node (lf 13758734477) (lf 516155) (lf 68727060930637) (lf 876628)) (node (lf 119307280507017) (lf 1925325) (lf 17248952545) (lf 119307280507017)) (node (lf 56627600613383) (lf 6107603027) (lf 3293521) (lf 56627600613383))) (node (node (lf 11074183301) (lf 7583703057) (lf 141302345441489) (lf 126455112319016)) (node (lf 6493974569610265067656) (lf 811075) (lf 132507192058063) (lf 15033368672)) (node (lf 846764701211852940) (lf 14832738501) (lf 3178765) (lf 846764701211852940)) (node (lf 101716168335525) (lf 999917878962077846) (lf 3244397) (lf 101716168335525))) (node (node (lf 13356032135) (lf 33538661720085) (lf 468430992672604198) (lf 983092)) (node (lf 46730922074117) (lf 56629748359175) (lf 141303419363537) (lf 46730922074117)) (node (lf 6509830161) (lf 14966989007) (lf 3227941) (lf 6509830161)) (node (lf 483375) (lf 1810525) (lf 9664102416) (lf 483375))) (node (node (lf 79791760533807327459983364) (lf 8254890043) (lf 66528037642281) (lf 983107)) (node (lf 10256777027746147745798) (lf 57729259986953) (lf 8389615707) (lf 10256777027746147745798)) (node (lf 1351843) (lf 62128917192777) (lf 3178821) (lf 1351843)) (node (lf 7315365933) (lf 12913153249393756520526) (lf 10201235480) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 53332690051105) (lf 1925283)) (node (lf 11745239183) (lf 4228358193) (lf 16175177933) (lf 1015892)) (node (lf 6789122479188201341064) (lf 1794243) (lf 3195139) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 51132995510293) (lf 3342685) (lf 127005338443943))) (node (node (lf 1543577607) (lf 132503030849681) (lf 9445746397716005191840) (lf 11275272232)) (node (lf 7674638256168252833928) (lf 46734412161093) (lf 16040911055) (lf 15436021862)) (node (lf 12819062927) (lf 15906480269) (lf 3277077) (lf 12819062927)) (node (lf 128104447402121) (lf 15034163414) (lf 3211631) (lf 128104447402121))) (node (node (lf 40133315338247) (lf 32988905898004) (lf 130857454854310) (lf 688195)) (node (lf 10182981044251920580612) (lf 98531217785703672605851654) (lf 9445818464107210014896) (lf 10182981044251920580612)) (node (lf 1843361) (lf 16040714439) (lf 3162407) (lf 1843361)) (node (lf 1417379) (lf 53332555767885) (lf 9664364560) (lf 1417379))) (node (node (lf 92918464454791) (lf 12819341499) (lf 15638257833) (lf 688200)) (node (lf 14429659287) (lf 360328107062231048) (lf 68727731888189) (lf 14429659287)) (node (lf 29139809902597) (lf 101553901350691461298487312) (lf 3342661) (lf 29139809902597)) (node (lf 15906349229) (lf 123710025195735) (lf 10201423896) (lf 15906349229))))) (node (node (node (node (lf 155653) (lf 7449485359) (lf 15101321431) (lf 11275624488)) (node (lf 92919001391241) (lf 68723570860085) (lf 893035) (lf 1925192)) (node (lf 18143619768341) (lf 745549) (lf 68726725247036) (lf 18143619768341)) (node (lf 11611218085) (lf 123709085556881) (lf 3162443) (lf 11611218085))) (node (node (lf 4630585349) (lf 7583703087) (lf 53332622835744) (lf 11274715176)) (node (lf 927837190414786694) (lf 4161241120) (lf 62129856897103) (lf 131955757547606)) (node (lf 1269787) (lf 6241755205) (lf 3318163) (lf 1269787)) (node (lf 26940786663461) (lf 1761367) (lf 3318163) (lf 26940786663461))) (node (node (lf 4765048839) (lf 1080961229026328744) (lf 129757942939812) (lf 688180)) (node (lf 3025491222364862709779) (lf 13758931077) (lf 62129856946257) (lf 1925240)) (node (lf 999903581619568790) (lf 7449747535) (lf 3293463) (lf 999903581619568790)) (node (lf 6789194545579406164104) (lf 8255152219) (lf 3187075) (lf 6789194545579406164104))) (node (node (lf 22541666164741) (lf 3355754518) (lf 66528037642343) (lf 15033983072)) (node (lf 1677910035) (lf 1035945575865442498) (lf 1007715) (lf 1677910035)) (node (lf 15100813465) (lf 1712209) (lf 3195179) (lf 15100813465)) (node (lf 1417261) (lf 12839492372788973043788) (lf 9664692240) (lf 1417261)))) (node (node (node (lf 9518817198302440767492) (lf 4228243471) (lf 14967070935) (lf 1597603)) (node (lf 13758505101) (lf 68723570810925) (lf 1941739) (lf 14362001492)) (node (lf 13745371906056) (lf 12175328519692063703106) (lf 17181687998) (lf 13745371906056)) (node (lf 25841275035655) (lf 1008921229322190992) (lf 3293515) (lf 25841275035655))) (node (node (lf 2508919334607006007301) (lf 7583703085) (lf 141302345474265) (lf 11274977320)) (node (lf 114908697059465) (lf 565315) (lf 13503521126143666798638) (lf 15033262176)) (node (lf 1794203) (lf 14832771277) (lf 3211529) (lf 1794203)) (node (lf 468396903785332744) (lf 47834259308566) (lf 3309923) (lf 468396903785332744))) (node (node (lf 13355835527) (lf 483379) (lf 61029808136231) (lf 876596)) (node (lf 46730922074131) (lf 56630151028807) (lf 508967238281003056) (lf 16107143280)) (node (lf 2214797329) (lf 7449862223) (lf 3293473) (lf 2214797329)) (node (lf 8560118009301034107016) (lf 14967087323) (lf 83572547584016) (lf 8560118009301034107016))) (node (node (lf 40134926016521) (lf 4228358203) (lf 66527500754985) (lf 1597547)) (node (lf 5838675991) (lf 57729259987013) (lf 811059) (lf 5838675991)) (node (lf 319523) (lf 53331750395977) (lf 3326251) (lf 319523)) (node (lf 4094009381) (lf 1826911) (lf 10201096216) (lf 4094009381)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 1827023) (lf 15033720928)) (node (lf 918828891648401540) (lf 516143) (lf 68727060930605) (lf 1925204)) (node (lf 119309428007063) (lf 1695939) (lf 17248944352) (lf 119309428007063)) (node (lf 6912598055) (lf 5704933395) (lf 3178845) (lf 6912598055))) (node (node (lf 13221666949) (lf 91882494582086001678942224) (lf 141302345441441) (lf 11275165736)) (node (lf 7674566190327676371080) (lf 1614019) (lf 132507192058031) (lf 15033401440)) (node (lf 990879889287708812) (lf 13758931085) (lf 3293453) (lf 990879889287708812)) (node (lf 128104984289447) (lf 122060287959190) (lf 3309933) (lf 128104984289447))) (node (node (lf 7305658333200028598407) (lf 32988906012708) (lf 495453140528185382) (lf 1015860)) (node (lf 46732801155093) (lf 56630687948871) (lf 141303419314353) (lf 46732801155093)) (node (lf 1297089471455625232) (lf 16040730831) (lf 3260709) (lf 1297089471455625232)) (node (lf 876603) (lf 53332555817045) (lf 9664225296) (lf 876603))) (node (node (lf 79791760605864921497911300) (lf 4228341787) (lf 62129453998121) (lf 1597560)) (node (lf 10268893331) (lf 44535120437257) (lf 8389615675) (lf 10268893331)) (node (lf 1368227) (lf 53331750363153) (lf 3227973) (lf 1368227)) (node (lf 15906250925) (lf 1576312652513886286) (lf 117657945423896) (lf 15906250925)))) (node (node (node (lf 873787397950718084) (lf 16040452239) (lf 53332689952801) (lf 16107462768)) (node (lf 13892722831) (lf 4228358177) (lf 16175177901) (lf 123159664394326)) (node (lf 7969714099905612644488) (lf 1053962173398220994) (lf 3227907) (lf 7969714099905612644488)) (node (lf 127004935774343) (lf 50583239802948) (lf 3211615) (lf 127004935774343))) (node (node (lf 2617319431) (lf 97318390276241) (lf 9445746397716005126304) (lf 11275305000)) (node (lf 1204243) (lf 42336097181701) (lf 16040911023) (lf 15436054630)) (node (lf 14966546575) (lf 8707854109071898083468) (lf 3293461) (lf 14966546575)) (node (lf 101716705222821) (lf 14564376728) (lf 3244399) (lf 101716705222821))) (node (node (lf 22541666164743) (lf 3422871575) (lf 127558852591782) (lf 1597524)) (node (lf 10182981059645083369476) (lf 98531217821735768159698950) (lf 8892402629997261095088) (lf 10182981059645083369476)) (node (lf 10805780625) (lf 13893165199) (lf 3211559) (lf 10805780625)) (node (lf 1925293) (lf 68725987057749) (lf 117657408552976) (lf 1925293))) (node (node (lf 92919001325703) (lf 12685107355) (lf 132506789404841) (lf 14362001480)) (node (lf 118207768879239) (lf 468414498119122952) (lf 68726792364093) (lf 118207768879239)) (node (lf 10773132750418941878306) (lf 132506252353743) (lf 3211591) (lf 10773132750418941878306)) (node (lf 15906218125) (lf 15101321435) (lf 15771828248) (lf 15906218125))))) (node (node (node (node (lf 548869) (lf 4228243495) (lf 15101321423) (lf 426019)) (node (lf 1207006484530069517) (lf 4094074925) (lf 909419) (lf 16107044936)) (node (lf 18143619768329) (lf 647235) (lf 17248936127) (lf 18143619768329)) (node (lf 11342749829) (lf 132505178579089) (lf 3195211) (lf 11342749829))) (node (node (lf 2483200005) (lf 3288703017) (lf 53332488618016) (lf 11274838056)) (node (lf 1187857) (lf 4161142816) (lf 62129856897071) (lf 14362280022)) (node (lf 155037179789339) (lf 7315497029) (lf 3326211) (lf 155037179789339)) (node (lf 22542605918217) (lf 52232641372183) (lf 3342687) (lf 22542605918217))) (node (node (lf 10134560903) (lf 434227) (lf 1892455) (lf 14362001460)) (node (lf 84672462880915) (lf 112163408068740) (lf 62129856716849) (lf 1015915)) (node (lf 999903581619568782) (lf 6375989319) (lf 3326235) (lf 999903581619568782)) (node (lf 8560118009301034123428) (lf 6376087635) (lf 3219847) (lf 8560118009301034123428))) (node (node (lf 40133852209157) (lf 4161060886) (lf 62129454243913) (lf 15435874371)) (node (lf 47830433718291) (lf 963883583311200390) (lf 1007699) (lf 47830433718291)) (node (lf 15100813457) (lf 53331750412361) (lf 3244331) (lf 15100813457)) (node (lf 3288703013) (lf 15101305051) (lf 10939990040) (lf 3288703013)))) (node (node (node (lf 1106053) (lf 7449600047) (lf 1827035) (lf 1335368)) (node (lf 11610988677) (lf 12685099180) (lf 1958123) (lf 15033172052)) (node (lf 17593863946248) (lf 1695949) (lf 140753462083774) (lf 17593863946248)) (node (lf 2751782919) (lf 1080978823360118928) (lf 3342667) (lf 2751782919))) (node (node (lf 13221568645) (lf 3288670225) (lf 141302345474257) (lf 117659019165736)) (node (lf 114910844559501) (lf 581699) (lf 13503516619794991923246) (lf 15772418144)) (node (lf 14698111123) (lf 15906513101) (lf 3260681) (lf 14698111123)) (node (lf 468400752277372936) (lf 51682885550102) (lf 3342691) (lf 468400752277372936))) (node (node (lf 11208417415) (lf 417811) (lf 495453140528414790) (lf 1925172)) (node (lf 46732801122323) (lf 56630687899719) (lf 508967238012370992) (lf 1015928)) (node (lf 53328528744465) (lf 6375989263) (lf 3178789) (lf 53328528744465)) (node (lf 385069) (lf 14832853147) (lf 10939924496) (lf 385069))) (node (node (lf 40134926082057) (lf 4094124083) (lf 57731273269289) (lf 16107044931)) (node (lf 5838659603) (lf 40136939708425) (lf 679987) (lf 5838659603)) (node (lf 417827) (lf 62127843418185) (lf 3211569) (lf 417827)) (node (lf 3020201997) (lf 53332690034775) (lf 13087473688) (lf 3020201997)))) (node (node (node (lf 1597575) (lf 11745419407) (lf 1843297) (lf 15436374118)) (node (lf 9731956871) (lf 1564859) (lf 13429734148749316948012) (lf 16107044948)) (node (lf 101715094446217) (lf 1794255) (lf 3162371) (lf 101715094446217)) (node (lf 6912532487) (lf 6107619411) (lf 3244381) (lf 6912532487))) (node (node (lf 7231862348606289805445) (lf 97318524493969) (lf 9445746397716005191888) (lf 15771959336)) (node (lf 7674638256168252850316) (lf 1630403) (lf 16175194319) (lf 15772467302)) (node (lf 990895282853200020) (lf 15906611405) (lf 3178773) (lf 990895282853200020)) (node (lf 101716168335497) (lf 122060220711062) (lf 3342701) (lf 101716168335497))) (node (node (lf 1122313) (lf 32988906012692) (lf 131407277777095) (lf 589891)) (node (lf 46732801122309) (lf 56630151012359) (lf 141303419117745) (lf 46732801122309)) (node (lf 1319065) (lf 14027448463) (lf 3309861) (lf 1319065)) (node (lf 10994736881380318609442) (lf 68725987057755) (lf 13087408144) (lf 10994736881380318609442))) (node (node (lf 79791760605869319544422404) (lf 8254906427) (lf 66527500509225) (lf 1015875)) (node (lf 118207768879251) (lf 57729259970569) (lf 8255135803) (lf 118207768879251)) (node (lf 1351717) (lf 62127843385361) (lf 3260741) (lf 1351717)) (node (lf 12684992677) (lf 1576312652513853518) (lf 123155503644696) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 1450033) (lf 53332555735073) (lf 1335416)) (node (lf 11745222791) (lf 4228259873) (lf 15906480301) (lf 126458199326806)) (node (lf 7969822190145161576596) (lf 5436448837) (lf 3252619) (lf 7969822190145161576596)) (node (lf 783718705347707014) (lf 50583239802900) (lf 3244383) (lf 783718705347707014))) (node (node (lf 4764803079) (lf 132503030833321) (lf 9445746397715736690848) (lf 548916)) (node (lf 1543675923) (lf 46734143692805) (lf 16040714415) (lf 16107044971)) (node (lf 12819030159) (lf 1695823) (lf 3326229) (lf 12819030159)) (node (lf 128105521160357) (lf 15034163352) (lf 3285391) (lf 128105521160357))) (node (node (lf 40133852209159) (lf 4228177943) (lf 1071984270166769830) (lf 14362001475)) (node (lf 10268876947) (lf 127008023109831) (lf 9445818464107209818288) (lf 10268876947)) (node (lf 15100813465) (lf 14966972559) (lf 3227943) (lf 15100813465)) (node (lf 1925295) (lf 68725987057741) (lf 123154966773776) (lf 1925295))) (node (node (lf 84122371432581) (lf 1548349) (lf 16175145129) (lf 15033172040)) (node (lf 14429642899) (lf 468418346611163144) (lf 68727664902236) (lf 14429642899)) (node (lf 10773096719422698307588) (lf 123709085573265) (lf 3227975) (lf 10773096719422698307588)) (node (lf 8707709976289488437388) (lf 15101321435) (lf 131951596797976) (lf 8707709976289488437388))))) (node (node (node (node (lf 155655) (lf 3154436111) (lf 15101321423) (lf 1335348)) (node (lf 9731940485) (lf 8389107765) (lf 876643) (lf 983112)) (node (lf 18143619751945) (lf 745551) (lf 17181819102) (lf 18143619751945)) (node (lf 1368103) (lf 132506252353681) (lf 3244363) (lf 1368103))) (node (node (lf 4630683653) (lf 26941055115281) (lf 141302345490649) (lf 13087604776)) (node (lf 2951695233922430500872) (lf 4026925088) (lf 62129856700463) (lf 14362312790)) (node (lf 1269907) (lf 7315628109) (lf 3350935) (lf 1269907)) (node (lf 57727112241189) (lf 51682885648454) (lf 3162467) (lf 57727112241189))) (node (node (lf 11208302727) (lf 3959857203) (lf 57731273252903) (lf 15033172020)) (node (lf 1220629) (lf 1630279) (lf 62129722499121) (lf 1925244)) (node (lf 999903581619536014) (lf 7449731143) (lf 3211553) (lf 999903581619536014)) (node (lf 8560081976655523119240) (lf 8255168603) (lf 3309947) (lf 8560081976655523119240))) (node (node (lf 40134925950981) (lf 1515688) (lf 62129454243881) (lf 15436636262)) (node (lf 1677910023) (lf 1035941177349128326) (lf 1007667) (lf 1677910023)) (node (lf 123705863905425) (lf 62127843434569) (lf 3260715) (lf 123705863905425)) (node (lf 4094042157) (lf 15101305037) (lf 92369177608216) (lf 4094042157)))) (node (node (node (lf 1335429) (lf 4058562945784431820814) (lf 14967038159) (lf 1335380)) (node (lf 13758472325) (lf 1564735) (lf 1941613) (lf 15435874388)) (node (lf 17593863929864) (lf 1679555) (lf 15973728446) (lf 17593863929864)) (node (lf 6912548903) (lf 5839167571) (lf 3211601) (lf 6912548903))) (node (node (lf 13221601413) (lf 7583703081) (lf 123709890896033) (lf 123156577386536)) (node (lf 114909770817673) (lf 680003) (lf 16175194343) (lf 131956428636256)) (node (lf 10403094669) (lf 14027432077) (lf 3326217) (lf 10403094669)) (node (lf 468400752277356552) (lf 122060287959238) (lf 3178861) (lf 468400752277356552))) (node (node (lf 13355901063) (lf 33538661834789) (lf 495453140528414758) (lf 16107044916)) (node (lf 29138736029701) (lf 47833655336967) (lf 508966138500743216) (lf 29138736029701)) (node (lf 6509830169) (lf 14027448519) (lf 3195173) (lf 6509830169)) (node (lf 483373) (lf 122060556427418) (lf 92368640737296) (lf 483373))) (node (node (lf 79790579942186610048679940) (lf 4094124059) (lf 66528037642313) (lf 16107724912)) (node (lf 5838659591) (lf 44535120453641) (lf 67076786634802) (lf 5838659591)) (node (lf 811043) (lf 62128917192781) (lf 3350935) (lf 811043)) (node (lf 7315234853) (lf 53332690001999) (lf 10201137176) (lf 7315234853)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 53332690051153) (lf 1335403)) (node (lf 113809185431687) (lf 1564847) (lf 13429788191944845393964) (lf 983124)) (node (lf 119309428007061) (lf 1925327) (lf 3187075) (lf 119309428007061)) (node (lf 88859811084653856798556166) (lf 5839151123) (lf 3277149) (lf 88859811084653856798556166))) (node (node (lf 1105927) (lf 132503030849705) (lf 8302034753247350751392) (lf 131952670539816)) (node (lf 7674638256168252850312) (lf 1613893) (lf 16175194287) (lf 131956831289446)) (node (lf 990895282853150860) (lf 14832738445) (lf 3227925) (lf 990895282853150860)) (node (lf 128105521160359) (lf 123709622509721) (lf 3162479) (lf 128105521160359))) (node (node (lf 13745036271623) (lf 29140413874196) (lf 130857454854342) (lf 1597512)) (node (lf 10182836929063844724740) (lf 56630687883271) (lf 9445818464107210014928) (lf 10182836929063844724740)) (node (lf 1319057) (lf 14966972615) (lf 3326245) (lf 1319057)) (node (lf 1433773) (lf 68725718605909) (lf 9664266256) (lf 1433773))) (node (node (lf 84122371432583) (lf 4501284810151336230938) (lf 16175145191) (lf 1597564)) (node (lf 10268893319) (lf 468418346611163204) (lf 13946297033705294348346) (lf 10268893319)) (node (lf 29140078370853) (lf 101553901283135817486237712) (lf 3293509) (lf 29140078370853)) (node (lf 12684992653) (lf 1576312102422495310) (lf 126454038577176) (lf 12684992653)))) (node (node (node (lf 1409359877) (lf 3288719401) (lf 53332622934096) (lf 1015843)) (node (lf 13892706439) (lf 4094042145) (lf 1080994218401956012) (lf 14362173526)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 3260675) (lf 7969822190145161576584)) (node (lf 1035923583015338118) (lf 46734747664404) (lf 3277151) (lf 1035923583015338118))) (node (node (lf 2617434119) (lf 132503030833297) (lf 9445746396616225063072) (lf 1597492)) (node (lf 3422724115) (lf 11953832472922519257092) (lf 8855513644349823500462) (lf 16108052592)) (node (lf 855771900466610318) (lf 5436465223) (lf 3211543) (lf 855771900466610318)) (node (lf 128105521225897) (lf 1794139) (lf 3342703) (lf 128105521225897))) (node (node (lf 40134925950983) (lf 4161159206) (lf 130857387475110) (lf 14362894422)) (node (lf 10268876933) (lf 118211393151111) (lf 9445818464106941382832) (lf 10268876933)) (node (lf 15100813457) (lf 16040714383) (lf 3309863) (lf 15100813457)) (node (lf 1925307) (lf 68725718556749) (lf 15771762704) (lf 1925307))) (node (node (lf 92918464454789) (lf 4094124085) (lf 131957033582760) (lf 15435874376)) (node (lf 14429642887) (lf 468418346611146760) (lf 68727664902204) (lf 14429642887)) (node (lf 10773132750418740527108) (lf 132505178595473) (lf 3293511) (lf 10773132750418740527108)) (node (lf 3288719399) (lf 123710025162959) (lf 10201530392) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a27bc48909ed 0xfbc1d346cf859a 0x34c08446d185a6 0x1b561c783a88da7) (w 0x1b5e27e84e50735 0x952049c3330125 0x1b6e12286d981a6 0x98a36ec40f075d)) (q (w 0xeb236fc45109d6 0x86c05146e1859a 0x1b9607581088dc7 0x982373c0690219) (w 0xff418d46e989ce 0x13b41d446eb880e 0x1bbe12282608ddb 0x6a378c38f0739))) (q (q (w 0x1612379c0f301ee 0xe3c1d346f58b8a 0x1be614b81e08def 0xeca37dc4630999) (w 0x55409f46fd8806 0x14fe29f80f08dff 0x81e105820704bd 0x95a105c1550281)) (q (w 0x148c2a14701848a 0x15a42d1858a8a47 0x15aa2a1c1d50616 0x46a2b5c1d50a4e) (w 0x19cc00d470382aa 0xe3c1cf46738c3a 0x1c1e20183b08e0b 0x752384c4ed073d)))) (q (q (q (w 0x102421e45698ad2 0x4ac0a0470b82ba 0x4b609683ce8e1b 0x3e4308865f0de5) (w 0x196c30786f28e1f 0x4be09780b08de7 0x97a388c2870a01 0x91412f4713851e)) (q (w 0x1c5e2e0851a8e2b 0x161a38cc00b0aca 0x1c5e185800b0e2e 0x6aa38dc48f09fd) (w 0xa1c27f471d8052 0x1c860c382628e3f 0xe6a391c24504a5 0x4ac1e74725856e))) (q (q (w 0x149629385248e4f 0x144293c1730339 0x145c2b882be8e53 0x1cb618585830e57) (w 0x108a397c371083d 0x8bc153473186e2 0xb9615a82e48e67 0x135a39ac3710849)) (q (w 0xa8a0f9c4df03e6 0xa8a39bc287029e 0xa1c1534739850e 0x1cf612282628e77) (w 0x1b6a39fc49309fd 0x146c0054741850e 0x4a40a1451b8a3a 0x1d0e19284fc8a3b))))) (q (q (q (q (w 0x160c28b85af0929 0x6640f047458616 0x1d2606987008e8f 0xbf238cc71903a9) (w 0xdcc212474b80da 0x1d3e27382548e9b 0x1c46388828701a6 0xa1c3a8c24504a9)) (q (w 0x1d561ed87108ea7 0x97a2b2c56503a9 0x139427e475789d6 0x161c1854759873a) (w 0x1d6e27285008b0f 0x1034393475d8736 0x1d7e11882a48e4f 0xe6a3b0c08903f9))) (q (q (w 0x1454005476387b2 0x3ac1d545178a2e 0x2c39585148ecb 0x1cae1c787648a2b) (w 0xc6a3b3c0e70219 0xa3c13247698256 0x1db6067810e8ed7 0x1dbe1d584ed04c5)) (q (w 0x2e238dc2870e35 0xa9a3b8c0890476 0x22405a47738462 0x95427385008eeb) (w 0x1de61b984228eef 0x2ca3bdc2950a1d 0x20c05b477d80fa 0x1e0602a82fc8eff)))) (q (q (q (w 0x13fa3c1c155028d 0x166a3c2c4930516 0xfde1fb830b0dea 0xa3237ac0870ef9) (w 0x854051477d84f6 0x1e2609381408f0f 0x10923c5c22d054d 0x544212478d87b6)) (q (w 0x1dfe120877e8f1f 0x51c0a1835b0ed1 0x10da375c2b50dd6 0x1b40d647698806) (w 0x1e4e1ba84ce8f23 0xeac3cac4e90899 0x1e6604c80b68f2f 0xeba3cdc4bb03c1))) (q (q (w 0xfe41d7479d87fe 0x1e8627484508f3f 0x10f23d1c18f08a5 0x117a3d2c37b07fe) (w 0xdd417f47a7858e 0x1eae3d083aa8f53 0x1eb623a846b0cfd 0x136109804d0339)) (q (w 0x11fa0cec09d028d 0x149400547af88be 0x1ec623b845a8a4b 0x143a3d9c2cd0755) (w 0xa3c28547b58942 0x1ee627382610f6f 0x1a123ddc4910e59 0x142a3dec47508e2)))))) (q (q (q (q (q (w 0x1efe257877b0df2 0x1f060f082950a15 0x24a371c35f0dc5 0x1243c34093805e) (w 0x1360b9804c8f0f 0xb8a25fc48d097d 0xad417342e3856a 0xace15982c485cf)) (q (w 0x127a0cfc173033d 0x120c24b42c58916 0x12562418494892f 0xb020b5c16b032d) (w 0xaac15f41978556 0xb0615682da857f 0x12aa16cc2ad05b1 0x121425642db890a))) (q (q (w 0x12a624284a8893f 0x5f2220c4870881 0x5a40bf417d82d2 0x5ee0b4817a82ff) (w 0x1baa255c1610de9 0x120c3dd44ad82b2 0x1486290800a8dd7 0x2a28cc5190015)) (q (w 0x15840ea400b8a3e 0x15862b181d48a3f 0xc2a0eac56703a9 0x161418545638b06) (w 0x160e2c4830a8acf 0xc2a2c2c58b0615 0x16a4220430b8b1a 0x162e2d684408b13)))) (q (q (q (w 0x11022c6c5ab0881 0x172427b44418b4e 0x13de2e384f68b4f 0x16da2acc5c30ab1) (w 0x170c28f45a98b86 0x158e2e185628a3f 0x153a220c5c30881 0x171428c454f8b8a)) (q (w 0x15862e285608a33 0x14da2b3c5c50acd 0x17042a845378b82 0x15762e0855c8aa3) (w 0x15f22b9c5c10ae5 0x17042c4457d8b82 0x154e2de85528b13 0x15d2296c5bd0a59))) (q (q (w 0x16f400545758b7a 0x7562de81d48017 0x14ca2c1c5bd0b05 0x168c29d45338b46) (w 0x152e2d1854a8a77 0x15fa2bbc5a30aed 0x168c2c8457f8b46 0x16862d185a08b23)) (q (w 0x1612290c5a30a41 0x15bc2ab45858b46 0x15162b785448aaf 0x14f2297c56f0a5d) (w 0xc4c00d453d8ade 0x15be335801a8627 0x6a154c2a90035 0xc3c00d42b5856a))))) (q (q (q (q (w 0xc6618c801a861f 0x6a2d1c6270035 0x196c00d45ab8cae 0x16de33b801a8b5b) (w 0x6a2dec66f0035 0x199c00d45c18cbe 0x17162f6801a8b87 0x6a2e3c6630035)) (q (w 0x175400d45c98c7e 0x6600c831a8037 0xc6a2eac60b0635 0x5418d40118022) (w 0xc6e30c85d4802b 0xaa22b7c6170add 0x5bc2c542a98c12 0x16360b7858c8b17))) (q (q (w 0x1622220c16f0881 0x180c2d1416f82de 0x168e30685aa8b13 0x16da2d5c60f0b59) (w 0x186c2de45ad8c42 0x16f630885c08b6f 0x17122e0c6150b85 0x184c2e345c38bca)) (q (w 0x171e30385c88b8b 0x1baa00dc5cd0035 0x13ac12b45c98556 0x92412387188b9b) (w 0x5400c86728bab 0x135a2f6c6c30022 0x192226bc4990702 0x146a305c641059a)))) (q (q (q (w 0xea41d68397059e 0x10141bd84348c1b 0x189e23787928c1f 0x1c5a31fc14f0e69) (w 0x95232bc3930722 0x38c28d465b8e12 0x198e0c7844e8cbf 0xda61b4836f0615)) (q (w 0x1c62333c25d0359 0x1214265466b8496 0x16cc24b466f8906 0x93413046778b0a) (w 0xe7a37ac0e30dd7 0xf4c1cd4709818e 0x1e4e04a81468e2f 0x11423ddc00b0a71))) (q (q (w 0x21c05c47c3831e 0x1f1e0c682628f8b 0x1f2604a80890161 0x197a3e5c36f0849) (w 0x13fc362465f81ce 0x13f23e6c4830912 0x92c27747cf8912 0x1f4e27985008fa3)) (q (w 0x1f560bf85210aa9 0x1f5e15782ab0735 0x11423ecc2c705f9 0x7fc13247db89d6) (w 0x120c3e747dd8402 0x1f7e0f385028f9f 0x36a3e9c2810fa5 0x10422840db8f76))))))) (q (q (q (q (q (q (w 0x18c068810e8f77 0xd141a5844c8fc3 0x1eee01f87ba8fc7 0xf8a26fc4af09bd) (w 0x160c28d85970196 0x1b408747e58b0e 0x1fa602d87668fcf 0x1f7a3f5c0250355)) (q (w 0x12bc28947df83d2 0x1b5a3f6c50b0a1e 0xed23f7c31d0642 0xa2438c404d809a) (w 0x1fce27885008fe3 0x1fd610f82250ad1 0x6400880150b79 0xe441cd47f78d42))) (q (q (w 0x1fee16383b08ff3 0xbea3fec0870169 0xa5c28547ff856e 0x1c5e1c887169003) (w 0xed2401c49f0995 0x16da402c0e1058e 0x201e35f8019002a 0x12fa404c289054d)) (q (w 0x25405842198432 0xbdc1a284229017 0x1f5c32c480d86ca 0x8f411b81e0901f) (w 0x143a408c4db0ef6 0x1f8c21148138822 0x204625788108fc7 0x125415f85770b65)))) (q (q (q (w 0xe740f880270b67 0x205e0cf81c6902b 0x2066149819304bd 0x197c40dc19504c5) (w 0x20762b485650a42 0xd0e1a1833f0899 0x11ec40847e38fc6 0xaac17b86549023)) (q (w 0x102c1d7481f855a 0x143c250844e9043 0xb9a411c50109c6 0x1de222ac45506b2) (w 0x3e437e4825829a 0x123c2214827876e 0x20ae03e85889053 0x1dc0ad80f7023d))) (q (q (w 0x128c165844c905b 0x18a42348630905f 0x47402281209063 0x20ce07c811c808b) (w 0x1b3a41ac0890171 0x11bc31b47a18f42 0x37406f8588906f 0x37c03e81189073)) (q (w 0x26410880b09077 0x21401542118a4e 0xf541f68420907b 0xa243ef82a6907f) (w 0x1bd40c9866a9083 0xe72335c26504c2 0x174a1e2c3c1078a 0xd8c1c382f900d2))))) (q (q (q (q (w 0x1d92421c2ab055a 0xe7a422c2af055a 0x211e15582af01a6 0x1f5a421c8430ca9) (w 0x53c084484987b6 0xbe61b182f89097 0x1432426c24509dd 0x86c0a3484f896e)) (q (w 0x11bc40f48518a1a 0x10da429c3630caa 0xe1c21d485582be 0x1964424867490af) (w 0x216e050814690b3 0x198242ec4af0a0d 0x15417c485f90b2 0x3e4201811b086e))) (q (q (w 0xedc15582ad02ba 0xaac15787090caa 0xab41d542f98cb2 0x11d43124861855e) (w 0xab402a808105f6 0x144433648638556 0xdd4037486588de 0x14442cf866d0a5a)) (q (w 0x24002830507e6 0x1620a81010612 0x14004c1a104cd 0x219417d881f060b) (w 0xc2632a82ab055a 0x19b41c0837b0021 0x10ec1b182f708de 0xab443181190612)))) (q (q (q (w 0xfac32a82ab0cd2 0xe9c32c8705018e 0x38415582af055a 0xbe432e815d10c2) (w 0xaa217cc12b10be 0x203a17cc2f9024e 0x1014286430987a2 0xaa2431c4b50a5b)) (q (w 0xbe2433c0190022 0x11d417d42f98612 0x1b4434c2ab055a 0x101e203885a90d7) (w 0x5f242dc4090a19 0x211c32c486d8aa2 0xbe42f5886f8c7a 0x21c6250844c85f3))) (q (q (w 0x21ce1b183d1086d 0xeca17cc2f90ce1 0x5243ac3af009e 0xec243bc38106f6) (w 0x56421c42df85be 0xaac157870890f3 0x102421c487b8cb2 0x141c10c850a90fb)) (q (w 0x21fe06382548433 0x25404486f9028d 0x46a37cc6690c12 0x1c2615582af0e12) (w 0x210c40f846f0cd9 0x1ec2421c65506c6 0x19b433282e10336 0x782440c46f08d2)))))) (q (q (q (q (q (w 0x2cc05b8089046a 0x15403485d3012a 0x1894421888105f6 0x1824156865510d6) (w 0x211432e82ab0cd2 0x1972421c12902b2 0x211607080fb10c2 0x1892384c7090cb1)) (q (w 0x21a602a807b10d2 0x17ac0ae88450e12 0x1be405947099086 0x10ec002806b0ba6) (w 0xc2440f82fb06c6 0xabc15683a707d6 0x1974155815d0252 0x19544228709076e))) (q (q (w 0x216433088430bd6 0x19b237cc2f90ce2 0x2194237843b10ee 0x1ac00248458cd2) (w 0xd8c04a843b0ba6 0x211440f82fb0df2 0xfac155830902ba 0xedc32e82ad074e)) (q (w 0x210c2f586550e12 0x198417c86710256 0x195443482af10b2 0x198417c88430bd6) (w 0x462002c67110b2 0xc1421d42f981ee 0xd8c02a815d0232 0xbec06383eb01c2)))) (q (q (q (w 0xe7c37b8861103e 0x197415582af055a 0xc2432c8655076e 0x1efa182c86f0bd6) (w 0x102409a813303ee 0xc2400286690c12 0x11a4332846f0cda 0xc1632a830510ca)) (q (w 0xaac18280c70e09 0x17ac1db865d0cb2 0x21bc2f5815d10de 0xc26288843e860b) (w 0x219a21ac4010869 0xb7a2e9c669002a 0x7ec16242df81f6 0x207c432887c8ccb))) (q (q (w 0x58c18483630caa 0x211c2f5880f07a2 0xc2618286590c7a 0x19741fc83ff0ba5) (w 0x214c21b83eb074e 0x10da2e9c2af055a 0x4cc2e9832f0812 0x17ac40783d102c6)) (q (w 0x196431e8005108e 0xc24336830510f6 0xc161fd83ce800b 0xc261a883530a19) (w 0x13321e7c2890e7d 0x19c22e9c23106ea 0x8bc2664005800a 0x1be614382528bd7))))) (q (q (q (q (w 0x1c261c2808b0171 0x217a39fc3db0735 0x59c21e4005800a 0x207e1b1843a901f) (w 0x1b92421c4010a0d 0x1bb413146e581a6 0x4400c85aa908b 0x16aa423c693002a)) (q (w 0x4ca429c0dd01be 0x1c6242cc3e70116 0x20641318291017a 0xe3c1d5471984be) (w 0xc9c1e0830a90bf 0x2196257845c90c3 0x108a433c0eb0da9 0x20ba434c2fd020a))) (q (q (w 0x354292482f88ca 0xf6c3ae486b819a 0x5400c85c290df 0x1ada43bc5fb0022) (w 0x98243dc46908de 0x782376c0eb0dda 0x44403427984f2 0x175412a48078d7e)) (q (w 0x1c0e07b87028bab 0x1d4243ec3b90239 0x1f1c0be48818732 0x1594290855101de) (w 0x7bc28148838ad2 0x86c1af84be910b 0xa2c44282528437 0x98c02183aa897f)))) (q (q (q (w 0x5b437c488581de 0xeb20b4c60502d2 0x55408c416d858e 0x221e1ed86f08c0b) (w 0x113a444c49509fd 0xba420f488b88d6 0x11641ac82e4911b 0x1f2e1ec87ca911f)) (q (w 0x10fa3ccc2350f31 0x5a430f489186a2 0x46c163878082d3 0x1636158858c8c3f) (w 0x162a0b7c2b102dd 0xac4220458b8562 0xce619c86648563 0x2162220c5110c1d))) (q (q (w 0x120c430460f82ca 0x19de24186768ccb 0x1fba42cc22b1011 0xf6418547ef87be) (w 0x1eb4418486187a6 0x12e420285069063 0x22562c584ee9127 0x215a28ac1690a29)) (q (w 0x3941d548578a22 0x22661668897872e 0x97a44dc3bb0871 0x113a44ec26b04da) (w 0x80c10087578eae 0x2286166844c913f 0xe72451c0eb0215 0x166c1f948a589d2)))))))) (q (q (q (q (q (q (q (w 0xe6a454c567114f 0x1454455c30b07ae 0x98a456c1690a4a 0xe6a457c0ed049a) (w 0x1fc23a1c3df0e86 0xe741cd8501004e 0x82424f47f182d2 0x145c29a80d69163)) (q (w 0xd0417e48b382d2 0x5fa45ac2c90dee 0x89c1bc48b783ca 0x15340bf42298452) (w 0x34c06587d486f3 0x6ac08581e501a2 0x1f560b4806d035a 0x171245cc4bb0a1d))) (q (q (w 0x1e6a45dc0f701e6 0x10e23cdc45f091a 0x3bc45948919122 0xed245ec0eb01da) (w 0xf9c21d48bf8802 0x82426648c18702 0xa2428048c383fe 0x85c0fb8278918b)) (q (w 0x50c1058133026a 0x97c01f80f0826b 0x57c0a041f784c2 0x9e62c082d8842f) (w 0x4236cc2470db1 0x1082463c38306fa 0x145a464c423063e 0x5a4005451782d2)))) (q (q (q (w 0x14660b485188017 0x149232bc1690cad 0x5a428d452582d2 0x14860b485208a37) (w 0x15aa2b4c1690ad1 0x5a42b2456b82d2 0x147e0b4851e8acb 0x7522b0c1690ac1)) (q (w 0x5a430641d582d2 0x150e0b485428c1b 0x1f923fac1690fe9 0x5a406d47e582d2) (w 0x197e0b4865e81b7 0x19aa40ec1691039 0x5a438c466b82d2 0x17560b485d48e33))) (q (q (w 0x220a435c16910d5 0x15cc15f416982d2 0x37406f86729107 0x14842af816a9197) (w 0x233e2c18596919b 0x178a468c5210ad1 0x14a2469c68906e6 0x14842aa48d58a2e)) (q (w 0xdc426648d782fa 0x4400a85c491b3 0xc2a46dc6ad0032 0xa443fa48dd8a4a) (w 0xbda46fc2a3054e 0x13ac22748e18592 0x7e409b48e384c6 0x5cc3a341fb83f6))))) (q (q (q (q (w 0x95401288d68e8f 0x21ac2c548e584a6 0x22ca473c2cd059e 0xfb42c348e9817a) (w 0xae446e48eb87de 0x1e9e0c387a691db 0x23be12280eb04c1 0x1162478c18708bd)) (q (w 0x14422b48f388ee 0xb6247ac48d08b2 0x161a2bec5870afa 0x63c12f48f782de) (w 0xfac28348f9848a 0x42a47dc48d083e 0x124c2a148fd81a6 0x24060c7873c91ff))) (q (q (w 0x3843cb490381d6 0x241e0c781ac920b 0x9e2484c6e10d05 0x13b43b242798a4a) (w 0x5bc277490b84c6 0x243e07683a8921b 0x2446027804b0f05 0x123422c88f50a4d)) (q (w 0x76c121847703ba 0x90e23c81dd83ba 0xa3c0c387150c99 0x1234121850f08b2) (w 0x245614386c69227 0x123448bc28f0a1d 0x14412184589233 0x1044489491b891a)))) (q (q (q (w 0x244e18b891b05ca 0x90e246824308b9 0x123412181b308ad 0x1c8a0d9c91303ba) (w 0x21c15941dd82ea 0x31c1e881370126 0x1b1c14687050eba 0x77422182b70d26)) (q (w 0x76c48a82a70292 0x874245831103be 0x24c05687688487 0x1ab42fd8137076e) (w 0x21bc06983d1018e 0x1b1c146875d0cb6 0x77422182b70d26 0x77c0ed82a70292))) (q (q (w 0x1a8448a821d0916 0x100428740ad8486 0xa3c40941dd891a 0x2b43264243891a) (w 0xa362348682815b 0xa82188c48d1085 0xa142b54769850e 0x53c152481384fe)) (q (w 0x246e28c853e9227 0x114428c82cd0a7d 0x99412f84eb049a 0x6cc35a8669051e) (w 0x14fe16687a0849b 0x1eaa038c8d500e1 0x9323d0c2d701de 0x63c483805f00ce)))))) (q (q (q (q (q (w 0x19e0d986b5043a 0x19a0d9c48d0a11 0x8740d9828f1226 0x19e34180ad08c2) (w 0x133c36384fb11f5 0x177c12086bf06e2 0xa3c15082a502a2 0x118410e86830366)) (q (w 0x19e05680670c6a 0x19c26984150a25 0x15442b24067815a 0x13c41eb84fc815b) (w 0x1234204850e8367 0x193414382a1051e 0x19c356821d0d8e 0x19343a986c680cf))) (q (q (w 0xa3c42d424d818e 0x63c3ed825e89a7 0x142603681ae89f7 0x150a3d5c17504a5) (w 0x21a41d647db894a 0x21a61b882cd08ca 0x228247dc2870e45 0x196a450c6cf09d2)) (q (w 0x53c153491381a6 0x247e02582e6923b 0x97a490c24704a5 0x147c2d749238496) (w 0x249e28c856c924b 0x146a494c06d05fd 0x1932495c565031a 0x230c132492d850e)))) (q (q (q (w 0x13c41e084fc9187 0x108c1ea8368925f 0x3a429249318842 0x242435a493381ca) (w 0x17ec36d864c9213 0xa822fdc92d0d26 0x24d6144892d8456 0x13222fdc5fb0d8d)) (q (w 0x165c1f0493783d2 0xf6421245838b06 0xf401d890a9273 0x9cc092493b81d6) (w 0x9ce2b0855a824b 0x24f61a0834505ed 0x1d0a139c27302d5 0x5742fd493f871e))) (q (q (w 0x250e0c384529283 0x54a4a2c4090a0d 0xa8415186bf0462 0x143c283828f0a22) (w 0x10242fd8101091a 0x35428d85490d5a 0x9143a88885019a 0x193433486c7050e)) (q (w 0x13724a3c693071e 0x1afc2ef8511070e 0x122c246822f045a 0x21cc267406780ce) (w 0x23940f784bf03ca 0x98401f82530cd2 0xa1c12289410e2a 0xa1c03382a08917))))) (q (q (q (q (w 0x1d44066848a80cf 0x1004326828700ce 0x1afc0ee828f0d8e 0xedc18886930a22) (w 0x1ab44a386a10bf6 0x77623a868280cf 0xa36033828d0d85 0x1ab420489190e29)) (q (w 0x1ad422c81870c9a 0x19c230848d051a 0xa36271844e80cf 0x1832188c18f115d) (w 0x1a0c0b4856501da 0x115c47a82e48917 0x9740b6879a89bb 0x77c30c81db030e))) (q (q (w 0x177e148854282db 0x5dc14882930915 0x120412982a102f2 0x122e32682450cd2) (w 0x2114306c0ef0a35 0xa442b246ad915e 0x68c356871510e7 0x122c0bc8177043e)) (q (w 0x914334848104a6 0x193431a89150c9a 0xa840d187148917 0x914129891911eb) (w 0x18d424583eb122a 0x5b4484448b8c9a 0x145438b416d84ba 0x3641b7837106d2)))) (q (q (q (w 0x8ac0f78535099e 0x3bc2b285170a4a 0x5b445788450d5a 0x19a424082910526) (w 0x94c01285fb0202 0x1934122806704aa 0x3bc07688e482db 0xa84130822b06df)) (q (w 0x122c0d0866902da 0x13720b6c64d048a 0x137618b848d08f6 0x15b40f281510465) (w 0x97428c82a10546 0x14fc0ca86e101da 0x1a0c26e86b51032 0x94c012816d0d7e))) (q (q (w 0x9141d1866904aa 0x19c24581a10c9a 0x148406a839c82db 0x1b442b5856910c2) (w 0x19c33484811032 0x47a26ec38f048a 0x6dc0dc811f8772 0x137435a879b08ae)) (q (w 0x221416380e101da 0xe3c37b86d502aa 0x5b4142827f0d26 0x77c30c848d03b6) (w 0x9141d184150bf6 0x5b624580670c9a 0x12040dcc86d0ac9 0xa9c20d84ce83b7))))))) (q (q (q (q (q (q (w 0x1e820efc22b03de 0xa4c0ed4481832a 0x9424581a10522 0x94c35f81df04aa) (w 0x19c326816d048a 0x13741b7826089bb 0x68433486bf03be 0x19c129816d0916)) (q (w 0xa9a0efc64d048a 0x76c0f284bf0832 0x91414882930d8e 0x249c11941db80ce) (w 0x7940a880ef01da 0xa8c38a826103fe 0x77c26081db0542 0x19a412a8253004a))) (q (q (w 0x122c0d0864d048a 0x193448a806702da 0x814106844e82db 0x1c540d1825283b7) (w 0x122e12282a103bf 0x2e0fb800b0a81 0x94c01f80bd004a 0x9143a886ef0e2a)) (q (w 0x17ec08086690c9a 0x5b60b686a10486 0x5b226ec3db0a01 0x18d20b6c64d122a) (w 0x776361816d03ba 0xb9423484570d69 0x118418b848d0d06 0x1c0a18bc6c302da)))) (q (q (q (w 0x93418b807b0772 0x19c0ee84150bf6 0x77606a851a80cf 0x1a0c23484590d69) (w 0x90c3268715030e 0x5b4230848d00ce 0x5d438040678d86 0x16c074810a82db)) (q (w 0x93602181ac8487 0xc5e1a583410999 0x23a2246c14b0ebd 0x1b541d3853f8082) (w 0xe6a2a0c005071e 0xb5c1d545fb8a2a 0x18d649985250c33 0xc2c15f83c10ff1))) (q (q (w 0xe442f464d8af2 0x6460c882d7035a 0xb5e2bc82bf1155 0xf82334c3c309dd) (w 0x102442b4683860e 0xeac02d824c8d27 0x1fca126c9330a4a 0xf4c2c346a187ae)) (q (w 0xe9c4648421067e 0x19aa356c38f0846 0x24cc43046b58526 0xe7420c83ef0212) (w 0x10c0d546bf871e 0x3a402d83ab0d87 0x1b462c983e08d8f 0x150c2d784f31111))))) (q (q (q (q (w 0x13fa370c3d70ac6 0x1b84368470389e6 0x132435e46d18ac6 0x1c5e192839a8dc3) (w 0x21841cd831d0849 0x149445b86c68f37 0xfca126c557049a 0x13dc27746c7868a)) (q (w 0x211621b86aa8f43 0x21b60d588b70359 0x222601182ed0a29 0xd1401182ed0e59) (w 0x43a455c3ab0216 0xe7435f84190046 0x22aa35fc38f073e 0x219c1e2890981d6))) (q (q (w 0xe7c19186330c4a 0x22aa48ac38f073a 0xe7c19186d5078a 0x229a455c38f073a) (w 0x8c426748a78a32 0x1e6e3cd830a9233 0x249e24184890e3d 0x2426155864b1211)) (q (w 0x1224243824909dd 0xeac08588ab1112 0x524422830a9157 0xeec08783630682) (w 0x24cc28a806d0e96 0x4041d180e5074a 0x22ac155824307d6 0xf441e282431212)))) (q (q (q (w 0xe741cf83230556 0x194a072c867071e 0x6243ea424381a6 0x19343e982cf0fe2) (w 0xfcc18183c1078e 0x90c0758765068a 0x219c12685a50c96 0x39406580d30c7a)) (q (w 0xaf432040e5871e 0x3941c780d1073e 0x193414f82588c9b 0x1f841cf8029035e) (w 0xe3c07280d100c6 0x19360a7842481cb 0xc2c430839b063a 0x1afc06880cb049a))) (q (q (w 0xfbc1c7863d0c96 0x936072886707da 0x34c1ce84190dc9 0xe3c0728867049a) (w 0x936143825481cb 0x39431180d31229 0x1b9625789448d7f 0x14523a5c5110cfe)) (q (w 0x1f56020800501da 0x1f86277825b10d9 0x1f823eac3230fa9 0x1f862c585550786) (w 0x3b429285210616 0x1f5416482ed059a 0x1041918005071e 0x1f5415e86888fab)))))) (q (q (q (q (q (w 0x1f561c783a70daa 0xf5c2a182810da1 0x1c0e14087028da3 0xb340c7871d0a29) (w 0xb2446e471d9112 0x1d2c3424845857a 0xcfc1a385eb0cfa 0x3b438e88450afa)) (q (w 0xc8c00287d507ae 0xe9c020839d073e 0x1f822bec6d5071e 0xaf442285250a42) (w 0x3b438e8889071e 0x19ba38ec3230082 0x192c2be474b845e 0x1f5613884ee8afb))) (q (q (w 0x1c743f0c3db0d11 0x1b541c783a7000a 0xe741cf857d0c96 0x7c3f5457d871e) (w 0x7c01281ae8e3b 0x22ae0ae86928fd7 0x17f446ec1650d25 0x175a2e5c5f50b96)) (q (w 0x121c27745d78d26 0x175c34246938912 0xd1c26445d782c6 0x8842b24909867e) (w 0xe9c013853e8443 0x141c786d50736 0x24562be86bf0a7f 0x25060bb828504b1)))) (q (q (q (w 0x14a474c00511d1 0x12bc22b4945812a 0xafa4a4c477128f 0x165c2b185750592) (w 0x15d619183e10b26 0x165e16482cd11ed 0x1cb42b882d30561 0x13e42778597057e)) (q (w 0x1e82158c3230aea 0x1e8616485970b0a 0x1f363e682870d89 0x23de1ef83d70b0d) (w 0x6aa110c2270441 0x159411081ff00e2 0x2482110c0050a36 0xc0434142278506))) (q (q (w 0x21142c686688d07 0x1a4c1ce839f0646 0x19a6166838f048a 0xc7c38a81a505fd) (w 0xf0c2d383e10522 0x9141c788e709de 0x1592490c3990b32 0x83a4a5c1a90312)) (q (w 0x1fd41498189040e 0xae442284f502d2 0x2484473839b09de 0xb2416684a90cd2) (w 0x16fc290838f0d26 0x81e0bb82450a4a 0xe741cf83230a29 0x13d60c78718841f))))) (q (q (q (q (w 0x17ee18086830bf5 0x253606a81790e01 0x14841c78669041d 0xbb43334669929a) (w 0x2484117839b0542 0x14941c7820704a2 0x3b40778669129a 0x9fc3fa894a840f)) (q (w 0x199e1228253050a 0x23dc28187170615 0x199c12882070d42 0x14941c782450d26) (w 0x19a44a685210a36 0x81e16480ed01de 0x17ea38bc1a50e29 0x13d22fdc5250b32))) (q (q (w 0x9e4122869302ee 0x2486002838f0bf6 0x94c0f3889d0441 0x9e40c789210352) (w 0x91434980050bf6 0xa4c2b241e7871e 0x8b427782a104ea 0x237c27a81530b1a)) (q (w 0x14333828702ee 0x8862a482450d26 0x1428d8521071e 0x2534334820703ce) (w 0x3bc07686bf000a 0x79c2a0857c83cf 0x1b5435f838f074e 0x227627384fc840f)))) (q (q (q (w 0x1b541d381e70ca5 0x8a42b54921871e 0x159c277858f09e6 0x23dc1eb816f0616) (w 0xb2417f831f1242 0x9c1cd87eb000a 0x96c349818f0312 0x81c012801f0356)) (q (w 0x1b541d381e70afa 0x22ac3274229871e 0x8bc2e885cb0cfa 0x1afc11483d1045a) (w 0x81c013839b0fd6 0x1b541d381e70afa 0x1a4c3d041e7871e 0xf4c440824f04fe))) (q (q (w 0xba415c81af083e 0xe3c1d3800505da 0x21ac3628860840f 0x81c1cd8229873e) (w 0xb2436a8041000a 0x2202103c38f074e 0x8a41748423053e 0xb240208005071e)) (q (w 0x93e446839a8453 0x952114c38f0452 0x211412487a10faa 0xe7c2c7c38f0b2e) (w 0xf4c1ec886110d6 0x81a2e5c2c9071e 0xe3c36a83a70452 0x81c1ed824e840f))))))))) (q (q (q (q (q (q (q (q (w 0x19a2103c38f074e 0x1b54002804101da 0x8a61cc838f074e 0x6b4128825d0541) (w 0x1ab40a880710cce 0x2f406a85210a36 0xe3c1d38041000a 0x91434940718daa)) (q (w 0x77a038c38f00e2 0x1ab4123827f053a 0x354290851b0fea 0xe9c0208005017a) (w 0x1b5403886c5071e 0xe3c114839f040e 0x145418e841e80e3 0xe741cd80bd01aa))) (q (q (w 0xe9c020800500e2 0x79c10386d5071e 0xc7416b40718d7e 0x107c06a886b067e) (w 0xf6c1ce839b0f9e 0xe9c020820700e2 0x79c002838f0daa 0x13bc13888de80e3)) (q (w 0x1e842cb8585083a 0x1a2434982c905fe 0x940d583a704b6 0xe3c36a8541003e) (w 0xf641e986bf000a 0x15f41cc81e707b6 0x1c448a41df80e2 0xb3c2c7407183be)))) (q (q (q (w 0xae4167884483bf 0x81e01e86c283cf 0xeac01f80390355 0x105c2c14207840e) (w 0x25041918677099e 0x1d2c1ce839f078a 0x133a114c22f062e 0x93e1b4830b064a)) (q (w 0x106c26783250ced 0x81c0bb8251054e 0xc5c3a5824f10d6 0xfb41c78229045e) (w 0xa9c1288206849f 0xe6c430841910d6 0x8bc18b874b049e 0x145a114c38f0452))) (q (q (w 0x15d42c983ab01da 0x30a127c32307c2 0x3b41d540c381da 0x1cb428d81df04e3) (w 0xc8c12783ef11d6 0x25341ce839f078a 0xe3c12288850d26 0xa4438b82fc83bf)) (q (w 0x169c1a283410bf6 0x13bc1e385a507e6 0x199c0bb84f50b16 0x146c290886b0d26) (w 0x91444281df019a 0x93e4a68005071e 0x162c27782750b4d 0x9d6122871508a6))))) (q (q (q (q (w 0xa82127c24f00e1 0xeac13a825d0346 0x94427a82d90952 0x1484114866702ee) (w 0xae41f685bf0b02 0x21ac1f788610736 0x33428d869311d6 0x914442894d03be)) (q (w 0x1c4002824f071e 0xc2c18b849483bf 0x114c0d282fc8453 0x93e2bc858b057e) (w 0x12fc28183250451 0xa1c3e987f50d42 0x8a62da838f0d26 0x239c16bc3c709dd))) (q (q (w 0x107625788f287c3 0x13fc24a816f0b61 0x149412744a989de 0x22a407683410696) (w 0x13e415884ef0756 0xf1412a83db07be 0x25341ce839f0e02 0xe3c12288850d26)) (q (w 0x14841ed8220849f 0x221412780cd0a36 0x2534002838f048a 0x884114839a8443) (w 0x93c066886b0a42 0x77c03886bf000a 0xe3c1228885129a 0x88644d85f483bf)))) (q (q (q (w 0xafc114c5770aa9 0xe401f82fd10da 0x41a283410756 0x21b401f83aa849f) (w 0x1cb42aa82cf00be 0x6000824f0b0a 0x193a127c0ed0dd5 0x21b2158c649083a)) (q (w 0x3bc0c683ab007a 0x133a27ac54f0a32 0x1c4c2864541845e 0x1e8c22884a109d6) (w 0x22f41d54575831e 0x15f60ef86528aef 0x12b20f0c06703c1 0x19c3df44ad80ce))) (q (q (w 0x164e03387c08b1f 0x52008c0670021 0x19c00c401580ce 0x165e03388108033) (w 0x4d22fdc067118d 0x19c3a3413580ce 0x9c00288b280cf 0x19a63e786c48ccf)) (q (w 0x19de29c855302fd 0x1852356c1ef02fd 0x1afe0b9861b083a 0x35a361c4f30fa1) (w 0x1cb429e87b3017a 0x14f601380050616 0x81c0c88553116d 0xe3c06b88b30a72)))))) (q (q (q (q (q (w 0x684072800503be 0x14e600885c68323 0x199a0c8c3110321 0xc461278265031a) (w 0xa240d786ad0a05 0x150c2a887f505da 0xfbc47585850e5a 0x140a2a9c7d307da)) (q (w 0xc7419284250536 0xeac18882930aa6 0x1cfc3348027117a 0x77c038838f07b6) (w 0xc460d080e5000a 0x1c103867701ad 0xeac1a288a8840f 0x5bc16b83f28aa7))) (q (q (w 0x6240ea85650b3e 0x81c45980bf115e 0x1445e83ab068a 0x140c19288a883ab) (w 0xc440ea82890d42 0xeac1a281910fa6 0x77c1cd8027117a 0x1c41c780e5000a)) (q (w 0x22f42a941918342 0xc4400281df071e 0xf7c0d080710782 0x24342b241d58322) (w 0x1fd2103c28109f2 0xa8c27981530a96 0x96c12e82070952 0x1b441a283ab040f)))) (q (q (q (w 0x894116822f031e 0x7543f5871d043e 0x1c41c7819107be 0xc440d080e5000a) (w 0x6460d081df0c96 0x15a20eac153054d 0xa94144825b8526 0x1b0c0a987f511be)) (q (w 0x22d42a3858d00d6 0x410784f50a42 0x3b41a587a303be 0xe7c45483450756) (w 0xe741ef8887078a 0x1c407280050322 0x81a000c38f0342 0x6ac10f8225045a))) (q (q (w 0x40148023035e 0xd2c1d587a30bd6 0xe7c45483450682 0xe741ef8887078a) (w 0x140388191071e 0x77c32581a101ca 0x60d0857d0342 0x882038c0390359)) (q (w 0x16b2072c5fd0a22 0x91444241918032 0x14e20d7c86b0357 0x81e00c81df802a) (w 0x6fc0dd88290995 0x16417e41bb843a 0x88625f88e480b3 0x11f40c1849b0885))))) (q (q (q (q (w 0xc0418183f285af 0x4400c85888623 0x13d614b884e8953 0x6ba27cc29703c1) (w 0x24ec28d41af871e 0x17a4065865f021a 0x3bc3ee4539835e 0xa4c12782a50a36)) (q (w 0x15f642085688a97 0x106c47585390615 0x9c1f683ef063a 0x33412282208a73) (w 0x17a4110c2870356 0x429c864d0c02 0x1f5c1c7839b0de2 0x15f63e9857c8a73))) (q (q (w 0x123c27387ab0885 0x15f22cfc5030a02 0x14f40b5454b8a96 0x1c12788af0526) (w 0x23ac29b855d01ae 0x14de01383ed07de 0x14da29ec0870069 0xfb41f7830b035e)) (q (w 0x15f614385028a6f 0x24fc281829b0dd1 0x1f5c32988bd0ccf 0xe3c1cd8325004e) (w 0x19dc2be86888cef 0x1bc408085368cef 0x41c7839b0fae 0xc9433b84248a6f)))) (q (q (q (w 0x199a33bc31d0572 0x199e1c7839b064a 0x14e2361c4e704a5 0xe3c1cd86770a6e) (w 0x1ad413c45378de2 0xe6c49d82ed0fe2 0xe3c1d588c50fa6 0x15de1a285768a73)) (q (w 0x10c28f829304c9 0x35e06b88b30a6a 0xa4c224856b0b15 0x2fc12788af09de) (w 0x231445e83ab01ae 0x152a05fc8a9078e 0xfcc333859d0b42 0xc0c1808027117a))) (q (q (w 0x15da06bc38f0736 0x1bc41c7839b004e 0x125417484cc8603 0x19ac2d8820904f2) (w 0x994021851b0fe2 0x14e4086829b053e 0xf1c49786a1118a 0xc0405f45399152)) (q (w 0x540c840bf8202 0x8841ce41918022 0x3ac29c4221871e 0x17a418080cb0eca) (w 0xe3c1ce839b004e 0x411080bf0fa6 0xe6c01380050a6e 0x2fe3e9838f073a))))))) (q (q (q (q (q (q (w 0x2fc192857d01ad 0xe6c1ce80050a6e 0x79415040bf871e 0x163206bc25311ca) (w 0x13dc2b284ef0326 0x97406b827f050a 0xd141a583ab04ea 0x146c000838f1152)) (q (w 0x169412283110a42 0xa4c224816a84eb 0xc061d2826104c6 0x114c0a9862705b5) (w 0x7940f7825d054e 0x91412988e501ae 0x9fc14285688893 0x163440c844909ef))) (q (q (w 0x13bc18083ab0d12 0x157c13a8307078e 0x16fc28d85210a92 0x3340d781ab048a) (w 0x405f865301a6 0xe6c01380050a6e 0x191a05fc38f073a 0x140213ac5f501a6)) (q (w 0xb3c1d543018d86 0x112614b8850859f 0x14de2fe80d30c9d 0x1ba29cc2971171) (w 0x418b88b50462 0x152e22485928a93 0x672167c0ef059d 0x22d20cec1e1052e)))) (q (q (q (w 0xa04151429780aa 0x22a41a2885e8aef 0xf6c1ef88a88b17 0x1cac1a280bf0782) (w 0x18f42f486530b3b 0xf6c1e0858a8b63 0x22a22c5c0bf07be 0x162c0708119052e)) (q (w 0xf7c31e83c10c82 0x2fc1ed864702c6 0x37407b85c6852f 0xb5c2a5466781be) (w 0x14ac2a4864f0a22 0xaf407685191152 0xdc33386410b16 0x37c1cf85c7056e))) (q (q (w 0xe3c14b80c701ba 0x188c31e83c107d6 0xf7c08086070002 0xf6c32385b102c6) (w 0x3842a94297817e 0xf7c31e83c1071e 0x7822a9c0bf07b6 0x193c28882d70892)) (q (w 0x8c28c852b0a92 0x22d449e8129056e 0xb3c07688a9026a 0xfac1c786410b16) (w 0x188c31e83c107a2 0x58c1ef81010c0e 0x405f83db0c8e 0x85a2a4c5b10aa6))))) (q (q (q (q (w 0x8c42e88095025e 0x22a41a583170376 0x193c323863d07d6 0x171c21c82b70a22) (w 0x37c08b8115073e 0x154c2a480c701ba 0xf7c3238163052e 0xf441f5838f07b6)) (q (w 0x431180bf0782 0x171208ac6530b62 0x22a208bc0dd01be 0xf6c1e083df0cc2) (w 0x8f40f0412f817e 0x24f433e41bb846e 0x4bc1ed82871102 0x30a097c115017e))) (q (q (w 0xa428d824f024a 0x9140d78257073e 0x30e2a2838f0356 0xf6400288eb10c2) (w 0x45405f83c107de 0x1694435839e824b 0xf0445483f30646 0x16640618594835f)) (q (w 0x6ac1e081af0d06 0x49400280c3871e 0x49608a80bf025e 0x2392097c54d02f9) (w 0x8ac47241af819a 0x39214bc287062e 0xf441f583a302b2 0xeac07682970b3a)))) (q (q (q (w 0xf7c1e088a9068a 0x6ac1228005017e 0x4540928415071e 0x79405345458002) (w 0x15142eb88e503da 0x145c2948075052e 0x220407680d5127a 0xa1c1d5875104a6)) (q (w 0x22a41a28341069a 0xf4400083df0b3a 0x49420a80bf0782 0x14122838f0356) (w 0x105405f80c3022a 0x2fe08a8005024a 0xe72061c07b023d 0x17a208ac38f0a7e))) (q (q (w 0x45208fc0bf10ce 0xd6428341158202 0xa5e014820e824b 0x14521a6c3db0b95) (w 0x2f4013831d05d2 0x14378841f0736 0x1b541c783a70082 0x14a61ed86528a2b)) (q (w 0x1f8229fc0bf0a2a 0xe9c36a8041069a 0x2fc28a853f071e 0x49c09a434d800a) (w 0xf2627883c88a2b 0x31c1cf88450c81 0x17443d4864e8a7f 0x14c21d80950a22)))))) (q (q (q (q (q (w 0xbfc03d819b06c6 0x146c00e801f0b8e 0xb240f388f70e0a 0x4d4320860b024e) (w 0xf5c1e882c7000a 0x58c30380010c46 0x191c076853f0812 0x10408a83df07ae)) (q (w 0xe3c36a80e1074e 0x104c46d4115800a 0x1444365453f881a 0x47c08a86528a8b) (w 0x17d208ac0bf069a 0x47e1a680bf10ce 0x92401481e7041d 0xe3c12a8259073e))) (q (q (w 0x29c0ea420f8d42 0x239403a81ed03ca 0x23dc19f83490592 0x151c122822104a6) (w 0x35428c851b0a56 0x1d6143820f017a 0x29e1cf829704ad 0xe8c43e80c3022d)) (q (w 0x1abc25085d28187 0x1aa42ee886508ba 0xb340e08083036a 0x31c1dc867d0236) (w 0xb1c000862f0746 0x149444a411782aa 0x79c01482cd0786 0xe741cf8701014e)))) (q (q (q (w 0x3b40aa80c3022e 0x3841d38041048a 0x1984317811f0daa 0xd3405f8001071e) (w 0xc9415f40c3822a 0xe3c1cd857d03ce 0x45e14386a1000a 0x3940be84931211)) (q (w 0x45c12983d111ee 0xd3400083a3050e 0x30c12281590812 0x21ac2bc851b10ce) (w 0x10406a85170a9a 0x3b4002838f074e 0x180405f81150daa 0x1802072c0bf10ce))) (q (q (w 0x9140728255050e 0x39608a80bf10ce 0x1d208bc08f0069 0x10408080050002) (w 0x47e29c81e080eb 0x127c45882930e29 0x4a43b8811e836b 0x46c218842b026a)) (q (w 0x15142e985e30106 0x47e20486890c42 0x11ec257823d09b1 0xdf41c1819083ab) (w 0x75436585d30bc6 0x10ec09a81fb0256 0x188422485930d12 0x224c0c841d58812))))) (q (q (q (q (w 0x47c0ea83e507ce 0xb3416486bb036a 0x21ac2df80e10d12 0x1d431d80050082) (w 0xe9c0aa80c70002 0x2fc36a80c3071e 0x1d6072834d022a 0x12a2061c29704b1)) (q (w 0xa1446b40e5802a 0x3b438082550052 0x10403a839f048a 0x45400286d5074e) (w 0x605f8001071e 0xa9203ac4a50999 0x5aa05fc2930446 0x22bc1278115840a))) (q (q (w 0x6d603d82f8823f 0x23b20eac0f30a29 0x34429241ed857a 0x5c0ea420f8196) (w 0xa5e06386048443 0x10ea17cc1ef04a5 0x7ac0be434986f6 0xf0e12b8255069b)) (q (w 0x218fc31f05ed 0xe3c426445d8c96 0x117400084870912 0x1176447845a8003) (w 0x122622183390069 0x19ca254c38f0f65 0x116226cc0f301ee 0xf942f644b38966)))) (q (q (q (w 0xdf41c185ec8a2b 0x15260a8874c8a8b 0x110a2a9c2cd0d0d 0x20433942c5858a) (w 0x1f220dac1b50232 0x1ec2d6457980f2 0x154085458b8102 0x15e611d85788b2b)) (q (w 0x23fa2ccc1270289 0x3cc2e3459d8922 0xf941f3801881e7 0x1a40a5810c8b63) (w 0x172e00086508b8b 0x14522ebc8010b25 0x16c40ef451587ce 0x18161f381df87ca))) (q (q (w 0x59408680690ba1 0x19c25946678292 0x1d3c38f466b83c2 0xadc4144677850e) (w 0x1ad63d986b88d07 0x1b460a3821b0a1d 0x19ca375c3171151 0x109c0ea46f1824e)) (q (w 0x187408e81b50856 0x1c840e441b582b2 0x425486b908f2 0x2040c285cb048a) (w 0x95406985ff09b2 0x172c12282870002 0x6d42ff442781c2 0x109c12a80c701a6)))))))) (q (q (q (q (q (q (q (w 0x42e58287048a 0xb3c16488a6836b 0xf841c783ab0daa 0x334164c3ab0daa) (w 0x38426c8255003a 0x19c41438415071e 0xf8600085cb048a 0x95406680d50591)) (q (w 0x1a1c1438245071e 0xb2600085cb0ce2 0xe64185836711c1 0xf5c12a85cb10d6) (w 0x172c122828707be 0x19c40f3875c8e27 0x174c2f041e78002 0x45a029c053012a))) (q (q (w 0x14c33981178586 0x6f40db847905c6 0x14a0dbc6870382 0x1a1c35c82e31286) (w 0x1414488405380f6 0x14c0cd845908b6 0x2040c2811680a7 0x17b40db80530ce6)) (q (w 0x145409a81d50256 0x10541f9834b067a 0x1b2420481590c3a 0xe8c0f386f70a22) (w 0x1ddc43585a5018e 0xb2407780ed0e26 0x6d41f085110d92 0x19c414384150d0e)))) (q (q (q (w 0x1c4c3f985cb0002 0x144436482c901de 0x105434381b504d2 0x42e582870ce2) (w 0x196a029c0010d9a 0x3bc06b41178052 0x251c2a986b8836b 0xe3c07083ab058e)) (q (w 0x15242f041b788fa 0x55408d8083037b 0x435883a30772 0x1ddc06386870383) (w 0xa1c1ed85ff036e 0x1b3428986b10eaa 0x14e02985cb0002 0x4620dbc055052d))) (q (q (w 0xf5c2a141d58f02 0x4343429787be 0xf86492849485c7 0x109e00084270d99) (w 0x12a435c847908ad 0x10e428a834f06a6 0x109c08984090e16 0x4358816300a6)) (q (w 0x42ff868701c2 0x141614a851c884f 0x7840f1836f0591 0x68420484490a0a) (w 0xa1c30e867100a6 0x172c3668163048a 0x109c00085ff0d62 0x1b541f681e68593))))) (q (q (q (q (w 0x3843bb80cd0756 0xf6c2e58287071e 0x1ddc06381c083cf 0xf6c20a85cb050e) (w 0xb8c00085ff03ce 0x70600086cd0592 0x17840f3c14b0ee5 0x17b41c083830d92)) (q (w 0x10fc21c889107fa 0xf440ac81010776 0xa1c00083a30e22 0x1b3402986b10b96) (w 0x7043aa80010382 0x14e00086cd0b96 0xb6006802d102d 0x23aa0e0c40910f1))) (q (q (w 0x5443bc42c98aba 0xdbe0a8875e85c7 0x8d611d823503c1 0xff6148829311a1) (w 0x196a12dc29104b5 0xdcc17e40c38186 0x10fe1b68582884f 0xf0a224c1510841)) (q (w 0x34159451d89d6 0x157607786188aa7 0xd5e1ab834f0875 0x23e22c1c4eb0899) (w 0xaac0f645cb851e 0xaae03688fc83db 0x18a204ec09d03c1 0x12ec22c46198f7a)))) (q (q (q (w 0x193c23886228977 0x4400a85a28e17 0xd3436d47138032 0x19c25d434d8e92) (w 0xa5427c406783c2 0x12ee29084f6852b 0x236202dc05b0219 0x88c27b44f988e6)) (q (w 0x1cb625187da8e2f 0x6b239fc17704a5 0x102c1da474780be 0x1d2e238874a8e9b) (w 0x241a157c2af0cad 0xab413c465788d6 0xab6156888884f3 0x1cb22cec4830b39))) (q (q (w 0x55409a472d890a 0x1d3e0c9889e826b 0x22b208fc007023d 0xf4156475f855e) (w 0x15e60ab8578855b 0x43a110c0dd0441 0x6a23b8c14b00d2 0x4ac0a1446788ce)) (q (w 0x1de60bc82568ee7 0x18623c0c07d0235 0xaca30cc7bd106e 0x11d433e47a18652) (w 0x1eae06381348f53 0x19023d9c4690cf9 0x11623dfc64908d2 0x19223e0c173095e)))))) (q (q (q (q (q (w 0x19fa3e4c64f08c6 0x11bc320446388c6 0x9fc47247d18c9e 0x118c34247d5839e) (w 0x3ce07b80f288c7 0xa92231c87b08c5 0x95238bc2a30e2e 0x1a4c2b047d7848e)) (q (w 0x5ac466855b072e 0x8449d81eb04d6 0x98c4518751040a 0x14122870111de) (w 0xdf4423416b81d6 0x9640f282a68d27 0x10c1d647db850a 0x9e23f0c0ef04c6))) (q (q (w 0xc7417d4279807a 0x16e074805a863b 0x14122817702d1 0x4b6096801881d3) (w 0xea41d583ef04f1 0x9e6122872082d3 0x1660a9837500b1 0x1428b853501b1)) (q (w 0xeae1cb890e8753 0x173a390c0bd0751 0x2ca3f5c22f0462 0x3bc3e347f1812a) (w 0x200627483a68f8f 0x1c62408c3fb10b9 0x8e40f048178e3a 0x20de1d583a88473)))) (q (q (q (w 0xa9c151822b04b5 0xf8e46783e2908b 0x93a427c0770231 0x18c4994851851e) (w 0x1d2e3a586bc90cb 0x18323b5c1870ed5 0x1214370460d81da 0x8c0cb46e18906)) (q (w 0x15820cbc2fd05ee 0xe5c138486d8522 0x8c037852b0a32 0xb3424082f705fa) (w 0x13dc4224271800a 0x940be43978b0a 0xf8e19383e28b0b 0x21e606780c90a49))) (q (q (w 0x1f522afc57f0abd 0x19417d457f848e 0x22a42cd85190576 0xe54242834b07e6) (w 0x1d940028797075a 0x226416680eb0902 0xeb61e683e88577 0x4dc098832b0852)) (q (w 0xdc434043f38172 0x1e2a340c6bd0dc2 0x121444546e182a2 0x12c422b4487890e) (w 0x1cbe1ed872e8963 0xea20c4c1891255 0x1d96002851b11ee 0x1e2e12280e904a5))))) (q (q (q (q (w 0x12523cbc0250371 0xd0440047d5864a 0x197c13143438686 0x91406480cf0312) (w 0x116439484569003 0x21ee15e839e8e53 0x30a440c87505cd 0x19e2061c4ed0492)) (q (w 0xb9a124c5d900d2 0xe22442c34f002a 0x143c285835309a2 0x12e416e845689a3) (w 0x222624988e4910f 0x7e086801f0211 0x1592404c2251011 0xa82445c8410fa6))) (q (q (w 0x14420e488d84b6 0xa2c39f40519292 0xe401182ae8e7f 0x42408783a1073a) (w 0x1f763ee82a4911f 0x434125803b11a1 0x1f741308265003e 0xad41d748918dea)) (q (w 0x15ac2da84969127 0x13cc278859c892f 0x139c38d8442912b 0xa1c12c825502ea) (w 0x103c20582068e37 0xf9c1f2831a9137 0xe0c3d082c4913f 0xedc0b3889f086e)))) (q (q (q (w 0xb740b881d90802 0x186c2e9801b08b6 0x5c0b984590942 0xbda00dc013001e) (w 0x5c41b884c90d06 0x116c163801b0c26 0x116425087c10c36 0x1f0430d846f02e6)) (q (w 0x5c009800f0b46 0x4c22e401b8c2a 0x6e30a801b02e6 0x4c00b800f0b55) (w 0xe541e083a682e3 0xb16191831e82e7 0x5c218fc4790c05 0x184400d84610002))) (q (q (w 0x144c26086be8647 0x184a1cac4150a0e 0xc8c2088395104e 0x3c38787068647) (w 0xc7a1cac3b70746 0x186c30983710bd6 0x128423084af072a 0x115400b800f0b46)) (q (w 0x185400d83230026 0xc8e00085aa863f 0x6c230831f0c22 0x6e009800f002e) (w 0x5c00984690645 0x187400d85a3001e 0x1794009800f002e 0x102c207831a863f))))))) (q (q (q (q (q (q (w 0x33406a800a872b 0xb9c1da400b848a 0x3e4186801b088a 0x187418f85bd0822) (w 0x1794009800f002e 0x115620886d0881f 0x117638a81950015 0x1d32308c35f0a1d)) (q (w 0xc6e009831b05ce 0xe5418d86110f05 0x18440a3431b851e 0x182422e8750872b) (w 0x103c387831b02e2 0x111418f85bd0c0e 0x3c00b861d0036 0x77222ec5e50026))) (q (q (w 0xc1e141dd819a 0x1c540ca81f70016 0x154427b852311f2 0x206430b86090aca) (w 0x9fc142801b048a 0xc7c0b8860708ba 0xc6a0b8c5e50c3a 0x16f420781710e1e)) (q (w 0x187400d8445063e 0x1794009800f002e 0x3341c9839c8037 0x7de1a782e682e3) (w 0x1b5a173c75b0739 0x16aa18dc2b90922 0x188418fc2870db6 0x6c00780170026)))) (q (q (q (w 0x4c00b800f0b8e 0xd5e1ab82e4881f 0x11761db80f90e0d 0x1b42f2c4790b11) (w 0x6242f246098216 0x15bc22d860901a2 0x61c20782b50552 0x34401545e58496)) (q (w 0x2140bd82bd00ca 0x15a4298854d0a42 0x6540c9818f0a3e 0x92c3a185e50b82) (w 0x99413084ed048a 0x22fc07086e90dea 0x103c15a82a90ade 0x168c2d5814b126a))) (q (q (w 0xebc2d683b70b86 0xae201840f056a 0xad4042c4110769 0x53c43b870f081e) (w 0xc4c18c802b11b6 0xae1d1840f061e 0x53c43b870f0109 0x1b6c2e341938746)) (q (w 0x224c2d583b70b86 0xa6c0c988db0802 0xc4c15a83190056 0x96a015c40f061e) (w 0x15bc2d688450512 0x344086805d0a42 0x22fc07081090196 0xedc2e1802b0b46))))) (q (q (q (q (w 0xad420085ab1126 0x16b20c9c2a9081e 0x8ac11185650502 0x146c0c982a50546) (w 0x32c068810d00ba 0x16ac1db85c30212 0x22fc44980e10b46 0xad4154856f0802)) (q (w 0x171a0c9c02b081e 0x16b401582a3050e 0x1044289850a8057 0xac14784c10326) (w 0x64e1ef831a8057 0xaa606580d10a41 0x168c339846f0645 0xc4c187802b0fee))) (q (q (w 0x21d2015c40f0632 0x144442e430f87f2 0xc6623986c88627 0x94c12a80d502f9) (w 0xeaa191c27f048e 0x109208fc11f0592 0xfe61b582c987ba 0x2c2258c2dd0961)) (q (w 0x119a298c0b906aa 0x8bc3b44467845e 0x179616e879c8adf 0x7a60f881e9054d) (w 0xdda0f8c05d0ecd 0xdde21284210682 0x4da110c1550441 0x10fa304c1330efa)))) (q (q (q (w 0xadc38d443f86ce 0x438284610c23 0x137e28884de8c2b 0x185e1ed87ef0849) (w 0xf2c1a8832b040d 0xe041bd81de86a3 0xe0c1be82068c37 0x3ec07a85c68c3b)) (q (w 0x3fc07e88928d07 0x77c21c46bf8766 0x207a36bc7a51182 0xd6c48f46e987a2) (w 0x1c3e09581448e0f 0x81a38dc12b040d 0x11d43204385870a 0x1df644d83b28ecf))) (q (q (w 0x171a3c1c8811041 0x17428d479d81fa 0x3cc3c447a180ca 0x1f405780770b8e) (w 0x17a2057c3510156 0x1e2632380f3829e 0x191c1e883630849 0x312079c64701e6)) (q (w 0xfca062c5c701ba 0x140406f808704fa 0x384273877d018a 0x13540c3826504be) (w 0x217420e8051051e 0x1efc05784d102c2 0xd441e8838b0712 0xc5407983cd0ca6)))))) (q (q (q (q (q (w 0xb92062c32b07d2 0x1efc06ec94900a2 0xfa418a80c50712 0x186c32740c58656) (w 0x316062864108de 0xe24079c31507d1 0x77a26ac32b09a3 0xcac26a84290bca)) (q (w 0x1914000864283bf 0x77e06281df09ab 0x77a2f2c8f10359 0x19342f4461b8c36) (w 0x8423bec3b301f2 0xbdc15b82b105ae 0x78416382e10152 0x1dec29c874d0282))) (q (q (w 0x1304222860701f2 0x5840578641079a 0x314323877d077a 0xc541c5836307a2) (w 0xcac30d83e9095e 0x31426a835103be 0x13c04a81408153 0xd8c326404f83ee)) (q (w 0x13c3a640af87a2 0xdfc10383cd01f2 0x10940a4832b06a2 0x17a41e883630152) (w 0x3cc1c5404f815e 0x13e1958415009e 0x10b4214842f0dad 0x13e1a8804f0c8e)))) (q (q (q (w 0xf9410388850db9 0xcac26880a90656 0x10a426840a9809e 0x1354195804f0152) (w 0xd3c36e404f818a 0x13e02786508153 0x1ba057c8290a05 0xbdc17e802311aa)) (q (w 0x3163dd881a8047 0xcea079c09b040d 0xae43b14141811e 0x84623b84b083bf) (w 0x1f1203bc0770fe1 0x13c21c434f80fe 0xabc1cd4351887a 0x3fc3ce42af81a2))) (q (q (w 0x5360a686e68717 0x51c0a1809b0e35 0xfa604a80b4879b 0x10da217c2350c45) (w 0xaca19bc32f066e 0xd0a017c02f0666 0x139c39f4333867e 0x843804343879e)) (q (w 0x17921e7c76d019e 0x24a417d84c5058e 0x23c221cc06d08e6 0x8bc2f581ad0942) (w 0x63c14e82648963 0xac2db44c58cae 0x13462da87d48057 0x186431c83190d0d))))) (q (q (q (w 0x194400086448633 0xf5c1e444d58c86 0xc842a143c98722 0xa9c15185030402) (w 0x1dba190c8410fa6 0x19322dbc03d0076 0x157c08a42ef85de 0x3dc42742d985b2)) (q (w 0x17960b288568abf 0x456130811504c5 0xb1c22584b10c91 0x1e4403682fd0bd6) (w 0x112c32444b1845e 0xaa221cc4a10872 0x1f4c1ce85650316 0x158c329839107ae))) (q (q (w 0x1ab42a685550aa2 0x62e31e864b03de 0x5fc2a685a9093d 0x42c10785be82ff) (w 0xa840c6825d1162 0x132c104817f03d6 0x14243c8863d0316 0xbec15e82b9045e)) (w 0x1b423782fd06ce 0x5fe117806d0cae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,67),(4,1515561),(5,212951378866001688197838577670),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,1335320),(15,17593863946245),(17,17281586718732602854042558619680112646),(21,131951194325124),(22,574473698731854182975574147205),(23,1613965),(34,7969822190145161560199),(38,8191322751511395893415),(39,14832771124),(40,16175128711),(41,761166618121920597),(44,5841613771736172991682704268525575),(45,391835709717291015),(51,8560329683981280026786),(56,3837138962656239214599),(58,4169432591649823129647),(59,7674566194725924208775),(66,14430027926),(73,108313439240333),(78,837764099563708551),(83,1724207860239934750399924004864006),(84,118761685917903),(86,1319612968828518444),(87,8560172045896539406396),(95,7583686688),(97,210471569778508172905779724294),(98,468430992672440327),(107,163426825749722230154764369926),(109,25389877416323669033009156),(110,132506655047886),(114,981897982156013608),(116,2150150837085292667578302660231172),(121,981896878684758068),(138,10847144909993683369990),(139,3136216737647807332357),(143,262474119515960996575674957843),(146,140752388219079),(150,999920077381402771),(151,1747420847360221188),(154,67103500285672163697148052),(160,8707854109071898083461),(166,436889297707253777),(180,2069045966237253913933491984211972),(181,3763527633344072458260),(182,11073396756),(183,26643054691),(184,50583239565331),(185,51133398310982),(189,1315079681447624741),(190,1315075283132653572),(191,299615644797741433589592301593),(196,262463237744544753136515039236),(200,119860593524860),(201,563012081533165641),(203,97926828689898649003040838),(206,67102245952115546237616263),(207,126455515504774),(213,47834259169287),(215,1724168242531420530527227185635334),(217,68726725238869),(218,1764733062343445049113565626294290),(219,828746454142197769),(220,32038674249289998237212676),(221,1085469776657326242),(222,648584323549331529),(224,140752589652184),(234,3732359554131425969765865579159622),(237,468430992672546863),(238,14647097636781151133702),(239,436895898602676297),(240,102266259734690),(243,62126433706001),(244,7315234848),(246,262470492295739760873408970758),(248,40134322102279),(249,9445818464106941382829),(251,126457864577158),(253,1067474069577007252),(259,119860593524788),(261,999883789940473998),(263,15089819494548301324294),(264,132506655056079),(267,8302034716959037333646),(268,1153053461439037646),(269,131957436235919),(272,122060555886739),(275,68723436593188),(276,2662693),(282,837766848812695697),(284,8892168410377017901201),(289,68175425380373),(292,79170474549257),(294,68723033915412),(295,5838979091),(301,222108462866476),(312,257522661221307970810777108496),(313,262474118076930293647676858374),(314,1008889885857849365),(316,11207614486),(326,554003234286264358),(330,12819202210),(331,2535563671855448907461402672087084),(340,14942245541958624911366),(341,3136275284443231625238),(342,342312608973602825),(343,2150163224646857276106315481128966),(344,91266982133812),(345,13691822212),(346,896305396087570564),(349,3837386690875603099673),(351,1459208065542299652),(352,12027736550504854511622),(354,468425493705203782),(356,563003285104599072),(359,47834259333127),(363,132504305901737),(364,252563344724350998173347799046),(365,1648379043718479918),(367,8191327264457945718919),(369,53332622778385),(370,117661570228358),(371,563000536660934676),(375,3579082721602310447113),(380,490925348289396781),(384,563000534983155748),(386,123709823869082),(388,140751515803838),(389,15053020595190753755202),(391,1013430327178879111),(392,192420978090061),(393,132506655138014),(395,508963938873499696),(396,16107503721),(397,4612194975768520532041),(398,3837287601237500936200),(399,5387052824449413193753),(400,2535563671553401933515878962790432),(401,10773281377453854785576),(409,468430991934496847),(411,8302034751047588905101),(412,16108069005),(417,563012079385419817),(420,77380144799411771899764896),(422,10773281374154447331332),(423,7674638261117061832837),(424,9445746397715736297524),(427,77379554481079015601078406),(436,123314603042287727034376258),(439,62128917037073),(443,831929559901807477600748306448),(444,1747425245675167748),(450,8892312543159561363508),(453,118207634505780),(458,999912929481719958),(459,2292174755704676234238832251617312),(468,3099161102320341663748),(469,6308945939),(470,123160135041179),(481,10773137257317103992836),(482,52232909922324),(484,563001636575420442),(486,67102910115965892891385908),(487,29139205824517),(496,33853944816841031409844268),(497,307042076882487434695424983106),(500,7674638256168252833927),(505,537322803057351498137164939400),(507,32040039506532928642973762),(508,563003284903239712),(510,32038969473756369778688004),(515,8301967182757513920662),(519,163),(526,16175128742),(531,3837359656632313847816),(535,6862986021624170840104),(538,9445746396616225120464),(540,2292187129966876064225880910913561),(543,2515298597341762042045660530286658),(544,1085491220020134095),(548,53332622934033),(554,8855473101505131970710),(558,123709488152729),(561,131956831363177),(563,508963385493471268),(576,57181517570055),(579,544994385696464934),(580,72544109348923648565641349),(581,34088887427113),(582,62126567923729),(586,1639371844329504812),(587,37480722275684918933962796),(596,463918596079820822),(597,936832844864536709),(598,1013422079700615318),(600,34155991687208711626235929),(601,1085495069048692902),(605,262463237855265752722788368388),(607,563000534513369133),(610,4464575959141533794312),(616,1837530227933749292),(617,140753462108223),(618,14362148916),(619,9445818464106941522125),(620,84122774044792),(622,563017030140862524),(623,8892375605650248040624),(634,140753663410351),(635,1819512527668027438),(636,4169459609948582707241),(637,468430990793490473),(642,122058341351574),(650,123709890871416),(651,1751936540138848260),(652,1769950938648330244),(653,1787965337157812228),(654,10773344424549230477316),(655,1751958533056086060),(656,1823994134176776196),(657,3318039),(658,1842008532686258180),(659,95668787273862),(660,53332555767860),(662,1153052361591742654),(663,3350793),(664,7637744768020833730696),(665,3318029),(667,1080947480969519125),(668,15503966383),(669,3318037),(670,7231862348606625349765),(671,123160269258848),(672,508966138500743209),(673,262470492037476332793191841836),(674,1013429776952729720),(676,53332488560657),(677,9445732859425439613078),(679,3219749),(680,3252517),(681,13691822215),(683,3350821),(684,3186983),(686,56630687973383),(687,6789122479188067098759),(688,1769972931565568044),(689,14352044320389790793794),(690,1783483730447679532),(691,14499618272979467206722),(692,1819512527466643500),(693,1842030525603495980),(695,563012079989465129),(697,3252549),(698,9445732822038084108329),(699,68723637968928),(700,95119098388615),(702,68726725247029),(703,2435235959247418310662),(705,495453140528185395),(706,1315075283132653589),(707,14610298737421724516418),(708,756685010740740136),(709,761192459464155260),(710,27112816739),(711,9445818460257979302050),(712,3318097),(713,1153043562075881634),(714,75318224404500),(715,72846488535437772357705890),(716,999903581619511438),(718,309519165997544756919495245870),(719,8560172024453847810101),(720,3318111),(721,80273342496840),(723,1837536825943212090),(725,80273342496852),(726,80273342496892),(728,123709890871443),(729,33853944681730844303654916),(731,47830232276999),(734,963850593599782998),(736,1035908187637710950),(737,684627416702812184),(738,40133852315665),(739,80273342496820),(740,309519165997544756919897989124),(741,105010273099817),(742,54429382639636),(745,508967238012313617),(746,2150098844208105591415719610859524),(747,140752387932322),(751,262470492037476332793527386156),(754,1085491220154384529),(758,119860593524856),(765,1013429776952729733),(770,123709890871348),(772,990886486760128652),(773,126449676247092),(774,1787976885251268612),(775,1013422626436186257),(776,1044903837657636884),(778,4612231001816760229908),(779,563003285440143392),(782,1013429776952729652),(783,4381493222887074556815053186269257),(787,4464621031974131597329),(794,1012666085185398941849200246788),(799,508960090381426713),(806,53332488618009),(811,544992182982221832),(813,382843355748802580),(815,1787965337627713540),(817,495453140528414761),(818,15053034108739421585474),(819,8301759952844969156630),(820,876636),(821,72846340961465389056073890),(823,62129588469808),(825,80273342496888),(827,68726724927508),(832,131948576833633),(833,968358042658701364),(841,8302016732800721494100),(848,68725584339004),(858,8486042753695937536022),(863,999917878961782916),(865,67623992074276),(867,1576312652513886279),(871,463922444504809545),(872,8855473105353422667926),(873,382835107532316694),(874,51682885672982),(876,382838957635182617),(877,46733271146521),(878,118761685901510),(879,468430990793293846),(880,53330340814865),(881,131401304367238),(882,140753663484129),(884,9445746397711977652305),(885,2292174759936580771258276510187568),(886,51682885484569),(887,4161183766),(888,85221144821880),(889,84122774044756),(890,4160954387),(891,51682885673030),(892,68723033915428),(893,4464621033075656753200),(894,123709555400854),(895,855768601864618126),(896,3557064724),(897,8389492795),(898,47834460618772),(899,15436669071),(900,8892253978219376681096),(901,1080956277666684980),(902,999919524538138766),(903,999919526551486606),(904,563000536660877337),(905,119860593524808),(906,4161183782),(907,14905478176593488027680),(908,2150190453584290749503065928286212),(910,468396903785209861),(911,68727664902197),(912,3099161103420054618116),(913,4026966052),(914,108308070047826),(915,1802459),(916,1071984270166573224),(917,47834460635161),(918,279808000370424893023302664236),(919,4612194978517903646793),(920,508960090515644448),(921,62126433837088),(922,508960090381426720),(923,563003283896442905),(924,68723637919776),(925,68723033899040),(926,3557081110),(927,562979093835259945),(928,68725181423641),(929,563017029335531597),(930,277331515939624790701357154348),(931,3837251556495415623687),(932,46732801245209),(933,131949516382249),(934,120410953269398),(935,57181517258799),(936,4026966036),(937,8389042196),(938,563003285439946777),(939,495453140528119846),(940,563009333223923732),(941,68725651431484),(942,563000536661000252),(943,20771337580030681127413450389388836868),(944,8707709976289488437393),(946,2535563671855190409825249164050436),(947,66527500337193),(948,68723637919792),(949,12819161110),(952,40133852299281),(953,999919526551486614),(954,7674638263316085088398),(955,563000534983155732),(956,238718270792957957),(957,15973728443),(959,72845455238512379174199438),(960,65287897906426778783719557),(961,8486502193434690511054),(962,563017031214342189),(963,113260906021007),(964,123155503284257),(965,2150150837689940076354300782198788),(966,563003285440167968),(967,53332488618001),(968,3837251556495415623705),(969,8191210140627239051399),(970,495453140528291910),(971,32038674249289998237212693),(972,7674633757517434462344),(973,8275485590897981956027835883208736),(975,1013430327178879174),(976,14647043593583743614985),(977,495453140528185385),(979,130857386434599),(980,1008872844031688745),(981,67103500285672163697147925),(982,126451958226985),(983,8855509140198292521126),(984,132506654916774),(985,1008872844031746144),(986,14899724399),(987,17181687871),(988,140752387530774),(989,468430992672219143),(990,131949516365865),(991,126451958226996),(993,468430992672604201),(995,47832111587335),(996,1080990362527146036),(997,508960089911697440),(998,876597),(999,8389484636),(1000,131949516365876),(1001,8389361723),(1002,1639371844329447468),(1003,32989308690452),(1004,896273505820680200),(1005,29140078297108),(1006,34088014839830),(1007,68725651152941),(1008,51682885386247),(1009,3837386691975785865248),(1010,168797668150216573936684183442075429158916),(1011,328785314934104084),(1012,22542136057863),(1013,92368641335345),(1014,127008627212478),(1017,68725651497020),(1018,1819512527466668073),(1019,981902380337037398),(1020,50583642480708),(1021,999917878961684551),(1022,7674638256168252850309),(1023,887266306096152584),(1024,8052379075887457743594241323638805),(1025,906206264896267624863181963310),(1026,122060219670551),(1027,1080983771162443888),(1028,68722496970784),(1029,6493974569610130817159),(1030,3837359659931050475552),(1031,77379554490087314971369617),(1032,1153054011261984987),(1033,1842030525804879918),(1034,2271899774345981467347977513771069),(1035,17614380569784512303384100370548695046),(1036,6912622639),(1038,17614360195764927892965315670062546948),(1041,549702806031294986360667471910),(1042,436900845800595473),(1043,15101255833),(1044,127556503502957),(1045,50780529785106249844572200),(1046,972878684850626695),(1047,508963389319012425),(1048,126455112474729),(1049,7969961814928219381908),(1050,7674638263316085088392),(1051,28412966872728175315566596),(1052,756688860038086696),(1053,6789122479188201316485),(1054,5435873961217981460487413197504517),(1055,563003285842878496),(1056,68725651120160),(1057,140753462108375),(1058,1819516378978680864),(1059,119860593524820),(1060,68725986992195),(1061,53327991848980),(1062,67076786634805),(1064,12818505747),(1065,84122639843412),(1066,8302034753247350751377),(1068,68727060406304),(1069,140753462108350),(1070,140753663484126),(1071,47834460635158),(1072,123314344747336099095494722),(1073,1153054010859184318),(1074,123615875086324775648419849),(1075,51682885672985),(1076,34155954870293305093595161),(1077,15089819494550180372486),(1078,1769972931901112364),(1079,563003285440069692),(1080,1076417492459208774),(1081,1783483730783223852),(1084,15089733919008555704326),(1085,382851053202341893),(1086,67707741933633084106915988),(1087,81917643235378),(1088,8486502191785355886791),(1089,1787970838340345860),(1090,1035947775090065607),(1091,127558852731087),(1092,20771479616315401206964439781539463174),(1093,14610384314611676856352),(1094,1819512527600877612),(1095,262471096758649569834780794900),(1096,32038969469252771090997270),(1098,37783470270965980770877486),(1099,47833453633555),(1100,463918595274121235),(1102,68726725247027),(1104,4058752127208505663561),(1106,54432000286740),(1108,32040076422541273222185026),(1111,5838782483),(1117,1008890439305035872),(1118,3210030734989714432004),(1119,123709488152726),(1120,9445818456959444689056),(1121,4169432579004231442454),(1122,68727664771117),(1124,53332622811168),(1125,84122639843448),(1126,252559716987521837668862312452),(1129,79173159493713),(1132,4169459613798484222000),(1133,1008926177124515936),(1134,132506252443793),(1137,495453140527923222),(1138,163426221028544491710826299398),(1140,1918569482702643314692),(1141,119687567288493311217205314),(1143,47832916992025),(1146,279256165802909733),(1147,119688268305299409180672066),(1148,56629010014249),(1149,8389042212),(1150,382835107062530056),(1152,56628405936150),(1153,463918593932075033),(1154,5571412163400812912710),(1155,468430989316923400),(1157,391851653038546966),(1160,999908531435151495),(1161,382843355748802585),(1163,15973728319),(1164,508966138500743185),(1165,25994340200031293565616132),(1166,53330340872217),(1169,4161232934),(1171,8389484597),(1174,62126568210477),(1176,1010196855158174857030877593632),(1177,15089828501747556081668),(1178,68727060545581),(1179,4169459613797343174701),(1180,436895898468458528),(1182,468426593351049284),(1184,29140078370836),(1186,7305658333200229924999),(1188,16175128774),(1190,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516497,get4 s2516497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c26782e90871 0x63626184b08317 0x159c1078391073d 0xb020f5c57b0b02) (w 0xd9c17481eb0cae 0x62c0c684cd06da 0x8bc3c8817f0086 0x11bc000863d0c96)) (q (w 0xe820bfc5e900da 0xfd41e4418b855e 0x20642b2418d84de 0x130c22684eb031a) (w 0x11bc000864b06e2 0x1d20c6c1b30926 0x41c44580758446 0x14040c6810785fa))) (q (q (w 0x11bc325830709e2 0x18f410785a50a36 0x41a0c6c0d10196 0x192c0c6830b06ce) (w 0x146c107831b08de 0x41e31e80d10196 0x63627188710a1d 0x14fa0a2c1290289)) (q (w 0x104c1ca41eb8812 0x97624184968413 0x152a137c04305b1 0xa4c3ee42af881e) (w 0xb6606a887a8583 0x2a17dc7cf1115 0x1f3c190400b800a 0x1a2423486ba860f)))) (q (q (q (w 0x90e12186008637 0x98c38081a702d5 0x3ac00080d3048a 0xadc1cc859e834f) (w 0x7ec3044321850e 0x24c30441fb8672 0x6cc40a87f88127 0xe3c18183d70d42)) (q (w 0x4415a89488607 0x204219cc019002a 0xe0419c436d8a22 0x12bc1b681f306f6) (w 0x7660ec851108c2 0x13841c0802d0565 0x8f424d82d70306 0x11840eb81d91062))) (q (q (w 0x103c14a402d8a22 0x142c000802d03b3 0x1b2a016c5110812 0x1be20f9c68908de) (w 0x7ea159c44302ea 0x1854063853702c6 0x9141f381f30566 0x401687d108c2)) (q (w 0x7ec06386148673 0x69c2f7816307ce 0xce4237844503e6 0x401684630fa2) (w 0x7cc3e882450566 0x69e000802d08c2 0x1f4412281ab035d 0x9f413d806703c6))))) (q (q (q (q (w 0x31c0ac8133026e 0x103c230838f0e0a 0x1423187bd0632 0xbc1988001005a) (w 0x1162033c1a7056e 0x1c120d3c50d0ed6 0xbac09583e50f56 0x103c34285fd100e)) (q (w 0x115c25c840900ce 0xb42318461058e 0xf9418241af8002 0x11bc389827b8256) (w 0x38422b84b9035e 0x219c1d386d5058e 0xe3c230846300ce 0x1c320d7c001005a))) (q (q (w 0x12e17280150096 0x61c159c7150fa1 0xa3c02584b908b2 0x217c0708159095a) (w 0x19c0d783eb058e 0xb41d1846108c6 0x44015404b8002 0xc16095812705cb)) (q (w 0xc140a1828f0565 0xce612287d08567 0x98c0ac80e10565 0x61c0cd84b90672) (w 0xfac025845b08ae 0xc642318067035e 0xb60008461005a 0x12e34484750c75)))) (q (q (q (w 0x19e27883c10a01 0x43c08680e7041d 0x83e1b58938835f 0x17432f87e51095) (w 0x161c18581af00ca 0xf641e983db029e 0x4dc0fa803480cb 0x6be19583290c12)) (q (w 0x9ae136826b04c1 0x1322136c6e9099d 0x1e842b242b384ba 0xdf41ff84368673) (w 0x8141068452872b 0xf5e0aa87728793 0xec435343f5881a 0x16b434c89110002))) (q (q (w 0x50c093811b01be 0x41da86a68763 0x37c2d686991222 0x14e02986988873) (w 0x1b1448883b50d4e 0x14e3628052892f 0x178c46983d10f1d 0x127e0eb80990c12)) (q (w 0x127c05182350171 0x644359808f035e 0x14c3538209076e 0x51c31084970b5a) (w 0x50c09483b1024e 0xb0c01a405387ae 0x28e0f0808d0302 0x49c2c580530d99)))))) (q (q (q (q (q (w 0x126c26d40538286 0x14c23081f30376 0x28c0c8835f06aa 0x162c36683d7028e) (w 0x4a431081e1024e 0x61401a40a38286 0x64404786090662 0x51c05181d70142)) (q (w 0x50c093858b07ae 0xc6c3d881f2811f 0x244402480530d9a 0x49c0a3808f0b5a) (w 0x5b40e340538286 0x188423081f30376 0x124063858b0872 0x37c2d68129028e))) (q (q (w 0x14c3298143024e 0x2a421e40498d9a 0x23e44083ae80a7 0x2242050c3810321) (w 0x28e0e981cf0522 0x2a609c813b0091 0xcc405c81bf0885 0x464133832b066a)) (q (w 0x239209dc15b0266 0x1bbc38a81e5007e 0x124066828f0542 0x4ec0c883cb0d32) (w 0x9f43a8872302ea 0x68405481310266 0x4643298267048a 0x2a604d815b0cea)))) (q (q (q (w 0x50c07484110d4d 0x23d414782930522 0x194c3a88723004a 0x2ec093813104fa) (w 0x1f404185ad0c76 0x2540ad86c50152 0x2ee01686cc8153 0x1c1408782f50d11)) (q (w 0x1f9209dc6cd0002 0x1084020833f07a6 0xe9c46484230daa 0x1acc1c786750d8a) (w 0x5a2020c0d10176 0x18d4086885f05e2 0x1e6c000838f1266 0x32c02083ef07da))) (q (q (w 0x19d4362813b01a2 0x1b3405d86b3071e 0x10605d86b3029e 0x2b209dc187115d) (w 0x5a61e180ad850a 0xf6428b88eb0755 0xf0c1ce854d0aa2 0x1c1412281ab0052)) (q (w 0x1b1406386530e02 0x2ec359838f0cea 0xbac053416d8342 0x914000838f0e0a) (w 0x182419580b2814f 0x178c04580830152 0xa9c20981510322 0x78c0f283f50092))))) (q (q (q (q (w 0x68406b817d051e 0x15340aa8653048a 0x194c12886750a2e 0x1aec0c3845a8093) (w 0x13dc12d88190e2a 0x14840248723050a 0xb1c07080a701aa 0x1b141d386d50756)) (q (w 0x5b400084610cea 0x1acc366838f0356 0x180432982450176 0x20642c640418082) (w 0x14842d38565109a 0x21ac13f82850a36 0x1c0439180cd01aa 0x12612286750d8a))) (q (q (w 0x149418581df0d11 0xfbc1f686750d8a 0x1acc32981ab0082 0x1c12053c38f0176) (w 0x47a054c0d50052 0x217c223826f03be 0xe3c07688af049e 0x12405480a70002)) (q (w 0x6ac02083ef07da 0xe3c33a86c50ca6 0x68436680bb0d66 0x10636680010096) (w 0x16da024c08903c1 0x56c2af404b8072 0xe441c981ec814f 0x1bf2054c3a1073a)))) (q (q (q (w 0x1aea05dc3b701ea 0x5b60c3818f083a 0x6060848865021d 0xfb418583690591) (w 0xbf20c8c93107de 0x16ec2b387a1063a 0xd420ddc2db0b72 0x81a0dfc15d0812)) (q (w 0x1e320e9c30f05be 0x111430541d7829e 0x8e611f823883db 0x108a11fc56b09a1) (w 0x12540d9425186ca 0x81a137c5b50616 0x12bc1b6851109ae 0xb6e06f87808593))) (q (q (w 0x108c175c3730c81 0x1f4c2b542f182a2 0xc1c21242f584de 0xbf43d088ea860f) (w 0xc3e31f837107ba 0xa940ff820308a5 0x1ffc19d41ff8792 0xb1c45e885e8407)) (q (w 0xe6c32480271292 0xe3c23583db073a 0x18f432284d50082 0xc7631186510c86) (w 0xcd631187670ca1 0x13a4131880508a1 0x23a4262426389da 0xba417681d7084a))))))) (q (q (q (q (q (q (w 0xda61ed865105a2 0x206427e88c5047d 0xda422884eb09c6 0x98c1ce839b0e3a) (w 0xf6c3e9864b031e 0x84c287423f8c86 0x130415884770e52 0x147a131c649095e)) (q (w 0x8fc13142b18526 0x130420883350c82 0x191c3298623063a 0x31c16381d4847f) (w 0xfdc07c83c5076a 0x109420f81490696 0x5fc1b8819311b2 0x8bc000863d0c96))) (q (q (w 0x1944329841107b6 0x99c323864f0c82 0x8fc385864309aa 0xe120eac6510c46) (w 0xf6c321423f86fe 0xf6c19f841e84c7 0xfbc32986430dee 0xbbc44b431d8c8e)) (q (w 0x7c297852500e6 0x1ce075810d0096 0x1cc185836b0c81 0x7540d0863d0c96) (w 0x191c2f4883f063a 0x53c32382eb0ca6 0x17a432686470bd2 0x7b444b40738c8e)))) (q (q (q (w 0x7c02580db023e 0xf743c4810d0212 0x17a4075807307b6 0x7540d0863d0c96) (w 0x3ca00fc6470ca6 0x20c05c80b70116 0x12e11f81550482 0x1ce32982630c8d)) (q (w 0xb5c209877b0cd5 0x1efc15b80dd095e 0x13541c7839b08c2 0xe8c0ea86070c86) (w 0x167206dc0730ca2 0x140427e829b1186 0x8a06ec7d30f72 0x37407780ed074a))) (q (q (w 0x107c21283eb07da 0x19043e883710a92 0x7540d0863d0a26 0xc7432386510ca6) (w 0x193c039801f0202 0x1e64024401f81b6 0xf6c20f83630172 0x3e428282350ca6)) (q (w 0x75404186070822 0x190c17885d102c2 0x8e323801f0c8a 0x108c320836500c9) (w 0x53c31e864b0842 0x191c01185e90c86 0x2fc44182fa8047 0xbd2024c14f0e6a))))) (q (q (q (q (w 0x192c3af40659082 0x39c3a784690c7a 0x19414982c1054a 0x12432785970c92) (w 0x32c0d987f9091e 0xd0444783f701a2 0xf6c30b81d706c6 0x75431e864b0c0e)) (q (w 0x53c01183eb003e 0x194432386430bd2 0x14a421240498ca6 0x191c321864106e2) (w 0xd6c1da40658c9e 0x1914341802307d6 0xfda039c049003e 0x22c0398207077e))) (q (q (w 0x9043bf834f0172 0xdcc2e8808302c2 0x10941b183410c82 0x19432983db0c2e) (w 0x754323863d0c96 0x7c02486430046 0x171c06f81ae80cb 0x13c1aa82210712)) (q (w 0x2242bc80b90162 0x8d40418513055e 0x7c32280f90a0a 0x52401183eb0092) (w 0x19432381510ba2 0x20d2011c1d50c0e 0xfd43938295009e 0x20c120804b01f2)))) (q (q (q (w 0x52401181510ba2 0x7c322804900ca 0x7e303864703aa 0x191420083b706a1) (w 0x14443288643005a 0x8e00f815d003e 0x126321802d0c89 0x12e00f8651076e)) (q (w 0xfac20086ed0c89 0x17a400f8313003e 0x134c00f40658046 0x1444257806500e7) (w 0xb1c45f4065803e 0x3ac3e180d18c8a 0x97c13284eb01c2 0x63c328846b00e6))) (q (q (w 0x3ac0684073803e 0x1284471845301c2 0x63c2f4801f00e6 0x194324865108d6) (w 0x8c00f86230a22 0x1444303859280cb 0x67a039c01f0802 0x60c0e281cb008e)) (q (w 0x9a4039823d08fa 0x11e25b80650046 0x105432087bf0575 0x19443228649003e) (w 0x8c2f4804700e7 0x8c03985e8808f 0x7c28880471086 0xc4c20282c88047)))))) (q (q (q (q (q (w 0x7c032802308f6 0x11e2e286408047 0x1963208667003d 0x12600f80490ca1) (w 0x1ce00f804b037d 0x17142e887270c39 0x13e00f8641009e 0x7c02788270bd1)) (q (w 0x11c2f4404f8092 0x34618a8218808f 0x62c06582ad020d 0x193c325805d0152) (w 0x15a202ec6510046 0xb4417482a900ea 0x8c327863d0c96 0x1b7c0ca810680eb))) (q (q (w 0x36e32880230c9e 0x36c16880750315 0x81c19e805d0216 0x13f4135849307ce) (w 0x64c21d83d10a02 0x192c321864100ca 0x1cc2f48649009e 0x194432787c90f72)) (q (w 0x7c024840101a2 0x11e4026405d8046 0xb740d3845f0a1a 0x19421d86050972) (w 0x13c024801f0802 0x12c407404d80ba 0x124200804d0bd2 0x1b72026c04f003e)))) (q (q (q (w 0x81c2e384ab06b6 0x10dc1f383e503a6 0x100402580bb02ce 0x10ba02ec049003e) (w 0xd640bf87fd0ef6 0xf9410386410136 0x193c328860707ce 0x57c02484010046)) (q (w 0x1bf41d7838b003e 0x13c02e80490802 0x190c00f804d0856 0x132c23c8828809b) (w 0xcc01884a10436 0x8ec11a86090ef6 0x1fc1a780b3043a 0x1f442008607010e))) (q (q (w 0x1944320817f0c46 0x12432180230c9e 0xc602e801f02be 0x4cc05c80c70b29) (w 0x171c0f081270112 0x57c30380950132 0x1dd414a4033803e 0x141411a8033028e)) (q (w 0x5fc31180310716 0x57c02686430c82 0x1004303805d0bd2 0x8c327801f0092) (w 0x11a019c04f0ca2 0x17440ac8437076e 0x124200804f0066 0x32c3214047803e))))) (q (q (q (q (w 0x15c2b2851b0212 0x28c160885900c2 0x18f4325814b021a 0x8c32780330ba2) (w 0x117407c861e809b 0x74c1ba85c701be 0xf9c0b186410fa2 0x1342f4804b0176)) (q (w 0x193c024801f0802 0xcc2e886510046 0x15a2019c653008e 0x40c1548577017e) (w 0xce4087404781ce 0x20f2026c577017e 0x146c299817b057a 0x192c2b285690aa2))) (q (q (w 0x9b43ac404f8c7a 0xa8413e81fd091e 0x85c05581c280af 0x97c091843b030e) (w 0x92c279827707a2 0x88c14f804f05ce 0x11c026810500ae 0x188c11d80890306)) (q (w 0x78c246817f0ba2 0x39c0ac829504d2 0x1cc0c985e90dea 0x18f432586070ca6) (w 0x194420080230c9e 0x12401980e10c86 0x7c200850b003e 0xc42e3404f8092)))) (q (q (q (w 0xf9c1c18095024e 0x10041e681470286 0x56401980e10092 0xb1c1014057803e) (w 0x26c09683b5093a 0x100401880b50b8e 0x564024803301c2 0x15c14a8089003e)) (q (w 0x10c41d940318c0e 0x384024801f0802 0x26c2d8405d8066 0xd3c05a80310b8e) (w 0xa54044857900ba 0x1414082823500ae 0x1744026862302b2 0x1bd4246804702fe))) (q (q (w 0x18f432586070202 0x8c32789350802 0x190c328804f0ca6 0x7c024803301c2) (w 0x17a402586fc8063 0x12401980e10062 0x1ed42e94031803e 0xa3c20080570ba2)) (q (w 0x193c00f80490062 0x194432087d10046 0x3e408d401f8046 0xc620283488047) (w 0x21ca019c0e31039 0x14ec06c824f0526 0x940be85550aa2 0x1263f08836808f)))))))) (q (q (q (q (q (q (q (w 0x1a62025c5270f5d 0x197a026c6a70082 0xc942d9404f879e 0x3541cd84bf0a06) (w 0xf6c26e877709ca 0xd7409f4057848a 0xb4423405d8286 0xb434740618fee)) (q (w 0x434640658d3a 0x1d613f86d880e7 0x1a5204cc3210eb9 0xe22051c6cb0eaa) (w 0x28c2fe40ab86a6 0x2d620687728147 0x1822065c2c30021 0xcbc05540d182b2))) (q (q (w 0x36e144856a8157 0x43206ec3ad0261 0x104435f40ed80aa 0xa1c04c877681e7) (w 0xfc005409987b6 0x416122826104be 0x14b207dc0fb0055 0x3ec1d941078972)) (q (w 0x3ec07a83b281f7 0x1de0ad807681f7 0x1424587c707f9 0x54172411f848a) (w 0xf9c2d883e50247 0x48e00c8122825b 0xe32098c38310a9 0x341828133010e)))) (q (q (q (w 0x4ce13f8272801b 0x4fe14582f909fd 0x1cfc3a888010ac9 0x23a0a5c245000a) (w 0x10f2092c3af024a 0x3f41d9415f82c6 0x5ee0c7846681fb 0x18a20bfc2910561)) (q (w 0x4316418b8d9e 0x105c0cb41a78c56 0x11407a882a832f 0x175a022c11d0242) (w 0xfbc12840f58822 0x6fe14387768367 0x70e18a840b0f05 0x1ce20e9c3d50841))) (q (q (w 0x1c0c2a141d5851e 0x43e010810e83af 0xa9c38f81e50d85 0x1a4a0f4c28503d2) (w 0xedc0e141ed8706 0x35408b82588407 0x6b43d382fc822f 0x37e06f853c840f)) (q (w 0x199210bc0cf0ef1 0x5642cc42199026 0x36e14080da846b 0x8fe0c487470a41) (w 0x9461fd83e50bc9 0x432131c1591181 0x11d433c410d8492 0x14e20080528493))))) (q (q (q (q (w 0x9ae2b3859b07e1 0x140438f83270929 0xf6c2be426d850e 0x4be0bf812e84e7) (w 0x35408282778e46 0x12fc27981b88517 0x16c43c41b98a02 0xe9a02dc1910302)) (q (w 0xfbc25182d30f2a 0xa9628888628303 0x6be045807d035d 0x132a06bc24f01ad) (w 0xa14115825303de 0x93e13f87d68457 0x1de03b882b0171 0x21c044819d0b11))) (q (q (w 0x884282823900ee 0x1de301841101f2 0x173c03b8831034d 0x5240a781510bce) (w 0xf6c20f842106c6 0x67631584450c76 0xdc420f83db0c75 0x18ac0ce86370c52)) (q (w 0xe54072419d8c72 0x70e1db81670386 0xab62a182970fe5 0x10da158c287003d) (w 0x58c10183af110a 0x1dc2160c401076e 0xc3404742c381a6 0xb0c2f383b70582)))) (q (q (q (w 0x1004222862b0c52 0x34c3088912811f 0x4c40e142c1850e 0x11fc16085e7076e) (w 0x7c04785cf0bca 0x18ec222862b0802 0x18e2047c19d0c5e 0x62a098c62b005a)) (q (w 0x18ac047862d071e 0x18ac3a0801e811f 0x3920c5c63b0bce 0x12bc1b6851109ae) (w 0xb4316821108ee 0x11220cec6390c56 0x1da0e1c62b07b6 0x1bdc20f862d06c6))) (q (q (w 0x18ac1ed84210292 0xb1c31781c30b9e 0x18c44a4819d0c76 0x69a03bc18b011e) (w 0xc640c58639104e 0x1dc31b872f0c5e 0x1de31d862b0c52 0x18ec047c099003d)) (q (w 0xd9c264419d8c56 0x18bc413818a8387 0x17ec21b419d833a 0xedc0b380fb0f3e) (w 0x11dc03b83eb0316 0x245c1b740fb833a 0x844413862e8423 0xb0c2e985e70942)))))) (q (q (q (q (q (w 0x112108c62b0c6e 0xedc0b382e11072 0x412022c18b01f6 0x1d4402287ed051e) (w 0x84414385cf0db6 0xfac00f82670c76 0x118423b83a300ee 0x1163158629033a)) (q (w 0xc5a07dc0d30209 0x1d12082c341126e 0x15f423f84bf0982 0x26427384f103be) (w 0xa1c1ed84dd0eb6 0x1894319801f0c76 0x676022862b0c52 0xa1c14d88e904c1))) (q (q (w 0x229415e803b0a02 0x24f417e84eb09c6 0x10940a78453089a 0x18ec1ed863908d2) (w 0x6741a5834506ca 0x11431880770c56 0xac4280419d8c52 0x93400f42118c76)) (q (w 0x13ac27182110732 0x18c4234844d127a 0x18ac31d8629008a 0x93603b83450696) (w 0x244c03382b904d5 0x7c1db82870bce 0xfac3128633024a 0x18bc31d83a300ee)))) (q (q (q (w 0x11431c824d033a 0x842022c6290c56 0x64c13583c1078e 0x93402285110c6e) (w 0x674317863b0c72 0x189431983a30c52 0x18ba022c0770c56 0x69c0168461011e)) (q (w 0x18ac022862d0082 0xac415640458c72 0x174c31384a50926 0x189431985cf0fd6) (w 0x64c02283d10fa6 0x1c1c1d740778c56 0x18ec31880770956 0xb7c05d8589067a))) (q (q (w 0x18dc31c842d07fe 0x39402985110632 0xedc02283e707ca 0x18a4098862d02c6) (w 0x12c10a836080ef 0xb7444384b908be 0x14c288842d00ee 0x18b41ff83b705be)) (q (w 0xf9407281630262 0x12e0c5804507ce 0xfe38a803f0ddd 0x6fc12284bf0515) (w 0x88c18b4053850e 0x16d41b28495083e 0x15342ab851f0ac6 0x77c2be846102fa))))) (q (q (q (q (w 0x13c427980990602 0x35414384dd09ca 0x139c25f4077837e 0x1de14384dd00ee) (w 0xf4431586250c66 0x12c3178629008a 0xbc19880dc808b 0x18ec022801e8097)) (q (w 0x3761b8843e808b 0x396002823f0ad1 0x1bbc2ad829310d9 0x91400380bd022a) (w 0xa4c14880e4800f 0x3961108672817b 0x88c2a183670bdd 0x1439684cb0992))) (q (q (w 0xe643eb41318bf2 0x11320c5c2810fa6 0x138c14681dd0086 0x1f4c28087770aca) (w 0x160c1294043850e 0x3540ee817d05aa 0x1e5c180419d8aa2 0x69e14387d30eee)) (q (w 0x17c20efc47709bd 0x45c13b42118132 0x8fe0f185f904fa 0x39e07180e70a2d) (w 0x1cf447e803b0229 0xd342a6855901ce 0x1c5414981a68077 0x4da073c245097e)))) (q (q (q (w 0x91401d404b8096 0x1743c386fe8077 0xdd448c405d82aa 0x69e0e58044822b) (w 0x1120e5c4710001 0x724022407b80f6 0x13bc44a88028393 0x22bc0b785bf0346)) (q (w 0x91407485650ad6 0x61c485416f82f2 0x3ac22b8459058e 0x25437841a3895e) (w 0x9360128720812b 0x1ae2133c6ef007e 0xd2135c46508de 0xb42ec42778652))) (q (q (w 0xaca140c5db0bc2 0x9fc18b834b0446 0x108c3ed875107ee 0x34c0008371029e) (w 0x155c191428d88de 0xf4c1ec88610a86 0xace2888434855b 0x2120e9c06703a5)) (q (w 0x5c2d6408581f2 0xb0e0b082da802f 0xc20b0c1611075 0x1f406f40318a22) (w 0xb2624183e081bf 0x1d12169c3030081 0x5e407442d78906 0xb6e002891a81d3))))))) (q (q (q (q (q (q (w 0x112005c0d30015 0x8f4022423b8476 0xb7623e8044847b 0x11216fc4790089) (w 0x90402242e588f6 0x8de11b80448483 0x112041c0830089 0x1fc02240818102)) (q (w 0x1e603c804480ff 0x1120ccc1990089 0x60c022419b8336 0x6160c280448307) (w 0x1120d8c1b10089 0x71c02241c5838a 0x6860d08526808b 0x170a0ddc4850375))) (q (q (w 0xad400f8741010a 0x170a0e3c5ab0b5a 0x25242e042e7863e 0xea2174c5a308d2) (w 0x40400d40c18182 0x68610981a08037 0x71c2de82e90001 0xac00d82b50b56)) (q (w 0xb74160401b8ce6 0x103c15a8456838f 0xac172802b095e 0x16b400d82e68427) (w 0x100c288850a856b 0xba615a801e85cf 0x10941a08067060d 0x60c02242eb8842)))) (q (q (q (w 0x8dc0f042ef847a 0xc0be4237847a 0x148c28f80f10a9a 0x95c27b827f050a) (w 0x3ec130819504aa 0x1152078c24504be 0x70a12bc15501f2 0xb7c22d41c38946)) (q (w 0x89c2c2825484c3 0x1584113c283048e 0xa1449642478a9e 0xbd62e5825685e3) (w 0x49c094809d0ce5 0x72204ec143028e 0xfc06b41c9830a 0xa4c122848b01af))) (q (q (w 0x6b63d481ac85f3 0x198400f828705f1 0x9c38042fb8d66 0xa0c3eb40278052) (w 0xbf620e86a88053 0x1cc358867d08d2 0x23ec00f43018d62 0x69e35981a702ea)) (q (w 0x1c54147812700b9 0x20c00f82e91176 0x61c0d3807b0102 0xcf424c88da834f) (w 0x24c05a88f70886 0x5240a9824d014a 0x78c0f483d10a8e 0x239407385190c1a))))) (q (q (q (q (w 0x9414780e101de 0x1d4c38a873d018e 0x6c4143824511f6 0x22bc16e81a7003e) (w 0x1aac3308301030e 0x172049c6b30202 0x4a414a873d01c2 0x1760c38613003e)) (q (w 0x107435487b30001 0x8dc120805d0d62 0x1a34049823d0c26 0x248a02ec6b10f52) (w 0x24e11287f504b6 0x176358805d00e5 0x1ce0c3818f05f9 0x17435781cb0d19))) (q (q (w 0x23ec35940a58d62 0x3be27184fe81cf 0x5f42a6817f01ad 0x7941228753004a) (w 0x1acc14386ab0cc2 0x19f206bc0a501ce 0x7ac15741298c4e 0x1774043808b1176)) (q (w 0x78c24986090252 0x940dc83d1025e 0x1aac1228753018e 0x39c143851305f6) (w 0x1743578769014a 0x1acc06b873b0292 0x202a02ec01f0d62 0x4c00b40a580f2)))) (q (q (q (w 0x664259400f801e 0x63c3ab401385ca 0x1ac1168656802f 0x2a427487ba81af) (w 0x11a4036810b073a 0xacc22080a080db 0x1382050c3b70406 0x39e16e849b047a)) (q (w 0x3d2085c37b02bd 0x1004285400f801e 0xb1c07088be81eb 0x10040c7857504ca) (w 0x5400882e88253 0x2ac05840118032 0x86c37d821d016e 0x20415a40158942))) (q (q (w 0x148438b401980f6 0x34c1e2828c80f7 0x19ec34587310f96 0x2060a786a30cba) (w 0x20bc0ce85510a39 0x2ae39685430aca 0x41ed80770cf5 0x17602e869a80ef)) (q (w 0x54e32e80770d15 0xb344348899061d 0x19e432c85f10d1e 0x28c02681530002) (w 0x972051c4630d02 0x70c0828399049e 0xf041cb880d0946 0x141b88731084a)))))) (q (q (q (q (q (w 0x4161228819041e 0x91440c829b01e1 0x95c14780f082a7 0x4040ccc81902bf) (w 0xa8a0cec3a3048a 0xbc438a803f0266 0x1adc05f8257051e 0xe8c12281010332)) (q (w 0x3c205fc4630d02 0x3ea099c2451032 0x95c3a88199851e 0xe8c08086bb02a6) (w 0x2fe05f84630d02 0x2fc029c3db00a5 0x118c34083a30202 0x99c1478256817f))) (q (q (w 0x2fc34c88fb0ea6 0x37417f40bf8202 0xe841cf80210722 0x1406a80270e02) (w 0x3761478132804f 0x1a3435486ab0339 0x1dc02640bf817e 0x1de2318681000a)) (q (w 0x4542a48219054d 0x9c40a8823105c6 0x1a2c0c0881906e2 0x1dc33c868f0d2a) (w 0x91408080050d02 0x7c05f805d08c6 0x17dc1e0828c80ef 0xdc40828731084a)))) (q (q (q (w 0x146a05fc20f000a 0x20643ed856501c6 0x1d40f883cf0da6 0x2fc2fe86b70a6e) (w 0x180205fc245000a 0x118c34080bf029e 0x1b4c1428032817f 0x1b6c0a78075079e)) (q (w 0x1433f85ef1032 0x1d040294105848a 0x118c3408105017e 0x12ec0f340bf8746) (w 0x1408685d901c6 0x5407080ec820b 0x1ea00ac50f0da2 0x5203dc0050dea))) (q (q (w 0x4140ab807b051e 0xf3c40c83710822 0x1a3c34a814f03e2 0x91405f86790be2) (w 0x1dc05184630d02 0x1d40138168802b 0x9d440c86db0e82 0x1aa433e86af0bea)) (q (w 0x91400a86ab0d1a 0x5600f807708c6 0x1de14383db05d5 0xa2a03dc7090021) (w 0x1c8c3a882a703ca 0x5f42e640a38002 0x20343f182bd0732 0x20c03d40bf855a))))) (q (q (q (q (w 0x3e405a82090482 0x55407888d3051e 0x15942a880bf084a 0x2064051828504fe) (w 0x1b14344804d0d76 0x404002824500ee 0x1ee00a801f0002 0x28e10480b50021)) (q (w 0x20c07c870901ba 0x14c35d85e30482 0x14c02680010202 0x408080150f9a) (w 0x7c03d81510292 0x1184047831a80f7 0xca03dc07b011f 0x1b4c1e788190fb6))) (q (q (w 0x180435d824300ea 0xce122800500ee 0xcc0a780530c01 0x14e03d87cd0002) (w 0xe8413e80c70095 0xf6c15b802f10de 0x23c029801e8097 0x1ce40f4812e80a7)) (q (w 0x1d4c47d802500ef 0xa3c38480a280f7 0x176413382410106 0x3e403d814902a2) (w 0x40434888fb0ea6 0x14c00a8699003e 0x20fc16b81d680f7 0x7a41fc81b303fe)))) (q (q (q (w 0x20da05ac469059a 0x120413880250836 0x2d40a888fb0ea6 0x11a408086590d22) (w 0x1ec3458699003e 0x19e434780150982 0x1fec213407b80a6 0x53403483eb01c2)) (q (w 0x91c2b64069904a 0x1cec0f482010466 0x1a400f814f0e6e 0x1a4400a84c10d32) (w 0x11a403d85f1077a 0x1a602986790d1e 0x15cc4508197060d 0xc2c2c381bb01b6))) (q (q (w 0x1a640ff83f9107e 0x1a2c16688990366 0x1ec2f8814f00d2 0x1a4432c868f08d2) (w 0x5426080530cf2 0x1a6025844280a7 0x11203bc07711f5 0x78c11b81e1042a)) (q (w 0x4bc28281470032 0x3e42088221051e 0xc843ae83d101f6 0x1a6c30986ab05ba) (w 0x1d4c47d8175050e 0xa1c08b80770292 0x11a400086ab0d66 0x1ee15c82c8808b))))))))) (q (q (q (q (q (q (q (q (w 0x1163548045003d 0x17d400f81c70d65 0x14c346867d008a 0x1b140af4015802a) (w 0x91440c8101005a 0x11635d8015009a 0x31c03b81490045 0x2ec1db80190ea6)) (q (w 0x1ba029c287022e 0x131c17f82f7007a 0x2ac29587030316 0x7a41118231048e) (w 0x1a8408b80050e76 0x1d92037c193050e 0x8ac27184a3018a 0x334078812f0f0a))) (q (q (w 0x23ec3a988190372 0x14c3518065048a 0x118c1438117124e 0x1140808015005a) (w 0x1d440638022808b 0xd32011c019076e 0x9c03a86db015a 0x206436586c50c02)) (q (w 0x11435d8463048a 0x13ac0ed80aa80a7 0xa433b82550926 0x1d92014c2870d42) (w 0x63428181c305a2 0x162056c7850926 0x91c2bf854705a2 0x222202cc2870156)))) (q (q (q (w 0xf2409884eb05a2 0x2b402c81d103b6 0x1a840028029019a 0x133202cc193050e) (w 0x147c1b38223094e 0x7bc0be854d0ac6 0x34c03a867704b2 0x1435b85f70326)) (q (w 0x162056c2870d42 0x14dc03780f1051e 0x9143a987411032 0x10542008287022e) (w 0x88c0554059805a 0x1d4014876905e2 0x1a8c2f9819301a6 0x45c35080ad00b2))) (q (q (w 0xb40298927050e 0x118c0228005002a 0x2ec0b180228053 0xa1c016867b0047) (w 0x1cb416a844c808b 0x7bc2e484eb0186 0x19dc12a825907be 0x34c03a87111226)) (q (w 0x195408b80450bde 0x118c14386a10d0a 0x124439640458cfe 0x11434440438086) (w 0xa600f80150052 0x2dc04580970245 0xdf4091404587d2 0x1b42022c0450706))))) (q (q (q (q (w 0x128c2ef40538802 0x174c1508493041a 0x63202cc231022a 0x222427f84cb0896) (w 0x1bbc0ca828f053a 0x1a6403b81030e7a 0x9143a880c9019e 0x196434880230be2)) (q (w 0x1a3c23184010d2a 0x1de143869880df 0x54014801f00de 0x22a41d5876480df) (w 0xb1402c82710666 0xbe401281b902e6 0x91424087510e46 0x196434884150d32))) (q (q (w 0x1a54347868b059a 0x1a2c23184150576 0x7c03b86790d1e 0xa6014806f002a) (w 0x100428883b70249 0x5401486db0c02 0xf9c0084059809a 0xedc10180a10216)) (q (w 0x1d82037c4010a22 0x126c0c185e3047a 0x18042888771001e 0x16413e806f0486) (w 0x13434480150052 0x1d440cc80f4801f 0xa1c01680290a22 0x1b8a02cc00f002a)))) (q (q (q (w 0xfd4387825101ee 0x1444460850d00c2 0x1be20482a502c6 0x1d442f980fb051e) (w 0x16401682870db6 0x3e00a8029001e 0x7a02cc09b0021 0x12d4283400f801e)) (q (w 0x1444131827b0022 0xdec03040778802 0x98c0e0843d07ca 0xeec204851102b2) (w 0x5403b802880c3 0x1bc42883a8812f 0x1d4401281010d16 0x120434c828711f6))) (q (q (w 0x18400f84690d16 0x3c33c868f012e 0x422007c0150052 0x5f200ac005009e) (w 0xf7c0f782bf0452 0x19dc08b82590cb6 0xa606982870e22 0x1240f48419097d)) (q (w 0x23ec0128245008e 0xadc05740498ea6 0xcb41c4404f8eba 0x22405c853103fa) (w 0x178c3a8808304fa 0xa3c0c1836f01f6 0x144c285859302aa 0x141a030c0990a72)))))) (q (q (q (q (q (w 0x2364289806f8942 0x2640308689043a 0x103c16f83a30822 0x2643654061801e) (w 0x1841088600812f 0x18600782df012e 0xb7c030809903e5 0x6643a94061801e)) (q (w 0x104428986b30a16 0x3ca030c0610746 0x4041de803b003a 0x3c222840f00c2) (w 0x264026401d800a 0x18600e800f05be 0x18402ec05d0be9 0x20434d4061803a))) (q (q (w 0x34c3a0816b0d3e 0x3c222801d00c2 0xfe01f88e4803b 0x182409b81e3047e) (w 0x5d40fd8443005e 0x23ec14380c7019a 0x4b430081590ea6 0xb7c002801d048a)) (q (w 0x221c00e8827001e 0x1a22030c00f05be 0xf3c14f866f004e 0x1401d87410db6) (w 0x11bc0148688804f 0x1b2a013c445004e 0x18416f80270582 0x4bc01f4027801e)))) (q (q (q (w 0x110c017860903c6 0x3340b183d103f6 0x5d408b887f009e 0x23ec14387530be6) (w 0x3c16f804d0582 0x914016869f000a 0x43a00ec027003a 0x1acc380803b029e)) (q (w 0x1592013c0d3000a 0x10443f64015802a 0x61c38a828f0053 0xee007801d083a) (w 0x3c2228741004d 0xfe1728098804f 0x13401f802700b9 0x9e01d801d001e))) (q (q (w 0xee288840110b9 0x252402783d106ad 0x17cc0b1851100a2 0xa1c47d874102ea) (w 0x9c01d802d009a 0x7c007801d05ca 0x22411d80b8803b 0x3fc4a2402782ae)) (q (w 0xfe170819b00f2 0x14d2027c01d0d31 0x9406c826702fe 0x7c4290884480c3) (w 0x78c0038061029e 0x103c20885390b26 0x1964348800f088a 0x23ec3a980250d2a))))) (q (q (q (q (w 0x1a3402782870a26 0x1e00e8679003a 0x13e41688530241 0x88c2ab82270ad5) (w 0x53c48e819103d2 0x1a2c0268049050e 0x1a3432c8691000e 0x1c22003c01d0d2a)) (q (w 0x8dc22c87870106 0x221c3bd80a3028e 0x99c147841102aa 0x23ec207810101f2) (w 0xb9425786990ea6 0x2060078007003a 0x15940e2865f04f1 0x7a41498291043a))) (q (q (w 0x9a40a78737123a 0x5d401280810be2 0x1a6414388fb0ea6 0x7434686590d22) (w 0x206007800705ca 0x1a3434880490d31 0x40400e80810d16 0x1240d185f08093)) (q (w 0xb9400e80810d16 0x8a003c00f000e 0x342011c007050e 0x11c22181e3005e) (w 0x31c0ba869103f6 0x1d4c01281b907a2 0x1a2c348828705f2 0x91434c86f90cb2)))) (q (q (q (w 0x8c080815d05be 0x7434c8007001e 0x49c06582128047 0x7ec307808b0676) (w 0xb7c443812d0022 0x9ec0f6803f04f6 0x79c06385d902b2 0x1a6434a82870ea6)) (q (w 0x8c2f88007001e 0x4bc37c403f803a 0x6ac272813f048a 0x32439e8205119a) (w 0x23bc0b580eb019e 0x8c2f8803f0d16 0x3c22282450d32 0x7600e86590d22))) (q (q (w 0x74011c5110dc9 0x1e00f800f000e 0x15ba007c7b711f1 0x104400786bb0f6e) (w 0x10a00ec0070a26 0x1a8413988190fa6 0x1a741ed82870e7e 0x11c40e5801d009a)) (q (w 0x1c3a58005048a 0x1d7403d8056803b 0xa1c39f82730522 0x1b2c40c88f907b6) (w 0x1c122801d0d6e 0x195c0db8274803b 0x2404117875301c2 0x7435486af0d66))))))) (q (q (q (q (q (q (w 0x14a00ec0070012 0xa3c07083b30866 0x100447c8901001e 0x20ca01fc007003a) (w 0x58c35d8753018e 0x1aea021c3b70012 0xfc02185f70e82 0x13201fc01d000e)) (q (w 0x5dc38c80438ea6 0x195c0bd80390042 0x8bc122818f1202 0x194351865d0d3e) (w 0x1c00e802d007e 0xfe0ee85d4803b 0x1c5400581a50e01 0x143c103828f00be))) (q (q (w 0x1a241b884f90942 0x11c411783a3003a 0x1eda005c6b3000e 0x2c2b7801d8a26) (w 0x1372005c411000e 0x1c52023c28309e6 0x38c0c4401d803a 0x1b2a024c7910556)) (q (w 0x62400e40538016 0x9144a68047097e 0x19b4003841102e2 0x1abc02983db0d7a) (w 0x1a22005c8270016 0x5dc11780750092 0x18043628749042e 0x11c40058005048a)))) (q (q (q (w 0x1c439e401d800e 0x96c0c48521008f 0x1d2c08b80cd0522 0x8bc14387530ade) (w 0x91400e873f000a 0x17f200ec00708e2 0x74365800b0e82 0x1594023803e8017)) (q (w 0x122c14882930312 0x1d4406680d50686 0x1974238804d050e 0x2c0e5822f0d3e) (w 0x11d4342401d800e 0x2c00e86a30002 0x2362005c01f000e 0xa3c3f6401d80de))) (q (q (w 0x1fa415487e6808f 0x40c14b806c8093 0x97c13283470496 0x12414e801709f6) (w 0x1e4410f82250126 0xf8a024c46b031e 0x1cc421283170782 0x2c34c405386e2)) (q (w 0x1a5400e867880af 0x1a54117841108e2 0x1a3428980070016 0x2f200ec8270016) (w 0x8bc2b787530192 0x19e4122873f0d22 0x11c400e85f1042e 0x1a6400382450d2a))))) (q (q (q (q (w 0x21f200ec01f0016 0x13c429807d0de6 0x14c0a885d9105a 0x19e41dc83710a82) (w 0x1a3423886590d22 0x1a540048155045e 0x13e005801d000e 0xa441f7890102dd)) (q (w 0x20dc060824d05f2 0x23ec143856f004a 0x1cfc3e384710ea6 0x1a34080804f048a) (w 0x196434a801d0d16 0x96003800b0d22 0x17c434c814f00b5 0x1a5432c8691004a))) (q (q (w 0x2c346868b000e 0x1baa012c01f003a 0x16841d5831100ce 0xbe4148825b01d2) (w 0x11c4143856f11f6 0x196434882450e7e 0x1a2c0128057082a 0x1c0058695003a)) (q (w 0x1c0058695045e 0x1bcc3c9801a8017 0x2e005801e8037 0x5c41cf83d9057d) (w 0xe00180cd0726 0x7600384750d11 0xbb4211834b0f45 0xc1cf886105e6)))) (q (q (q (w 0x15c41c981710536 0x15ac38c82db007e 0x6a40bb817f0aca 0x24040c78039090e) (w 0xa4c14880050cae 0x1aea001c245129a 0xa3c00380030052 0x250400a40038746)) (q (w 0x1c00180d3029e 0x7c36282930522 0xc941644003803a 0x914139886f0e7e) (w 0x5fc1bc4015850e 0x21bc3ea8502803b 0x5400f402587b6 0xa441498003002b))) (q (q (w 0x134003800b0982 0x13041488293002a 0x1aa2001c0070016 0x143c3f684a10cc6) (w 0xf7c164401589c6 0x7201cc50109fe 0x1cc0d681a90042 0x1c00584c104da)) (q (w 0x54355817f0b5e 0x104414786b3000e 0x1c3d480030d36 0xb4c363404f8006) (w 0x17423a88670e56 0x168402783a30002 0x1c00584c104b6 0x6a2027c0030d56)))))) (q (q (q (q (q (w 0x5427f81ef00e6 0x2c000869b0822 0x14e3598289000e 0x13a02bc7a9000d) (w 0xa3c001805700a6 0x13e173800a8007 0x8438c80430039 0x113c0d4803d09d6)) (q (w 0x19432b818f0aea 0x102442d84a1095e 0x1444147804f0d3e 0xb400380050016) (w 0xec3d640218006 0x11d433d800b000e 0x5dc00f403d800e 0x163c032818f0352))) (q (q (w 0x840f182e70812 0xc0168511007a 0x2c003840f051e 0x7c0b687148007) (w 0x8600180070016 0x8201ec07d0e11 0xe00182a10562 0x8620e80510341)) (q (w 0x63c27d880504c9 0x146122873e8087 0xa600380210051 0x14e44e87430591) (w 0x10941bb836504dd 0x16bc012829f0c2e 0x15a428f856b0b22 0x9642483db0fa6)))) (q (q (q (w 0x58401b812705d1 0xcc01f815b0286 0x3842b284110bc6 0xa4414e8299090e) (w 0x23e40c78901051e 0x89410f822d000a 0x1c004894d0006 0x1acc026801f0d76)) (q (w 0x8b410f80248067 0x961ed87df0cd2 0x1c00584c10006 0x13b41258052807f) (w 0x104400a405389ce 0xa3c14882990072 0xa5c0294015844a 0x13ec12f83470496))) (q (q (w 0x1aac0028015002e 0x1a6c112874f031e 0x4019803f0d52 0x1c001800b0982) (w 0x5c0478056802f 0x5e026800b0052 0x13040038003004a 0x5447a40258016)) (q (w 0x87c00b88fb050e 0x1a6c00584c10006 0x7c01280070002 0x11d4012867c8003) (w 0x7a000c0070002 0x2c28886bb001e 0xec00380010802 0x3e026800b0002))))) (q (q (q (q (w 0x5600080770015 0x140c784870091 0x14c40b80a8800b 0x15d41e882d10596) (w 0x1304204818f0876 0x89410f800f0a22 0xe1c016865d0d3e 0x2c001822d0502)) (q (w 0x540008065000e 0xa0401681670cf6 0x40018007045a 0x1433d4017802a) (w 0x3c03280170be6 0x1c0008015005a 0xa041c3821d03be 0xc003822d002a))) (q (q (w 0x192002c00b0002 0x14230846b09be 0x8b400a8281070e 0xc10e800b000e) (w 0x3bc3f140018002 0x6a001c5430592 0x35c2ec8239007a 0x50c05181270cf2)) (q (w 0xa3c0aa80f90a0a 0x1c000800b081e 0x52a002c0070086 0x3e1498291050e) (w 0x195c0d480630039 0xf744114015831e 0x5414c81d30006 0xa3c1488293001e)))) (q (q (q (w 0x1964348800b0982 0x53c404818f0002 0x1cdc00f4003800e 0x1a6400285f10006) (w 0x1a3c34684110002 0x1843a940038002 0x7c48188fb00a2 0x63c45786910d32)) (q (w 0xc34580070d1e 0x11c47a40038002 0x1a6420888fb050e 0x1600380030002) (w 0x5e408f813b0839 0x1a6447d828700a2 0x1a4400580050d16 0x7c00380030002))) (q (q (w 0x4a4147804e8007 0x1c00580030a22 0x1a2c1668678800b 0x42048575000a) (w 0x1c00580030a22 0x12bc010885a800b 0x1c00080050d1e 0x92400580030a22)) (q (w 0xaa000c001000e 0x2da001c07900fe 0x160ab870900b2 0x1c24002837f0021) (w 0x49c00c40058482 0xa5404e40078286 0x2e20780870112 0x3e36683db0d2d)))))))) (q (q (q (q (q (w 0x14e200ac0c70ea5 0x21c33940178822 0xc0b28531008a 0x2e404580108037) (w 0xc0b285450036 0x144413180108007 0x1b32008c1590062 0x6e2ff86970e82)) (q (w 0x3c358801d904e 0x1c1c0fb80b2801f 0xa647c86b8804b 0x164a015c40f03c1) (w 0x103c09a402d881e 0xce207809c8063 0x1a5a01cc40f046d 0x17fc00786cd0e22))) (q (q (w 0xcac3a685ec8077 0xf605880b90e0e 0x49c1da87070415 0x4e4018403f81f2) (w 0x29401e80b11196 0x1784005823b0a62 0x76401f801906de 0x95c07c8411051e)) (q (w 0x1ac4364803b02aa 0xec17a86b8807b 0x294012403d807a 0xe4002800b0e9a) (w 0x640de84110a0a 0x55407c8411007e 0x1601d8687001e 0x2405381610ce5)))) (q (q (q (w 0x6fc2a480c70bc2 0x3e4208803f0d9a 0x1401d8687001e 0x46c06381be800b) (w 0x104407e80190d9a 0xec007815501f2 0x1ac4002803c804b 0x66c1304005803a)) (q (w 0x55401d403d85c2 0x6bc19580e4807f 0x2c01385310712 0x94a013c8cb0476) (w 0x914143836f025e 0x178404180268087 0x78c0df80d50086 0x3c00b8411005a))) (q (q (w 0xf4289803f0d82 0x1b2401d86970d9a 0xec07c80050d62 0x7e40fa8068802f) (w 0x1784005808307e6 0x1b340df80c70a92 0x141400980390056 0xb9400781550822)) (q (w 0x1400b86870d62 0x3e4012803b0d2e 0x1f64042400b8076 0xdc4004811900aa) (w 0xec07c815508e6 0x1b2436681bf018e 0x2c343800f0d62 0x1a5c04c86b08017))))) (q (q (q (q (w 0x2c00284770d9a 0x127419d4005803a 0xc2f0400b8122 0xe364821d0462) (w 0x252007c72f0d2d 0x4e0a381430586 0x86c1668905028d 0x1a1c0aa86b904d6)) (q (w 0x1a941f5801b0d92 0x14343f684a1000a 0x75420a851307d6 0x12c06f40178d9a) (w 0xee400984d9030a 0x105436681550d2e 0x9a009c0050036 0x8ec05280b1027a))) (q (q (w 0x20c00981d90112 0xfac00b81510bc2 0x4e00d8155082a 0x1a1c009800f0d99) (w 0x1b24399800f8d92 0x1362009c6cd050e 0x21f4090801780fa 0xee41ed81bf018e)) (q (w 0x4c0a885e10d2e 0x1400d800902aa 0x3e366800f082a 0x1a5c00782dd0131) (w 0x48400b811c801f 0x6fc37080c70bc2 0x2434b83b907b6 0x1b341438155001e)))) (q (q (q (w 0x2600284150036 0x1da2007c0150081 0xc409580030f6e 0x1a9402084090442) (w 0x243588697000a 0xcbc13b40138036 0x1bbc1478309001a 0x4c07084d9030a)) (q (w 0x640b1843b001e 0x2435884090442 0x6c34b80050d4a 0x9140da86ee8027) (w 0x223200bc041050e 0xac001852103c6 0x1ae40a282350aba 0x216c08384bd06be))) (q (w 0x33406a8017051e 0xf4409683e50eee 0x10241c781630026 0x2435886710036) (w 0x1a9402082870d82 0x9c697000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,72543851193575910949658664),(2,14429388853),(3,549702807322787773743620333608),(4,8053858357),(5,990906280989720749),(6,594277717488728213050944028805),(7,81919455436853),(8,1085491220154384602),(9,1153053454055677992),(10,10000244789),(11,26297272820382378997645330),(12,689131016530862120),(13,10201530421),(15,52),(16,132506654859305),(17,16175128801),(20,1035893889154064425),(21,12483674284),(23,1613965),(24,8191345245317726650516),(25,67102393526067035731165304),(32,8322211925),(101,119860593467525),(115,1153054009718054952),(133,77380144799411771631329433),(150,131956496638158),(160,8707854109071898083461),(193,11611185192),(194,11074052136),(207,126455515504774),(224,140752589652184),(228,8560118003801261121576),(238,14647097636781151133702),(253,1080994217462071444),(272,122060555886739),(305,1153054010859307213),(315,63173937978606307440132229),(317,1843419),(331,2535563671855448907461402672087084),(338,132506252337342),(359,47834259333127),(364,382851053202612229),(366,16175145000),(367,15638257704),(372,9798992004),(375,8892375573760450822184),(411,8302034751047588905101),(438,132506655138011),(506,120409275179158),(515,8301967182757513920662),(580,72544109348923648565641349),(596,463918596079820822),(620,84122774044792),(634,140753663410351),(642,122058341351574),(650,123709890871416),(656,1823994134176776196),(681,13691822215),(690,1783483730447679532),(758,119860593524856),(772,990886486760128652),(825,80273342496888),(858,8486042753695937536022),(887,4161183766),(914,108308070047826),(937,8389042196),(948,68723637919792),(955,563000534983155732),(965,2150150837689940076354300782198788),(1094,1819512527600877612),(1134,132506252443793),(1155,468430989316923400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xc409580030ed1 0x88437780e1002a 0x6c20480130856 0x1a9402080090d62) (w 0x1a92001c697000a 0x1c92007c005001e 0x2340f18035052e 0x101c174802b030a)) (q (w 0xa4c147833d013e 0x2c01940158522 0x7743a9400b8282 0x19cc0f180370aca) (w 0x2c01780cb0c12 0xfd40a380150bda 0x88400c838f0a0a 0x7ec14882930812))) (q (q (w 0x10c4001828f001e 0x1a9402086c10ce2 0x10ac00d81630d2e 0x1400486b10026) (w 0x563a980408017 0x12a435c84b90a1d 0x1a9400486b10812 0x7634b8687000a)) (q (w 0xb7c244827b0195 0x136400e86b5030a 0xa3c007800b01c2 0x88400c838f0006) (w 0x1ac420480130856 0x1a1c00286a50012 0x9da001c01b0d2e 0xa3c00e800d066e)))) (q (q (q (w 0x38426c86ef030a 0x10dc00c800f0236 0x6c20481630442 0x1a5c00180090d62) (w 0x1e003811a8017 0xa3c00380e10039 0x1ddc06380cd002e 0xc00583d1025a)) (q (w 0x1a5c02082870812 0x58c00286a50ce2 0xe00d80090d62 0x126c0cf85530885) (w 0xac16e82ef0306 0x13d401181550a0a 0x6c288840904c6 0x1e00486b10006))) (q (q (w 0x44c0cf82dd0391 0x8c00384d901ee 0x6c288840909ea 0x1e00180090d62) (w 0x141421480e70055 0x1c00c81110442 0x144420484f502aa 0xc00486b10036)) (q (w 0x7040858514800f 0x6c2888409000e 0xe00180090d62 0x22340e781cd0f15) (w 0xb3c00a80cd0a42 0xe3c02082d9050e 0x19c4364822f0d2e 0x1a1c00186a50d82))))) (q (q (w 0x11b44834005800a 0xdb4035822d0d72 0x102446e80110bc2 0xc0108028800f) (w 0x1c28a82a5051e 0x2435880030d0e 0xf8001000a 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h91 h96 h100 h114 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u130 := (R Z3330 u207 207)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1131 21),(R u127 Z2414 127),(R Z3938 u126 126)⟩,⟨Z181,(R u32 Z1504 32),Z2700,(R Z4108 u100 100)⟩,⟨Z565,(R u37 Z1873 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z565⟩,⟨Z921,Z2051,Z3651,Z921⟩⟩,⟨⟨(R u1 Z38 1),Z1188,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4014 u126 126)⟩,⟨(R u79 Z346 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2806,Z4128⟩,⟨Z617,(R u37 Z1908 37),Z3325,Z617⟩,⟨Z989,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3755,Z989⟩⟩,⟨⟨(R u1 Z103 1),Z1227,(R Z2511 u50 50),(R (R Z4038 u90 90) u100 100)⟩,⟨(R u1 Z415 1),(R Z1737 u50 50),Z2859,(R Z4156 u124 124)⟩,⟨(R u79 Z772 79),(R u37 Z1960 37),Z3427,(R u79 Z772 79)⟩,⟨Z1035,(R u37 Z2278 37),Z3854,Z1035⟩⟩,⟨⟨Z152,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2647,Z4085⟩,⟨Z512,Z1811,Z2911,Z512⟩,⟨(R u78 Z814 78),Z2009,Z3517,(R u78 Z814 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2353 u14 14),(R Z3915 u124 124),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1142 21),(R u127 (R u79 Z2418 79) 127),Z3991⟩,⟨(R u78 Z287 78),(R u32 Z1515 32),(R u37 (R u21 Z2720 21) 37),(R (R Z4112 u100 100) u126 126)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1882 37),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z941 27),(R Z2058 u100 100),Z3666,(R u27 Z941 27)⟩⟩,⟨⟨(R u1 Z45 1),Z1195,Z2472,(R Z4022 u100 100)⟩,⟨Z383,Z1659,(R Z2827 u63 63),Z4134⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1932 101),Z3351,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3769,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),Z2610,(R Z4043 u90 90)⟩,⟨Z462,Z1770,(R (R Z2880 u64 64) u184 184),(R Z4162 u124 124)⟩,⟨Z777,(R u37 Z1971 37),Z3471,Z777⟩,⟨Z1039,(R Z2299 u173 173),Z3872,Z1039⟩⟩,⟨⟨Z159,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z2655,Z4092⟩,⟨Z521,Z1819,(R u57 Z2926 57),Z521⟩,⟨(R u21 (R u1 Z836 1) 21),Z2019,Z3524,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1080 21),(R (R Z2376 u106 106) u126 126),(R Z3923 u90 90),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),(R u127 (R u79 Z2427 79) 127),Z3998⟩,⟨(R u78 Z293 78),(R u32 (R u27 Z1554 27) 32),Z2767,(R Z4118 u106 106)⟩,⟨Z600,(R u101 Z1892 101),(R u127 Z3298 127),Z600⟩,⟨Z946,(R u57 Z2070 57),Z3694,Z946⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1202 32),Z2478,Z4027⟩,⟨Z400,(R u37 (R u1 Z1678 1) 37),Z2838,(R Z4138 u124 124)⟩,⟨(R u78 Z718 78),(R u101 Z1936 101),Z3372,(R u78 Z718 78)⟩,⟨Z1017,(R Z2218 u105 105),Z3813,Z1017⟩⟩,⟨⟨(R u65 Z130 65),Z1305,(R (R Z2618 u59 59) u179 179),(R (R Z4047 u90 90) u124 124)⟩,⟨Z474,Z1775,Z2893,Z474⟩,⟨(R u32 Z797 32),(R u101 Z1986 101),Z3491,(R u32 Z797 32)⟩,⟨(R u21 Z1050 21),Z2329,(R Z3901 u90 90),(R u21 Z1050 21)⟩⟩,⟨⟨Z163,(R u21 Z1456 21),Z2665,(R Z4097 u124 124)⟩,⟨(R Z534 u15 15),Z1828,(R u57 Z3111 57),(R Z534 u15 15)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2028,Z3632,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1085 21),(R Z2403 u63 63),(R Z3929 u106 106),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),Z2439,Z4008⟩,⟨(R u79 Z334 79),(R u32 Z1608 32),(R u114 Z2791 114),(R (R Z4122 u106 106) u126 126)⟩,⟨Z612,(R u101 Z1898 101),Z3319,Z612⟩,⟨Z969,Z2135,Z3749,Z969⟩⟩,⟨⟨(R u1 Z90 1),Z1218,Z2484,(R Z4031 u124 124)⟩,⟨Z405,Z1723,(R u127 Z2849 127),(R Z4151 u124 124)⟩,⟨(R u79 Z764 79),(R u101 Z1941 101),Z3417,(R u79 Z764 79)⟩,⟨Z1025,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3820,Z1025⟩⟩,⟨⟨Z148,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2642 u113 113) u123 123),(R Z4081 u106 106)⟩,⟨(R Z481 u14 14),Z1788,Z2907,(R Z481 u14 14)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1996 101),Z3498,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1061 85),Z2340,(R Z3907 u106 106),(R u85 Z1061 85)⟩⟩,⟨⟨Z173,(R u85 Z1475 85),(R u114 Z2677 114),(R (R Z4103 u100 100) u106 106)⟩,⟨(R u79 Z545 79),(R (R Z1840 u44 44) u164 164),Z3168,(R u79 Z545 79)⟩,⟨Z897,Z2035,Z3641,Z897⟩,⟨(R u85 Z1111 85),Z2409,Z3934,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1133 21),(R u79 Z2415 79),Z3982⟩,⟨Z184,Z1507,(R u37 (R u21 Z2710 21) 37),(R Z4109 u100 100)⟩,⟨Z566,(R u37 Z1875 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z566⟩,⟨(R u114 Z922 114),Z2052,Z3661,(R u114 Z922 114)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1191 32),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4017 u90 90)⟩,⟨(R Z349 u69 69),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2812,Z4129⟩,⟨Z618,(R u37 Z1910 37),Z3326,Z618⟩,⟨Z990,Z2170,Z3756,Z990⟩⟩,⟨⟨(R u1 Z104 1),(R Z1230 u96 96),(R u114 (R Z2590 u113 113) 114),(R (R Z4039 u90 90) u106 106)⟩,⟨(R Z429 u137 137),(R u114 Z1757 114),Z2862,(R Z4157 u124 124)⟩,⟨(R u79 Z773 79),(R u37 Z1961 37),Z3428,(R u79 Z773 79)⟩,⟨Z1036,(R u37 Z2284 37),Z3866,Z1036⟩⟩,⟨⟨Z155,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2652,Z4086⟩,⟨(R u27 Z515 27),(R Z1812 u100 100),(R u57 Z2923 57),(R u27 Z515 27)⟩,⟨(R u78 Z816 78),Z2011,Z3519,(R u78 Z816 78)⟩,⟨Z1076,(R Z2354 u14 14),(R Z3916 u126 126),Z1076⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1143 21),(R u127 Z2420 127),Z3992⟩,⟨(R u78 Z288 78),Z1518,(R u101 (R u85 Z2736 85) 101),(R Z4114 u106 106)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z942,(R Z2059 u100 100),Z3668,Z942⟩⟩,⟨⟨(R Z61 u130 130),(R u32 Z1197 32),Z2473,(R Z4023 u106 106)⟩,⟨Z386,(R u37 (R u1 Z1666 1) 37),(R Z2830 u63 63),Z4135⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1933 101),Z3352,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3773,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 (R u27 Z1248 27) 57),Z2613,(R Z4044 u90 90)⟩,⟨Z463,Z1771,(R (R Z2881 u64 64) u184 184),(R Z4163 u126 126)⟩,⟨(R u32 Z794 32),(R u37 Z1972 37),Z3473,(R u32 Z794 32)⟩,⟨Z1041,(R u101 Z2304 101),Z3895,Z1041⟩⟩,⟨⟨Z160,(R u21 Z1449 21),Z2656,Z4093⟩,⟨(R u27 Z522 27),Z1821,(R u57 Z2927 57),(R u27 Z522 27)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2022,Z3525,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1081 21),Z2382,Z3926,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),(R u127 (R u79 Z2428 79) 127),Z4000⟩,⟨(R Z296 u69 69),(R u32 (R u27 Z1558 27) 32),Z2768,(R Z4119 u106 106)⟩,⟨Z601,(R u101 Z1894 101),(R (R (R Z3316 u96 96) u124 124) u126 126),Z601⟩,⟨(R u27 Z954 27),(R u57 Z2074 57),Z3742,(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z70 65),Z1205,Z2480,Z4028⟩,⟨Z401,(R u101 (R u65 Z1692 65) 101),Z2839,(R Z4139 u126 126)⟩,⟨(R u78 Z719 78),(R u101 Z1938 101),Z3378,(R u78 Z719 78)⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3816,Z1022⟩⟩,⟨⟨Z139,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),(R (R Z4048 u90 90) u126 126)⟩,⟨Z475,Z1782,Z2903,Z475⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1987 101),Z3493,(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1057 21),Z2330,Z3904,(R u21 Z1057 21)⟩⟩,⟨⟨Z164,(R u21 Z1461 21),Z2666,(R Z4098 u124 124)⟩,⟨(R u79 Z539 79),Z1831,(R u57 Z3112 57),(R u79 Z539 79)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2029,Z3635,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1106 85),(R (R Z2406 u15 15) u63 63),Z3930,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1171 85),Z2444,Z4010⟩,⟨(R u79 Z335 79),(R u32 Z1609 32),(R u114 Z2792 114),Z4124⟩,⟨Z613,(R u101 (R Z1904 u69 69) 101),Z3321,Z613⟩,⟨Z972,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3752,Z972⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2485,(R Z4032 u126 126)⟩,⟨Z406,Z1725,(R u127 Z2850 127),(R Z4152 u126 126)⟩,⟨(R u79 Z765 79),Z1957,Z3418,(R u79 Z765 79)⟩,⟨Z1026,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3821,Z1026⟩⟩,⟨⟨Z149,(R u27 Z1355 27),(R (R Z2644 u113 113) u123 123),(R Z4082 u106 106)⟩,⟨(R Z484 u14 14),Z1791,Z2908,(R Z484 u14 14)⟩,⟨(R u79 Z808 79),(R u101 Z1997 101),Z3500,(R u79 Z808 79)⟩,⟨(R u85 Z1064 85),Z2341,Z3908,(R u85 Z1064 85)⟩⟩,⟨⟨Z175,(R u85 Z1481 85),Z2680,(R Z4104 u100 100)⟩,⟨Z547,(R (R Z1842 u44 44) u164 164),Z3178,Z547⟩,⟨(R Z905 u50 50),Z2045,Z3644,(R Z905 u50 50)⟩,⟨(R u85 Z1112 85),(R u127 Z2411 127),Z3935,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1140 21),(R u127 Z2416 127),(R Z3983 u90 90)⟩,⟨(R (R Z271 u5 5) u14 14),(R u32 Z1511 32),(R u37 (R u21 Z2716 21) 37),(R Z4110 u100 100)⟩,⟨Z570,(R u37 Z1878 37),(R u127 Z3246 127),Z570⟩,⟨(R u114 Z925 114),Z2053,Z3663,(R u114 Z925 114)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1193 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4020⟩,⟨Z353,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2813,(R Z4130 u124 124)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1911 37),Z3327,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z992,Z2188,Z3757,Z992⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1239 27) 57),Z2594,(R Z4040 u90 90)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1760 u100 100) u106 106),Z2869,(R Z4158 u126 126)⟩,⟨(R u79 Z774 79),(R u37 Z1969 37),Z3449,(R u79 Z774 79)⟩,⟨Z1037,(R u37 Z2287 37),Z3868,Z1037⟩⟩,⟨⟨Z156,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2653,Z4089⟩,⟨Z516,(R Z1813 u100 100),(R u57 Z2924 57),Z516⟩,⟨(R u78 Z818 78),Z2016,Z3521,(R u78 Z818 78)⟩,⟨(R u21 Z1077 21),(R u78 Z2359 78),Z3921,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R u127 (R u79 Z2424 79) 127),(R Z3994 u100 100)⟩,⟨(R u78 Z290 78),(R (R (R Z1548 u90 90) u96 96) u126 126),(R u101 (R u85 Z2742 85) 101),(R Z4115 u106 106)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1889 101),(R u127 (R Z3261 u125 125) 127),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z944 27),(R Z2060 u100 100),Z3670,(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1199 32),Z2475,Z4024⟩,⟨Z395,(R u37 (R u1 Z1672 1) 37),(R Z2832 u63 63),Z4136⟩,⟨(R u78 Z651 78),(R u101 Z1934 101),Z3355,(R u78 Z651 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3774,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1251 27) 57),(R (R Z2615 u59 59) u179 179),(R Z4045 u90 90)⟩,⟨Z469,Z1773,(R (R Z2884 u64 64) u184 184),(R (R Z4165 u124 124) u126 126)⟩,⟨Z795,(R u37 Z1973 37),Z3488,Z795⟩,⟨(R u21 Z1044 21),(R u101 Z2311 101),Z3899,(R u21 Z1044 21)⟩⟩,⟨⟨Z161,(R u21 Z1452 21),Z2657,Z4095⟩,⟨(R u27 Z528 27),Z1822,(R u57 Z2928 57),(R u27 Z528 27)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2023,Z3546,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1082 21),Z2383,Z3927,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1167 85),Z2435,Z4004⟩,⟨(R u79 Z331 79),(R u127 (R u79 Z1595 79) 127),(R Z2776 u50 50),(R Z4120 u106 106)⟩,⟨Z605,(R u101 Z1895 101),Z3317,Z605⟩,⟨(R u27 Z956 27),(R u57 Z2076 57),Z3745,(R u27 Z956 27)⟩⟩,⟨⟨Z87,Z1214,Z2482,Z4029⟩,⟨Z403,(R u101 (R u65 Z1698 65) 101),(R u127 Z2840 127),Z4149⟩,⟨(R u78 Z720 78),(R u101 Z1939 101),Z3412,(R u78 Z720 78)⟩,⟨Z1023,(R (R Z2222 u105 105) u123 123),Z3817,Z1023⟩⟩,⟨⟨Z141,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2626,(R Z4079 u100 100)⟩,⟨Z479,Z1784,Z2905,Z479⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1988 101),Z3495,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2332,Z3905,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z165,(R u21 Z1462 21),Z2667,(R Z4099 u126 126)⟩,⟨Z542,Z1834,(R u57 Z3124 57),Z542⟩,⟨Z883,Z2030,Z3637,Z883⟩,⟨(R u85 Z1107 85),(R (R Z2407 u15 15) u63 63),Z3931,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,Z1182,Z2450,(R Z4012 u124 124)⟩,⟨(R u79 Z343 79),(R u32 Z1614 32),(R u114 Z2798 114),Z4126⟩,⟨Z614,(R u37 Z1906 37),Z3322,Z614⟩,⟨(R Z983 u91 91),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3753,(R Z983 u91 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1221,Z2486,(R Z4036 u90 90)⟩,⟨(R u1 Z408 1),Z1727,(R u127 Z2852 127),Z4154⟩,⟨(R u79 Z767 79),Z1958,Z3420,(R u79 Z767 79)⟩,⟨Z1030,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3823,Z1030⟩⟩,⟨⟨Z150,(R u27 Z1358 27),(R Z2645 u123 123),Z4083⟩,⟨(R u78 Z486 78),Z1808,Z2909,(R u78 Z486 78)⟩,⟨(R u79 Z810 79),(R u101 Z1999 101),Z3501,(R u79 Z810 79)⟩,⟨(R u85 Z1068 85),Z2343,Z3909,(R u85 Z1068 85)⟩⟩,⟨⟨Z178,Z1500,(R u114 Z2686 114),(R Z4105 u100 100)⟩,⟨(R u79 Z551 79),(R (R Z1843 u44 44) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z551 79)⟩,⟨(R Z906 u50 50),Z2046,Z3645,(R Z906 u50 50)⟩,⟨Z1128,(R u79 Z2412 79),Z3936,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1141 21),(R u79 Z2417 79),(R Z3984 u90 90)⟩,⟨(R u78 Z284 78),(R u32 Z1513 32),(R u37 (R u21 Z2719 21) 37),(R (R Z4111 u100 100) u124 124)⟩,⟨Z576,(R u37 Z1879 37),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z576⟩,⟨Z936,Z2057,Z3665,Z936⟩⟩,⟨⟨(R u1 Z44 1),Z1194,Z2467,Z4021⟩,⟨(R Z376 u136 136),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2816,(R Z4131 u126 126)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1913 37),Z3328,(R u79 (R u78 Z645 78) 79)⟩,⟨Z993,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3765,Z993⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),Z2604,(R Z4041 u90 90)⟩,⟨Z459,Z1765,Z2875,(R Z4159 u126 126)⟩,⟨(R u79 Z775 79),(R u37 Z1970 37),Z3470,(R u79 Z775 79)⟩,⟨Z1038,(R u37 Z2290 37),Z3871,Z1038⟩⟩,⟨⟨Z157,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z2654,Z4090⟩,⟨(R u27 Z520 27),(R Z1814 u100 100),(R u57 Z2925 57),(R u27 Z520 27)⟩,⟨Z821,Z2017,Z3522,Z821⟩,⟨(R u21 Z1078 21),(R u78 Z2370 78),Z3922,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1154 u151 151),(R u127 Z2425 127),(R Z3996 u106 106)⟩,⟨(R u78 Z291 78),Z1553,Z2753,(R Z4117 u106 106)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1890 101),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z945 27),(R u57 Z2067 57),Z3690,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1200 32),Z2476,Z4025⟩,⟨Z397,(R u37 (R u1 Z1677 1) 37),(R u127 Z2837 127),Z4137⟩,⟨(R u78 Z702 78),(R u101 Z1935 101),Z3359,(R u78 Z702 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2217 u105 105) u123 123),Z3810,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1293,(R (R Z2616 u59 59) u179 179),(R Z4046 u90 90)⟩,⟨Z473,Z1774,(R (R Z2885 u64 64) u184 184),Z473⟩,⟨(R u32 Z796 32),(R u101 Z1985 101),Z3489,(R u32 Z796 32)⟩,⟨(R u21 Z1046 21),(R (R Z2325 u105 105) u125 125),Z3900,(R u21 Z1046 21)⟩⟩,⟨⟨Z162,(R u21 Z1455 21),Z2664,Z4096⟩,⟨(R u27 Z532 27),Z1825,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u27 Z532 27)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2025,Z3613,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1083 21),Z2387,(R Z3928 u100 100),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),Z2437,Z4007⟩,⟨Z333,(R u127 (R u79 Z1599 79) 127),(R Z2778 u50 50),(R (R Z4121 u106 106) u124 124)⟩,⟨Z607,(R u101 Z1896 101),Z3318,Z607⟩,⟨Z959,(R u57 Z2080 57),Z3746,Z959⟩⟩,⟨⟨Z88,Z1215,Z2483,Z4030⟩,⟨Z404,Z1712,(R u127 Z2841 127),Z4150⟩,⟨(R u78 Z723 78),(R u101 Z1940 101),Z3415,(R u78 Z723 78)⟩,⟨Z1024,Z2256,Z3818,Z1024⟩⟩,⟨⟨Z146,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2641 u113 113) u123 123),(R Z4080 u100 100)⟩,⟨(R Z480 u14 14),Z1785,Z2906,(R Z480 u14 14)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1995 101),Z3496,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1060 85),Z2335,(R Z3906 u100 100),(R u85 Z1060 85)⟩⟩,⟨⟨Z172,(R Z1470 u157 157),(R u114 Z2674 114),(R Z4100 u126 126)⟩,⟨(R u79 Z543 79),(R (R Z1839 u44 44) u164 164),(R Z3129 u63 63),(R u79 Z543 79)⟩,⟨Z894,Z2034,Z3639,Z894⟩,⟨(R u85 Z1110 85),(R (R Z2408 u15 15) u63 63),Z3933,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1187 32),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4013 u126 126)⟩,⟨(R u79 Z344 79),(R u32 Z1620 32),(R Z2803 u126 126),Z4127⟩,⟨Z616,(R u37 Z1907 37),Z3323,Z616⟩,⟨(R Z988 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3754,(R Z988 u91 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1224,Z2487,(R Z4037 u90 90)⟩,⟨(R u1 Z414 1),(R Z1735 u50 50),Z2855,Z4155⟩,⟨(R u79 Z771 79),(R u37 Z1959 37),Z3424,(R u79 Z771 79)⟩,⟨Z1033,Z2276,Z3825,Z1033⟩⟩,⟨⟨Z151,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2646 u113 113) u123 123),Z4084⟩,⟨(R u78 Z496 78),Z1809,Z2910,(R u78 Z496 78)⟩,⟨(R u79 Z812 79),(R u101 Z2000 101),Z3505,(R u79 Z812 79)⟩,⟨(R u85 Z1073 85),Z2346,Z3913,(R u85 Z1073 85)⟩⟩,⟨⟨Z179,(R u32 Z1501 32),(R (R Z2698 u100 100) u124 124),(R Z4107 u100 100)⟩,⟨(R u79 Z556 79),(R (R Z1844 u44 44) u164 164),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z556 79)⟩,⟨(R Z908 u50 50),Z2047,Z3649,(R Z908 u50 50)⟩,⟨(R u21 Z1130 21),Z2413,(R Z3937 u124 124),(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
