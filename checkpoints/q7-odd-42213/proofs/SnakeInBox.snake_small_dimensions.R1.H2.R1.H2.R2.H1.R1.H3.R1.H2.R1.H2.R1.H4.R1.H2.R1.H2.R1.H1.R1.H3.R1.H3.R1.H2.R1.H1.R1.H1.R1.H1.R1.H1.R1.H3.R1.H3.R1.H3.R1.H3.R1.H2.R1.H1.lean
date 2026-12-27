import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772057652) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 16040845519) (lf 2089087)) (node (node (lf 110511187370119) (lf 16644014200) (lf 110511187370119) (lf 110511187370119)) (lf 11879702671) (lf 9076798001593970114710) (lf 3424553)) (node (lf 29139004465157) (lf 12819325083) (lf 140202833862871) (lf 3424615)) (node (lf 828750302635262088) (lf 113812943986823) (lf 13429788191944845393964) (lf 10201563160))) (node (node (node (lf 1409359877) (lf 1597547) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 123709085524113) (lf 17249009888)) (node (lf 112710479126669) (lf 3288670225) (lf 68725987057755) (lf 3473719)) (node (lf 117108257235077) (lf 68723570810909) (lf 141302345375905) (lf 3449251)) (node (lf 51131384569877) (lf 12101424440460528091144) (lf 1144045712696787118) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 828759099802157192) (lf 8043744303020015894674) (lf 3178761)) (node (lf 114910844690577) (lf 1387141674136125476) (lf 105181121517887267174711324) (lf 3227975)) (node (lf 1677910023) (lf 21475328048) (lf 6912794663) (lf 3473791)) (node (lf 8117414157133615890572) (lf 1695939) (lf 1859795) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 15033262176) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 120960574849172) (lf 3293467)) (node (lf 12013723795) (lf 170427658059798) (lf 53332690001999) (lf 3424599)) (node (lf 1261021641035644936) (lf 14295834821) (lf 991305) (lf 139647641436176)) (node (lf 811043) (lf 13758931085) (lf 16712122552) (lf 117659019165736)))) (node (node (node (node (lf 548871) (lf 13422362691) (lf 548871) (lf 548871)) (lf 6912548903) (lf 6510223439) (lf 210015244632158)) (node (lf 110510650499205) (lf 16040452263) (lf 14967087323) (lf 3260715)) (node (lf 83418980732527781374738436) (lf 1548349) (lf 1144037465621479630) (lf 3285391)) (node (lf 102814874558611) (lf 127008023109831) (lf 8523735143) (lf 98966515908636))) (node (node (node (lf 2483200005) (lf 1597564) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 1728595) (lf 3252619)) (node (lf 1171471) (lf 97318457409704) (lf 53332555767885) (lf 3391803)) (node (lf 117110136348821) (lf 103916332548268) (lf 1153045214564843680) (lf 3219847)) (node (lf 10478164998020038557708) (lf 936859236700815496) (lf 1657385143260282928) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 15772319828) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 1531274456545771588) (lf 3522833)) (node (lf 7674638256168252850316) (lf 101716973740197) (lf 123709890928845) (lf 3162443)) (node (lf 5838659603) (lf 680003) (lf 1108016365720846534) (lf 85771570872336)) (node (lf 157231907782670) (lf 1679437) (lf 17114800375) (lf 1925283))) (node (node (node (lf 40133852209159) (lf 139653010145376) (lf 40133852209159) (lf 40133852209159)) (lf 11611185293) (lf 1540282755446358086) (lf 3490077)) (node (lf 7748434236364146507923) (lf 136901614280873) (lf 6510338127) (lf 3178845)) (node (lf 153933305774088) (lf 13758931077) (lf 893035) (lf 92369177608216)) (node (lf 1859747) (lf 5436465223) (lf 8389615707) (lf 15771959336)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 5436416017) (lf 141304358887647)) (node (lf 92919001391241) (lf 3288719401) (lf 14967070931) (lf 3375413)) (node (lf 117108257235091) (lf 68723570860085) (lf 1585320401457348688) (lf 3359091)) (node (lf 102265051635858) (lf 7896134315035445444742) (lf 8523735087) (lf 116558702215196))) (node (node (node (lf 11074084997) (lf 117661166649416) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 6107619411) (lf 3326211)) (node (lf 113809185431687) (lf 3557187603) (lf 53332555702301) (lf 3408193)) (node (lf 7822230220957683957892) (lf 12819316910) (lf 1892579) (lf 3416479)) (node (lf 121508719730843) (lf 114362699776136) (lf 679987) (lf 13422362659))) (node (node (node (lf 79187223900077411688054791) (lf 123159664394326) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1053944579064430754) (lf 1531274456545656852) (lf 3293461)) (node (lf 1543675923) (lf 846777897163571364) (lf 1008927827197329612) (lf 3342667)) (node (lf 118207768879251) (lf 1728707) (lf 1108016365720617126) (lf 9664225296)) (node (lf 88521223381137) (lf 6241755205) (lf 17114783959) (lf 1335420))) (node (node (node (lf 22541666230281) (lf 15436054630) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 12617996332616565440534) (lf 3522847)) (node (lf 29139004465171) (lf 136351858458792) (lf 8523604059) (lf 3408225)) (node (lf 101715631349911) (lf 47834058006599) (lf 1941739) (lf 109961363914776)) (node (lf 10773096719422698307588) (lf 7449862223) (lf 114248139091603012690067514) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 15435874371) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 123709085573265) (lf 9408965512754617893054)) (node (lf 7379454313395251101828) (lf 3288702993) (lf 16846119067) (lf 3522869)) (node (lf 86321931657349) (lf 4094009373) (lf 141302345490641) (lf 3252619)) (node (lf 1286173) (lf 4899528773) (lf 140203773452463) (lf 10469859356))) (node (node (node (lf 11074183301) (lf 15772221512) (lf 11074183301) (lf 11074183301)) (lf 828759099802173604) (lf 14295916691) (lf 3514795)) (node (lf 44533509398537) (lf 12148170899) (lf 68725718556701) (lf 3522881)) (node (lf 47830433718291) (lf 21475328048) (lf 129757540286628) (lf 3359103)) (node (lf 8117288054694580748428) (lf 1695949) (lf 2023635) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 120960574963908) (lf 3473689)) (node (lf 10403094675) (lf 846777897163456660) (lf 1826911) (lf 3490133)) (node (lf 117657945956486) (lf 46734143692805) (lf 843817) (lf 117657408552976)) (node (lf 123156108116112) (lf 14832771277) (lf 141303956299961) (lf 11274838056))) (node (node (node (lf 84122371432583) (lf 1015915) (lf 84122371432583) (lf 84122371432583)) (lf 3154436111) (lf 999917328870719638) (lf 3211559)) (node (lf 46731190542357) (lf 4094124083) (lf 8523604047) (lf 3539297)) (node (lf 720660063086346376) (lf 56630687883271) (lf 1941613) (lf 126454038577176)) (node (lf 12148088997) (lf 16040730831) (lf 1711436586065690716) (lf 117659824472116))))) (node (node (node (node (node (lf 155653) (lf 136351522422836) (lf 155653) (lf 155653)) (lf 1368103) (lf 16040714383) (lf 1720444884832075870)) (node (node (lf 110512261111943) (lf 139654620758136) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 1794139) (lf 3162411)) (node (lf 46732801187861) (lf 12550824091) (lf 140202833862863) (lf 3457383)) (node (lf 1269787) (lf 127008023060679) (lf 15906480301) (lf 139648178307096))) (node (node (node (lf 2483101701) (lf 16643981379) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 1008921229322191048) (lf 3162371)) (node (lf 112710479093893) (lf 401425) (lf 53332555816989) (lf 3506487)) (node (lf 117110136316053) (lf 95509714816837451367415836) (lf 1153045214564942032) (lf 3506553)) (node (lf 51131384569869) (lf 114912455614661) (lf 7449976881) (lf 11274616867))) (node (node (node (lf 1006706695) (lf 123159530176596) (lf 1006706695) (lf 1006706695)) (lf 10994736881380318609442) (lf 1744981) (lf 3227913)) (node (lf 6493974569610265067656) (lf 1387141674136125460) (lf 123709890978005) (lf 3342663)) (node (lf 47830433718279) (lf 1597507) (lf 13208364209366475784230) (lf 3506559)) (node (lf 1812127759) (lf 1794255) (lf 1859763) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 1761367) (lf 3326235)) (node (lf 14161207443) (lf 20804059158) (lf 69825498701911) (lf 3473751)) (node (lf 153933305790484) (lf 117111478853765) (lf 991273) (lf 85772107743256)) (node (lf 1351843) (lf 15906611405) (lf 17181909176) (lf 123156577386536)))) (node (node (node (node (lf 548883) (lf 13423370312) (lf 548883) (lf 548883)) (lf 3154436103) (lf 6510223437) (lf 141304358985967)) (node (lf 92919001325701) (lf 16040583343) (lf 14832853203) (lf 3309867)) (node (lf 83418980840616371454885892) (lf 4094124085) (lf 1843297) (lf 3457393)) (node (lf 120407060603027) (lf 118211393151111) (lf 7449927759) (lf 10469531676))) (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 101716168335525) (lf 5839167571) (lf 3260675)) (node (lf 3154239495) (lf 1466419) (lf 68725987057749) (lf 3277117)) (node (lf 117110136283269) (lf 103916332548252) (lf 1153045214430625952) (lf 3277179)) (node (lf 88521223397517) (lf 936859236700815496) (lf 1007699) (lf 548899))) (node (node (node (lf 1543626759) (lf 136353669906516) (lf 1543626759) (lf 1543626759)) (lf 1925293) (lf 1531274456545771540) (lf 3178773)) (node (lf 7674638256168252850312) (lf 101716973740181) (lf 123709890928797) (lf 3244363)) (node (lf 188423) (lf 811075) (lf 1108016365720846502) (lf 10939924496)) (node (lf 157236471218198) (lf 5436448837) (lf 16712130791) (lf 16643981347))) (node (node (node (lf 13745036271621) (lf 15435915366) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 1540282755446358038) (lf 3522845)) (node (lf 1220629) (lf 136901614280857) (lf 8523620447) (lf 3277149)) (node (lf 88520954929301) (lf 14295801989) (lf 909419) (lf 98966247473176)) (node (lf 1351717) (lf 6376005711) (lf 8389615675) (lf 136350717116456)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 6510223377) (lf 141304358887615)) (node (lf 110511187435657) (lf 3288719377) (lf 16846151899) (lf 3391797)) (node (lf 99516339626131) (lf 4094074925) (lf 193520556818512) (lf 3391859)) (node (lf 119857237680274) (lf 8486430125394151096454) (lf 69826438291535) (lf 117658213859356))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (lf 101716705222821) (lf 5839151123) (lf 3350935)) (node (lf 113261375774854) (lf 483379) (lf 68725987057693) (lf 3440961)) (node (lf 1237015) (lf 17047216314) (lf 15839543492) (lf 3441021)) (node (lf 121506840682637) (lf 647235) (lf 1666398938913718322) (lf 13423108168))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 121510330785989) (lf 3375385)) (node (lf 1812111379) (lf 846777897163571348) (lf 1008927827197329564) (lf 3375445)) (node (lf 118207768879239) (lf 1859779) (lf 9076870067985174806694) (lf 13087408144)) (node (lf 123705863938201) (lf 7315497029) (lf 16577781975) (lf 17046683683))) (node (node (node (lf 40133852274697) (lf 139653412798566) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 118211661586583) (lf 3178789)) (node (lf 46732801122323) (lf 136351858458776) (lf 69825364418639) (lf 3440993)) (node (lf 101715094462601) (lf 56630687899719) (lf 1958123) (lf 116558433779736)) (node (lf 10773132750418740527108) (lf 6375989263) (lf 17114816731) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 15436636262) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 123709085556937) (lf 141304358969569)) (node (lf 7379454317793297612932) (lf 401453) (lf 9224371956933029675162) (lf 3359031)) (node (lf 99516339658901) (lf 8389107757) (lf 141302345490593) (lf 3375481)) (node (lf 51129237069845) (lf 40136939708425) (lf 131407143362735) (lf 15771861020))) (node (node (node (lf 13221666949) (lf 136352864600136) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 14698602707) (lf 3547567)) (node (lf 10035389090457605750796) (lf 12550824083) (lf 68725718491165) (lf 3547567)) (node (lf 1677910023) (lf 2621500) (lf 15839297700) (lf 3383707)) (node (lf 8117414157133615939732) (lf 1679555) (lf 2023603) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 14362312790) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 120960574963860) (lf 3490073)) (node (lf 12013707411) (lf 3422871575) (lf 53332690034775) (lf 3539285)) (node (lf 117657878806662) (lf 11953832472922519257092) (lf 8121016393) (lf 126453501706256)) (node (lf 303139) (lf 15906513101) (lf 17181909238) (lf 13087604776))) (node (node (node (lf 92918464454791) (lf 1925244) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 1108007568553951382) (lf 3227943)) (node (lf 29138736029701) (lf 8254890043) (lf 123710025195735) (lf 3228003)) (node (lf 828750302635278484) (lf 98531217785703672605851654) (lf 8389501005) (lf 10201423896)) (node (lf 11342749829) (lf 14966972615) (lf 1711436586065690684) (lf 123157382692916))))) (node (node (node (node (node (lf 548869) (lf 12080611380) (lf 548869) (lf 548869)) (lf 3154452519) (lf 1712209) (lf 210015244730478)) (node (node (lf 84122371432581) (lf 17046683772) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 6376104027) (lf 3195179)) (node (lf 46732801122309) (lf 16845856923) (lf 140202699612375) (lf 3539303)) (node (lf 3959660571) (lf 118210990497927) (lf 130307833036972) (lf 10940022812))) (node (node (node (lf 4630585349) (lf 16644595832) (lf 4630585349) (lf 4630585349)) (lf 3288670247) (lf 941365585509941392) (lf 3187075)) (node (lf 918828891648401540) (lf 97318524493969) (lf 68725718605909) (lf 3522871)) (node (lf 99516339626117) (lf 103916399665309) (lf 1013431976714698912) (lf 3539321)) (node (lf 10478164998020038606868) (lf 110514274869385) (lf 893009) (lf 11275624488))) (node (node (node (lf 1543577607) (lf 126458065109076) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 51132995624981) (lf 3211535)) (node (lf 7674566190327676371080) (lf 1387137825643986964) (lf 123709890977949) (lf 3408201)) (node (lf 5838675991) (lf 565315) (lf 127008828350631) (lf 3539327)) (node (lf 6375563287) (lf 1794243) (lf 1728691) (lf 1925155))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 52232641470487) (lf 3391773)) (node (lf 12013756563) (lf 170427658059798) (lf 6510338135) (lf 3490135)) (node (lf 1261021641035644936) (lf 13490495621) (lf 598057) (lf 10200834072)) (node (lf 1368227) (lf 15906480269) (lf 2056315) (lf 126455112319016)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 53331750395921) (lf 141304358985951)) (node (lf 110511187370117) (lf 16040452239) (lf 16846135515) (lf 3326251)) (node (lf 86321931657363) (lf 4094124061) (lf 1585320401457348688) (lf 3482023)) (node (lf 120409073885339) (lf 127007486173319) (lf 7449927727) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 6107603027) (lf 3293443)) (node (lf 5301985295) (lf 434227) (lf 53332555767837) (lf 3350935)) (node (lf 6641530511650192507012) (lf 103916332482716) (lf 1859683) (lf 3375485)) (node (lf 121506840682651) (lf 110514207752328) (lf 1007667) (lf 1335363))) (node (node (node (lf 2617434119) (lf 14228095060) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 1531270608053633044) (lf 3227925)) (node (lf 7674638256168252833928) (lf 103916265447589) (lf 123709890863261) (lf 3260747)) (node (lf 712727) (lf 1614019) (lf 1071983720075411622) (lf 92368640737296)) (node (lf 157236471218190) (lf 6241787981) (lf 16712130775) (lf 16644333688))) (node (node (node (lf 22541666164741) (lf 15772467302) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 1540278906820018198) (lf 3359007)) (node (lf 29138736029715) (lf 136901614182553) (lf 69825364451415) (lf 3318163)) (node (lf 101715094462613) (lf 7822338331541218279556) (lf 876643) (lf 10201096216)) (node (lf 29140078370853) (lf 7449747535) (lf 8523833435) (lf 11275305000)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 123709085573321) (lf 9445881521099734106334)) (node (lf 110512261177481) (lf 401455) (lf 14967070875) (lf 3424565)) (node (lf 117108525670547) (lf 4094074909) (lf 193520556802128) (lf 3506547)) (node (lf 981886983818403986) (lf 8486466157489704943750) (lf 69826438291503) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 126457259802696) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 14430150867) (lf 3416479)) (node (lf 26939175854089) (lf 417811) (lf 68725718556749) (lf 3473729)) (node (lf 1677910035) (lf 17047216302) (lf 15839543460) (lf 3506557)) (node (lf 121508719763613) (lf 745539) (lf 2056439) (lf 14227767331))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 117112149942421) (lf 3408153)) (node (lf 1812127763) (lf 828761849185206420) (lf 1008927827197264028) (lf 3391829)) (node (lf 83573018345606) (lf 1613893) (lf 991335) (lf 109960827043856)) (node (lf 123705863938193) (lf 7315628109) (lf 2039929) (lf 17046986878))) (node (node (node (lf 40134926082057) (lf 16643981419) (lf 40134926082057) (lf 40134926082057)) (lf 3288719375) (lf 122609976533143) (lf 3227941)) (node (lf 15944596496389) (lf 136351858360472) (lf 6376054863) (lf 3490145)) (node (lf 101715631349909) (lf 47833655336967) (lf 1925347) (lf 117657945423896)) (node (lf 11611218085) (lf 14027448519) (lf 17114816699) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 876611) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 114912724066449) (lf 17249059064)) (node (lf 1155085) (lf 3288670225) (lf 1810525) (lf 3408183)) (node (lf 117108525703317) (lf 8389107741) (lf 141302345474257) (lf 3408249)) (node (lf 33537050976269) (lf 44535120453641) (lf 1144045712696983758) (lf 136349911810076))) (node (node (node (lf 13221798021) (lf 13422788680) (lf 13221798021) (lf 13221798021)) (lf 828755251310133384) (lf 14430134419) (lf 3358983)) (node (lf 10035389090457605750792) (lf 837768498751226002) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 204823) (lf 21475328048) (lf 1892455) (lf 3408255)) (node (lf 8117414157133615939724) (lf 1794253) (lf 2056419) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 117112082825364) (lf 3522841)) (node (lf 14161191059) (lf 20804157478) (lf 69825498701915) (lf 3359063)) (node (lf 1253401) (lf 117111747322053) (lf 8121016361) (lf 136349106503696)) (node (lf 319523) (lf 14832738501) (lf 140754200477880) (lf 109962437656616))) (node (node (node (lf 110510650499207) (lf 17046683755) (lf 110510650499207) (lf 110510650499207)) (lf 11142328842871013425166) (lf 1108003719927611542) (lf 3309863)) (node (lf 46730922074117) (lf 11585104750433446281242) (lf 140202833862875) (lf 3342691)) (node (lf 828746454143238280) (lf 118211393167559) (lf 8389500973) (lf 15771828248)) (node (lf 12148121765) (lf 16040714439) (lf 1711436586065559612) (lf 126455917625396))))) (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 2751782919) (lf 53331750412361) (lf 210015244730462)) (node (lf 92918464454789) (lf 11745419407) (lf 6376087635) (lf 3244331)) (node (lf 83417800140907063963435012) (lf 9224227824150620029082) (lf 140202699579599) (lf 3309933)) (node (lf 10404369013426366930962) (lf 127007083520135) (lf 1957999) (lf 92369446043676))) (node (node (node (lf 4630618117) (lf 1015875) (lf 4630618117) (lf 4630618117)) (lf 2751782921) (lf 1008921229322190992) (lf 3227907)) (node (lf 918828892453707908) (lf 97318390276241) (lf 68725718605853) (lf 3359035)) (node (lf 117108525670533) (lf 103915996946589) (lf 1153045214564941984) (lf 3187075)) (node (lf 10478164998020038606860) (lf 114362699792580) (lf 892977) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 14227955796) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 51132995510293) (lf 3457297)) (node (lf 7674638247921714299016) (lf 1387141674136010772) (lf 121510733455517) (lf 3424585)) (node (lf 188435) (lf 581699) (lf 131407143297191) (lf 83572547584016)) (node (lf 6375530511) (lf 1053962173398220994) (lf 1126035161941164210) (lf 1335403))) (node (node (node (lf 22541666164743) (lf 15033401440) (lf 22541666164743) (lf 22541666164743)) (lf 12684992677) (lf 52232641372183) (lf 3440925)) (node (lf 14161240211) (lf 101716973658265) (lf 69825498701903) (lf 3539287)) (node (lf 153933305790472) (lf 14295867589) (lf 8120770601) (lf 10939990040)) (node (lf 1466531) (lf 1695823) (lf 8523849851) (lf 11275165736)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 6510223433) (lf 141304358953199)) (node (lf 110512261111941) (lf 1450033) (lf 14832853147) (lf 3457327)) (node (lf 99516071190675) (lf 8389107771) (lf 193520556818524) (lf 3539313)) (node (lf 120409073868947) (lf 127008023044231) (lf 8523735119) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 116561655005256) (lf 10000343173) (lf 10000343173)) (lf 101716705222823) (lf 5704933395) (lf 3318163)) (node (lf 9961593105863934074886) (lf 3959857203) (lf 68725987057741) (lf 3375425)) (node (lf 7822230218758660702340) (lf 103915929829532) (lf 13060772241828601151522) (lf 3391869)) (node (lf 121506572230805) (lf 114362699792520) (lf 811059) (lf 1597603))) (node (node (node (lf 4765048839) (lf 139652204838996) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 12544200348022960848916) (lf 3277077)) (node (lf 1204243) (lf 101716973625493) (lf 121510330736797) (lf 3293515)) (node (lf 5838659591) (lf 1630403) (lf 1108012517094375590) (lf 98965710602256)) (node (lf 157236471185422) (lf 7315529805) (lf 17114783975) (lf 1015843))) (node (node (node (lf 40133852209157) (lf 136354877866086) (lf 40133852209157) (lf 40133852209157)) (lf 15906218125) (lf 1540282755446259734) (lf 3490079)) (node (lf 46730922074131) (lf 101716906541208) (lf 6376087639) (lf 3375457)) (node (lf 88520954929289) (lf 1630279) (lf 1007723) (lf 13087473688)) (node (lf 29139809902597) (lf 6375989319) (lf 8523833403) (lf 139649252048936)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 114912858284177) (lf 9445881521099733975230)) (node (lf 110512261243017) (lf 3288703017) (lf 14698569883) (lf 3506485)) (node (lf 117110136283283) (lf 8389107765) (lf 141302345490653) (lf 3539315)) (node (lf 119859250946194) (lf 1646665) (lf 140203773452495) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 13422649416) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 14698586323) (lf 3449251)) (node (lf 44533509398543) (lf 12550840499) (lf 51132995575837) (lf 3506497)) (node (lf 1677910035) (lf 21475328048) (lf 15168209060) (lf 3539325)) (node (lf 6936696433977169445004) (lf 12175328519692063703106) (lf 2023651) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 121510330671253) (lf 3424537)) (node (lf 10134659219) (lf 846776247694688404) (lf 1008927826794610844) (lf 3424597)) (node (lf 117657945956498) (lf 46734412161093) (lf 843849) (lf 116557896908816)) (node (lf 123705863905425) (lf 14027432133) (lf 3080313) (lf 98967321215016))) (node (node (node (lf 79791760605864921497911300) (lf 16644923512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 1108007568553951430) (lf 3309861)) (node (lf 29139004497941) (lf 1531963) (lf 8523604055) (lf 3514795)) (node (lf 101715094446217) (lf 56630687948871) (lf 2056427) (lf 123155503644696)) (node (lf 99517145063557) (lf 14966989007) (lf 1144052309766652090) (lf 116560312827956)))) (node (node (node (node (lf 872488965) (lf 1925187) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 123709085556881) (lf 17249059040)) (node (lf 86321394720901) (lf 401449) (lf 53332555817045) (lf 3424567)) (node (lf 99516071190661) (lf 68723570810925) (lf 141302345474209) (lf 3424633)) (node (lf 51129237020685) (lf 4899528713) (lf 1076488969238724782) (lf 10469998620))) (node (node (node (lf 7231862348606289805445) (lf 139651399532616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828759099802173576) (lf 14698569875) (lf 3383707)) (node (lf 10035389090457605734408) (lf 1482805) (lf 105181121531399715726917660) (lf 3293509)) (node (lf 5838675991) (lf 2621488) (lf 6913024039) (lf 3441023)) (node (lf 8117414155484147122316) (lf 1925325) (lf 2056403) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 990909030104334484) (lf 3277083)) (node (lf 10403111059) (lf 20804157462) (lf 6510338139) (lf 3408215)) (node (lf 13745439023113) (lf 13758963909) (lf 6912811049) (lf 9664692240)) (node (lf 417827) (lf 15906480325) (lf 140754200477880) (lf 116559507521576))) (node (node (node (lf 92919001325703) (lf 17047576702) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 1108007568553853078) (lf 3375401)) (node (lf 46732801155093) (lf 12685107355) (lf 123710025162959) (lf 3408231)) (node (lf 828750302635278472) (lf 127007486189767) (lf 68726792233005) (lf 136349643374616)) (node (lf 12148056197) (lf 13893165199) (lf 1711436585126035516) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a22f8c56f0be1 0x1384234488786e6 0x1c84379488986ee 0xb62446c6571117) (w 0x181a447c12503ee 0x10ac23548918bce 0x99c13481b69127 0x17e42d58448912b)) (q (w 0x22662d58606912f 0x226e040808d0035 0x194c31f86dd08dd 0xf84052489d82ce) (w 0x227e272846e814b 0xab4450c0ff0585 0x174428384769147 0x229e39d86dc914b))) (q (q (w 0x194c454c73b0d35 0xab40b182df1157 0x13ac44848ad81fe 0x22c6398872e915f) (w 0x1b400648b38de2 0x5140b148b580ce 0x22e62c48604916f 0x31a45dc1f905ad)) (q (w 0x2c61e380a70162 0x22f62dc85bf0c29 0x6e40e082ff032d 0x23064538652917f) (w 0x230e30385ad05bd 0x18dc31c873f0d46 0x11aa462c6e10dca 0x45400d48c78b62)))) (q (q (q (w 0x232622c845b0076 0x534465c2ad05bd 0x233e215844a919b 0xe4a468c5d108f5) (w 0x234e23c847b0ba6 0x1cb446ac73b0e71 0x179c27b85fd0c0e 0x23660a6846c91af)) (q (w 0x231423548db8856 0x2376215814d09ee 0x11e623c85b908fd 0x117223fc4ff06fa) (w 0xb0a46fc12b06c6 0x16c418a88e181ee 0x227e09f889e91c7 0x1992472c2e90bc1))) (q (q (w 0x1cec38d46658e62 0x23a62eb88e78e72 0x178a475c12308b5 0xbb42f148ed85d6) (w 0x1a54390866691df 0x23c639886b08ccf 0x1ce4479c73b0ddd 0x18fc38885b291eb)) (q (w 0xb9c17587ea8e23 0x23e6390869491ef 0x1b5247dc8a90d21 0x23fe37888fd8e62) (w 0x11a4479c8f30db9 0x240e1c1854e9203 0x1adc482c6f70de9 0x1a4a484c513120f))))) (q (q (q (q (w 0x2414288490b91e2 0x11f2487c743121b 0x1c8436b49118706 0x24561ae84589227) (w 0x23dc3eb82ed1005 0x245e1c2847891ef 0x245a48cc2e90bc5 0x1cec357491b8a02)) (q (w 0x247e45486ae923b 0x1e1a490c33f05ba 0xb4a491c79d05da 0xd7423049258b76) (w 0x24a615682c4924f 0x24ae2e485cd10b9 0x24b63ef81230fad 0x19a2497c91f067d))) (q (q (w 0x48c40246698c72 0x48c4274931909a 0x18e43914933900e 0x1b3a49ac6f50bae) (w 0x90c1db868b0dda 0x24e62e685de926f 0x45c49dc2b905a5 0x24fe08b801a927b)) (q (w 0x1a324a0c3850035 0x1c72346c2430c66 0x175c4a1c6930e62 0x116a4a3c929128b) (w 0x22642344949886a 0x131c26783c69297 0xeb41eb83ae929b 0x25463988692929f)))) (q (q (q (w 0x20963e688250035 0x1b644a9c6f70d2d 0xab422682c512ab 0x256647f851492af) (w 0xcfc48ec91d0e71 0x2576485834092b7 0x1b624afc95908a1 0xba42ee49618dee)) (q (w 0x25061a7894092c7 0x259635987210e3d 0x175c22688fd0e39 0x245a4b4c42b12cf) (w 0x17b4303491789f6 0x25b62d8844c92d7 0x177a4b7c68b0485 0xbb443249718b92))) (q (q (w 0xf741e349738fc6 0x62c24d49758912 0x247445c4977887e 0x226644c846a92f3) (w 0xcea0d4c4b30351 0xdac00d497b923e 0xf1c24685c701c2 0x79422d845d07ba)) (q (w 0xe429b497d9072 0x35c00d803b12ff 0x10d40f288d312fa 0x23e647c873291a7) (w 0x12cc19085fd0586 0x2534464497d81ee 0x253639087329193 0x24fa4c0c8f90bf9)))))) (q (q (q (q (q (w 0xf74299493f8256 0x20e424483c707c6 0x124c1b383c69307 0xec00d80db0b8e) (w 0x234c4c1845b08b2 0x20e41c8882f086a 0x18c0f285cb069e 0x12cc2fe48d38a8a)) (q (w 0xec401882d69307 0xd7423083d9065a 0x10dc21c83c70036 0x12342e349858b8a) (w 0xd7400d83c70572 0x261422e845b06c6 0x49c2304985927e 0xf1c00d84cf06ba))) (q (q (w 0x261e46484370872 0xf1c4c4c4cf124d 0x474464898b886e 0xec41ec8460931b) (w 0x10e41e3889b06ba 0xd8422e489b886e 0x226e1a7889b131f 0x226c09081110035)) (q (w 0xa7c1a0489b869e 0x264e2bc85349323 0x1941d8499583d6 0x11724ccc405132f) (w 0x25d422d499b86d6 0x18342fb497588ba 0x1836127824d0926 0x267616e88a90e59)))) (q (q (q (w 0x14ca4cfc5e70bfa 0x108c1eb89a187b6 0x1dcc17587f69347 0x269e1b38458934b) (w 0xb724d4c6af0675 0xc5415689ab92f6 0x23c6478872e935b 0x4640c049af8676)) (q (w 0x26ce1ef85849363 0x18c0f2837f1135 0x26d61b085369137 0x26de2fe863b0e6d) (w 0x261446481291315 0x261610d8245049a 0x262e3b582031359 0x17840f282e91309))) (q (q (w 0x26b62d882c2930b 0x261c3b189851315 0x7942e5834f06fe 0x262e3be854500c6) (w 0x11ec01d80d70035 0x1234249845908b6 0x10d446449b9886a 0x18c0f2834f0722)) (q (w 0x26f62b287709377 0x18e439f86e51295 0xb7434f86a30c6e 0xc5c4d5494b89c6) (w 0x1dac1568781137f 0x7ac29a49c18406 0x27164de87689387 0x1b824e3c5e105d2))))) (q (q (q (q (w 0x272639f86e18e42 0x16c430389cb88d2 0x252e271894b0b5a 0x262c2e589c71381) (w 0x270639086c69317 0x1c8434f49c78de6 0xb744e6c73f0d3f 0x53417049cf8c0e)) (q (w 0x18fc39c88ae93a3 0x275638c862693a7 0x14ca4ebc00d0d0e 0x87c10d49d986aa) (w 0x15e44ec49db83ca 0x14dc135858493bb 0x9ac12049df8a66 0x6fa4f0c58504ca))) (q (q (w 0x275436549e38312 0x17f24eac3b7001a 0x17f24f2c6350e5e 0x27a628a89e79166) (w 0xb024f5c36b13bd 0x138c23449ed855a 0x27c62bc853293df 0x277c1aa89590891)) (q (w 0x1dcc3c084ab0efa 0xee43b9842b081e 0x18c1a784630722 0x27ce1cb898b0a8a) (w 0xb724fac4eb0a25 0x7e429a49f7855a 0x27ee47a860693f3 0x18c24fec4eb0a26)))) (q (q (q (w 0xae407446318c66 0x14dc13289b28c67 0xba40fc85350482 0x27fe2f985c69367) (w 0x1614124861f057a 0x277c21d836d0022 0x1782500c9b3078e 0x281629b8a038456)) (q (w 0x142c1a78a0107be 0x280c29a4a0783ca 0x280e1cb877d140e 0x11242d589930bf1) (w 0x1b1431a86d50e5e 0x280c032822d0742 0x1dcc3c084ab06de 0x8b41aa8a04845b))) (q (q (w 0x17e44e9872c845b 0x103c11646c58af2 0x1dd41c485450b96 0x79410d422d9316) (w 0x243a502c0631407 0x1da2487c8af09d6 0x8b64f9822d0aca 0x143a4ecc9d90891)) (q (w 0x1bdc37249f38de2 0x11a4504c6a3140f 0x27c42fc85ad05ba 0x1b4c396844906aa) (w 0x282e255842b06de 0x282c31f86dd08d1 0xd6a505c36f0856 0x1b2435ec6250d7a))))))) (q (q (q (q (q (q (w 0x13945054a0d876e 0x1dd42a282030f02 0x1dcc11687710706 0x44c49d422d9316) (w 0x262e447801b1277 0x112a505c1eb0a6d 0x17e2507c4ad0206 0x179c2fe4a1193e2)) (q (w 0x179c27589ce9427 0x285e4598514942b 0x8b450cc5cb0bb5 0x286e483833a845b) (w 0x24042874a1d8a1e 0x287e21584689203 0xcea510c9af0bf9 0x288e161890b9216))) (q (q (w 0x289631f869b13ed 0x143a513c40f0a29 0x23cc28749e793ce 0x17ea515c89f1453) (w 0x282423749939326 0x28be14f833e945b 0x1b9431c86a31199 0x28ce47885fa9463)) (q (w 0x26fa51ac3170682 0x282417049bf855a 0x514156846f146f 0x17ea51dc4e31473) (w 0x168c2fd4a3d8afa 0x28e62728a38947f 0x285232ec63b0cb9 0x3e43c44a15855a)))) (q (q (q (w 0x290e48987329483 0x15e41aa85f908a2 0x112a522c5350a6e 0x1ccc36c85fd0b56) (w 0x1a5434b86370c72 0x18a4313800c8d2b 0x18dc36b844a948f 0x17f416187330b62)) (q (w 0x277422846d78d2a 0x7ac29d49dd8bf2 0x10144874a498af2 0x29362d682e09497) (w 0x802527c07102cd 0xc5c36b4a51807a 0xf4c2fc4a5381fe 0x1454445868087a7))) (q (q (w 0x1a9631d86a48d03 0x222e28a89c70741 0x223c4e3c2b90035 0x854128488f85a6) (w 0x24a607f892894ab 0x12ac2f386c50a65 0x16c40af82e094af 0x103c4874a598742)) (q (w 0x1a62487c4ab0fea 0x1b6c494863b8c76 0x3fc522845103d6 0xd5425585e7121e) (w 0x275c121469994ae 0xe0c2a28698921f 0x7fc4e34699845a 0xdb24e3c2d905a6))))) (q (q (q (q (w 0x14d429b803307be 0x86a4ebc1f91366 0xef42e385f7049a 0x6c1b6843d0572) (w 0xd3c2998535007a 0x1b1252bc06303ca 0x295a362c5e70956 0xf40fc836d077e)) (q (w 0x1a6436285330a6a 0x15142e5834f0c02 0x8a234cc3830886 0xa7c03884130d02) (w 0x222a340c5650eaa 0x1f743a6840f00e6 0xa1c13f80c70d02 0x171c52b85f504a2))) (q (q (w 0xae41df83d707c2 0x6c1b6809b087a 0xf40f581f903fa 0xd3c299853506aa) (w 0x18c10181e506de 0x145420787dc877f 0xa1c13f80c70d02 0x161412883e507b6)) (q (w 0x15c410181e50bea 0x1b162b287ee8beb 0x18d437885f5107e 0x171c2f285f90e5e) (w 0x6c04d843d0572 0xd3c0f581fd03fe 0x17d62bc806303ca 0xf7c10d82450b09)))) (q (q (q (w 0x15c44eb85f50a6e 0x18c0f2834f077e 0x17d634a82c2877f 0xc5c07f86958b5a) (w 0x294e3eb888b94a6 0x294c2b2888b0fe9 0x12ac4454a538956 0xd542d58a1094af)) (q (w 0x1cbc36a895f0896 0x12ac28a86f10c6a 0x6c18489e292bf 0xf8c1f285ff04a2) (w 0x277c2bc826b03f6 0x11224f1c5330a6e 0x1e244f1835514b2 0x1b1c4af80eb01f2))) (q (q (w 0x18dc34d86d50e5e 0x1bc4379863f0c6a 0x200420785150dde 0x7941a78a570fea) (w 0x80c52984ab00c6 0xefc529821506de 0x8b42a285cb0d32 0xefe25583830886)) (q (w 0xeda34cc6870485 0xc9412846c78d96 0xba444786cb864e 0x257e47885fe911f) (w 0x11244f1c5ab0bf9 0x284631a86d50e5e 0x1862385c70d0e15 0xf7c5004a5389b2)))))) (q (q (q (q (q (w 0x8ac11885350a6e 0x1952500c5e103ca 0x26a52cc6930e62 0x172c2f0409b8062) (w 0x297613382d294b7 0x22b252fc0ff0589 0x19cc0f848ad827a 0x298600686230c4a)) (q (w 0xaf2520c0ff1481 0x16b43034a6381ca 0x1ce4533c2dd14cb 0x1d5239cc63f0d36) (w 0x7023aac40f0826 0x1acc19f4a69813e 0x29b62b287d694d7 0x59a537c13d05c5))) (q (q (w 0x1952538c2e31156 0x188c0064a7391fa 0xba44c546258c4a 0x110c1a789d69317) (w 0x22b440249d790f6 0x275e1c1854513ae 0x275c53ac5650fd9 0x8b41df8383107a)) (q (w 0x275e256844a877f 0x1b9431c86a305c5 0x29de0a2846d0dcb 0x8b4215820306de) (w 0x1a4253cc3bf10b6 0x1af43114a7b914e 0x23042364623801a 0x10ac35ec145116e)))) (q (q (q (w 0x29f6256850e9183 0xab453fca3708d9 0x13945154a81828a 0x143c2f28a529457) (w 0x18e439786f50bfa 0xd0435886b70c6a 0x10ac255890094a7 0x112c53981629507)) (q (w 0x12ac1b78a2a950b 0x2a2652b822c950f 0x2392545c50b0c3d 0x2a243fc8a8d8b96) (w 0x8b41df8a79150e 0x5a409b88b4951f 0x1cbc4ee4a9182c6 0x2a4432a86350daa))) (q (q (w 0x90c34386290c4e 0xa7c529831b061e 0x1ee440884ab1516 0x13644f949dd90aa) (w 0x217436a86190c6a 0x16ac2f285e70896 0x9c414284ab13ba 0x172c547821b0fc2)) (q (w 0x15142a3806303ca 0xefc53c8a19150e 0x223c10d45e5845a 0xd54224488f83ca) (w 0x15e42d589d893bb 0x1cbc36a85ff0bfa 0x27c421689dc93b3 0x215440883cf076e))))) (q (q (q (q (w 0x27c452685f893e3 0x144287851507e6 0x18dc31e869b0de6 0x59c32986570c7e) (w 0x1b3c45a800d0282 0x1a2c314862f0c4e 0xc6c18782430d0e 0x12ac36a872f13b2)) (q (w 0x14642a87b91022 0x341f9c14102cd 0x1a1c3148627116a 0x264418d830f0486) (w 0x14431a86550d62 0x223c13882150fc2 0x3bc07e80f90f26 0x2a243fc85e501d6))) (q (q (w 0x20443dc885510ae 0x80c1b7834f150e 0xefc116854500c6 0x1c8432b405194f2) (w 0x58c2f2c6b3077f 0x4fc3724629867e 0x3ac24e845a8c5f 0x194c37781630a2a)) (q (w 0x1f842b288308c7b 0x50414d8a608d17 0x5a41a08023026e 0x195c35b82c702c6) (w 0x18d431b86390d26 0x144c37886f30dea 0x3dc18a840f0aca 0x18e6272885c8c6f)))) (q (q (q (w 0x172c1a7837f1309 0xb8232bc54500c6 0x1a6c36ac46d0b62 0x103c31e863f0c5e) (w 0xfec3f786190b7e 0x1f841c881451296 0x18be3ee836f069e 0x12342e382ab1355)) (q (w 0x1e1c1ee831d078e 0x10d4464845b08ba 0x80c0f2834f0712 0x18bc3f4854500c6) (w 0x1fa432b821b050a 0x151c10185cb0fda 0x794031893f045a 0x14da317ca8d069e))) (q (q (w 0x1bd600d86e586d6 0x1bd2447c5651079 0x16c423646f58572 0x1a6c36e86d49297) (w 0x1b7635789908dab 0x1a2c0a286d50c7e 0x2a34116820306de 0x93c32b83090c5e)) (q (w 0x10d4464832c8d17 0x7941a7868b0712 0x93c126824500c6 0x261615c81548d17) (w 0xf741e3848d0b8e 0x25d422d845d08f6 0x15142e58389086a 0xd3c0f28063127e)))))))) (q (q (q (q (q (q (q (w 0xf400d4975849e 0x11842e2843905ae 0x794031893f08b6 0x1bd24ecc68b069e) (w 0x6cc06346f58592 0x7ac04d86810196 0x13544e386f505ae 0x151410189d9093a)) (q (w 0x2a340f2893f045a 0x9fc143862f0a16 0xfd41e183b90d16 0x195c1a789750722) (w 0x59a04dc063049e 0xa1e1a081b38bca 0x794546809b0435 0x51436a409b80c6))) (q (q (w 0x1a062598a2a8c5f 0x2882345c9b70d71 0x159441746f58bce 0x1a0449fc8410706) (w 0x26c426822d06de 0x23943ef468180a2 0x14404d85cb0d02 0x854365898a8d03)) (q (w 0x1abc19f497583ca 0x51436a863f1317 0xa7c41783831082 0x1e444ba87df0aca) (w 0x80c1b7834f0d02 0x26c424822d00c6 0x1cbc2fc409b80a2 0x265416046818c6a)))) (q (q (q (w 0xc5c348872d0bf6 0x5142d586d50c7e 0x27fa4bac2ad1502 0xa7c51a4995887e) (w 0x271e07d8168936f 0x1514101836f12e9 0x213404d87f7045a 0x14449f897580a2)) (q (w 0x142c1a78a00927f 0xe2449f87df1092 0x28644ba88410706 0x24fe02885450b96) (w 0x21ec18a88c90f3d 0xd3c15689bf1356 0x10d4031820303ca 0x216a464c93f0712))) (q (q (w 0x8b44648a151476 0xe42464c36f0406 0x18c0f2834f130e 0x261e272851292eb) (w 0xb0c4ecc5ad0bf9 0x18d4349872f13e3 0x1cbe28a86f10c6b 0x25d64ba83831375)) (q (w 0x26fa4ddca250d5d 0x136446849bf8406 0x1bbc31e85130266 0x254c161463d886a) (w 0x4cc17049538cb6 0x18fc26c869b08f6 0x103c3cf863d0c6e 0xe2421a883d12ea))))) (q (q (q (q (w 0x24fc10185cb0706 0x1f3c43d822d055a 0x28e442d4637904e 0xdbc4df88850c6e) (w 0x18de464822d0406 0x18f623788f30a25 0xdac230463f89ca 0x23261b083b08d37)) (q (w 0x18fa4f9c36108b1 0x1fe43fa8145081e 0x26c116836f0c6e 0x145231fc37f0712) (w 0xc744ffc40f1436 0x1e244028a018966 0x234c31b880112ea 0x24fc31f80510136))) (q (q (w 0x19420288c880a3 0x194c37781670a2a 0x1b543c4873b0966 0x2014400814512ea) (w 0xdbc10186370ff2 0xe0c31f809b045a 0x27c2028c93f00a2 0x145204dc7350d2e)) (q (w 0x15943fa422d920e 0x14417588048c6f 0x18f231fc5cb0bc2 0x21406248d3881e) (w 0x17841768a74927f 0x172c0288383107a 0x10ac0a68a7e942b 0x80c1bf898d109a)))) (q (q (q (w 0xd3c031887b06de 0xbb43f6888f03ca 0x172c02882ad0bc2 0x263650a885b0c7e) (w 0x1abc39d814d0da9 0x80c3f6829f0682 0x178250dc85b06de 0x285450d8a2585da)) (q (w 0x172c4c6879f062a 0x17d231fc63f00a2 0xb022fac3210206 0x10d423d498d9216) (w 0x286e4df863e942b 0x26a515c8f30a19 0x27da36cc6d90dee 0x24fa51cc7310d3a))) (q (q (w 0xbfc194493f813e 0x293604b81809477 0xbac2f04a5385da 0x29d62b288f694c3) (w 0x29843fa85d50bc2 0x286c02885cb0706 0x200444d863694f3 0x1fdc2728a828c6f)) (q (w 0xbac47b87f90c6e 0x18fc028836f0baa 0x172c2f08a791436 0x18de0ff82d480a3) (w 0xcae1958249065d 0x1b5439d872d1325 0x21443fd8145062e 0x23ec161432f8eee)))))) (q (q (q (q (q (w 0xcfc48f82e28c7f 0x23ee4cb82289137 0xe242148a8110b9 0x1e84265897508b6) (w 0x228c07580f7109e 0x21fc1b782030586 0x1444348885062e 0x28e43494993855a)) (q (w 0x264e10189931437 0x14dc51cc3df0a69 0x1cc434982c103d6 0x221418b83390d62) (w 0xbb43f7829f055a 0x294429a46938bc2 0x914349858513be 0x7942f082ed0436))) (q (q (w 0x1e0c15f887f00c6 0x1a4e2a285cb1326 0x14924c9c4cb0f41 0x294626583fb07ea) (w 0x195c53cc565107d 0x178417487ef10fe 0x2a0e34988070b96 0x1cec543c6af0681)) (q (w 0xe0c42e81450daa 0x2a2614f8a7906de 0x8a40b280fd03e5 0x1cec45a86530cfe) (w 0x10ac53f86d5056a 0x20fc1c1885d028a 0x1c6433986270aca 0x90c34186870e4e)))) (q (q (q (w 0x213c544830f0636 0x1fbc138829f1506 0x80c2f082e90436 0x21f4031836f03ca) (w 0x1e0c442882b0fa6 0x172c349880714c2 0xc5c4dd833883e7 0xa7c43382030ff6)) (q (w 0x186c02885cb14c2 0x20ca10dca1903e6 0x1441bf82298aca 0x189e50c81f30c36) (w 0x3fc3ca89751085 0x1a0e028886301ee 0xb0a343c6b10671 0xab4341869392ba))) (q (q (w 0x86c3bb829f062e 0x7cc30d88670c4e 0x23ea45ac0511432 0x14dc29981eb07b6) (w 0x265400d48fb93be 0x23ec1af8365078e 0x19fc2158a7f0556 0x18bc32b873b1086)) (q (w 0x7944288391028a 0x18c1a7836f0b96 0x1ddc14f88630a8a 0x1fec10186270436) (w 0x28640f9861b116a 0x10d422e421b80a2 0x86c1c182288c4f 0x14450c81f30c36))))) (q (q (q (q (w 0x18be18e83408437 0x1ddc32bc9730bc1 0x17d625c85f48cff 0x86c2e585d50cad) (w 0x14450c81f30c36 0x16ac0f5832e8caf 0xc5c1568a810582 0x1b5439d86910ff6)) (q (w 0x23944288777028a 0xdbc2e582030cae 0x86c3f188670a8a 0x14450c81f30c36) (w 0x86c54687e2865f 0x14450c81f30c36 0xab43418a228a8b 0x219c2a287fb062e))) (q (q (w 0x7cc30d832f0712 0x175433f80511432 0x7cc30d80510b96 0x1b5a0f9c21b1432) (w 0x17f210dc3210972 0x1516467832f9486 0x233a32bc13d14e1 0x1a0e07c867f8972)) (q (w 0x179c25c832f0895 0x1b562c48602865f 0x153a45ac4b90895 0x11da47dc5cb0a62) (w 0x13ec23b495d89fe 0x10f423e49738876 0xcbe07c832e92eb 0x16822eec5cb0bb9)))) (q (q (q (w 0x9a40e0499587fa 0x164c2ca89369377 0x60401882d48b27 0x13dc4484595823e) (w 0x1c0e38687029507 0x2a2627d84c50a4d 0x22124d8c08d1361 0x113a547c85b09ee)) (q (w 0xbc0bd4a9192aa 0xdbc2a74a9382fe 0x253438f4a958406 0x229c38d471f8bfa) (w 0x2a5e4e48892929b 0x214a54cc5790a71 0x2a0a54dc8450856 0x2a760a684f7152e))) (q (q (w 0x117254fc0590a9d 0x170c1684aa18246 0x2a962e7854e9547 0x2a82553c5c305a9) (w 0x18c40064aa9886a 0x2aae27d84788c63 0xcb2556c50108f1 0x24743044aaf849a)) (q (w 0xcf62c4833d1563 0xb52559c387075d 0x14044684a5d94ba 0x44007815a956b) (w 0x1d0c503847082b7 0xcf614f833c956f 0x235e18e84b911ad 0x1d1a35cc6bb0d71))))))) (q (q (q (q (q (q (w 0x16c06142a18542 0x540ab405b80ae 0x1c84380415782b2 0x1c0608188b482b3) (w 0x19c2390c5310a91 0x259419f46718d76 0xc743c74ab98bae 0x256c5414abb907a)) (q (w 0x29601b80a4957b 0x17da15ec1e70579 0x15cc2ce45778aee 0xe561a783948b3b) (w 0xe4a2cfc5730b3d 0xd3c1c84393869e 0x11061a884408723 0x8721b6c34d06d9))) (q (q (w 0x15cc2d0421d83ca 0x16162b885848b43 0x176a100c1e30401 0xc0c53145f78b9a) (w 0x2afe2e685e094c7 0x16024cac5731329 0x77410845818ad2 0xd6e1a2835a8423)) (q (w 0x14ba1bdc34706f5 0x76c0f8452f8ada 0x24fe0e8893e83e3 0x2782560c14d05c5) (w 0x40c10d49e18ae2 0x26e61e289b88437 0x2c22c9c56b0b25 0x18b400640b1802e)))) (q (q (q (w 0x36315800c8c5b 0x90a315c6850485 0x1a3c13e42438d12 0x1a1635382fc84fb) (w 0xeda17ec6a905f9 0x1b341db46898d92 0x1a9e36783b68d1f 0x14ba1dbc6d1076d)) (q (w 0x1bf429746a98df6 0x1b2638985b28a5f 0x16ca366c7170b65 0x1cac2f845b38e2a) (w 0x19b639d866c8be3 0xbf2342c73b0d09 0x1cc436442fd8e62 0x191e38686468d93))) (q (q (w 0x196a13ec70d04f9 0x1bdc337465b8dee 0x19ae35d866a8cdf 0x1a22324c6bb0c91) (w 0x1ca431546898e4e 0x190e38c86428c57 0x19d2326c7190c99 0x1c6433d46758e32)) (q (w 0x1aee38c86c08cf7 0x32354c7190d51 0x1c24121400d8e12 0x1a3e384868e8487) (w 0x1982328c6ed0ca1 0x1bb435f46618dda 0x18b6376862c8d7f 0x198a353c6ed0d4d))))) (q (q (q (q (w 0xf0400d46638d5a 0xd461a8801a8783 0x6a1a6c34d0035 0xd0c00d46ad9042) (w 0xd3e1a7801a8687 0x6a1a9c3530035 0xf1400d43bb8776 0x1b063ed801a878b)) (q (w 0x6a367c80b0035 0x20a400d46d1901e 0x1bde416801a8ddb 0x6a37dc8130035) (w 0x1dbc00d46fd9036 0x1c3640b801a8e13 0x6a389c7f30035 0x1e3400d47158ea6))) (q (q (w 0x6600c83c68037 0xf1a38bc7af078d 0x5c1e340138026 0xf1e3e48716802f) (w 0x1ab238bc1e714c5 0x1eb41a146ad8f8e 0xd4e0f483528687 0x1aa2297c1e10a5d)) (q (w 0x1e9436046a983c2 0x1b3e3d986ce8d83 0x1bb2368c7b70da1 0x1f5437b46ed8fa2) (w 0x1bee3dd86fa8def 0x1c2237ec7c30df9 0x1efc38647098ece 0x1c4e3d487128e1b)))) (q (q (q (w 0x6a38ac74b0e29 0x16d44dc401b8f0a 0x2c600780b08e33 0x12742e08a990bfd) (w 0xcda393c46108ba 0x1c02394c8cd123e 0x1b6608184b90db2 0x1c0618a83170f3d)) (q (w 0xac615882af121d 0x4c00b80191049 0x53416f472b90ee 0x1d1435282de8e63) (w 0x13f428180168e77 0x7e415c82d48e97 0x44409086c08ea7 0x1dbe2c487fc8ecf))) (q (q (w 0x1e1618b831d0f11 0x1ca23c6c4390699 0x18fc4664729862a 0x2314449463f855a) (w 0x1ece4b285d68f5f 0x1f1e18e87c38676 0x27523e4c3150675 0x11423eac42f085a)) (q (w 0x25b416147db94e6 0x1b5a3f9c95111fa 0x4dc52346958d2a 0x202e26e896a8daf) (w 0x203e204840b076d 0x143a07ac0f502d1 0x1c1c2c0481389be 0xad416f45818d4e)))))) (q (q (q (q (q (w 0x143a40bc1370e0f 0x204a40dc49f09ba 0x4d40b14813893e 0xb7a410c0ef026b) (w 0x22a422588298b62 0x58c32a865311fa 0x90c355482d827a 0x3432743238646)) (q (w 0x1aae2758608801b 0x243e08b812b0685 0x229248fc12908b5 0x16b416e496586fa) (w 0x25b6099847a92d7 0x21fc00980170ded 0x275620585149373 0x1b5a531c06707e5))) (q (q (w 0x4f416f46d78282 0x2b0e33881ca9533 0x1a94461c8d51185 0x1452562c6f90dde) (w 0x17ec43c4ac78956 0x116a564c5690ade 0x15bc2fc4acb81d6 0x2b3e15986c8959b)) (q (w 0x1812568c5eb0bf9 0xd142244ad384ee 0x9dc3044ad58692 0x9cc4b58ad284ef) (w 0x174c1c1847692d7 0x2b5e13982e295a7 0x17fa566c5691599 0xc3c5684ad984ae)))) (q (q (q (w 0x36006810a95a3 0x2b6e03680fd02d1 0x73a56ec65d0e49 0xe0c2a44adf84ea) (w 0x247e21a891e95c3 0xcea571c03d0699 0x96456c4ae5861e 0x2b9e21a891095b3)) (q (w 0x2ba621a812908bd 0x1812571c1e315c5 0xf7426a4aeb8bde 0x641a74aed88ba) (w 0xf2c1e7889695df 0x2bc64468166879f 0xa5e148829712dd 0x6400980170df5))) (q (q (w 0x45c4c74af390ae 0x2bde35c833a95eb 0x2be61df86b30675 0xcfa57dc5e502d1) (w 0x19140574ab19562 0x230e45488c295fb 0x2b4a57fc8d50c0d 0xe0c1d74ad3886a)) (q (w 0x208456d8a469603 0xc745104b0394c6 0x28cc19d4a218966 0x2c1645582e29467) (w 0x137627384dd0d8d 0x26e643f80191371 0x143a583c3f50845 0x103428a4b098956))))) (q (q (q (q (w 0x5a44468512881b 0xdf41c28aee9617 0x2c36407851495df 0x2c3e35788a905bd) (w 0x237a588c117069d 0x257c1a048df886a 0x280a4afc31b0afa 0x2c4e2a785490512)) (q (w 0x109a535c3bf14d5 0xe9a58ac3af129e 0x262a58bc3af0066 0x45c22e498b9186) (w 0x2c6e18485fe9633 0x2c7628788ff0895 0xea2145c28b0b3d 0x25e419f4b1f80aa))) (q (q (w 0x12342bb49798bce 0x2c8e21e83509643 0x23d628788f50c05 0xcfa592c3f90b41) (w 0x3e445a4b278526 0xe761ce81669653 0x73a595cad51019 0x83416e41cf827a)) (q (w 0x2cbe49a850e965b 0x11da598c4e90a25 0x1c742eb4b338a0a 0x2b5459bc8fd166b) (w 0x15240f9854a9673 0x2cee2e4860103e7 0xd3a59ec3170bf5 0x132426180d70026)))) (q (q (q (w 0x2cfe030845908ba 0x1841fd84750721 0x2d0606f819688eb 0x134a5a1c40f0a19) (w 0x14a2269c4d7077a 0x1b2439e44d7882a 0xccc1268334968b 0xcd630d89708667)) (q (w 0x25c6046811f0301 0x10925a3c961089d 0x15e429d4b49810a 0x2a7e02b8a9e9697) (w 0x11aa5a6c8b30a21 0x1cf2479c50f11e6 0x279a5a7c5e713ca 0x2140c04b518b56))) (q (q (w 0x1b025aac11916a7 0x2041a84b5780b2 0x11ec1fd839296b3 0x173421e847d16b7) (w 0x2d7e2c4860896bb 0x224a5b0c15302fd 0x1540c04b63829a 0x16ac4794b6582f6)) (q (w 0x2a9c29b4b6793ce 0x2dae20283aa96d3 0x14da50bca170bfd 0x4643604b6d8b6e) (w 0x1442a54b6f821a 0x14c429a4b718a92 0x2dd6298853296e7 0x11825bbc43508f9))))))))) (q (q (q (q (q (q (q (q (w 0x45c3604b7986c2 0x27ec2874b7b8256 0x172c2988b7093f7 0x2df621a845896e3) (w 0x23ca5bfc8a708d9 0x128426d8b818862 0xc6c56c83409707 0x179c474860495b3)) (q (w 0x105458f847e970b 0x130c22b84c9002e 0x121c2254b87870a 0x77c16e4487890a) (w 0x5142364b8983ba 0x25bc33081869717 0x2d414c81c90cc3 0x7540b38751067e))) (q (q (w 0x175a14cc78b0f56 0x2e3e5c58b8d929a 0x259a5c8c349068e 0x2e4e1a2834901fe) (w 0x1c6a5cacb370891 0x2e662eb8b979152 0x2e761568b9b85be 0xe4c5cfc5310b8d)) (q (w 0x1f625d0c5cd08ee 0x2e961768ba38ab2 0xab41614ba782aa 0x11ec06f8ba69753) (w 0x173423b83831032 0x11ea5d3c495092e 0x173424b849502aa 0xf0c5d38ba09757)))) (q (q (q (w 0x1c5c24a84970932 0x37c23d4ba1857e 0x2e9e2e68495092e 0x2eb622c803b08b5) (w 0x1fc41758ba71755 0x1f6c0b14ba19742 0x2e9e07c84ad0fb7 0x22bc2758ac30e89)) (q (w 0x2ebe06f81549757 0x2b525d0cba1157d 0x23fe2558a2711fe 0x209c5d8c4ab15a9) (w 0x2e2c36f88fd1767 0x2ed640883470692 0xb6416982b915c5 0x2ee635288cc976f))) (q (q (w 0xd1c1a48a311715 0x59c03a87d89777 0xdac1a14bbd85d2 0x59c03a87d90ea6) (w 0x1b9c32e8bbd121e 0x20241a383491716 0x1fc4487845f028a 0x125c5da880d1776)) (q (w 0x209a5dac811091e 0x1d0c19a882b1506 0xd1c1a48b8b140e 0x1b9c32e8145177a) (w 0x20541a383491716 0x2eec46587f09777 0x2e2c37386a5176a 0x5141a483471012))))) (q (q (q (q (w 0x2dfc3574bb59022 0x2eee35c833e96ff 0xa8c5c58bbf8dce 0x11c25e0c349068e) (w 0x186c41584f7118a 0x2f043a884210a46 0x123c24a8349068e 0x3e44604bc1828a)) (q (w 0x3e425684509183 0x2f1606c83429787 0x123c24b8bad08b6 0x2f2627188c4978f) (w 0x23f45e38bb31019 0x2f0440a8b8b0dbe 0x20441a48347176a 0x1b4c45388d89767))) (q (q (w 0x2ed61a483471762 0x2d1c04d4bc1904e 0xd2441387850972 0x20343f8878b068a) (w 0x3ac08f8119178e 0x2d1e5d08bb30eda 0x28fe19c8a3f0c09 0x1c44358873d0e5a)) (q (w 0xd2415683170d92 0x6025e5c5e70696 0x2d264b885251692 0x74c46bc8d70f15) (w 0x2f2c3f882eb1692 0x2d2630d882b104e 0x1b9c338814d0395 0x2d245e08814979b)))) (q (q (q (w 0xef41e18b470bb6 0x2034408848f092a 0x2e845d9876d178e 0x20345e08810968f) (w 0x209a5a4cba1178e 0x186c4bb882b11ae 0x12645a385db0686 0x20545e3880d1022)) (q (w 0x12542478ba11692 0x2a0c27b8ab691af 0x2ade1a48347029a 0x2d1e1a483471715) (w 0x2b0e2388ac30dcd 0xd241a3814d09ee 0x12e456a4b498306 0x17245a4882a95ab))) (q (q (w 0x235e5d0881111ae 0x116c5a4c1211789 0x2ece08f83429743 0x23ca5e0cb371761) (w 0x2f1e0a68bc589ca 0x1c445e7c71b0bad 0x1c6c45388da97a3 0xec09648db8bae)) (q (w 0x125c22d845901b2 0xd8c2304bd3891e 0x15844044bd5824e 0x2a64159832297af) (w 0x7040e8876d1726 0xa8c1848751013e 0xcfc19d8257052a 0x3ac3c5818b0686)))))) (q (q (q (q (q (w 0x23f4595844d095a 0x1c9438e86b90d4a 0x1eac1a4880d0bae 0x2f662478345103a) (w 0x2d241a1812717a5 0x2f6422d80d9121e 0x17c25e9c48f092e 0x47c3b645f18486)) (q (w 0x1fc40e482d7027a 0x191418a81fb015e 0x63c315878b0686 0xecc17b8303031a) (w 0x60c004881d0f56 0x36407288ba831f 0x66418a81910fe2 0xbde184833a8323))) (q (q (w 0xc0e1a4834711b1 0x1e2a45dc42117ad 0x22ec29281d50322 0xa8c3ec818f0ea2) (w 0xcec12b829f052a 0x1ae433882f71572 0x123c24a85d70e4a 0x2e820c7cbd3102a)) (q (w 0x20420c8c48f092e 0x25b639882df12da 0x63e46b818f1045 0xb9c3ec82971571) (w 0x113408385950ca2 0xab43f888eb101a 0x25b41a182ab0566 0x1a9447e818b03a6)))) (q (q (q (w 0x1f1c392871d0f16 0x1eac1a4815d0bae 0xd140058005103a 0x162478495092e) (w 0xc6c31580b515f9 0x2b9456b81670392 0x1a9432e86710676 0x175c55c87250d72)) (q (w 0x2440e87ab0766 0x143b680b5827a 0x235c411818f0306 0x20442e8861c800b) (w 0x1e2c0e985270606 0x1c6c47e88a715aa 0x123c24a85d70e3a 0x12e437a45959046))) (q (q (w 0x1e2c56ac31d12db 0x16544064afd83a6 0x60c05a45958322 0x16545e9c76d016b) (w 0x235c411818f000a 0x1c6c4538302800b 0x2f6640885958bae 0x203405a81910ed9)) (q (w 0x63c00288151782 0x1d42002c8d71046 0x2e34236418f8126 0x235e0ff82d68323) (w 0x173c2cb837f0a91 0xb9c0fc82d897b7 0xc0c2728bcc97bb 0x1e2a5efc183179b))))) (q (q (q (q (w 0x32c31581ab061a 0x2bc0488645018e 0x144c20280b70ea2 0xecc2eb8723120a) (w 0xa3c004881d0f56 0x9d4054833b04ae 0xcfc0c18671039a 0x89416e40a98d72)) (q (w 0x2bc322862b0566 0x9d405487d9053a 0xcec19f81cd04ae 0xecc35c86a50ce2) (w 0x60c004881d0f56 0x2de39285d68153 0xdac55440cb8152 0x37c18b83430fe2))) (q (q (w 0xcec21a88d1104e 0x1f620d5c7250d72 0x17c2112c29f17ba 0x27dc18586c904e6) (w 0x3ac11287f1055a 0x6ac4068bc1089a 0x23f419d830904ae 0x1c9438e86b90d4a)) (q (w 0x13ac41585d71572 0x1eac1a480cb09b2 0xed41a58345103a 0xbec56740cb902a) (w 0x20420d5c34b0692 0x32e40a8bdf0196 0x2062112c4351741 0x9d640485d30ab6)))) (q (q (q (w 0x4c17dc0a3117d 0x156e40f83430326 0x259a2f8c1d30325 0x105429248bf81d6) (w 0x4642ad496789fe 0x156e4b383430326 0x2b3e29885d315c1 0x2ac42ae85871032)) (q (w 0x1f643a884d9053a 0x20ac04b80930a4a 0x6455a81790836 0x156c06c80e701be) (w 0x156e5eb881f12ce 0x2ad44158afd104d 0x156c2f880e701be 0x2b0a112c225101a))) (q (q (w 0x11b22adc349068e 0x1f622aec349068e 0xc0c40849678ace 0x14065822515c3) (w 0x4c1a14225971a 0x2a441614ba18032 0xab408183151523 0x2ce25f0c3450692)) (q (w 0x2f8e4068b39893a 0x6025f2c3650751 0xc40fd81ff05e2 0x11742c285c10a72) (w 0x17c40ca836b0492 0x2f5a0cac0050686 0x39c5f3c45d06c2 0x203426484cb032a))))))) (q (q (q (q (q (q (w 0x32c11285d51672 0x47c5f087f08197 0x2d241a1878b101a 0x127406580d9035e) (w 0x40c16140cb844a 0x6be39185d6832b 0x2c4a112c5d308f9 0x9ac1004b398a62)) (q (w 0x2fa62b187d897c3 0x5f2393c3610e4d 0x174c4884beb812e 0x2ece06c8bb29223) (w 0xd0a33ac67503e1 0x2f4a5f6c0d9024e 0x26d2065c8270196 0xd8429d4bef8a62))) (q (q (w 0x1c943528a9897e3 0xc8a5f9c2ad0bae 0x2fde0d58bf584ae 0x1cc246bc12511ad) (w 0x17242ed4bf98d4a 0xa3c11d87d897f7 0x27dc19f82030446 0x1a9432e816900ca)) (q (w 0x255c36d81eb0d72 0xd141a480ff089a 0x255e2fb88108447 0x2ff623d83fb08f9) (w 0x143a5ffc5cd08f5 0xb4a600c13d158a 0x199c0d24c0385d6 0xab454c46678586)))) (q (q (q (w 0x28c65188470980b 0xd141a481031521 0xc8407b86669523 0xf7422e4667855a) (w 0x10d45768948980f 0x301e603845a9813 0x1f6411f828f0681 0x59c0328bbd00ea)) (q (w 0x2bb6576845a9817 0xd441b181ff007d 0x302c4048aed01ce 0x19435c87ad0406) (w 0x2740a2865d02ce 0x2e2c373866b034e 0x302440883470692 0x60c33387f1121e))) (q (q (w 0x1e2c40a88270966 0x2744ec8a7e813b 0x2e2c36f88b1028a 0x302440883470692) (w 0x12cc33387f1121e 0x60c413878b102a 0x2763c58827063a 0x2d2457680e70325)) (q (w 0x204204ec09d0eda 0x2fb44cd843517be 0xa3c11d41a78686 0xd04101866783d6) (w 0xab418b8a810582 0x1f645de87f113b3 0x18ec35c80750bc2 0x1b9c32e816700ca))))) (q (q (q (q (w 0x5141a383491716 0x208c0d3809c9503 0x69e40a80050196 0x19431d86b913b1) (w 0x2e2c373865d02ce 0x27660a283470692 0x20ac408850717fd 0xc5c37a8b49979a)) (q (w 0x116c24e80df0306 0x2eac5a44bcd81ce 0x1fc4601876d027a 0x301c0d88019179a) (w 0x39c06f80e508b6 0x207c04e8bed034e 0x32c41180050306 0x234204ec815104e))) (q (q (w 0x274c36940e58a0e 0x396072882b1762 0x60c4b28bab1055 0x20aa0d3c133104e) (w 0x2d2645281b1915e 0x65c18283010c31 0x32c41185cd000a 0x11d41fe81b101be)) (q (w 0x2ec436988d51692 0x203440a80e5034e 0xcea072c827013a 0xab418b81a7961e) (w 0xbfc60187f10363 0x5540c981970232 0x208c41380050266 0x10f41a885c50196)))) (q (q (q (w 0x202223ac7ad01ca 0xe241be88190aae 0x1e2a5a4c50708f2 0x1fc4184831d11ae) (w 0x1c4439a82ad0bfa 0x179c5d886d312c2 0xd4423a8b491056 0x1eb407285c5087a)) (q (w 0x2054255834b0692 0x2044413809d101a 0x11dc58b8b2281cb 0x101420788090706) (w 0xc0430c859f0a2a 0x17343d6824d060a 0x2d0407388d088eb 0x22bc4158475032e))) (q (q (w 0x1b4c46a88110956 0x20545d888fd0de2 0x2c2223ac80d104e 0x20545d888fd0de2) (w 0x203423a84d9104e 0x167e14e833e88eb 0x1fc4457c20913ed 0x235e17682eb0fb2)) (q (w 0x208c00280e508e9 0x1f62002c09d0196 0x2ed400240e585da 0x209c40a809d101a) (w 0xc141808616800b 0xc065e587f0813b 0x294c3ec430585d6 0x155c2ac81d31012)))))) (q (q (q (q (q (w 0x297440c82ff065a 0x2ecc2dd85cb1806 0xc145e587f114c2 0x186c2ed4305904e) (w 0x20ac529c5c908eb 0x28c2182c30514bb 0xd1c2808811029a 0x2242518c4d90692)) (q (w 0x28c441585e7168a 0xab41a5834909b2 0x2d0652d88189463 0x32c41183050009) (w 0x156e27b855a860b 0x20425a2c14508e1 0x17842e68b49968e 0x2ece14f8bba9757))) (q (q (w 0x2d161a483471689 0xab436686a51809 0x2ed62f3834b0692 0xd2c1a482ad0b65) (w 0x2ecc3ec45b38bce 0x16cc3f886e705d2 0x22e440c45b3940e 0x179c2d985e10b96)) (q (w 0x11822d9ca070e86 0xe0c5a447438992 0x20242e585311626 0x1f642ac85651032) (w 0x1db441385b305d2 0x2eac0658823060a 0xc143b688270b66 0x2062182c0cb1046)))) (q (q (q (w 0x16ce3ec85591432 0x297441383050601 0x160658823000a 0x32e23b806108f5) (w 0x11e2180c11d0325 0x88c3b643058716 0x88e2e685e105da 0x32a1c5c8e50fe1)) (q (w 0x228a52ec5cd086a 0x113436d863b062e 0x2d261a2834901fe 0x1fc45d5c2e91745) (w 0x19be33786a29777 0x2f3609e8a990396 0xe141b080830759 0x155c1118809101a))) (q (q (w 0x1fc42e685e105de 0x2eac2f0422382ba 0x1782111c2230b9a 0x88c5d2c76d174a) (w 0x1682111c5cd000a 0x153c2a482190802 0xfdc21d801697bf 0xebc4a7847d08f2)) (q (w 0x2fb602b805f0b9a 0x17c5568bdf08f1 0x30262e6838f0a9e 0x11e45ef86110bb5) (w 0x14c42a7854900be 0x141118819071e 0x166419842238b9a 0x65c24c86150c2e))))) (q (q (q (q (w 0x172c0028015013a 0x534561409d8c36 0x60c1a4834709b2 0x88c408809d1587) (w 0xd845d8880c813b 0x1b7c1c383ad11fa 0xd1c5408b8b1012 0x172c2988a9f0692)) (q (w 0x30362c182009817 0xd9c2998c0f8a6e 0x171c24b8441002e 0x1db41768a610e2e) (w 0x2dc42cb860b1816 0x5440f85e10a62 0x88c4088005001e 0x209c04e88150b96))) (q (q (w 0x15943ec409d9432 0x304659283ae9817 0x23ec54f85490432 0x304e2e583870a62) (w 0x202452d82e91815 0x209c5e587f11826 0x276002809d1056 0xd141a480ff0899)) (q (w 0x30562ab88189817 0xa2e30a828b0c2d 0x156c41546158b92 0x105400b84990c2a) (w 0x207c56185230836 0x305440488150306 0x20aa24cc811029a 0x1054294874b156e)))) (q (q (q (w 0x13340d68827002e 0x207c24c848f0326 0x30544048815002a 0x2adc41341ad9022) (w 0x6b424cc61b1056 0x88c00288151022 0x2fec41541ad813a 0x2b0e1b085328ab7)) (q (w 0x27663f889d90ed9 0x2d7a60ac4e31121 0xba44ec4c1789c6 0x209c4ecc5e1144a) (w 0x272460b4c198b92 0xd1c60c882b13de 0x3ac16149c98692 0x6b44e48ba293df))) (q (q (w 0x88c408809d1032 0x2742ca8822813b 0x2594275882a835b 0x1274247850f002e) (w 0x10d440f8c0708b6 0xcec13c8bf48447 0x2a640e482b3067e 0x1ae440e87ab14de)) (q (w 0x2fda2cac6710d4a 0x1eac19f833b15ae 0x272635286b9103a 0x2f045d38c0b0b29) (w 0x23f44828223101a 0xd142eb871d0e46 0x6b440880050306 0x208c32e816301d6)))))))) (q (q (q (q (q (q (q (w 0x208c5eb876d013a 0x27441180b7013a 0x175c4e9871a816f 0x16562d68b9a8447) (w 0x2da5cdc9111031 0x5e205bc76d027a 0x2e9e1a28349117e 0x2f420c9c4950325)) (q (w 0x2f461a58349055a 0x2a25fac3210585 0x20241c2847909b2 0x54c2eb87250ac2) (w 0x140d68811016e 0x208a054c09d1046 0xe1c1d640b797b2 0x14c410b8aa4835b))) (q (q (w 0x16fc0654aa5870e 0xe1413a4bf78b6a 0x9d60a980cb1556 0x2da555c0eb131d) (w 0x125424b882304ea 0x2de411882717a6 0x28c40c9811b0fe1 0x54c1c2817908f2)) (q (w 0x20320c9c081002a 0xd1407589690602 0x542f881931022 0xce213ac0b50eda) (w 0x254435782c10cce 0x2334178869d1152 0xc0615f82ad062e 0x1fc45e9c2e717d1)))) (q (q (q (w 0x6040bc805f0602 0x2040c9881104ea 0x209c05a876d0be2 0x205405b80151046) (w 0x64e002809d0152 0x20442eb894d0ab9 0x2ea213ac13302a6 0x48c08e87f10f0a)) (q (w 0x5e45d380eb101a 0xc062eb87250c76 0x9d4180807f12cd 0x2d43b680150be2) (w 0x209c05b81931012 0x2054002809d1046 0xab45fa40058152 0x2a620d8524813b))) (q (q (w 0x2d620d835f0751 0x6ba05bc5891709 0x6ea0c9c1670cb6 0x2fe439241af85ee) (w 0x3ac4b442758bae 0x179c474860685ef 0x2c9c0d582988603 0x7543a8813d0676)) (q (w 0x23f422680f90f16 0x1c7435c865d0ce2 0x2c40e83490e4a 0x3a20d5c3b5068a) (w 0x54408782b9087a 0x11fc48b801681d3 0x157621c845a8533 0xd022f8c0171741))))) (q (q (q (q (w 0x207c2f849178f66 0xc160a983048be3 0x54c1c280b50531 0x207c5ec80b58102) (w 0x253613785848533 0x10541d849678a76 0x7fc4b3803e9743 0x140748343023e)) (q (w 0x7e45f440e98532 0xe54298853712cf 0xa645d083ad01d2 0x3a420d83b081d3) (w 0x259c5e982d481d3 0xd941a1810f0572 0x263a074c29901d2 0x25c5f442998872))) (q (q (w 0x6bc3c540e981d2 0x1ae447e844d01f2 0x175c392871d0356 0x2f8c00283450692) (w 0x14c429b41ab8886 0x3a40d5876c835f 0x6ae1a28349117e 0x259e21a8b8708b1)) (q (w 0x243c4b38b8f1021 0x259e1a4881f068e 0x263c26485c113bd 0x20341b0896708c2) (w 0x207c074876d0356 0xd2445f40e997ae 0xce20d5c80d068a 0x259e3a888bf8546)))) (q (q (q (w 0x2e1e27d84ff0be1 0x149426c84691022 0xd241a389671176 0x22ec05089669177) (w 0x74c0dc81bb0612 0x113424e81030f16 0x1ae447e88a71656 0x1c9438e871b0eda)) (q (w 0xd141a485d71726 0x6ac40687f1000a 0xf8445d41ab81d2 0x11840dd81b90612) (w 0x1ae42658005023a 0x175c38d88a70e4a 0x2a643b641ab8356 0x1c9435282ad0356))) (q (q (w 0x6ae07487f10bae 0x7543a882a31571 0x17cc24d41ab8356 0x1ae43e448bb89fa) (w 0x6ac3c585d70e4a 0x2a42074c0e90fe2 0x209c3c581ab8642 0x2f924b3c49d099a)) (q (w 0x25c1d74a91811a 0x1fc41ae8aa8971f 0x2bf45e58811101a 0x186c4158827156e) (w 0xe5257ec5230a4a 0xec41d385cd0102 0x2e861758a5b14c2 0x2e843f882ad12cd)))))) (q (q (q (q (q (w 0x2bf426483dd101a 0x173453049678772 0x2adc3f8881115fb 0x186c41588271796) (w 0x155c5a04ba78a46 0xab40d54b4185d6 0x209c3c58b410fe2 0x127426484cd101a)) (q (w 0x6ae4b38809174e 0x155c404835f1741 0xbac1dc8a5b1032 0x20ac5e5882692cf) (w 0x28c44134b418c36 0x6ae0d589670fe2 0x208c5a08bb50ab5 0x6ac3b6882701d2))) (q (q (w 0x2caa2adc0e91046 0x1f624b3c49d0992 0x7543a8891900e2 0xd1c460889d0f16) (w 0x2ef42ef48c1828a 0x301c1ae85b91012 0x20340b180eb08c2 0x23f44b3852b1182)) (q (w 0x51437386df0cba 0x255c0d5876d168a 0x9e433048c189b2 0x73c0e5831d0636) (w 0x4f419d8ae514de 0x1d1435c86a50ce2 0x186c41588271122 0x20743d584d91182)))) (q (q (q (w 0x6ac3b683b50016 0x75405081bc8cc3 0xa8c3c58751099a 0xcec19f8309063a) (w 0x58a460c827000a 0x61c18e86f50336 0x191432f80af0392 0x1eac1d9862b0486)) (q (w 0xed40058009103a 0x2be18d8a3c8017 0x2c33d8a4f0421 0xacc13d80af0d32) (w 0x2a6453788b90c0a 0x22a446a88b1077e 0x1abc35886b30cda 0x20743d5813d1182))) (q (q (w 0x20ac41385e70012 0x1db407488230c36 0x2607488230356 0xba43ec831d1321) (w 0x229c5a388111272 0x113c36d86d30d72 0x2034413878b01f2 0x148c24e84c9099a)) (q (w 0x156c3f886610012 0xd141a481ab0eda 0x232a004c0e91046 0x1db43f8800b828a) (w 0x8243ec82ed05d2 0x204440c85890a86 0x17242e685cb1056 0x208a0d5c34b068e))))) (q (q (q (q (w 0x6aa1d9c0e91432 0x1b3436486a50dfe 0xab41a583490bce 0xbb45a3876c876b) (w 0x1a8c2ac8a070fb2 0x173440885e30356 0x208c1d988190bb6 0x51416f455b81d2)) (q (w 0x1a945d182ed0eda 0x178c156855b0e0a 0x208c2ed85cd1022 0x2eec1d9881901d2) (w 0x206407488230bc6 0x2adc40843b38766 0x9b42c2455b970e 0x16ec29a82d10c8b))) (q (q (w 0xba40fc85e10b6e 0xeca32fc5590fb2 0x126607488230932 0xdb4330c01102a9) (w 0x207c4ef87ad0e32 0x17c421d847b0706 0x14c46048b130712 0x172c53085e105d2)) (q (w 0x2d043f8865f1032 0x209c2ad84991022 0x208c1d9861b1056 0xcba37fc00901d2) (w 0x1314406878b063a 0x10ec37f849b0986 0x302458983890be2 0x1db429884991022)))) (q (q (q (w 0x172c2f08a6105d2 0x1fc42ad865f1032 0x186c5a0882b104e 0x141a480090766) (w 0x32a004c0e91046 0x1594404432f8876 0x304c1d18b128767 0x186c2ac881913be)) (q (w 0x208c40f83b30bb6 0x126610f800901d2 0xece2f884150765 0x170424d851d0bb5) (w 0xecc00284990b7a 0x1607488230012 0x208c2e585591031 0x2e7a002c00501d2))) (q (q (w 0xaac40c83b38b96 0x1a9417182df0412 0x124c0a684710dce 0xfdc40885f10922) (w 0xd1c00284d9170e 0x2407488230692 0x176c5a0838a800b 0x143ec80e91046)) (q (w 0x1fc41da88268717 0x143ec89190bc6 0x208c1c585c91056 0x197c3f8400581d2) (w 0x172c40c80051682 0x1607488230716 0x20242ab8b751031 0x1420d83d707b6))))))) (q (q (q (q (q (q (w 0x6ac2f140058012 0x1b9c37186a50e06 0x1db2004c5db168e 0x255c2d9800911de) (w 0x3a638585a88013 0x2400286010c3d 0x37454f83428357 0x2de422c83b10072)) (q (w 0x2dd44ef83e307b6 0x2ec44068361136a 0x20542988827103e 0x6ac41585c9000a) (w 0xed618b82c08717 0xe2e36f88fd0715 0x2a043b6856501c9 0x1784413838b1012))) (q (q (w 0x3960d5882b0b92 0x11a21c5c3e308c1 0x3961a4834701ca 0x209c2e489d91745) (w 0x39440c81ab1056 0x396002881509ca 0x25245d680d70685 0x136424e847b0196)) (q (w 0x10d42e68513144e 0xb0402886668357 0xab418b84770682 0xba45b887f10c22) (w 0x155c03287d91032 0x18ec4e083a10aca 0x6ac37c86f30d72 0x23fc4068435157e)))) (q (q (q (w 0x187c2e68345068e 0x39440888090012 0x2042028c005102a 0x2a1a0d5c0e5157e) (w 0x235c5cd43a1862e 0x11a621a898f02da 0x20342558a110d0d 0xa7c1d088a908d2)) (q (w 0x20541a287d905de 0xafc00280e51022 0x1cba1d0c051062e 0x263c22c80eb093a) (w 0x2d24406843506c2 0xc5c1d08a250eda 0x20442e68005102a 0x17c21d0c05101ca))) (q (q (w 0x14ec06583e30a0a 0x263c22c82cf121e 0x11a621a836112ca 0x203425589591761) (w 0x1fc2234c5cd08d2 0x187c40a84690742 0x14407288110356 0x6aa004c009000a)) (q (w 0x25446440519756 0x2d24177880d0743 0x104c3a8840502ba 0x2420788090356) (w 0x1443f88005102a 0x173440c8ba51032 0x2ce2028c0e51022 0xe0c1d7809500fa))))) (q (q (q (q (w 0x103c3a8880900a2 0x205400484050826 0x39440885cd000a 0x23ec5f68b128013) (w 0x39621e891080a3 0x1461c185cd00a1 0xba455f41ab8a62 0x26004882688d3)) (q (w 0x1452248c5b9131d 0x3ac24e81691332 0x241424cc98f08b2 0x1c8c1b084350cba) (w 0x175c40688110e4a 0x15844048bc11722 0x244118005102a 0x2f0c09e89c88ab7))) (q (q (w 0x156c1a2880d1726 0x175c38e88fd0e4a 0x244118005102a 0xd8421a84988ab7) (w 0x1c8c32e89050ab6 0x2e442eb88110e4a 0x1440a85611012 0x263a24cc0091046)) (q (w 0x5441a1455b886a 0x4844cd45b382a6 0x10d42e8847b0b66 0x12643b684d915c2) (w 0x20ac2eb871b114e 0x244118bd10bce 0x104c0c783b08b67 0xd842d9850d080a)))) (q (q (q (w 0x1440a85611012 0x241424e84990eda 0x208c41385d70e46 0x2f9c411418f8012) (w 0x1db421a81230012 0x1c6c4538ae10932 0x1fc400488230bae 0x1394287418f831e)) (q (w 0x16ce1c984768933 0x12740c78b951019 0x2441183450692 0x16f610b823c831f) (w 0x17c600485611045 0x63c32fc43513e5 0x20544138bc1101a 0x20240048823000a))) (q (q (w 0x244118bd90be2 0x260918948800b 0x14ca0c7c43b08f5 0x17c62e0853717c2) (w 0x5fa333c1110531 0x48c16a46878102 0x7e408782d48dc7 0x1c1613482008dff)) (q (w 0x22da38cc3170675 0x231c170472f81fe 0x4c00c86d08ea3 0x2c8a3b6c849002e) (w 0x174c23c847b071e 0x133405081b88f17 0x1eb614185a08f57 0x15220c8c42b0321)))))) (q (q (q (w 0x12141db48098b9e 0x174c573481587aa 0x230601e8200903b 0x18c246bc5e711e9) (w 0x284247ac0f3020a 0x6438448ff8956 0x243e3be8013002e 0x246620a841b002d)) (q (w 0x5144abc8c705bd 0x20524acc8a71152 0xb0c2fd80290c62 0xb0a40ac2c10bfa) (w 0x10ec59942b18562 0xc844c149678ba2 0x2e3423549838bce 0x24524ccc42b027e))) (w 0x93419449158992 0x13c23649c1848a 0x1c6c35288a705c2 0x4e4c14f0e4a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,990910129817165977),(5,170430141210649),(6,1703885830509216145507382959587332),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(40,75264266387692935362191528),(45,6494006103054195196039),(77,15790975927630359339028),(78,1387177408263856148),(82,108313439240333),(84,8302034753246612496544),(87,208915598884909),(88,38884340957047103400135936313234882695),(90,8634089654623218638983),(91,69827377963111),(101,1108007568553951367),(114,1040449724912681107),(116,1914090322020401200),(122,1261023840260128773),(154,153933305774099),(171,14362542231),(172,3449191),(173,14362534021),(199,1108007568822427798),(200,544983389372465174),(201,66522131382280),(202,11363577188362316300317),(211,4026941462),(212,85838345315539249942134796),(213,9187532518028184461480),(214,1040442027995627655),(215,15503753380),(216,8389042198),(217,176473294159880),(231,157236471209998),(248,1315075283132653572),(249,9187586565073077551230),(256,810742502202318980),(264,10847144907794660253702),(269,563017029335293981),(270,126455515504774),(273,69827377963105),(274,1040449725517054102),(276,123158724870185),(278,176478126571600),(289,14794766160564486242338),(314,8120885298),(315,1720444882952527919),(318,15680227885003563122702),(323,270242367599198216),(325,77380661420849021262217422),(331,14905446625006944854050),(332,117111478452371),(336,684626311486185496),(344,419245489656327939787882393938688118669316),(350,102266662445202),(379,671102870770851908),(381,544759511306622050728527675525),(382,15385134029617613914138),(384,69827377963102),(385,22951944259),(386,999917328669024391),(401,2515281252579394438835855339831324),(405,12685050012),(407,1108007568822427783),(409,2080959),(410,140204444491960),(414,572013783833608233),(417,80273342496835),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(429,1459208065542299652),(438,954875284611965060),(445,12027736546106405347334),(453,1067470223434088596),(456,963883583378350214),(457,1035941177416278150),(458,1035945575865442438),(462,10330541512984105263126),(464,959381083329470609),(473,1126036811544150194),(474,1387177408264028196),(475,15053020595190753755202),(477,923326993851793540),(479,3449113),(480,932334193106534532),(482,986377388634980484),(483,119860593524899),(487,114860497212360430753292365),(489,14020088513049064480837),(505,153933305675783),(518,1585320401323008017),(544,981902380739747986),(564,136903627546793),(570,140204444664033),(572,122060220711062),(575,1013428127551529110),(579,1531276106215890964),(584,135803981865108),(588,193520556802135),(617,123160135106716),(619,9445746397715132653728),(622,119688342092277903713206338),(663,224307217981506),(674,37783433282890147018801172),(685,118211795820692),(686,120960574455955),(699,139654822838458),(704,307042076882473917298936135724),(706,15906472108),(713,2576140873485644109582156943425570),(714,8255381526),(718,139654017630414),(719,21475172369),(720,139654017433774),(729,609136020754357694537387278470),(734,8523224517304988532871),(750,140754200355000),(754,2629913),(760,950367285595668612),(762,562996686222671901),(763,17181909207),(774,141304090321071),(778,77380661420850670529659086),(785,188188649182078803550041849860),(786,14351864145614343290884),(787,118211795779732),(788,26389956968468),(789,14499618255385133416482),(790,14942159955973048942596),(791,175930249445405),(792,15089733908562725355524),(793,7748447747163028619411),(794,15385147558008749203476),(795,828761849185075333),(796,1144031961552789599),(797,3547445),(798,3579091736498750930966),(799,47832782774292),(801,3252489),(802,15906472125),(803,3481873),(804,3547409),(806,3252501),(808,3318037),(811,2550341640),(813,3514649),(814,3547417),(815,120960709206217),(816,83573018247301),(817,3350811),(818,3416349),(819,117111478493331),(820,3514653),(821,3547421),(822,3383583),(823,2547999),(824,3547423),(826,1787953244006555652),(829,3252519),(831,12544348967910376710164),(832,1878069772278399068),(833,12544348967910376710169),(834,15237560077027937501210),(835,7416419867933875028103),(836,14352044320389790793794),(837,1445724208050700348),(838,15089914065743839068194),(839,14794766178158820032578),(841,270245118056202260),(842,4612100396326377136148),(844,14610298719827390726178),(845,120960574455941),(847,3449143),(850,3547447),(851,14942340130748496445506),(852,218259904028738),(853,210015244632161),(854,80273342496875),(860,3547457),(861,3252551),(862,391858252255797268),(863,3318085),(864,756685010740740136),(866,139649252048969),(867,14610298737421724516418),(868,1878068121400131634),(869,8633927506343123763357),(870,1945622115810689074),(871,900800198816596040),(872,954843394345042004),(874,1720444884832018526),(875,14647012050794166018052),(876,4612068869479718101021),(878,27649343529),(880,3449175),(881,7859141737249454194841),(882,124259109470341),(886,80273342496892),(890,69827377725500),(891,1143994578694602878),(893,963850593599782998),(894,1035908187637710950),(895,6789217068525546578067),(896,10469482549),(897,3481959),(898,810740302977540228),(899,20803928083),(900,684627416702812184),(901,3481969),(902,1008886589873487968),(904,1860053722890649650),(905,810728206269186100),(906,657604719426961424),(907,12081062043),(908,21475860533),(911,1697925787183448124),(912,135255904018630),(915,114855812081678866854158396),(916,47832312971293),(917,1117012568181407864),(919,1261055730124234777),(920,20804460594),(924,227057674731558),(925,25703104534),(929,1013427027905642644),(933,9408893443614701092999),(936,12618969113984703447062),(937,828761848581095571),(938,109960827248721),(947,7859069664260307075112),(950,981901280825409620),(951,1035926878865449012),(962,98966516506685),(965,8523395679379461947524),(966,7859263343234412232836),(981,68009641239055374371422353),(982,139654017433777),(983,572008835561725974),(985,2629753),(993,991292),(995,8389599261),(996,21475270685),(1002,2150145892881844370974053398265860),(1005,3394583752915957235732),(1017,15384967400829514850324),(1028,1148548762367180998),(1029,210015244525659),(1031,15053020599039849799746),(1033,193520556793941),(1034,284377893859581741964303672503540174658025827975970822),(1035,20803952659),(1037,1585336894333083733),(1038,1040449725718405270),(1040,153937332346899),(1042,1116972980930379896),(1044,20804427798),(1046,50583239335956),(1091,12618036868861838114889),(1092,12618036870511105556559),(1093,563000536660877337),(1094,2892057),(1095,13422788649),(1096,210015244755038),(1097,1540282755446382614),(1098,6383316631413488566420),(1099,114860497212369227316109380),(1100,14094852773211955453974),(1101,3221536790),(1102,3468379737509561810952),(1103,1540284404713701401),(1104,11363577188362316300313),(1105,1387155418501259289),(1106,1148536116574019782),(1107,3383639),(1108,3383607),(1109,2547993),(1110,5704687641),(1111,170431214952489),(1112,3416445),(1113,3121505),(1114,12544348966810663755796),(1115,153937466564628),(1116,210015244730471),(1117,9408852908469007302810),(1118,1153061708313116883),(1119,21475328017),(1120,887308094182588581),(1121,227057674731542),(1122,188574767759382),(1123,1540282755446104086),(1124,117111948648584),(1125,20804182038),(1126,20804460597),(1127,1531274456680013844),(1128,1148539965200285846),(1129,3579091736498281168918),(1130,3383679),(1131,4686036005155297280092),(1132,188022327492678),(1133,66526292648006),(1134,8523538517),(1135,968391031363379333),(1136,11363464594523139842073),(1137,1387154318519672857),(1138,136905707921577),(1139,3137913),(1140,3137657),(1141,990909030104211609),(1142,140754199945369),(1143,140754199847065),(1144,3121473),(1145,3579091739247999860758),(1146,123615801299355078483943430),(1147,833250051756556328),(1148,3121461),(1149,136904701427878),(1150,3416405),(1151,15385147560759206117436),(1152,3579091739247999860806),(1153,9076838540038265970854),(1154,3514721),(1155,2892097),(1156,176478126587984),(1157,2531388),(1158,1932097572764876880),(1159,981897982155882520),(1160,1040449725517078678),(1161,3449173),(1162,1013427028241260745),(1163,8120664112),(1164,8634089656273023344775),(1165,9408852905719019782279),(1166,3137857),(1167,990910129817165981),(1168,3355836454),(1169,6825997952935096811548),(1170,1112492474403037332),(1171,990909029768831124),(1172,1387155418031357977),(1173,136905774579798),(1174,6198795141428650868776),(1175,2547760),(1176,689132664926142516),(1177,9371635122109512581172),(1178,2891897),(1179,2150158270771006118241827568320546),(1180,140754200223928),(1181,846777897163399315),(1182,959370087072440467),(1183,7674552683927042113669),(1184,7933005284632488460420),(1185,3088693),(1186,2531449),(1187,66524010545172),(1188,120960709206164),(1189,1540278906014556182),(1190,15906472077),(1191,112713432350856),(1192,3416373),(1193,1265544484197122068),(1194,2793781),(1195,1540401503171960854),(1196,227055460081689),(1197,3137584),(1198,9076811512392852299974),(1199,68725651144749),(1200,3514709),(1201,1153058410314768553),(1202,1148536116574019785),(1203,140202431144134),(1204,544983389372448788),(1205,1720545490481061935),(1206,572025877857533981),(1207,14905446625006743552034),(1208,7416419879479216906373),(1209,1108009218089869510),(1210,1108003719121911955),(1211,9224371956933029240979),(1212,69827377815600),(1213,2547772),(1214,37783433305389451108917273),(1215,124257968496773),(1216,1391681012522254396),(1217,14020097521897922011165),(1218,815249949046530182),(1219,193520556761168),(1220,959379434061930644),(1221,69825296990230),(1222,32988906012708),(1223,117112082866324),(1224,21475328041),(1225,9371959420870940672028),(1226,139654017376430),(1227,114362699776009),(1228,544987237797503001),(1229,117112082432133),(1230,25568886822),(1231,4686035995257209241638),(1232,124258841370820),(1233,1017936675115483336),(1234,9187433413538822389784),(1235,120960574963917),(1236,3375164),(1237,4026941478),(1238,1387154318989631508),(1239,3121212),(1240,7416419867934143488133),(1241,9187532515277123428488),(1242,124259109773476),(1243,563017030878797865),(1244,1144034165945630846),(1245,66497856833789775383339156),(1246,109961363660824),(1247,11208204341),(1248,12685050031),(1249,15839543333),(1250,109962438311960),(1251,1261037034399662085),(1252,1697904893777821703),(1253,1724930340168548422),(1254,3137847),(1255,572024229193990182),(1256,170430141186086),(1257,227057674985569),(1258,193520556802125),(1259,12544222866021097381908),(1261,95668719894569),(1262,1531332181376016466),(1263,128658028724420),(1264,1067465274222256264),(1265,1711436584052219964),(1266,1878069772278267964),(1267,4612235510914550038588),(1268,4612235510914415722556),(1269,1053966571914494085),(1270,169328817643556),(1271,1387190602873348146),(1272,114859316620739711664037908),(1273,120960574963913),(1274,193522570109008),(1275,20804182054),(1276,129757540163753),(1277,572024229395677276),(1278,69827176439888),(1279,53332488560700),(1280,68725986893853),(1281,95668787273862),(1282,109413085282471),(1283,3514711),(1284,2810167),(1285,15168208933),(1286,262470492037476336092465086468),(1287,12544222866021097578525),(1288,15385147558010427047996),(1289,1711437685778513980),(1290,1108007568553975958),(1291,4612172460519632535612),(1292,17181909223),(1293,20737073190),(1294,53332622934076),(1295,1540282755446382662),(1296,68727664812061),(1297,32988906012692),(1298,136905707823257),(1299,193520556802121),(1300,188572754493532),(1301,1544788004811014224),(1302,1400671166997774358),(1303,2621481),(1305,68727664902204),(1306,563017030878797872),(1307,188569599918102),(1308,124258572869796),(1309,103915929829531),(1311,115466436739914813580197948),(1312,810733700538114069),(1313,3121493),(1314,68310359903299754909147156),(1315,14647012050793696116740),(1316,13154230309),(1317,941322149498200156),(1318,7416419872882147139732),(1320,8301994213702737592477),(1321,17114800353),(1322,70730683680981960566825122),(1323,563003285439946777),(1324,2531609),(1325,16711999672),(1326,1121518367436087431),(1327,11363577184513824161817),(1328,136905707921561),(1329,153934379556871),(1330,210015244501043),(1331,1720545490481430566),(1332,66497856775238581375606917),(1333,2302000),(1334,98967321387060),(1335,20804059161),(1336,20892398829576),(1337,2793753),(1338,833250051756728372),(1339,391858252255903769),(1340,139651399532585),(1341,2810165),(1342,1585320401457291293),(1343,3210102802481169088534),(1345,210015244755031),(1346,3394583760612538630164),(1348,9445746396066401747101),(1349,17249058913),(1350,136904701288617),(1351,139652339040351),(1352,936859236700463237),(1353,828750302635278469),(1354,1108012517093335079),(1355,1724930340168572950),(1356,20804157465),(1357,1035945576267300947),(1358,69827377684565),(1359,1108012517093875847),(1360,959382182505652377),(1361,1022420481855627428),(1362,1148544912062750855),(1363,1022418282630906004),(1364,968391031027835033),(1365,117112082866197),(1366,1148541614467629206),(1367,103915594285212),(1368,69826371108912),(1369,1040445876621869191),(1370,1148541614467727510),(1372,991280),(1373,109961632350269),(1374,69827377684528),(1375,16711868600),(1376,20804460582),(1377,129757540425929),(1378,194072325898262),(1379,1585335794821406800),(1380,25502244924),(1381,120960574963733),(1382,208915598762076),(1383,130857387614409),(1384,208915598639163),(1385,1040453574143418569),(1386,69827377668125),(1387,170427591024662),(1388,1711543788650594349),(1389,1261054627659587589),(1390,3088665),(1391,1288081173763186710),(1393,108312969494662),(1394,21475860539),(1396,8117535783463230546077),(1397,210015244632123),(1398,8265123246852728389780),(1399,579421832775745762476176982148),(1400,194065480204296),(1401,981902380337037398),(1402,959382182841196691),(1403,3547196),(1404,2302012),(1405,176473294143496),(1406,136903627546777),(1407,227057674960990),(1408,1040449725382860936),(1409,119996218156275477900443673),(1410,18857902102),(1411,1008921229187940551),(1412,1585335794821480533),(1413,3579091732646768836616),(1414,123323420585954960334340162),(1415,21542354966),(1416,64382642513860942950875268),(1417,9076838540037124849798),(1418,8265069197059324772488),(1419,114362699792517),(1420,959382182505652371),(1421,1711471770639106140),(1422,3579091739247865643028),(1423,7674750867053080666247),(1424,139654822863034),(1426,139654017458350),(1427,21475221521),(1428,12544348966810663755801),(1430,170431214927919),(1431,66526963810396),(1432,193520556703823),(1434,3407993),(1435,2793593),(1437,1148554810150936802),(1438,1711436586065690677),(1439,4746640984655217755168260771561623),(1441,1585320401457348681),(1445,13154680941),(1446,1715924790651093072),(1447,1724948484660625468),(1448,4612122919274464043068),(1449,6789122479188067098757),(1450,6789122481387425898629),(1451,7342560826347343609896),(1452,63778253305456582278062212),(1453,609136020496080754009288392838),(1454,75264118741668453634171014),(1455,210015244574814),(1456,7932928701997742358663),(1457,188022797295701),(1458,828750302635262087),(1459,37782510954696409709248534),(1460,882806694182420628),(1461,905332389907071057),(1462,16577495204),(1463,6198813158030546354216),(1464,136905171460193),(1465,15839584420),(1466,15839584452),(1467,1108003720128938134),(1468,120960574890132),(1469,7859128219301800099880),(1470,120960709206212),(1471,1445703314645237782),(1472,3579091739248268337174),(1473,563003285842878486),(1474,69827377963118),(1476,2539555),(1477,1540278906820018201),(1478,2809977),(1479,936859236700594329),(1482,544986138151632964),(1483,3088695),(1484,2547833),(1486,8120606742),(1487,1126035162276708530),(1492,169328817643540),(1494,120960574963845),(1495,85222352937094),(1497,3547177),(1499,7268863942938726662278),(1500,29058850869),(1503,2809904),(1505,12544222866020157857817),(1506,436899747228958742),(1507,53332488675410),(1508,1544804497686716438),(1509,69827377520693),(1510,51680402161689),(1511,3375225),(1514,990909029500035205),(1517,1148544913740783817),(1518,846776247090618516),(1519,76775866384068991396659335),(1525,7416419872881677353108),(1527,127007888842916),(1528,129756667912356),(1529,8120606745),(1531,138003609215111),(1533,17181958393),(1534,1108003719927685270),(1535,1121518367436062870),(1536,572010485298987033),(1537,9187325324955051303060),(1538,20804182041),(1539,117112082899092),(1540,9187519004481194483847),(1542,8744680027829260558468),(1543,71637193663833783150116996),(1544,9372022460269601341576),(1546,1720444885033295959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76e0ed81df0769 0xed63518a071125 0x1f024ecc8cd029a 0x23ca518c8b914b6) (w 0x28f6272842b0956 0x293e259831d13cd 0x5a2540caf902c5 0x2b740b44a878cb6)) (q (w 0x1c40b44ab78bae 0x2b865cc82dc95bb 0x2e22573c5c505a9 0x5141704af99732) (w 0x28de51b846a9647 0x1d923e5caf90f95 0xbac52d4af994c2 0x2cce17589389657))) (q (q (w 0x1f140d585650f61 0x1e8a59cc2e90f46 0x2ce43e082e90ab2 0x2d064e686049673) (w 0xdb25a2c57916e5 0x2ce455f4b4787be 0x29160758a449673 0xcd43e985e71461)) (q (w 0x1f3c5c486a50e8a 0x186c54187d29463 0xb8435287450f9e 0x1ee41758765028a) (w 0x77c0ee8a311672 0x77c21586c89693 0x22e43e041e183c2 0x1f3c2f385db0b96)))) (q (q (q (w 0x51417086a50e8a 0x2ce43dc82eb0eca 0x2d240ef81dd1462 0x1d945fd87d28ecb) (w 0x77459147659692 0x16ec3714a3183be 0x28c457c46e38bc2 0x77c0ee89ce9647)) (q (w 0x1ee427187cf0bce 0x2d263b287bd1672 0x26d44ef82cf0715 0xd843e08b750a62) (w 0x178417487a30ab2 0x2d243e985c90f8a 0x78434e8b228717 0x2ce43dc838b0f6a))) (q (q (w 0x7865a487d30b92 0x17242b288e50f45 0x2daa3d1cb490fa6 0x59c28a835500ca) (w 0x196c482836f0892 0x1a743518a7f11fa 0x77c0ee81451462 0x1ed42d584ab15f2)) (q (w 0x1e8c3d8838b03c2 0x1f3c5a487d30b92 0x1d943de8b390f72 0x78625588ce83bf) (w 0x2bd20efc1df0f95 0xff41c8438b8872 0x1e9c4a881da8ecb 0xd8422f41db83be))))) (q (q (q (q (w 0x1ec61ed83b08f47 0x12a44ea47b58a66 0x1ef64a282c08f73 0x14aa3e0c09702f1) (w 0xf3426047c587ee 0x1f2e1aa8b748983 0x1f3a3e9c36f0759 0x7744fb869d03b6)) (q (w 0x1a520edc1df0f4e 0x140429341dd8956 0x3960a880e483bf 0x116a3d3c12115d9) (w 0x10d455547cf8996 0x1aa61a586a8919f 0x25321a5c34b0a5d 0x10d45ff452f87ca))) (q (q (w 0x1eae0ea87aa929b 0x1b8a37fc2e70dfd 0x545ae46e385d6 0x16062b4858093ab) (w 0x257a36cc3210db1 0x16dc2a8495f8536 0xae437f454d8a9a 0xf3e25a83ce8aa3)) (q (w 0x1bfe3f580950eb9 0x28c63f580831049 0x188a4bac0d712e9 0x2554163462383b6) (w 0x22a4453875092ab 0x2aae08b87528ea3 0xdcc219813908d9 0x17f452188b495eb)))) (q (q (q (w 0xb72521c5ad0b62 0x4e423542f985f2 0x2c8e1b9846c95f3 0x116c588c12b1621) (w 0x174421d84809673 0xedc25284489693 0x2d760ed86310c46 0x2dae0a482b505c1)) (q (w 0x23f425a83d30891 0x192c08343d39162 0x2d4a5c3c1db0c4a 0x43c0bd4b89823e) (w 0x14bc01f4b9182a2 0x18e62758638807f 0x183e307860b0b8d 0x2e4e0a684f71131))) (q (q (w 0x2e1a3e2c7c50a4d 0x53e0a28149029e 0xce238fc71f0bad 0x11e2587c2ad161e) (w 0x11e25c3c05f00c6 0x25ca5cdc05500b2 0x11aa4b9c5d30706 0x18125d0c13f09de)) (q (w 0x1b0c1bd45958b2a 0x228615788a08d87 0x59a5d1c5c108bd 0xf342874ba5827e) (w 0x76c2c94ba78a26 0x18960ed86248b27 0x18c23eac1db0fa9 0x76c523463183b6)))))) (q (q (q (q (q (w 0x18b60ed862c948f 0x1a324b7c1db12dd 0x76c34c468d83b6 0x18ae0ed862a8d33) (w 0x24da121c1db0485 0x76c14b493783b6 0xc8e0ed8322852f 0x32581c1db1605)) (q (w 0x76c36b400d83b6 0xac60ed82b08daf 0x23d240ac1db1029 0x46441241db83b6) (w 0x299451148f5821a 0x19f41084bab89d6 0x1a3c375467d8c5a 0x12c3184bb18982))) (q (q (w 0x66c07881cb039a 0x12c0e64bb58202 0x3cc0ed81870396 0x198c3748bb50982) (w 0x2e9c1f683b70d12 0x19b42b5850f0a26 0x12e35b89050d5e 0x13064188bef10a5)) (q (w 0x12a5dac62d12dd 0x17bc5d5833b000a 0x1824448880b0c0e 0x2bdc3a2404b89d6) (w 0x1902025c04b1757 0x19da320c0770c4a 0x21ca5ddc1f10c5a 0x1c325dec5c90b96)))) (q (q (q (w 0x218c00c8013002e 0x2f4631883b69783 0xbc5e9c3d90751 0x2f5e1ae8c07175a) (w 0x2f6607f80f70f21 0x9be137826d0381 0x12f252ac1e514a9 0x11e225ec6890dd2)) (q (w 0x2eea344c78b0726 0x1ba616082c30052 0x85c5ddc38f0a9d 0x136c3634be18ba6) (w 0x40c4f84be389c2 0x27c645889510972 0x2f420cac3150329 0x80c2a54be586ae))) (q (q (w 0x15d42b88ac297cf 0x2fa61b7854c9587 0x2fb62a580630a91 0xdea5fac5750ae6) (w 0x6021bdc6c70d76 0x29ba35dc17f01ae 0x179c45c4bf98412 0x2fe64548bf897ff)) (q (w 0x592605c5590fd1 0x10d42d94c1381fe 0x180a2d9c5cd14ba 0x180e2c485e709d6) (w 0x21da60bc57d126d 0x23545c94c198aaa 0x5143a84b93914e 0x306e1018a6e8ea3))))) (q (q (q (q (w 0x280a361c6310d85 0x16c45c54bf597ea 0x23042994c1d85c2 0x15c412588c18a6a) (w 0x2fd42a5424b8aea 0x307e184891697eb 0x5e408c810d069d 0xfac5e84c2183a2)) (q (w 0x15d42b889f89847 0x1a9446a8a6693f3 0x2e2a533c7250e36 0x1c9435281451052) (w 0x21ea414c71b114e 0x7ac4f64c25862e 0x30a62e485e0984f 0x30ae04581f70479))) (q (q (w 0xaa2616c093075d 0x46c3cd4c2f843e 0x30c609f88928f37 0xea2619c5bb05a1) (w 0x163449b4c3586c2 0x15d42b885348b1b 0x2fd62e58bf48ae3 0x1b7261bc5f710ad)) (q (w 0x15cc5fa46dd9152 0x2a127c575049e 0x1df461b8bf592f6 0xba4400831705da) (w 0x24ac2ed4c3790f6 0x23541718bff028a 0xa7c19f86af1152 0x82412582eb0efa)))) (q (q (q (w 0x30dc3f4824f10da 0x179c2fd4c3790f6 0x30de61b85e29873 0x30ee17682eb0495) (w 0x2f24463873b0c11 0x30f62c484e3028a 0x302a61fc29f0fd1 0x2a2c61b4c0b85d2)) (q (w 0xc5c0254a8b9852 0x2a2e61d8a8a9883 0xb0c16f80d10dd1 0x2bc10782ad115e) (w 0x1a942f3831713ee 0x1cf445887450c76 0x27e461f4c3b97fe 0x1e6c6014c3f8672))) (q (q (w 0x20042dd8309063a 0x21fc2e5886d1876 0x21ec54588630c36 0x200461f881f186e) (w 0x2ffc3a286b91876 0x21fc40f85cb10da 0x30dc54588630c36 0x80c4fb479b90f6)) (q (w 0x218e2ba85730a96 0x1e6c5308a250495 0x27e64fc87e88f37 0xb8c61d82091002) (w 0x51445c87450d4a 0x172c2e6886d10ae 0x30a443f85e70bc2 0x1e6c3be887b103e))))))) (q (q (q (q (q (q (w 0x2cec4368c0b0efb 0x26323cdc5750ae6 0x1e6c4008317055a 0x1e6e43d857103d6) (w 0x21b2545cc3b10d9 0xba412787e90ab2 0x152c545424f8efa 0x93c400824b0456)) (q (w 0x17643cd887f0ae2 0x15cc61b887b0efa 0x1fca115c81f0aea 0xaac16e424b81fe) (w 0xcfc2f28ba4849f 0x15ce57d83408ae3 0x23142bac8c70e75 0x1b5239dc1451122))) (q (q (w 0xc2419c477d9396 0x2ffc48e83388f37 0x13b427986c68fd3 0x21fe58186c690f7) (w 0x291a4e5c4210a49 0x203a545c699040e 0x2bee28785130942 0x2c0e09c81430c61)) (q (w 0xce2601c5e70da9 0x143a605c31b0536 0xa5449b4c378966 0x1240238c1c987f) (w 0x18ac33c4c1d828a 0x10ac1e9462b8422 0x310e15586368cf3 0xb8a622c5d31429)))) (q (q (q (w 0x2ee43924c478406 0x21dc2b189f89893 0x158c43b49f98456 0x8ac60c4c4b8456) (w 0x1ba412a82c09833 0x30940a48c4d8672 0x1ae4352863b05be 0x10ac2eb87251392)) (q (w 0x158441c8ac31092 0x27e440082ad103e 0x207e625822b10ee 0x215c2e98b9910c5) (w 0x21dc60c886d103e 0x8ae4fc88010456 0x255a1f6c3ed126d 0x1032400c4e5029a))) (q (q (w 0x229c400440d895e 0x1c9438d86a51003 0x19d633a8698903f 0xce44fb82210581) (w 0x88635c86a50c76 0x20e6033814302c9 0x12fa424c0490c81 0x70225fc68f0dd6)) (q (w 0xe6c311468f899a 0xe6c50646eb804a 0x11b40b283ef004a 0x11341e88893090e) (w 0x4fc1cdc42b0896 0x15a42b78b3c90af 0x21b604086ec90c7 0x15b62b7856d0e21))))) (q (q (q (q (w 0x1b1a2f7c5ef0c0d 0x17e243bc4b5094a 0xd438249578b5a 0x1afe35f8676806b) (w 0xcea0a4c1490e0d 0x8ac12847058342 0x2c611580b084a3 0x26ca383c22b13d5)) (q (w 0x8ac36549b38456 0x272611589de8d97 0x5a009c22b0025 0x8ac00c40178456) (w 0x1d2e115874a8033 0x2bba4efc22b167d 0x8ac05a49eb8456 0x1461158050816b))) (q (q (w 0x24620d5c22b0355 0x8ac52a49198456 0x27e600987128457 0x4c52ac0190dd9) (w 0x2b0e20d84151232 0x4c00c80170df9 0x6400b89f895df 0x79c0f182d4967f)) (q (w 0x15e458d82d683cf 0x2c6e29b853b0b86 0x2e6600980190d81 0x2da260cc3170bfd) (w 0x16b41604b6983f2 0x4c00b8a54984b 0xc2c189896e94ab 0x313e18e87869897)))) (q (q (q (w 0x17f2628c1d31499 0xaac3984c25984a 0x1d8c081876a98a7 0x1f4c2364a419482) (w 0xb9c52647d38266 0x315e0fc81ae98ab 0x4c00c80170035 0x316e1ed83aa98b3)) (q (w 0x1d260e981d70e91 0x2ae25ccc0171731 0x35c3894c5d852a 0x23f4453885698bf) (w 0x1c9438e871b0cba 0xd661ac8be490af 0x2f9607780fd0c61 0x2832630c6cb05ad))) (q (q (w 0x16443024a0d868a 0x41e000810698c7 0x7c2632ca4710ed 0x46c628425b84b6) (w 0x319e0278ac098a3 0x1dfa634c9950a95 0x14ea635c79d01f2 0x1314395403f807e)) (q (w 0x106420f872a98db 0x113453988b698df 0xe7428a4a738856 0x224a1cec1451716) (w 0xe6a5e4c4e31792 0x1a8c47e865b140e 0x53451e439b8d3a 0x22c03f86ec947b)))))) (q (q (q (q (q (w 0x31ce1ef858498e3 0x31ca63ac5370a6a 0x14dc29a8c7384da 0x31e65a3853498ef) (w 0x31ee08d86cb05b1 0x31c453085b71365 0x1ae43874c7d8aa2 0x320602786c298ff)) (q (w 0xb62539c0f914e5 0x31de0fc8aa718ee 0x14dc29a803b168d 0x16dc2dd82d50077) (w 0x320e0fc85e1168f 0x59a642c0830b79 0xddc31e4c87983a 0x2a12644c4e10812))) (q (q (w 0xd7c3224c8b8956 0x30cc29b8c8d8a6a 0x323e0fc85e10b6e 0xd3260bc57b182d) (w 0x79e0f38b690ea6 0x1d4e26284cd0031 0x203a5b4c1451791 0x942264bc997ca)) (q (w 0x29ac0b34c9182ca 0x11241aa8b1a94d7 0x324e14a833e9637 0x31b264ac36d1391) (w 0x140c3954c6d899a 0xadc1284c9789fa 0xe061c080169933 0xe5264dc06902c9)))) (q (q (q (w 0xe561d683b107ea 0x14ea64ec5970721 0x1caa64fc1fb06ca 0x231c1614ca18836) (w 0x1ae431d8c4c9947 0x32961768a5a989b 0x76e0ed834b0d99 0xe6a016c02d0fe5)) (q (w 0xd945b6434b81fe 0xfbc6404ca783f6 0x10ac236889305c2 0x87613f821c9903) (w 0x1612654c241047a 0x80c1704cab84ca 0x32be2158bc6995b 0x276643384e513b1))) (q (q (w 0x32c625a84a5126d 0x221e2078a2b110d 0x15ca515c4130a29 0x18fa039c0730546) (w 0x5145424573862e 0x32ce45488cc8c7f 0x32d61bc837717a1 0x13941dac3b50e61)) (q (w 0x32e6151833e996f 0x7c265bc14d196d 0xb1616182c50626 0xa9615382a504a1) (w 0x242620989091971 0xcd265dc6ef130d 0xe6c0054cbd85da 0x1d963b28b12997f))))) (q (q (q (q (w 0xed21acc34506b1 0x1f2c22443b589ee 0xab40a683b48f97 0xd940ff8536876b) (w 0x330e02f854e9983 0x1e1a662c5630fb9 0x158c3f74cc78ac6 0x332e2cc854a9993)) (q (w 0x1f5a666c5630ed1 0x158c3f24ccf8ac6 0xd940fd81ae99a3 0x33562b187e699a7) (w 0x2c4a634cc690a9d 0x5c3674cd7802a 0x228a367c0190026 0x1ff212dc92904b6))) (q (q (w 0x155c43749298aaa 0x9441158cca99b3 0x2474532422b8b9e 0x332e007820094cb) (w 0x98646082610a69 0x33406282810551 0x33762ac8bbc99b7 0x337e01980310a6d)) (q (w 0x1ff2670c06702cd 0x339650c8ce38ab2 0x312a673c2ad0329 0x25643294c4b852a) (w 0x162e2c5858c99d3 0x5e22c6c11914d1 0x25fe046836512fe 0x65a532ca651445)))) (q (q (q (w 0x125c2204a69892a 0x299419c40e781ce 0x125e15686928883 0x30aa349c5051691) (w 0xb9c6284a6585ce 0x30ae0eb89ca9693 0x2e821a4c3490fa9 0xd1431147d58862)) (q (w 0x188e1a386c2868b 0x31da361c3470dd5 0x12e452146eb85d2 0xdee1a3837a9487) (w 0x32d25d0c569182d 0x15ac2c54c17868e 0x1f4e0b987d28b17 0x32025aec34916b9))) (q (q (w 0x12436143038606 0x31461748c8e8d87 0x2f124f8c32113e1 0x15643f74bc5827e) (w 0x2c140b14c7790e6 0xb1633982c4960b 0x2d7a640ca530f05 0x23344e68c8f89ee)) (q (w 0x33ae04083ae996b 0x33b620d84150025 0x23ea677c55910dd 0x29aa678c3870432) (w 0x1564439407180e2 0x33d61e5834499e7 0x8b6209822d1971 0x13940a68bbf118d)))))))) (q (q (q (q (q (q (q (w 0x2efe14f88c7996e 0x32de29885971675 0x1e1a67bc55910bd 0x1e5a67cc76901f2) (w 0xefc6434cfb8206 0x1acc643c8a9114e 0x13c3114cfd8d5e 0x644fc4cff85c6)) (q (w 0x1d2e28184fd0e96 0x27e614d82950d19 0xd3a662c5611989 0x12467a4d01870e) (w 0x2e2c1ce81670a2a 0x1c9432e80ef028a 0x1c8c482871b114e 0x23f422584490056))) (q (q (w 0xe7621585d70e3a 0x175a40fc81f0bad 0x4cc4654c499892 0x340e466892899eb) (w 0x58a682c5551069 0x4fc2898d07911a 0xe42304d0989ca 0xcfa685c36b0dca)) (q (w 0x188a625c33b1896 0x2bdc3924d0d87de 0x14c40fd86e49a1f 0x344e4f987f49a23) (w 0xc36186831912dd 0x20a218cc62d1895 0x16542eb858717d2 0x22a4623814511aa)))) (q (q (q (w 0x10841d84595828a 0xb1c12a83409053 0x10e422c4be98626 0x34561518916988f) (w 0xf1c00b80190699 0x1be268bc36b06ce 0x3382324c0bf0c92 0xf1c1a74ce18286)) (q (w 0xd8c1ae8439086e 0xec422d837f070e 0x7941a84d19875e 0x170421c854f153e) (w 0x116c2308033074a 0x22620f2c5cb1a32 0x25dc00c4d19939a 0x347614f8ab89a37))) (q (q (w 0x14312864b0211 0xa7c151874c8c97 0x348621285249a3f 0x69a691c8c3179d) (w 0x5a692c2ad062a 0x21921ebc3d707f2 0x29645d44d279892 0x254c0b14a5982c6)) (q (w 0x254e156814501ee 0x194c4a888a71945 0x1cc2651c1630caa 0x28b6156814d145a) (w 0x171a400c8a91001 0x34c5e64d29886e 0x9241984bcd856a 0x32b42a74d2b848a))))) (q (q (q (q (w 0x34b61598bb4995b 0x166c10c838d0aa5 0x34be2b087708433 0x4b2682c5611a09) (w 0x194c5d24d3181ae 0xa7c3944ba592b2 0xf1e1e383508e53 0x20d2674cce9116d)) (q (w 0x1f92699c5650ab2 0x34cc3ee8d358aae 0x2e9627b8ba49a6f 0xcea294c5030a51) (w 0x12c428a4d39861a 0x34e4148833e8963 0x23142ba88988523 0x1bbc24c4575829a))) (q (q (w 0x13dc2ba48999002 0x12c620584b08aeb 0xea207ac06d01e9 0x105c5cc43818702) (w 0x128c4074417883a 0xc3269cc5130a1e 0xc36353833b1926 0x34ee1b080970761)) (q (w 0x32b269ec047148d 0xc32233c36f08ce 0x34041d6430d8962 0x344404b866706c2) (w 0x34062b0883e995b 0x32b65f781e31959 0x1e5a69fc5550ef1 0x15843c74d418aaa)))) (q (q (q (w 0x351600983509a87 0x351e3eb87c90f0d 0xe9a6a4c1210be1 0x33426a5c3b100b2) (w 0x4ac3844cd18aaa 0x2be62198af88e13 0x192a4e5c1d51395 0xd9c22f4d4d81a2)) (q (w 0x353e2b0883288bf 0x11da6a8c3151319 0x26dc43c4d538a02 0x266a4dbc56f0ad2) (w 0x186c50c499b886a 0x355e21a84769aab 0x2cf44d7c317135d 0x356e68b84589ab3))) (q (q (w 0x279a6aec0ff02c5 0x216a6afc4b30642 0x1ca63f6879f0e52 0x35861598ba10bf5) (w 0x14c42a5820305ba 0x13e427887fd0b0e 0x224445c860518c6 0x358e30d88070bce)) (q (w 0x203c6b2c4e90a21 0xb74102868d1742 0x2b444af85ad0bd2 0x1abc4548a210bfe) (w 0x1adc48286b11162 0x359e259831d0676 0x23544588d630ff6 0xcec35786b11152)))))) (q (q (q (q (q (w 0x20143eb831d0ffe 0xbb42ec80050f12 0x8145454d6385d6 0x35a62f589f71517) (w 0x2ac26b5c5791679 0x25342a584d90b0e 0x232c4fb81330406 0x65430d884d110a)) (q (w 0x219c438885b0a62 0x254415685d90f3e 0x1abc45488cd0d62 0x20522ecc7010672) (w 0x22440a5814709f2 0x35b615685e71196 0xfc4545827d0d31 0x291c0f688150d0a))) (q (q (w 0x71415682c103de 0x51c6b4814b038e 0xab416081ed03de 0x129c32541c59152) (w 0x1452386c710ee 0x70c342896e84fb 0x186c3d040ad815a 0x66c0e641c38f2a)) (q (w 0x15ec0e2827d015a 0x18b46b48b3d0bfa 0x1ad4002814b028e 0x22c435788a90cda) (w 0xb040f781ed0586 0xce43588951055a 0x61417e40ad853e 0x3c41718d691516)))) (q (q (q (w 0x7bc6b681c3015a 0xb041618ac903da 0x254445888af0bb2 0x1abc35888a911aa) (w 0x574002829f0672 0x2b66b182ad0e02 0x18140c2c5a31679 0x1a4431d88d50e6e)) (q (w 0x179c15682c3092e 0x263429889c28337 0x70e2f38b3d0af2 0x27dc631804d0cf9) (w 0x1cb435288d51196 0x3c408081c30e6e 0x179c61d87e50336 0x1e1c3f1861b0fde))) (q (q (w 0xbb400280ad0fda 0x2b66b182ad0e02 0x70e2308d4908b1 0x16cc6b387310fc1) (w 0x116c57684890786 0x14ec2e0853106c2 0x7ac07585790a6a 0xb041618ac90bfe)) (q (w 0x1ac445489511162 0x142c38083410d5e 0x2d143cb41c5855a 0x22a445888af0bfe) (w 0x263435786b103d6 0x17540e289230676 0xab438082ed000a 0x25243988792838b))))) (q (q (q (q (w 0x288c35780eb1152 0xab424e84b30676 0x17ac0148674839b 0x1e1c5108d511446) (w 0xa7c14d82950fce 0x1c0417681cd038a 0x6ac44741c5855a 0x1abc45488af10e2)) (q (w 0x7143f687290676 0x2b41768d630e02 0x7364db8d66838b 0x351c3ef89f10d61) (w 0x35a42fe41cd839a 0x3cc08288a91162 0x288c4af86af0d62 0x248c3c8833b0956))) (q (q (w 0xbac2ea81cd0f32 0x1417682ad0e02 0x7360e280ad1ac6 0x1e7c42681031445) (w 0xab438081c5039a 0x28142a441c59ac6 0x16dc4e441cd8a96 0xef41e1842485fb)) (q (w 0x129e63f85a8884b 0x158441745d9867e 0x1a161be84768ceb 0x9a629a82691181) (w 0x135a342c4ff0d09 0x17042a944d789fe 0xe4a394c5d308ee 0x1fd2398c3f5002e)))) (q (q (q (w 0x248e40187998ac2 0x1bf24dbc5d11aa5 0xfe421149c38aaa 0x5a4012845093e3) (w 0x23f437c865d01fa 0xc844a94a058de2 0x165c1c4880892a7 0x59c0108162968b)) (q (w 0xefc40b863118ff 0x351e35786b31152 0x11c0e7866f1581 0x59c584800d0086) (w 0x194c3778bcd18fe 0x514272880119d2 0x59c05c85128087 0x5144ac86530dde))) (q (q (w 0x31fc69e81668173 0x1a9432e881705c6 0x13841db840d0df2 0xa4c34c868d0172) (w 0xcec19f831b061e 0x2f4205cc1451706 0x31fc0b3840d008e 0x241440b82e309c2)) (q (w 0x1adc4548959077e 0x2e0c05c86af0d66 0x2b4434c40b9828a 0xcc11d429395b2) (w 0x1c82206c1fb0a6e 0x132422c466f8b96 0x941a447219a2e 0x5a4228844b008a))))))) (q (q (q (q (q (q (w 0x2e5c56b434982c6 0x2ed2560cab90bae 0x31fc0b382b3008e 0x197456082df05c6) (w 0x175c39286a5102e 0x23a6474896a9583 0x25ae2dd85c508ed 0x2e5e1a7835108ed)) (q (w 0x12cc3688ae90035 0x1aba574c49d0956 0xc540254aff95fe 0x2f4618b83388097) (w 0x1fa2469c37311a5 0xcc4f04d3d853e 0x16b46b5853a9a93 0xc5c16382c303d6))) (q (q (w 0x229c4718b229aa3 0x58c32a865312a2 0x10ac54248e381ee 0xc5c3de4d538972) (w 0x141c2828b3e8f7b 0x35a61af85849acf 0x7a40f1824718e9 0xc5c36e89f683c7)) (q (w 0x344014867c83d3 0x130c68b4247809a 0x1b761b385848cfb 0x225a054c4cd0151) (w 0x2e2a1abc3570af6 0x132c2304a7b94f6 0x35ae2808a1498eb 0x23ec2a58a531329)))) (q (q (q (w 0x132c48f4d6d8b96 0x28fe2f38a3e923f 0x11da6b7c04702c9 0x154c37e4d718b9a) (w 0x10841d345538406 0x20926b9c5610d9e 0x270e2e685d31386 0x17f26bac501172d)) (q (w 0x78c6ba4d77894a 0x2541d64d758ba2 0x175c41246cf8d9e 0x35ee09981b09af3) (w 0x46c0e881830375 0x19c462c84d10396 0x1be4184831d1552 0x4cc2878a1d02aa))) (q (q (w 0x174423b847d09b2 0x1c543768bc115d2 0xd3c1a68ae9045a 0x1bb46ba8bc106a2) (w 0x78c1dd83c50782 0x17446bd847c8307 0xd441a781830e26 0x2c320c1c1e30dda)) (q (w 0x161c2a94ae99026 0xd4c558873916be 0x1abc46a81e3069e 0x13645cb4553867e) (w 0x78c14f85530e73 0x2c360c186f70b9a 0x205c16f80691a59 0xefc34f816718fe))))) (q (q (q (q (w 0x17340f187388d3f 0x161c2a486fc8e73 0xd3c1a9860916be 0x4cc34f4d2d83c6) (w 0x1cfc36785cd08fa 0xa6c14a87151a5a 0x1b0439c85530546 0xd0c35685cd161a)) (q (w 0xf041a7834d078a 0x1bdc0f183510776 0x1b3e6bc85538306 0xcfc14d813d1581) (w 0x2c3639286b90e73 0x20941a186ad0d9e 0x12d41ab43438aa6 0xa8c6b9871486af))) (q (q (w 0xf1446186af067e 0xeec1e0834f069a 0x154e0c186f703c6 0xc74389811b18b1) (w 0xbb40c086ed062e 0x1c54360809103ae 0xcec19f82a3053e 0xf041e288c30d5e)) (q (w 0x154c39581e30776 0xd3c23e81330a12 0x243c0c186f706a2 0xf141e083bb0686) (w 0x60e4e184d903c6 0x1bf42aa85cd0e55 0xeec0c18b970ba6 0x60e0f183c50782)))) (q (q (q (w 0xd0e07780fd0c59 0x153c2a482890b41 0x142603a8c12878b 0xd341dd83531391) (w 0x172c589435383c6 0x14e413389ba8aa7 0x16b438f453984de 0x1b3e27d80ca8d5b)) (q (w 0x272237ec5f31a51 0x1c7e1d387159342 0xf6c10080310755 0x26864e4853304d6) (w 0x1bea4ddc12108b9 0x324e1c07f0116 0x304e00281490016 0x64694c01306a5))) (q (q (w 0x13f4696c41b1232 0x186c29387c50a56 0x10ac53d88a28f8b 0x26e41bf8c7694f7) (w 0x264263bc4c30992 0xc746b9c5ff11e2 0x25444588c249aeb 0x35e62558884984b)) (q (w 0x187a6bec9250bc1 0x10e437b8b650a3e 0x263c2af883e8def 0x296c0ff88730dee) (w 0x1bde47687ef05d6 0x116c6bfc5b90bc1 0x24cc0fc82eb0dee 0x201a37bc807109e)))))) (q (q (q (q (q (w 0x12bc28a493383f2 0x360e40086529b03 0x31fc006862d0521 0x1abc3298bcd14c6) (w 0x21f4272895919d2 0x176a148c13d1056 0xa44495882b8c3e 0x142c3f786f70f06)) (q (w 0xe9a148c8831266 0x2de41b0851d18ee 0x124616784910bb6 0x1fbc2488cdd0bc1) (w 0x1fbc148886914f2 0x213c44188071266 0xd842f889f28523 0x17c2248cb790072))) (q (q (w 0x14c44e445f186c2 0x17c62f8898e8def 0x22145e6c3171319 0x2f4263bc1eb055a) (w 0x13944694cdd853e 0x1384203863c91a7 0xf401c845c8c7b 0x31dc1484ce9886a)) (q (w 0x12241fd8d168523 0x174c21a878b08fa 0x1524200847687f7 0x1a41f944018ba6) (w 0x1a4026816687e7 0x330e6618b1298ef 0x361626784c70025 0x25762e9838912b9)))) (q (q (q (w 0x6da5f5c2e717d5 0x2c626c3c0d701be 0xfbc1bd4b198872 0xa4410f8cc89b13) (w 0x1ef615687bc9b17 0x7ac6c587ef1266 0x702148c291110a 0x1a2a0dcc1b91476)) (q (w 0x1a2e0d3833b0b5a 0x63a3e7c11d0f9d 0x22c46a8493389f6 0x1c9438e83550c76) (w 0x362e2eb8a3b92d2 0x116a4ddc3631375 0x47463a4d8d898e 0x10e408b845a98eb))) (q (q (w 0x95c12a82c69b1f 0x14c45de81f29b23 0x364e04683b083e7 0x365615680f71445) (w 0x9f444883f10c09 0xa4078804d11aa 0x288c0d384bb0d5e 0x26ac37a833b179a)) (q (w 0xc746ca85e7055a 0x12ee44a820084fb 0x2256442833510cd 0x1baa4d5c55f0fd9) (w 0x21c2498c8051262 0x32d442d4d9794b6 0x21c42858895157e 0xcc3c6489594b6))))) (q (q (q (q (w 0x31d45b2818108b6 0x24c23c6c1d30996 0x21c244ac443112a 0x1fb42e589318ab2) (w 0x110244ac5e1112a 0x31d63cf87010206 0x12ac1e789350a29 0xee41e184d4879f)) (q (w 0x32d604a874e926b 0x4a6ccc3f7084d 0xec24f5c9eb06fa 0x2fbc3fe4cb5996a) (w 0x366e2b285590fea 0x155c3fe85310dc9 0x28940aa894c9b3b 0x367e00780110b9a))) (q (q (w 0x367c1d6848913d5 0xd8c04783b107b2 0x2eb46748d9d0fea 0x2cfa674c4350f52) (w 0x367624483f707b2 0x27ac11a83e317e1 0x12246ce83a70762 0x2afc21a87a908b2)) (q (w 0x35c2ad4bf186c2 0x29744a68b971b3f 0x2dd25cbc5cd0f52 0x1ff4100836104d6) (w 0x2fc43eb85591b36 0x2a542374b97972e 0x1d460a288a70ea2 0x22423a1c3670e85)))) (q (q (q (w 0x2cfa54ac785169e 0x1f5a5a7c41f0832 0x286447787fd0ab2 0x24541b089c897e3) (w 0x11c248ac5b90b6e 0x14fc36482db09ee 0x1cfc370873d0bce 0x186c403880517fe)) (q (w 0x9441388ba085b7 0xa8c0c681f50b52 0x120c24d85350262 0x278452686bb0e9e) (w 0x147420a8421167e 0x253c20285190a42 0x150c1b78377075e 0x1ea417285af0566))) (q (q (w 0x1d0438585890fe2 0x15643eb8097029a 0x1d14352873f02b2 0xb6a098c80517fe) (w 0x1fdc21581310a82 0x155c3fa8ca7122a 0x16dc2dc85cd0ff2 0x1f5c47b85e10b6a)) (q (w 0x186c40385d50ab2 0x1e6c0e0413197e2 0x2643a280a10d72 0x43426c81791122) (w 0x6e20acc1830f16 0x28e05183690a72 0x2cfc26681590232 0x14c440287a91266))))))))) (q (q (q (q (q (q (q (q (w 0x5660e987d7053e 0x9c61de84cd05f5 0xdc29a86450381 0x2cfc4e484c515c6) (w 0x5440b6818304e2 0x144589838902b2 0x172c30d88071812 0x358c0e98531194a)) (q (w 0x2fc409887fd14b6 0x161412281cc82b3 0x2b8c1c8853507fa 0x330c03089c906ca) (w 0x28a16dc0110a62 0x28e29882db099a 0xf7c29786451b0d 0x37c25d81af0a6a))) (q (q (w 0x5b403080a30e26 0x14c465285cb1986 0x1ff452d8d6303a6 0x28e0ac8bf10262) (w 0xe941c88a5106d9 0xf1216dca9f1626 0xe1c0e683af07f2 0x4341b6871319e2)) (q (w 0x272416d8179023a 0x14c465285cb0c36 0x1ff452d8d6303a6 0x28c0ac8bf10262) (w 0x18c1228d6c85b7 0xd7c1ef83911182 0x2dd2172c3b90a62 0xee41e282e5181e)))) (q (q (q (w 0x172c5f8861b05b6 0x4c43fe8531194a 0x337c0bc415982b2 0x74c05181590232) (w 0x1ff42988a5b1ac6 0x5e2051cbf10262 0xa3405941318232 0xb6e14e8abc82b3)) (q (w 0xb960a981510e25 0x190217dc5570ff9 0x205c0b38c7f1972 0x1f5c512876b027a) (w 0x1ff225dc5cd0fe2 0x14e62ab852194b6 0x1ff229fc00f0259 0x12e46ba45af9432))) (q (q (w 0x8541188c108d93 0xe0c55f88fb159e 0x1d063fa81ab0fea 0x1ff4402829f12f1) (w 0xf7c6a4479b8fae 0x29460fd85350a6e 0x2b8e21584ab1789 0x1fda5f8c2b31515)) (q (w 0x15642904c0f958e 0x329e4ca81cc8a43 0x171a390c721167d 0x35c06d847b0926) (w 0xfec07085c681b7 0x36c22d845d091a 0x36e29885d3086a 0x2b4c1c18d9d074d))))) (q (q (q (q (w 0x124e683851487f7 0xd8432f83fb1251 0x2eb462f43fb8f32 0x130c49986cf08b6) (w 0x174c21a895d0e42 0xe3c172847c95a7 0x317e2e98713025a 0xe4a66fcd6711a1)) (q (w 0x5626a4c967065e 0x1a452341598806 0x10843cc4d8780de 0x201424e8a4a9b37) (w 0xe0c4944a4b8ff6 0x13441e1842312ce 0x292e525880707b2 0x1fec5258caf0ff1))) (q (q (w 0x245a525c7f7093a 0x2cfc26282a30f0a 0x366c3a783d9082a 0x292e3cc88051496) (w 0x366e20a8973167d 0xf6437bc3610ded 0x292e4948a4b0f32 0x16ba45ec8bd1149)) (q (w 0x2cfc20a87f50aae 0x292c401851d07b2 0x1e1452085448b5f 0x16bc26184c50fee) (w 0x20142f380a3093a 0x1fe22a2ca4b1006 0x200c2a285af8bee 0x201a2a2c51d1496)))) (q (q (q (w 0x200c28e854517f6 0xfd445e45459496 0x15143fd48bd87f2 0x185650c86148a8b) (w 0x292c40183c3091a 0x10144fe4bfb9b3a 0x2fec40385e70a8a 0x127444c49fd900a)) (q (w 0x17346ab4bfb8a8a 0x36745fd87f91b43 0x200c2a2850b09a2 0x27f459f83f51496) (w 0x241c45f49fd87b2 0x17044e449079456 0x36964c783611b47 0xf0c6d3cda109a1))) (q (q (w 0x108e1ec8423160e 0xf641e183f51b4d 0x2fec21187f89b4f 0x142c52588031b3a) (w 0x16c41e944238a8a 0x181416f859307a7 0x1e1419d45938bce 0x24146078805098e)) (q (w 0x201439b87350d72 0x59c02384ba981f 0xa7c47b876b14de 0x19743528803067e) (w 0x12ec37c8ac68977 0x24145634da9900a 0x36a64028da90d6e 0x36ae4018397157e)))))) (q (q (q (q (q (w 0xe45a5cb4b0bfd 0x189c3c28d631a62 0x36ac3fb84c7157e 0x63c1d18133181e) (w 0x2cfc245842308ee 0x2fec3fc85cd1b4e 0x20142a2850b13fa 0x36741ec8a4b1006)) (q (w 0x344a01cc405093a 0x1fdc21b80390aae 0x122e3e387888847 0x348a2a2c0390cbd) (w 0xac50649fd827a 0x2fee66983529497 0x11e2607c7170b8d 0xa242a74cd393d6))) (q (q (w 0x16842e983830a62 0x2041d4459d8b3a 0x2d660468b589a27 0x2f824fec4eb13f9) (w 0xe3c1124d238a62 0x10e408a87a2844b 0x369e1fd88029b3b 0xe1423e8dab8b9a)) (q (w 0x31fc3164dad886a 0x205c18d8adf12de 0x19c419d833f15ca 0x1d1435786530d4a) (w 0x1ffc3f888911186 0x4cc3b58041100a 0x36ac06584d91b5a 0x359a56fc4350fea)))) (q (q (q (w 0x32c56f8807129e 0xe146d680551b56 0x30d256fc4350fea 0xe1456f80810a8a) (w 0x4844cd45458fea 0x151256fc2e51337 0x317c1a787fd0aae 0x301c090811d0222)) (q (w 0x11f43d4880719be 0x200c21a8adf0b9a 0x339447b454587f6 0x1804051861f1272) (w 0x15161fd88030a8a 0x18042fb8ad30c3d 0x33a45cb87f49273 0x24e43fe879b0aae))) (q (q (w 0x253406b834e9273 0x14fa569cda114ba 0x13fc59f453f802a 0x4f43b54adf89f6) (w 0x24e649c8da6972f 0x359a61ac5f30515 0x201c21a849d134e 0x2b4c4a44c5f9272)) (q (w 0x369c672c435175a 0x317e3d4849d18be 0xec26d3c4071661 0x156c1b08d31005e) (w 0x186c2fb4dab8a8a 0x14c4070860e9b5b 0x33a43fe871316e2 0x176c2b287d70aae))))) (q (q (q (q (w 0x24e440385d1086a 0x29744a68dad0ff6 0x1fd449c88071006 0x357e2f38d5e99d3) (w 0x18ec08189ad141d 0x26b637888fd0df2 0x74c008811904e1 0xdc1f0836c84e3)) (q (w 0x1e3c08d8770941f 0xbb43c04daf8fea 0xe940d74db18fda 0x14c411882350a9e) (w 0x32ac11d4db38b96 0x3ec01189469957 0x9b416b4db5938e 0xd326dbc1fd0a6a))) (q (q (w 0xd4a6dcc5370dca 0x26426dccdb903fe 0x1bf400b41b38366 0x4941a946fd8b2e) (w 0x40c52141138226 0x345c29941258bea 0x36ee2b2883a9487 0x6ba6deccc50fd6)) (q (w 0x14c468b8a43181a 0xf941f08b74981b 0x2654126857687cb 0xce42d186049b7f) (w 0x1c6c46a87250d72 0x22c418b85e7167a 0x13245cc4dc18e3a 0x45c3844dc38986)))) (q (q (q (w 0x364e6c982008e13 0x7fc16982b906a5 0x35bc1714dc585b2 0x193436b8a470216) (w 0x35ae2e88d6a9adf 0x17ea6e3c43d0e25 0x96618d833904b2 0x1caa4aac9550899)) (q (w 0x284a6e4c4c30992 0x372e18e833911e2 0x7ca53bc42b14ed 0x48c38441f38a7a) (w 0x16360e8858c8e13 0x22f2367c43b0d9d 0x2f2c61d48bd8a0e 0x10061c484009797))) (q (q (w 0x49261dc41b1b35 0x14c46b641258642 0xdc61b8863c9adb 0x1c231ecc810efd) (w 0xf345d84071853a 0x2ec607c8d52879b 0x2ca149cacd0525 0xa0606680c50502)) (q (w 0x2fea640caa517f5 0x158c3f64bfb990a 0x366e2aa88709aa7 0x19740b286c30321) (w 0x23f422583d10e4a 0x25a421585d70e3a 0x1a9c631896e8d87 0x1442b87809b9b))))))) (q (q (q (q (q (q (w 0xc1f78a0c9b9f 0x229c0c886c31126 0x2012001c5d70e36 0x28ea6e8c78101fe) (w 0x1b0a51dc5d701fe 0xaac15a82d301d6 0x173c2cc84670d96 0x16541b78cc91012)) (q (w 0xbd40a289991716 0x1a0c6638a3b199e 0x1a940f1842b02ba 0x229c38e88fd0e4a) (w 0x354c2ea85d70e36 0x41a2caccd10a62 0x21dc1bd864d000e 0x112425a84b9094a))) (q (q (w 0xdbc1f7871f06aa 0xe5c21581911126 0x1c6c453871d11fa 0x33540a680050bae) (w 0x14c42ca8d530aaa 0x136450f410799a2 0x1c7c0e980a906de 0x22d41aa8cc71392)) (q (w 0x23f4215810712d2 0x175c38d88a70e3a 0x333466885311aa6 0x292461241078b2a) (w 0x22c41aa84471832 0x99c0e0437b862e 0x6e201ac0350372 0x6e2133c52f04de)))) (q (q (q (w 0x99c29a40a5814a 0x1274223c03504df 0x362c075837b0892 0xafc36c8cc703a6) (w 0x14c42ca8ccd020e 0x23f42158cd11aa6 0x340a083c5d70e3a 0x2dca2cac7250d4a)) (q (w 0x99c052859503ea 0x11245c7849d0842 0x1f4c0c8835506de 0x10ac52687c10266) (w 0x1c6c453871d11fa 0x2960838b490bae 0xe1c4948d8b1b35 0x25a41a98355075a))) (q (q (w 0x294075810d0232 0x29608380971692 0x19fc49480eb18a9 0x10ac6a08d9b0db2) (w 0x41c2eb871d11fa 0xd543e94595814a 0x3ac2248a4d0f82 0x23f4215867f0972)) (q (w 0x175c38d88a70e3a 0x16f41a9464d820e 0xb9c0fc85511982 0x14c404b87890b7b) (w 0x19342de88048d07 0x29408380970d06 0x2ea22dec5950a62 0x19363cf87010206))))) (q (q (q (q (w 0x1f0409982ad0605 0x362c07580f3020a 0x1a941cb85bd0c9a 0x1c6c45387250c76) (w 0x14f405281070bae 0xdbc46c40a58b2a 0x12e42248355075a 0x229c38e88fd0856)) (q (w 0x41c04b85d70e36 0x1d243808d148b2b 0x16f60e98d410d06 0xb9c0fc855117f5) (w 0x16546cd864d100a 0x18ec05281d30b7a 0x29608385d70e4a 0x3bc6db82ab0605))) (q (q (w 0x16140a280eb01fa 0x315c29a835f1b9e 0x1c94352839703f2 0x21e43c0871b114e) (w 0xc0e6cd85310aaa 0x1e041818dd1116d 0xc0e2eb87250cba 0x215c07e80ef19fd)) (q (w 0xfbc1a387250d4a 0x175c38d88a71126 0x16561cb81910a7a 0xd1c25a8c6716b9) (w 0x3f40778b1b07de 0x1c94352842b01d6 0x64438e88b111fa 0x175c38d88a71126)))) (q (q (q (w 0xf44001419183f2 0x6444b4844b090e 0x10ac44985951252 0x229c38e88fd072e) (w 0x29418185d70e36 0xe09f8c49020e 0x16140758c531b6d 0x14d41aa835f12d2)) (q (w 0x1dac29881f918ae 0x175c39286a51a7e 0x2966248107014a 0x6bc16b835505ed) (w 0x7e418482ab10d6 0x1ffc564856d0aaa 0x41c62480a50006 0x175c38e871b1162))) (q (q (w 0xdbc46d40038856 0x112c5668a4a814b 0xed440241078892 0xbde5c68b628323) (w 0x1c72181c31b1581 0x19e408343479422 0xf462b0883c820f 0x1e6447e89dd18ad)) (q (w 0x36f42eb81250e3a 0x165625c8d050baa 0x1e640fc811318c1 0x17546de82ab055a) (w 0x80c10b821513a2 0x350c35280a50a9e 0xf442eb85950e4a 0x36f468285310b9e)))))) (q (q (q (q (q (w 0xc21585d503c6 0x165654e83d0814b 0x14c462b81f918f1 0x16562ca8d008b7b) (w 0x193641e85670fd9 0x29600180a50b29 0x27b22cac8dd1109 0x18ec18f8c3904ba)) (q (w 0xc7e38e88b10e4a 0x17f2341c245155d 0x23ca242c5e9090a 0xc5c50e46c3828a) (w 0x1124015814f0db3 0x2c7447986f111fa 0xae255842b1612 0x53e19f829b1581))) (q (q (w 0x14da3a4c32111c1 0x14c448147c186ca 0xf8c4e447d38ba6 0x215e29884611013) (w 0x22d63fa82eb1905 0x1fd445a81230dd5 0x60401883528dd7 0x36bc0e982d916ca)) (q (w 0xc2418e8abb1276 0x20f43fa82eb02ba 0x2cac3f48834916b 0x1bac3ee829f116a) (w 0xbac19a883f107a 0x140406546eb8fea 0x2eac30248b58ba2 0x157608a855c91b3)))) (q (q (q (w 0x11aa46dc8a90015 0x23860a28b8b1b12 0xd0c14bc297067d 0x197435c8ce1116e) (w 0x1b407e81649207 0x16b412c8a8a9277 0x14924b4c2b50566 0xe4a4ccc41909fe)) (q (w 0x148c5fb84770836 0xe4e2df85b50772 0xb8a4e8caff0675 0x25a600282df12d2) (w 0x2c3a18fc31f0bad 0x34624eec3150546 0x5143518a0709b2 0x287e3c08805180a))) (q (q (w 0x269e21a84c9134d 0x269c51dc8ad1099 0x269e27d84ff14aa 0x288a524ca1910e1) (w 0x74c3cf81030e02 0x53442d4a4b855a 0x2a3c54b8c8e949b 0x32f4652888510e2)) (q (w 0x2a5e526885b0fda 0x2abe4028dd1197d 0x1fb4413887918a2 0x155c41e4ac98f02) (w 0x29442de8aae959b 0x21e456688710a62 0x2b243c087ed104e 0x216c526884d152e))))) (q (q (q (q (w 0x296c2ab8870949b 0x2abe2d68604952f 0x20f448ac9150bc1 0x288a526ca4d152e) (w 0x2afc5264a97855a 0x132c38081a6949b 0x1f444a68ce50266 0xba440289a7055a)) (q (w 0x28ec3f68a4d1b62 0x29346d882e9100a 0x2b2c0b149a78fda 0x107c20c8a55086e) (w 0x213426581d50a4a 0xab40d3872f0e02 0x36c40a282e9100a 0x1fb452689a710b6))) (q (q (w 0x22a43578cb90ebe 0x201400586a30cb6 0x216c17682e9143e 0x1fb45268db1134e) (w 0x107e52988848833 0x1d45d244198832 0xf8c5ba472f8832 0x1cbe3978780934f)) (q (w 0x21c43978d551109 0x165250fc4190abe 0xbac44a884d066a 0x365a50fca1f0b2b) (w 0x26ac4384a4d8abe 0x87c28580ad1432 0x170413749ab8832 0x474265845b006a)))) (q (q (q (w 0xbac4d5826f83a6 0x21343978419043e 0x26ae50f88048e5f 0x5144d5834b0015) (w 0x6421a5c82710f2 0x6461a587810b2a 0x10640c8872f1499 0x152c2c386048323)) (q (w 0x165650f82ee8697 0x1cbe50c855f10e1 0x1eba413c4c914a9 0x156452447af829a) (w 0x167c3af49ab8832 0xc24380858d0d5e 0x232c58786ed1152 0x287e099815302a2))) (q (q (w 0x287c4998ac3111d 0x26ac2e6851d053e 0x1ebc4424a498832 0x13dc42d89ab0c36) (w 0x216c4d5861b110a 0x15646cb47af9492 0x292640282eb0832 0x27743af47af8f5e)) (q (w 0x4cc0e981d70f3e 0xdbc61649dd9492 0x167c238875f149b 0x64441e885b151e) (w 0x10643d7885b0856 0x22a435786a3140e 0x186c4428a491196 0x65a547c9ab0266)))))))) (q (q (q (q (q (q (q (w 0x27c66d81b70492 0x4643af84c5010a 0x544376859f143e 0x1c043578a8f02a6) (w 0x232c58788a90612 0x87c0998a4913ba 0x6de3d78419053e 0xbfc38b85770765)) (q (w 0x26405087ab0382 0x31d4438810d1222 0x295426c85170ab2 0x1bb421e8bfd08f6) (w 0xafc20c829f043e 0x26ac30d88851496 0x2662e681b71266 0x223a17fc081111d))) (q (q (w 0x106417f8099011a 0x30242e082248133 0x43408c86ed1262 0x10640bf8179015a) (w 0x142c4d58a4b036e 0x23409840998132 0x4341c386ec8263 0x4360988179075e)) (q (w 0xdfc0d787530069 0x5dc3768553074a 0x2b44bf810d0102 0x87c2e585e10a62) (w 0xafc0db87af0832 0x216c0c8883d1496 0x26ac30d88850132 0x292420c89310a16)))) (q (q (q (w 0x4362e085348133 0x2254175826f0159 0x142c4d58099109a 0x2b0a04cc419043e) (w 0x4c60f2845b086e 0x153416f8587155d 0x1abc10188a911aa 0x29541bf833f1136)) (q (w 0x106414f84c30992 0x20f404c8781028a 0xb3c5f741778322 0x87c17781770262) (w 0x64441e80990832 0x1e02098c4191262 0x209a0bbc099027a 0x230c26c8ce50986))) (q (q (w 0x1564438895d02ee 0x216c21a833f0d5e 0x10643e8829f0262 0x106410f85948263) (w 0x4c44428dad10b6 0x14a452a41b78132 0x1f1426184c91586 0x221430d81b7107a)) (q (w 0x245444741b78262 0x33920dbc419036e 0x177a0f2c51b0a3e 0x216c2e681e50262) (w 0x6460db87d10322 0x644442861b0e5d 0x4c420f41918832 0x4c60c8883d122a))))) (q (q (q (q (w 0x35c40bb84d91315 0x87c02883830b82 0x237442d41918832 0x21342ac88710322) (w 0x107c20c829f0262 0xa7c0bb8a6a8263 0x1e04098883d00ea 0xf1204cc4190132)) (q (w 0x2a44f541318722 0x10dc26189f28153 0xcb415b863682ef 0x7dc16c823704c6) (w 0x25ec1714191823e 0x64416c82030612 0xb7a0c8c11f03ee 0xcdc35788a91886))) (q (q (w 0xa740ff82d90612 0x1d7c09981910fda 0x47c0c081d303ae 0x26405288808323) (w 0x219c27282f6836f 0x219a0f2c881036e 0x9be3f681b7177e 0x2c4c1dc800f1929)) (q (w 0x2c4a14ec531078a 0x23443642f78722 0xbfe5668870811b 0x6e219bc8ef0f01) (w 0x2dd429a8a0f03ea 0x27621c8c53104ce 0x29442de4419836e 0x20f42ab88710a62)))) (q (q (q (w 0x10645468804883f 0x2f12294c26f03ca 0x1b2c3c0879f095a 0x26cc2e48aa3144a) (w 0x219c21587d10c3e 0x90411e827f036e 0x79440281f905d2 0x221213fc26f0832)) (q (w 0x258c19b85c9187a 0x79440281b710ce 0x14a4438826f0832 0x12b41848906866f) (w 0x1d7c15c879f05a2 0x2541a981e70226 0xcdc13f808f0106 0x219c221841f03f2))) (q (q (w 0x106440282e9036e 0x22020dbc1e504de 0x32b46cd41e587a2 0x22040db884d03ca) (w 0x2d9437641e598fa 0x1bb20f3c38b12e2 0x207203cc08500f2 0x174c1c185311986)) (q (w 0xd7c62d853284ff 0x18c45f18d38866f 0x1bb220cc00d148e 0x220220fc15302a2) (w 0xc246be85299aa6 0xb8c45486af0676 0x296c294459583ca 0x165410485bd90e2)))))) (q (q (q (q (q (w 0x216c0f287ed0266 0xbac2944595883e 0x216c0f285950c6f 0x130c4754595883e) (w 0x48c3a1472f886e 0x219c04c85288f57 0x1ebe6cd88808a53 0x79442d895d0132)) (q (w 0x14a40f2885b086a 0x219c39787ab14aa 0x6045558c7083cb 0x16f2294c12305ce) (w 0x48c0f3883d0abe 0x14a431b85290fda 0x5f41c5808c83cf 0xb9c31b408d8246))) (q (q (w 0x159c440408d811a 0x1fb4046883d05d6 0xc2449e80788717 0x1e62cf833b0ebe) (w 0x1abc4008abf10b5 0x794326888100f2 0xe2c0be87ed011a 0x31c40be40798246)) (q (w 0x1e409182e71556 0x25ac58380c680f3 0xcb4059848904c6 0x764341893515da) (w 0x2edc16a81b5056e 0xd8c1ee803d006e 0x2aa421a8153083e 0x79428581230012)))) (q (q (q (w 0x79c03c816f02e2 0xdc0ad8594806f 0x1eba01bc0790246 0x21340db885b08d2) (w 0x1bb41738c85006e 0xf60fc811f021e 0x2e3c63d80c103b1 0x29941208383042a)) (q (w 0x107c0c881f71952 0xf45f5818102a6 0x6dc42d87d1012e 0xf441738037109a) (w 0xf463e8880807b 0x10b42178358807b 0x1a1a03cc4510896 0x10f455a408d82a6))) (q (q (w 0xf46a9415b82a2 0xf457e8880807b 0xdc42681b710b6 0xedc4078d80806f) (w 0xf657d84e109b6 0x5be3678305167d 0x5c62558c5f0fed 0x57410f82ef0a41)) (q (w 0x29c44248a768323 0x11c57841b5828a 0x1a643468a47007a 0xc3c15981a683b3) (w 0xcfc3118b7e83cb 0x76414a820d0416 0x138407780fd036a 0x2ec40158a8512be))))) (q (q (q (q (w 0x79405c84ab0856 0x351c01e402b828a 0x1adc10580b9920a 0x51414a833f1136) (w 0x51405c86b6836b 0x31fc0158d6e8173 0x1a9432e869f0292 0xc7401e86f90de6)) (q (w 0x302c19d86990d1a 0x6d40a281e50322 0xae3ff87f1100a 0x1abc3598c870171) (w 0x20143f887ff0056 0x51467e402b828a 0x12453b810a8173 0x5140b38163008e))) (q (q (w 0x252a000c001000e 0x229c17182df009e 0x193c00086531152 0xcec14a831d0486) (w 0x79405c8c0b067e 0x15041084001828a 0xa5423686990cf6 0xb7c605833f0b62)) (q (w 0x22a445386b705c6 0x7943ff86530cb6 0xdcc1084007900a 0x1a64321867b00ee) (w 0x2d72023c2a3052a 0xfbc2d68679073e 0x23f40a482df1826 0x1abc35888a912b2)))) (q (q (q (w 0x7943f88047067e 0x1c63f816302ce 0x5140c887ff0002 0x11e402831b063a) (w 0x22a4453894b05bd 0x2bd450481488093 0x19ec52380770422 0xa8c14a86990c86)) (q (w 0x11c02486af067e 0x31fc0b381e50fe2 0x6443ff8001000e 0x11e402831b028a) (w 0x116c2928437169d 0x2be43fb84d90996 0x281c0ea8a470686 0x1a8c3a7869912de))) (q (q (w 0x226c17182a3052a 0x1fc43c2831b008e 0x58c0758c7f03ca 0x1fec3ff8001000e) (w 0x51440281910056 0xfbc24283b6800f 0x256402488b10af6 0x1abc3588d471466)) (q (w 0x1c0d3833b0b5a 0x20143f887ff0002 0x2ffc3154001828a 0x22a446a82e318c6) (w 0x43b540078bce 0x11e2d780018146 0x11c30d879b100d 0x1de53687f4809f))))))) (q (q (q (q (q (w 0x22c403480af000d 0x1abc3588a6b03ca 0x1e2f3833f027a 0x1a085c4b91b95) (w 0x87c3fa88050ffe 0x201c03b80a30ed6 0x25ba003c0470c36 0x32c42fc40778686)) (q (w 0x181427c85a30323 0x1a7c399873f1122 0xa542f3813d03ca 0x1fc43ff80070536) (w 0x24e43fb80a30ed6 0x1fe4023861b100e 0x1e3fa88050002 0x1e140ea87530a49))) (q (q (w 0xd7c0c18adf0676 0xec41c2837d06ca 0x1d3c2108095075e 0x18143a286b91972) (w 0xe5c3a0876f009e 0x186c40385e7000e 0x201400087f9008e 0x28945d7849a8003)) (q (w 0x134a003c43b0b9a 0x11e01c80011b56 0x13e1b2808f0761 0x24dc14a820d1135) (w 0x36a40f284090816 0x11c26387f712be 0x17cc0998007093a 0x27ac3fe8483031e)))) (q (q (q (w 0x1ffc3d483850706 0x1fec55f83970fe2 0x17342ed861f1ace 0x1e2ea8001100a) (w 0x112436d86b90975 0x170425589c906aa 0x11dc3fb81330852 0x359c0038da108f2)) (q (w 0x176c30f8abf072e 0x43fd85cd100a 0x170438f40078baa 0x101465a404788ee) (w 0x1fdc2558da9045a 0xe140c180d70c4e 0x43fd8397100a 0x14ea051c1330baa))) (q (q (w 0xe9c11a81d987b6 0x28a0f3c35f129e 0xd7c2e68a250cc2 0x2afc00381e7070a) (w 0x327c1ed804e8147 0x82e484874e83ef 0x90e00087fb083a 0x90c1d880950415)) (q (w 0x10f4051847b09b2 0x79c1c281f70306 0x1fec55f800706be 0x164a003c5cd0002) (w 0x13ac4fd40a391aa 0x24e43fb84ab03ef 0x201400087fb0bce 0x361c64982928417))))) (q (q (q (q (w 0x22c40b1816701de 0x1be437886b90cba 0x1dac09e8243944e 0x20143f885e105da) (w 0x1e12149c0010ff6 0x55466f833b099e 0x1fdc2a28435175a 0x145437c86b90526)) (q (w 0x201400087fb081e 0x4400387f50b9a 0x82e1058807001e 0x43fd81711009) (w 0xbea105c20b02e3 0x1ea412181330f16 0x1fd410581710fe2 0x43fd82ed0ed6))) (q (q (w 0x17540038ce90fee 0x2ed2105cabf100a 0x31fc63b827901a6 0x73c0e58c0b02c6) (w 0x19c409e8a6f15ca 0x1be435c86a50cba 0x1dac10584d90a1e 0x1fc43ff8abf05da)) (q (w 0x1c3fa8171100a 0x1be2003c0010ff6 0x5c428780d39766 0x43fd80070fae) (w 0x72e1778abe82e3 0x30820b8c4d902e1 0x11e40e7c3850126 0x167c171874f0266)))) (q (q (q (w 0x22443a286b90d4a 0x176c6b181710f52 0x1ff410488050b9a 0x1c3eb8abf0356) (w 0x11c1b282e48417 0x10146d4404788f2 0xb940b983650762 0x43fd85d50266)) (q (w 0x2afc2a287f7072e 0x27ac1b287b482e7 0x170421e8b5906a2 0xe140b988d1031e) (w 0x5c42e687a9008e 0x201c275820a808f 0x11e00087fb008e 0x11e02380070395))) (q (q (w 0x11c3fa800714d9 0x11e4048532800f 0x1fec003802b0ff1 0x16e4512402b8002) (w 0xec401c81c308b2 0x5c6015876b06c2 0x1fec40284ab178d 0x1fe43fb842b0002)) (q (w 0x179c0fb4173800e 0x1dac2ea8a748387 0x231c3fb41cb8056 0xa7c00387f906c2) (w 0xac3b588f70ff6 0xc5d50002 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9187383880546770124852),(1,1013420425197838421),(2,67),(4,990910129817165977),(5,170430141210649),(6,207993875794555023565875363844),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(21,136901277679641),(22,126033652911562739270451205),(26,66497561663366597893660820),(27,12147957884),(28,121510062096436),(29,1017930077441392789),(30,123323420671528301392224322),(31,882795696851320965),(33,37782510923156916317421593),(35,15168413892),(36,227054990180374),(37,69825498357789),(39,114362699554949),(40,9187519004480523280552),(45,6494006103054195196039),(56,22541666271249),(57,328795759824764945),(59,2150145887743171632728846970822662),(60,841831266642862133021270769670),(70,7933005276386017091719),(76,16711950460),(77,15790975927630359339028),(78,1387177408263856148),(81,4650267571873949327553135573861946491710832662),(82,123703179010133),(84,4564091872093458728512109260570781),(86,9482747951909220589664),(87,208915598884909),(88,4422080338314117699579800034803847),(90,1013428127148482695),(91,69827377963111),(92,176477454934023),(101,1108007568553951367),(105,2891817),(109,69823546725040148368744580),(114,1040449724912705683),(115,117661972979867),(116,1914090322020401200),(122,1261030437598470149),(131,4650222659586080175619220846754989846456549448),(133,572025877857435677),(134,15839420580),(137,99516339626118),(146,68725181423645),(152,628947897418293172574168350854),(154,153933305774099),(164,20804460563),(167,11806461201007570526230),(171,14362542231),(172,16040190086),(173,1148541614467260563),(183,4990029902619305352811633024491572),(184,9187437925940985921588),(185,136903426211892),(187,123709756711113),(193,118207298977924),(194,14020088513050339352625),(199,1108007568822427798),(200,517249969381982002508503476739809894318124),(201,66522131382280),(202,1387155418031472669),(205,572025876179755028),(211,4026941462),(212,85838345315539249942134796),(213,1121523315238314152),(214,1040442027995627655),(215,15503753380),(216,8389042198),(217,270238519308501000),(218,37782843009597785174827033),(219,8322211925),(220,66497561681378247422673036),(225,69827377766492),(226,1157562005848293529),(229,1121498024121016372),(230,9076870067985174610088),(231,532374972757682964120619630737),(236,114912724025508),(237,71780786478922563354044984573366018054),(238,4612122914324513988628),(239,9445881507354093740192),(240,12544348973408069525524),(241,163),(242,8389091350),(243,923348437818613929),(244,68723033841702),(248,1315075283132653572),(249,136905171460222),(256,810742502202318980),(264,10847144907794660253702),(268,9076838540037728886919),(269,563017029335293981),(270,126455716831366),(272,1950091627557437481),(273,69827377963105),(274,1040449725516660871),(276,123158724870185),(277,77077544414110445611589794),(278,6510313489),(289,309514329667054479149755473942),(291,252559716987521837670137520149),(293,15384967400829514850329),(295,20805214246),(296,102266259734690),(300,1711543788650840109),(301,93098061391700600899706884),(304,1062973768954421416),(307,8744747581823134179476),(308,1062973768954347661),(311,92367298945109),(312,1013422626637553797),(314,8120885298),(315,1720444882952527919),(318,572025879266762781),(319,1040449725718405288),(320,62871743399174749788635270),(323,270242367599198216),(325,77380661420849021262217422),(328,139649050722388),(331,1819630178432139305),(332,117111478452371),(334,76775866384061293271761064),(336,684626311486185496),(338,837766848812695697),(344,51177427936563469212387987540404125700),(350,102266662445202),(354,117277167935686705756143620),(365,572025877991596049),(379,609136323133382044985303826566),(380,170428396429350),(382,16577560772),(383,15436677244),(384,69827377963102),(385,37783396452440847899893782),(390,871606505633623526136498110493),(396,96717976576180674074034180),(399,572025880273395757),(401,307041168527758110209454997532),(405,12685050012),(407,1108007568822427783),(409,2080959),(410,140204444491960),(411,1017926229218082952),(414,572013783833608233),(417,14942245541958624911366),(418,2804229396311381688324),(419,13909408032113662918716),(420,6896712543703496560642099014475796),(421,115461492611737121161470074),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,9798992004),(427,14021056788617746817097),(429,1459208065542299652),(438,954875284611965060),(440,436896997912944662),(445,15385147554161062486037),(448,65894131933376791251583111),(456,4685781376141269383198453139742868),(457,633901168695811224612172914893),(458,8486466154740724072582),(461,770030744179842629739735072788),(462,4464548965584940474393),(464,959381083329470609),(473,1126036811544150194),(474,69824827531317),(475,15053020595190753755202),(477,923326993851793540),(479,3449113),(480,932334193106534532),(482,9372054001961546662086),(483,65894242622850078675615876),(486,2515281262251981731508037960089628),(487,114860497212376374477234253),(488,13422788729),(489,15385147574503101538355),(491,1076480171736342663),(498,15503827085),(502,2251609936497483573855380341899308),(505,153936527040519),(509,968391029953601588),(512,1040455773166649551),(518,1017910284151734405),(523,8043721778971679006760),(524,3925075450783618377343316166826187305271738372),(529,8080615255569863442484),(530,120410550632592),(544,4685896366076104933396),(547,68312426186359283215736980),(559,990909030104408212),(563,767597181818255697933941399602),(564,136903627546793),(570,140204444664033),(572,122060220711062),(575,1013428127551529110),(579,1531276106215890964),(581,810733703223255092),(584,8117526769665832190117),(585,3579082725447514112020),(587,32988905996308),(588,193520556802135),(595,1445715960773869616),(600,193520556679197),(606,2150173130585465956269840052797468),(607,2515281263158786803703400460992540),(608,7896165820435117293640),(619,9445746393866841956512),(622,119688342092277903713206338),(644,84627943648308485461057558),(656,1121497474365030441),(663,1941645),(668,1121497474365202484),(671,810733705035423879),(678,130857387475110),(680,99517144965267),(681,9187519004479382159494),(685,118211795820692),(686,120960574529683),(694,227056332455986),(696,47831977238536),(697,68725315641364),(698,1040471),(699,139654822838458),(704,37480722203628425615786028),(706,15906472108),(709,33551491928950896100589612),(710,8117414155484079988869),(718,1144045711421718729),(719,21475172369),(720,139654017433774),(729,75264118773201901591314632),(748,60480387940400),(750,140754200355000),(754,2629913),(759,210015244501051),(760,7859218297892692459652),(762,562996686222671901),(763,17181909207),(769,1720444885033345121),(774,141304090321071),(775,9482775003198496850098),(778,9445881521099935301838),(785,30830486416546749686530052),(786,1751936540138848260),(788,26389956968468),(789,262474118076930293647676858374),(790,1823994134176776196),(791,175930249445405),(792,1842008532686258180),(793,7748447747163028619411),(794,15385147558008749203476),(796,139652338819167),(797,3547445),(798,1013393487498772504),(799,3394592769464886042644),(800,178283314408939000453610389508),(802,15906472125),(803,3481873),(804,13023761630398553096200),(805,25388475337673277540712452),(808,3318037),(811,2550341640),(813,3514649),(814,3547417),(815,120960709206217),(817,3350811),(818,3416349),(819,117111478493331),(820,3514653),(821,3547421),(822,3383583),(823,136905171460294),(826,116561655308372),(828,15385147574503235821645),(829,3252519),(830,1013431426489106629),(831,12544348967910376710164),(832,1878069772278399068),(834,9076811512392852299977),(836,549710364806472495737670254724),(837,68725651243030),(838,1842030525603495980),(839,68009641365157813406564492),(841,1148538315932745878),(842,4612100396326377136148),(844,1783483730447679532),(845,120960574455941),(850,3547447),(851,14942340130748496445506),(852,26643054691),(853,210015244632161),(854,563016480049299507),(860,3547457),(861,828750302635253896),(862,391858252255797268),(863,2662693),(864,756685010740740136),(865,3579091739247999860761),(866,139649252048969),(867,14610298737421724516418),(868,563009332753801245),(869,851279847053607069),(870,1945622115810689074),(871,1108009218089869447),(872,954843394345042004),(874,1720444884832018526),(875,1787965337627713540),(876,563003286044246069),(878,130306423693484),(880,3449175),(881,1121513417351659673),(882,124259109470341),(884,6247145584145743035067464222392326),(885,9187491968584946090036),(890,69827377725500),(891,127007888867529),(893,963850593599782998),(894,5172623587672345500868573914349703),(895,9150490359409638965264),(896,10469482549),(897,3481959),(898,175928101806101),(899,124259109798021),(900,959366236432547864),(901,3481969),(902,1008886589873487968),(904,1860053722890649650),(905,810728206269186100),(906,15168315588),(907,12081062043),(908,21475860533),(911,124258304442564),(912,68010121093121211618459700),(915,114855812081678866854158396),(916,8781690632659889864870),(917,1117012568181407864),(920,8486484173537817460935),(924,1441218408326119449),(925,572025878461734937),(929,123709353992340),(932,11363757328498918924313),(933,9408852910117267865652),(936,124830667713750492433276953),(937,1013431426018943123),(938,109960827248721),(946,609138741169542762574323712134),(947,7859069664260307075112),(950,981901280825409620),(958,38387896242240905932324934),(965,8523395679379461947524),(966,68009936495049693761577108),(972,109963243364404),(977,990909030104375444),(979,67707889638217550969118853),(982,139654017433777),(984,1067465825119142024),(985,2629753),(988,193520556744781),(990,68727597342756),(992,124258304163973),(993,991292),(995,8389599261),(996,21475270685),(997,12544848946634322255954),(999,1013427028240867481),(1001,127008023060646),(1002,188022595969049),(1005,3394583752915957235732),(1012,572025879065493552),(1017,15384967400829514850324),(1024,27716755543),(1029,210015244525659),(1033,193520556793941),(1034,34714098371530974360876913147404806476809793323014),(1035,20803952659),(1037,1585336894333083733),(1038,1040449725718405270),(1039,8120967255),(1040,153937332346899),(1042,1116972980930379896),(1044,1013420430231478408),(1045,139654688850144),(1046,50583239335956),(1052,10330568516986596392967),(1067,1067480119575609492),(1073,208915598762037),(1083,119688268305299409180672066),(1085,119688342092276803664707650),(1087,5679337159514763458467752835358745),(1091,31133418946815949248544841),(1092,12618036870511105556559),(1093,563000536660877337),(1094,2892057),(1095,13422788649),(1096,210015244755038),(1097,1540282755446382614),(1099,114860497212369227316109380),(1100,6510313559),(1101,3221536790),(1102,3468379737509561810952),(1103,1540284404713701401),(1104,11363577188362718978073),(1105,1387155418501259289),(1106,1148536116574019782),(1107,3383639),(1108,3383607),(1109,2547993),(1110,5704687641),(1111,170431214952489),(1112,3416445),(1113,3121505),(1114,1148541614467727495),(1115,153937466564628),(1116,210015244730471),(1117,9408852908469007302810),(1118,1153061706769506511),(1119,21475328017),(1120,1062973768954380456),(1121,227057674731542),(1122,188574767759382),(1123,53332153114672),(1124,117111948648584),(1125,20804182038),(1126,20804460597),(1127,118211795820565),(1128,1148539965200285846),(1129,463924093772177430),(1130,3383679),(1131,4686036005155297280092),(1132,69827176546364),(1133,227054990041113),(1134,8523538517),(1135,968391031363379333),(1136,56826647007790112698964401252653539334),(1137,31133049917337438513209366),(1138,136905707921577),(1139,3137913),(1140,1396185711593791535),(1141,990909030104211609),(1142,140754199945369),(1143,140754199847065),(1144,3121473),(1145,3579091739247999860758),(1146,9150292209824074612856),(1147,833250051756556328),(1148,3121461),(1149,136904701427878),(1150,3416405),(1151,15385147560759206117436),(1152,3579091739247999860806),(1153,1072088113765475416817336131609),(1154,3514721),(1157,2531388),(1158,1932097572764876880),(1159,981897982155882520),(1161,3449173),(1163,8120664112),(1164,1013429776953188487),(1165,9408852905719019782279),(1166,3137857),(1167,1013428127954018461),(1168,3355836454),(1169,136352865091636),(1170,1112492474403037332),(1171,990909029768831124),(1172,126455917781044),(1173,136905774579798),(1174,6198795141428650868776),(1175,2547760),(1176,15436054569),(1177,1108009218089869462),(1178,123160135065756),(1179,262470492037476332793191841836),(1181,10330559509787341668357),(1182,959370087072440467),(1183,7674552683927042113669),(1184,7933005284632488460420),(1185,3088693),(1186,2531449),(1187,66524010545172),(1188,120960709206164),(1190,1121518367436087446),(1191,112713432350856),(1192,3416373),(1193,562997785734127641),(1194,25692699239116721896062996),(1195,1711436585126035507),(1196,227055460081689),(1197,3137584),(1198,1040455223410835663),(1199,8389361709),(1200,3514709),(1202,1148536116574019785),(1203,140202431144134),(1204,940931155360002513187522134020),(1206,572025877857533981),(1207,1819512527466643500),(1208,7416419879479216906373),(1209,1040455223679312073),(1210,1108003719121903763),(1211,9224371956933029240979),(1212,69827377815600),(1214,37783433305389451108917273),(1216,1391681012522254396),(1217,14020097521897922011165),(1218,815249949046530182),(1219,193520556761168),(1220,959379434061930644),(1222,32988906012708),(1223,117112082866324),(1224,21475328041),(1225,9371959420870940672028),(1226,139654017376430),(1227,114362699776009),(1228,8302025743298712567953),(1229,118211795427461),(1230,25568886822),(1231,4686035995257209241638),(1232,68311725291164670050500773),(1233,1017936675115483336),(1234,9187433413538822389784),(1235,127008425746628),(1236,3375164),(1238,13023838211936069525533),(1239,25569501237),(1240,7416419867934143488133),(1241,1121520564177281160),(1242,124259109773476),(1243,1148541614467727558),(1244,1144034165945630846),(1245,959382182840967301),(1246,109961363660824),(1247,11208204341),(1248,12685050031),(1249,7895967656007152246870),(1250,109962438311960),(1251,1261037034399662085),(1252,15168274628),(1253,8302034753246343700625),(1254,3137847),(1255,572024229193990182),(1256,69827176415292),(1257,227057674985569),(1258,9187514494832574906515),(1259,12544222866021097381908),(1261,95668719894569),(1263,557137400726875964603970633879),(1264,1067465274222256264),(1265,1711436584052219964),(1266,1878069772278267964),(1267,4612235510914550038588),(1268,4612235510914415722556),(1269,8043748802220925706402),(1270,169328817643556),(1271,1387190602873348146),(1272,1076483470271283400),(1273,120960574963913),(1274,193522570109008),(1275,20804182054),(1276,224857241894961),(1278,69827109330969),(1279,53332488560700),(1280,68725986893853),(1281,95668787273862),(1282,1589821251701121029),(1283,3514711),(1285,15168208933),(1286,32039854985043498058162180),(1287,116561655931021),(1288,15385147558010427047996),(1289,1711437685778513980),(1290,1108007568553975958),(1291,4612172460519632535612),(1292,17181909223),(1293,20737073190),(1294,53332622934076),(1296,68727664812061),(1297,32988906012692),(1298,136905707823257),(1299,193520556802121),(1300,188572754493532),(1301,193520556802065),(1302,51682885550133),(1303,2621481),(1304,74960817064825511073480744),(1305,68727664902204),(1306,563017030878797872),(1307,3468379744108309430294),(1308,124258572869796),(1309,116556554477593),(1310,68725987008597),(1311,14095024016102882517052),(1312,810733705034899477),(1313,1062973771504853198),(1314,68310360011387797246804053),(1315,1787965337157812228),(1318,936859233680498759),(1319,563017030140936221),(1321,17114800353),(1323,563003285439946777),(1324,270245116378267668),(1325,16711999672),(1326,1121518367436087431),(1327,11363577184513824161817),(1328,136905707921561),(1329,153934379556871),(1331,207266465431590),(1332,122608030015634),(1335,20804059161),(1337,391859901389053977),(1339,391859901523345433),(1340,139651399532585),(1341,3210116313280722411545),(1342,1585320401457291293),(1343,3210102802481169088534),(1344,32987026735124),(1345,210015244755031),(1346,3394583760612538630164),(1347,235846922043400),(1348,9445746396066401747101),(1349,262463237744544753136515039236),(1350,136904701288617),(1352,936859236700463237),(1353,828750302635278469),(1354,6641530497904686121052),(1355,4026966036),(1356,20804157465),(1357,1035945576267300947),(1358,69827377684565),(1359,1108012517093875847),(1360,959382182505652377),(1361,1022420481855627428),(1362,1148544912062750855),(1363,1022418282630906004),(1364,968391031027835033),(1366,1148541614467629206),(1368,69826371108912),(1369,1040445876621869191),(1370,1148541614467727510),(1371,66522131365896),(1372,991280),(1373,109961632350269),(1374,69827377684528),(1375,16711868600),(1376,4464589483685049475094),(1378,194072325898262),(1379,1585335794821406800),(1382,13422788711),(1383,130857387614409),(1384,208915598639163),(1385,75263823593770421912248452),(1386,69827377668125),(1387,170427591024662),(1388,1711543788650594349),(1389,1261054627659587589),(1390,1261030437329993745),(1392,8120582182),(1393,563003285574426649),(1394,21475860539),(1395,950360688592978068),(1396,123323420585954960334299202),(1397,210015244632123),(1398,8265123246852728389780),(1399,1035947774888738918),(1400,194065480204296),(1401,981902380337037398),(1402,12618036865012607426579),(1403,3547196),(1404,1540282755445891091),(1406,136903627546777),(1408,1040449725382860936),(1409,15089828501747556081668),(1410,20892398829588),(1412,1585335794821480533),(1413,3579091732646768836616),(1414,1697923587086237721),(1415,32988905996310),(1416,7859209291242790887558),(1417,9076838540037124849798),(1418,8265069197059324772488),(1419,114362699792517),(1420,117111143178387),(1423,7674750867053080666247),(1424,139654822863034),(1425,12618036865013211799574),(1426,139654017458350),(1427,21475221521),(1428,12544348966810663755801),(1429,136904701288601),(1430,170431214927919),(1431,66526963810396),(1432,193520556703823),(1433,1153058408234393753),(1434,3407993),(1435,2793593),(1436,66498779337645340180627590),(1437,1148554810150936802),(1438,1711436586065690677),(1439,981897982156111924),(1440,170982581944430),(1441,1585320401457348681),(1442,1148544913740849359),(1443,9113646445497033334948),(1445,14020408291714566684732),(1446,1715924790651093072),(1448,4612122919274464043068),(1449,6789122479188067098757),(1450,6789122481387425898629),(1451,7342560826347343609896),(1452,7785431311701242953865),(1453,609136020496080754009288392838),(1454,462804790350056340991316879557594156417028),(1455,210015244574814),(1456,7932928701997742358663),(1458,828750302635262087),(1459,37782510954696409709248534),(1460,572010484829167641),(1461,170430141087763),(1462,16577495204),(1463,6198813158030546354216),(1464,136905171460193),(1465,15839584420),(1466,15839584452),(1467,1108003720128938134),(1468,120960574890132),(1469,7859128219301800099880),(1470,120960709206212),(1472,3579091739248268337174),(1473,563003285842878486),(1474,69827377963118),(1475,122060220457095),(1476,6789217058628868120709),(1477,1540278906820018201),(1480,7932928713543084351635),(1481,27717001303),(1482,544986138151632964),(1483,98966247473175),(1484,981897982156013608),(1485,122060220211335),(1486,8120606742),(1487,1126035162276708530),(1488,37782953658532082238308398),(1489,1022438075987951764),(1491,193520556818509),(1492,169328817643540),(1493,3137596),(1494,120960574963845),(1498,262463237744553761983627837444),(1500,29058850869),(1501,9076838540038265684103),(1502,136905774579814),(1504,1008926177124515936),(1505,12544222866020157857817),(1506,436899747228958745),(1508,2150175605558665681361281499701254),(1509,69827377815605),(1510,68723033915428),(1511,3375225),(1512,175930249486384),(1513,8154384229017440518280),(1514,990909029500035205),(1515,7859258844035449143429),(1516,954848886466486293),(1517,1148544913740783817),(1518,846776247090618516),(1519,76775866384068991396659335),(1520,1040455773166313607),(1521,119687567288493311217205314),(1522,15089819494548301324294),(1523,1108016365720846375),(1524,1441321209106374676),(1526,1108016365720846471),(1527,127007888842916),(1528,262463237486290336104581316612),(1529,8120606745),(1530,47832782774297),(1532,227056063684633),(1534,1108003719927685270),(1535,210015244755047),(1536,572010485298987033),(1537,1720444885033345118),(1538,20804182041),(1539,117112082899092),(1540,9187519004481194483847),(1541,21475860525),(1542,571994192466255513928947007620),(1543,9224480046622017224859),(1544,9372022460269601341576),(1546,1720444885033295959),(1547,262474421489161483201370275844),(1548,1711436585126035509),(1549,20805115929),(1550,12618969110132251762695),(1551,12684566576),(1553,2150170653798360943369593620054020),(1555,169335864131637),(1556,17114800312),(1557,8302034753246343667857),(1558,936859236700463249),(1559,97318457409577),(1560,1540282755446382617),(1561,1112492474403037348),(1562,77380661402825826122817742),(1563,1585335794821480477),(1565,69823768085966836477624372),(1566,572013784035155993),(1567,262470492037476332793191866412),(1568,69827377766453),(1570,1040453574143418518),(1571,120960574849171),(1572,8120885301),(1573,222122824515637),(1574,1072076023511010966559896256518),(1575,756690507694317608),(1580,981897982155915292),(1582,991279),(1585,210015244730415),(1586,2535563671855448907461399987404804),(1588,9372054001961546399910),(1589,9150287705672744869909),(1590,9150598491985956544632),(1591,9150598490336890331256),(1593,15906414781),(1597,55617266207344130883035289),(1599,153933305790469),(1600,1148544912062750866),(1604,463924093772226582),(1605,37782510914158511343714324),(1606,1017924029926318244),(1608,841883854657747412419073966085),(1609,2621487),(1610,1017930077710123140),(1611,9408956494009484279928),(1612,815249950523097250),(1613,10330505457795518857223),(1614,77077839584549018143350918),(1616,74961702832839809687953528),(1617,28412966764657727445843988),(1618,136904701190297),(1619,76775866384068989785850024),(1621,8744675518182185009288),(1623,53332488675413),(1624,2535563671855448907461402672087084),(1625,27716673589),(1627,140204444541135),(1628,2621457),(1629,226505905594448),(1632,124258304303237),(1633,9076838540037124849815),(1634,13423149177),(1637,810742502202318983),(1639,98967321780276),(1640,15436415097),(1641,67103426737414140121596054),(1643,9076838540037124849811),(1644,136354877866057),(1645,62870489056614781230874760),(1646,175930249486377),(1648,1261055727171215367),(1649,126455917215785),(1650,9187478468785342161058),(1651,169330495365149),(1653,936859236700463239),(1654,1013429776953188485),(1655,136354877866025),(1656,1121523314298577031),(1657,139653412798505),(1658,20804984885),(1659,126458870366249),(1660,6198808653876867432469),(1661,8486204891529061244949),(1664,139651399532665),(1666,15436677241),(1667,194065480204308),(1668,436896997979660308),(1669,124259579633797),(1670,30831113605845255811284996),(1671,3088444),(1672,127007888580741),(1673,7674750867053080682631),(1675,119861063303365),(1677,75566055071188231870718099),(1678,991273),(1679,11275468849),(1680,557140121178904981742852243600),(1681,127008022798471),(1682,3557007382),(1683,1117015859333357621),(1684,981897982155833478),(1685,1564845),(1686,1013429776953229513),(1687,109961364316184),(1688,6641530511650326749316),(1689,15436677161),(1690,126455112081448),(1691,15436677288),(1693,959381083329470617),(1694,572025879065493545),(1695,126454038732824),(1696,126454307168284),(1698,65894242622850079749456006),(1700,631423777459952433327421112520),(1701,114362699776135),(1702,25388475337674377253666820),(1703,123158725075040),(1704,14020912712465017905172),(1707,1108007568553976006),(1708,68727664902197),(1709,990911779084845262),(1710,1261054628464893974),(1711,4686035998008270037021),(1712,7707625171273014369665196663136302),(1714,1585320401323032655),(1716,130305618387116),(1717,1148541614467752086),(1718,1121523315909181606),(1721,563009333223718953),(1722,563009333223563293),(1723,14020088513048997437500),(1724,1143983581094977621),(1725,10134462517),(1727,16711835832),(1729,18858385495),(1730,995412629462950021),(1731,14647043593583743614985),(1734,986405430476644500),(1735,120960574726291),(1736,1387137825576951828),(1737,515043812097088248870411215001),(1738,32988905840665),(1740,1008928926104912016),(1741,15436054649),(1742,990909029500035219),(1743,968391031363133587),(1745,14161641668),(1746,117111680213140),(1747,193520556695625),(1752,1121498020362649624),(1753,9187518990734614405257),(1754,1261074419674193925),(1755,1017913033534840980),(1756,8338887687554022391942),(1757,136352864600105),(1758,16644636840),(1759,1144052310102196423),(1760,207266465685557),(1761,8302030245798761267240),(1762,846777897163325574),(1763,7933050310181522538548),(1764,9150598491986426708088),(1766,63473212966838806133918459002341507116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272413583db1b25 0x4003c1af16ea 0xac3b582ed0a62 0x23dc0e587f519c6) (w 0x601585d50ed6 0x5c40b941cb8a42 0x1fd40e587d7012e 0x14e2015c02b0ed6)) (q (w 0x2792000c02b0002 0x2404015c6f10b56 0x5ce27281718932 0x1a620e5c0e7181d) (w 0x281412186d71926 0x2b4437c86b912be 0x7de51386f11162 0x82e26d84311201))) (q (q (w 0x1862121c4b30085 0x144a13cc4810a8e 0x31fc60b4293880e 0xb9217dc46f05cb) (w 0x139444f813f15f2 0x4667880285cb 0x1fec4e98804860b 0xd660008803179e)) (q (w 0x248a180c4e30601 0x2f3c40143638002 0x20043fd438b8002 0x2414287438b8716) (w 0x175c40284ab0e46 0x1fda1cfc0011006 0x1fec1cf83fb87f6 0xe2c3fc80011006)))) (q (q (q (w 0x4f456b833e873f 0xfec3fc4407926e 0xfee00088030716 0x2b1c1f58813080d) (w 0x12ac56883cf15b2 0x1dac1cf87f10ffe 0x23f439286a50d72 0x1c8c482871d1162)) (q (w 0x200c3fd83fb0bae 0x1f4a1cfc8050002 0x1f1c40243fb8406 0x24a40728c80880f) (w 0xc1400088030f32 0xe2c3fc8359100e 0x4f41814305873e 0x50464d43038676))) (q (q (w 0xe2e3a5830486b3 0x440184150f31 0x173c5cf439f860a 0x10dc24d87fd0e2e) (w 0xe7c59f85f30846 0x2943fb80390716 0xc1400088030ff2 0xe420d87988073)) (q (w 0xe60008803060a 0x13c2648c470e25 0x24a437b8361154a 0x2943fb8ccf0f32) (w 0xc1400088030ff2 0x302c56040398072 0xe2e2eb87250d72 0x1e6201cc039100d))))) (q (q (q (q (w 0x200c01c83051876 0x440189290002 0x10761e18c34873f 0x107e000848b1005) (w 0x8cc45285850219 0x3341ff82f1054e 0x46404f893f0302 0x5bc59f8713010a)) (q (w 0x149420f84cd098a 0x1404000815b03ae 0x201c01c85d1060a 0x2141c5876a810b) (w 0x440187f10ffe 0xfec44d4085873e 0xe415187991252 0x2143a780011006))) (q (q (w 0x74c5cb4085900a 0x2a4556410d860a 0x1ea40868363031e 0xe42e883050a02) (w 0xe60428133100e 0x1e2400084071005 0xd741d340398072 0x1e6437b83050836)) (q (w 0x1a12042c0011006 0x30ec1e2804f1b8e 0x2943fc85d317c2 0x1e6429880850fee) (w 0xc140008803199e 0x200c49480390c02 0x10e438940398002 0x1fdc68881770e42)))) (q (q (q (w 0xdfc1c387f9014a 0x200c66787990706 0x24a401c83050002 0xfb2000c0011006) (w 0x17bc5d3851304ae 0xcec35582771016 0x1c8c35c88d5120a 0xe655c87250e36)) (q (w 0xc0a027c1030139 0x2162eb87250d72 0x185a04ec0630759 0x2132086c5cf0be6) (w 0x52c325416f895a 0x288c0d38029028e 0xbc20ebc2ad179a 0x5ee0bc817b0122))) (q (q (w 0x19dc32881490211 0x228a084c02903e2 0xfc46e64233928a 0xce213bc8910c0a) (w 0x1ac439b8605030a 0x1a444a8863b11aa 0xc0e0a98224830b 0x2132182c2b517e1)) (q (w 0x10721b1c85b036e 0x4541a9438b8a0a 0x3fc0ee439f824e 0xfb62ba884083bb) (w 0xffe60289cd1121 0x63e2e88505031d 0xd4a203c4c9124d 0x25c45c8841f811a)))))) (q (q (q (q (q (w 0xf2c0a08c228847 0x5a4217842d004a 0x2f0c53e81630a2a 0x197425680f913ae) (w 0x241438e88fd0e4a 0x2bb2216c5d70e46 0x12cc356442f831e 0x175c4a187490642)) (q (w 0x1dcc00187748863 0x2174052884e8007 0x1e4c052879088db 0x2bcc052876c890b) (w 0x214c05288448917 0xde01b8780895b 0x12ee25584b30f21 0x2112269c02f0781))) (q (q (w 0x179c6ac452181fe 0x6bc36e85348a53 0x150610085398a62 0x74c265811d088d) (w 0x280c675829c888f 0x7346b68995164a 0x286430d85310b96 0xb3c16681c08a8b)) (q (w 0x16141f183df035e 0x3bc1a245478a5e 0x11246708adb0f72 0x23f41df890503c2) (w 0x10ac35886b30d6e 0x215c5ba41e18956 0x296c5f78361059e 0xe3c6618224868b)))) (q (q (q (w 0x129e2538340844b 0x269a2afc30b1141 0x14c4685870706d6 0xdee1bd8a108acf) (w 0x164e2f9843f0765 0x1fb22cac5851181 0x3c09845a3911e 0x272413582010772)) (q (w 0x14c42e58b75035e 0xda61b480128263 0x15e42d7c5ad1679 0x18ec39a85350586) (w 0x255436d896103d6 0xc5c07f842b089a 0x1da41508abc8b7b 0xecc12485768543))) (q (q (w 0x189e14f8abc8c2f 0x165231bc09910cd 0x11ba321c8c107be 0x15741a9464b9452) (w 0x1704661464d97aa 0xe2427f895d08f2 0x194618d868c8c9f 0x322d7c5af0585)) (q (w 0x58c44985ab149e 0x1be432e88f318fe 0x143c37788a715f2 0x361c1b886c68cc3) (w 0x35d20afc0ed02be 0x36145d643718966 0x16f41cc8a7a8ce3 0xc5c2988ca50f06))))) (q (q (q (q (w 0x5921ccc1b7107e 0x229c32d88e1183a 0x1a5c25a84a51152 0x3fc451888b0d22) (w 0x6dc18b842b028a 0x594652878282cb 0xe641cb887d0a7a 0x172c472885d0002)) (q (w 0x1d414f85708733 0x296c1758783107e 0x16f642e83990fde 0x36fc0df80e70765) (w 0x1b241de83e30f42 0xb3c4e4871f0a5e 0x6bc2bc82c9059a 0x21740db844316ea))) (q (q (w 0x16f452d83990fde 0x188a33bc1f30a62 0x2e2c1f78467056a 0x229c3a888391276) (w 0x113436d86d30cba 0x10ac002853d0736 0x15c6084467828a 0x14c447d85530512)) (q (w 0x62c0ab863280af 0xdfc1a989b9087e 0x119c0758057070e 0xd541af8a730f42) (w 0x14c40f98cc10cee 0xe643f7887d0b96 0x296c175878310ba 0x6ba0abc5bd072e)))) (q (q (q (w 0x194a0c5c1eb06aa 0x5940a2850911b6 0x217443e853d0f06 0xe643f781570002) (w 0x914321813082cb 0x2172098c5310a8a 0x35a2144cd791132 0x15140d78535048a)) (q (w 0xab416081eb0a62 0x119c659869088cf 0x4c4000885d062e 0x55c0b2828910d2) (w 0x110c42e81b70732 0x55e30f8a188263 0x1e0a039c0730ec1 0x29e43f78ca5115a))) (q (q (w 0xa2620785d882cb 0x1b121ccc90b1145 0x20fc0b28001151a 0x36cc10a8c1082cb) (w 0x7cc2f081ab0fa6 0x172c09881650706 0xae408b82d68263 0x213c1488bee82cb)) (q (w 0x142653c84678262 0x5742a2c2ef14b5 0x2a3428487ee8b7b 0x176627d8d168a13) (w 0x111e17784470159 0x3ac44283171445 0x188e2848001055a 0x172c5128bf50f05))))))) (q (q (q (q (q (q (w 0x418b894910ba 0x213c31188850a12 0x111c50c46338262 0x116c2e0863314b6) (w 0x55c28585090c46 0x264a223c131109e 0x1426442861f063a 0x4c442787ef1ae6)) (q (w 0x1ca311c885093a 0x8c43c18509018e 0x23ec2018623144a 0x99459289950b42) (w 0x15e42978585048a 0x14c40f98a5b0a6a 0x119c41f82910b96 0x111c1ee8131109e))) (q (q (w 0x3dc4c940739432 0x2a343c180010c3e 0x14d42bc8623144a 0x213c14885cb0a62) (w 0x286403984470262 0x1ce0988291035e 0x2fd2098c57b12ad 0xfa41e641f3862e)) (q (w 0x139451689870faa 0x1a8c50389051132 0x21e407f80050016 0x58a005c0f703e6) (w 0x2ea20f9c1451b06 0x2c0f94231862e 0xf40da868c8017 0x200465d41b5800a)))) (q (q (q (w 0x2c546800083e7 0x1a9414d81088523 0x7ce20781f28213 0xc5c57b43cd8ee2) (w 0x1dc41d0874687bb 0x1dcc202840f0826 0x15341eb83ae8743 0xe844c343e9875a)) (q (w 0x2a3400083dd0df2 0xf7618b81d68743 0x69c5768133031d 0x142c1568a2301d6) (w 0xf740cc8435062e 0x1dcc3ba85f70c3e 0x41768db10a16 0x36c41d0821f05d2))) (q (q (w 0xd2a1d0c2ed043e 0x267c396820311aa 0xb021a5c5e71426 0x18ec19c87050212) (w 0x21ea084c2ad0d72 0x17ec44886a90af6 0x42439b87450d9a 0x14f421485c10696)) (q (w 0x66c2f382ad000a 0x11944654109862e 0x1cb429686a50e22 0x284c1a58a950e6e) (w 0x42422d849d0996 0x66c07585e7055a 0x243a084c001062e 0x25744a48c070986))))) (q (q (q (q (w 0x3ac0848775086a 0x18dc03983170336 0xe843bb85db0c36 0xba43bd87730002) (w 0x296c10f85cb05da 0xe8654e80728213 0x1ca201cca50eed 0xed60848001076a)) (q (w 0x11d41da8ca50ee9 0xed654684030b96 0x12ac18b837b0d29 0xdec3588bd086f7) (w 0xc5c25585ff0b4e 0xb040c584488807 0x1cdc399863b1226 0x12ac15683170806))) (q (q (w 0x2a3400081090856 0xed465287810eea 0x1e021dac4690317 0x2201c1090956) (w 0x4cc0d34447937e 0xe44206851b0d12 0x1f4c2a582830b36 0x172c2988d231ada)) (q (w 0x111c50c8001055a 0x424221819b01d6 0xc5c0c5849d03c6 0x18dc2fa87630002) (w 0xab408484030eee 0x1ca0c5c3b50002 0x1ddc0c5828394a6 0x26bc000418b8806)))) (q (q (q (w 0x1b6c3e54391876a 0x17f42bc85ab15ee 0x62c18b83911832 0x1e0408483b50002) (w 0x54c1a94109994a 0xbbc1a289bc8317 0xe46084876914b6 0x7fc167868f1929)) (q (w 0x14c45ba8535141e 0x151c1228ca6876b 0x14c42e5829d076a 0x7344ca8056876b) (w 0x149202bc5310b96 0xe8c0dd890f092a 0x2dd41bf875306be 0x151c0898b1306a6))) (q (q (w 0x330402b824519e2 0x14c408485cb076a 0x1444de405794b6 0x14c40ea82a10eea) (w 0xc743b181090ed2 0x1ddc1c8860100ae 0x1d8c18b80010612 0x1ddc1418781063a)) (q (w 0x15e08489c480a3 0x18f44c88b930d5d 0x14402b81ab0eea 0x1ddc08487690baa) (w 0xb7c18282e280a3 0x16840e64057800a 0x6ac1144113848a 0x1abc45488cd10a2)))))) (q (q (q (q (q (w 0xbac000863717a2 0x1443f1829f14b6 0xab411042a18212 0x62e0c5878a8443) (w 0x27dc2c782071029 0x22a44a888910c0a 0x1cdc3a280d10ad2 0x2c3c51a86af0d62)) (q (w 0x1414f8cdd0442 0xc5c0cd82ad0bce 0x2b40e98034860b 0x12742988a190a6a) (w 0x179c59e85fd0af2 0x18dc1758001062e 0xb046318246806b 0x18ec46a88cb13ee))) (q (q (w 0xd439b872d0d4a 0xc5c0cd80eb060a 0x296c1758001055a 0x18dc002853d0bce) (w 0xd608480510542 0x27dc16f80d11515 0x14615680050bd6 0xd615080350505)) (q (w 0x14c42e58a61000d 0xaf2068c361000f 0x160c66542478492 0x6bc4e482f714c2) (w 0x172c2988cb716ea 0x62c0a8878a8507 0x3342c182608317 0xafc2a242a199b6)))) (q (q (q (w 0xf343ba42f78212 0x231c3b94305806a 0x4243b4829f068a 0xbdc0008305006a) (w 0x10dc6c642f78eea 0x9861328260860b 0x172c530852f04d1 0x91c37e42698a62)) (q (w 0x176c30f8541048f 0x172c0d7836d0dc6 0x2dc4298850b0212 0x30521bfc015006a) (w 0xb04039869111aa 0x325437e82ad062e 0x9240fe82bd0002 0xd45b885310b96))) (q (q (w 0x80215ec1eb002a 0x172c1bf82bd14c2 0x326430742bd8212 0x28e40d7437f8b32) (w 0xe8e54f8ab28723 0xed62e587651675 0x23ec58a81d100b5 0x14c42e58a9f070e)) (q (w 0x14d40f5898c80b7 0x1cdc60c8579079b 0xd4c68d849d1772 0xd942ca826100b6) (w 0xab418b800706be 0x465b86110c16 0x9a4530861f038a 0x4242e58a1914b6))))) (q (q (q (q (w 0x2dc429882f70a16 0x25446134007806a 0xd042bc86b10a6a 0x16e68f87550b52) (w 0x2262130cbb90e1e 0x98415081d10976 0x4240008c0d062e 0xf941de8b710b0e)) (q (w 0xd428583b91346 0x2a7c15e8a610a62 0x172c0038765001e 0x2dc429882f70212) (w 0x2cac17b4007806a 0x1442bc8a3484c3 0x7bc0f688a90a6a 0x2f3451186af03d6))) (q (q (w 0xab418b829f19ba 0x215429882610002 0x1e08480070fc2 0x46c5c48b650305) (w 0x2712028c2eb1722 0x7b608480070356 0x62c49f800f02b1 0x18440e289a300b6)) (q (w 0x296c65b8a190b0e 0x142c2988b710356 0x1c2c620807303c6 0x7b418b833b0d6a) (w 0x1c01a81090002 0x1c59581ec800f 0x20f42b28db0800f 0x1c08481ab14b6)))) (q (q (q (w 0xd9c00a824680b7 0x159c14183b50a82 0x172c530836301a2 0x2dc429880070212) (w 0x1c3c0805b006a 0x1e01a850b02ae 0xd60e880510001 0x1a028ca8d0355)) (q (w 0x229c470405b95c6 0x35cc21986af095e 0xc6c2be86311322 0x79400281b5007a) (w 0x19c03681451706 0x341138b6a81a3 0x1a9432e862f02c6 0x19c06886f90d72))) (q (q (w 0xa7c0a2800500da 0xc6c37c81b480cf 0x19c0b381b30cba 0x16c3ef884703ca) (w 0x2a34003853d028a 0xc1a02dc001072e 0xd7c12881af059a 0x39c06e8af31b6e)) (q (w 0x166430586130b26 0xae429887bb0c1e 0x1bec2a983fd0c3e 0x2b1a033c5311982) (w 0x19c1d1840501a6 0x21043f0853116e2 0x2864546850b00b6 0x41b185cb0bc2)))))))) (q (q (q (q (q (q (q (w 0x161c60d854a80b7 0x1abc45488d50c0a 0x1cc2f38531145e 0x1c42887e114a6) (w 0x19e1b185cb151a 0xd8a068cced162d 0x1cc02d80670c4e 0x318c6b040dd8002)) (q (w 0x22a446a88b105be 0x1419c86af0d62 0x2a743ef40e78bce 0x19c1b18a8d01ba) (w 0x376039800100b6 0x194c352893b12d1 0x12437386af0e5a 0x42621581451716))) (q (q (w 0x5142b882271135 0x24ec02b4157853e 0x186c0ab87e280af 0x1c02d806701ba) (w 0x16e0008a19151a 0x1eb42d0828d0191 0x4028805a80cf 0x16e68f889a80a3)) (q (w 0x351206ec31d11b1 0x55e20d84151232 0x6ce1c38a9f0759 0x1fb2009c013078d) (w 0xd1402841b5989e 0x17c1f440518002 0x4ac34d41d180aa 0x187a0f6cd8f06a6)))) (q (q (q (w 0x286422d82cb0c1e 0x7be29885cb0bc2 0x89e23082cf035d 0x89c1b386fd0c3d) (w 0x14c433781ef0b8a 0x7b42e585e11432 0x296c68b8226848f 0x7b4123838d086e)) (q (w 0x14c40f7854a84c3 0x7b4123806304c2 0xb3c29c41ed8b96 0x35b421b824508b6) (w 0x36e41c680631a2e 0x89c0f18d8f0a62 0x185c29c41ef94b6 0x296c22d82cf0596))) (q (q (w 0x179c06e8792848f 0x3740a2805a81bb 0x4f402d40b18162 0x36dc15480b103aa) (w 0x149412385c508aa 0x8641fc85870406 0x19bc47d8bdf0786 0x18dc03981ef078a)) (q (w 0xd9c6048a9f14a6 0x14c46dc8a5b044e 0x142c6c780070b96 0x16e0f681e3151a) (w 0x1e4a073c29f01cd 0x16c00041ed863a 0xecc1268b2080b7 0xd4c3b282b9039a))))) (q (q (q (q (w 0x2c20f7c5310b96 0x161c54f80070552 0x2c62e5853117da 0xb8435287451505) (w 0x36dc15580dd027a 0x35b42c382030162 0x25740f7821917da 0x272422984571a2e)) (q (w 0x147403985310ace 0x2a3400385cb0c36 0x18dc26584c90986 0x5c69440b18a16) (w 0x2c60588a1881bb 0xf8c52141ef8452 0xb241bf86fd086e 0x1e3a10cc53103fa))) (q (q (w 0x15e42b285a306e2 0x172c3b282190a6a 0x8665b8853103c6 0x10d41a982b9173d) (w 0x1844305821914ba 0x2a342e581ef16e2 0x159c058861f126a 0x28043c341ef9432)) (q (w 0x7bc3f187dd0fda 0x16c52d8a8d0162 0x345a0f7c00100a2 0x28644e4861f196e) (w 0x7bc26384cf0a62 0x144000805b0162 0x1d4c26280dc80b7 0x6406e40b1899a)))) (q (q (q (w 0x9bc52983a081bb 0x7da0f7c7df0fc2 0x7bc3f181f78956 0x1f743ef87e104de) (w 0x7be00380050fce 0x2a34028805b0aca 0x78419f42198002 0x20cc418882f053e)) (q (w 0x7bc00383630432 0x4546805100b6 0x4241b7829c83c3 0x86441b8831105e) (w 0x7bc0f08a5306c6 0x1c02d80510b96 0x11e2084c001151a 0x261430741e19986))) (q (q (w 0xda40d741ef88e6 0x63c3c5821983fe 0xe3c0f74227996e 0x2cec30881e1044e) (w 0x1c0f1815d0b96 0x7862988a19151a 0xecc3068dbf0399 0xd4c34482b9087a)) (q (w 0x28640f189330432 0x30242e58a8d0c9e 0x9340e641ef8a62 0xef41d98dbf0aee) (w 0x14c41a98c950572 0x16120e6c5cb053a 0x86429a83bd0226 0x7bc23981cd03fe)))))) (q (q (q (q (q (w 0x187c14e864f1812 0x2a342e5853103c2 0x402d80511432 0x4f40b340518212) (w 0x426298839080b7 0x16c42d58b4105bd 0x7360778c648227 0x4a0f0c00503ed)) (q (w 0x128c5c04013802e 0x163c5d0401789b6 0x3bc07e8b5c83df 0x7fe18a8d9483ef) (w 0x288a10cc30b0c55 0x2b144fa42278616 0x142114c13d09d6 0x16f2123c00703fe))) (q (q (w 0x9860038051057e 0xfe4592896701b9 0x79c6d98215075e 0xe0c0d58acf0fa6) (w 0x3fc3ed41ab94b6 0x210c005884083cf 0x126c24e813d03ce 0xd541b0843f0396)) (q (w 0x6ac2e589c901ba 0x2cec308860b17b6 0x28641778c810a62 0x57452d8051057e) (w 0x1ec45ba400b800e 0xbbc6d9800b06be 0x14415f800702ba 0x2e50c861f14b6)))) (q (q (q (w 0x14418b8bf5000d 0x21020e5c00b0132 0x14418b81cb0732 0x72e0058099000e) (w 0x66c07584071b49 0x2645298073062e 0x6ac0e580510016 0x6ae686846a8017)) (q (w 0x2854672867d13bd 0x25740f185cb1aae 0x3840c141cb886a 0x183c3088a5d129a) (w 0x14c42b38b711432 0x5545fe4183886a 0x172c008800f0ce2 0x79e21a800702ba))) (q (q (w 0x142c50c81830c3d 0x160414a82888307 0xc4c1858005126e 0x9a609e8006842b) (w 0x1ee424f8da70429 0x254437c88a3144e 0x9a40b186550cba 0x213407f8b710b0e)) (q (w 0x14441e88790306 0x2b1a0c1c00b000e 0x295c00342159a0e 0x62134c18300a2) (w 0xd4c06d855d099e 0x290c1f18b7c84df 0x6c06d8d1718b2 0x344420081e304de))))) (q (q (q (q (w 0x6e6918531086a 0x160c30782bb0455 0xf342988c950c3e 0x14415686d1087a) (w 0x14c43db8d230016 0x1d5c0ac80c681b7 0x129c13282a3018f 0x142c4f88585081e)) (q (w 0xcc2bc882f0b0e 0x6bc0848535141e 0x14c4028831703f6 0x31a0acc00b16e2) (w 0xf6c14782a3046a 0x14bc20784a70212 0x161c2988579192a 0x348c005882f16e2))) (q (q (w 0x56406d85dd079a 0x142c1568d230036 0x60c028831704d2 0x5742a28b710a62) (w 0x91c0038051057e 0x2b744468a2a818f 0x14041ff807281b7 0x14400381cb09b2)) (q (w 0x60e18b819a82b3 0x79c00d822504dd 0x6e29885cb086a 0x32dc00d83991085) (w 0xc5c3ca87bf000e 0x228a00dc63700a2 0x6162f38317030a 0x15741778d230699)))) (q (q (q (w 0x210c0f38abf16fa 0x1cc1a5849d030a 0x1efc3ca83170036 0xab415f815d0b96) (w 0x14c40288637000e 0x4240f58bcc8037 0x2c02882ad192a 0x80c4ce400b8a62)) (q (w 0xcc2bc8cab0bf6 0x7ec0d781090a6a 0xab418b81590016 0x1cc2f3853100a2) (w 0x6c52d82ef14a6 0x1c0ae80c70c6e 0x2e1238051057e 0x14400dc13d0361))) (q (q (w 0x2c42d8051800e 0x1ce6c381668017 0x1fb2063c21f04c1 0x1c00580c70522) (w 0x20d2003c0510c6e 0x2005c0071796 0xd546a8405185d2 0x42618b8a96818f)) (q (w 0x22ac54c41598002 0x2ffa0c2c2ad02c2 0x55a0cdc33b123a 0x5dc4f983b10872) (w 0x294c3f741cb86c2 0x17c2112c7e303cf 0x2d645308395001e 0xd84003845d0b72))))))) (q (q (q (q (q (q (w 0x15cc496422b8cce 0x1f7c3d2822b01d6 0x19fc0db422b88c6 0x9860038d34848f) (w 0x356a134c0071a6d 0x13f420e426f9b86 0x1f72141c0070b92 0x13943f142898aae)) (q (w 0xa464768000851b 0x1d9c1ec83851a25 0xd7421a8aed08b2 0xa8608e898e853b) (w 0x10ac45888fd020d 0x10540bb8b98820f 0x1da154cdbd0836 0x1faa03bc20d041e))) (q (q (w 0x363c10042bb99a2 0xc42c184c90d82 0x14c41d885331392 0x3344154836117de) (w 0x9fc66842bd8fd6 0x13ac01c427f8fc2 0xec46858b568073 0x116421c85c1074e)) (q (w 0xaf46de42c986c2 0x2f5c4ba86c0857b 0x2f4a165c435180e 0xd74165845900aa) (w 0x25942e88b9916ee 0x25b2165c967086a 0x1e2166c787036a 0x9ec18883f11962)))) (q (q (q (w 0x23544fb8ba91122 0x1c6c352863b11fa 0x2e1418f87250e3a 0xbc404640798bae) (w 0x54007812f03a6 0x2dbc5f98768802b 0x1f8c3f08787002a 0x17541118a9d0436)) (q (w 0x5615f84430bce 0x2360038bcb0fc9 0x2a0200ac0150fd6 0x22a4051412f827a) (w 0xc6c32a8653094a 0x4bc0f28163105a 0x46c3b480a3827a 0x1f640468001059a))) (q (q (w 0x23600387e501d6 0x409481b51501 0x4be075813d0362 0x4bc3b481091259) (w 0x86e3ef80eb025f 0x1f92174c91f0001 0x2143f580070146 0x86c07587e70fb2)) (q (w 0x1e404687ea8147 0x402080150fba 0x28c3b4811b16de 0x1f9c3ec821b059a) (w 0x46c0ac401581d6 0x1e1a046c0eb00f3 0x2363f5808d0f8e 0x17fc12f80271769))))) (q (q (q (q (w 0x51c59681a9089e 0x22a433288fd1162 0x17ac35786b1034e 0x288419d85ad0b56) (w 0xcd436087e30082 0x447b810f023e 0x1fbc07587e70fb2 0x23400387e50baa)) (q (w 0x1e1c25c8015036a 0x1e407581b5152e 0x12ac416402781d6 0x1e652987ea8083) (w 0x1fbc3f387d9010a 0x9c3b480410fc6 0x2013c0eb002a 0x6d418b80418252))) (q (q (w 0x9c09787de811b 0x1dc537402781d6 0x22c456880a3905a 0x145437c86f10d4a) (w 0x1c3f287e70fb2 0x1fb43ef84ab12be 0x11400f8640825f 0x6940b1816901aa)) (q (w 0x11632e866b0352 0x1b6c39b89e31651 0x1e1c0da8cf9008a 0x5743f684ab0fb2) (w 0x24dc35b8c92808b 0x257c1a484870cb6 0x324c34640d58956 0x2b4437c895f15d2)))) (q (q (q (w 0x7220acc4ab0e6e 0x61c055813b0cda 0x198c3468be50d5e 0x3bc574881302b2) (w 0x1cdc5848ad101aa 0x12ac4af86db0df2 0x1a9457280a28157 0x664055c0ab0d72)) (q (w 0x4bc2048413008a 0x1f943f387d904c2 0x12ac4af83c9000e 0x70a022c7df0fda) (w 0x169428a412f8956 0x1adc45889050bfe 0x566255833b0d62 0x5640da83170069))) (q (q (w 0x1fb4255822d0e9a 0x11401ac7df0ed2 0x56647b8abe808b 0x1f7404d840f1219) (w 0x1e1c14e84d90966 0x24b43b3811d14ba 0x3ac22183bd0a16 0x11421a8c07011a)) (q (w 0xa5415841878fda 0x1ae431d83411b22 0x2c2c37c806f00d2 0x16cc20784d90a26) (w 0x1c3f387d90fba 0x18d4358871880d3 0xd745be849d034b 0x23407583b900d2)))))) (q (q (q (q (q (w 0xb2a034c435180e 0x289c3f787dd070a 0x1adc46a89051806 0x1364259833b0d5e) (w 0x4a45bd8ad30f0e 0x1da403480010256 0x10d4603808d030e 0x1f943f687a5008a)) (q (w 0xefc45b4045800e 0x1da419d87e10d66 0x110c075808d125a 0x30dc3ec804280d3) (w 0x2be417d40438fc2 0x1be4377865d114e 0x5145c187e70086 0x1f8400387e50792))) (q (q (w 0x1143f087ed09ca 0x301c2dc8a608087 0x1a400080430ed2 0x117a021c7ed008a) (w 0x23659180698852 0x19544a883671aa1 0x2c0c6c380fb138e 0x1f9c3ec83b70d8e)) (q (w 0x1a444441298792 0x2bd4267808d0252 0x1c3f289890fba 0x236250820a80d3) (w 0x1b1c5818d87138d 0x13841494187876e 0x1b1c0c380728393 0x1cd432e89050392)))) (q (q (q (w 0x1f6457a80690e6e 0xdcc04683c90fce 0x1c3f289890fba 0x58c0af816680d3) (w 0x1cc09c812880e7 0x197445886ef0392 0x1a437386df114e 0x26243ee8373011a)) (q (w 0x1f941e487e70fb2 0x7c5234069800e 0x6a40a1813917c6 0x19a40b18169186e) (w 0x18d404d86550de2 0x1c62039c4b301ee 0x3ac45b865b0d6e 0x1f64039878700d2))) (q (q (w 0x1a618b83c90fce 0x23618b84b30349 0x4a6267836708c1 0x1da40468787023a) (w 0xc5c0b9406980d2 0x17a426d8a4e811b 0x3c4080808d182e 0x1c3f287e70966)) (q (w 0x2340948786811b 0x1f8403483c901d6 0x10e02287ed0086 0x10c3ef8a3d0fd9) (w 0x2021c0450fc2 0x9843ee40458236 0x141c23c89eb00d3 0x2363d2818f1732))))) (q (q (q (q (w 0x2b4428783eb01a9 0xf2c47e88b10df2 0x58c10a86550cba 0x1f6404681330fb6) (w 0x1fba06ac4ab0fce 0x1fb2078c0d50386 0xf4c16e4101804e 0x4c4170411b8bce)) (q (w 0x46c3f7808d0266 0x22c456c8ad100ee 0x1be437886b90d4a 0x1c3f287e70fb2) (w 0x12ac07887b90956 0x46e2ea815881e3 0x4a6205857b142d 0x1da4255811b062e))) (q (q (w 0x3c63f6804301e2 0x46e3f6812f0fbd 0x171c381852d0a85 0x162c03b80e10d42) (w 0x257c0f281550146 0xcbc1b7813302ba 0x120c28285f312ce 0x1f9c3ec89651732)) (q (w 0x28e2e680070fca 0x10ec5cc83e70155 0x23406a80f90146 0x46c3f7895f006a) (w 0x1f7c25580f100d2 0x1f943f687e70fb2 0x352201ac043000e 0x9a2021c3c30a0a)))) (q (q (q (w 0xd608080350ab6 0x2982034c2b90001 0x1da418488f7124a 0x1754325814502e2) (w 0x1c3f287dd06e6 0x35fc475408d8002 0x28e00085d511ee 0x2ae651815f1139)) (q (w 0x3562f484a113cd 0x232070c4ab0db1 0x1394051849d0456 0x1982046ca3d0fbe) (w 0x90c272864b06f2 0x1f640468769028a 0x1c9a046c0070fca 0x1b7c3ee88b10922))) (q (q (w 0x12bc60b846f0156 0x1f943f387d9093a 0x3b406a82bf000e 0x28e18b8ca301f6) (w 0x4fc0518b511789 0x139407087df062e 0x28c11587688147 0x2ae272808d01c2)) (q (w 0x2ac3ee837302e5 0x23418b80070fca 0x2ac25981d68157 0x23418b80e10146) (w 0x40401a87e109ca 0xb3c11f408d8fda 0xc9c00040a38476 0x35617580008157))))))))) (q (q (q (q (q (q (q (q (w 0x2070c2d10001 0xb4c00040f185aa 0x46e09180008203 0x2091c2d70001) (w 0xafc096412f85b2 0x43e0878000825b 0x208bc1170001 0x4ac000411f823e)) (q (w 0x4c616780008257 0x209cc2e70001 0xc940004143856e 0x57e0fc800082b3) (w 0xbba0b8c1fd0001 0xafc1794173857e 0x6a615f82f0830f 0xcaa0e1c2bf0401))) (q (q (w 0xafc19441c9857e 0x7e64d9800083af 0x20fec6cb0001 0x2a84000420194c2) (w 0x85655480008417 0x210dcaa30001 0x2f74000422b954e 0x90e5998000845b)) (q (w 0x212fc2bf1381 0x24000426191be 0xa4e2a880008013 0x214ecb390001) (w 0x30cc00042b19622 0xae615f8a40856f 0x2165cc7b0001 0x330400042cd968e)))) (q (q (q (w 0xb4615f8d30859f 0x6e2169cafd0001 0xafc4d041b9857e 0xb5e58c800085ab) (w 0x216cc93d0001 0x36dc00042e79b72 0xbbe384800085d7 0x2178c2bf0a7d)) (q (w 0xafc13342f39b8a 0xbde573800084cf 0x201bc0370001 0xafc0bd42fb8846) (w 0x5960b2800082f7 0x297a000c0a30001 0x94011844d0b62 0x212c0038844804b))) (q (q (w 0xafe0a681b08147 0xb1a188c5310f81 0x18ec38e8105005a 0x133c06e402d8e4a) (w 0x29a420e431f898e 0x15643f04197832e 0x1c2ac8852864b 0x179c4be43278fc2)) (q (w 0x83414a89208653 0xcae6d1898e852b 0x48a1a2c4151a59 0x14aa0acc14302b2) (w 0x135c6368a891942 0xb9c2e0898e8697 0xe9c1d880590562 0xc3c32842b185ae))))) (q (q (q (q (w 0x11dc2e08bda861f 0x4a21a6c3830ba6 0x156c41d4371895e 0x265c0b0437390b2) (w 0x1d2434b865b027a 0x33ba1bfc83b055a 0xea45188055103a 0x45c1308825070a)) (q (w 0x20ec1ec888106fe 0xdfe22b80eb10b2 0x5844378bf90ca5 0xf045188055103a) (w 0xe36032813d0f9a 0xbc1c68185022d 0xfdc1d4813d00ca 0x115c1bf872b13d6))) (q (q (w 0x216441d87cd01d6 0x1e741b981858912 0x12241ec872a86e7 0x12cc5a6898286ff) (w 0xdf41bf865e871b 0x173c661437f875a 0xc742fe438f8a62 0xe8621a89648723)) (q (w 0x16ba090c1210d35 0xd3a1d9c9511162 0x55c1d382f1005e 0xd840e58b790872) (w 0xeea0abc17713e6 0x2dda1a7cbd5022a 0x35c0aa43b5963e 0x646cf847e8777)))) (q (q (q (w 0x6632f84c90986 0x263c1d48b9b09a5 0x27ac27f843506c2 0x130c0f180dd068a) (w 0x6600c865f0992 0x2121dec5551089 0x167456743c5908e 0xf362dd80f0878f)) (q (w 0x14ea1e9c4850f39 0xc9c42c43e582be 0xa4c4e181f8864f 0x17842db885b1796) (w 0xc9c176833510ba 0x187c42c800710a6 0x7e642c88ef0c02 0x7e442c892b1449))) (q (q (w 0xc9e07583cc83f3 0x1c42981f90649 0x2d9417941f990b2 0x1f8468e81f885e7) (w 0xe601c85d6864b 0x602080c0690201 0x7b442d43e7808a 0xc94184822d008a)) (q (w 0x7b448b81f883db 0x8b41478240845b 0x8b614989c302be 0x1f844c887b303f1) (w 0x23220f6c1ed045a 0x8b633381e316b2 0x26a149c3d909a9 0xc9619084e5121a)))))) (q (q (q (q (q (w 0xeb41ed83f50025 0x10dc2e083610a66 0x8b433381e316b2 0x132448c8380845b) (w 0x2044f9836102ee 0x8b44dd866706a6 0xea424482928703 0x2040a9838508f2)) (q (w 0x5fc060823e87b7 0x30c0fa80a6847f 0xccc18382a50476 0x72420e823f02ea) (w 0x123c24685c30c42 0x109c17e89c90912 0xa4c030806300ba 0x34ec1d6893507b2))) (q (q (w 0x82c0f185d519a2 0xe0404081ad131e 0x27cc4dd866706a6 0x1861b0822d0542) (w 0x220444186390719 0x176c20e88650f3a 0x1e741928880814f 0x3ac05381c510ca)) (q (w 0x1884053417583f2 0xbf424481750bc2 0x263c10583f501ba 0xf6c04081ad093a) (w 0x26ec33383530702 0x101403083610542 0xeb411689f307b2 0x26ec33383530102)))) (q (q (q (w 0x2041d88361045a 0x26ec1b0866706a6 0x2e6c1d64061845a 0x10dc0094081870a) (w 0x51452c40138872 0x5d61c383aa814f 0x20920d6c8b11695 0x45414c41c59a96)) (q (w 0x22403e8353022b 0x4fc57884988393 0x1843bf855b10b2 0x7d62658865093a) (w 0x3ac09380db1461 0x132c432811503ea 0x194030877f093a 0x104c684422d8eba))) (q (q (w 0xd8409381c4847f 0x11840e4822d1b3a 0x7160e48361045a 0x7d61b081f508c1) (w 0x2094040823f10b1 0x4540fa80eb024e 0x7141a283f710ca 0x194030877f06c2)) (q (w 0x2061e181c90eba 0x456040831f16f1 0x1641b082d51369 0x367409388250106) (w 0x4540208081063e 0x4542e089f2822b 0x1bfa040c081063e 0x1adc18a8991117e))))) (q (q (q (q (w 0x19407b81690cb6 0x1843bf80810f3a 0xc240a28286822b 0x57c1518a3102ca) (w 0x1dfc3f586ff011e 0x28aa093c06500c2 0x241456e80bf033e 0x1ad435b83bf0c8e)) (q (w 0x67e209829f0d66 0x6840ce86491455 0x191c05f419d8826 0x5a406d86590346) (w 0x104c0cf88bf033a 0x12c420c40bf853e 0x87c17a82d881b7 0x5a467080da833b))) (q (q (w 0x1adc1df890501ea 0x67418489910d66 0x22403e8825019e 0x110c09380bf0eba) (w 0x1e7403288751046 0x454030877f0102 0x220c19488808113 0xe5c156818511a2)) (q (w 0xb5c06b8859086a 0x1e74030877f06c2 0x21642ad865f0102 0xdcc5cd40bf8112) (w 0x197c01780bf06a6 0xe5c04488590ab6 0x22604080610efe 0x78c017812d0561)))) (q (q (q (w 0xd14040806106c2 0xbe044886502ee 0xd8401787430655 0x26a017c08910ca) (w 0x1dfc07b8065150e 0xc8422c849d00c2 0x2043ce84391102 0xbe1b0802f05ae)) (q (w 0x156c130811706a5 0x21bc29880468103 0x5dc1a282b0808f 0x1af2044c36103c6) (w 0x118422c80eb0852 0x1dfc32f885906c2 0xd841d6836f00c2 0x1564023409b805e))) (q (q (w 0x278205fc09b06c2 0x2fc3f583e507c6 0x33e01783610136 0x4095809d1049) (w 0x1914132812302ca 0x26d42e183e30b0a 0xbc1b0815f07ca 0x405f87ea8003)) (q (w 0x138c2c488d68003 0x1adc37c830c813b 0x322400b865b0cba 0x21d44118145116e) (w 0x1e745f7886f0efe 0x33c07580410262 0x432f885900c2 0x2fe67787ea802f))))))) (q (q (q (q (q (q (w 0xeac19b83f90025 0x78c173838717da 0x4e21c85b906c2 0x4c05f815f1369) (w 0xd8400b87a31746 0x2192009c001005e 0x78c00080130396 0xd141d84001805e)) (q (w 0xbc1b0886502ee 0xea44b382928027 0xdfc1dd8a14802f 0x156c2e883850762) (w 0x2fe017806106c2 0x5a039c12900e5 0xd840398859017e 0x21d4030877f1046))) (q (q (w 0x4c2858001005e 0x5e0cc849d1102 0x1ce09f84e516cd 0x4c030877f1102) (w 0x1e7418f83a110b2 0xb9200bc49d002e 0x2724298886f0faa 0x1be432e887506c2)) (q (w 0x216424c86ef114e 0x1843bf80130742 0x17e42d58bc4817f 0x1bc445880bf0af6) (w 0x133c1d088590932 0x5c190879d063e 0x220400980610efe 0xeb200bc49d0002)))) (q (q (q (w 0x21bc04e885906fa 0xbc1b089c90a62 0x220c24e88810026 0xbe267831f002e) (w 0x1cb446a8603008d 0x220c017879d1306 0x4c0008361002e 0x12f2009c09b1102)) (q (w 0x1f3a00bc4f109f2 0xd846a5402f886a 0x175415e8cc50552 0x1f643f38084808f) (w 0x2760b881228137 0x9fc023881f0fc5 0xd41124047998a 0x1f9205fc0470fd6))) (q (q (w 0x2fc3f680070336 0x1e9467284cb036a 0x11c3f580350fc6 0x13fc27d826e817f) (w 0xd43f18435017e 0x1faa01ac0470fd6 0x1fba05fc04704d2 0x6d4291819b0c36)) (q (w 0x1c3f289cb0842 0xd1429140cf8fda 0x1fbc2e4861b083a 0x2fc0678d1f157a) (w 0xd43f080070fda 0x349205fc0470fd6 0x2eac54140d7829a 0xd43f081b503ce))))) (q (q (q (q (w 0x1fb402387eb0996 0x2343f140bf817e 0x2fe02387eb017e 0x1fbc01a873b0fc1) (w 0x36e3f680bf09b2 0x83c35281491899 0xab444889cf0e8a 0x36c3b48291062e)) (q (w 0x1f943ec87ef0bce 0x1f8402387eb000e 0x1fb405f84d9006a 0x345c0138460806b) (w 0xd428184fd1b86 0x2343f187ed017e 0xb22013c0470fd6 0x1f8c01385170a32))) (q (q (w 0x2fc02387eb011a 0x1fac00387e50512 0x1141794027808e 0xcfa01ac1d311ee) (w 0x1f82023c1d51a3e 0x12545cc84ff1862 0x32e43a689cb0142 0x34dc00a81c10376)) (q (w 0xc5c01a8769008e 0x66c3f18309036a 0x14f42aa87eb011a 0x1d1435c80270fbe) (w 0x1fb4601873f0dc2 0x11e29e8cd0802b 0x11c05fc08d0fd5 0xa2c1c98b98808f)))) (q (q (q (w 0x17441c58523117a 0x12e41c840db8a02 0x36e29e80da81eb 0x14f406d861b0575) (w 0x11c3f180150fde 0x3fc063824a81b7 0x1e2063c8b1062e 0x1f8c06d87e1014a)) (q (w 0x1f7c00a87ef008e 0xc5c1194015804e 0x1c59787ea808f 0x1e601387df0956) (w 0x543f280071b79 0x45612a89ec81b7 0x6dc05280790fc5 0x1f7c00387eb0fc2))) (q (q (w 0xe8c5894079804e 0x174c2988973068a 0x174c66b41178706 0xc40ec8426824f) (w 0x2c5c1d6841707f2 0xf5c1d1403186ca 0x49c01886c10366 0xe0c56785d30a62)) (q (w 0x36c03c8031822e 0x1a4a093c0150fca 0x49c01c87ef071e 0x1e41c181170fc6) (w 0x1f9400387eb01b6 0x563ec87e7002a 0x136421d8cc30901 0xc41c185d30a62)))))) (q (q (q (q (q (w 0xdec59a4031802a 0x1c0188dbc80f3 0x36e2e2847a8063 0x1cc2093c0311a69) (w 0x16fc23b85230726 0x13c427c83b68253 0x4b60188cd08257 0x187c0678d1f12f1)) (q (w 0x1f9400a84d90fda 0x1f742ed86010062 0x4b43f585cd024e 0x1fac04682248063) (w 0xa32018c031025a 0xc43f08015014a 0x1f8a067c0270fbe 0x33c3f5808d14a6))) (q (q (w 0x23427b87ee811b 0x5600a80310fc2 0x36f2018c315152d 0x134465408d84d2) (w 0xc5c3e1404d93ee 0xf2c07e8a0c819f 0xd22093c4490896 0xcfa096c4510796)) (q (w 0x1c9435c84df187e 0x175c38e88b115a2 0xfac3f683cf15b2 0x5424e87d90fce) (w 0x22c447e87250d72 0x9c3ef85d70e3a 0x241400a849d0a1e 0x127428a85d70e46)))) (q (q (q (w 0x175c3918905002a 0x30c43b440bf817e 0xc240da8317006a 0x1cfc45886e11426) (w 0x5424e86d50e7a 0x8942f380070fca 0x2fc3f180a50fd6 0xd601387df036e)) (q (w 0x22e2083c107036d 0x5424e81070e7a 0x1f940db85e7072e 0xd427984ed000e) (w 0x2943f5808d044a 0x2fc3f180270fbe 0x1f8408b8cd0804f 0x23405f87e3004e))) (q (q (w 0x10f403e8350806b 0x2a434280d1075e 0x1d340da84c50162 0x1ae44588cb91426) (w 0x147c30287450e7a 0x17342ed85170a3a 0x179c2c480350fd6 0x1f9400a849d0f4a)) (q (w 0x1f8c01387e1022e 0x1f63f6808d017e 0x1f43f78a5305e9 0x2e6203ec0bf0fc6) (w 0x1f8c00a84cd098a 0x26c3f64117817e 0x1f8403e8abf0fd6 0x176a03ec769004e))))) (q (q (q (q (w 0x1f842e68abf015a 0x26e03e80bf004e 0xd604d80350fd5 0x11fc0a88a910d81) (w 0x131408b89eb082a 0x1f405a8035099a 0x2fc3f180270fc2 0x563d28015011a)) (q (w 0x18fa013c30f0255 0x6dc25c842b01f2 0x1cac0038aee806b 0x23627d872a80fb) (w 0x35da04dc0a908f1 0x37042eb40ad8bd2 0x4dc0a08624817f 0x96c33982df01f3))) (q (q (w 0x12ec0b7879e822f 0x5be46e88588293 0x5c62a58c9d0a9d 0x45a0c2c37b109d) (w 0x175c39286a50c76 0x16ac340871c822f 0x225a0cdcb950bae 0x26da0cec8fd1162)) (q (w 0x18ec063419f8706 0x45a063c7250e3a 0x57c00a4117855a 0x6861a385d682bf) (w 0x3c20d1c2410029 0x4020dac10f00d2 0x250423e4101821e 0x5440a98824821f)))) (q (q (q (w 0x72610f8dbc838b 0x520e5c57510d1 0x155c42f407f80fe 0x21ca0f3c00703b3) (w 0x5444ea41f58aae 0x155c3c74151800e 0x47608e878c844b 0x8b619084b30bfd)) (q (w 0x52119c5571075 0x8cc437423d847a 0x8fe07283528467 0x3532120c94f1781) (w 0x1c42940298052 0x155c2b0886e8497 0x1d74052875684ab 0xf14426425b8eb2))) (q (q (w 0x141c06e4269800a 0x186c141426f8a0a 0xa0e2e8838a84ff 0xd32021c5d10085) (w 0x19e40db42878a0e 0x62e0f1818a8513 0x7ba145c1e305cd 0xc5c1d941ef8b22)) (q (w 0x5c62e78170851b 0x9213cc5cf04f1 0x16d4094402581fa 0xa4617680148253) (w 0xa9c00a42998bc6 0x8be11780148543 0x52048c0910029 0x25c00a4095812a)))))))) (q (q (q (q (q (q (w 0x22e0458014812f 0x52043c0870029 0x20c00a407b80f6 0x84e10980148107) (w 0x5210bc2170029 0x23c00a41fb83f6 0x8d611a8014811f 0x5209cc1390029)) (q (w 0x8e400a405180a2 0x8de11b80148473 0x70a00ac23b0029 0x87c0b941c3843e) (w 0x6a610f81a882e7 0x14da10fc56904ed 0x9ac0e1423b82be 0x17820e1c5330a6e))) (q (q (w 0x9de2e6826b8522 0x276a152c0970759 0xc5c37a4285850a 0x21d4003886a854f) (w 0xaee2758c008553 0xee43e68cd31075 0x24bc45742bd8786 0x10246b242c9853e)) (q (w 0x7ec1b2803e85ab 0x23627f808c807f 0x14e06680530191 0xfe41d18b1706a5) (w 0x174c56785310b3a 0x259c5e040c98706 0x98416b870c85b3 0x26241828bc085cb)))) (q (q (q (w 0x259c12042e78082 0x25c42f8383050e 0x7a2120c5630aaa 0x5cc55f42ed8412) (w 0x23c041835285e7 0x11f44a7843d05eb 0x1c0ec883285fb 0x9aa182c86503b3)) (q (w 0xa3c00a426b8b92 0x8561b58214860f 0x47c0b585c5021d 0x386080812f01c2) (w 0x1b92080cb5b16ed 0xea2087c53103f6 0x2f041ae84590526 0x47e1d0843512ce))) (q (q (w 0x47e08f83850101 0xe841ae83a505b1 0xe1402a8b7682d7 0x47c0b582e505b3) (w 0x16dc38a411f8ba2 0x5ae1b085e10562 0x3c2072c0e50191 0x187c2f142e582be)) (q (w 0xc962ac8050861b 0x256c302432b8bc2 0x70e2e081c28667 0xb92080c4350201) (w 0x21a2172c13900d2 0x8f219bc57504d6 0x72a10ec1a3043a 0x219a0e5c5e10b92))))) (q (q (q (q (w 0x72c10480d503d2 0x72e003885f066e 0x210c3ca8b37048d 0x2194075811b008a) (w 0x72c69342098396 0x3c41558274848f 0x72c432815f0272 0x21942b182470412)) (q (w 0x70c22c41cb8396 0x155442f41c386c2 0x1fc04583528413 0x9d60e58850848f) (w 0x1ce219bc9f9076d 0x218c43c4347800a 0x1c9435c83468693 0x7b609c81ec869b))) (q (q (w 0x8e21b7c86b068d 0x1aec20f42398406 0x1e46cd43739362 0x2cc21bdcd050482) (w 0x1a9c625437d8812 0x1c9435c87b906fa 0x1c8c4828813000a 0x1904593869886ff)) (q (w 0x94410813b0dae 0x3fc5f4855f000a 0x357407c82c48277 0xab469f80ff1b6a) (w 0x1c9431d865d000a 0xfa07cc37b0bae 0x4941a98d410232 0x56c04b8d9b016a)))) (q (q (q (w 0x7c207ccd0501f2 0x12d412e835b0d7e 0xa3401682c70fe6 0x18ec38e83171116) (w 0x366a016c0ff0e4a 0xef407c8d3f008e 0x3e642a837e808f 0x155442f807910e1)) (q (w 0x219c0168776824b 0x74c24241f184ea 0xb601685d684bb 0x494146c5550959) (w 0x31244204125808e 0x11e0238125058b 0x7541d784c50151 0x78c21080951396))) (q (q (w 0x49610183068153 0x2b4363857b0bfd 0x74c1f340ad90ee 0x3841478c1e858f) (w 0x25c09c82fb0346 0x57c0f185d11a0a 0x1ae41b740e1808e 0x34fc2aa85d70e4a)) (q (w 0x84c10e40e181c2 0x25c09c82cb047a 0x214c255839c860f 0xc1c69f855510be) (w 0x6b2183c15f03c6 0x175c0d0871d06aa 0x350425c831d0343 0x34140af8363060e)))))) (q (q (q (q (q (w 0xd1a023c0e1008e 0xa3402341ad90c2 0xb1a023c3bd01c2 0x872070c0970272) (w 0x68a031c23d00c6 0x20dc1bf428d812a 0x862183c5d70ac2 0x9cc19d804d04ae)) (q (w 0x353a10cc9f7067e 0x6dc07c4273860e 0x9d43bb40f980f2 0x63c1b48536860f) (w 0x1ba21adc1fb19ea 0x1a941ad4369809a 0x175c3b887250316 0x2d1413985010ac2))) (q (q (w 0xd6e45680470a62 0x283c0dc825306d1 0x74c24e82670a76 0x7ac4f781a101e6) (w 0x1ef418b82310eea 0x2940028363018e 0x339c24286a5055a 0x9cc2eb87250c76)) (q (w 0xd9411f40c786b6 0x1f4c10b8383054a 0x1ddc03c87808373 0x7ee0fd831080f3) (w 0x251c08b8023156d 0x6e403c80ff000a 0xa1c4a780dc8047 0x1e61c1809712ce)))) (q (q (q (w 0x8e0238023018d 0xe5c2eb80f903e1 0xd42011c023018e 0x2ab4068843d03a2) (w 0x3464b98383033e 0x37c1af88bb0915 0x5e41a9853b01c6 0x2c40e9803f04ce)) (q (w 0xb0424280eb03d6 0xab404b81950462 0x14c45ed8363062e 0x11c063802301a2) (w 0x4241b140df83c6 0x38e02381e301a2 0x3ac081825d02f1 0x78c02380d101c6))) (q (q (w 0x1a444548cf5012e 0x173c2a7838701be 0x31c02380230a62 0x85c50d80de81c7) (w 0x37e02380e30406 0x3441cb802d06c5 0x37c3ba81e3008e 0x78c02380c701a2)) (q (w 0x4ba011c023014a 0x14dc01d83df0c8a 0xb6298815f0a6a 0xd540cd40c78272) (w 0x57c29a85370af2 0x85c1a940df8a62 0x3e63e9831101c7 0x67208bc34d0bad))))) (q (q (q (w 0x37a0cac57906aa 0xcc4086419b8956 0x37412282490a0a 0x8ec5a283df0b0a) (w 0x11c298815f0a6a 0x6762ea86210046 0x8c023819b06c6 0x218408b83068337)) (q (w 0x2b8208bc19d0336 0x48c00a82ab0406 0x994136836d0066 0x14dc01d83df0b0a) (w 0x11c298815f0a6a 0x8c02381e301a2 0x2143ba419b822e 0x2154408802303da))) (q (w 0x66c08b80a506c6 0x1d5a08bc84d0047 0x245c45f828f051a 0x15844178079030e) (w 0x1ef439281eb0d72 0x175408b83170bae 0x8bc023008e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117009819066105908),(1,68009973514660070887989272),(2,67),(3,2040039),(4,990910129816936500),(5,9187379338460208365621),(6,207993875794555023565875363844),(9,136353737678968),(10,792724804889280552),(11,2576128491969815615465634470051868),(12,123709488275657),(13,8389042201),(17,1148534461332889640),(18,102770058244427991996243973),(19,314474552821487174362983800878),(20,25388807397082652425232390),(21,1589839394113216572),(22,8523350635138326626344),(23,1013428127953821849),(24,3557007380),(26,47834460299289),(27,8321925144),(28,572023680243867714),(29,1017930077441392789),(30,123323420671528301392224322),(31,905304898089820200),(32,117108525670452),(33,1148544363515273416),(34,86321931657268),(35,1148544363044741160),(36,227054990180374),(37,69825498357789),(38,20804182023),(39,1387177410411536413),(40,136901613223976),(41,7674638256168252833927),(43,767607453075401368266445365270),(45,18790686728),(48,14295834777),(49,8486398591398317195304),(51,76775608026058168688844940),(52,12013690932),(56,22541666271249),(57,4612122918174616682521),(59,2150190459327278751536607739977749),(60,9408879927316784029736),(61,79723788034088),(62,981897982155620454),(63,84121834545192),(64,968391031362994228),(65,110510113611816),(66,563016480988872729),(67,79723788017704),(68,123709353959476),(69,84121834528808),(70,9150598493086072537208),(71,110510113595432),(72,84122371432488),(74,110510650499112),(75,110511187370024),(76,16711950460),(77,4564091872093458728491768161214614),(78,846774598091571252),(81,116556286443604),(82,123703179010133),(83,391846156487041044),(84,68010268676076049458667560),(85,103915459944500),(86,980563363679048014214071861308),(87,208915598884909),(88,123709890871453),(90,1013428127148482695),(91,69827377963111),(92,176477454934023),(95,69827377963061),(99,8523350635136246251560),(100,1144041313375166610),(101,1108007568553951367),(103,8389599285),(104,9408879932815282086050),(105,2891817),(106,136901614051380),(107,5838905373),(109,1108007568553697430),(110,14631420108),(111,69820078313749400378572840),(112,8301940143016330559528),(113,1040423332942479400),(114,1144041313375166617),(115,38388006864149755128520726),(116,1914090322020401200),(120,828760198978109492),(122,1711436586065502237),(124,8523364146485623144488),(128,74357424376964631934189702),(131,1032478868396111676819179683912),(132,8389042196),(133,572025877857435677),(134,9445881510652762874046),(135,127007888285736),(137,69826371018774),(138,1387141674136117293),(139,9408807868068109131816),(141,117108257234996),(142,8301994201055870820505),(143,631417127814501688359462371380),(144,120960574496901),(145,846774597487591476),(146,738665108968112167),(147,56494339984085082871243870443944869913),(148,5192918373956085552022920720212168),(149,15053115179580162408514),(150,6896712543703496560643748416135188),(151,846777896022474804),(152,101715899752500),(154,153933305774099),(156,101715093651496),(157,3791562296360821910171569459100299705394061321),(161,12550823988),(164,116558702321757),(167,11806461201007570526230),(168,1121514518138265747),(171,557139516457718216305497276469),(172,842263300809064500),(173,1148541614467260563),(175,11073388584),(178,959370085729984564),(181,9187437925941254570036),(183,1117010363855863893),(184,77077544414125840653402246),(185,101715026550825),(186,8523332621290378952839),(187,123709756711113),(189,74959304463343812181368885),(193,69827377405972),(194,126039888595646934539837493),(197,1040453574142926980),(199,140202431144086),(200,517249969381982002508503476739809894318124),(201,66522131382280),(202,15385652018895737552981),(203,77380661402825823706374290),(208,6051095072656782434364),(209,828759099466383400),(210,563000534983155732),(211,4026941462),(212,136351857418281),(213,56826565841011078508630176460699648004),(214,1441275034181828633),(215,15503753380),(216,8389042198),(217,9076838540037326405767),(218,828752501658509364),(219,8322211925),(220,1040449724912705576),(225,8117526769662610022441),(226,9150553418602596302968),(228,16644636713),(229,123155570753623),(230,20771337599839837449923792546117500932),(231,532374972757682964120619630737),(232,8523377657286786998407),(235,103916332482613),(236,136904231682144),(237,71780786478922563354044984573366018054),(238,4612122914324513988633),(239,9445881507354093740192),(240,4612163453319907975193),(241,163),(242,8389091350),(243,136904230830153),(244,68723033841702),(246,963854438668599336),(247,38388006958742391747002426),(249,6510272585),(250,139653412798537),(251,462804790350056340991316879557594626301958),(252,117658012811350),(253,127007082979368),(254,851275997957562420),(255,3557007385),(256,136905707692084),(260,126458870571104),(261,959382182505422900),(264,10847144907794660253702),(265,96218475716648),(266,968391028141760564),(267,127004801294376),(268,11807312381339559698472),(269,1022420481855488052),(270,8486331026406911295528),(271,63473212974271282773939517164926484524),(272,238048294379561),(273,69827377963105),(274,109961632604188),(275,32439150198804),(276,69825498578969),(277,1022418281489924148),(278,14020088505352818434077),(279,101716705206312),(281,136354878521464),(282,101715899654184),(283,6789194543930004275240),(284,828759099465596967),(285,124257967702056),(286,828753601908244520),(288,77077286110162062838538336),(289,1153058408234164276),(291,84122438541352),(293,136903559790678),(295,20805214246),(296,102266259734690),(298,16644882505),(300,1711543788650840109),(301,9150598488138068394000),(303,12685008949),(304,968391031362986036),(308,116556353404953),(309,140204443901992),(311,140202699579596),(312,1013422626637553797),(314,123159664861280),(315,136903627317288),(316,5172633488774476053746941877870742),(318,572025879266762781),(319,140204444491995),(320,62871743399174749788635270),(321,1153061707776221399),(322,105014568730665),(323,1148544913002586313),(324,1878068120661958733),(325,1017930623573082164),(328,136901614051368),(329,1008927827197304988),(330,6912622639),(331,1819630178432139305),(332,140754199715880),(334,66498779337645338905329716),(336,97318390079528),(339,69827377725493),(340,8053940326),(344,7859249834636835307572),(347,1112492474402897972),(348,702645110458195989),(349,69825498677273),(350,74961592138863465278144584),(351,8389320757),(354,963886876610691125),(355,8301863581822665949236),(356,6912647209),(357,55617007907890002828402740),(358,9113646445497033195572),(359,124258303909940),(360,5756068781163868618805),(361,136903627317300),(362,193520556802127),(363,117111142899764),(364,9076766475296462413959),(365,572025877991596049),(370,689132116713570344),(371,67707705139246668746326068),(372,1013428127953821748),(373,1017911383931650100),(374,68726389383209),(375,959348643239198744),(376,702645114753835061),(377,1121514514916220969),(378,110510717607976),(379,950360687451996212),(380,170428396429350),(381,7933005276386017091636),(382,74356870929599827169951784),(383,15436677244),(384,572025880273756247),(385,1040449725516685447),(386,123158725066848),(387,123159664394264),(390,139654688669880),(391,1842040974185308206),(396,96717976576180674074034180),(399,121510330744989),(401,307041168527758110209454997532),(402,136901613641780),(403,1112490274036547605),(404,38388006895661207953580057),(405,136905707282484),(407,1108007568822427783),(409,69827176546352),(410,140204444491960),(411,32039854985043497655418929),(414,572013783833608233),(417,14942245541958624911366),(418,123709689569481),(419,175929981485081),(420,25502244917),(421,633900261816934025358023565432),(423,544758000149532182776164556934),(424,950348591616016516),(425,9798992004),(427,14021056788617746817097),(428,1261048029516038151),(433,14363033724),(438,954875284611965060),(440,68725986926652),(441,64987179224154252283945096),(446,23623114831),(458,8486466154740724072582),(460,46733271146521),(461,770030744179842629739735072788),(463,117108525670534),(464,1148536116775346377),(465,9076838540037796208775),(474,609131486950461216205479379079),(475,15053020595190753755202),(479,3449113),(480,932334193106534532),(483,1144041313375207625),(486,1112490274037334068),(488,13422788729),(489,9150598488138068492316),(494,562996136466677784),(502,117661972291668),(505,153936527040519),(509,127008023060519),(530,120410550632592),(534,36573917189982056488345625),(535,631417127814501693307265138836),(536,4612231007312170688537),(544,4685896366076104933396),(566,9371959417022582866041),(570,140204444664033),(585,3579082725447514112020),(587,32988905996308),(605,954848891298914397),(607,2515281263158786803703400460992540),(608,7896165820435117293640),(622,119688342092277903713206338),(656,8486457093106046279701),(660,69827377856565),(663,1941645),(678,130857387475110),(694,227056332455986),(696,47831977238536),(706,15906472108),(710,8117414155484079988869),(719,21475172369),(748,8302039254097997709509),(754,2629913),(759,210015244501051),(778,9445881521099935301838),(788,26389956968468),(789,262474118076930293647676858374),(790,1823994134176776196),(792,1842008532686258180),(795,16711123040),(796,139652338819167),(797,3547445),(800,178283314408939000453610389508),(802,15906472125),(803,3481873),(806,990909029500035206),(811,2550341640),(813,3514649),(814,3547417),(815,120960709206217),(826,116561655308372),(829,3252519),(834,9076811512392852299977),(837,68725651243030),(844,1783483730447679532),(850,3547447),(851,14942340130748496445506),(853,210015244632161),(860,3547457),(865,3579091739247999860761),(867,14610298737421724516418),(871,1108009218089869447),(875,1787965337627713540),(885,9187491968584946090036),(890,69827377725500),(895,9150490359409638965264),(896,10469482549),(906,15168315588),(908,21475860533),(916,8781690632659889864870),(917,1117012568181407864),(924,1441218408326119449),(925,572025878461734937),(929,123709353992340),(932,11363757328498918924313),(958,38387896242240905932324934),(979,67707889638217550969118853),(988,193520556744781),(990,68727597342756),(995,8389599261),(996,21475270685),(1001,127008023060646),(1012,572025879065493552),(1033,193520556793941),(1035,20803952659),(1037,1585336894333083733),(1038,1040449725718405270),(1039,8120967255),(1044,1013420430231478408),(1045,139654688850144),(1087,5679337159514763458467752835358745),(1091,31133418946815949248544841),(1093,563000536660877337),(1096,210015244755038),(1097,1540282755446382614),(1100,6510313559),(1101,3221536790),(1105,1387155418501259289),(1107,3383639),(1108,3383607),(1110,5704687641),(1112,3416445),(1113,3121505),(1114,1148541614467727495),(1116,210015244730471),(1117,9408852908469007302810),(1118,1153061706769506511),(1119,21475328017),(1121,227057674731542),(1122,188574767759382),(1125,20804182038),(1127,118211795820565),(1128,1148539965200285846),(1129,463924093772177430),(1130,3383679),(1132,69827176546364),(1134,8523538517),(1137,31133049917337438513209366),(1139,3137913),(1140,1396185711593791535),(1144,3121473),(1146,9150292209824074612856),(1148,3121461),(1150,3416405),(1151,15385147560759206117436),(1153,1072088113765475416817336131609),(1154,3514721),(1165,9408852905719019782279),(1173,136905774579798),(1176,15436054569),(1184,7933005284632488460420),(1188,120960709206164),(1191,112713432350856),(1192,3416373),(1193,562997785734127641),(1196,227055460081689),(1198,1040455223410835663),(1199,8389361709),(1200,3514709),(1203,140202431144134),(1207,1819512527466643500),(1209,1040455223679312073),(1211,9224371956933029240979),(1216,1391681012522254396),(1217,14020097521897922011165),(1223,117112082866324),(1228,8302025743298712567953),(1229,118211795427461),(1234,9187433413538822389784),(1236,3375164),(1238,13023838211936069525533),(1252,15168274628),(1253,8302034753246343700625),(1254,3137847),(1255,572024229193990182),(1256,69827176415292),(1261,95668719894569),(1268,4612235510914415722556),(1275,20804182054),(1278,69827109330969),(1279,53332488560700),(1282,1589821251701121029),(1285,15168208933),(1286,32039854985043498058162180),(1289,1711437685778513980),(1294,53332622934076),(1299,193520556802121),(1303,2621481),(1305,68727664902204),(1307,3468379744108309430294),(1309,116556554477593),(1310,68725987008597),(1311,14095024016102882517052),(1314,68310360011387797246804053),(1315,1787965337157812228),(1318,936859233680498759),(1321,17114800353),(1329,153934379556871),(1331,207266465431590),(1332,122608030015634),(1335,20804059161),(1339,391859901523345433),(1343,3210102802481169088534),(1344,32987026735124),(1346,3394583760612538630164),(1349,262463237744544753136515039236),(1353,828750302635278469),(1355,4026966036),(1356,20804157465),(1357,1035945576267300947),(1368,69826371108912),(1370,1148541614467727510),(1373,109961632350269),(1375,16711868600),(1379,1585335794821406800),(1382,13422788711),(1383,130857387614409),(1384,208915598639163),(1386,69827377668125),(1397,210015244632123),(1403,3547196),(1408,1040449725382860936),(1410,20892398829588),(1414,1697923587086237721),(1425,12618036865013211799574),(1431,66526963810396),(1441,1585320401457348681),(1442,1148544913740849359),(1449,6789122479188067098757),(1450,6789122481387425898629),(1455,210015244574814),(1456,7932928701997742358663),(1460,572010484829167641),(1462,16577495204),(1465,15839584420),(1467,1108003720128938134),(1470,120960709206212),(1473,563003285842878486),(1474,69827377963118),(1475,122060220457095),(1486,8120606742),(1487,1126035162276708530),(1492,169328817643540),(1494,120960574963845),(1501,9076838540038265684103),(1502,136905774579814),(1508,2150175605558665681361281499701254),(1509,69827377815605),(1514,990909029500035205),(1516,954848886466486293),(1517,1148544913740783817),(1523,1108016365720846375),(1526,1108016365720846471),(1527,127007888842916),(1529,8120606745),(1534,1108003719927685270),(1539,117112082899092),(1547,262474421489161483201370275844),(1550,12618969110132251762695),(1556,17114800312),(1557,8302034753246343667857),(1558,936859236700463249),(1559,97318457409577),(1566,572013784035155993),(1570,1040453574143418518),(1572,8120885301),(1573,222122824515637),(1574,1072076023511010966559896256518),(1582,991279),(1585,210015244730415),(1588,9372054001961546399910),(1589,9150287705672744869909),(1590,9150598491985956544632),(1591,9150598490336890331256),(1593,15906414781),(1599,153933305790469),(1605,37782510914158511343714324),(1606,1017924029926318244),(1608,841883854657747412419073966085),(1610,1017930077710123140),(1611,9408956494009484279928),(1623,53332488675413),(1624,2535563671855448907461402672087084),(1628,2621457),(1644,136354877866057),(1646,175930249486377),(1650,9187478468785342161058),(1655,136354877866025),(1657,139653412798505),(1658,20804984885),(1659,126458870366249),(1661,8486204891529061244949),(1664,139651399532665),(1666,15436677241),(1671,3088444),(1675,119861063303365),(1680,557140121178904981742852243600),(1685,1564845),(1687,109961364316184),(1689,15436677161),(1694,572025879065493545),(1695,126454038732824),(1696,126454307168284),(1701,114362699776135),(1703,123158725075040),(1707,1108007568553976006),(1710,1261054628464893974),(1711,4686035998008270037021),(1717,1148541614467752086),(1722,563009333223563293),(1724,1143983581094977621),(1725,10134462517),(1740,1008928926104912016),(1741,15436054649),(1742,990909029500035219),(1746,117111680213140),(1752,1121498020362649624),(1757,136352864600105),(1760,207266465685557),(1764,9150598491986426708088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596662 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e421881f1081 0x8c02380790ce9 0x8c08b82c48337 0x1dcc042884c822f) (w 0x8c40688470336 0x66c01181868337 0x45c0638046830f 0x31e1348772808f)) (q (w 0xf4a023c023008e 0x31c2ea80e10f8e 0x61c08b884d008e 0x8e2b180230336) (w 0x1ee41be881310fd 0x257406e4047920a 0x272063c5bf0be6 0x63c04d409d8156))) (q (q (w 0x86c01d409b8a02 0x6cc2cc89da8157 0xd7c56787d30a62 0xd0c09a41178ba2) (w 0x341209ac0050c5a 0x66e011818780c2 0x1ee03d808706a5 0x25041a980830751)) (q (w 0x116416b831f0526 0xd740f1843504c2 0xd1c69f408781ba 0x1c7435c88b10692) (w 0xa0c04385d70e4a 0x66c68283a10c42 0x3502043c0230baa 0x366c218865f063e)))) (q (q (q (w 0x67618e8d0e8337 0x34fa042c0851079 0x8c1d0819b00c2 0x8c00c82091a0a) (w 0x341406580811a0a 0x32e01184350ba2 0x1a94465813311a1 0x175c01184350e4a)) (q (w 0x6b635c81ac833f 0x30a042c0050109 0x85c5dd40c38542 0x17cc5cf806906a6) (w 0x14c45a285371a2e 0x32c0cf810f02be 0x32e01184350ba2 0x32a0cfc99b0315))) (q (q (w 0x46c60340cb8ac6 0xc5c43341b3886a 0x1e0403c83d083d7 0x14c450587bc80f3) (w 0x141428380231a2e 0x32c280808700f2 0x1541a940798ac6 0xed202acb770752)) (q (w 0x10417789410526 0xd7460382d708b2 0x1e40d9877104c2 0x140401184350ba2) (w 0x32c283850501ba 0x21203cc1e30ac2 0x1e4042c561106e 0x116c1a782d0810f))))) (q (q (q (q (w 0xe9c0e8808f07b2 0x10d41c1881d075a 0x66c0e8c1e306ba 0x141406e8023010e) (w 0x1e40ae80cb0a0e 0x345c0d740798ac6 0x141c2828d0502be 0x158c01180cb00f2)) (q (w 0xa4c4a08054810f 0x301c22c82d70082 0x1e4043826106ba 0x140401184350ba2) (w 0x32c283850501ba 0x9040e8405583c6 0x141c28280dd0412 0x14042b080551066))) (q (q (w 0x1e62b180230196 0x20cc03c82e7023d 0x1404283856100aa 0x181202ac0230196) (w 0x340203cc56f0ad6 0x2f9c533408780aa 0x235427586ab0b0e 0x34142e985310e36)) (q (w 0x89a043c0870bae 0x940b440cb855e 0x1b5c4a888fd077e 0x312c31486b10d66) (w 0x32c35386c7066e 0xe7c22d402581fe 0x4441818352823f 0x197c080419b886a)))) (q (q (q (w 0x22020d7c2d105e2 0x4f40d341d187ba 0x742113c2ad03e3 0x220425584b30036) (w 0x25240758a9683a3 0x9bc30f4231862e 0x8fe2e685db06ba 0x1e02118c49d0461)) (q (w 0x8c417f424184ee 0x12746728b7d047e 0x8c60f180070a16 0x66411fc01b07b9) (w 0x74411881490956 0x213445682408293 0x5260e881490462 0x8c625584b3047d))) (q (q (w 0x21c20a4c2c90291 0x7460e880070462 0x742012c4090049 0x2eb40d741498292) (w 0x173400384351292 0x74632f8304835f 0x744118c4ff0bb1 0x7460f18b7d19ca)) (q (w 0xd1445e81290c29 0x186c13f85010a46 0x210c5e5884f0253 0x18dc00381d10146) (w 0x77e30d81de83a3 0x7460a4849d03a1 0x5240e888ad0eed 0x1c176885e847f)))))) (q (q (q (q (q (w 0x52431b823f04ee 0x90618b8d3c847f 0x1abc2be88d5043d 0xcfc29480cb8196) (w 0x20643bc80ff053e 0x87e2f380070482 0x21cc094c0070251 0x1c24e821f0ab2)) (q (w 0x52431b84b5094a 0x76a10fc23f03a2 0x88424b8207088a 0x90414f82ad03d2) (w 0x76e00283170bce 0x76c0ef82ed10e5 0x1c24e821f03a6 0x8fc0a4863703a2))) (q (q (w 0x77e1cc878283b7 0x3fc29480cb0675 0x179c5e588190ef2 0x77a065c317000e) (w 0x32e18b80cb0252 0xd4a0efc09706e5 0x5fc0c081530232 0xa440ef8151048e)) (q (w 0x8fc0ed80cb03a6 0x74431b84a5096a 0xc2065c149093a 0x6bc3c8877317b2) (w 0xae401887948233 0x1e5c5e587a08063 0xc409486370972 0x1c0a4849d0232)))) (q (q (q (w 0xcf443440318196 0x1c42f836704de 0x2df413b84d903d6 0x4660f1884319ca) (w 0x2df20a8c5590145 0x21140c0cce50462 0x1c31b87011a7a 0x213a0d7c1e30232)) (q (w 0x46409481af0302 0x91c5b0418183c6 0x177c08883530a36 0x10d46728949175a) (w 0x4460f182910b9a 0x4440518bcb109d 0x46409481810c6e 0x4660038cf68223))) (q (q (w 0x33ec14f8315092d 0x9dc00385590f2e 0x127406580310222 0xf5400b40318292) (w 0x208c43a852913a2 0x47a00bc5e7062e 0x5a065c883116a 0xc444081490332)) (q (w 0x127442584350196 0x22b4018814910ca 0x5ea00bc0310efe 0x13640e9844101d6) (w 0x23413881c51106 0x5c0a488650a02 0x14a065c031053e 0x23d4124824d185e))))) (q (q (q (q (w 0x6f40e080d914d2 0x5c0e980cb0612 0x28427d8c6f093a 0xc40a48865011a) (w 0x30b42a6823280a7 0x314140822f00ba 0x14c048817f019a 0x74c63780a100ce)) (q (w 0x71428084fb09fe 0x524432808d04e2 0x12fa029c031002e 0x235430385ed1122) (w 0xcfc55886af0b1e 0xf24029875d0546 0x1364280808d1106 0x21940cc882310ea))) (q (q (w 0x62a029c0310292 0x6a42ac886f16aa 0x33d4549405d83a6 0x1564437818b0352) (w 0x1d742cf86af1152 0x5c0e9805300ba 0x1760a4803110ca 0x62c47a81a916a5)) (q (w 0x272c63780430d9e 0x19e2e881d30a4a 0x14c29386010c39 0x52443281d3093a) (w 0x30a029c031002e 0x27c12f81d70166 0x1b3c0c6818b0b1a 0x31bc21d88bb0086)))) (q (q (q (w 0x174429289cb1332 0x2460ad824703a6 0x2a5c0758d7b02f1 0x56c1238881062e) (w 0x74c02e80531106 0x5240188865002e 0x1e740ff877e802f 0x176018801700a7)) (q (w 0x1e7443a827d1101 0x71204fc031002e 0x12e44258d6b0242 0x17404f88831102) (w 0xc443280170f3a 0x211200bc49d0292 0x8a2018c8710956 0x2ea202ec83b081e))) (q (q (w 0x1bc18c409f9302 0x124c0b48359026e 0x1be432e86b9081e 0x208c432883b144e) (w 0xc62037c01710ea 0x1bc07d80ed07e6 0x289c37c86b90cba 0x21d441188651076)) (q (w 0x204c012406f802e 0x5a2012c7b90a2a 0x18ec47e8d5d0276 0x1be437886b90cba) (w 0x4c42580ff004a 0x21d400b806f072e 0x1be432877f1046 0x92050c0131b76))))))) (q (q (q (q (q (q (w 0x5c050884b01a6 0x21943bf882310ea 0x179c04f402580de 0x23c01f406f9106) (w 0x23e0f18250807f 0xd42050c1e303f9 0x78c1e040b383c6 0x3160f182ca8187)) (q (w 0x73a065c1e30539 0x78c0ab40cd83c6 0x3660f182b081a7 0x5aa076c1e30239) (w 0x78c06840fb83c6 0x26e0f1809a81a3 0x1ba088c88b1095 0x116c075839f116a))) (q (q (w 0x132c21a8317002e 0x14c4408111004a 0x712012c77f002e 0x10d408080430f4e) (w 0x66c21740438ba2 0x10d4021810f038a 0x14e07280248087 0xa1c4b381170e55)) (q (w 0x26b428a405380a6 0x10d4181804280df 0x12c441806f1096 0x1e7418a8025002e) (w 0x8cc432883b081e 0x144426c819e8087 0x1bc35b884b120a 0x8cc021829f0682)))) (q (q (q (w 0x9400b883b081e 0x10e432879d062a 0x12e4258103152d 0xaf2009c3150026) (w 0x4c3ce406f8a0e 0x2340c540138086 0x212c075899b0e86 0xc84012804f1752)) (q (w 0xcec35889511102 0x1e7400983150466 0xc5400c804a8087 0x4e3ce80130086) (w 0x10e4418bcb1101 0x2ec1db801f0c61 0x51c0e384df017a 0xb7c16a8511041e))) (q (q (w 0x22a4323890513ee 0x104c35786b50d6e 0x7e15682a31972 0x7c3ae80cd05f9) (w 0x1bc0c7872b0792 0xe5c43a8823002e 0x7e01280130ba2 0x7c09981b11101)) (q (w 0x219411980430ab2 0x51c523401f90de 0x32e43ae40438296 0x74c30e834a8097) (w 0x94009801f0466 0x7140b6803e809f 0x74c0ef804f0136 0x94009801f0466))))) (q (q (q (q (w 0x1c64440401f99de 0x103c28a86f90d72 0xfe432883b002e 0xfc009802f1095) (w 0x52c16f402f804a 0x284c39b86a5189a 0x3482027c317055a 0x31b4138806f8122)) (q (w 0x220c2808b450316 0x208c00b8531009e 0x9400981d3003e 0x3372027c0f3007e) (w 0x23618b8a1311e2 0x60a048c4250a49 0xbe440802f009e 0x165c1c485c10a91))) (q (q (w 0x1ba027c5d312ba 0x62c138804f18da 0x7c01788830a02 0xfc012801303a6) (w 0x18641428728805f 0x14042e985970712 0x1cac0338090809f 0x9c4063804f18da)) (q (w 0x220c280818b001e 0x5c0178881011a 0x4c01f81d3003e 0x6e40124013804a) (w 0x14a012c01f0026 0x9400f80130706 0x7e0038d328027 0x21c4012c31713fd)))) (q (q (q (w 0x4c00b80070aae 0xc5c1138770805f 0x7d2017c02f107a 0xfe31b8007054e) (w 0x4c52981e70025 0x4c00b802f007e 0x20fc005883c807f 0x173401f883308ea)) (q (w 0x4a005c02f0026 0x2ff2005c00b04ee 0x2a017c0c302a6 0x20aa005c013003e) (w 0x1de201fc0130b9a 0x13e5e581830a42 0xd54029c0951051 0x16ac45f844f0ec2))) (q (q (w 0x254404f89610d62 0x213c45180ff0d2e 0x18dc18b804f0f06 0x5c01f850b0032) (w 0x660058013000e 0xfe3a488f90459 0x197c18f8701044d 0x233c084404f8742)) (q (w 0x28ea027c04f0f02 0x692033c04f0036 0xb54056406f862e 0x1457b86f90e6e) (w 0x4140d88043062e 0x1ddc3bd800500de 0x13c3b9878114a6 0x2c00c801700ce)))))) (q (q (q (q (q (w 0xbcc00940198026 0x10f405940198032 0x2b4454581e88087 0x1ac407981051162) (w 0xc5c19f8a9712be 0x21ac4228871053e 0x1413b80610592 0x4c0058019000e)) (q (w 0x13cc3be400b802e 0x22cc5a1401386ee 0x221a00bc4b31306 0x66207850d0056) (w 0x20ea012c4b30049 0x28f40db402b83e6 0xafc42c404f9096 0x27a2033c8810016))) (q (q (w 0x1e5a037c3210966 0x5c418408d844a 0x20fa00bc85d0f26 0x12cc6af88730032) (w 0x2c00b808d0642 0x1ba00cc067000e 0x179c3c98831081e 0x217442d801709c6)) (q (w 0x138c00c82fe802f 0x2c00b8067000e 0x1e0c4a988848033 0x2c00b808d0032) (w 0x19c0ec8067000e 0x1c06b808c802f 0x5c00581f900ce 0x1c2ab8796802f)))) (q (q (q (w 0x94438401980ce 0x640338557000e 0x20c403987708033 0x9625983210016) (w 0x1c41a855904d5 0x20f43c7802500ce 0x238a00bc0170032 0x1e54003885f028a)) (q (w 0x2c183883310a2 0x263a00bc01700ce 0x8d42e0839505e2 0xd840b9853b0a66) (w 0x24ac42085790bc2 0xab419481dd007e 0xc840fc8775000e 0x5c033800b10b6))) (q (q (w 0x36c42f0401981ae 0x1843c040258b92 0x5140d8879e807f 0x6dc030879080df) (w 0x1ce3b1800b0f26 0x1e5c5e5826b0f41 0x1e5c0398559000e 0x1bc0338763000e)) (q (w 0x640058793002e 0x3dc18a80a6802f 0x5c18388510f2a 0x7e43ba40178016) (w 0x7fc00580d70033 0x5c04c806680df 0x2f2c52987a080e7 0x1cc03380070f2e))))) (q (q (q (q (w 0x21c200bc06f002e 0x2c42d88d3000e 0x4fc0338637107a 0x1c52037c00b10b6) (w 0xd841d884590b82 0x352a039c64d0106 0x3ac1cf8493080a 0x127426783611b4a)) (q (w 0x18dc0a28073011b 0x5c005885b00de 0x9430f406f80ce 0x19c03787810532) (w 0x20f45ea81c2804b 0x20f400b808d0aca 0x2c42d813f0aca 0x18dc0334017804a))) (q (q (w 0xfc41e4017802e 0x213401280170aca 0x264005885b036e 0x6e00d801780ce) (w 0x2c00d82bf0031 0x5e2b0800b802e 0x2a00dc04d0c55 0xe5c697402597e6)) (q (w 0x21cc02a8852807f 0x214402a886880cf 0x215402a887c80df 0xc4c08a833880e7) (w 0x6e00d89f6811b 0x2460878d9d06a5 0x2a04ac9fd1065 0x15441f40998ac6)))) (q (q (q (w 0x8c427409b9062 0x10f44ae83c6813f 0x25cc1a28b0105ea 0x5c3b8800b00aa) (w 0x2c69f80250eea 0x27344fb40a7804a 0x1f4c2c382030d56 0x1ddc00b8771159e)) (q (w 0x1dd402a8783014e 0x2c69f80250016 0x24406940a7804a 0x27241a284c91a96) (w 0xc298836102ee 0x1dc400580a708c6 0x2a001c017004a 0x943bb80031a7e))) (q (q (w 0x24404181748007 0x15e41f1822d0ec6 0xd8429989c90e2a 0x175c38e88b10a62) (w 0x943b8800b0006 0x88c3c14017802e 0xc01280170046 0x2c0128d3f0016)) (q (w 0x1a12001c0250f02 0x174c1e380c9087a 0x2c2b18002802f 0x9605f800a8007) (w 0x18401180bf08d9 0x20c442d800b0006 0xc005856104ea 0x3404012883c8123)))))))) (q (q (q (q (q (q (q (w 0x158400181b900aa 0x21c2048c0910016 0x2440058067004a 0x94624800a804b) (w 0x2c29e881f00cf 0x1ae435282188123 0x24403985d70e4a 0xb0a048c00b0a7a)) (q (w 0xc0ae82c10052 0x136462286388053 0xc2c00d827b0c12 0xb7402680790052) (w 0x18ec46a87c9011a 0x1c6c09986b90d4a 0x19c2eb8b9d0e4a 0x2c15684430a7a))) (q (q (w 0x61200dc0910c02 0x175c38e80230602 0x370442e40298016 0x19c2eb80230052) (w 0xd8c005801b0a7a 0x6e4043401b8036 0x14f403380030036 0x2c682801b8016)) (q (w 0x2a001c00300c2 0xe0018363019e 0xe42eb88e700f1 0x92014c00b000a) (w 0xc23180290aaa 0x155443940258016 0xc02a801b004a 0xba001c0990016)))) (q (q (q (w 0x57c09c82e5079a 0xc10a84350236 0x21c45f783d08017 0x158c001815f0aaa) (w 0xe1404183ac8037 0x9600183610102 0x1782014c5550981 0xeb2017c00300a2)) (q (w 0xd84040838505b2 0xba026c0030b9a 0x19e3bf80558b9a 0x172040c0011b75) (w 0x220202ec8650002 0x1724017401b8036 0x14407d8acc8107 0xc00d800710e2))) (q (q (w 0x6c0038930810f 0x1224197401b810e 0xf340da80dd06a6 0x4e40058009042a) (w 0x34bc3bf40098236 0xc0f687748017 0xc0af8008810f 0x5f2004c0030366)) (q (w 0xd4c03f823700be 0x50c196836b04c6 0x3c407681b50416 0x46c09c812f05ee) (w 0x22202fc00302be 0x1840e440898006 0x2dcc6398536811b 0x61c048c00302be))))) (q (q (q (q (w 0x46c0af822b025e 0x9d401580030272 0x184004805f03da 0x34fa004c08d0006) (w 0xc0af877117de 0x158c004877f007e 0x252004c0090efe 0x57c2aa84c1004a)) (q (w 0x94014402b8006 0xc0af802b0136 0xcea012c0090ac2 0x10cc2b6803d061e) (w 0x31fc60e800d056a 0x6740b18c5d0326 0x197435286b9000a 0x229c39189050e4a))) (q (q (w 0xc0a285d70e36 0x2401284430036 0x57c5f78208801b 0x360068d4f0006) (w 0x2400680890109 0xc004805d001b 0x1614695810c804b 0x8ec1ef8d1704de)) (q (w 0x57c2988b73168a 0x9444182550006 0x34000883b0c42 0x372406540258006) (w 0x174c4ae8bed0a92 0x161c2c4886f0a62 0xc7421a85e711b2 0xc174879d0036)))) (q (q (q (w 0x32c24e868a8053 0x35ac45a8d570266 0xa444185d10a02 0x1e7421a801b063a) (w 0x3442c802505d2 0x1244d440258006 0x3400082328053 0x161c074402b8006)) (q (w 0x153432c84110546 0x1ec02c81670eba 0xa2c10b801500ca 0xf7c2c2816504ca) (w 0x2dcc048823b0af2 0x20ec0af802b0a62 0x940048001028a 0x158c000c003001a))) (q (q (w 0x600180010102 0x4026801f00a9 0x14d41b386448013 0xbc15b85b716da) (w 0xc000815f00a2 0x14ec2bc8d74801b 0x962ac800c803f 0x4003800910a6)) (q (w 0x127400f87628013 0x263c22c80410262 0x3ec06c87150b82 0x400d806106c2) (w 0x1c0068d330006 0x1274249401b8002 0x17044c7845901d6 0xd8406c84050e2a)))))) (q (q (q (q (q (w 0x6c0a28d330006 0x4003800d0012 0x20d403a8570803f 0x6c00f885f0112) (w 0x94006829f0012 0x682000c001000e 0x4417883b1576 0xd4c045821c8013)) (q (w 0x8c01c8782801b 0x4e400dc77f0ef6 0x7e00180050002 0xda012c0c11b31) (w 0x253c012402b8006 0x8f40318b87075e 0x25c17d800d0346 0xc0af81b50372))) (q (q (w 0x103c18e89e8804b 0x3414441879d0bce 0x84c06284bb0012 0x6d4006807f047a) (w 0xc000802d02be 0x21c00f80250056 0xb412a40098a16 0xc00080231076)) (q (w 0x7c28580250012 0x14000801b010e 0x1f200dc5630013 0xa1c08b838312ce) (w 0x394677401f90de 0x156400f40258c02 0x240128883003f 0x36ec00d88590efe)))) (q (q (q (w 0xd8a004c0090036 0x6e18084630002 0xdc2aa80df10e5 0x8c00d884f1af2) (w 0x242b180030002 0x960fd80e28037 0x24000801b009d 0x8c4fe884e8013)) (q (w 0x21f41a3401b8002 0x19ec2c48210806f 0x17bc57582f909ba 0x95c25584a90646) (w 0x2f2409640398006 0xe4597851509ce 0xcec21688e90282 0x1e419f881b029e))) (q (q (w 0x1c9432e86a50d72 0x1c6c46a871d11fa 0xdc2eb8723120a 0x175c39286b90046) (w 0x142b180010036 0x86c522401b8012 0xa5a01bc003025e 0x22c4531813515a2)) (q (w 0x1bc450286b90cba 0x12ac44040398df2 0xaec01ec0011096 0x80c37f8014807f) (w 0x18a4582828f0546 0xc0af8041827a 0x65c26881be809b 0x3e41af852f0506))))) (q (q (q (q (w 0x170c03485370a6a 0x57c0ac80010246 0x23fa027c0030ba2 0x1ac427484df141a) (w 0xc2419d8a1d06e2 0x142c44c8859009e 0x212c441839710ea 0x3f444086210002)) (q (w 0x142c01e804d01d6 0x2401f80011096 0x10c2e3403d8036 0x10201fc003059e) (w 0x5740af803d18d6 0x6c000884b0012 0xfec437403d8006 0x216409e85591136))) (q (q (w 0x212c0db8041853e 0x6c004803d0002 0x10644c80408087 0x13629b81950a69) (w 0xf2023c65b008d 0x10c25580090082 0xf6000801b1096 0x20ea020c01b1101)) (q (w 0x4425887503c2 0x2400d803d0082 0x6e65780188013 0x134091869d049d) (w 0xf6000803b0006 0xda020c0ab025d 0xde2f386f50612 0x10e28586010619)))) (q (q (q (w 0x400489a51851 0x2694021884f0006 0x10e00180090002 0x1c169832b0ef1) (w 0x102027c0030b9a 0x62020c0030002 0x175402181b7009e 0x13c00d40598012)) (q (w 0x10c02c84ab0baa 0x144020401b8012 0x542020c00302be 0x1442ea80438002) (w 0x2afa027c003157e 0x28ba02cc003064a 0x16415480470d6e 0x175455f8051009e))) (q (q (w 0x30a442740478006 0x11c0008841187a 0x2402880050036 0x12ac01b404f8006) (w 0x322a01bcb6910b6 0x51421585db064e 0x442e83630c3e 0xc028815f0a16)) (q (w 0x14402780371852 0x2400d804702be 0x216a01bc003000a 0x156401b404f836e) (w 0x2b1c36d8126806f 0x138401780391206 0x2e0c36181e5177a 0x13c018814516d2))))))) (q (q (q (q (q (q (w 0xaa442288531536 0x41cb8047006e 0x242ea8007000a 0x78443840318036) (w 0x21142ea82a9106a 0xc401b80070002 0x282004c01b0012 0xc100401b8006)) (q (w 0xde00183228063 0xada01cc0030485 0xc16640478006 0x16600182ce809f) (w 0x1baa02ec00305d5 0xc06a405f8006 0x116001804480c3 0x8ea031c00305a5))) (q (q (w 0xc02840658006 0x1a6001815e80a3 0x6d203cc0030271 0xc070407b8006) (w 0x1fe00182c680fb 0x272016c0030059 0x2d400640038006 0x36034807900f6)) (q (w 0x11e0238c8d16d9 0x401885b7009e 0xb2018c07900d2 0x2142016c00100f2) (w 0x15ac39c407b91ba 0x175c3928b850d72 0x2b543ce4081800a 0x23f414481f68113)))) (q (q (q (w 0xb8c1bc869d0736 0x212a045c14514ee 0xa3c44d408d82de 0x1dc6488a468123) (w 0x16b415982590d32 0x1b9c352881705be 0x1abc39686530da6 0x10ac0a289591126)) (q (w 0x1da04ac20f041a 0xb7c0d3839b0636 0x2a1204cc14503ca 0x27610680771962) (w 0xa407e857f182d 0x27418d8a811466 0x10ac0a284ef09ea 0x25404c85ad056a))) (q (q (w 0x175a014c14503ca 0xd5c0954095961a 0x28fc4488833061e 0x23f445888d5159e) (w 0x217c2c385910d72 0x2e14392871d0e36 0xe443285d7016e 0x143bb802b0c3e)) (q (w 0x218400088430c02 0x6b4392402b8012 0xae004802b0bae 0x24015805510c9) (w 0xac08c88648073 0x210c03d80390012 0x34fa015c0090002 0x341401cc02b001a))))) (q (q (q (q (w 0x3401c806680f7 0x9dc11940398056 0x15401c807b0efe 0x5c016800a8073) (w 0xac02a86010072 0x2c0408d9a8017 0xd54635844e8073 0x14c0548037096e)) (q (w 0xcfc3ae829b066e 0x22a447e86af1972 0x2a640f882950d3a 0x16b42f684d909f2) (w 0x57457588b916be 0x162409e811310ea 0x29bc37f8124806f 0x1ae43528cb9067e))) (q (q (w 0x12a01bc0370e8a 0x1d141a586b903aa 0x180445c861d0112 0x212c43780370bce) (w 0x1a400280010072 0xde005802b00aa 0x15401b80390465 0x5c042800a806f)) (q (w 0x220401b802b0c02 0x318c013403980aa 0x12d445887450bf6 0xf44e7869d0d4a) (w 0x204425887505ba 0x17463482ab0406 0x179c2c28645048a 0x1942bc83df0072)))) (q (q (q (w 0x174c00b803b0a6a 0x15400580370a62 0x1804002800100d2 0x9e2b1800b8056) (w 0xde3b8805f1075 0x220201cc9310015 0x9c6dd403d8c6e 0x180401c8017000e)) (q (w 0x64201cc00b0056 0x163c27880af03de 0xccc10288c31162 0x226c35786b103ca) (w 0xa7c2f3813d145e 0x21bc03187790097 0x9c05182a9000a 0x2c01c85590002))) (q (q (w 0x1c00b883a8073 0x9c01586010072 0xfb2005c00b0aca 0x25404340278002) (w 0x1401380a510aa 0x11a013c00b0056 0xe6028802f0b6e 0x1a4000882f1096)) (q (w 0xe60348038808f 0x1dfc03e8ad507a5 0x6401b81b70072 0x9c023800b0002) (w 0x2c04640198056 0x8e201bc0270002 0x4c3f4808b051e 0x10441a842b0612)))))) (q (q (q (q (q (w 0x14401c8831106e 0xd8c2f38037000e 0x1a401380470032 0x4e00580050002) (w 0x92c42c40198ac6 0x11c42108a4c804f 0xb6c27b825b118a 0x11e000877f029a)) (q (w 0x41c34e865500ad 0x14e073849d0636 0xaa4002804b008d 0xd8c2ac80270856) (w 0x4c00c80430002 0x1d6a023c02b0016 0x18403f809305b6 0x14c4e5404b800e))) (q (q (w 0x136427684f30eb6 0x1de40a2873b00e2 0x11c00387970096 0x9c154829f0216) (w 0x10c1b185e70ab2 0x64000802b0026 0x1c41a400b8016 0x4c2ac800b1076)) (q (w 0xe6c40b400b8032 0xba009c14501de 0x1a401b8051009e 0x159400583970002) (w 0x27c425400b8016 0x1e0c00b800c8033 0x21c00080230136 0x9e0378864802f)))) (q (q (q (w 0x220c3bf80d10019 0x9c04380171076 0x1cc1a3400d8012 0x2c2eb87250d72) (w 0x18b40358160802f 0x16b4057896f00ee 0x22c41df82df102e 0x1acc106820f1152)) (q (w 0xcfc44d86af0d62 0x4f4015c1e50546 0x6400280a90eba 0xf4437850110ea) (w 0x2c44180d10002 0x170401f402f8012 0x246c55a80db0b7e 0x3d201bc5010ba2))) (q (q (w 0x69c35885ad1162 0x1e7418e803f8676 0x401e8019005e 0x220c01b81330012) (w 0x9c00b883b0016 0x36005800d0012 0x3442c802310b9 0x21a2006c00b0002)) (q (w 0x24200bc023014a 0x53411e81a30406 0xbe3bf8079012e 0xe6c1bc80210c81) (w 0xa45378a770cae 0x21d40098145036e 0x51443a80050056 0x1a441d802f036e))))) (q (q (q (q (w 0x240058019002e 0x52010c00d0002 0x25dc13282f5004a 0x325c06e85850be6) (w 0x14dc29a8c6d06be 0x220c034853117b6 0x94010886e804b 0x20ec017803507a6)) (q (w 0x34231801710ca 0x2c00c80690012 0x862b0800d8002 0x1dfc012c02d19b1) (w 0xa6010800d072e 0x34ac0aa82790029 0xcc21d85f304ca 0x3742c28011001e))) (q (q (w 0x14dc5a283df192a 0x1a412a85310a6a 0x57442c8501072e 0x220c000800d0052) (w 0x24010800b004e 0x341cb80248023 0x2400c8011002e 0x13200ac00b0002)) (q (w 0xe6c1f78375039a 0xb8451b8a7f0d3a 0xc0b882ab0406 0xdb42c2800f003a) (w 0x14d401d853707be 0xd41e982550a62 0x6dc2158069000a 0xe5c441887510ca)))) (q (q (q (w 0x1dfc0a28463001a 0x2c00c8017002a 0x3600880010012 0xc1c19a80310f05) (w 0x3e028800900aa 0x34004808310d1 0x2bdc37340118016 0x20fc0208b230612)) (q (w 0x21cc0a2842b0072 0x15419a885d109e 0x1c028800f0022 0x360058001001a) (w 0x3e3bb81cb004d 0x20ea008c5630019 0x2c0088883003e 0x460068565001a))) (q (q (w 0x1e0a00ac5650019 0x11b200ec77f0046 0x4442c801f8046 0x40058009001e) (w 0xec41f08c968043 0x24c61583a30502 0x965ed85cf0842 0x6c04781890375)) (q (w 0xe1c2cc800306a6 0xb7c2a7854b0556 0x1abc44d88a90406 0x534012825b0b3e) (w 0x1642e7800108c6 0x2c40e980450a62 0xfa001c53117b6 0xf4c0db831d029a))))))))) (q (q (q (w 0x20ec2ac886f0006 0xa7c00c80171106 0x3c00e802108c6 0x3400080090016) (w 0x8c4324003802a 0x179402d400f90d2 0x33bc0064015945e 0x44004800f003e)) (q (w 0x6aa00bc0010016 0x12403a806d114e 0x5435780b90026 0x10ac0a28875145e) (w 0x216400280170a7a 0x240078011003e 0x2c00c8003001a 0x2467b40018002))) (w 0xe0068001000e 0x4003800b19e5 0x40018a53001a 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4045,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,(R u101 Z1998 101),Z3211⟩,⟨⟨Z176,(R Z4165 u126 126),Z176,Z176⟩,(R u85 Z1158 85),Z2222,Z3510⟩,⟨Z476,(R u85 Z1487 85),Z2414,Z3787⟩,⟨(R Z617 u108 108),Z1798,(R Z2778 u50 50),(R Z3938 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,Z2055,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨Z288,(R u56 Z1201 56),Z2332,Z3577⟩,⟨Z500,Z1519,Z2481,Z3861⟩,⟨Z690,(R Z1840 u44 44),(R Z2856 u120 120),Z3960⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R Z1041 u116 116),Z2112,Z3351⟩,⟨Z399,(R (R Z1310 u28 28) u58 58),Z2354,Z3645⟩,⟨(R u27 Z520 27),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u52 Z2604 52),Z3884⟩,⟨Z723,(R u101 Z1894 101),(R u121 Z2942 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R (R Z2169 u108 108) u122 122),Z3447⟩,⟨(R u65 Z446 65),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2387,Z3719⟩,⟨(R (R Z586 u16 16) u28 28),(R u114 Z1752 114),(R u56 (R u52 Z2664 52) 56),Z3917⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4079,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z945 27),(R u56 Z2019 56),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨Z180,(R u85 Z1168 85),(R u101 Z2304 101),Z3522⟩,⟨Z481,Z1500,(R Z2432 u79 79),Z3823⟩,⟨Z650,Z1808,(R u56 Z2811 56),Z3944⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4100 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),Z2064,Z3322⟩,⟨Z300,(R (R Z1230 u96 96) u120 120),Z2340,Z3591⟩,⟨Z504,(R (R Z1548 u96 96) u126 126),(R Z2486 u108 108),Z3868⟩,⟨(R Z697 u16 16),(R Z1866 u108 108),(R (R u56 Z2883 56) u64 64),Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4119,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R (R Z2138 u44 44) u58 58),Z3399⟩,⟨Z403,Z1316,Z2366,Z3661⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1677 1) 37),(R Z2641 u116 116),Z3896⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1905,(R u121 Z3026 121),Z4008⟩⟩,⟨⟨⟨Z150,Z4140,Z150,Z150⟩,(R u85 Z1108 85),(R (R Z2191 u44 44) u59 59),Z3456⟩,⟨Z455,Z1435,(R u15 Z2391 15),Z3742⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u114 Z1757 114),(R u37 (R u21 Z2710 21) 37),Z3922⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u57 Z3111 57),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u56 Z2030 56),Z3245⟩,⟨Z184,(R u32 Z1187 32),(R u101 Z2313 101),Z3563⟩,⟨Z489,Z1507,(R (R Z2459 u16 16) u64 64),Z3833⟩,⟨(R (R Z665 u69 69) u79 79),Z1813,(R u56 Z2815 56),Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u57 Z2076 57),Z3327⟩,⟨Z333,(R u57 Z1245 57),Z2344,Z3615⟩,⟨Z510,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u121 (R u114 Z2516 114) 121),Z3875⟩,⟨Z707,(R (R Z1870 u108 108) u116 116),(R u57 Z2928 57),Z3993⟩⟩,⟨⟨⟨Z113,Z4124,Z113,Z113⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2143 u44 44) u58 58),Z3418⟩,⟨(R u1 Z408 1),(R Z1336 u122 122),(R Z2376 u126 126),Z3670⟩,⟨Z542,(R u101 (R u65 Z1703 65) 101),(R Z2645 u116 116),Z3904⟩,⟨Z814,(R u37 Z1910 37),(R u121 Z3037 121),(R Z4014 u126 126)⟩⟩,⟨⟨⟨Z158,(R Z4152 u126 126),Z158,Z158⟩,Z1129,(R Z2196 u59 59),Z3467⟩,⟨Z465,(R (R Z1442 u91 91) u96 96),(R u15 Z2398 15),Z3759⟩,⟨Z597,Z1770,(R u101 (R u85 Z2736 85) 101),Z3928⟩,⟨(R Z906 u50 50),(R u37 Z1972 37),Z3129,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,Z2046,Z3263⟩,⟨Z190,(R u32 Z1196 32),(R u101 Z2322 101),Z3570⟩,⟨Z496,(R u32 Z1514 32),Z2469,Z3854⟩,⟨Z671,(R u52 Z1821 52),Z2850,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4109,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u116 116),(R u121 Z2100 121),Z3337⟩,⟨Z372,(R u121 Z1271 121),Z2348,Z3619⟩,⟨Z516,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u114 Z2592 114) u122 122),Z3880⟩,⟨Z719,(R u101 Z1889 101),(R u121 Z2937 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R (R Z2164 u108 108) u122 122),Z3436⟩,⟨(R u65 Z437 65),(R Z1340 u122 122),Z2382,Z3713⟩,⟨(R (R Z563 u79 79) u91 91),Z1727,(R u56 (R u52 Z2654 52) 56),Z3908⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1933 101),Z3085,Z4020⟩⟩,⟨⟨⟨Z172,(R Z4158 u126 126),Z172,Z172⟩,(R u21 Z1141 21),(R Z2218 u108 108),Z3500⟩,⟨Z472,(R u21 Z1452 21),(R u15 Z2402 15),Z3764⟩,⟨(R Z613 u108 108),Z1785,Z2753,Z3933⟩,⟨(R u114 Z924 114),(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4047,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u101 Z2000 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z177,Z4166,Z177,Z177⟩,(R u85 Z1159 85),Z2276,Z3517⟩,⟨Z478,(R u85 Z1490 85),Z2416,Z3789⟩,⟨Z618,Z1799,(R u114 Z2798 114),Z3939⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4097,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R Z2058 u120 120),Z3317⟩,⟨Z291,(R u56 (R u32 Z1202 32) 56),Z2333,Z3578⟩,⟨Z501,Z1525,(R Z2482 u108 108),Z3863⟩,⟨Z691,Z1845,(R u56 Z2863 56),Z3981⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4115,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2117,Z3353⟩,⟨Z400,(R (R Z1311 u28 28) u58 58),Z2356,Z3651⟩,⟨Z521,Z1659,(R Z2620 u59 59),Z3885⟩,⟨(R u15 Z735 15),(R u101 Z1895 101),(R u121 Z2943 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),Z2170,Z3449⟩,⟨(R u65 Z447 65),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2388,Z3721⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1753,(R u56 (R u52 Z2665 52) 56),Z3918⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4080,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z953 27),(R u56 Z2025 56),Z3239⟩,⟨Z181,(R u85 Z1170 85),(R u101 Z2307 101),Z3524⟩,⟨Z484,(R u32 Z1501 32),Z2435,Z3829⟩,⟨Z651,Z1809,(R u56 Z2812 56),Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u57 Z2067 57),Z3323⟩,⟨(R u15 Z317 15),Z1235,Z2341,Z3602⟩,⟨Z505,(R (R Z1549 u96 96) u126 126),(R Z2487 u108 108),Z3870⟩,⟨Z699,(R Z1867 u116 116),(R u57 Z2924 57),Z3989⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4121,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1064 85),(R (R Z2140 u44 44) u58 58),Z3412⟩,⟨Z404,Z1317,Z2368,Z3665⟩,⟨(R u27 (R u15 Z529 15) 27),(R u37 (R u1 Z1678 1) 37),(R Z2642 u116 116),Z3899⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u37 Z1906 37),(R u121 Z3027 121),Z4011⟩⟩,⟨⟨⟨Z152,Z4148,Z152,Z152⟩,(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3458⟩,⟨Z459,Z1436,(R u15 Z2392 15),Z3746⟩,⟨Z592,(R u114 Z1758 114),(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z883,(R u37 Z1960 37),(R u57 Z3112 57),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u56 Z2031 56),Z3246⟩,⟨Z185,(R u32 Z1190 32),(R u101 Z2316 101),Z3564⟩,⟨Z491,(R u32 Z1511 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3835⟩,⟨(R (R Z666 u69 69) u79 79),Z1814,Z2823,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4105,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1026,(R u57 Z2080 57),Z3328⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 (R u27 Z1248 27) 57),Z2345,Z3616⟩,⟨Z512,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3876⟩,⟨Z712,(R u37 Z1878 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2148,Z3432⟩,⟨(R u1 Z411 1),(R Z1337 u122 122),(R Z2378 u126 126),Z3707⟩,⟨Z547,(R u101 (R u65 Z1704 65) 101),Z2646,Z3905⟩,⟨Z816,(R u37 Z1911 37),(R u121 Z3039 121),Z4015⟩⟩,⟨⟨⟨Z159,Z4153,Z159,Z159⟩,(R u21 Z1130 21),Z2211,Z3488⟩,⟨Z469,(R (R Z1443 u91 91) u96 96),Z2399,Z3760⟩,⟨Z599,Z1773,(R u101 (R u85 Z2742 85) 101),Z3929⟩,⟨(R Z908 u50 50),(R u37 Z1973 37),(R u121 Z3143 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z983 u91 91),Z2048,Z3296⟩,⟨Z191,(R u56 (R u32 Z1197 32) 56),Z2325,Z3572⟩,⟨Z497,(R u32 Z1515 32),Z2471,Z3858⟩,⟨Z678,Z1822,Z2851,Z3956⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4111,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1038 u116 116),(R u121 Z2102 121),Z3339⟩,⟨(R Z377 u16 16),(R u121 Z1280 121),Z2349,Z3620⟩,⟨(R u15 Z517 15),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3881⟩,⟨Z720,(R u101 Z1890 101),(R u121 Z2938 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4131 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R (R Z2166 u108 108) u122 122),Z3437⟩,⟨(R u65 Z440 65),(R u27 Z1355 27),Z2383,Z3715⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1735 u50 50),(R u52 Z2655 52),Z3911⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),(R (R (R Z3099 u108 108) u116 116) u122 122),Z4021⟩⟩,⟨⟨⟨Z173,(R Z4159 u126 126),Z173,Z173⟩,(R u21 Z1142 21),(R Z2219 u108 108),Z3501⟩,⟨Z473,(R u21 Z1456 21),Z2409,Z3769⟩,⟨(R Z614 u108 108),Z1788,(R u56 Z2767 56),Z3934⟩,⟨(R u114 Z925 114),(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4048 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z941 27),Z2011,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z178,(R Z4167 u126 126),Z178,Z178⟩,(R u85 Z1166 85),(R u37 Z2278 37),Z3519⟩,⟨Z479,(R u85 Z1493 85),Z2420,Z3792⟩,⟨(R u15 Z621 15),Z1800,(R (R Z2803 u120 120) u126 126),Z3942⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4098,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u52 Z996 52),(R Z2060 u120 120),Z3318⟩,⟨(R Z296 u69 69),Z1214,Z2335,Z3579⟩,⟨Z502,Z1532,(R Z2483 u108 108),Z3864⟩,⟨(R Z694 u16 16),Z1848,(R u56 (R u52 Z2871 52) 56),Z3982⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4117,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),Z2124,Z3384⟩,⟨Z401,(R (R Z1312 u28 28) u58 58),Z2359,Z3653⟩,⟨(R u27 Z522 27),(R u37 (R u1 Z1666 1) 37),Z2636,Z3886⟩,⟨(R u15 Z737 15),(R u101 Z1898 101),(R u121 Z2944 121),Z4006⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,(R u85 Z1106 85),Z2183,Z3452⟩,⟨(R u65 Z449 65),(R (R (R u27 Z1367 27) u31 31) u59 59),(R u15 Z2389 15),Z3722⟩,⟨(R (R Z589 u28 28) u44 44),(R u114 Z1754 114),(R u56 (R u52 Z2666 52) 56),Z3920⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),Z3105,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),Z2026,Z3240⟩,⟨Z182,(R u85 Z1171 85),(R u101 Z2310 101),Z3525⟩,⟨Z486,(R u32 Z1503 32),(R (R Z2456 u44 44) u64 64),Z3830⟩,⟨Z654,Z1810,(R u56 Z2813 56),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u57 Z2070 57),Z3325⟩,⟨(R u15 Z320 15),(R u57 (R u27 Z1239 27) 57),Z2342,Z3613⟩,⟨Z506,(R (R Z1550 u96 96) u126 126),Z2488,Z3873⟩,⟨Z701,(R (R Z1868 u108 108) u116 116),(R u57 Z2925 57),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4122 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3415⟩,⟨Z405,Z1325,Z2370,Z3666⟩,⟨(R u27 (R u15 Z531 15) 27),(R u101 (R u65 Z1692 65) 101),(R Z2643 u116 116),Z3900⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u37 Z1907 37),(R u121 Z3028 121),Z4012⟩⟩,⟨⟨⟨Z155,Z4149,Z155,Z155⟩,(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3460⟩,⟨Z462,Z1440,Z2394,Z3756⟩,⟨Z594,Z1760,(R u37 (R u21 Z2719 21) 37),Z3926⟩,⟨Z894,(R u37 Z1961 37),(R u57 Z3117 57),(R Z4032 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z2042,Z3258⟩,⟨Z186,(R u56 (R u32 Z1191 32) 56),(R u101 Z2317 101),Z3566⟩,⟨Z492,(R u32 Z1512 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3840⟩,⟨(R Z669 u69 69),Z1817,Z2824,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,(R u121 Z2093 121),Z3331⟩,⟨Z359,(R u57 (R u27 Z1251 27) 57),Z2346,Z3617⟩,⟨(R u15 Z513 15),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3878⟩,⟨Z713,(R u37 Z1882 37),(R u121 Z2935 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z2152,Z3433⟩,⟨(R u1 Z417 1),(R Z1338 u122 122),(R Z2379 u126 126),Z3708⟩,⟨(R (R Z559 u79 79) u91 91),Z1712,(R u56 (R u52 Z2652 52) 56),Z3906⟩,⟨Z818,(R u37 Z1913 37),Z3052,Z4016⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,(R u21 Z1132 21),Z2214,Z3491⟩,⟨Z470,(R (R Z1445 u91 91) u96 96),(R u15 Z2400 15),Z3762⟩,⟨Z603,Z1774,(R u101 (R u85 Z2745 85) 101),Z3930⟩,⟨(R u114 Z922 114),(R u101 Z1985 101),(R u121 Z3144 121),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4091,Z35,Z35⟩,(R Z988 u91 91),Z2050,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨Z247,(R u32 Z1199 32),Z2329,Z3574⟩,⟨Z498,(R u32 Z1516 32),Z2475,Z3859⟩,⟨Z688,Z1825,(R Z2853 u120 120),Z3958⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4112 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1039 u116 116),(R u121 Z2106 121),Z3340⟩,⟨(R Z378 u16 16),(R Z1282 u91 91),Z2351,Z3632⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2594,Z3882⟩,⟨Z721,(R u101 Z1891 101),(R u121 Z2939 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R (R Z2167 u108 108) u122 122),Z3439⟩,⟨(R u65 Z441 65),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2385,Z3716⟩,⟨Z565,Z1749,(R u52 Z2656 52),Z3915⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R (R Z3100 u116 116) u122 122),Z4022⟩⟩,⟨⟨⟨Z174,Z4160,Z174,Z174⟩,(R Z1154 u31 31),(R Z2220 u108 108),Z3505⟩,⟨Z474,(R Z1470 u31 31),Z2411,Z3774⟩,⟨(R Z615 u108 108),Z1796,(R u56 Z2768 56),Z3935⟩,⟨(R u114 Z927 114),(R u101 Z1996 101),(R (R Z3181 u58 58) u64 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z944 27),Z2016,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨Z179,(R u85 Z1167 85),(R u37 Z2287 37),Z3521⟩,⟨Z480,Z1496,Z2425,Z3816⟩,⟨(R Z643 u5 5),Z1801,Z2806,Z3943⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4099 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u52 Z999 52),(R Z2061 u120 120),Z3321⟩,⟨(R Z298 u69 69),Z1220,Z2339,Z3589⟩,⟨Z503,Z1543,(R Z2484 u108 108),Z3866⟩,⟨(R Z695 u16 16),(R (R Z1865 u108 108) u116 116),(R u56 (R u52 Z2872 52) 56),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1061 85),Z2135,Z3395⟩,⟨Z402,(R (R Z1314 u28 28) u58 58),Z2362,Z3654⟩,⟨(R u27 (R u15 Z524 15) 27),(R u37 (R u1 Z1672 1) 37),Z2639,Z3895⟩,⟨(R u15 Z742 15),(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122),Z4007⟩⟩,⟨⟨⟨Z149,(R Z4139 u126 126),Z149,Z149⟩,(R u85 Z1107 85),Z2188,Z3454⟩,⟨(R u65 Z450 65),Z1434,Z2390,Z3724⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u114 Z1755 114),(R u52 Z2667 52),Z3921⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,(R u57 Z3106 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R u56 Z2028 56),Z3242⟩,⟨Z183,Z1182,(R u101 Z2311 101),Z3540⟩,⟨Z488,(R u32 Z1504 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3832⟩,⟨Z663,Z1811,(R u56 Z2814 56),Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1020,(R u57 Z2074 57),Z3326⟩,⟨(R Z323 u5 5),(R u57 Z1242 57),Z2343,Z3614⟩,⟨Z509,(R (R Z1552 u96 96) u126 126),(R Z2511 u50 50),Z3874⟩,⟨Z704,(R (R Z1869 u108 108) u116 116),(R u57 Z2927 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R Z2142 u58 58),Z3417⟩,⟨Z406,Z1328,Z2373,Z3668⟩,⟨(R u27 Z532 27),(R u101 (R u65 Z1698 65) 101),(R Z2644 u116 116),Z3901⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u37 Z1908 37),(R u121 Z3036 121),(R Z4013 u126 126)⟩⟩,⟨⟨⟨Z156,Z4151,Z156,Z156⟩,(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨Z463,(R (R Z1441 u91 91) u96 96),(R u15 Z2395 15),Z3758⟩,⟨Z596,Z1765,(R u37 (R u21 Z2720 21) 37),Z3927⟩,⟨Z897,(R u37 Z1969 37),(R u57 Z3118 57),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,Z2044,Z3260⟩,⟨Z187,(R u32 Z1193 32),(R u101 Z2320 101),Z3569⟩,⟨Z495,(R u32 Z1513 32),Z2464,Z3841⟩,⟨(R (R Z670 u69 69) u79 79),Z1818,Z2849,Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1036,(R u121 Z2096 121),Z3333⟩,⟨Z363,(R u121 Z1268 121),Z2347,Z3618⟩,⟨(R u27 Z515 27),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3879⟩,⟨Z718,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),Z2161,Z3434⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),(R Z2381 u126 126),Z3710⟩,⟨(R (R Z561 u79 79) u91 91),Z1723,(R u56 (R u52 Z2653 52) 56),Z3907⟩,⟨Z821,(R u101 Z1932 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨Z164,Z4157,Z164,Z164⟩,(R u21 Z1133 21),(R Z2217 u108 108),Z3495⟩,⟨Z471,Z1447,(R u15 Z2401 15),Z3763⟩,⟨Z605,Z1782,(R u101 (R u85 Z2746 85) 101),Z3931⟩,⟨Z923,(R u101 Z1986 101),(R Z3155 u126 126),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,Z989,Z2052,(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨Z284,(R u56 (R u32 Z1200 32) 56),Z2330,Z3575⟩,⟨Z499,Z1518,Z2477,Z3860⟩,⟨Z689,(R u52 Z1828 52),(R Z2855 u120 120),(R Z3959 u126 126)⟩⟩,⟨⟨⟨Z87,Z4113,Z87,Z87⟩,(R Z1040 u116 116),(R u121 Z2109 121),Z3341⟩,⟨(R Z379 u16 16),Z1288,Z2353,Z3639⟩,⟨(R u15 Z519 15),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u52 Z2598 52),Z3883⟩,⟨Z722,(R u101 Z1892 101),(R u121 Z2940 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1086 21),(R Z2168 u122 122),Z3446⟩,⟨(R u65 Z443 65),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u15 Z2386 15),Z3718⟩,⟨Z567,(R u114 Z1750 114),(R u52 Z2657 52),(R Z3916 u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),(R (R Z3101 u108 108) u122 122),Z4023⟩⟩,⟨⟨⟨Z175,Z4161,Z175,Z175⟩,(R u85 Z1156 85),(R Z2221 u108 108),Z3508⟩,⟨Z475,(R u85 Z1481 85),Z2413,Z3786⟩,⟨(R Z616 u108 108),Z1797,Z2773,Z3937⟩,⟨(R u114 Z929 114),(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
