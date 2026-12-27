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
private def s2596662 : Store4 := (node (node (node (node (node (lf 548869) (lf 3288670247) (lf 1531274456545771540) (lf 3408153)) (node (lf 110511187370119) (lf 12550824083) (lf 14832738461) (lf 3178845)) (node (lf 83418980732527781374738436) (lf 581699) (lf 6912811049) (lf 136349643374616)) (node (lf 1286173) (lf 1695939) (lf 8523833435) (lf 14362001475))) (node (node (lf 1409359877) (lf 1433763) (lf 1540282755446259734) (lf 3326245)) (node (lf 112710479093893) (lf 846776247694688404) (lf 140202833862875) (lf 3457393)) (node (lf 117108525670533) (lf 117111478853765) (lf 15906480301) (lf 11275624488)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 140754267504860) (lf 126457259802696))) (node (node (lf 1105927) (lf 3288719375) (lf 14967070931) (lf 3506487)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 123710025212065) (lf 3359103)) (node (lf 188423) (lf 113812943986823) (lf 663601) (lf 1335403)) (node (lf 417827) (lf 1712209) (lf 9445881521099197104318) (lf 136353804124246))) (node (node (lf 13356032135) (lf 3288702993) (lf 12839366271999003951132) (lf 3342663)) (node (lf 15944596496403) (lf 103916399665309) (lf 1892455) (lf 126453501706256)) (node (lf 101715094446217) (lf 110514274869385) (lf 1126035161941164210) (lf 136350717116456)) (node (lf 1368103) (lf 1008921229322190992) (lf 3449251) (lf 1368103)))) (node (node (node (lf 1106053) (lf 101716168335497) (lf 121510330785989) (lf 3522841)) (node (lf 110510650499205) (lf 1387141674136125476) (lf 6510338139) (lf 3375457)) (node (lf 99516071190675) (lf 1630403) (lf 8120770601) (lf 98966515908636)) (node (lf 33537050976269) (lf 1679437) (lf 2056411) (lf 15435874371))) (node (node (lf 2483200005) (lf 1053944579064430754) (lf 999917328870719638) (lf 3244331)) (node (lf 113261375774854) (lf 170427658059798) (lf 140202699612375) (lf 3391859)) (node (lf 1237015) (lf 13758931077) (lf 8523735087) (lf 1335363)) (node (lf 6375530511) (lf 7449747535) (lf 140753327849660) (lf 139651399532616))) (node (node (lf 1543626759) (lf 11879702695) (lf 16846119067) (lf 3350935)) (node (lf 1812111379) (lf 12819341499) (lf 1153045214564942032) (lf 3506559)) (node (lf 118207768879239) (lf 127008023109831) (lf 679987) (lf 17046683683)) (node (lf 1466531) (lf 6510223437) (lf 141304358969569) (lf 15772418144))) (node (node (lf 22541666164743) (lf 401425) (lf 14832853205) (lf 3260747)) (node (lf 46731190509587) (lf 12685058205) (lf 127008828350631) (lf 10939990040)) (node (lf 828750302635278472) (lf 936859236700815496) (lf 17114783975) (lf 109963242962996)) (node (lf 6912598055) (lf 5704933395) (lf 3383707) (lf 6912598055)))) (node (node (node (lf 1204359) (lf 828755251310133384) (lf 120960574963860) (lf 3522845)) (node (lf 92919001391241) (lf 101716973740197) (lf 69825498701903) (lf 3514795)) (node (lf 117110136283283) (lf 46734412161093) (lf 1007723) (lf 117658213859356)) (node (lf 10478164980977407000588) (lf 7315628109) (lf 16846119099) (lf 1597547))) (node (node (lf 11074084997) (lf 11879686309) (lf 9076798001593970114710) (lf 3375413)) (node (lf 10035389090457605750796) (lf 136901614280873) (lf 1144037465621446862) (lf 3424633)) (node (lf 1677910023) (lf 47834058006599) (lf 140203773452463) (lf 14227767331)) (node (lf 157236471185422) (lf 14966989007) (lf 210015244730462) (lf 14227955796))) (node (node (lf 9597689991) (lf 16040452263) (lf 53332555816989) (lf 3473729)) (node (lf 12013707411) (lf 16845856923) (lf 1153045214430625952) (lf 10939924496)) (node (lf 153933305790484) (lf 7896134315035445444742) (lf 2023635) (lf 13087604776)) (node (lf 99517413531813) (lf 114912858284177) (lf 3187075) (lf 15772467302))) (node (node (lf 22541666230281) (lf 97318457409680) (lf 15101305045) (lf 3391829)) (node (lf 46731190542357) (lf 21475328048) (lf 1108012517094375590) (lf 13087473688)) (node (lf 120407060603027) (lf 630851) (lf 3080313) (lf 126455917625396)) (node (lf 127005338443943) (lf 14698586323) (lf 3293455) (lf 127005338443943)))) (node (node (node (lf 1597587) (lf 1433773) (lf 1761367) (lf 3522847)) (node (lf 7379454317793297612932) (lf 101716973625493) (lf 6376054863) (lf 3228009)) (node (lf 99516071190661) (lf 117111747322053) (lf 2056427) (lf 15771861020)) (node (lf 103914654638235) (lf 14027432077) (lf 17248919773) (lf 17047249022))) (node (node (lf 11074183301) (lf 15906218149) (lf 6376087635) (lf 3522869)) (node (lf 6493974569610265067656) (lf 136351858458792) (lf 193520556818524) (lf 3187075)) (node (lf 47830433718279) (lf 56630687883271) (lf 1144045712696787118) (lf 15033172003)) (node (lf 123705863905425) (lf 16040714439) (lf 141304358887647) (lf 123159664394326))) (node (node (lf 11208351879) (lf 3288719401) (lf 51132995575837) (lf 3178821)) (node (lf 12013756563) (lf 4094074925) (lf 15839543492) (lf 13087408144)) (node (lf 88520954929301) (lf 40136939708425) (lf 2056371) (lf 123156577386536)) (node (lf 11342749829) (lf 123709085556881) (lf 3293443) (lf 16644923512))) (node (node (lf 84122371432583) (lf 483379) (lf 15101304989) (lf 3424599)) (node (lf 29139004465157) (lf 2621488) (lf 843849) (lf 123155503644696)) (node (lf 119857237680274) (lf 12175328519692063703106) (lf 140754200477880) (lf 13422362691)) (node (lf 1035923583015338118) (lf 14698569875) (lf 3178773) (lf 1035923583015338118))))) (node (node (node (node (lf 548871) (lf 26940786647049) (lf 1531270608053633044) (lf 3424537)) (node (lf 110512261111943) (lf 837768498751226002) (lf 1826911) (lf 3277149)) (node (lf 83418980840614172431630340) (lf 680003) (lf 991305) (lf 139648178307096)) (node (lf 33537051025429) (lf 1794255) (lf 8523833403) (lf 14362894422))) (node (node (lf 2483101701) (lf 1532079) (lf 12617996332616565440534) (lf 3211559)) (node (lf 918828892453707908) (lf 846777897163456660) (lf 123710025162959) (lf 3482023)) (node (lf 117110136348821) (lf 13490495621) (lf 1957999) (lf 12080021539)) (node (lf 8117414157133615939724) (lf 8707854109071898083468) (lf 140754267504828) (lf 13422649416))) (node (node (lf 1543577607) (lf 7449485359) (lf 16846151899) (lf 3522871)) (node (lf 7674638256168252833928) (lf 4094124059) (lf 123710025113761) (lf 3383707)) (node (lf 712727) (lf 127008023060679) (lf 1657385143260282928) (lf 1925283)) (node (lf 811043) (lf 53331750412361) (lf 9445881518900173848766) (lf 139652339056726))) (node (node (lf 7305658333200028598407) (lf 401453) (lf 123709890978005) (lf 3457353)) (node (lf 29138736029715) (lf 12685107381) (lf 7449927719) (lf 136349106503696)) (node (lf 720660063086346376) (lf 114912455614601) (lf 17114800375) (lf 139649252048936)) (node (lf 3154452519) (lf 1728595) (lf 3482023) (lf 3154452519)))) (node (node (node (lf 1204357) (lf 101716168319113) (lf 117112149942421) (lf 3293467)) (node (lf 92919001325701) (lf 1387141674136125460) (lf 53332690001999) (lf 3408225)) (node (lf 117108257235091) (lf 1728707) (lf 1621361843396739112) (lf 10469531676)) (node (lf 51129237020685) (lf 5436448837) (lf 2056379) (lf 15436636262))) (node (node (lf 4630814725) (lf 3288703013) (lf 1108007568553951382) (lf 3260715)) (node (lf 26939175854089) (lf 20804059158) (lf 140202699579599) (lf 3252619)) (node (lf 1677910035) (lf 14295801989) (lf 69826438291503) (lf 1597603)) (node (lf 157231907782670) (lf 5436465167) (lf 2089087) (lf 117661971955796))) (node (node (lf 2617368583) (lf 11879702671) (lf 9224371956933029675162) (lf 3375425)) (node (lf 1812127763) (lf 12685107355) (lf 1013431976714698912) (lf 3539327)) (node (lf 83573018345606) (lf 118211393151111) (lf 1666398938913718322) (lf 17046986878)) (node (lf 1859747) (lf 6510223433) (lf 17249018081) (lf 136354475212896))) (node (node (lf 40133852209159) (lf 97318524493969) (lf 121510733455517) (lf 3293515)) (node (lf 46732801122323) (lf 12684992669) (lf 1108016365720846534) (lf 92369177608216)) (node (lf 828750302635262088) (lf 110514207752328) (lf 17114783959) (lf 116560312827956)) (node (lf 6912532487) (lf 6107619411) (lf 3178761) (lf 6912532487)))) (node (node (node (lf 1335431) (lf 828759099802173576) (lf 117112082825364) (lf 3359007)) (node (lf 110511187435657) (lf 101716973740181) (lf 6510338127) (lf 3539297)) (node (lf 86321931657349) (lf 46734143692805) (lf 1941739) (lf 123155772080156)) (node (lf 10478164998020038606868) (lf 14027432133) (lf 17249034477) (lf 16643981379))) (node (node (lf 13221568645) (lf 15906250925) (lf 1794139) (lf 3391797)) (node (lf 10035389090457605750792) (lf 136901614280857) (lf 1843297) (lf 3449251)) (node (lf 204823) (lf 56630687899719) (lf 131407143362735) (lf 14228414548)) (node (lf 88521223381137) (lf 16040730831) (lf 210015244632158) (lf 15772319828))) (node (node (lf 10134560903) (lf 16040583343) (lf 53332555767885) (lf 3506497)) (node (lf 10403111059) (lf 1548349) (lf 1892579) (lf 92368640737296)) (node (lf 1261021641035644936) (lf 8486430125394151096454) (lf 2023603) (lf 109962437656616)) (node (lf 11611218085) (lf 123709085573265) (lf 3227907) (lf 136354877866086))) (node (node (lf 40133852274697) (lf 1466419) (lf 123709890928797) (lf 3490133)) (node (lf 29138736029701) (lf 21475328048) (lf 1108016365720617126) (lf 109961363914776)) (node (lf 120409073885339) (lf 745549) (lf 141303956299961) (lf 15772057652)) (node (lf 127004935774343) (lf 14295916691) (lf 3326223) (lf 127004935774343)))) (node (node (node (lf 873787397950718084) (lf 1417379) (lf 1540282755446358086) (lf 3178789)) (node (lf 9887797121270329483268) (lf 846777897163571364) (lf 8523604055) (lf 3285391)) (node (lf 117108257235077) (lf 13758963909) (lf 1941613) (lf 136349911810076)) (node (lf 103914654638229) (lf 14832738501) (lf 17248919741) (lf 116561655005256))) (node (node (lf 13221666949) (lf 15906349229) (lf 14967087323) (lf 3359031)) (node (lf 7674566190327676371080) (lf 136351858458776) (lf 1585320401457348688) (lf 3219847)) (node (lf 5838675991) (lf 98531217785703672605851654) (lf 909361) (lf 15033720928)) (node (lf 88521156264080) (lf 13893165199) (lf 9445881521099734106334) (lf 126458199326806))) (node (node (lf 13355835527) (lf 3288719377) (lf 12839366271999406669852) (lf 3260741)) (node (lf 14161240211) (lf 4094074909) (lf 15839543460) (lf 109960827043856)) (node (lf 101715094462613) (lf 44535120437257) (lf 1859795) (lf 126455112319016)) (node (lf 12148121765) (lf 123709085524113) (lf 3326211) (lf 17046683755))) (node (node (lf 92918464454791) (lf 417811) (lf 14832804045) (lf 3473751)) (node (lf 46731190509573) (lf 21475328048) (lf 843817) (lf 126454038577176)) (node (lf 119859250954395) (lf 1695949) (lf 16712122552) (lf 13423370312)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3277077) (lf 1384489))))) (node (node (node (node (lf 548883) (lf 101716168335525) (lf 12544200348022960848916) (lf 3473689)) (node (lf 84122371432581) (lf 1482805) (lf 53332690034775) (lf 3293533)) (node (lf 83418980840616371454885892) (lf 811075) (lf 991273) (lf 10469269532)) (node (lf 51129237069845) (lf 1794243) (lf 13946306040904549089338) (lf 15033172035))) (node (node (lf 4630585349) (lf 1925295) (lf 122609976533143) (lf 3227943)) (node (lf 1171471) (lf 20804157478) (lf 140202833862871) (lf 3539313)) (node (lf 117110136283269) (lf 14295867589) (lf 8523735143) (lf 12080930868)) (node (lf 8117414155484147122316) (lf 1695823) (lf 140754267373756) (lf 15772221512))) (node (node (lf 2617319431) (lf 3154436111) (lf 14967070875) (lf 3391803)) (node (lf 1204243) (lf 8254890043) (lf 141302345490593) (lf 3408255)) (node (lf 5838659591) (lf 118210990497927) (lf 1007699) (lf 16643981347)) (node (lf 1351843) (lf 6510223439) (lf 17249067257) (lf 126458870415456))) (node (node (lf 1122313) (lf 3288670225) (lf 15101305051) (lf 3162443)) (node (lf 46730922074131) (lf 12685107357) (lf 6912794663) (lf 85772107743256)) (node (lf 828750302635278484) (lf 114362699792580) (lf 16712130791) (lf 12080144436)) (node (lf 2751782919) (lf 5839167571) (lf 3514795) (lf 2751782919)))) (node (node (node (lf 1335429) (lf 828759099802173604) (lf 121510330671253) (lf 3326235)) (node (lf 110511187370117) (lf 1387137825643986964) (lf 69825498701911) (lf 3440993)) (node (lf 99516339626131) (lf 1859779) (lf 909419) (lf 109961632350236)) (node (lf 51131384569877) (lf 6241787981) (lf 17114816731) (lf 876611))) (node (node (lf 9463472261) (lf 4094042157) (lf 1108003719927611542) (lf 3309867)) (node (lf 44533509398543) (lf 170427658059798) (lf 1144037465621479638) (lf 3375481)) (node (lf 1677910035) (lf 7822338331541218279556) (lf 110621361574202983892762670) (lf 13422362659)) (node (lf 157236471218198) (lf 6375989319) (lf 1720444884832075870) (lf 123159530176596))) (node (node (lf 2617434119) (lf 16040468655) (lf 1810525) (lf 3408193)) (node (lf 10134659219) (lf 12819325107) (lf 1153045214564941984) (lf 83572547584016)) (node (lf 1253401) (lf 127007486173319) (lf 2056439) (lf 98967321215016)) (node (lf 1351717) (lf 6510223377) (lf 141304291852512) (lf 139653010145376))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 14832853149) (lf 3342667)) (node (lf 15944596496389) (lf 851282596235411612) (lf 1108016365720846502) (lf 98966247473176)) (node (lf 1269787) (lf 114362699792520) (lf 16577781975) (lf 117659824472116)) (node (lf 88859811084653856798556166) (lf 5839151123) (lf 3293453) (lf 88859811084653856798556166)))) (node (node (node (lf 1597575) (lf 828759099802157192) (lf 990909030104334484) (lf 3440927)) (node (lf 110512261177481) (lf 103916265447589) (lf 8523620447) (lf 3457383)) (node (lf 99516339658901) (lf 46734412128261) (lf 1958123) (lf 126454307012636)) (node (lf 88521223397525) (lf 14832771277) (lf 17249034461) (lf 16644595832))) (node (node (lf 11074117765) (lf 12684992677) (lf 6376104027) (lf 3424565)) (node (lf 10035389090457605734408) (lf 136901614182553) (lf 53332690051153) (lf 3506553)) (node (lf 5838675991) (lf 47833655336967) (lf 1144045712696983758) (lf 14362001443)) (node (lf 123705863938201) (lf 14027448463) (lf 141304358985967) (lf 136353669906516))) (node (node (lf 11208302727) (lf 16040452239) (lf 53332555767837) (lf 3522881)) (node (lf 12013723795) (lf 4094124085) (lf 15235326117) (lf 98965710602256)) (node (lf 153933305790472) (lf 8486466157489704943750) (lf 2056419) (lf 116559507521576)) (node (lf 99517145063557) (lf 123709085556937) (lf 3252619) (lf 139653412798566))) (node (node (lf 40134926082057) (lf 434227) (lf 15101305037) (lf 3539285)) (node (lf 46730922074117) (lf 2621500) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 120409073868947) (lf 647235) (lf 17181909238) (lf 136351522422836)) (node (lf 127005338427527) (lf 14698602707) (lf 3457297) (lf 127005338427527)))) (node (node (node (lf 1089541) (lf 1532077) (lf 1540282755446358038) (lf 3227941)) (node (lf 86321394720901) (lf 846777897163571348) (lf 8523604047) (lf 3309935)) (node (lf 117110136316053) (lf 112713432342661) (lf 1941709) (lf 139648446742556)) (node (lf 6936696433977169445004) (lf 15906480325) (lf 17248788669) (lf 117661166649416))) (node (node (lf 13221798021) (lf 1433647) (lf 16846135515) (lf 3408183)) (node (lf 7674638247921714299016) (lf 136351858360472) (lf 193520556818512) (lf 3277179)) (node (lf 188435) (lf 118211393167559) (lf 7449747505) (lf 15435874339)) (node (lf 303139) (lf 16040845519) (lf 9445881521099734106302) (lf 14362173526))) (node (node (lf 11208417415) (lf 401455) (lf 12839366271999406604316) (lf 3211591)) (node (lf 7748434236364146507923) (lf 4094009373) (lf 15168209060) (lf 116557896908816)) (node (lf 101715631349911) (lf 12101424440460528091144) (lf 1859763) (lf 11275165736)) (node (lf 12148056197) (lf 1008921229322191048) (lf 3350935) (lf 17047576702))) (node (node (lf 110510650499207) (lf 12550840499) (lf 121510330736797) (lf 3490135)) (node (lf 46732801187861) (lf 1597507) (lf 8121016393) (lf 10201423896)) (node (lf 981886983818403986) (lf 1679555) (lf 17181909176) (lf 14227767363)) (node (lf 22542605918217) (lf 1744981) (lf 3293461) (lf 22542605918217))))) (node (node (node (node (lf 9518817198302440767492) (lf 101716705222823) (lf 1531274456545656852) (lf 3490073)) (node (lf 92918464454789) (lf 11363464594523139899412) (lf 69825498701915) (lf 3318163)) (node (lf 86321931657363) (lf 1614019) (lf 598057) (lf 92369446043676)) (node (lf 51131384569883) (lf 1053962173398220994) (lf 2089211) (lf 15033983072))) (node (node (lf 4630618117) (lf 1925307) (lf 1108007568553951430) (lf 3195179)) (node (lf 9961593105863934074886) (lf 20804157462) (lf 140202833862863) (lf 3359091)) (node (lf 6641530511650192507012) (lf 117111747289221) (lf 8523735119) (lf 548899)) (node (lf 8117414157133615890572) (lf 6376005711) (lf 137454792966332) (lf 136352864600136))) (node (node (lf 4764803079) (lf 7449468967) (lf 14698569883) (lf 3277117)) (node (lf 1543675923) (lf 11585104750433446281242) (lf 141302345474257) (lf 3441023)) (node (lf 118207768879251) (lf 127007083520135) (lf 1007667) (lf 16644333688)) (node (lf 1368227) (lf 53331750395977) (lf 17249067233) (lf 15033262176))) (node (node (lf 13745036271623) (lf 401449) (lf 123709890977949) (lf 3244363)) (node (lf 29139004465171) (lf 12685058221) (lf 13208364209366475784230) (lf 10200834072)) (node (lf 828746454143238280) (lf 936859236700815496) (lf 16712130775) (lf 13087703092)) (node (lf 6912548903) (lf 6107603027) (lf 3547567) (lf 6912548903)))) (node (node (node (lf 1597573) (lf 792726454291169416) (lf 120960574963908) (lf 3440925)) (node (lf 110512261111941) (lf 1387141674136010772) (lf 6510338135) (lf 3490145)) (node (lf 117108525670547) (lf 1613893) (lf 876643) (lf 116558702215196)) (node (lf 51131384569869) (lf 6241755205) (lf 17114816699) (lf 1925187))) (node (node (lf 10000343173) (lf 7315234853) (lf 1108007568553853078) (lf 3326251)) (node (lf 44533509398537) (lf 101716973658265) (lf 1144037465621479630) (lf 3408249)) (node (lf 47830433718291) (lf 1630279) (lf 140203773452495) (lf 13423108168)) (node (lf 157236471218190) (lf 14027448519) (lf 210015244730478) (lf 126458065109076))) (node (node (lf 4765048839) (lf 11745419407) (lf 53332555817045) (lf 3440961)) (node (lf 10403094675) (lf 12550824091) (lf 1153045214564843680) (lf 9663963152)) (node (lf 1261021641035644936) (lf 127008023044231) (lf 2023651) (lf 11274838056)) (node (lf 10773096719422698307588) (lf 123709085573321) (lf 3162371) (lf 15435915366))) (node (node (lf 40133852209157) (lf 97318457409704) (lf 123709890928845) (lf 3375445)) (node (lf 29139004497941) (lf 12819316910) (lf 1071983720075411622) (lf 10201096216)) (node (lf 10404369013426366930962) (lf 114362699776136) (lf 2039929) (lf 123157382692916)) (node (lf 96218610196615) (lf 14430150867) (lf 3211535) (lf 96218610196615)))) (node (node (node (lf 1335443) (lf 10994736881380318609442) (lf 120960574849172) (lf 3490079)) (node (lf 110512261243017) (lf 103916265447573) (lf 6376087639) (lf 3539303)) (node (lf 117108525703317) (lf 11953832472922519257092) (lf 1925347) (lf 10469859356)) (node (lf 88521223397517) (lf 15906513101) (lf 16846266557) (lf 17046683715))) (node (node (lf 13221601413) (lf 11611185293) (lf 6241869851) (lf 3506485)) (node (lf 114910844690577) (lf 101716906541208) (lf 1585320401457348688) (lf 3539321)) (node (lf 1677910023) (lf 56630687948871) (lf 1076488969238724782) (lf 14362632278)) (node (lf 123705863938193) (lf 14966972615) (lf 141304358953199) (lf 139652204838996))) (node (node (lf 13355786375) (lf 1450033) (lf 53332555702301) (lf 3547567)) (node (lf 14161207443) (lf 4094124061) (lf 15906414757) (lf 9664225296)) (node (lf 153933305774088) (lf 1646665) (lf 2056403) (lf 117659019165736)) (node (lf 12148088997) (lf 114912724066449) (lf 3260675) (lf 16643981419))) (node (node (lf 79791760605864921497911300) (lf 3959857203) (lf 123709890863261) (lf 3359063)) (node (lf 46732801155093) (lf 21475328048) (lf 991335) (lf 117657945423896)) (node (lf 102265051635858) (lf 745539) (lf 140754200477880) (lf 139650057355316)) (node (lf 783718705347707014) (lf 14430134419) (lf 3522833) (lf 783718705347707014)))) (node (node (node (lf 872488965) (lf 1925293) (lf 1540278906820018198) (lf 3309861)) (node (lf 112710479126669) (lf 828761849185206420) (lf 123710025195735) (lf 3375473)) (node (lf 99516339626117) (lf 14295834821) (lf 1941677) (lf 11274616867)) (node (lf 8117288054694580748428) (lf 13758931085) (lf 15906611389) (lf 123158724870216))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 14832853147) (lf 3424567)) (node (lf 7674638256168252850316) (lf 1531963) (lf 193520556802128) (lf 3416479)) (node (lf 5838659603) (lf 127007486189767) (lf 7315529777) (lf 15436374118)) (node (lf 319523) (lf 16040714383) (lf 9445881521099733975230) (lf 15772336214))) (node (node (lf 13355901063) (lf 3288703017) (lf 12839352759550854397980) (lf 3227975)) (node (lf 1220629) (lf 11658617006051033448476) (lf 15839297700) (lf 117657408552976)) (node (lf 101715094462601) (lf 114912455614661) (lf 1728691) (lf 15771959336)) (node (lf 6641602578041397330052) (lf 941365585509941392) (lf 3416479) (lf 139654620758136))) (node (node (lf 92919001325703) (lf 12148170899) (lf 14832803997) (lf 3539287)) (node (lf 46732801122309) (lf 565315) (lf 8121016361) (lf 15771828248)) (node (lf 119859250946194) (lf 1794253) (lf 2056315) (lf 14228676692)) (node (lf 2751782949) (lf 1531274456545771588) (lf 3375385) (lf 2751782949))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a322c2c5110b09 0xa8a3f0c6030d66 0x10723f1c11f03aa 0x15142d847e587ca) (w 0x204046801a8fcf 0x17a433b84208fd3 0x1fb60aa87eb8bfe 0xa2a3f7c48f0841)) (q (w 0x12ac21347f181ee 0x1b0c33b47f38ad6 0x1fde361863a8feb 0x54415387f98bfe) (w 0x1ff607b87fb84ea 0x1ffe2a9855d09d9 0x16ba400c13b02a1 0x75c15048038a4a))) (q (q (w 0x201e2af840b100b 0x20262a885570b75 0x6560ca80cf02ed 0x69c405c2cb02fd) (w 0x1fd42ff480d833e 0x16c42a382a6901f 0x179436386411023 0x204e33c867d0bc2)) (q (w 0x1fc37182650ec1 0x152420e407980f2 0xec087801a902b 0xa9a40bc40f0822) (w 0x206e0a1881984ea 0x10aa40ec5870b41 0x15b41a9481f8ad6 0x1b02410c4290856)))) (q (q (q (w 0x50c20f48238d86 0x126c409841c904b 0x10ba413c3e50286 0xcf4214c4290aa2) (w 0xc84209442f8946 0x4d43f74829824a 0x20ae2e2881c8fdf 0x15ea416c7750eee)) (q (w 0x15342d0482f8562 0x1b0436186ac9063 0x104241ac5711067 0xacc2be4837823a) (w 0x20ee41b87b51073 0x172c41ec2b50af9 0x1dd43b7874d107f 0x19dc361866e9083))) (q (q (w 0x18d4359860e9087 0x18d635f864c8c1f 0x1a22422c5870b49 0x212636088478d86) (w 0x1a9c2a5484b897a 0xacc3b046a78bd2 0x17142ba484d855e 0x21461a28062909f)) (q (w 0x19c2429c7f70c61 0x215e34588558d7e 0x13c233bc8470ced 0x1a4434748598686) (w 0x12f442ec65310b7 0x18d631a863290bf 0x2186364885b0975 0x218e2ef86330519))))) (q (q (q (q (w 0x16b2432c3430859 0xc6420748678a8a 0x1d3415a877490d3 0x161c2d1486b909a) (w 0x21be1a2842890db 0x192a438c2b10af9 0x171c42248738d86 0x21de3fb864a90eb)) (q (w 0x21ee17c8879854a 0x21f638d82b50e0d 0x105a43fc5530539 0x18ec15248818632) (w 0x221613a828c9107 0x1f0a143c275050d 0xbe2443c5630ace 0x4743db488990ee))) (q (q (w 0x179435a488b8eee 0x19aa446c68f0ae2 0x85c1bc862d0d0e 0x22462b38578911f) (w 0x444449c27f0539 0x225e088801a912b 0x18ba44cc3450035 0x1aba317c2170bba)) (q (w 0x15c444dc6330d7e 0xfbc208489d910a 0x22863f3841a913f 0x1042451c2e90b49) (w 0x11f41c348a588fe 0x217417c48a788d6 0xe4c1b648a9897a 0x1afc31948ab86d6)))) (q (q (q (w 0x1d1c3ca801a915b 0x19cc34886368f2b 0x18de13a8403051a 0x1b02339c857097d) (w 0x18d417d487390e6 0x19ce3398406915f 0x15da458c5c50aed 0xc2444c45778562)) (q (w 0x131626285a49133 0x22ce0e281c70421 0x1ac632786b30d61 0x15c420188550d5d) (w 0x21ba45bc3e5116b 0x16042d8486f893e 0x22ee2c4844a9173 0x100a45ec46d070d))) (q (q (w 0x18b410b48bf8a92 0x23062b185788c5b 0x228a461c47110e9 0xe6c1c348c588f2) (w 0x15342d248c78876 0x1f9c20e48c98aea 0xd2419f879c9197 0x233e43b82f4919b)) (q (w 0x354468c32b0035 0xe6c1c3843d0ac2 0x1e940e384110826 0xec01c84dc91a7) (w 0x208446980cd0036 0x205a469c3ef038e 0x49444b48a7914e 0xe841cd84d8912f)))))) (q (q (q (q (q (w 0x23563d2843b070e 0x15842218325070d 0x103c01d801b01a2 0xfbc46988d50822) (w 0xc243d283510f36 0x13a403081c70aca 0xc6423d841691a7 0x158246ac3f1070e)) (q (w 0x6c1c3827f087a 0x104c20883210632 0x105a46ac89711aa 0x1fa418c836f072a) (w 0xc661f883f3070e 0xc643f4c31f0825 0x42c00d43198612 0xc2418c88d78236))) (q (q (w 0x236613382fa8633 0xdba46dc26710f5 0x104a46ec3c100ca 0x231c20848df8656) (w 0xfbc21588d70826 0xe4c1cb84d8918f 0x1bd4159876a91af 0xa0c2ca856091c3)) (q (w 0x231c0ad81470822 0x120c2d848c787de 0xa9409485471042 0x17a431d86c10556) (w 0x103a410c2f90c96 0x233c15248e3864a 0x239e089816a91cb 0x23a62b085950821)))) (q (q (q (w 0x1840e3833f0631 0x23ae18f84dc8633 0x23522c8c5910ac1 0x152414548d5838e) (w 0x238e23d88e291db 0x229a441c5e91105 0x71c184835107de 0x141c37948a780c2)) (q (w 0x1b1c33e88a091df 0x18fc32085e10bca 0x1baa450c48d054a 0x1acc33c48ef91de) (w 0x106c478c6c70cf3 0x151c2a485b111e7 0x16ea450c48d1142 0x1acc31f48f58b0e))) (q (q (w 0xaa247bc6c70c7f 0x1aac2e948f98286 0x23f6003862911f7 0x23fe0e381fb03ed) (w 0x2282480c2e70451 0x2402481c1e1065e 0x23ec333490185c6 0x18ea47dc379000e)) (q (w 0xab425e8847908e 0x9d414442ad891e 0x241e246841a920b 0xcbc2e288a10e05) (w 0x125425e490983c2 0x242c44186889217 0xfd42c4856104e6 0x7842b28309070e))))) (q (q (q (q (w 0x1bdc1a486ff09d2 0xf2c2e287031212 0x243628e84d89107 0x814487c51d09b5) (w 0x15942bd85070dd6 0x162c2b0491189d2 0x6c11489138502 0x136426d832903a6)) (q (w 0x9d415249158a3a 0x220e4888882922f 0xbae17282eb0451 0x136a45ec4811179) (w 0x93c054491183ae 0x176e2ee85da9233 0x1842eec1c703ed 0x2476348867c9237))) (q (q (w 0x196418b491f8c82 0xde433286598ba2 0x248e14882b69243 0x6c449c10d1125) (w 0x242437b47e38fc6 0x220e44186f30686 0x1002484c5890ac1 0x8a2492c45501fa)) (q (w 0x16242c583870a42 0x22f417585a90b4a 0x249e18784dc917b 0xa32494c51d070d) (w 0x15942ba492b839a 0xbd2441c883125b 0x106a497c4b910ba 0x18d417a493187ca)))) (q (q (q (w 0x245a499c28b0c6b 0x12fa49ac5e90c76 0x19dc25c49378796 0x24ee13382f89273) (w 0x9d4210891f0551 0x179c304491f8276 0x24f61e684bc8c13 0x1a49fc0f10e11)) (q (w 0x25062ea85d38ba6 0x1d4a4a1c4950971 0x24ec3ab49459276 0x1c40aa49479142) (w 0x250e34589429293 0x77a2c8c3f50b21 0x179c321494b807a 0x253613f801a8c87))) (q (q (w 0x22124a7c1f10451 0x179c31c495181ee 0x18e647e82168bcf 0x1ea447ec5070ec5) (w 0x2556314821692a7 0x2532333c66706f1 0x2536151829d03aa 0x2532350c6a30d41)) (q (w 0x37c07b87770562 0x25661fb891292af 0x7640e9801b0452 0x257622a867292b7) (w 0x158416781a50e3a 0xcb41fa803b006e 0xc3c4ab8229070e 0x16642c9851f0a3a))))))) (q (q (q (q (q (q (w 0x256c26d84dd0b36 0xf2c283876303e2 0xc242e287dd0f52 0x13a403081c70aca) (w 0x255e1fe83490686 0x256e31986bf0c01 0x255e2b289570ae9 0x2082491c2051245)) (q (w 0x2f24afc75304ce 0xf41c9839f0132 0x141c4af409989b2 0x264369495f8612) (w 0x9244af882104d2 0x16241c381f7049e 0x159418485610a32 0xd242748061038e))) (q (q (w 0xd0c102892312ae 0x136204cc88303c2 0x2641fb801b007a 0x13a403081c70612) (w 0x15841fa89288133 0x248c04c85130b26 0xd2427485650612 0x21e44a24099925a)) (q (w 0x20862b2857a849f 0x3dc14640998132 0x248e09987fc90f3 0x73a494c4830855) (w 0x1c2e785d10c36 0x257e16988e4928b 0x198c1e5892706b9 0x1da21aec6050bc6)))) (q (q (q (w 0x17a431d835d122e 0x3dc49f435d8bfe 0x178c1ae81568bc7 0x198e06c828286bb) (w 0x112c2b082cf0451 0xe1c2cc85930a3e 0x136c289891509b6 0xbfc4a249158612)) (q (w 0x19bc43c8403037a 0x18ec13185e90c62 0x245c43d812d026e 0x24fe07b82750ffa) (w 0x24fc3b9890f070d 0x71c00d801d03c2 0xfdc1fa830900c2 0x1840e3891507c6))) (q (q (w 0x7c40fd834909d2 0x25862a385b0922b 0x18ec3608963854a 0x1a244b3c5e912cb) (w 0xf3436d4969897a 0x2a405e89690796 0x243c196803707ba 0xac448a848309ba)) (q (w 0xc2441082070412 0x13a403081e10966 0x2641a4834307fa 0x220c4ab856503e2) (w 0x1c3416d88e4922b 0x1e943b488bd04ea 0x18e24b5c1e1038e 0xb5416d87050e2e))))) (q (q (q (q (w 0x4b4181825d04c6 0x1ff449f887b11ca 0x2574384463984ea 0x1bc31c4709924e) (w 0x178c384835d00d6 0x9d44af435d8796 0x144c28c87730b46 0x15dc4b5835d117a)) (q (w 0xc240fd81f1122a 0x7840e38565065e 0x220c1a4834309d2 0x2740d340998132) (w 0xf2c24a896886bb 0x1c2613982a08c73 0xbe245ec1e10c71 0x22f44ab49158c9e))) (q (q (w 0x141c3a648bd9106 0x55c3f084be924f 0x255e28f84da927f 0x18ec4aec1330555) (w 0xbe44b5c64b0bd2 0x78445e875304ce 0x26604c88830686 0x3dc48b87f902ad)) (q (w 0x25b642a8600917b 0x17462e885cf000d 0x10023f1c2b10fc5 0x1904155496f88aa) (w 0x173a4b8c67d0bca 0x107a2e7c0070cb2 0x196609d8801101e 0x115425c497387ca)))) (q (q (q (w 0x10044b6815092eb 0x6f40e0887892ef 0x25ee2b2882e92f3 0x5524bec30f07fd) (w 0x3dc4b9497f826e 0x8c2e94981865e 0x18c431489510baa 0xb6412e85e9042e)) (q (w 0x18ec096813705aa 0x22f43fe88e510f6 0x180a2e9c275054a 0x18a632785d58d66) (w 0x174a359c2f902a2 0x26043c087350f7a 0x22843bb45d383c2 0x22f60f0832f0eda))) (q (q (w 0xcbc3f7813512e1 0x241a4b8c88303c2 0x12fa49cc48d1272 0x193434582f90a7a) (w 0x10042d786710bbe 0x1f0c0f082a50a8e 0x115404c89710b8a 0x1b0431d888301e2)) (q (w 0x19c42a482a48ce3 0x2482338c63b03c2 0xd6c24884870792 0x101c25c84bf004a) (w 0x17fc337868902ae 0x115407886710bd2 0x1f0c3de87811106 0xd6e04c89710b8a)))))) (q (q (q (q (q (w 0xba43f1896b128d 0x25c43e1835b0e22 0xc242e285d3117a 0x1840f081c7065e) (w 0x16f204cc8830132 0x2642ba435b8b0e 0x1bc0ab40998aca 0x18e446945d381e6)) (q (w 0x22843d583430692 0x17143db81e1065e 0xe1a04cc099125a 0x11a431cc283044e) (w 0x23a4208839b01aa 0x18e42b046718826 0x103c2ca847b08d2 0x19c4066801b0076))) (q (q (w 0xc241a483ef0856 0x13a403081c70aca 0x1d5c283879c8c73 0x1b0629e84bc8ce3) (w 0x25a23f1c4e911d5 0x234e38688bd8796 0xbd416d83cb0ed1 0x25944b485e90c96)) (q (w 0x17a60f0849511a6 0x205c1f788bd0f39 0x71c18485e908fe 0x1f8c24a806103c2) (w 0x22842b2857b040a 0x1594197857b056e 0x25122f4c09903c2 0x8c096813704c6)))) (q (q (q (w 0xa3c0a8815705f6 0x179431986030ca6 0x1a3434785df0bc2 0xf2c28384bd0d16) (w 0x229c38e80ef05b6 0x1f0c1a183490f52 0x1d240f0832f123e 0x1f0a2efc7dd0f2e)) (q (w 0x120c31c85e1891e 0x17143bb80990bbe 0x177e441892d0bd2 0x7c415889011299) (w 0xcfc46a45e5838e 0x1d8c28387a90bd3 0x13a42b287dd0bca 0x71c03088970b8a))) (q (q (w 0xc242f445e58612 0x17a627480610aca 0x10441cd8469070d 0xc241a883ef0826) (w 0x1524283824e8c07 0x7ec338844d1272 0xfcc468424f865e 0x225c1278411082e)) (q (w 0x78418481c700c2 0x225c2f486030692 0x179418481c700c2 0x93e49680990bbe) (w 0x7ec127822503ed 0x25a2127c061038e 0xf2c1a48671091a 0x1d7c2f487530c06))))) (q (q (q (q (w 0x71c030889703c2 0x1794127882f0612 0x159449680990bbe 0x93e19584dc8133) (w 0x5522efc549083d 0xbe22f2c2fb0c52 0x3cc0ab45e98c96 0x18e624784bc8c53)) (q (w 0x12f2338c1290551 0x105a347c4210cee 0xc7c1b747e38656 0x20be18f840e902f) (w 0x220e3ab848d0ec5 0x2e4060809f07b9 0x217425f48978366 0xd0c283876890bb))) (q (q (w 0x17143bb88a10eda 0x15bc0f082b310d6 0x15942bd8099065e 0x1a3a453c5650aea) (w 0x252c26c48bd8796 0x1372468c51d121e 0xa0c00581df065a 0x23441c385890ac2)) (q (w 0x234c1fa838691a7 0x88c11288c711a2 0x15d415a81f70432 0x15940e383490af6) (w 0x26427480610612 0x1d5a274c8a7050a 0x24406048c79142 0xbe412b82690dbe)))) (q (q (q (w 0x1c440d986de91a3 0x239417c82db04d2 0x18ec361864b11a2 0xebc4818275122e) (w 0x18418483510776 0x13a4453809903c2 0x18ee13a88da8777 0xcbc0f083bb118e)) (q (w 0xab21ddc4e9114e 0x9d41e582ad8286 0x7842e287c30f52 0x13a41dd8575114e) (w 0x123c49843bb8aca 0x245c32086910cfa 0x13a63db87c3065e 0x231c45381e10c75))) (q (q (w 0x89418c84e9065e 0x171403081c703ee 0x15942ba857b056a 0x26445383bb0686) (w 0xad42bd409983c2 0xc6631a828883ef 0x245a1ddc3ef0855 0x18ee35f84e98c7a)) (q (w 0xa2a33ec2b30af5 0x21dc15548a790a6 0x172c3e648c785f2 0x18ca468c92d0132) (w 0xebc26546338c76 0x234e28387a88c77 0xa2a46ac5cb1259 0x17144684903915e)))))))) (q (q (q (q (q (q (q (w 0xfbc20948d1925a 0x1564118829a923f 0x13c2118c2330b46 0x8a2119c56509a6) (w 0x128c21349318a62 0xfd424f8426928b 0x1f944218400928f 0x252e1dc85389087)) (q (w 0x253623a83d509a1 0x133234ac6a30d29 0x239a4b2c49f08ce 0xbc0b248e7811a) (w 0x454151496982d2 0x25c63fa86ac92d7 0x260601780310545 0x260e28484ff0f41))) (q (q (w 0x13c24c2c5250f5d 0x474209498780ae 0x262e2ae829a9313 0x26224c6c55d053d) (w 0xe5c268498f87de 0x176e2ed80069323 0x10a24c9c49f0851 0x21cc2d94995894a)) (q (w 0xbde29282f7132f 0x207a4ccc34706d9 0x99c17b499b894a 0x195632b865485ef) (w 0x10424cec8f10839 0xebc1b7499f88e2 0x268e26984ea9343 0x1862421c3e51085)))) (q (q (q (w 0x1ac417c46198cae 0x15342e149a58ae2 0x16448c45c18b82 0xa0e0e4828280b3) (w 0xd5229ac5150a69 0x145429b43558612 0xd4e18483528a6f 0xfea1a8c30906a1)) (q (w 0xc1c19643fb8616 0x7e60e381f8865b 0x77a29cc5150a71 0x159c2ba41df838a) (w 0x198e16786628b87 0x252a48cc5670af5 0x6fc0f6494b8a2a 0xc5e17f831683db))) (q (q (w 0x14b219dc3010675 0x6f40e7452d8a1a 0x269e0a182aa839f 0x1a118c2e70461) (w 0x175c00345d98bb2 0x175e3138216800f 0xb1a10bc62b042d 0x19941bc42c78c8a)) (q (w 0x18ae33483788c4f 0xde2322c66b06f1 0x1aa42a543798cda 0x161635e85848a97) (w 0xb1a309c6c30c25 0x1afc2a542c78d7e 0x17d635185f48a97 0x185a303c6910c0d))))) (q (q (q (q (w 0x195c30846178d22 0x17de32b85f68c23 0x175a313c6b90c4d 0x1aac30e45d78d76) (w 0x189635586248c3b 0x1a6232bc6ab0cbd 0x1a6c32d465f8d56 0x1e34d80068cb7)) (q (w 0x18aa10bc69b042d 0x1a1c2f6462b8d36 0x17c634385f08bdb 0x182a2fec6870bf9) (w 0x1a1c342460b8d0e 0x176634385d88ccb 0x17ca322c6870c89 0x192431045f38c92))) (q (q (w 0x1836324860c8c43 0x6a1c0c3810035 0xc1c00d430b8616 0x19263c8801a860f) (w 0x6a17ec2fd0035 0xc3400d43098612 0xdf61be801a861b 0x6a1c2c3850035)) (q (w 0x1dec00d46698ea2 0x19b63bf801a8cd7 0x6a342c7990035 0x1e2c00d46878f06) (w 0x1a66378801a8d23 0x6a34dc7870035 0x1b6400d46a38ece 0x6600c83868037)))) (q (q (q (w 0xe1a354c72b070d 0x541c3400f801e 0xe1e3a186a8802b 0x1922331c1c90cc5) (w 0x1ca417e46498e82 0xc360e5830c85fb 0x19aa334c7210cd1 0x1ccc336466b8e5e)) (q (w 0x1a163a586848cdb 0x1a42343c7370d0d 0x1ba434c46918e7e 0x1a6e39d869a8d33) (w 0x6a351c7250d45 0x21dc178401b8da2 0x643ca46a99036 0x1aae3ec800f002a))) (q (q (w 0xa9a35cc143054d 0x5235dc6cb0c86 0xa2a35ec4a1094e 0x9fc14f46bf9136) (w 0x46c33446c383ae 0x94c17746d18216 0x1b662c388f50b7e 0x1aa2378c5250ee1)) (q (w 0x229c40d46a985b6 0x1ac42b8472b84ea 0x1d0616d82f48d63 0x23ea3a1c0390535) (w 0x101a3a8c3e907ce 0x3c40ab876792da 0x161c2df477b88aa 0x1e0e09689408eff)))))) (q (q (q (q (q (w 0xde23c3c4871171 0x55a3c5c3c50792 0x122425c40ed81da 0x11342bf85a48f23) (w 0x12e225bc4b70b62 0x113c24387871092 0x226e13d82a68f33 0x121c25c48a7825a)) (q (w 0x15ac3bf48b9889e 0x1e46227879091f7 0x4ae072812b02a1 0x215441187e70801) (w 0x26a625c868b0d12 0xa9a4d5c4a90d55 0x21543fb84010a92 0x4cc0a886010bfe))) (q (q (w 0xb7c10b8646935b 0x1e00385fa85bf 0xbf22fdc4950b65 0xd9a323c111024a) (w 0xcf43f949af8682 0x26ce23d88689363 0x1a124dac5470549 0x26de3ee800f002a)) (q (w 0x25fa4dcc3c9097d 0x4dc3c149bb80d2 0x26f609982a68f07 0x20424dfc6190359) (w 0x1a2432188119046 0x9e42a549c18d26 0x271612185ae9387 0x271e18182ff07fd)))) (q (q (q (w 0x2712121c2430b65 0x109a4dac23f136a 0x24024e2c56d0686 0x27260e3851504a2) (w 0x4124e5c23f0555 0x3d40ab4007800e 0x29c0d8410580da 0x394070845e939b)) (q (w 0x199c31589410d06 0xa842ac85a481c3 0x273e12081b08ab3 0xc1a4e8c34309d5) (w 0xfbc43249d3807a 0x274e0e289d293ab 0x275e09484830851 0xc224ecc5830b5d))) (q (q (w 0x1f840aa49db8032 0x96412f862c93bb 0x3c00a868684bf 0xbd24efc7bf0032) (w 0x193c17a49e18caa 0x208c2d949e38baa 0x265e4cb82f893cb 0x279e240846d0d55)) (q (w 0x20424f4c58b0b4d 0xfbc4e248118fee 0x27ae1a1836c938b 0x27b6213805f0295) (w 0x26ec09581051281 0x1244243864493df 0x27ce3fc82aa93e3 0x121e24884870ccd))))) (q (q (q (q (w 0x26de3ee8019136d 0x16ca4f2c9e50d11 0x171443649f58d96 0x27de3f084bc90db) (w 0x156c27849f982ae 0xd144ed49fb8862 0x1fdc15349db867a 0x44418449fd8c96)) (q (w 0x20a61f7882893ff 0xc761eb831d06dd 0xa82500c3430851 0xf441b64a0384fa) (w 0x13ac12885dc940b 0x175448a4a0789e2 0xc76044831c922b 0x28261b6803306c9))) (q (q (w 0x104a2f4c8110bd1 0x215c2004a0b8222 0x1d0c14e48578972 0x283612985368e87) (w 0xd9a47dc8fb11ea 0x27b440f4a0f80a6 0x28461fb830a93db 0x212625c88490b59)) (q (w 0x14e2509c495132d 0x96c17c4a158766 0x285e4e3877c84b7 0x12e250cc1e90549) (w 0x95c1094a1b911a 0x124c25e4a1d83c2 0x28862548426943f 0x288e42a86af0ae1)))) (q (q (q (w 0x234427649c7938e 0x158c2d588d189d6 0xedc2128350944b 0xf3c267442580be) (w 0x28a62a586c4944f 0x23022bcc5cb0af1 0x4640b548c18b92 0x13042624a2b811a)) (q (w 0x131623884168983 0x261a516c6c90b65 0x19dc20e498780aa 0x2140b54a2f8972) (w 0x2041854a318226 0x10ac1db83529467 0x159c1fb842d146b 0x28e629285b2946f))) (q (q (w 0x50c3f24a3b892a 0x28fe4c684dc947b 0x1372520c3c106d1 0x135c20a4a438a9e) (w 0x13ac04c84ec948b 0x149448e8a2c8133 0x291e26984da945b 0x10b2524c4d309b1)) (q (w 0xc7c20b4a4b87de 0x4940888668949b 0x15942698098949f 0x16b629385ac94a3) (w 0x1dfa529c3ef081d 0x61c0d64a558ac6 0x295e1f58a2e830f 0x541e78a0f085d))))))) (q (q (q (q (q (q (w 0xd14231840d08de 0x10d421c8400941f 0x6fc0e082a48873 0x296e09d841e94b3) (w 0x6ac316860b02dd 0x1b5c17c80ab04c2 0x1c2c39381b702aa 0x9864b885708157)) (q (w 0xc0c180897194b6 0xc0c07b88b494bb 0x288c1ff4a5f85fe 0x29863fb86ac9447) (w 0x9d41538a638ae2 0x299e269856094cb 0x29a62b3842706a6 0xad4535c4fb0e9d))) (q (q (w 0xa2a537c14b14db 0x34c5374a7184ea 0x109c1a187890856 0x29be22284470ace) (w 0x111c222814b0855 0x29bc5344a738ace 0x111422384490706 0x10aa534c2850cc6)) (q (w 0x159c222844701a6 0x103c01d841094df 0xacc5378a7294eb 0x542534ca690eca) (w 0x1d9e07884550ece 0x274a534ca691231 0x29be151829d04fe 0xbe2539c6431035)))) (q (q (q (w 0x29e633f8a778caa 0x29ee24d88130845 0x101a53ec0f112e5 0xbf253fc0f108aa) (w 0x12344094a81819e 0x4ec2e287971507 0x2a16180830314b6 0x6b2543c5cb0f09)) (q (w 0x123433f86190286 0x1e142e28797120e 0xc0c18085750b96 0x2a26534878102da) (w 0x2a2e2d9852314a1 0x296a546c5cb0ae9 0x19fa547c3030602 0x126c4dfc423137e))) (q (q (w 0x5b418183010286 0x1e0454485630f2e 0x46c5404a6994d2 0x50c2478a2e9503) (w 0x2a4635685709513 0x29743c046a78d4e 0x33c01d81269527 0x10fc2238411081e)) (q (w 0x4841908416952b 0x2a662818778952f 0x297c4de827905bd 0x2740d381b30dde) (w 0x97413482d30dae 0xbf417c82f5045a 0x115406f870b02e2 0x190c42a8a170806))))) (q (q (q (q (w 0x15c435b86af0caa 0x1e3439383030efa 0x2a5254dc43f05fe 0x191c54082fd0242) (w 0x111c54d8411019e 0x85c2c24a95887e 0x4cc08c86ee9537 0x29c3b281ab0542)) (q (w 0xbf42f782db03b2 0x5cc0ba85d70e16 0x1c9c1ba82bf059e 0x5d60b680030f1a) (w 0x1d9406780d91009 0x20160c082db02ee 0x209254ec2d305e9 0x2a62412c3030602))) (q (q (w 0x20143854a9f87b6 0x1b5c54f84cb036e 0x974134874f02ea 0x269417a822d04ce) (w 0x1adc32a8619153a 0x1e1421f84450ae2 0x5d65348793152a 0x2092402c12914c9)) (q (w 0x29a62b886ad0fea 0x98420f4a958f02 0x2a8e0ee82a09543 0x15a4297833f09d5) (w 0xc2a553c4d3154b 0x1ca420883f30fc6 0x26c08181909553 0x97c13285ed0bfa)))) (q (q (q (w 0x14000878d0e4e 0x9fc0be400186e2 0x1d3c157829d04fa 0xb6c16b87650002) (w 0x2aa4226847f0e16 0xbd417c82d3045a 0x5b435b86550c22 0x654083fd029a)) (q (w 0xabc04dc1d70545 0x65c16b870a8207 0x17bc05e80c10bae 0x2b436b80a70122) (w 0x1ad442d84bd0782 0x1e3439383750ae2 0xbd411682570006 0x18640d78241014a))) (q (q (w 0x2b632a82f902da 0x175c13c82010549 0x1d3c13280a70bde 0x6bc1168241015a) (w 0x190c30c82f505f2 0x1e3439383750caa 0x15c2001c16d0006 0x64600180ad8d6e)) (q (w 0x65e13381030e9d 0xb542a5823f1535 0x65c3b28275122e 0x43be840301be) (w 0x215417a82d3045a 0x1adc35786550c86 0x64424a8571134a 0xbfc3c687270606)))))) (q (q (q (q (q (w 0x63c28377060a 0xc1418182c51385 0x60ba80008323 0x18ea0cbc4fd0f11) (w 0x28440642018946 0xbf40bc800f0143 0x6d40bc42418f1e 0xb1606f88b484bf)) (q (w 0xdc625183cf0995 0xbf40bc81130481 0x15b44e8424186e2 0x148c3c4837589a6) (w 0x120c132899709fe 0x24c265874f0dae 0x58c1ea8797012e 0x36c06980191336))) (q (q (w 0x1e3c1b88241019e 0x13dc3c442419532 0x130421583718ada 0x36c06982cb05a2) (w 0x9040da825f02f6 0xc0c1808a7a8483 0xc044df425f8286 0x20943c044fd8606)) (q (w 0x9840ba80010482 0x17b64e3877c8483 0x17be00c800f05f9 0x1df42fec44d138d) (w 0x18ee19183668c23 0x9042fe84710ef9 0x3f414540018002 0x17f62b6842c8483)))) (q (q (q (w 0x1d3a4cdc23903bd 0x15b443249c38a0a 0x271e13e817e90cb 0x169a4e8c34306d5) (w 0x18740e74a7b88fe 0x33c09082fc8c3b 0x2a6e2c388c49503 0xa7415081d70579)) (q (w 0x33c2b782e91553 0xb2c5544aab81b2 0x364067856f02f6 0x2aa60ba80011556) (w 0x26f2555c4d311d5 0x9d42b886b70c86 0x1bbc5548765155b 0xfbc5494aa98002))) (q (q (w 0xbf42388a751527 0xa840ea82bc955f 0xba44e38ab1853a 0x100c06f80f10e16) (w 0x15c43b286af10aa 0x15bc17f830314be 0x5d455786ef0efa 0x2aa417e80010dde)) (q (w 0xa842ae84dc938f 0x140c3bc81dd0646 0xba4181840301be 0x1abc42a8a7f0e16) (w 0x297c3b282ff0ae2 0x8b416f4aaf8dde 0x26d455ac1911567 0x191c5584ab785ea))))) (q (q (q (q (w 0xb6c07786be9563 0x2ac43b282750ae2 0x6040be82cf0596 0x1df4377856f02ea) (w 0xbf44e38785155e 0x104235fc0011552 0x1c2c540847f1526 0x1e14557877d0d7e)) (q (w 0x1bbc55482fd138e 0x202c2d240018002 0x17142c3817908fe 0x4ec54189068d7f) (w 0x5e24e3c3030602 0x1e041f78a7508fe 0x1afc3cb82fd138e 0x2a0419584c48d7f))) (q (q (w 0x155c2d282cb02fa 0xbf42e5847114ea 0x46c23f87e282fb 0x1e1435f86ef02f2) (w 0x169a0bec2fd02fa 0x47c55146bf8a3a 0x21544a14a8185d2 0x250e17f830307fe)) (q (w 0x15d2549c6430d71 0x2aa62e28aa38ac6 0x1e5a3a1c2b30e85 0x250e4a18aaf9552) (w 0x7f412b820f0e9d 0x19448b82f903c2 0x1954321860902ae 0x100c31b8675039a)))) (q (q (q (w 0x7f617f830301ee 0x44c0d3802d02c5 0x2ac624a88a88c6f 0x1b5c55cc3cd04d2) (w 0x1bbc17e86370366 0x1e4c2e2879703fa 0x185c0d646378002 0x4a41538641092a)) (q (w 0x1e5c13a816d0c6e 0x18de00087930b8a 0x2aee2d2858b02fd 0x1d9440581750c6e) (w 0x5e44a1844d1502 0x1e4c0be877d05fa 0x2aea0bec1750002 0x5e440585cb08f2))) (q (q (w 0x1e4c0ba817d0f0a 0x172c462417d8002 0x5f4167817e8c6f 0x170c3c0417d82ea) (w 0x133e1e984ce859f 0x202e21583b70859 0x624a1c5670855 0x34c06d878f1016)) (q (w 0x21b42574a818ace 0x10ac35f84750742 0xdec2b380d301b6 0xacc14e43a19502) (w 0xc0449c8aae90db 0x64a540c44d0606 0xb6c07e828b0c1e 0x1bbc436876504ea))))))))) (q (q (q (q (q (q (q (q (w 0x11c4385877d14fa 0x1134540878508f2 0x33c06c816d0602 0x171412f879681b3) (w 0xe843c080d90b4a 0x11d428e85a881b3 0x1e0421584a30032 0x36c3c785cb04be)) (q (w 0xedc257419381a6 0x97c3c0842b085a 0x34c06d81930f2e 0x9d44de41938f2e) (w 0x15342c3819284bf 0x171452a40d981b2 0x190448e88248327 0xba43b282750d72))) (q (q (w 0x12ba0bdc2cb02f6 0xedc2ba85cb0b8a 0x36c2b3842b085a 0x3640bd878101a6) (w 0x43c9817502fa 0x10441cd84128003 0x73412b820e81b3 0x5ee1a487f282eb)) (q (w 0x1de20bec9fd05e9 0x183e3c483a189f2 0x245a132c26505f1 0x17242ba4a5583ce) (w 0x126c27e45c98ac6 0x29de1338a7689fb 0x1e22540c64304bd 0x2aee3a784fb125a)))) (q (q (q (w 0x2af6213805f0855 0x1bba1a5c34b0851 0x159c2bd82b503fa 0x159c1f78abc83fb) (w 0x2b061588a6a957f 0x185c3204ac38eca 0x2b1609989bd035a 0xd1418f808306d5)) (q (w 0x13e40fe87790efa 0x1d942b3857b056e 0x2b042bd4ac7829a 0x15ea560cac70ace) (w 0x456086ef14da 0xef429c4a6d8ace 0x2b0627884eb03ea 0x52563c34f0465))) (q (q (w 0x10b421483b107ea 0x1742b3836d1156 0xcb426e4ac980aa 0x16e42ba4acb921e) (w 0x13ac02e84291582 0x1e241a784d309e2 0x29b62b3800114da 0x26fa560c05d0859)) (q (w 0xc0c18084830286 0x171449649bf82da 0x24743648a8a959b 0xc04545c907091a) (w 0x28541b64acf8606 0x1e5c5678a86942b 0x29b43c08acd125a 0xc0c07b8402950f))))) (q (q (q (q (w 0x190c47c4acf85fe 0x2b4e2a8857495a3 0x13e43c44ad5933e 0x16ec50685be95af) (w 0x13f43cb4a0d8ac6 0xf3c00a8449141a 0x1e3c4df84c907aa 0x2b5c3bc878502da)) (q (w 0x5e2224c7810286 0x44224843f08f2 0x11263c285cb0f0a 0x227ec6430549) (w 0x11265438a6d0892 0x22824dfc31f09b1 0x1bbc15a874f03ce 0x15d42b18797138e))) (q (q (w 0x29b43c083010afa 0x271e2248a870f12 0x23c4506c48d1471 0xc042e28797120e) (w 0x23cc50648f18606 0x23ce24683030602 0x1e2422488f1138d 0x11265368781150e)) (q (w 0x23c613a82db0515 0x11244e3ca690f25 0x26c424a8796941b 0x113421f84b9002a) (w 0xfbc3c780d90822 0xbd41228ab281b3 0x26f40d5827905f2 0x19543c6872712ba)))) (q (q (q (w 0x2ad2122c6190c86 0x1c9c17c82f51396 0x26c632186550f1a 0x1df43b38acf0489) (w 0x1ad442a885b01b2 0x5b417f85710d5e 0x37c50687810002 0x11243c9860902a2)) (q (w 0x11243c98a990dde 0x2b62248793015a 0x2b206cc3ef1365 0x2292056c6ef0266) (w 0x1d9e1f78245822e 0x1a9a534c44502f1 0x1a9e182830304ea 0xd141a781970ef1))) (q (q (w 0x10a42418002832f 0x1adc2818779068a 0x1e0405681490ae2 0x11243c98001141a) (w 0x2b62a788ea8007 0x5e2536c34706d5 0xdc455e41798022 0x111c0088a6906e3)) (q (w 0x2adc17c417982f2 0x190c411878d0e4e 0x1adc35786ad0caa 0xdc2543ca5f0ae2) (w 0x1e5c543877d07de 0x6043c087850b8e 0x15342ab8abc86e3 0x2ace0cc85a4950f)))))) (q (q (q (q (q (w 0x2a1c1b88479099a 0x28343c081790dde 0x11243c980030f0a 0x1b242d841798002) (w 0x6b456286170a8e 0x120c25287970266 0x1e140b686ef02f2 0x5e650687810006)) (q (w 0x1afa1b8c9910b51 0x5423c82cb05a2 0x11142518a6902fe 0x10a2168c0110f1e) (w 0x5e41688149032e 0x1e4c0008a0d0f02 0x600187850892 0x132a001c2af1385))) (q (q (w 0xc6c1b3417987aa 0x2a740d0419787aa 0x15c454986b685a3 0x1afe08e8a4c8893) (w 0xbd412d81910155 0x1c2c0db86d70266 0x186442a840301e2 0x1adc35786550c12)) (q (w 0xbfc002878d0606 0xfdc06e400586ee 0x2ae0a3810904fe 0x376217886f0029) (w 0x17ba0c8c3f30821 0x1ac417d45ef802a 0x17be3c785ee8d63 0x3721a5c1490695)))) (q (q (q (w 0x2040a48345032e 0x65e3c78a9501bb 0x112a437c3cf06dd 0x77426e855508ca) (w 0x2ac1fa849f05fa 0x65c43785ef0002 0x15560eb89c28157 0x2ac1aa84d309ba)) (q (w 0x2ae0cb886f06d6 0x2ae05583d506dd 0x9fc2aa8003053d 0x2ac19182fd0212) (w 0xfcc3f44003832e 0xc04b89c28157 0x3c4168870a8007 0x1432a88550806))) (q (q (w 0xc0c2b886b70d5e 0xff4308800105fe 0x65e26984dc800b 0xb1400180050ddd) (w 0x103a002c2ff0606 0x1e02168c3ef141e 0xc0432382d112e2 0xc7c26283030f1e)) (q (w 0xc37780050efa 0x1624f88ba8007 0xb12001c0031531 0xb163be82ff0606) (w 0x1b5c168c26905e5 0x127c25185ee8aab 0x132c241841b0f02 0xc0c1808555153e))))) (q (q (q (q (w 0x106c04f85548837 0x6d40cf81a105a6 0x100c22680fd0e16 0x195442a87f5142e) (w 0x1adc35786ad0dde 0xbfc181857114be 0xb143be87650002 0x3f445a42c58006)) (q (w 0x106a2aac2ff0606 0x6840cf82d3073e 0x11cc0008117082e 0x1ab43fa86b70caa) (w 0x1bba162c2c50ae2 0x190c13a82c5137a 0xc3b285710d6e 0x1b5c13489a4858b))) (q (q (w 0x112a162c2c5036e 0x17021cfc4a10b1a 0x1d0220dc3b10766 0x15c435b85c18caa) (w 0xc3b282c50e16 0xb1618f83648007 0xe5c20785570b41 0x159c33e46118726)) (q (w 0x21be2e585c28c8f 0x206245ac2670bd1 0x1bbc3b289718276 0x79c3a782b50562) (w 0x1e043c4852509ce 0x158c2b385650f2e 0x1e4a182c3050602 0x1bba273c003125a)))) (q (q (q (w 0x24743a782b5151e 0x15f4182864109f6 0x1e242ba85670f02 0x2646001879309ce) (w 0xad4377813b054d 0x264434b864314d6 0x159c3c0857d04ea 0x1e2400187930aea)) (q (w 0x1e4c2be8ac309ce 0x139e27387890006 0x139a34bc00b0295 0xe00187930b96) (w 0xbf2273c3f51579 0x6e41ef49918216 0x283e2b28a66941b 0x190c34a83050af9))) (q (q (w 0x15d4547867f0cf6 0xc1441e86ee860b 0x1e22167c2cf1576 0xc3c2856511e6) (w 0x19ee3508542860b 0x1d3c27d8a8b0f11 0xc0c180857b056a 0xc3c28a850dde)) (q (w 0xc165578305059e 0x1a561198ac9140d 0x159c3c782b109a6 0x27d2479c7810686) (w 0x12f429e89f58c86 0x4a44e085e9054e 0xfbc4e288650906 0xadc13a81fd0efa))))))) (q (q (q (q (q (q (w 0x1e140a688f30eca 0xb3c2e287970006 0xc143c085670af6 0x21961fb886491e7) (w 0x134c1a185670d29 0x23cc37781f70d2b 0xc143c085670f1e 0x27042a084bc91e7)) (q (w 0x10b42418129132e 0xc3c28525084e 0x1d940fe877d07de 0x1d3c2b3857b0562) (w 0x1e5c479878909f6 0xc143c082cf0b8a 0x17bc234882e942f 0x3641f78a17067a))) (q (q (w 0xac43b281fd0efa 0x1e2427d874f0af6 0xc143c0856711e6 0x285e158891891e7) (w 0x2af406f83490c05 0x16cc2418151084e 0x190432186070d96 0x180e1f78567054e)) (q (w 0x120c425c84b0b65 0x1bbc30181290856 0x1df41f78919056a 0x285c3b2827503fa) (w 0x141c3a78a510a46 0x1de41e583a10f12 0x1e3c2e2879711e6 0x159c16780030f0a)))) (q (q (q (w 0xa9a0fec3050f02 0x82c1b542cf8252 0xe862a887e8860b 0x12fa301c117113d) (w 0x37c226815711ba 0x26c246ec7e9081e 0x1df452f8a7f0266 0x1abc42a86b705fe)) (q (w 0x1e4c00187850ae2 0xfbc46e48f383fa 0x182442d88f3063e 0x15c43c086b70d6a) (w 0x1e14281877914ba 0x23760fe87930006 0x42c1c0808106d5 0xcf418f87e90236))) (q (q (w 0x1e4c39485030ef2 0xfbc46e86ef03fa 0x1ca623d84690bde 0xc4479c9910fd1) (w 0xd941b7855b0682 0x26c618f84d909be 0x1fa401880811321 0x137c1d7855b06d6)) (q (w 0x264618f89b109b2 0x204046880911e5 0xd941b583b10766 0x77c47548f3863e) (w 0x26242a78097011a 0xebc40485bb06de 0x161c47983b70772 0x16ee4c8851f063e))))) (q (q (q (q (w 0x16642dd89390f2d 0x113418183011322 0x1ca43c085030ef2 0x1e1423d84690bde) (w 0x1bbc0fe87930006 0xfbc3f445bb91ba 0x1ca61d883668bdf 0x1df2479c48f0971)) (q (w 0xc0c22685bb1446 0x16ee0fe879305fe 0x271a49cc3ef105d 0x11542f6498983fa) (w 0x1e4c001878507fa 0x47444f45ed83fa 0x1adc32a8a9c8f0b 0x7f43c989918ae2))) (q (q (w 0x161412d82169363 0xb5416c86d70b56 0x169417a81b30b9a 0x1e3439389b10342) (w 0x1a9c2bf800106ee 0x1adc32a85550e16 0x1abc42a840301be 0x24e43be82ff0ae2)) (q (w 0x140c3bc88dd0dde 0x1e040fe87930006 0x618185bb1312 0xba408a81031385) (w 0x43b285ed0e16 0x237437789390efa 0x7f43c985030ef2 0x62dd89890f02)))) (q (q (q (w 0x1362001c3f50855 0x156c0fec4dd1336 0xdde06f892a842f 0x5a22aac10b0155) (w 0x11c420745858102 0x17b62e3881c8b77 0x47414f46a788e2 0xcc01d81668daf)) (q (w 0x1c9e16485a88ddf 0x1de60eb8109053d 0xaa211bc23703bd 0x64336478d902a) (w 0x20763d98015001e 0x10a4215834f1421 0x93429c48dd8ada 0x75c13e829a9257))) (q (q (w 0x266e1f28aa09313 0x27524d8c56909d5 0xf40ef49c38ada 0x8a417589e8938f) (w 0x3ac07f85da93ab 0x5400c869893d3 0x12508c6ff001e 0x52002c46507ea)) (q (w 0xa9a511c3cf07aa 0x1fdc09d8a5d902a 0xb241144a5f8fea 0x29a62d285a10476) (w 0x28862b583f51441 0xf9409a82610839 0x21a6237886894d7 0x1fd4154804f083d)))))) (q (q (q (q (q (w 0x51435b86ad0c86 0x2a1624688ca828b 0x2a2e320891d0fc9 0x1c7a547c81b0286) (w 0x7040df82b511b6 0x7040df84fc91b7 0xf2c049872c89fb 0x1a4c49e84bd0d9e)) (q (w 0x123446d816709fa 0x1b3c048871e89fb 0x13f254ac26904ce 0x236c48c44fd81be) (w 0x236c27e873491b7 0x13f42e2874889fb 0x13f42e5873889fb 0x1ce424a85e889fb))) (q (q (w 0x4a42e285cb0e92 0x125445a48db952a 0x17142e587490e72 0x1b3a45ac2b50e3e) (w 0xb6c38281b304d2 0x1fdc32582f905ea 0x236c0b581bf0556 0x21b2367c129116a)) (q (w 0x7040df855312be 0x1b3c39182b30af6 0x1f9a27ec0df09fa 0x126c130841d106a) (w 0x1b3e4f1815084c3 0x1072130c13504c1 0x1c40ab486790ce 0x21b653182a480e3)))) (q (q (q (w 0xa7a45ac5cb0af9 0x2b4435b48db8abe 0x172c436874492bf 0x2962436c1c1037e) (w 0x13ec39e49e394c6 0xac438f85750aca 0x1d144368a958afa 0x4ec154486d93c6)) (q (w 0x2a762ad88ea9533 0x2a544f1c9e30e89 0x2a7e2b88744952b 0x21de17c887714b1) (w 0xac424689190e69 0x13ec292871f0b66 0x1cf2436c86d0e72 0x190c365886d12f6))) (q (q (w 0x21b60df81c1054a 0x21b438f826710ed 0xa943fb86ad153e 0x21b63a481c1037e) (w 0x2a5443685c513c5 0x21de159882090db 0x16ba448c2b31121 0xe741964a9591ee)) (q (w 0x7040df88f89543 0x7040df8a9891f3 0x15ec2a986d69533 0x29060328a408daf) (w 0x7040df895f0ae1 0xc7c20a47458e8a 0x2abe42d88f292bf 0x2a6255ac39706dd))))) (q (q (q (q (w 0x1c8c0de895110a6 0x11344be485390da 0x197632e833a92a3 0x13a24bec4531371) (w 0x7040df857f0a96 0x70e43687230386 0x1d14280892d0e79 0xcbc1e0836489d3)) (q (w 0x228424684b7061e 0x11e4226873907fe 0x3f416987050b4a 0x216c365828d0512) (w 0x190432188ad10aa 0x158c3a489170c7a 0x6fc274872d0aea 0x70c3a281bd0382))) (q (q (w 0x1c7c1f2886d0e46 0x214c3738745056a 0x1b9a0e1c7450afa 0x7044bc828d09fa) (w 0x12de4368723037a 0x21b439181bf0c66 0x16920e1c7450386 0x18cc14744e988f2)) (q (w 0x169420882d301be 0x11c42ba854d0aa2 0x1c8c0de81bf0b96 0x152e0e1873110da) (w 0xb6c2d2847f0e09 0x18f4456828905a6 0x7040df854d054a 0x1cc44368723037a)))) (q (q (q (w 0x2a120e1c5750386 0x4ec3218a830d96 0x70c2e287491532 0x18f22a5c54b0e72) (w 0x7040df82a510c6 0x6f64368723037a 0x70c2a586e709fa 0x13f604b81628387)) (q (w 0x1fdc35681c3153d 0xec426841c391f2 0x117e1c6845e8a97 0x11fc44f80df0379) (w 0x6fc47282db0e0a 0x1cd443687230382 0x1fdc52c41bd8386 0x12dc39841bf8c62))) (q (q (w 0x159c2ba81bf037a 0x21920dec1c30e6a 0x11c441741bf828e 0x70e23f889e8383) (w 0x267a1b8c47506e1 0x6f44f144b787de 0x15fe1f78942837b 0x262319c5631161)) (q (w 0xe5430840998aca 0x1b9e15787788c23 0x28da36bc2b30dad 0x15ac47d47058022) (w 0x12b41c184b08e3f 0x13bc2a784f2895b 0x13be13f86e68963 0x13ce3b080950dc5)))))))) (q (q (q (q (q (q (q (w 0x1b9e3b080830f29 0x1c8e227845306f1 0x16a42ac85571489 0x48c174847f0b4a) (w 0x173e0de85ce8e5b 0x228a398c5c711e9 0x16a239ac58908da 0x1fd43c64739873a)) (q (w 0x203c3f2473d8fee 0xb04152474582a2 0x1d26097841c8583 0x10c23bcc12513fd) (w 0xaa23c6c56b07ea 0x592407c13f04f6 0x1782429c1470212 0x16d42b045e1892a))) (q (q (w 0x126c46545b58b6e 0x24c2431c1430b6f 0x21962b484f50a2a 0x169a2a5c54b0999) (w 0x15142d6486d88f2 0x9d44fe82f28b5b 0x17403084289143 0x14c02b84289163)) (q (w 0x15b41a1894691cb 0x4d424b841c91f3 0x1986330833a91f7 0x3a3f8c2770fe1) (w 0x1682498c3d907a6 0x156c20a49438a3e 0x251e09a8154882b 0x25e625e838d0971)))) (q (q (q (w 0x1d422e8c1bd0ba1 0x6f42ed4751837a 0x25060de89408bb7 0x18b22ecc1bd0bb1) (w 0x6f4317462d837a 0x25560de89548c5f 0x223a2ebc1bd0bad 0x6f416f488f837a)) (q (w 0x26e60de89ee85bf 0x1a070c1bd01c1 0x6f43c14007837a 0x6f60de89e88f07) (w 0x1e524f1c10f0cd1 0x24ca4f4c1070226 0x1a0a4f7c49512c2 0x176a4fec45f0c56))) (q (q (w 0x39c0d681af0092 0x6ba073c0f9030a 0x6f40b781ad0092 0x1a04073845f01d6) (w 0xea41bc86270c1a 0x143425c84bd12f2 0x194c42d864b0c26 0x1e7455587ba8093)) (q (w 0x3e62ec862c81cf 0x27bc17a80010091 0x16cc3c385b10b06 0x3dc4994049892a) (w 0x6f62a8882e830b 0x12602489e10d95 0x1de03b85d10bd5 0x117e0e785d90c3d))))) (q (q (q (q (w 0x80e43c82030046 0x1f522f5c48d0b65 0x1d12306c5630aca 0x5434d461f8276) (w 0x1d163e48019001e 0x1a624f0c5db06f1 0x260614d898104fe 0x1c3a39cc39b0e71)) (q (w 0x253a4f7c0f701de 0x2394428494f838e 0x117a428c1491162 0x27fe144828b0052) (w 0x28de10c822305d9 0x7cc522c34f09e1 0x12143334a598ada 0xb6c1204a858916))) (q (q (w 0xc8408d84168483 0x2a7e32189709533 0x26fa55bc1e109d9 0x22124dfc5170a26) (w 0x1842754abb81be 0x195c19d4ac389da 0x3340b5433b8cce 0x79c4ae465782d2)) (q (w 0x144c28c85a29593 0x2b3e3fb8ac88b47 0x1f62568c4fb0ebd 0x208c4314ad789ee) (w 0x2b662b886ad0fea 0x198256dc13b0841 0x29ec38c46618bb6 0xaa42a48a5a94f7)))) (q (q (q (w 0x136c4e384d895bb 0x145c289821f138f 0x12340a185e895bf 0xec067830895c3) (w 0x123409d85e895c7 0x2b9616986b08bd3 0x58c08981070611 0xe9c4f04ae78366)) (q (w 0x145c289891095d3 0x190c41189629223 0x16ea4b1c6b70d5a 0xfbc53a4aeb87de) (w 0xb6c53d4aed88e2 0x29ee289851905a6 0xf9426c89510b4d 0x14641698a7b0f66))) (q (q (w 0x1e924a8c5170a26 0x2bbe3e889bf09f2 0x18ba177c2ef0b79 0x1c8c578c2d505b2) (w 0x2bd6049836c95e7 0xa6a137c1fb04dd 0x1845604af78aa6 0x2be618f83669583)) (q (w 0x89c112856305dd 0x1f22112c5190a2a 0x295423c87d10132 0xacc3af877305da) (w 0x89c28a821f056a 0x170c3df421f8a2e 0x14942d9848d044f 0x145428b80990fa2)))))) (q (q (q (q (q (w 0x3c4400822685df 0x11c423c87b30e32 0x87c37f82ef0f92 0x193c3fb88230baa) (w 0x168c16982f50c96 0x1f7428c85130b42 0x233c4b8421f844a 0x87e10f857c844b)) (q (w 0xa72113c9190f7d 0xb4c53d8773023a 0x16cc365865505ea 0x1f44292857b0aa6) (w 0x123428b85150132 0x17143ee89190f7e 0xbbe10f85cb0f92 0x16cc36386791479))) (q (q (w 0x2643e885250f66 0x1efc24685170a2a 0x1f242e287dd1232 0xbbe177821f0b96) (w 0xbbc15a82b315bd 0x205435d85b285df 0x168e246813b1506 0x2643e887198a4a)) (q (w 0x17143ee85170a2a 0x172c3e482ef0dfe 0x89e11388cf843e 0x145c28a809915dd) (w 0x28f610f85cb0f92 0x2643e882b115a1 0x145c28a85cb0f92 0x55a53dc21f044e)))) (q (q (q (w 0x18242f382f90406 0xf8c20086750caa 0x11344d484830856 0x4dc16982d90b4e) (w 0x1ff44998129025a 0x29ec3b980f704ea 0x1f743c785130a32 0x1ecc11385730b8a)) (q (w 0x1f2417786ff147a 0x233c3df821f0b96 0x87e0f089168407 0x89e28b851509da) (w 0x1aea177c9110ebd 0x1bc3c14513902a 0x145e2468ada8a2b 0x132a28cc9b90ccd))) (q (q (w 0x18bc3c546bb87b6 0x1d7e02f83508dff 0x12f23e4c26305e5 0xc3c45b47dd8f16) (w 0x244622984be919f 0x4ec023804515b9 0x7b42eb86229353 0x26e62b683ba8c47)) (q (w 0xbba51eca730d6d 0xbbe10187d90a0a 0x29ce10185050fb1 0xa2253dc20315ad) (w 0x4fc17989ff0456 0x179c42a82a712a2 0x1abc0a286550c86 0x1ecc1f285710d6e))))) (q (q (q (q (w 0x1e3c28187a5137e 0x1f64177877304ea 0x89a0a2ca730406 0x5143df856d14c6) (w 0x80c3ec8a7b0fa2 0x223a0a2c2ef0ee6 0x50c52e42038752 0x190c113c7f5091e)) (q (w 0x2552177c6b70d5a 0xcc19643a98c3a 0x1dce07f89408c3b 0x11723c7c5c70efd) (w 0x2482315c62b0d06 0x54c1d6802506b2 0x940ab4359883e 0x1f9421c83588f4b))) (q (q (w 0xf942008403071e 0x1b942e38a9a86b3 0x10e637686f90e06 0xc5a3d9c5830b61) (w 0x1a0c313865b0662 0xc5e1c7845d0d02 0xcc63cf84790e19 0x8da0c1c18305e1)) (q (w 0x14c43984035806a 0x4fc44d42378ad2 0x11760c682f4827f 0xbaa114c1450451) (w 0x51448042eb828a 0x3e0a2800e8c4f 0x6200ac1450029 0x51435e4019828a)))) (q (q (q (w 0x1a060a289da8cb7 0x29a206ec14501b9 0x51434a4683828a 0x1af60a28a228d2b) (w 0x24c23dfc14513a9 0x5144a747d1828a 0x1f6600786a2828b 0x226e1ea83cf136d)) (q (w 0x3c00c80150d21 0x6400a87d89203 0x7240e2829e9263 0x3c00c8668929f) (w 0xfe04e803e92a3 0x18b24dfc1d7147d 0x1dba4eac2d505b2 0x1bb24edc6f901ee))) (q (q (w 0x178e2f186e501fa 0x13324ffc1d7032d 0xba404d4a238b8e 0x55c52084bc8137) (w 0x290631385a4947f 0x1a6252ec39706d1 0x47e372810d023e 0x2542531c09706d5)) (q (w 0xb6422f4951802a 0x115438e445f8056 0x39407a85da94d3 0x248617f892094e7) (w 0x13b253dc07f0cd5 0x3c43804a9b9296 0x3c43814ad18e36 0x3c437c4ad78e3a))))))) (q (q (q (q (q (q (w 0x17144224adb8e26 0x13a62e584e8908b 0x1aaa56ec1d312ad 0x200256fc3d307b2) (w 0x25b61f2840312da 0x25de3808ad112ed 0x1f92577c07f0f29 0x1b3a57dc48d1506)) (q (w 0x1c0416982e915a2 0x181c48e835895fb 0x2bfe31e864110aa 0x8a24b5c2e912d5) (w 0x255c1144b018a3e 0x92431389891316 0x25c4c4c211042a 0xb8c36c4b0383ae))) (q (q (w 0x2c1614f85530546 0x13b2583c6550d49 0x166c26d4b098a46 0x2c36151898d1617) (w 0x26260eb88b31311 0x198253dc08b14f5 0xec5504b0f809e 0xa7c01dc4dd09b6)) (q (w 0x15ec550c54f0aa6 0x17142bb4b1183ae 0xcdc3474b138ac6 0x296a58ac48b078a) (w 0x11544974b17865e 0xb4c08f86f9091a 0x1c0c34c89810d86 0xb4c367411f83ae)))) (q (q (q (w 0x9fc361829b01be 0x1b3e0eb869b0276 0x2bec342810d0e39 0x1154544410d8276) (w 0x1dda086c3e5021a 0x4ec57d492f904e 0x2c66539878a9303 0x55258dc04500ed)) (q (w 0x1cc1348b1d922a 0x2c8612e82f8963f 0x15da58bc7f5162d 0x1cc22bbc1d71542) (w 0x1aaa550c52f0ad2 0x15da591c4a1094e 0x1ac0a945778562 0xdbc1d7835482a7))) (q (q (w 0x148c2584b2586d6 0x2ca615a8820964f 0x1f9415483ad161d 0x7e2587c3e5083e) (w 0x85410881f98492 0x3dc247861e8493 0x2cb62478a8e9657 0x12fa597c527111d)) (q (w 0x12843554b31879a 0x2cd63fb881a9667 0x2cde09a81510bfe 0x832551caa30e05) (w 0x278259cc1c5038e 0x2c9a59dc339066e 0x2a2c35c4b27865e 0xbe259ec48f1517))))) (q (q (q (q (w 0x50c59e4b3f84d2 0x2d0641387de967b 0xa2c14682d9039d 0x107c01583169687) (w 0x90414684030802 0x19044568855123a 0x9d41f282a70c7a 0x9b413582288057)) (q (w 0xf3442f8b3e84db 0xa2c22f8878862f 0x11d4355445f81ee 0x25343d34b4588ca) (w 0x125c015494d8f96 0x2d1e24d861e8057 0x29425a4c6890c71 0xc145214b4b9296))) (q (q (w 0x1694169872a860b 0x457f89708e57 0x17ea57fc13b01ee 0x26762468143133a) (w 0x161c2de83bd0efd 0x1dfe24d8a8a8b7b 0x2672545c3c501c1 0x1dfa5a6ca510a46)) (q (w 0x13723bfc2750286 0x13c25a7c32303ba 0x14143a94b5180ba 0x2d56282876296a7) (w 0x22ce39780971165 0x1d325abc53109d9 0x14143ad4b598a0a 0xc8c0ec819696b7)))) (q (q (q (w 0x2d7e54d84f096bb 0x19aa5b0c011140d 0x2d8e00c800f002a 0x1adc2e786090f49) (w 0x4e40978571116e 0x1e9627b87708b9f 0x15a4114814516ad 0x243618d890c96af)) (q (w 0x136a439c87312c1 0x77a11ac9c7046a 0x11b42d349618012 0x7845934b658b12) (w 0x2d9e23c8874964f 0x1f2c5b4cb2d0ee9 0xd6e29b835a96d7 0x2cba29bc5d913a9))) (q (q (w 0x162c5804b2f8a52 0x2db627d860c9603 0x2cb43e64b6f8aea 0x2dbc2e58b718b8a) (w 0x147424085a096df 0x2dd6554876296e7 0x294437d4b6f96de 0x2dba5bbc5230a4a)) (q (w 0x23dc51c4b6f8efe 0x1a6034815496f3 0x1dc25bdc2670bd1 0x2dbc3a6892d09f6) (w 0x2df42e2892e96fb 0x1d44fc492f96de 0x2df60da84d096df 0xbac2d28b010b51)))))) (q (q (q (q (q (w 0xd6e2de835a9603 0x284a164c2c905d9 0xcb40fe45bd84ce 0x9025c0c00b16ff) (w 0x2e1638a8b8384ea 0x1c545c282db115d 0x2e1612e89d4915f 0x2c025c3ca5f0bfd)) (q (w 0x24bc5b44b8988f2 0xf5c04f83a296d3 0xe8e28e831b0902 0x1caa5c5cb330999) (w 0x1f2c2e3858708f2 0x1cac354871a8e57 0x1d84133877516d2 0xbea395c92f0fbe))) (q (q (w 0x2534599485f90be 0x6d423c84cd0a96 0x1c6c5b487cb0b8e 0x1cac07b80fd0e02) (w 0x1cae49787750fbe 0x58a1aec11306b9 0x21cc4994b3393d2 0x1dd43bf872a90e7)) (q (w 0x11140bf472b925e 0x36c22383fa82ff 0x1d84283872a81b7 0x21cc17943fb925e) (w 0x111e13a8902888b 0x1e32395c34d09e1 0x159c2bc478d8952 0x2da60dc86ba9207)))) (q (q (q (w 0x23ea181c3030ea1 0x15b44fd475187d6 0x1986180866091f7 0xcea4fdc2af1605) (w 0xc0459d433b8602 0x20964128b0e8603 0x22d2449c2e91125 0xc544b64b038562)) (q (w 0x104407833b0cc2 0x1fdc1198a0703c2 0x122c24285ff065e 0x1c0c30f880112e6) (w 0x1f6c46a88770f9a 0x2b34269856509c2 0x2b343b143158a0e 0x1d8a18ac92f062a))) (q (q (w 0x2c3e3ea880f89f6 0x4ec4f9c9f302a1 0x115445186e49677 0x2aa45874b8d889a) (w 0x228c3864315862a 0x18ca5c7c44d08aa 0xe3c19d4b918566 0xc5641383148677)) (q (w 0x1dba5c9c3af09d5 0x2bfc3bb4b959246 0x78459d4aff8fb6 0x25cc269832f09e2) (w 0x2cb437c4b978aca 0xad45cb8b2d8dda 0x139459d4b97862a 0x2e544b98b2b0ee2))))) (q (q (q (q (w 0xc5415a8b97165a 0x2a8c2e48afe965b 0xc5415a8b2d0b96 0x22d459e87cc95ff) (w 0x2bfc319877704ea 0x2672596c77f15ff 0xad442088210de2 0x2bfc5a38b2d0dda)) (q (w 0x210618a81fb07ca 0xa7a285c1fb0a15 0x9cc041808f021a 0x1394154898903ae) (w 0x25f4542865f0a16 0x17fc30487f70d26 0x4ec0a889730c3e 0x22d43e687db0002))) (q (q (w 0x210458982b10f52 0x27ec381410d862a 0x2c4c3a587a9021a 0x1b3a086c3151082) (w 0x22d44c48083011e 0xaa609d8afb0562 0xaa43cf85cb0aed 0xaa61fe813b15f6)) (q (w 0x25c041808f023d 0x12cc1588b131312 0x26242778a7a823f 0x47e158811f0de6) (w 0x1e7c39d89fb0df1 0xaa408f857d0b96 0xc5442082b1021a 0x1c0c2e28aa2821b)))) (q (q (q (w 0x2d0a154c2b5023f 0x2d343b844e58c36 0x15de1588b108a17 0xc5408683571082) (w 0x126c51c410d87fa 0x186e40d88f7062b 0x1d7a109c21f0425 0x4345b5421f8772)) (q (w 0x50c0158a8e8cbf 0x1f5c3ba865f0966 0x3a015c10d0f26 0x2d0232fc3d5079e) (w 0x243c30e46cf821a 0x134c0eb89ff1312 0xf9453c841c8c3b 0x4343b0848f04ce))) (q (q (w 0x61c421475f8286 0x19fc32a861905e2 0x1d8413383e5083a 0x161c462871b0286) (w 0x1b3c3af87cb0b8e 0x25da0c3c10d0056 0x2b240f2896d0676 0x29f42ff87f7134e)) (q (w 0x1f5c1f287011002 0x175c32e433b8e36 0xb740f281e703c6 0xbc44d3841f05ae) (w 0x19bc32a86430fea 0x17d432845d78cea 0x9c01282f1016a 0x248416983c10dc6)))))))))) (q (q (q (w 0x116443a84c916d2 0x1e9c2008403089a 0x175c24b833b0906 0x231438d81870932) (w 0x1d7c3e585c70b0e 0x99c0a1802b0d9e 0xf9408687d70ec2 0x61e4fd8700804f)) (q (w 0xac3d387470276 0x187c0c3433b821a 0x43401587a70e8e 0x21d20c3c48f004e) (w 0xf944bb844d15fa 0x9c2c388c50676 0x1b3c3e585c70056 0x27ea0c3c10d030e))) (w 0x1e9c01381870e8e 0x13c02b021a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1108007568822427798),(2,123709756727450),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(19,540479789745111060),(21,810713909463523348),(26,98967322140813),(29,1017930077441392789),(31,59243416400319521383055493),(36,69825498415157),(44,13825794191),(52,1261030437330010119),(56,1261030437329993745),(59,178283314408939000453610389508),(60,9150274186628532469809),(76,1121527164602957921),(77,828761848581169300),(80,544759511306622050728527675525),(85,117111478452371),(86,135803981865124),(108,118211795853513),(109,117661972979867),(110,1013428127148482695),(112,17614157431096058850378155918396276740),(115,7896165820435117293640),(118,1261023840260128773),(124,262463237744553761983627837444),(129,846776247090618516),(130,1261054627659587589),(134,1121462283752087572),(143,136899399237656),(149,153937332346899),(159,20804460563),(162,1040433780048076967),(169,10330505457795518857223),(186,761199605617926181),(188,8302034753246612496544),(189,1148544913002610895),(190,4026941462),(191,122608030015634),(193,1441178270984003605),(194,382838957232504857),(200,120960574455955),(201,140204444467390),(202,102265387180181),(203,15503753380),(222,135804451725513),(223,1040449724912705683),(224,123709354033353),(225,118211795460244),(231,1315075283132653572),(239,810742502202318980),(246,10847144907794660253702),(251,136905707823257),(252,126455716831366),(254,1017921280006226052),(256,8302025743298712887456),(257,2251609936497483573855380341899308),(265,11437810084799723929653),(267,950367285595668612),(271,1076477972109123735),(274,47832782774297),(275,227069955678295),(276,102266259734690),(280,1153022671824756909),(281,136904701427878),(282,1062973769558425768),(283,1148544913673797807),(288,1387155418031472669),(289,1720444882952527919),(290,117112082505881),(292,8486331029157569429638),(295,124259109470341),(301,21475221521),(303,20804182041),(304,69827109249049),(306,21475172369),(310,837766848812695697),(311,97318457409577),(321,102266662445202),(323,1387141674136010772),(340,1121498023383253016),(342,436896997979865126),(352,170428396429350),(354,117111948648646),(355,15385134029617613914138),(356,860291444757594268),(359,20804984882),(360,21475328017),(367,32038784983802034472189980),(373,103915527094429),(375,25300836439),(379,572013783833608233),(382,80273342496835),(384,262474421489161483201370275844),(385,32039670540121858879045636),(386,9113596904802425970857),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(394,210015244574807),(395,6510329873),(396,32988906012708),(398,112713431916677),(406,954875284611965060),(408,995405475254698012),(421,999917328669024391),(424,963883583378350214),(425,1035941177416278150),(426,1035945575865442438),(428,56831393532348856878730946588411346964),(429,9445881518899636715694),(430,66497856775238581711151237),(440,1153045213423829152),(442,130857387614409),(443,1387199404939059250),(444,15053020595190753755202),(446,923326993851793540),(448,932334193106534532),(450,986377388634980484),(451,119860593524899),(463,9408852908469007302810),(464,135803981865108),(465,112713432014993),(468,32038674249289998237212676),(477,1108007568553975958),(509,810740299957198933),(522,1022438075987951764),(525,1153061706366836926),(530,122608969900183),(532,122060220711062),(535,1013428127551529110),(540,5608377704740800397336),(546,4685896366076104933396),(547,32988905996308),(548,8120885298),(558,175928101806101),(559,51177002013391246151768800441105793030),(579,119688342092277903713206338),(598,139653010940118),(600,130857387475110),(603,123709488275604),(608,1126023616867565729),(610,123709353918612),(615,9445746397715132317841),(626,117277167935686705756143620),(627,1108007568822427783),(628,1126036811141316765),(631,99517144965267),(633,9150490359409638965264),(638,7416352313939464470676),(645,616548545911934450428996632628),(649,1725066680080195606),(650,14647043593583743655945),(651,12618144956902162350105),(652,5679337159514763458467752835358745),(662,13503584176538181550126),(666,139654017630414),(667,262463237855265752722788368388),(668,139654017433774),(677,1153045214430617760),(682,117111478493331),(684,9445723861023552995476),(699,1121512868871053481),(700,136905708282040),(703,1121518367436087446),(706,7416419867933875028103),(712,9076816018191838306482),(721,572017632325853209),(726,1720444882952806479),(730,9482775003198496850098),(731,1720563082667417622),(733,123709354033348),(734,69826371133481),(736,29058572317),(737,17181909207),(740,17114800353),(743,2454386989301165673670982399877140),(744,1751936540138848260),(745,1261048031395127301),(746,3449113),(748,1823994134176776196),(749,1842008532686258180),(750,95668787273862),(751,1540278906014556182),(752,139652338819167),(753,810733705034899477),(754,270242367599198216),(755,3547445),(756,572010484828864537),(757,1720444884026662999),(758,140203572076764),(759,118211795820692),(760,3318031),(761,3350799),(762,3481873),(763,3547409),(765,210015244632161),(766,1040449725517054102),(769,990910129816969369),(771,3514649),(772,3547417),(773,3318043),(774,136905774579814),(775,15436677187),(776,140751784255693),(777,3383583),(779,3514655),(780,3547423),(781,69825901289525),(782,8523350635138327683241),(784,3350821),(785,262474118076930293647676858374),(786,3252519),(787,103915996954786),(788,1261037034399662085),(789,262472305979671133941301526556),(790,1819512527466643500),(791,1842030525603495980),(793,17114800312),(794,2531388),(795,1126036811141259421),(796,193520556761168),(797,936859236700323973),(799,3449143),(801,3547447),(802,14942340130748496445506),(803,136903627546777),(804,80273342496875),(810,3547457),(811,828750302635253896),(812,391858252255797268),(813,1148541615004549255),(815,1013429776953188485),(816,30830486416546749686530052),(817,12081062043),(818,3318109),(819,14610298737421724516418),(820,756685010740740136),(821,900800198816596040),(822,954843394345042004),(824,170434436153382),(825,3579082728199984545812),(827,2892119),(828,3449175),(829,1914090322020401200),(830,136905707921561),(832,65894390187793823386845316),(833,9445858986605231325346),(834,1143994578694602878),(835,963850593599782998),(839,3579091736498750930966),(840,1035908187637710950),(842,1121523315238314152),(843,83573018247301),(844,684627416702812184),(845,1008886589873487968),(848,3481969),(849,810728206269186100),(851,140203572076757),(852,47832312971293),(853,1117012568181407864),(856,8120664112),(857,26389956968468),(860,20804460594),(861,8302034753246343725201),(862,1013429776953188487),(863,990909029500231833),(864,1585328098240086065),(865,828761848581095571),(871,1143980281888940052),(872,7859069664260307075112),(875,1121513417351659673),(876,1153061708849987770),(883,74960817064825511073480744),(887,887310291930628229),(888,1035926878865449012),(895,262472608100405034161413668908),(898,9187514494832574906515),(900,846776246755033139),(908,572013784035155993),(911,9445881510103007027406),(913,123314344747336099095494722),(915,1153051261744439483),(916,8228180212511533465736),(917,9076838540037728813191),(918,140751784026269),(920,1148553160883445982),(922,140752186679453),(924,140751247286460),(926,1860038328989302806),(928,21475270685),(929,9187325324955051303045),(930,1008926177124515936),(932,12617996332616565071891),(936,188022595969049),(947,118211795460249),(953,119989023840511190087385094),(956,7859209291242790887558),(957,3579051193653321211912),(959,69824827531317),(961,1787965337627713540),(962,990910129817165977),(963,210015244525659),(965,15053020599039849799746),(966,1148538315932745878),(967,1148553160011006142),(968,193520556793941),(970,1116972980930379896),(972,69825498669141),(978,126455917781044),(985,210015244501051),(991,8707854090377985540253),(996,21475328045),(1000,1013429776952729733),(1004,65894058146388948185825332),(1006,123323420585954960468557890),(1008,2892057),(1009,120960574455941),(1010,1540282755446382614),(1011,210015244501075),(1012,117112082866324),(1013,1265563178176659478),(1014,3468379737509561810952),(1015,1540284404713701401),(1016,11363577188362718978073),(1017,1148536116574019782),(1018,3383639),(1019,3383607),(1020,2547993),(1021,29138736037908),(1022,46732801155094),(1023,130857387319462),(1024,153937466564628),(1025,210015244730471),(1026,10134429749),(1027,7859263343236157448361),(1028,1153061708313116883),(1029,1108003719927685270),(1030,66498963579883003948712076),(1031,139649252048999),(1032,227057674731542),(1033,188574767759382),(1034,1540282755446104086),(1035,117111948648584),(1036,20804182038),(1037,20804460597),(1038,981901280825409620),(1039,1148539965200285846),(1040,16711999672),(1041,3383679),(1042,56830784619348350871534148931916283908),(1043,8523538517),(1044,968391031363379333),(1045,140204444582108),(1046,8707854093673433071668),(1047,120960574963913),(1048,140754066178268),(1049,3137913),(1050,3137657),(1051,990909030104211609),(1052,140754199945369),(1053,77379369968584137202663508),(1054,140754199847065),(1055,136904298537113),(1058,140204444451004),(1059,2892087),(1060,4686022494356415168604),(1061,572017632325910608),(1062,833265447134494760),(1063,17114800374),(1064,8191322753158112985223),(1065,7932928713543084351635),(1066,3416405),(1067,3579091739247865643028),(1068,9076838540038265970854),(1069,3514721),(1070,176478126571600),(1071,436900846270644272),(1072,1724931989905834064),(1073,210029673177175),(1074,631419243840446821342454792354),(1075,115465033918161135642271766),(1076,1013427028241260745),(1077,833250051756556328),(1078,1126029664315736221),(1079,16711950551),(1080,140754199945385),(1081,11843381704155281661972),(1082,140202833838268),(1083,136904701288601),(1084,11363577184513824161817),(1085,3355836454),(1086,6825997952935096811548),(1087,1112492474403037332),(1088,990909029768831124),(1089,9371909852130196578344),(1090,169328347742228),(1091,136905774579798),(1092,2547760),(1093,9371635122109512581172),(1094,2891897),(1095,262470492037476332793191841836),(1096,1153058408234393753),(1097,101167217746067),(1098,959370087072440467),(1099,4543769842966944693432111093366920),(1100,7933005284632488460420),(1101,9371959419221405409406),(1102,66524010545172),(1103,120960709206164),(1104,32988905996310),(1105,1153058958325751965),(1106,117112082505876),(1107,20803952659),(1108,53332622835760),(1109,112713432350856),(1110,3416373),(1111,8486204891529061244976),(1112,122060220457095),(1113,828755251108716616),(1114,16711950520),(1115,544983389372448788),(1116,1585336894333083733),(1117,999920078253867162),(1118,3579091736498281168918),(1119,1531270607113969684),(1120,140204444491960),(1121,140202833780924),(1122,1153058958661296285),(1123,3221536790),(1124,140754200264892),(1125,14094852773211955453974),(1126,1040445326731427912),(1127,887275652884635668),(1128,9187586565073077551230),(1129,139651399532585),(1130,16711999713),(1131,15168315597),(1132,21475328041),(1133,950360688592978068),(1134,8523395679379461947524),(1135,117112082432133),(1136,9187433413538822389784),(1137,14295908557),(1138,122060220211335),(1139,7416419867934143488133),(1140,77682560726254817442676884),(1141,124259109773476),(1142,1387154318989631508),(1143,109962438311960),(1144,169328347684884),(1145,193520556802135),(1146,1153061708850118878),(1147,3137847),(1148,1040455223679312073),(1149,8523395679381877997718),(1150,139649252048969),(1151,95668719894569),(1152,1035947774888738918),(1153,136904298913976),(1154,169328817643556),(1155,12618144956902162448454),(1156,1108009767845642418),(1157,193522570109008),(1158,15168282825),(1159,15168282788),(1160,1585320400853270605),(1161,1108009767241474195),(1162,2302000),(1163,20804182054),(1164,16711868600),(1165,109413085282471),(1166,3514711),(1167,118211795779732),(1169,5704687641),(1170,12544222866021097578525),(1171,98967321387060),(1172,1108003719927218271),(1173,139654017433777),(1174,17181909223),(1175,1121495274536755285),(1176,981897982156111924),(1177,32988906012692),(1178,27716395046),(1179,193520556802121),(1180,120960709206217),(1181,2621481),(1182,193520556818449),(1183,3579082725447514095624),(1184,1787965337157812228),(1185,140754267373741),(1186,9076811512392852299974),(1187,153937466564616),(1188,1261030437330010129),(1189,139654017376430),(1190,77380402963722719713820744),(1191,101167217795220),(1192,981897982156013608),(1193,139651399876734),(1194,1783483730447679532),(1195,15168020644),(1196,1108009767577018515),(1197,2531609),(1198,20804059161),(1199,990909030104375444),(1200,810742502202318983),(1201,207266465431590),(1202,9445746396066401747101),(1203,227057674731558),(1204,828750302635278469),(1205,828761848245624985),(1207,12544222866021097381908),(1208,170430141210649),(1210,1585320401457291293),(1212,193520556818509),(1213,136904701288617),(1214,193520556744781),(1215,153933305675783),(1216,572010484829167641),(1217,126457259958313),(1218,1035944471051493460),(1219,1108012517093875847),(1220,101167217844360),(1221,1022420481855627428),(1222,1022418282630906004),(1223,968391031027835033),(1224,1548409),(1225,1013430327111630998),(1226,1148541614467629206),(1227,69826371108912),(1228,1040445876621869191),(1229,544983389372465174),(1231,123709354033300),(1232,932355637140553864),(1233,135255904018630),(1234,991280),(1235,20804460582),(1236,12618969110132251762695),(1237,77078171589914098054824056),(1238,50583239335956),(1239,7674777890300112208007),(1240,1148548762367180998),(1241,117112082899145),(1242,1720545490481061935),(1243,1144034165945630846),(1244,1040453574143418518),(1245,153934379556871),(1246,20804157465),(1247,882806694182461588),(1248,194072325898262),(1249,1040449725718405270),(1250,1040453574143418569),(1251,1062973768954380456),(1252,131404324577447),(1253,170427591024662),(1254,708183308432400696630166290438),(1255,1288081173763186710),(1256,1040449724913057928),(1257,108312969494662),(1258,1819512527668027438),(1259,118210788319255),(1260,210015244632123),(1261,8264952076524132671509),(1262,194065480204296),(1263,981902380337037398),(1264,262470492037476332790507159556),(1265,64381498707634834069553192),(1266,194072326029406),(1267,1117014217448464504),(1268,9150292209824074612856),(1269,1040449725382860936),(1270,77078097798434203857256594),(1271,954848886466486293),(1272,122408425186410819356295234),(1273,20892398829588),(1274,170982581846110),(1275,154487894032464),(1276,3579091732646768836616),(1277,905323042246508697),(1278,2150165702038314504837535380291612),(1279,127006747828393),(1280,1040453574143320214),(1281,846779546430898324),(1282,932355637073027208),(1283,9076838540037124849798),(1284,114362699792517),(1285,959382182505652371),(1286,68009789020199388517245081),(1287,1126036811544150194),(1288,981897982155882520),(1289,69826371133488),(1290,9372022460269601341576),(1291,136903627546793),(1292,170431214927919),(1293,66526963810396),(1294,828755249295925287),(1295,193520556703823),(1296,140202431144134),(1297,1148541614937571488),(1298,1148554810150936802),(1299,9445746397715132653728),(1300,1724945734069534770),(1301,7416419879479216906373),(1302,188574767833182),(1303,3579091739247999860758),(1304,6789122481387425898629),(1305,63778253305456582278062212),(1306,609136020496080754009288392838),(1307,103915929854108),(1308,210015244574814),(1309,210015244574817),(1310,25300754485),(1311,7140101487663216031230540560670740),(1312,9445858986604560236706),(1313,16577495204),(1314,9076838540038265684103),(1315,15839584420),(1316,15839584452),(1317,1108003720128938134),(1318,120960574890132),(1319,7859128219301800099880),(1320,136905171460193),(1321,120960709206212),(1322,170431214952489),(1323,3579091739248268337174),(1324,1040455773166313607),(1325,1540278906820018201),(1326,8744680039376146169992),(1327,227055460081689),(1328,3088695),(1329,905332389907341465),(1330,8120606742),(1331,1126035162276708530),(1332,9371648620262064889941),(1333,544987237797503001),(1334,1040442027995627655),(1335,7268863942938726662278),(1336,169328817643540),(1337,15089819494548301324294),(1338,120960574963845),(1339,3547177),(1340,2809904),(1343,12544222866020157857817),(1344,29058572313),(1345,1544804497686716438),(1346,119687567288493311217205314),(1347,138003609215111),(1348,53332488675410),(1349,144295842350413747443658559635017183576068),(1350,16712122593),(1351,51682885673013),(1352,3375225),(1353,29058850866),(1354,170982581944430),(1355,990909029500035205),(1356,990909029500002437),(1357,76775866384068989785850022),(1358,117112149975204),(1359,238050106318873),(1360,1148544913673797839),(1362,1148544913740783817),(1363,140203236384969),(1364,2089209),(1365,127007888842916),(1366,8120606745),(1367,235851754471511),(1368,69825498578992),(1369,9445858986603217920155),(1370,1067465825119142024),(1371,1108016365720846375),(1372,8523620369),(1373,169334790332452),(1374,1108007568553951367),(1375,1121518367436087431),(1376,1108003719927357575),(1377,1108016365720846471),(1378,51680402161689),(1379,1121523315238027399),(1381,1017930077441392772),(1382,17114800359),(1383,227056063684633),(1384,9150287705672744869909),(1385,17181909203),(1386,1153058408905744532),(1387,9371648634557662142485),(1388,8523817047),(1389,8264843990133075779605),(1390,15168020649),(1391,9150598490336890331256),(1392,69825498636336),(1393,7342691439533838475398),(1394,12684566576),(1395,492749102924242514252317917318),(1396,2150170653798360943369593620054020),(1397,123709488275652),(1398,123709488275589),(1399,74959636504734939191738488),(1400,1842030525804879918),(1401,2150175606465360032561456914800686),(1402,936859236700463249),(1403,1112492474403037348),(1404,959381083329708168),(1405,572010484829167638),(1408,1153042462564171933),(1409,136904298635433),(1410,77380661294714143546572948),(1411,3023169),(1412,1108012517094113391),(1413,141302412320932),(1414,1157526271452020884),(1415,139653413142654),(1418,463924093772226582),(1419,1860096053350121497),(1420,2150175605558665681361281499701254),(1421,178283314409033577145766584324),(1422,26389956968456),(1423,40133852315665),(1424,2621487),(1425,9408956494009484279928),(1426,8486466154740724072582),(1427,127001042673703),(1428,136904701190297),(1429,436896998315434009),(1431,314470321581096005162735452204),(1432,193520556802065),(1433,614066622311299973877240742008),(1434,27716673589),(1435,47832312782868),(1436,101166882300067),(1438,53332153114674),(1439,2621457),(1440,1144050652847726677),(1442,1117016417478754424),(1444,226505905594448),(1445,9372067512758616572001),(1447,124258304303237),(1448,9076838540037124710535),(1449,109962438058056),(1450,139649252049017),(1451,77077544414110445611589794),(1452,98967321780276),(1453,126455112474726),(1454,127007083274373),(1455,9372054001961546399910),(1456,9076838540037124849811),(1457,981897982156275784),(1458,129757070459037),(1459,140202833576093),(1460,8302034753246343667857),(1461,9150593965840568868949),(1462,136905774579753),(1463,29319919473868719998050324),(1464,77682671397664223434285109),(1465,140754267250845),(1466,136900472979496),(1467,9187163165677155262488),(1468,170982581788766),(1469,572010484828807193),(1470,9445746396615687774361),(1471,68312131146558088448114820),(1472,68312131146558088448114835),(1473,169330495365149),(1474,1819512527668027441),(1475,154487692648473),(1476,1153045211343241373),(1477,5192928282916566014316054423273592),(1478,633900864656246570230544506904),(1479,633900865357353449420701212744),(1480,140204444131481),(1481,9076870067985174896847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c08685070ec1 0x2d5c1718a02830f 0x75c26989570076 0xd5c0c384f90fa6) (w 0x4343a383fd004e 0x2d5a013c6cf0056 0x18743e9402b84fa 0x2e2a086c35709f2)) (q (w 0x129c51341878a96 0x1e9c4a68187168a 0x1f4a0c3c7cb0b8e 0x2d14550833b89f6) (w 0x125e2c384c110ea 0x8ca260c87305e9 0x1c0a2ebc34703ea 0x209c3e6461d904e))) (q (q (w 0x113c34487dc8c3f 0xf9420e8a2f0fea 0x29cc30489ba8cbb 0xf9420e865d0cfe) (w 0x19dc4be466f8276 0x29cc330837914b6 0x19de07280f507ca 0x26ec5038b170bfd)) (q (w 0x183426986770082 0x121424583e50faa 0x43b187db0cde 0x4ec57d876309f6) (w 0x9c30f861d06ae 0x4ec57d89528c3b 0x141c3ac461f91de 0x187630e861f0f3e)))) (q (q (q (w 0x2c3a30fc4fb0fa9 0xdaa33bc82710ee 0x19dc49746cf8646 0x194a30ecb410c3a) (w 0x11345444677955e 0x161c1f2875f9146 0x1c5c33747dd8b8a 0x2e34544466f81e2)) (q (w 0x43ee848f0cde 0xfec2c3802707ca 0xfec5c8861d0b8a 0x1d7c383466f8c3a) (w 0x9c1f286eb01e2 0x18742e283fb0b0e 0x18741fd8b910cde 0xf3442e8b3e8cdf))) (q (q (w 0x50c53c88148ebf 0x58a3eecb3d091e 0x99c3ee4815810a 0x2892337c66f0ec2) (w 0x1f12420c4d30a5e 0x1d14420884389f6 0x161c56d873516e6 0x9c1fd8b910b8a)) (q (w 0x187433787cb0eb2 0x18dc2a685748c3b 0x209c56b46378b96 0x24bc30e80270c6e) (w 0x24bc30e85cb1072 0x1c5231bc61d0b92 0x14a44cb466f81fa 0x79c24c86608e6b))))) (q (q (q (q (w 0x269c20e841f03ca 0xbc432587f70fea 0x60c0d641e585a6 0x61c0f284968307) (w 0x60a0f2c1430966 0x1f9433f86550c32 0x16fc5a286828307 0x60c24182371542)) (q (w 0x79428087d30ad2 0x1c6c0a180fb01d2 0x9c1f28587118a 0x99c1fd87470c3a) (w 0x18dc5a086370ec2 0x3a42e38b4081d3 0x192a074c6370c3a 0x198207dc2f914be))) (q (q (w 0x4ec52d82ab009e 0x13e09f83e501ea 0x4fe29589f51431 0x60e07b89810eed) (w 0x276c2478a8f0dd9 0x2aa40c141e5804e 0x60e01389db03ca 0x128432d80190fb1)) (q (w 0x158c36c851d094e 0x88c2e58777105a 0x3dc3928b89104e 0x178c0c184790b96) (w 0xaa43194183804e 0x1dfc0c180e90e06 0x20f20c1c1830dda 0x1dfc074818316e2)))) (q (q (q (w 0x1234516841c83cb 0x7943b787710eee 0x20842e281670252 0x37c1f2883d012e) (w 0x3a40c182b5004e 0xbc631987a88553 0x14342878a290b5d 0x13e428543fb8a22)) (q (w 0x1dbc3b486330eee 0xad41f282a903ca 0xad445a80e90306 0xc1a0c1c0e90306) (w 0x1b0c4c483230106 0xac44a781e5937e 0x3a40c1802701be 0x1e7c4c082f08553))) (q (q (w 0x60c15882a90de6 0xd5c2bb42a981d2 0x3a40c183fd0552 0xac44a789fa8553) (w 0x37c07483fd0aee 0xaa61548183004e 0x107e37d80f10e29 0x60c15888b50551)) (q (w 0xaa65b5818381d2 0x125e131825d0c5d 0x2cf43ee865d04f2 0x2134380813b091e) (w 0x1f5c074879303f6 0x1e9c15481e50306 0x3a43a3802701be 0xa8224cc1830f96)))))) (q (q (q (q (q (w 0x260417487df0056 0x75c426870115a2 0x134c56e82a9021a 0x1f2c24c84f90fa6) (w 0x7ec01380df07fa 0xae0c180e90e8e 0x6d425981871681 0x1c0401580fd0e36)) (q (w 0x61e0c1802701ee 0x134c4a1822316ad 0x171c27c87d31602 0x61c3bf87df0b0e) (w 0x1c6c23c80e90e8e 0xac0c1802701fa 0x2d020c3c1830eea 0x213456882e916ce))) (q (q (w 0x60c07481fb004e 0x26a015c1870056 0x61c074802701be 0x27ec3d3409b8056) (w 0xac04d8ad1021a 0x3a401383fd030e 0x1d62013c1830e8e 0x140c5a9402b8a0a)) (q (w 0x258c59385b28137 0x208c3fa848d120e 0x7844d340e98d5a 0x1adc197864309e2) (w 0x15a40a185711336 0x2d6c2698b55021b 0xd1c184418389ee 0x209c0c18026830f)))) (q (q (q (w 0xaa607f85368307 0x55424589a90cc1 0x3d4535813b14b6 0x182432183e501ca) (w 0x15c435687f50d6e 0x1bec2e783588917 0x1fd435b86090f9e 0x10041c782ff0d5a)) (q (w 0xf942b886af10aa 0xbbc2b84359916e 0xe3e51e857085df 0x4343bb4499804e) (w 0x9c2698499104e 0x142e09488188933 0x190c24c881b0f49 0x126601385710d6e))) (q (q (w 0x126401388cf13fd 0x27ec1ac450f8306 0x13740e584f70f42 0x143c28188b7061e) (w 0x60c24c81d7004e 0x2b6c0748ad686b3 0x15bc2e6855905d2 0x21541ff844d03ae)) (q (w 0x27fc18783e50d5e 0x60c24c80df0ae2 0x134c0868359004e 0x2e3c3cf40e9804e) (w 0x40c58681e50b2e 0x140c07482af1166 0x15c4357885507fe 0x136c1ac80df07ca))))) (q (q (q (q (w 0xc3c0eb802709a6 0x3a624c818313fe 0x13dc3e2848b0df5 0x22c56541038a06) (w 0x22cc4c4898d03ca 0x3a42818103055e 0x9c1fe835901be 0x3a60c1849903ae)) (q (w 0x29ac52d83ad009d 0x1fd428184e107ca 0x15c435b86430d5a 0x10e2027c0270a1e) (w 0x209c259828508ba 0x195442a83ff009e 0xf942b886b70d5e 0x27fc18780e9004e))) (q (q (w 0x13e0c184990a1e 0x253c045807f060d 0x13c27782af1312 0x60c4ff850f01be) (w 0x1c24412404f8932 0x39409d80f505d2 0x75c27b86fb083e 0x1fd435b86430a06)) (q (w 0xd6406f85710d5a 0x9c02781830932 0x40e27b87a081d3 0x3a415788b313f6) (w 0x60c013804f0a06 0x1cd431640278932 0x542027c2d505b2 0x2e1402740e98fd6)))) (q (q (q (w 0x166401c8a4c809f 0x23ac2ba84d903fa 0xe4262410d863e 0x134c18f88eb03fa) (w 0x11a423d89508307 0x43c1f988a483cb 0xeb63f0815086b3 0x123c09a83e5897a)) (q (w 0x10e601c8416883f 0xbe222ec7e111e5 0x2072245c2f5170a 0x54224cc46508ea) (w 0x10dc3c5445d88ba 0x11a423d86aa886f 0x134c0ec824e8a1f 0x11c423c870e8a57))) (q (q (w 0xb5c16e862c8a6f 0x15de2ec848a8ab3 0x1ada2e7c3db06dd 0x219a30ec571153e) (w 0x145e28b873d164e 0x15c435b86091001 0xa3c11582fa8c6f 0x208c28b465b85b2)) (q (w 0x145e246813b0fea 0x17fc28b8aa90eed 0x1594546876f02a2 0x18dc09d8b370eea) (w 0x197655586f28c6f 0x1b0e16c8263088d 0x22740e685030cb9 0x1bb401386f50e02))))))) (q (q (q (q (q (q (w 0x2ddc2d9465d8c6e 0x2a4c3654709891a 0x1bb437c82750e12 0x18dc32e870991aa) (w 0x47e31b865d023e 0xc1a31bc2690d61 0xc941c380150032 0xcd43f6465d8656)) (q (w 0x17dc349433580d6 0x4e403445f7816a 0xcd609c833480d3 0x1b2c320891d0b6d) (w 0x16de09d88190c86 0x1cd62d1853b0bd1 0x1dbc39ec4711499 0x37c28187690e6a))) (q (q (w 0x16dc3ba80270ed6 0x1b2c4314735823e 0x168c36085e88eff 0x23dc46546c1891a) (w 0x1f6624688191506 0x1dbc28b86890d81 0x145e2db873511aa 0x98c12e806b01f1)) (q (w 0xbb417d8155057e 0x8ec32a860905a6 0x11c42e386b70b4a 0x1c4c2b885870d4e) (w 0x1c6c38e87170e16 0x16de1f8865c857f 0x892360c5030fbd 0x1b045b3873585a6)))) (q (q (q (w 0x1b0428187ca8d83 0x3cc0778517057e 0xafe09d811f01c6 0x9c15f85030f69) (w 0x1c4c39e870c857f 0x1cf623f8a4c8d83 0x9a412d89d50d61 0x1adc32a85d900ee)) (q (w 0x18743d346b18ae2 0x3bc15f86c10e7a 0x133230ec11f01be 0x108436e8483036e) (w 0x2692033c04700ce 0x19c358842184ce 0x1ec43be8135128e 0x1ab43fa86b70c12))) (q (q (w 0x171c29b87b50ae2 0x18743db870f0f5a 0x3bc28b8027057e 0x19e08f80e301e6) (w 0x18e215fc3c50cc1 0xf2c13a89bd108e 0x11c15f461d80ce 0x123c3f78155097a)) (q (w 0x1fd435b860909c2 0x15c435a885b0d5a 0x187407180f3026a 0x1fba15fc11f00ce) (w 0x24740aa8077008e 0x3ec32085ff04ce 0x123c4de831714be 0xafc3c9813b04ea))))) (q (q (q (q (w 0x47c07180f30c3a 0x11c545406780ce 0x23cc0aa84bd12f2 0x178409a87ef0ea2) (w 0x216c20c87db0f2e 0x1ae2023c607123a 0x1f3413a80470c82 0x19c46a80f30a2e)) (q (w 0x27dc0aa4047823e 0x4d424780750796 0x19c566804680eb 0x24c41f8895e808f) (w 0x2432033c881154e 0x19c3b440fb8ab6 0x1dac08f80df0a06 0x1dd428b8777004e))) (q (q (w 0x2a9c3b44067808e 0x11a423d89310a06 0x1ddc013876b00ce 0x19e02387750a2e) (w 0x19c28b8acd0eed 0xb2c1764067808e 0xafe1f5841c823f 0x42e885f90201)) (q (w 0x1bb41c787008203 0x1c0c38483eb80ce 0x78c48b406780ce 0xf2c133885e83c7) (w 0xfac56680668a2f 0x99c13486d280cf 0x13d41df806287d7 0x23c438e45f9869a)))) (q (q (q (w 0x15c435b85e715b2 0xbcc0ba82868c3b 0x1dfa0bac6550bce 0xb6c0bac1750cfe) (w 0x1f7c3ca887d03e6 0x46c08b81610c3a 0x7ec03380df0216 0x9a435441618572)) (q (w 0x6e40da86e310fa 0x58c0458aee850f 0x267c1f9838f050e 0x19c15c81fb02c2) (w 0x7cc03f817482c3 0x1d84133844682eb 0x1e5438d82db02ea 0x46c08b838f0fbe))) (q (q (w 0x1aa20bac0df0216 0xe3c3ca871b00f2 0x59c1f986ef036a 0x5d44cf84c502ca) (w 0x2a4203cc06702c2 0x2b643bb41619022 0x1e603c81758eea 0x9d4143c2db02f9)) (q (w 0x45c1c7871b0c3b 0xecc00a46618252 0x247420e467f8726 0x1f7c40d86410936) (w 0x19844cf83e3071e 0x5d403c812900ce 0x5d61c787ca80f3 0x16ea03cc0790ede)))))) (q (q (q (q (q (w 0x19861c3830b060e 0x99c17c8b350c95 0x23543b78b290eb2 0x1daa03cc06700f2) (w 0x1e43da8027071e 0x1e43d688d5004e 0xfc420746a9804e 0x29c2360c4690d63)) (q (w 0x89a369c15112b6 0x32456242278fee 0x155c20740c984f6 0x1bbe13c80f884f7) (w 0xe7c41b8245023d 0x47e238887507e2 0x106c40488370591 0x152c26481b50766))) (q (q (w 0x140c379439f894e 0x40e28181028837 0x49a384c3cf0991 0xecc275473d819a) (w 0x1df61ea84c88ea3 0xc2a3bfc54d1519 0x1dfc2d247dd870e 0x2e1c400477f88e2)) (q (w 0x141c27d87a08fcb 0x1fb627c875a8fd7 0x2a82412c7eb0ea6 0x156417a482d894e) (w 0x115e22b84be908f 0x966423825905f1 0x50c40985131195 0x89c34488f28a27)))) (q (q (q (w 0x113413d85a4908f 0x15c435a885b0972 0x12342818753063e 0x134c55281e484f7) (w 0x26c2c38b5b0b4a 0x26442828b5509ee 0x2134282827a909b 0xdaa13dc02b1322)) (q (w 0x126c289484d8682 0x115e1e484568a27 0x7f2036c06d01d9 0x3b618f86bf1532) (w 0x1afe1eb83d112a1 0x12f425c84510f15 0xbd4590855890bb 0xdba42fc6450ab3))) (q (q (w 0xbd2431c31f012e 0x217a433c64513aa 0x61c1b5487388ae 0x14ac04b8555063e) (w 0x21de28187a8830f 0x61e55581c5030d 0x158243ec4f70df5 0x2d5c171827d100e)) (q (w 0x26ca403c5870ad2 0xebc1aa801501f6 0x25c43186c106d6 0x13dc38a40fb863e) (w 0x218e281870c86ab 0x49a440c00f0615 0x72c47548a3819e 0x75c03348b3838a))))) (q (q (q (q (w 0xd920c3caab030e 0x1c0a45bc36f00ae 0x13dc5ad488b9116 0xfb61f687489197) (w 0x131235dc1b70d75 0x171c1cf811f0cba 0x1a9c28f847110ea 0x46c00a86608e93)) (q (w 0x1d241cf811f0216 0x147423888750b8e 0x20ba08fc6a70a3e 0x1af41b7439f953a) (w 0xfcc0ec86910106 0xc7c417839f0d82 0x13dc3e284710206 0x8d2330c2ef1196))) (q (q (w 0x31c08042358b36 0x40626b82a0818f 0xbbc353c5030f3d 0x19c08f80788e93) (w 0x1ea203cc66105de 0x1e43a4411f84c2 0x19740f9872a80f3 0x15441f983f10616)) (q (w 0x14ac269899f098a 0x986157811d129e 0x47a395c24d041d 0x140c39786f3100e) (w 0x2b7403c89ff04c2 0x198426987490136 0x3b42cc827a80f3 0xc7c26c80670306)))) (q (q (q (w 0x1e4330818709a6 0x61c177802a81db 0xd92015c66100f2 0x44418586bd068e) (w 0x11c4526882f0d82 0x71407681dd0056 0x198403c8aab063e 0x1e616d83188057)) (q (w 0x154443f859d0821 0x3b608e82b30cfa 0x109a08fc4a5084d 0x1974575418387de) (w 0x98632e840e830f 0x12ea13dc0f702a1 0x246c27546618926 0x171c38f474989da))) (q (q (w 0xb2c0cc81768e3f 0x21fe2d2880781a6 0x233e1bf838307bd 0x23be1f88465105e) (w 0x2c1c2a148f18f6a 0x149413482f9120f 0x159c44386df0f76 0x146c1e0892d0aea)) (q (w 0xb4c31b491b8b42 0x247623285890b4a 0x654176829502cd 0x16944a182cb09ba) (w 0x10a42a7835f06c6 0xfd4002887f0856 0x13340da84c90b12 0x13dc370429588ca)))))))) (q (q (q (q (q (q (q (w 0x1b7c47c84c907b6 0x119426483db123a 0x441a9435f804e 0xb2c40381770852) (w 0xe0c50641778b4a 0x119426684c906fe 0x1334559800486c7 0x1e72403c4650b12)) (q (w 0xa48ec0270a06 0x5de0bb856d10fe 0xf7c0db891d000a 0x16241bf838306be) (w 0xd7e23284cd0992 0x13342c4838302ed 0x5de403800508ca 0x24b4403c4f90f75))) (q (q (w 0x9c0bb87c10f3a 0xf6c48d487f86be 0x16940cc81ba9237 0xf6c48d87c1000a) (w 0x1324266858910fe 0x21fe1af802708ca 0x162448d82950f81 0x21fc1af80270992)) (q (w 0x21fc0dc83df08ca 0x1324266837f0706 0xb8c0ca41b988ca 0xfc44cf876d0896) (w 0xa5623285890056 0xa541afc5030f35 0x119426685890b4a 0x112a14ac1b902ee)))) (q (q (q (w 0xfc44cf8a751146 0x6dc14a828506be 0x13242c48363119e 0xa560dc8465099a) (w 0x267c22582cb0329 0x656232858907e2 0x19e436487e70845 0xccc0d686150c2e)) (q (w 0x1ebc0b6849b0286 0x158c2b2844b0f6e 0x1e6c3da85750aa2 0xa542d281950f56) (w 0x1194266858902ee 0x20ec17641778372 0x250c2d283db0376 0x1d520cac58908ca))) (q (q (w 0x6ec17689fb0a0a 0xb2c0cc81950e66 0xf6c47784cd0896 0x13240bb89430372) (w 0x6562c484650b4a 0x23c416986370db9 0x16940ca85510aea 0x5dc1ed88ef0b12)) (q (w 0x5de0dc84650992 0x6563b580270ed9 0x66636e80730f35 0x6e601580270cd9) (w 0x1c220ddc33d084d 0x14744ef42958946 0x6ee25181ba8597 0x2072176ca090615))))) (q (q (q (q (w 0x109a1b1c9df004e 0x126e26e8a430ab6 0x126a30ac56b0e61 0x541a9449b8062) (w 0xc1c5754617875e 0x207400a8019070e 0x133a1c3c3d90fa2 0x127c0bb44cf8946)) (q (w 0x19b628187688c6f 0x1a4208fc56b023d 0x1104257467989ee 0x16ca364c429085a) (w 0x101a398c4910a4e 0x182407a8157004a 0x1f4634588550d26 0x1f9e29783491361))) (q (q (w 0x860aa802102a1 0x1e3e2b584a50f1d 0x16a42d385870b99 0x20ee2b289a2903b) (w 0x100402180250605 0x10e0a88157080e 0x26942b88a611395 0x9e402280f88607)) (q (w 0xa9c155802102aa 0x190c45386090606 0x26d2022c5710d6e 0x157c21340f9906a) (w 0xc2c21342ab8aa6 0xb6c02443038612 0xcce19988bc906b 0x21fe013802b0f59)))) (q (q (q (w 0x228e0e381cb09e1 0x1cde39b856d0686 0x22f63b6802b0329 0x834124809104e1) (w 0x71c0e280130436 0x141c334420d8442 0x71c5a582328493 0xad410648cf8442)) (q (w 0x1ba427084fb0e42 0x2aa454d420d8e8e 0x83439f85650466 0x8840e581c70e8e) (w 0x19ae281866a841b 0x1ba600b8013001a 0x1cda30ac4a50c29 0x4c00680170372))) (q (q (w 0x83427b86e90e7e 0x5e623b8178841b 0x13f60b284fd0571 0x1e52075c0eb0ee5) (w 0x71448746e989ee 0x13e434847738396 0x2642da85c291df 0x252c1f781cb0392)) (q (w 0x8840e580991146 0x21041a841c98aca 0x71c00988cf0466 0x4c006801711de) (w 0x1e522dac41906ae 0x342da88a38a06 0xcb22dac013002e 0x1dcc26e873f0392)))))) (q (q (q (q (q (w 0x72c0e2800d09f2 0x1a1c281874706ae 0x4c00b800d0b6a 0x13dc39b873e8393) (w 0x1e540e4872f0372 0x16d60098017001a 0x1dce0e488b30e5d 0x84459c809504e1)) (q (w 0x9c2e1868684e3 0x19a2459c8eb0e66 0x15ec3a582b116f6 0x4c00b800d1552) (w 0x86c13848cf8b6a 0x86e11081c7038a 0x22ca138c0670e6d 0x714009800d002e))) (q (q (w 0x233c39b41c58396 0x724397856504e2 0x1cca138c14d0b6a 0xac435187731246) (w 0x4c00680170436 0x72439785b5041a 0x13ec138873e8393 0x3400b81c90cd2)) (q (w 0x105a0e4c20d0026 0x12941dd421b88e6 0x13b42e4894a84e3 0x13421ddc5650466) (w 0xeea2dac7390336 0x1cec11081cb038e 0x3400b88ef0392 0x71439742218026)))) (q (q (q (w 0x72439d85cb0442 0x5c00986e9038b 0x216433541c9801a 0x1a1c2b681cb038e) (w 0x340e287950372 0x72439f8013002e 0x5e2b38426801b 0x7160f084f50d21)) (q (w 0x140c5b183db06c9 0x15b433c8794838f 0x17142e141c98ace 0x2d8c04a836a8397) (w 0x72c3ca85030443 0xe041848307070a 0x99c334800d06fa 0xeee59f82f90036))) (q (q (w 0x158413982cf0859 0x341858309061a 0x192c3fb85870ad6 0x15c43ca42cf8776) (w 0x28e429181c48777 0xc24186899712ce 0xbe43258823001a 0x13d62418302838b)) (q (w 0x159c0068267038a 0x1bba335c2cf0d0a 0x8445382a700d6 0x18fe2ea863f02aa) (w 0x13d62b3800d09e9 0x28e429184eb0d21 0x34184830d0b66 0x10b4094863e8cf3))))) (q (q (q (q (w 0x19e436382210ace 0x9a4131825d0036 0x19ac33484f5038a 0xe1417e86490ace) (w 0xdf41c08309060e 0xb3c342800d0616 0x112110c3bb038b 0xeee17c82630266)) (q (w 0x88427ac6b70caa 0x7143ca82fd0c92 0x9a40e3801a838b 0xe14408864b05f2) (w 0xdf41c08309060e 0x6e1678685001a 0x99c33482b50af1 0x1aac408864b05f2))) (q (q (w 0x10b409484af0036 0xb3c342830b0612 0xe041be81c51422 0x724241800d070a) (w 0x13dc2b386aa8037 0x6c181856d0d22 0x341c2838106fa 0x13ac12885388037)) (q (w 0x27fc33441c589e2 0x726239840e838f 0xa14183830d03f9 0x103a0fec00d03f6) (w 0x1da110c30b060e 0x34110412f825e 0xdac04a83e08443 0xc2418382cf86ca)))) (q (q (q (w 0xdf41c0838516c6 0xbf60fe8669001a 0xbf42398a63024d 0xc2c18483070826) (w 0x7f4334828516c6 0xe141be83810442 0xe1400d8363001a 0x7f6006838106fa)) (q (w 0xc241838b03059d 0xdf41c0838516c6 0x7f60fe86a3001a 0x1e5400d81b913bd) (w 0xdf41c0838503fa 0x159450341b9801a 0x13ec355869103fb 0xc340dc86690a0a))) (q (q (w 0xdf41c08309070a 0x71c34841b9801a 0x3418384f90a0e 0x7dc03341c78372) (w 0x71c47782218aca 0xdf41c0801b13be 0x9240dc800d070a 0x6e60dc88a30372)) (q (w 0x2af20e3c4a31579 0x171c0bb4249893e 0xbf608d8412859f 0xa2414580ff039d) (w 0x1a1a07fc2d504ee 0x22fa0e7c07f0116 0x2154456824101fa 0x26dc19f8b0e8483))))))) (q (q (q (q (q (q (w 0x104219fc46308de 0x3b441c44af95a6 0x15e62a8857a81db 0x3b63bb80ed0f6d) (w 0x962324c1d70eed 0x26ec01080070bb2 0x1f9432585ff0192 0x1e5c3ed848f14be)) (q (w 0x23a42ba40c98266 0x221c1f7841309aa 0x1c0c3db80c90f86 0xa64148876301da) (w 0x20843ea40c98eee 0x3243b187df09f6 0xd92064c7df0c92 0x293418f84c7067e))) (q (q (w 0x3b614c83a10aea 0x1d8c0768b6d0af5 0x1d8c06487cd11a6 0x1edc3ef87770c92) (w 0xc7c10b882e8193 0x1d8a076ca4d0072 0xa3c456864d11b2 0x1c7407782db039a)) (q (w 0x193446c42598e06 0x96623f8258867f 0x85a1d0c03d0871 0x3b44a94217863e) (w 0x2e212cc28504b2 0x1fa205cc0c3076a 0xc7c4694217842e 0x8e440787d51492)))) (q (q (q (w 0xed63b1828503be 0x192c23f87410e39 0xfbc3e186b90fee 0x46c01e83a10826) (w 0x46e12c8275076a 0x9140a182870e39 0x7dc13a8551110e 0xa1e247833284b3)) (q (w 0x9663ef82590235 0xfbc01e80390825 0x17fc03b8946807b 0xc5c02080e301e6) (w 0xd6434287e5044e 0x19c3ea82870742 0xa143cb8135091e 0x1f34381847f03f6))) (q (q (w 0x13e43d443178b96 0x2b1c3ea43a19272 0xd643428ac10742 0x1f0c44383ef007a) (w 0x232201ec47f062e 0x170c3e1822505a6 0x1f7c23f8703007a 0xa3a01ec2590236)) (q (w 0x3bc0e682db0c6a 0x96401e871d0e06 0x10a201ec7b70192 0x14c0a540c98e52) (w 0x226c2178367019a 0x21a42318681136e 0xf208dc3ef0e96 0x275c0a842258ae2))))) (q (q (q (q (w 0x22144454259947e 0x1edc2f780df039a 0x1a141a28258862f 0x1f3455d87770222) (w 0x216c18b814d0236 0x1adc35a86090bce 0x24e418f81cd044a 0x1edc2f7803901be)) (q (w 0x10ec1db865c8237 0x15b41f788dd085a 0x13ac1de8426844b 0xef421442598ada) (w 0x46c43b43178772 0x1ac4bf411b807a 0xede5a88a06876b 0x10e62b683491289))) (q (q (w 0x282a263c2550a71 0xac3db44d587e6 0xf601e811b0f86 0xbf208dc49f0005) (w 0x156c26e42fd8642 0x86a2e1c31f0fd2 0x444208421b822e 0x1834468463587e6)) (q (w 0x3bc499464989a6 0x51c216466b84ea 0x1a161d883e08cf3 0x1ddc348c4951095) (w 0x19c291876d0396 0x13e43ba877114a2 0x3a35cc3cb0a06 0x512340c681067a)))) (q (q (q (w 0x2b7442c86a312b2 0x134c5ae8a590ada 0xbb2363cb590f4a 0x9641d9805d01ae) (w 0x134c11981c5062e 0x35e1a1856714a2 0xbb64258541132d 0x10a2374c0cd0bdd)) (q (w 0x152c264815d075e 0x13ec3a6415d8946 0x24b441e86ef8ee2 0xdfc23b80a08e53) (w 0x11de2e587288143 0x2a2394c11302c5 0x51c351473384aa 0x17c35147378292))) (q (q (w 0x17e2ad83f3076e 0x17c1db87e9043d 0x1dbc39b8a5109a6 0x17e594856508ee) (w 0xe541b7421f91be 0x24c41a883271532 0xfc41db80990772 0x57c10f855b07de)) (q (w 0x159423b876f0af6 0x17e02f80091652 0x5540108b3f00ed 0x7dc3768133114e) (w 0x862b387650e9a 0x8437681eb12b9 0x1954321860910d6 0x28e44cb86cb04ce)))))) (q (q (q (q (q (w 0x246406b87710de2 0xff40ca87250ade 0x2aa43bb84950ed2 0x84546876e8043) (w 0x861fe81950ace 0x11dc3b786f10b79 0xadc3a68aa90eee 0x11dc570876e8133)) (q (w 0x35e1338aa90eee 0x1db44e1815b00bd 0x1da415b809901ae 0x17e3a680210ed6) (w 0x17e02f88210ddd 0xc7c360868106d5 0x192c59f86d5012a 0x1bb409984951022))) (q (q (w 0x36454681f70ede 0x2aa43bb87250ace 0x1da4010805f0ed6 0x168c07d86ec8133) (w 0x3ee0de857481af 0x843b585cb08e2 0x1bc406b415f8ed2 0x1db4110815f0ede)) (q (w 0x843b5805f0132 0x8655487770ed2 0x249c010405f89f2 0xf2c29286908133) (w 0x35e55487770042 0x1bb4010814d0d71 0x26406b87711652 0x26600481268043)))) (q (q (q (w 0x1dc206bc3e31251 0x1dbc2e5805f125a 0xf344fb40218042 0x110c2b0405f9292) (w 0x34606680d10856 0x10f411280d50ac1 0xfbc06884110826 0x12fa068c4d30ada)) (q (w 0x139c1a940d5875a 0xefc399415f9442 0x1bc0358940832b 0x87e0ec88ea837b) (w 0x1fca110c6c71179 0x8961d983af1012 0x60a193c44d108d 0x4cc0b041838ace))) (q (q (w 0xeb62a285ae82c3 0x88601082210ee9 0x36418f868106c9 0x110e3318560887b) (w 0x13c223bc6810851 0x15b41a184d304a2 0x1c7a29ac5350a72 0x23451945a3894a)) (q (w 0x58624a81608d47 0x17f235cc4d314b1 0x43c4af45fd869e 0x33418446c787e6) (w 0x15fe0c18abf0afe 0x112a04cc0110131 0x223a225c40f15c6 0x94c47a43ab8756))))) (q (q (q (q (w 0x94e2c385bf0d06 0xfbc53a857f113d 0xf0e1e18a1e8aff 0x179c07e88ed1249) (w 0x16fe34588550d26 0x2f406081b30145 0x2c08980a08147 0x134c56e40a1836a)) (q (w 0x13c41b081968183 0x159426982090416 0x26541fb814a86c3 0x52e2b584a5084e) (w 0x18a407980231139 0x11841b9845a8c53 0x136c11d82a086e7 0x93c18341db83b6))) (q (q (w 0x7740dc423b89ba 0xfd4484423b8476 0x1bd401386f688b7 0x1d54013875688c3) (w 0x1b5632e84d88d07 0x1d84376c5070f4d 0x9c3e046ef8136 0x11ac04c46f18f6a)) (q (w 0x1c7e1f88413081e 0x1c96231846f12a1 0x94a138c56b04e1 0x1262399c4790b8e) (w 0x1384324449988e2 0xb3e25082ce8c93 0xd7239bc00d13f5 0x11bc3be435d8366)))) (q (q (q (w 0x1cee2e58ad48e73 0x9223a6c5cb0efd 0xfdc33c424987ea 0x89625582248cf3) (w 0x9621c3c3d3070d 0xe344fe42598692 0xbfe17f845e871b 0x30c05d824b0151)) (q (w 0x92e00781b88153 0x55c0aa813714e5 0x24420dec1bd08bf 0x98c02243c7878e) (w 0xc8c26e404585f2 0x51c0a4869a8ecb 0x15b426988588ed3 0x1db6280879e8ed7))) (q (q (w 0x1dbe1e983d916c5 0x6423b9c4a51445 0xf644804191821e 0x259426784d107b3) (w 0x45c15b44cf836e 0x1eec01387af116a 0x133e23c85cb099e 0x1dde013802b0f5d)) (q (w 0x11e42688965070d 0x61c3d74387836e 0x40a0c3c7770f76 0x61c24f84cb07b6) (w 0x11e40db87770f76 0xf6c08187d2830f 0x127c4b284cb0b96 0x6dc01387bb08f2))))))))) (q (q (q (q (q (q (q (q (w 0xf661e983d88efb 0x172c3e983a30205 0x132c26884a31202 0x6dc23c877d07b2) (w 0x132a3bec0270f76 0x1f4c0c383d30946 0x6dc23c83870b96 0x7bc10741878efa)) (q (w 0x133c26b826d00f6 0x1d345c485a105ca 0x4842c486c1070a 0x1cb40c884af07b2) (w 0xac3e985cb09a2 0x1df43d781870f76 0x61e23c873f036e 0x267c16980df0981))) (q (q (w 0xb3c22085a50faa 0x133448084830b12 0x1cb43b884790a96 0x1ebc3bb87d30b96) (w 0x1d320c8c7bb004e 0x64439d826d8336 0x1ddc3e985cb0c22 0x6463dd80270f5e)) (q (w 0x172c0c8826d09a1 0x1ebc3bb87d308f2 0x1f4c39d87bb004e 0x1eec01387770f5e) (w 0x240430885b48323 0x2bac2bf889f0946 0x172c31b84790e7e 0x185c00b426d8322)))) (q (q (q (w 0x240425182950992 0x13a42d485570a3a 0x18dc23c819b05cb 0x11121c2c5cb0322) (w 0xb4c174877104d2 0x240424187d506e2 0xe142a584cd0ee6 0x61c370847901be)) (q (w 0xdc60c885cb0c6e 0x20340cf80d30e09 0xd4c00b40d38986 0x16842ab80d3150e) (w 0x11e41cb839907aa 0x5e1bd85cb0c6e 0x129407b84c10fa9 0x2df426486fb0906))) (q (q (w 0xb4c0c885cb08f2 0x9b43d782e90ee2 0x9a40948b1c81a7 0x1bec3d0842900e6) (w 0x5742518295075e 0x11e406980171202 0x172c31b81870dc2 0xb941b881911206)) (q (w 0x64423c85cb0c6e 0x5c4d287d2802f 0x5e0c386e104d2 0x1ca2039c2751265) (w 0xa64555408d811a 0x5e60bc868081a7 0x61e1f88463105d 0x29220c8c351140d))))) (q (q (q (q (w 0xedc4e1419f8736 0x9b62b6834309a6 0xa5618d8a5d09b1 0x25042ed8a8510b9) (w 0x5242c24007800e 0xd061a0836c85cb 0x1fdc3fa85df054d 0xdc61cb84de86a7)) (q (w 0x2b9a1c2ca770d25 0x10a41c3c3450126 0x103c0768a9c8733 0x36e06d844281db) (w 0x4ac1bc81bd0ccd 0x6f63c883c70786 0x19b21cdc1131029 0x8601087750442))) (q (q (w 0x54a110c1e10ed5 0x8b41014153826e 0x1e1c3d98979097a 0x216c17a85fb0486) (w 0x1ab435a86551046 0x277a101c9a50d6e 0xf0e1cb8243875e 0xf1e232847513bd)) (q (w 0xf4e25084a713bd 0x92612481c70029 0x9e62c18279058d 0x58c0b280910571) (w 0xf6625589aa858f 0x267c576810b0371 0x5242fe444187de 0x12863fb825e8887)))) (q (q (q (w 0x129e090810f0371 0xa261c5130f55 0x6e2267c56b0952 0x28ac42982e585ca) (w 0xe2c09b8ae88b07 0x55c1f483e7004a 0x29fc4ba8151097e 0x182422a80f112de)) (q (w 0x216c35788550d6e 0x12fa078c5710d6a 0x29bc48f43e7874e 0x1f0c01387b687d3) (w 0x1c44013870e8b0b 0x1eec01387ae8b43 0x177e01783808b6b 0x1ee2308c7770f75))) (q (q (w 0x8644e3461790fe 0x241c17d466d8a72 0x1ca616a87f085f7 0x18da396c3f9141d) (w 0xca4007473f8b96 0x19c2e587b88653 0x1dd601387b88ee3 0x28523bbc9f10915)) (q (w 0x8cc0fe825100aa 0x9c3e1405589a6 0x1dfe49187028efb 0x1e5e46987631652) (w 0x23f20dec85b0379 0x1ea43cb802112f6 0xd840f88a148f2f 0x19242bd86950ed6)))))) (q (q (q (q (q (w 0x15943be87970686 0x9fc08882a08c93 0x105c09282b68efb 0xf455547979532) (w 0x234c3d2c6490f6e 0x54409685768fcb 0x1bc03586550c12 0x120c25e89f90d26)) (q (w 0x11c1e587c30afe 0x25ec0fb80210e06 0x159406f87e50ec6 0x1edc3ed874b0002) (w 0x1f343d287a90c92 0x1f0c4bd80668e97 0x15940fb874b113e 0x1f943b186490f6e))) (q (q (w 0xafe24282be8e97 0x1d2a3d2c49f0cb9 0x166426d474b91aa 0x1d2c324803d09a6) (w 0x37c20f4649925a 0xf2c1138b488e97 0x12c433f836c844f 0x129c0e147e586d6)) (q (w 0x148c47b85fa8387 0xd3c09484b1054e 0x1b940e185fd1582 0x72c324804905b6) (w 0x159403386f707de 0xac401082750dea 0x2a3437c47f1856a 0x20842b282b50fe2)))) (q (q (q (w 0xbe450e89168fe3 0x12fc34986550c86 0x203e16c8b2e9013 0x2ca4230481185aa) (w 0x285c40ac7f107fa 0x214e1e58690908f 0x216629185350de6 0x245c3fb864b0915)) (q (w 0xd24322823303c2 0x19245288859074a 0x4229844f1552 0x211c01088150fe2) (w 0x235437c48598dfa 0x64a42cc85910bb 0x64e254845b059a 0x284428e819f1055))) (q (q (w 0x15944208b570326 0x64e06084d3102a 0x67e2c58281141d 0xa2414681410551) (w 0x432185e71032 0xeb41ff414184ea 0x148c0a086750d96 0x51411484ed047a)) (q (w 0x274c06283f7033e 0x243c52481cd061e 0x211c01085650a3a 0x134c42c86fd0fe2) (w 0x192406088150d72 0x1be2140c20d0326 0x1b2c39f85b3092a 0x14cc29181411422))))) (q (q (q (q (w 0x51411484ed047a 0x1a6406283f7033e 0x1fc42b281cd03b2 0x1ae426986fd0042) (w 0x64c32480c1102a 0x5143b54141841a 0x2c1fb832d033e 0x1cac276400b8182)) (q (w 0x1be20a2c1450452 0x16bc274852314a2 0xffc372854505d6 0x190c42a82410d96) (w 0x2d7c0f089170c7a 0xcc0a282230b16 0x65c187800b0d32 0x64c32482810282))) (q (q (w 0x159426986b90182 0x1fc4106881507fa 0x2e42c88470042 0x245c09481e111f5) (w 0x2ca400541419032 0x5160a481b88017 0x1520c9c7750f59 0x134c2b287491296)) (q (w 0x19f440d80208483 0x7fc14642818aca 0x25543b387ad01d6 0x245c0f18713009a) (w 0xb6c16a82d91032 0x1ee4323802104ea 0x190c3e380010502 0x7fe3ac86cb0bce)))) (q (q (q (w 0x2222140c8890501 0x1d0a154c75904ce 0x2064153802104e6 0x2372166c1290ed2) (w 0x120c28e8003001e 0x148c10c85b3138e 0x8cc2768b5f0692 0x8448b81e109a6)) (q (w 0x1ee415482cd0cfa 0x159416981ff0502 0x7fe3ac82670c92 0xca43a2851d1491) (w 0xb341a4800311ba 0x15d401082350282 0x86626985650c8e 0xa060f08b090b65))) (q (q (w 0xaa62b2867d0d51 0x842418281122d 0xaa43dc86470432 0x1fdc324856509a6) (w 0x99c179864b1046 0x2c554875903fe 0xd8a0ffc85d041a 0x3c00a80190036)) (q (w 0x237200dc47508e2 0x23540ff4145828a 0x42c221830683ff 0xfbc44f8a5314ea) (w 0x8661f480208217 0x5160a2814711b9 0x1baa140c9871331 0x148c00586490b7a))))))) (q (q (q (q (q (q (w 0xaa655481ff14a2 0x7fc55485bd0c91 0x214c3a942cd8a46 0x2aa4324800b059a) (w 0x7fc528852303fe 0x159433e866c859b 0x4341b1430789a6 0x1a5402a83b9121a)) (q (w 0x2c2b284d314a2 0x1594166867d03fe 0x22ea166c2a91552 0x162406d84b3095a) (w 0x24b41c183070b32 0xb34269867d021a 0x2c1548aa90aca 0x16821d6c1ff14a2))) (q (q (w 0x73401a81a500f2 0xfe418587650072 0x8d406d8599075a 0x9d40868589060e) (w 0x15433e83470042 0x2c1068565125a 0xb341c182a91552 0xd60ff8a5109a6)) (q (w 0xfc41118283141d 0xe0c2c48b7f0a72 0x2aa433e84d306fe 0x440ff8a510552) (w 0x134c01a81910012 0x159400582cd0706 0x42c5c08282806b 0x116c29c85990446)))) (q (q (q (w 0x2aa41068565060e 0x134c166837f0706 0x2c34a81ff14a2 0xaa401a892d0c8e) (w 0xd6240880c8017 0x1c4203cc5c504a5 0x25ec34a40db88fe 0x162413f872c8217)) (q (w 0x175c29983630372 0x29445a78241121a 0x64c554897b09a6 0x8449685cb0216) (w 0x15602a883a8217 0x2fa086c65f1411 0x646495853904aa 0xf541e786bd1101))) (q (q (w 0xfcc2ad823a8327 0x261c1b541a5801a 0x3c3ee41ff868e 0x10240ff81a4841b) (w 0x1de20d2c5650ab6 0xc2211ac413001a 0xc7c11a4241801a 0x1520d2c1a5068e)) (q (w 0x42c0d2897b159a 0x1743f240558042 0xc843cb405d80a6 0xfc433f84ea834b) (w 0x34c20884170ab6 0x34e16285650af6 0x18d4069830d03f9 0x25ec2b2857b034a))))) (q (q (q (q (w 0x34c1a3824081a7 0x42c02a8635034a 0x844bd85650af6 0x6e409287e280ab) (w 0x164c26d40d38c6a 0x10441498299141e 0x134c2b2857b125a 0x157c20581008217)) (q (w 0x105c14c81968203 0xb8c08085a6834b 0x69420581db0452 0x7d408585570abe) (w 0x15942bd84d30466 0x692009c0d30026 0xd341f888210cba 0x8408580d30026))) (q (q (w 0x34e00a824a8027 0x136c204829114cd 0x15942ca85991492 0x4c410892d09a6) (w 0x6406940138042 0x406293884a81a7 0x4144dd897d13c1 0x175442d8491114e)) (q (w 0x193c32989970fee 0x1e6417c85230c96 0x1e6c3cf826714a2 0x2c00087a30ea6) (w 0x24b42e58507020b 0x844bd80550026 0x1a42085caa90c92 0x1d641e58a510a46)))) (q (q (q (w 0x2aa432481050216 0x154009892d0b96 0x552009c02112f6 0x2a5415340558266) (w 0x23d2082c5490a8a 0x832085c52f0956 0x114452b41a5802a 0x276444741db890a)) (q (w 0x1cc4131825d0a7a 0x22e44be84bf05f2 0x1b14345864d0002 0x7f64f284b883eb) (w 0x1772106c2db0cd5 0x14cc119820512c2 0x81600982850772 0x8d61f8858914cd))) (q (q (w 0xa0c11a82cb0da9 0x67e1f9819e846b 0x906236848101a5 0x24ca125c2d50c45) (w 0x11ec069425585aa 0x2704485428388d2 0x1b2a148c133092a 0x34432e42939502)) (q (w 0x14ac529869b01a3 0x96415b82830d72 0x1dc41f784d31042 0x2c0a6892d0b96) (w 0xaa60068013050a 0x81436089d113bd 0x2aac18f890d06c2 0x5340098285008e)))))) (q (q (q (q (q (w 0x30441084d30016 0x88c0088234858b 0x134c0e2853906a2 0x7cc0cf86868023) (w 0x442998b5f0452 0x4c14280470aca 0x134c006800b029a 0x46162852b0182)) (q (w 0xa0c0dc80d114a5 0x441f782590d72 0x208452882b70a56 0xaa449685c509a6) (w 0x4c142800b029a 0x214c3cd4011801a 0xa1402387ab0a6a 0x1924005814d0026))) (q (q (w 0x1eb452885231552 0x552068c01111aa 0xdb430380bd0332 0x81c32081b9006e) (w 0xfdc09481970412 0xefc10282330282 0x96418b83bd0766 0x30435c80d10692)) (q (w 0x23543d682b714a2 0x443d584d31042 0x5340098285008e 0x2c00989230016) (w 0x461ea80d28017 0x4e03887e11661 0x8201bc2b10041 0xf41cf40bd9606)))) (q (q (q (w 0x34614985b28183 0xad415886f30042 0x1e843d48525116a 0x50624185c90016) (w 0x1bdc3dd852501a1 0x25c2068c4830f86 0x1bd43db815596f2 0x34401381c10f5e)) (q (w 0x15d401085510ace 0x172c0a08871107a 0x34624185c90016 0x1e6c013886f0f39) (w 0x1fdc3258b3e8283 0x1dbc3ce86db12e2 0x11c40bb84c90afe 0x34415880210b96))) (q (q (w 0x50645a81410e5e 0x5060a0883f0de5 0x20f439c87091421 0x3442e5847102ee) (w 0x159c23041978282 0x65c2e5883d0aea 0x5de2e58176832f 0x9d40a787f91379)) (q (w 0x4cc169817c8333 0x9d410685a109d2 0x172c2ba854d0ace 0x64a05ec0bd032e) (w 0x61c417836f07e6 0x1c240694193863e 0x172c23881770e72 0x2f60a080d1017a))))) (q (q (q (q (w 0x34606986bd0681 0x149409f86ff1095 0x5060058824827f 0x10420cbc47f152d) (w 0x67e2c484690896 0x18bc425843703f9 0x186417a81ad0586 0x1b2c12e82630caa)) (q (w 0x149424a8a3b1426 0x1d64094875d0e9e 0x1d8c005875b0b96 0x1c9413041ad8b8a) (w 0x81641c80208383 0x294a104c2930bf5 0x8d614182338cba 0x212212cc5250411))) (q (q (w 0xee447a42618a8a 0xa4e2b584ab0fe6 0x9b63ab826d1195 0x278a101c4950405) (w 0x48c01042a98242 0x45608a80208247 0x57e1c184a902bd 0x20da13fc27f0041)) (q (w 0x842b7886b0af2 0xb1601587b08563 0x820e8c1d10041 0xa6c01042b38566) (w 0xa7e14f80208537 0x8214ec29d0041 0xa84010411d823a 0xa8e15180208543)))) (q (q (q (w 0x82093c285024d 0x44401041098212 0x46608c80208223 0x8214bc2970041) (w 0xa640104125824a 0xabe15780208533 0x820eac1d50041 0xb84010427d84fa)) (q (w 0x75e0eb80208597 0xada0eec1dd0041 0xa1415d42b7850a 0xae614282b88577) (w 0x820efc28503bd 0xb9c01042cd85d2 0xb8e41b802085c3 0x82173c2850cc5))) (q (q (w 0x263c01042e98cfa 0x8c61188020860f 0x82184c6270041 0x2634010430d9316) (w 0xd064e480208643 0x821a6ca4f0041 0x22440104351918a 0xe7e414802086c3)) (q (w 0x821d6c7850041 0x1b5c01043bd89de 0xfa63bc802087ab 0x28da1fccaf70041) (w 0xa142f143ff850a 0x102e39b80208813 0x8221bcb050041 0x224c010444b92d6)))))))) (q (q (q (q (q (q (q (w 0x11a65a7802088a3 0xb22023c285008d 0x262401042c9850a 0x1216520802088f7) (w 0x1cf2033c28500cd 0xa1427e44ad850a 0x13be323802089d3 0x8226ac4d50041)) (q (w 0x8ec01044fd912a 0x14ae142871e8477 0x3b204cc2850131 0x236c01040ed850a) (w 0x14ce2c180208a5f 0x82163c285058d 0xa1410b40218efa 0x100c2a48878842f))) (q (q (w 0x1eba011c0250046 0x1d92012c7b50016 0x44c01f428589a6 0x11ac23e80d2807f) (w 0x11ae27d87568807 0x1d5c00584fb0f75 0x23ac1bb87e888fb 0x14e6005880686ef)) (q (w 0xc1410589a10505 0x153c18f88eb081e 0x97443d43058aa2 0xbfc20341e983d2) (w 0x11340fa88ad10aa 0xb4c09b812d0b4a 0x1eac07b81850ff6 0x15d42be854d060a)))) (q (q (q (w 0x7d60fd82750f7a 0x27c439187d112f9 0x2bc42ec813f0922 0x4dc36189d505aa) (w 0x1e6407b8185025a 0x7d43dc413f8ffa 0x616235879d017a 0x12940a588e501a1)) (q (w 0x168c1dc837b0c6e 0x15820a5c6150b8e 0x420fac58f04fa 0xb2c1504011879e) (w 0x156c3f442cb84fa 0xdbc02b83e90476 0xc0a17fc4d506ca 0x2bb44cf80cd157a))) (q (q (w 0x9c4252856b07de 0x109c2ad8aa484e3 0x1e9a182c3430ada 0x1e9a1b2c7c10bde) (w 0x17fa1dcc7c101b2 0x270c0a787d3159e 0x1d1c1c086e700a6 0x442029c0650266)) (q (w 0x19401780530332 0x1a041d883670266 0x37c20683b90d56 0x10ec3e087a70e8e) (w 0xeda0ccc36500a7 0x521b2c4d30ad2 0x561a2842f1326 0x118c00c86e9085d))))) (q (q (q (q (w 0x177a00cc93908de 0xc7c3f4836711ca 0x4434084a307de 0x11bc231800d01a6) (w 0x1a0200cc0191272 0x21d21b3c46508ea 0x1eba1dcc82d0932 0x46c32e43e989ee)) (q (w 0x46e1f78aeb1016 0xa7a206c53506e9 0x41c1be442f8aa6 0x1243e1437d8226) (w 0x2f43dc843b9552 0xe411c81de88c7 0x154452184d90826 0xb6c06d40398a9e))) (q (q (w 0xa3c456833e81b7 0x137a147c757039a 0xa3c3d5831f0b32 0x36c01c857501be) (w 0xe63d5831f01da 0x170c00480311649 0xc7c0058039042e 0x166426c40098f56)) (q (w 0x105c2a8855b0aea 0xe63d5831f0fd2 0x136406dc599081d 0x15ec2be854f0aa2) (w 0x15d210bc7ab063e 0x290c26f855b01b6 0x85c14c80db91d6 0xe63d5831f0072)))) (q (q (q (w 0x36e3d5831f01b5 0xdac29583950485 0x7dc1058b2506de 0xc7c004857b0016) (w 0x1362004c0db0f56 0x156c1b7836b0786 0x3b4358840f0416 0xc7c2bd80db0012)) (q (w 0x137a004c0390f56 0x11f43e0403983ae 0x1f0206dc7c1107e 0x102c3ce40ed8a72) (w 0x190c109421781da 0x17ec50986cb04ae 0x7dc04b88870a4a 0x2c3dd80ed0f3a))) (q (q (w 0x36c3dc87c1056a 0x2c3dd846b042e 0x45414e40db8f82 0x108406d40ed859a) (w 0x80c2b841f78eae 0x84e13f829c8407 0x7dc1de81cf08f5 0x343518816839f)) (q (w 0xebc0d241f78aaa 0xc7c26c836b072e 0x3435183f10ab6 0x26ba0fbc1f70aaa) (w 0xebc141421787a2 0x2041b581f7105e 0x7dc17e85550372 0x6e4040836f063e)))))) (q (q (q (q (q (w 0x7dc17e831f0aaa 0xd14472836a8103 0xfcc1f881a483ef 0x90e09d86d2834b) (w 0xa3e1c08083135d 0x1e5217ec48d14bd 0x43c055433f916e 0x43e03e82168157)) (q (w 0x22403e80ab0371 0x4d44ee88f2842f 0x20438085ef0f82 0xe5623987cb089a) (w 0x37c09080130dcd 0x11cc3e580ab072a 0x1940408701089a 0xf3420f43af8dc6))) (q (q (w 0xc7c090833e877b 0x105c10b83af0d8e 0xcfe10b831f075e 0xe5618f8395082d) (w 0x1e540fb83bd0f81 0x2ac1ca80df0242 0xcfc00883b10f96 0x1940408701063e)) (q (w 0x2ae1c182170dc6 0x85e05584031499 0xc7c486852b01a5 0x4843ca81230102) (w 0x2ac20186c7042e 0x4842ad882e8243 0x13ca055c0ab0806 0x194c16d88d905a2)))) (q (q (q (w 0x19407781570c0e 0x20438080ab0e36 0xb4c09d85e48243 0x75c13486e70042) (w 0x1c043b084f3011e 0x2cc210bc0650102 0x216c03880b50316 0x194432985d50bea)) (q (w 0x1c61e682670c9e 0x6340c485f71661 0x17d405a4189879a 0x55c0098605031e) (w 0xf3403882d10312 0x115c003401384ce 0x7ec15e84fc800f 0x55c034800680e3))) (q (q (w 0x194c2ea885b00da 0x1c416988d90c9e 0x22403e8795018a 0xff410b80130dc6) (w 0x1c6c03287d70f26 0x48404087010156 0x10a419e850e800f 0x3343e0835700a6)) (q (w 0x17bc49c80810e02 0x2392009c0070f82 0xbc00981b90332 0x1c3e085ef1272) (w 0x1e040870106ae 0x34017812705fd 0x440558081063e 0x131400387cb030e))))) (q (q (q (q (w 0x4e00387cb063e 0xc7c00983f30b75 0x6e2003c0070f96 0x4e2f7839f0222) (w 0x61c017c01105fd 0x1962034c31f001a 0x105c20780df07c6 0x1c0449c87c1063e)) (q (w 0xc7c1b5832f0102 0x2a94141406d800e 0x17a43e987df09a6 0x1f2c133806d09f6) (w 0x1a6040870100d2 0x79c2148129118d 0xd1453687d300a6 0x1a43e085ef0026))) (q (q (w 0x1c0418f835704ce 0x1b4029c0070102 0x1a423d876080d3 0x21343ca4069800e) (w 0x143c1508021024a 0xe4475855d0b3e 0xe6003831f03ae 0xe601c80530ec1)) (q (w 0x21ca029c4fb0ec1 0x181c30486530d26 0x4ec4008b1503b6 0x1f4c38087d70f26) (w 0x48c14c871b1556 0x1f04040806901be 0x1d82034c0391272 0xecc0d2406d8676)))) (q (q (q (w 0xd1c5618369052a 0x154418f800d0476 0x75c475407187e6 0x257c20a807100da) (w 0xe4003831f00d2 0x1a40c987ca80d3 0xe6003800d0072 0x1f2c0c3801106dd)) (q (w 0xdaa034c007063e 0x3cc074406d867a 0x2be41e083e480e3 0x3cc0038071065e) (w 0x204380803900d2 0x123c0408701026a 0x12b4064407180d2 0x24e4287847f067a))) (q (q (w 0x7403887c10bde 0xe40038081063e 0x24e4036850e80e3 0x1172003c007063e) (w 0x113423f871b01de 0xe403480070f82 0xa3a036c0810e02 0x14c18f800d043e)) (q (w 0x1b8c1e083a301a6 0x1f4c034893d097a 0xe400387c1008e 0x10cc34480810e02) (w 0x2c5406f838d082a 0x123c40088f30c72 0x60423f86c7026a 0x1f5c3c9831f07fa))))))) (q (w 0x1f0402387d300d2 0xe434485ff000e 0x4ba029c0810e02 0x55c46c82d10272) (w 0x1c6c07782db02a2 0xe43c9835700a6 0x1f04040870100e2 0x14e2ff864b000e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1108007568822427798),(2,123709756727450),(3,1117010919383703672),(4,9187586551876923605076),(5,2040039),(6,163),(7,119860593524869),(8,123709689569481),(9,968391031362994228),(10,8302003219252859027591),(11,126458937974886),(12,123709488275657),(13,123709890969806),(16,959370085729984564),(17,841892317138354110433968857093),(18,116556286443604),(19,712789),(21,14295179351),(23,68010121093116263144898612),(26,65894021054729772913016972),(27,136901614182452),(28,1117009819066105908),(29,1017930077441392789),(30,139649050722388),(31,59243416400322270162124933),(33,6896712543703496560642099014475796),(34,11806461201007570526230),(35,1040415082645200921),(36,69825498415157),(39,14905541226990418763829),(41,1855619400214323320),(42,18790686728),(44,13825794191),(46,8523377657286786998407),(47,3579091711206292111377),(51,127003794268213),(52,1117009819066105952),(54,9150580473189064704022),(56,1117009819066105861),(57,4026966036),(58,436896997510029337),(59,178283314408939000453610389508),(60,9408961009153916764322),(64,14295834777),(70,7416311779893550694533),(76,702645114753835061),(77,13423149177),(80,1013422626637553797),(81,4219246330294658315468693994274948),(84,62871743399174749788635270),(86,135803981865124),(92,7637744768020833730696),(94,136904298537032),(96,9371936898473952002132),(99,25388475337674377253666820),(104,8302016730051741024391),(105,14631420108),(106,3579082725447514112020),(107,1108003715900235859),(108,118211795853513),(109,117658012811350),(110,1013428127148482695),(112,17614157431096058850378155918396276740),(115,7896165820435117293640),(117,14647097636781151133702),(118,828760198508388404),(120,36573917189982056488345625),(124,1396185711593791535),(125,1153058408570200265),(127,93098061391703900307161128),(128,572010485298888783),(129,15436677241),(130,69826371018774),(132,84122639949876),(133,9445881518899704029391),(134,1013429776416292997),(135,932355636938809479),(136,117107988783156),(138,86321931657268),(140,84122639835188),(141,1108009217821417622),(142,117108257234996),(143,1148541614467727558),(149,153937332346899),(159,21103644623548494239570626123737186329),(160,16711745704),(162,8523395679379461972100),(165,9408875429215654715544),(169,1261048029516038151),(170,4685936917166730682393),(174,77379554481079565893968025),(175,9408947489558740263112),(176,69827109330969),(186,1117015859333357621),(187,136904298971355),(188,4564091872093458728512109260570781),(189,1148544913002610895),(190,4026941462),(191,122608030015634),(193,1121518367436087494),(194,5192913417356609034202824617402393),(200,76775608026058168688844940),(202,16040190086),(203,117111478526085),(207,67103463621898386686623878),(214,1157562004707401768),(220,9798992004),(221,9076811512392852299977),(222,1062237182425375939430101565465),(223,1040449724912705683),(224,68010121093121211618361384),(225,118211795460230),(226,9372054001961546662086),(227,9076811512392852299911),(228,1013427028241186973),(229,17114800343),(231,963871485595402292),(232,95119098552372),(234,92919806599220),(235,11342749748),(238,11074052148),(239,774711505958502453),(241,170427859460137),(242,995412629463040040),(244,6912622639),(246,10847144907794660253702),(250,9408947487359112798260),(251,999917328266723463),(252,126455716831366),(254,572017632325910620),(255,9076838540037326405767),(256,8302025743298712887456),(257,572023680243867714),(258,140754199715892),(260,572017632325574681),(262,3557007385),(265,846777894948724788),(268,64987621964039613358063668),(269,1013427027301343385),(272,127008023060519),(274,1153061706769506511),(275,6510272585),(276,102266259734690),(280,1153022671556288564),(281,990911779219087566),(282,119861197578446),(283,1148544913673797807),(288,14832746653),(289,391846156487041044),(290,117112082505881),(292,9076811512392852275335),(293,2150187976193165593699170983927814),(295,124259109470341),(297,9445881518899100090530),(298,32439150198804),(300,572013784034877465),(301,21475221521),(303,20804182041),(304,4685968444013859799123),(306,21475172369),(310,7859218291292468068392),(311,97318457409577),(312,1148541614467752098),(316,1878070867628875802),(317,1261054628464893974),(318,12550823988),(319,12013690932),(320,9076838540037796208775),(321,14832804046),(322,127007083233413),(323,463924093772177430),(328,69825498578969),(329,1153061706769514703),(331,103916265185332),(333,846777896962129972),(334,846777896961998900),(335,828760198978109492),(336,846774597487591476),(337,846777896022474804),(340,7859069666459330330664),(341,122060220711091),(342,436896997979865126),(343,101716168220724),(344,9187469457733634654248),(345,136901614051380),(347,101716101103669),(348,136351858360373),(349,136351858229301),(351,1540284404982276118),(352,170428396429350),(354,66527634841684),(355,74959304463343812181368885),(356,860291444220592181),(357,842263300809064500),(358,12684861492),(359,17114603739),(360,21475328017),(367,32038784983802034472189980),(368,12684992564),(369,990909030103982132),(370,64987179224154252015452292),(371,12013756469),(372,136905707692084),(373,103915527094429),(374,69826371133534),(375,8120967255),(376,1121506270727094344),(379,572013783833608233),(381,495455338007855152),(382,1860056471602651161),(383,7859249834636835307572),(384,262474421489161483201370275844),(385,74357129229031411410845828),(386,9408879931166014693577),(387,968391031027605556),(388,103915527094324),(389,950348591616016516),(390,1022420481855488052),(394,210015244574807),(395,131406069620886),(396,32988906012708),(398,112713431916677),(400,1022418281489924148),(403,14831853655),(404,119860593467525),(406,954875284611965060),(408,995405475254698012),(409,3800466180030908145686),(410,423386198627786759),(413,136354877866025),(416,131404324462644),(421,999917328669024391),(422,7859069662060276514856),(424,1153058958661099572),(425,227054990180374),(426,126454307168284),(428,14295474323),(429,9445881518899636715694),(430,8117414155484079988869),(431,116561655308372),(432,1153058408234164276),(433,981902380739707084),(434,1148544911861416087),(435,8302030246897937604770),(440,114912724025508),(441,1567305453124878364),(442,130857387614409),(443,93095626998029946009854002),(444,15053020595190753755202),(446,7563894739682481840262),(448,932334193106534532),(450,2891817),(451,532374972757682964120619630737),(455,8120885301),(460,549710364621833915466157047953),(461,5903665252851260727429),(464,9371936899574268936295),(465,112713432014993),(468,32038674249289998237212676),(469,2150158271677700482952799449350159),(470,990910129816936500),(474,153936527040519),(475,9076838540037124849815),(476,1148544913673519188),(477,1441218408326119449),(483,1013431426556215382),(489,9408852910117939150934),(490,1121513416210718772),(492,9408956492909435781240),(499,1585320401524457551),(500,126458065264724),(501,11275468849),(502,1540282755445891091),(508,1112492474402897972),(509,69826169684018),(511,103915594154037),(516,702645110458195989),(518,1144041313375207625),(525,109961364316184),(530,122608969900183),(532,122060220711062),(535,1112490274037334068),(539,77380661294714142405591092),(540,1040455223410835663),(541,9187442372359699791925),(542,8043748807169197809826),(544,1013428127953789062),(545,1040449725516685447),(546,4685896366076104933396),(547,32988905996308),(548,8120885298),(549,828752501926993972),(552,101165607051316),(557,1108009767845683378),(559,15090697706923750531080),(560,117661972496408),(561,75263528238629834671489077),(564,124258303909940),(571,67103426737414140121596054),(574,136903560331350),(578,9445858986604090376244),(579,119688342092277903713206338),(581,222122824515637),(587,224857241894961),(589,8191322751511731183749),(592,27716395033),(595,117108525670534),(598,5756068781163868618805),(599,1153058408570200212),(600,130857387475110),(603,123709488275604),(608,572008833749524500),(609,117661972291668),(610,123709353918612),(611,139654017433743),(615,140202431144086),(626,117277167935686705756143620),(627,1108007568822427783),(628,74960817127884703157878837),(631,136903627317300),(633,9150490359409638965264),(634,1697923587086237721),(645,20804984885),(649,1040471),(650,14647043593583743655945),(651,436900845800882217),(652,5679337159514763458467752835358745),(662,13503584176538181550126),(663,950360687451996212),(665,7933005276386017091636),(666,1144045711421718729),(667,123709889871900),(677,1153045214430617760),(684,222122824515613),(699,96717976576180674074034180),(703,9187478468785342161058),(706,139652339761278),(712,9076816018191838306482),(720,117661972529180),(726,1720444882952806479),(730,126458200227942),(731,117112150016197),(735,13023838211936069525533),(736,29058572317),(740,17114800353),(743,1013420430231478408),(744,1751936540138848260),(745,1261048031395127301),(746,3449113),(748,1823994134176776196),(749,1842008532686258180),(752,139652338819167),(755,3547445),(757,1720444884026662999),(758,140203572076764),(760,3318031),(761,3350799),(762,3481873),(764,609136323133350497794323972231),(765,210015244632161),(766,1040449725516660871),(769,990910129816969369),(771,3514649),(772,3547417),(773,3318043),(774,136905774579814),(775,15436677187),(776,126458199482470),(777,3383583),(778,140203706294487),(779,123159664599136),(780,3547423),(781,69825901289525),(782,3557007382),(783,139653412798505),(784,3350821),(785,262474118076930293647676858374),(786,3252519),(788,1261074419674193925),(789,262472305979671133941301526556),(790,1819512527466643500),(793,17114800312),(795,140752589643991),(797,936859236700323973),(799,1042377552306031876766913732630),(801,3547447),(802,14942340130748496445506),(810,3547457),(811,828750302635253896),(813,1441321209106374676),(814,119861063303365),(816,1585320401323032655),(818,3318109),(819,14610298737421724516418),(820,756685010740740136),(823,8486204891529061244949),(824,170434436153382),(825,3579082728199984545812),(827,176478126571607),(828,1108003719121936531),(829,1914090322020401200),(831,1076480171736342663),(832,8043748802220925706402),(833,117661972627496),(834,1008928926104912016),(839,3579091736498750930966),(843,83573018247301),(848,3481969),(849,7785431311701242953865),(851,123158725075040),(853,1117012568181407864),(857,26389956968468),(861,8302034753246343700625),(863,8043721778971679006760),(864,14698586308),(865,3557138452),(868,76775866352537745550262422),(871,110514207260805),(872,7859069664260307075112),(876,1153061708849987770),(886,136352864600105),(887,16644636840),(888,136353804877944),(898,9187514494832574906515),(908,572013784035155993),(913,123314344747336099095494722),(915,1153051261744439483),(916,1387155418434150425),(920,210015244525647),(921,9408947486810162086045),(922,103909687730201),(925,136904298897556),(927,136904298946775),(928,21475270685),(933,671089676631277593),(934,136904298897596),(936,9076838540037863366854),(943,6510313489),(947,118211795460249),(949,127008023060646),(950,1008916274606768169),(953,1148541614803312800),(955,792320012448562785433919438901),(957,3579051193653321211912),(959,1143997876692230197),(961,1787965337627713540),(963,210015244525659),(965,15053020599039849799746),(966,1148538315932745878),(967,140202833797310),(968,193520556793941),(970,1116972980930379896),(978,8302039254097997709509),(985,210015244501051),(991,8707854090377985540253),(996,21475328045),(1004,572010484828905494),(1011,1148544913740849359),(1012,117112082866324),(1013,15436677161),(1014,126455112081448),(1015,1540284404713701401),(1018,3383639),(1019,3383607),(1022,46732801155094),(1023,130857387319462),(1025,210015244730471),(1026,10134429749),(1028,55616823314312737675935797),(1029,1108003719927685270),(1030,66498963579883003948712076),(1031,2576140874392338474293129025896501),(1032,314470321581096005162735476789),(1033,188574767759382),(1036,20804182038),(1038,1117022464994148540),(1039,1148539965200285846),(1041,3383679),(1042,15436677288),(1043,8523538517),(1045,140204444582108),(1046,140203236532431),(1048,140754066178268),(1049,3137913),(1050,69825498357789),(1057,126458870366249),(1058,140204444451004),(1061,572017632325910608),(1063,17114800374),(1064,8191322753158112985223),(1066,3416405),(1067,3579091739247865643028),(1069,3514721),(1071,96717976684280812919078941),(1072,1724931989905834064),(1073,109961632751644),(1074,631419243840446821342454792354),(1075,792313664997628419433094881326),(1078,1126029664315736221),(1079,16711950551),(1081,871606505633623526136498110493),(1083,139651399532665),(1084,11363577184513824161817),(1086,126454038732824),(1089,9371909852130196578344),(1092,2547760),(1094,2891897),(1095,262470492037476332793191841836),(1099,4543769842966944693432111093366920),(1100,7933005284632488460420),(1103,120960709206164),(1104,32988905996310),(1106,117112082505876),(1107,20803952659),(1108,53332622835760),(1109,112713432350856),(1110,3416373),(1111,8486204891529061244976),(1112,122060220457095),(1114,16711950520),(1116,1585336894333083733),(1117,999920078253867162),(1120,140204444491960),(1121,140202833780924),(1123,3221536790),(1125,15436415097),(1126,1040445326731427912),(1131,15168315597),(1136,9187433413538822389784),(1137,14295908557),(1138,122060220211335),(1139,7416419867934143488133),(1147,3137847),(1148,1040455223679312073),(1151,95668719894569),(1152,1035947774888738918),(1153,136904298913976),(1154,169328817643556),(1158,15168282825),(1159,15168282788),(1161,1108009767241474195),(1162,2302000),(1163,20804182054),(1164,16711868600),(1169,5704687641),(1173,139654017433777),(1177,32988906012692),(1178,27716395046),(1179,193520556802121),(1180,120960709206217),(1181,2621481),(1183,3579082725447514095624),(1192,981897982156013608),(1194,1783483730447679532),(1195,15168020644),(1198,20804059161),(1199,990909030104375444),(1201,207266465431590),(1204,828750302635278469),(1210,1585320401457291293),(1214,193520556744781),(1216,572010484829167641),(1217,126457259958313),(1218,1035944471051493460),(1226,1148541614467629206),(1227,69826371108912),(1231,123709354033300),(1238,50583239335956),(1241,117112082899145),(1244,1040453574143418518),(1246,20804157465),(1250,1040453574143418569),(1254,708183308432400696630166290438),(1255,1288081173763186710),(1260,210015244632123),(1267,1117014217448464504),(1268,9150292209824074612856),(1269,1040449725382860936),(1270,77078097798434203857256594),(1271,954848886466486293),(1273,20892398829588),(1276,3579091732646768836616),(1280,1040453574143320214),(1282,932355637073027208),(1283,9076838540037124849798),(1284,114362699792517),(1289,69826371133488),(1292,170431214927919),(1293,66526963810396),(1295,193520556703823),(1296,140202431144134),(1304,6789122481387425898629),(1306,609136020496080754009288392838),(1308,210015244574814),(1309,210015244574817),(1313,16577495204),(1314,9076838540038265684103),(1315,15839584420),(1317,1108003720128938134),(1321,120960709206212),(1322,170431214952489),(1326,8744680039376146169992),(1330,8120606742),(1331,1126035162276708530),(1332,9371648620262064889941),(1334,1040442027995627655),(1336,169328817643540),(1338,120960574963845),(1350,16712122593),(1362,1148544913740783817),(1364,2089209),(1366,8120606745),(1368,69825498578992),(1370,1067465825119142024),(1371,1108016365720846375),(1372,8523620369),(1374,1108007568553951367),(1377,1108016365720846471),(1384,9150287705672744869909),(1391,9150598490336890331256),(1392,69825498636336),(1394,12684566576),(1397,123709488275652),(1398,123709488275589),(1400,1842030525804879918),(1401,2150175606465360032561456914800686),(1402,936859236700463249),(1408,1153042462564171933),(1413,141302412320932),(1420,2150175605558665681361281499701254),(1421,178283314409033577145766584324),(1423,40133852315665),(1425,9408956494009484279928),(1429,436896998315434009),(1433,614066622311299973877240742008),(1439,2621457),(1455,9372054001961546399910),(1456,9076838540037124849811),(1458,129757070459037),(1460,8302034753246343667857),(1463,29319919473868719998050324),(1465,140754267250845),(1466,136900472979496),(1473,169330495365149),(1476,1153045211343241373),(1481,9076870067985174896847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8c1e4874b12bd 0x1fbc1f6841d0602 0x1f5c03682bf091e 0x11c3e9806900e2) (w 0x14c3fa80070f82 0x4d404087010072 0x20438080070f82 0xcdc19c89cc800f)) (q (w 0x41436584230c32 0x50c29283151026 0x97431685f116ea 0xbe416b82dd04d2) (w 0x1d6c3ae848f05ea 0x11e01587610016 0x1d5a029c0190135 0x1d62029c0530056))) (q (q (w 0x26c136805305de 0xd3441a870680a7 0x218451c40698552 0x227c22683cb00db) (w 0x2c3ad849500d2 0x1c63a980530ec2 0x1b4433484ad0e09 0x267c57682a9069a)) (q (w 0x14c3b083ef0016 0x57c149823480fb 0x1d6403887630b8a 0x159c1f7800b00fa) (w 0x1d82038c0530ec2 0x1fa203ec0530396 0x1d6403e876300d2 0x1a61f780710032)))) (q (q (q (w 0x24e418f810f03c9 0x1d8c2928a1307d6 0x1d6c00c807d0eb2 0x14c3b080690016) (w 0x1f61e5884a80e3 0x1d6c29280710ea6 0x1a455e84830016 0x14c3b083ef0ace)) (q (w 0x1cfc0e381c08113 0x159c1f780890eb2 0x22603480530ec2 0x1d8c0af84ab0469) (w 0x1a455e80710112 0x1d842b383ef0016 0x44412406980a6 0x2c2e581770992))) (q (q (w 0x1322038c0530ec2 0x50c30e40898022 0x1c623880708137 0x1a43ab8677008d) (w 0x1c842b18253089a 0x1d8403887590b8a 0x195402340ab80a6 0x2d638c86ea808f)) (q (w 0x1d6c51c80470d95 0x220c3b187570016 0x2ac038875900d2 0x1d8a023c0530ec2) (w 0xac425785c50c36 0x11fc005875b022e 0x1a43ab80470e0e 0x1e2055c0530ec2))))) (q (q (q (q (w 0x2ac05a40798ac6 0x1a43ab800b0eb6 0x1c1c23f80790ec6 0x1d840388759008e) (w 0x1d62023c72100a6 0x1d8c38c8155005e 0x20455486c10dd6 0x2c3ad8721063e)) (q (w 0x11c24180690eae 0x2c41280530ec2 0xbb2017c0530ec2 0x159c54687590a4a) (w 0x9c3ab84f70ec2 0x80a023c02f0eaa 0x232a029c74f0eba 0x14744a8406989c2))) (q (q (w 0x1a0c41584ab0952 0x1c84034876100f2 0x11e0238763005e 0x11c3ad800b0ddd) (w 0x1c6115890480d3 0x22ea055c02f0d05 0x281a05ac3f502e6 0x134c47c80110502)) (q (w 0x2d82062c3430ada 0xdc41f040c98ada 0xdac35f83b30062 0xa02066c3231412) (w 0x33433481ff0cfe 0xdd42b684d30192 0x2ac064c0c50686 0x336023875b00d2)))) (q (q (q (w 0x80c3b183650f19 0xd0c0628759019a 0x2c3b080690156 0x1d3c3ae80470eb6) (w 0xfd41db8430808f 0xd0c2b684d30906 0x2c37780470192 0x32624a875880d3)) (q (w 0x232a066c0690fd9 0x6b4215406980d2 0x120c2ad80e98ace 0x1d842b38575008e) (w 0x120c074410f80d2 0x1d842b38575008e 0x34406440e980d2 0x120c0fb88e50636))) (q (q (w 0xc8c24d86ce8193 0x1a040188ab481a3 0xc8c26c80d109ba 0xfdc1fa80c90616) (w 0x3343a9810f01d2 0xc602384830e42 0x11c241872100f1 0xc403487610ec6)) (q (w 0x1ca018c02f0d06 0x504377404785b6 0x3260ee82a080d3 0x13648b804d1031) (w 0x336203838b0085 0xc4226849503f9 0x1d84005875b0a4a 0x1224439405380a6)))))) (q (q (q (q (q (w 0xe9c2b886b70caa 0x1c1c4468975097e 0xc4226874f0eba 0x19a2068c02f0eaa) (w 0x19e4155834b0192 0xb342b5868112a2 0x1c84341846d0902 0x4540348031005e)) (q (w 0x34402987630906 0x216c018844d0972 0x2c6a064c5710d6a 0x1544ae82f9015e) (w 0xe9c06680e501ea 0x1d7406486eb0972 0xd5c018844d0e9e 0x1824321865500d2))) (q (q (w 0x216c35788550d6e 0xbc3aa85710d6a 0x216c018844d097e 0x1a0202ac5710d6a) (w 0x142c26784290902 0x1d8c03480310e42 0x1adc32180d100a6 0x120c05580550ae2)) (q (w 0x15c435a885b0972 0x1d82018c031089a 0x14c3b180311552 0xbc01387548063) (w 0x1d5c06288ca805f 0x1a40188759005e 0xbc437875680a7 0x1d82017c0310eb2)))) (q (q (q (w 0x222017c02f00a6 0xc625285c7059e 0x184200dc4650035 0x13ec37d405389ee) (w 0x1a6437870080ab 0x14044c2e708b5 0x1aac00589008157 0x31624f86aa815f)) (q (w 0x1692064c3b31725 0x3462c3835b07fe 0x39609681370ba1 0x1b7a074c343023d) (w 0xba087c6dd004e 0x98442b411f83ae 0x21542ea80428243 0x4843bb864d0c9e))) (q (q (w 0xdc2be412181ee 0xfe42bd412388fa 0x49623e803703ae 0xdc26d854f0af5) (w 0x48c092859b03ae 0x13e4231412388fa 0x48c23e800b0f76 0xb4c21d8122824b)) (q (w 0x1ee427c80bc824f 0x2c3dd847d024e 0x2c0c287ba824f 0x4be2b780db0dee) (w 0x2bc44be87230241 0x216c1bb81250f56 0x1ef43268653115a 0x7a43ce85250f02))))) (q (q (q (q (w 0x1bdc05e87b904ea 0x2c3dd856f01b6 0x1f0c09185510a9e 0x103a090c47d1552) (w 0x114c2d387ab09ae 0x25410a8809089a 0x1ddc12b85410dbe 0x124409082f9167e)) (q (w 0x14943c087bd05da 0x1e7405e87b9024e 0x11f455487c30246 0x15442a6800b0f76) (w 0x7a409f41218af6 0x1ef4004812584ea 0x2f43dc879d0f02 0x1eec2b780db0dee))) (q (q (w 0x4bc09085730016 0x11f455487c30246 0x2600587bb09f2 0x297205ec215005d) (w 0x156c2fc4121873a 0x49e2ae829c8247 0xa7a097c55f0539 0x84a09cc10904fe)) (q (w 0x226421641098212 0x51c0a48794827f 0x15c097842c8283 0x22a202bc14902ce) (w 0x1e7a097c2670796 0x1fc017415589f2 0x57e27c87c480ff 0xba0b3c4f90f4d)))) (q (q (q (w 0x59c3e941738422 0x5de0df81b882cf 0xfbc06c819f0d01 0x1f43ef4185868a) (w 0xa601480c680fb 0x31e27c85030fa5 0xc0c0c28aed0f3d 0x61e1f78abd084e)) (q (w 0x62625484ab01a5 0x2bc4447878b143d 0x188407f418b85b2 0x113c2298723111e) (w 0xd61bf803481ff 0xf4a0c6c0270589 0x6cc1cd418f894a 0x42e2b4810a8327))) (q (q (w 0xfa0ccc4ab0609 0x340a2403f810a 0x516006843c810b 0xba011c0f50045) (w 0x6962be819f856a 0xba0d6c1d1005d 0x81c01741c184d6 0x246048802e838f)) (q (w 0xba04ac095005d 0x22c0174097812e 0x21e043802e8117 0xba03dc07b005d) (w 0x75401740838106 0x7560f7802e83a3 0xba0ebc1f1005d 0x74c01741db83e6))))))) (q (q (q (q (q (q (w 0x7660ec802e83a7 0xba047c08f005d 0xabc01741dd8416 0xde01b802e83cb) (w 0x77a017c20f005d 0x7ec15b41df83f6 0x7be0fd82b883cf 0x77a0f8c11f09b9)) (q (w 0x77e26c84dd0472 0x159c0f9c19f0af5 0x7ee27781df03ef 0x117a0fec09706d5) (w 0x2c3e74207922a 0x11dc3d3420b8fae 0x83e1c1837b0e8e 0x1f7c1d183d90731))) (q (q (w 0xa9c51d86e30252 0x19543218823167e 0x9d43a386a50d3e 0x734075828c8423) (w 0x7840f5802f12aa 0x245c12b826305aa 0x179c17c82f51432 0x84e13a86550c86)) (q (w 0x5040ec8323007d 0x1f7c1d183d90732 0x25c10986cb1476 0xfe3c987d70e8e) (w 0x856133888914a9 0x150c32584e31269 0x1b8c1e68269167e 0xfe1088215007e)))) (q (q (q (w 0x312108c3c50cc1 0x273c1d540c58946 0x6c43c886b3097a 0x182434985ff0c26) (w 0x12c053421782a2 0x30c02880be8097 0x29e01586f480a3 0x1f2205fc02b0f35)) (q (w 0x74c3df421f85b2 0x132a115c51d121e 0x28240dc42358ea2 0x134c29a83b30502) (w 0x8e61a1856d06ea 0x6e211dc1e71231 0xfdc047c08f0106 0x1e7a130c42d1156))) (q (q (w 0x158c0f9426b82be 0xa0612b802e84db 0xa361a381db0961 0x4fa147c32b060d) (w 0xa6c08c81590abe 0x292a084c1090546 0x764127413f946a 0x6fc11c415989a6)) (q (w 0x1b22127c7c5037f 0x15b4221834f0246 0xa5608f83d48247 0x74608c81d10545) (w 0xa7a14cc59d05c5 0x13ec01b429d823e 0xba155c57b0553 0x21e412b81e1039a))))) (q (q (q (q (w 0x179c17c891714aa 0xabe13a86550c86 0x4fa0efc55b03bd 0x9fc14e413f87de) (w 0x9b43e6429d83ca 0x7e40b9426d8a26 0x9c3d641f9817a 0x9b43b680810563)) (q (w 0xac2136c00b0f8a 0x9b40ba42b1823a 0xa7c139844882eb 0x9b43e5811f03ca) (w 0x1f2c28281750562 0x77c207417584da 0x18ec0dc41df863e 0x9b61fb88510d46))) (q (q (w 0x3c36c83970e4d 0x1e3c04286370992 0x12942b5810b0036 0xa4c112826c801f) (w 0x129430a801b077e 0xc6006803106ce 0x42e28f81d309b5 0x74e03f808b0371)) (q (w 0xde20bac1750f71 0x229c2bb4225892e 0x41dd426d8002 0x1ccc5b9818e8527) (w 0x73a158c5870b8e 0x1f3c14941cf83ca 0xade14986f6856b 0xb9215cc01b04a5)))) (q (q (q (w 0x207215ec8e70cae 0x12ac06982410242 0x133c44c82d30852 0x56c083811314e2) (w 0x486006856f01be 0xaf4090880509d1 0x15c435b85e70ade 0x13dc59f86e08243)) (q (w 0x195404b81210366 0x1adc2f38b8306aa 0x287a090c1030ae2 0x19142454241878a) (w 0x1adc32a897d0482 0x1ad442d87910002 0x1dc12d8954857b 0x8c09581310f06))) (q (q (w 0x3dc32d87290002 0x9ec07284e480ef 0x9d443e80f70c52 0x1adc2f386090002) (w 0xc2072c1210ae2 0xc608180e50b8e 0x394018814b0205 0x1ef415e403187d2)) (q (w 0xc427b85b481cb 0x4861c787aa8063 0x5e2095c4a901a5 0x1aec0db836d08ce) (w 0x4c600683db012a 0xd420bcc1e10501 0x95c57241b78b0e 0x79429980bd0212)))))) (q (q (q (q (q (w 0x342b58103012e 0xad2018c031023e 0x13dc2b886b70caa 0xc6018887d0213) (w 0x96e12b80650179 0xa4a018c03100a5 0x1840fc42818f8e 0xd3c0ca406182e6)) (q (w 0x65602c84ed09e2 0x15c428187a30579 0x134116824a856b 0x245c17c823f05ea) (w 0x92e15a86a6847f 0x1be2072c02701c9 0xca426e42b582ea 0x171c00742bd899e))) (q (q (w 0x76428582bc801f 0x1bcc35b80850c86 0x92c25285030ae2 0x248c01884d30fce) (w 0x15a400682b0857b 0x2e0c2d080270062 0x92c2b886b70bce 0x9cc338424b857a)) (q (w 0x2434069845b0f1a 0x7f419181768563 0x5de3b581db0686 0x15c435b86430561) (w 0x6e40ec828483fb 0x8a41fa891303b3 0x134c486810b01a6 0xac63b581d703b6)))) (q (q (q (w 0x1dac55281e103f9 0x7f61a1856909a6 0x28840cc88ab01a5 0x92a15ec343012e) (w 0x185a0fec03103fa 0x3960fe857101ca 0x4341fb805d0615 0x23e41a180e9132a)) (q (w 0xb3c486836280bb 0x39402e84d3154a 0x39600680310496 0xec074c59b0545) (w 0x436269811f09b6 0x8a40fec5311585 0x49c13e81ad0372 0x3b4228844b03a2))) (q (q (w 0x7942b482cd022a 0x134c55282b081db 0x49e00681158ad2 0xec487812b086d) (w 0x134c08f810d0fce 0x4ae13e829a821b 0xc40f282bd0219 0x1a5c001410d81ca)) (q (w 0x34c19684a909ce 0x47c26e87e7121e 0x394086856909a6 0xf9c42f410d8062) (w 0x25f4000845512ea 0xc4093810c835b 0x1c443c881ac821b 0x1adc32a87bd01da))))) (q (q (q (q (w 0xadc2b886b510b6 0x1ef42b886b70caa 0x394018800d004e 0x3960868617021a) (w 0x3b625285c70571 0x17b4129851d031d 0x342e3882d078e 0x39401380310ad2)) (q (w 0x4541af40e5821a 0x4360728031001a 0x49e3d682ef0f55 0x486072810d0241) (w 0x49e08680e5024d 0x12c4325832f06a5 0x14c40eb82f50286 0x6c1dc848505a6))) (q (q (w 0x342e38587105a 0x1eac09381210062 0x225a00dc0e5021a 0x134c4864031832a) (w 0x43628e85ec81cb 0x146200dc5050035 0x216c4be82410f22 0x49e186803a8243)) (q (w 0x6da0c7c27d0b21 0xc5c07641958b8e 0x23fa076c56b0c2a 0x1dac26981ff0a62) (w 0x6b62b5831b06ea 0x4742ce80570431 0x21c0dc4057875a 0x614213407b80f6)))) (q (q (q (w 0xfbc2b580d90312 0x6c0818087801a 0x2064094881e81b3 0x6c1f786b70c86) (w 0x195414041858ae2 0x6e40ed8a44836f 0x19742c68a6704fe 0x47c26987e709ba)) (q (w 0x15ac06c818502b2 0x9c206cc01b07de 0x141406c4185801a 0x7fe471801a81b3) (w 0x86616d87670e25 0x34c00d83ef03fd 0x36606c84ab0952 0x6c40d780cb02dd))) (q (q (w 0x29a43db40a5814a 0x5be41a870e8197 0x6be288850d0b5d 0x258a0d8c0d910ed) (w 0x12542fd8523156e 0x15b426986ad1046 0x6c60d885710206 0x85a0ffc27704a9)) (q (w 0x255424989f90a2a 0x114c227825d044a 0x17540de42178796 0x85a0dec64f0ca6) (w 0x7fc0de82f9043e 0x2dcc0c4421781ee 0x87e03c85c50b0e 0x9ea080c4910201)))))))) (q (q (q (q (q (q (q (w 0x18242f3885500ee 0x27e4349868b0caa 0x55a125c0f7097a 0x22b442a85d50046) (w 0x1acc326864f0f06 0x191433382250916 0x89212ac0f703fe 0x203c4258997078a)) (q (w 0x292138c1ff0982 0x1a4c30588970c32 0x18b41d284930122 0x97411286e30316) (w 0x604259825704d2 0xbd416a82d90fae 0x215401140a585f2 0x81c3268783115a))) (q (q (w 0x199c112848b0d66 0x114c22787230c8a 0x24ca011c0f703fe 0x28640f58af101d6) (w 0x122c32587f7122e 0x113c39186450cce 0x9c2075c27508a6 0x114c22780230922)) (q (w 0x7cc37e402381ee 0x7ce57980488317 0x3fc131822f05f5 0x193418c852d115a) (w 0x19144338af10d3a 0x9d4229844f0e46 0x1a4c32a80a481ff 0x1e9c1e58793097a)))) (q (q (q (w 0x85c38040a58926 0x114c22780ff014a 0xf2c27c87930fae 0x125403e40a58f4e) (w 0x75c27685230b56 0x2942d585cd1602 0x15b426984b3089a 0x1f600687a7018e)) (q (w 0xf643f380b501a5 0x2c0411582290b9a 0x29600684d30216 0x31c052823d00f9) (w 0x1f6259844d0f4e 0x25c10986930481 0xf14249824b0e02 0xd5c3c987d701d6))) (q (q (w 0x4543e940b580fa 0x1f6006807d016a 0x2bc4447878b0201 0xb5416c8453089e) (w 0x194425a867a816b 0x97429482f9132e 0xb4c2d4851b016a 0x1e4c3eb844d0092)) (q (w 0x12cc03e87df0b9a 0x2d6006821e80fb 0x7cc32587f71431 0x114c17684910eee) (w 0x1b32075c52504ea 0x62c07540ff812a 0xfec09480d681d7 0x3ac09287fd05da))))) (q (q (q (q (w 0x35e13a85670a4a 0x35c3e780230df5 0x159c2bd819f0016 0x2aa42bd819f0efe) (w 0x1f603e85670002 0x13c41a784a70821 0x134c052856d03ae 0xfbc00387a7018e)) (q (w 0x1f4259844d0f6a 0x1a0450280d2814b 0x82437a40d7801a 0x40612c87a081d7) (w 0x1edc37a89850411 0x4560058aa903ee 0x1bca0c5c3a10fa9 0x9b20f9c6fb09f2))) (q (q (w 0x1a4c03786550c86 0x13e425e89f90f9e 0x1d9c0f981010796 0x1040c589390906) (w 0x227c0e581c301be 0x29400581150afe 0x1f6006844d00fa 0x1a4a052c80b0cb9)) (q (w 0x45624184bd0b82 0x15ac0a084cf0149 0x2961f7840f14ea 0x29425681150855) (w 0x1e9c1e58a750822 0x1c6c3ef856b010e 0x1ed438d883507de 0x1f4226871b08aa)))) (q (q (q (w 0x34429082c8822b 0x1e442285c50312 0x342b3800b1056 0x7dc01186e481a3) (w 0x32c22a870b0e2e 0x32a011c44d01a2 0x8c22680d102de 0x4fa011c07d022a)) (q (w 0x26625680991272 0xfbc44f8a7503ee 0x45400585670046 0x5f2011c44d00fa) (w 0x32e13a807d8266 0x45638a81170df5 0x1e9a043c0870dd9 0x1c0118483025e))) (q (q (w 0x21e0438022825f 0x4fe13383cb1561 0x27143d380870fbe 0x21e01187d3025e) (w 0x8c097c5010f4d 0x22ea043c007010e 0x1f9c06983f50112 0x16e42b684d301ca)) (q (w 0x1dac1288b010b9a 0x115438d84b306ea 0x21c3da87d30dda 0x854006844d0046) (w 0x85401140878046 0x34441a87d48113 0x2dbc37d81150ece 0x15fc44f848301be)))))) (q (q (q (q (q (w 0x34600683cb0016 0x1c5405a813f0fa9 0x1e84068802508aa 0x21c0058023089a) (w 0x1244088a1281a3 0x2d43ea87890f9e 0x113c22a84530e2a 0x99c0688939004a)) (q (w 0x21c0058023089a 0x21e1e282548047 0x262011c0890045 0x2c1f7889f14ea) (w 0x5c3e240898ace 0x34600584fb0133 0x1f1c37c804f0195 0x120c2b38a8d0f9a))) (q (q (w 0x2d6006857f016a 0x159c05a8a8d0f59 0x180c48187ac816b 0x199406880b5033e) (w 0x604011844d06e6 0x4fe25187a4816b 0x18aa0b7c9230df1 0x3440fb418b8722)) (q (w 0x2a3401180b502de 0x27bc02340b58ace 0x226044870f0dea 0x21bc20480470e25) (w 0x2d4011844d0112 0x62417b87cc8113 0x86400587c5064a 0x15fc52981f70906)))) (q (q (q (w 0x8ca068c00d0f5a 0x240c2e5815d0e7e 0x5be27d802482bb 0x4fc52941c382ba) (w 0x70e0e180d0827f 0x3440e1819f1205 0x70e005884281a3 0x19bc13382db088d)) (q (w 0x7dc00584fb0e2a 0x113405a808901a2 0x13c0be40898046 0x2af4094848304ea) (w 0xdcc0dc86650bfa 0x6043eb8aed06b2 0x2243e587b507de 0x1f7c063856d0046))) (q (q (w 0x1ed400c87a7030a 0x13e04480230f96 0x2d617c84a10c95 0x2243808923009d) (w 0x3462a28802809f 0x6d422280df058d 0x2840a087df0906 0x8c3e584a5018a)) (q (w 0x6160448267009e 0x874111826f00a1 0x69c067817f13d2 0x6d40c282d30346) (w 0x127c56f844d009e 0x8c3e580c5013e 0x12c40b340518112 0x2a40e3805b15ea))))) (q (q (q (q (w 0x2440b480c30176 0x2b7c04f819100a2 0x129424f84a3036a 0x1f2c06280a10282) (w 0x146044804f0046 0x18aa02dc55710d9 0x149c41185b10b02 0x9a417c89970c96)) (q (w 0x1f7c1c480510dc6 0x1f5c24184a5018a 0x8c3e581810f26 0x28c404240518112) (w 0x6d40f784fb0fa6 0x7bc2858968813f 0x1fdc27d87d3010a 0x27c37182650c96))) (q (q (w 0x1f2c02781b500a2 0x31a04fc0230112 0xea448240a9810a 0x18f413188ad04f2) (w 0xbac40c88a1047a 0x64c1ae812905a6 0x140b680a9003a 0x1f5c35d8adf0f4e)) (q (w 0x1600681b50996 0x150c21a849d0315 0xf7a00ec5251472 0x1f4c0428a010142) (w 0x4a42148201003a 0x1fdc41186a11032 0x9a417c864b0ca2 0x1e4c3eb80050dc6)))) (q (q (q (w 0x14426583c10302 0x1f2c0da809f089a 0x16044804f0046 0x6d400287730fbd) (w 0x2243e5844d009e 0x83438040058046 0x12dc3da401d8e36 0x1c6c02380df01fa)) (q (w 0x8c04487cb000a 0x8e1e58290800b 0x50403f81db0245 0x1dea023c11313d2) (w 0x15da027c31300de 0x55c0a9812d00de 0x182432a83cb01aa 0x1e9c028c9370d26))) (q (q (w 0x143eb87930f96 0x38c1da857680df 0x1954304806f01e6 0x1f2c3d389370d26) (w 0x1be00287d70f26 0x25f425f8791010d 0x9ec03b8156810f 0x195430485e710aa)) (q (w 0x3dc04386930d16 0x1bc1ab80070f6a 0x1c043c987d7000a 0x1c376806f8f96) (w 0x1ed41c2808680ef 0x1e4c3eb800500ee 0x1be03787cb0e02 0xc2203bc00d0451))))))) (q (q (q (q (q (q (w 0x341c04087801a 0x27e00686808113 0x2e22054c00d10c9 0x3458040bb801a) (w 0x38e0068252819f 0xbfa079c00d070d 0x341be4113801a 0x1e600680788247)) (q (w 0x61a0a9c00d1131 0x3402e416d801a 0x3600680ec80bb 0x2af4076c56d018d) (w 0xfbc25b813f094e 0x5fe03784790f6a 0x10020c2c9230e01 0x17fc42a882301a2))) (q (q (w 0x6140bf40d18c02 0x96a00ec7a7003a 0x21e40a782f9039a 0x1fdc45686070c96) (w 0x97c099863d0c82 0x1c0407b82bb04ea 0x7403780190f6a 0x99c05a8700803b)) (q (w 0x1be0df801d803a 0x66451081ad0d55 0x16fc25f406f80de 0x2940bd8282816b) (w 0x2d400e87b507de 0xb6c00288350fbe 0x1f2c3d383cb0e36 0x3f403940a582ce)))) (q (q (q (w 0xb6c00380738f6a 0x53e255820e816b 0x29605280b50e35 0x1ed422081490235) (w 0xbd432688ad1706 0xb6c00e81670ada 0x1ca05ac71b014a 0x29405a82db0032)) (q (w 0x125403640198e36 0x59408381d280db 0x14fc01f407382d2 0x1d9c3da806d1426) (w 0x149400c801d000a 0x176a01fc7cb0fbe 0x2cc0588379003e 0x7ac09e81a90912))) (q (q (w 0x245c15382110976 0x194c3fb85f510b6 0x2cfc1e6864b0ca2 0x98200fc27504d2) (w 0xe2400f86e301e6 0x140a784cf0d56 0x15ac1ab87d70f26 0x279a00fc01d0032)) (q (w 0x6cc04e835d0172 0xbe459f82570dc6 0x5f43fb82d30c96 0x7c0948141054e) (w 0x7400c809704ea 0x1f2c0b3803f09f6 0x22ac00a401f8fa6 0x13a408389e902a6))))) (q (q (q (q (w 0x59c0da8097011a 0x5600e8019003e 0x2da401fcb3f0dc5 0x2843fb80c50c96) (w 0x540948141054e 0x7c0b3827508f2 0x5619d801d0032 0x7e0d98ab90dc5)) (q (w 0x14048875f0dc5 0x11c0b140a5803a 0x743ef801f014a 0x7e3e580150032) (w 0x15b426987e70061 0xbe43af82570dc6 0x5425f86930caa 0xf2c00f801d0032))) (q (q (w 0x7e00287a70f96 0x195400f8091007d 0xf2c00284bf0d26 0x7e3d387cb003a) (w 0x30c05c803507b9 0x6cc04e82f904ae 0x1d7c34986e30caa 0x5040e989e9097e)) (q (w 0xf2c00f81470292 0x1e9c00c801d000a 0x8d200fc6ed0f96 0xc62b683490946) (w 0x50403981dd1665 0x1aac1a780a1121e 0x134c0558031038a 0x6423c81b50ada)))) (q (q (q (w 0x3e00a801d001e 0x27a4406802d02d5 0x128c1a583f7010a 0x16a016c1b50872) (w 0x27a422385fd05a6 0x14740a0816501be 0x2ac01686ab0142 0x99c0da856d03de)) (q (w 0x134c00e801908f2 0x3c00f4019802a 0x72007c01f0032 0x6600a800f02ee) (w 0x54007834300dd 0x1ddc2d6400f8032 0x6bc0f984010086 0x195430488551046))) (q (q (w 0xc44349868b0d12 0xf2c3078673097e 0x248c3d6401581ee 0x7600587ea8033) (w 0xfbc45280df00a1 0x1e2432a87410e2a 0x2c3e789370d26 0x2c3ea80150f5e)) (q (w 0x56002800f09f2 0x1bec38183cb00d9 0x54002800f0016 0x540e5800e802b) (w 0x7e0058054802b 0x1bcc007800b0201 0x72c00a87a9002a 0x2a340af4015801e)))))) (q (q (q (q (q (w 0x3c00a85670016 0xb4437879e805b 0x34a00ac015001e 0xb6251813f08de) (w 0x5600a81f7001d 0xd604481491015 0x22ba01fc47102b9 0x2c01f87af002e)) (q (w 0x7400a401784ce 0xec40c14015801e 0x1b041418145013e 0xfbc4d9831f1272) (w 0x7449187ae803b 0x5400586fb0016 0xabc365403f801e 0x55c0928065035e))) (q (q (w 0x10e00080f701a2 0x1b2c1e680ff0425 0x10c37e8a3b00da 0x74292800101d6) (w 0x10e00a800f000a 0x1c0c00e89230f6d 0x3c00a803f0086 0x1be400e8018807f)) (q (w 0x660078015007e 0x6201fc0950b9d 0x2aa40078567151a 0x8ec0074019801e) (w 0x3cc21640198032 0x67421f80d68087 0x6e404e831d06ba 0x10c0a3814902b6)))) (q (q (q (w 0x7ea021c5670366 0xfd406b831b063a 0x24c48c80430ab6 0x10a4001809e8087) (w 0x4a444784830712 0x20643c387310976 0x1fdc411885b03c6 0x9941e6864b0ca6)) (q (w 0xb6c38a80430dc2 0x12416982d905aa 0x1f3c3ea80170f8a 0x159c0fb80010016) (w 0x15d42e281f709f6 0x3c00a80190ace 0x144c3e04003800a 0x3e3ef8003000b))) (q (q (w 0xc3e080670fa5 0x1f0409a8286802b 0x5e00387a70006 0x5400b8b2b0f69) (w 0x5638080030f82 0xc3e087351185 0x543e5800f0e02 0x5e01387b4802b)) (q (w 0x5600187c1002a 0x1f0400cc2270f4d 0x1f0400b80070006 0x26c38d40078006) (w 0x2c8a021c0030f82 0x171c26684d10726 0x6d4239821b001e 0x5400387cb0086))))) (q (q (q (q (w 0x1e00187c1002e 0x3e00584f90e29 0x2200ac4830a2d 0x10e0038003044e) (w 0x24021809b0e19 0x2c13580070006 0xc0044047800e 0x1c72024c09b000e)) (q (w 0x2c38a87191552 0x9c040870e80a3 0x14437280030e22 0xc3888047000e) (w 0xb6c12140478092 0xad43dc871301de 0x1bda023c003008e 0x3ec386405181b6))) (q (q (w 0x9c29b85cb001e 0x1c00185a10e22 0x912007c049008e 0x77a023c57b0aa2) (w 0x174c2ec4049832e 0x18243fa848b07da 0x12f434986890caa 0x1561e5848d066a)) (q (w 0x1f5202dc7351089 0x2c554813b0fb2 0x11e0cf804680cb 0x2c3e280650df6) (w 0x19438c815480cb 0x33c0e0802e80cf 0x211416980ca80db 0x11fc02187a900df)))) (q (q (q (w 0x1c004800f00ce 0x16c3e640438006 0x3c23f80670086 0x10e00180070012) (w 0x2aa438c80270181 0xf44069405b88fe 0x16c30d87cc80cf 0x1c00180091552)) (q (w 0xc00480650086 0x17aa021c007001e 0x149413a82a711ee 0x11c30d870280b7) (w 0x3c00480651552 0x10e0018043000e 0x211403c82d30029 0x1f3c3c480550faa))) (q (q (w 0x1243d040158016 0x13ec23f800b002a 0x1c0018009001e 0x14043e240158086) (w 0x1243cf40478016 0x54003847f008e 0x1f5200ac043001e 0x45425785c515c2)) (q (w 0x99c0c080070016 0x3c23f8003056a 0x10c003800909f6 0x1ba00ac003002a) (w 0x16d438c8585064e 0xc00380090016 0x2401380150f5a 0x1612021c003000e))))))))) (q (q (q (q (q (q (q (w 0x2c2da805b0c66 0x1c0cf80030012 0xc00484610286 0x1eb40218215000e) (w 0x9c00580150b6a 0x5600180070012 0xf7c26b807b00d9 0x152c2688b730392)) (q (w 0x7542a685511062 0x1d3405d85750336 0xd642e5847901f6 0x79a021c73b094e) (w 0x5402188b5029a 0x1612023c007001e 0x12cc04c8aa90c36 0x11c00a800f0016))) (q (q (w 0x11e00180070012 0x1cec021811703cd 0x172c0d24043916a 0x11c021846109f6) (w 0xc00a84b30132 0xe00780070016 0x13431140078a06 0x565568002801f)) (q (w 0x2ac46b80c901a5 0x3643dd404389a6 0x3643e640478faa 0x3643ed40498f72) (w 0x1c417940558f7a 0x26438a405b85b2 0x3e007891680cb 0x19a036c1610f3d)))) (q (q (q (w 0x1414001406787ae 0x1c60c687bc80df 0x1ea203cc0bf0f39 0x1eda03dc79d01b2) (w 0x10e420640898036 0x444f5808f07ee 0x1bcc00180d911f2 0x21f400a86f7000e)) (q (w 0x245a008c0150006 0x148c0f085fb11ee 0x1c37983750ed6 0x36438180110df2) (w 0x21f400a80030dee 0x29a003c0150006 0x540038011804e 0xfdc0dd40078006))) (q (q (w 0x562b6840d0472 0x1e0018505000d 0x564042849f0059 0x14ec4ec800e805b) (w 0x111c3fb882304ba 0x3f416d86310d86 0xf3c1b640859706 0x131c0314091919a)) (q (w 0x41c0dc8347051a 0x784094808d09d2 0xc2b789171032 0x28a031c007012e) (w 0xa1401783db00b2 0xb440e68257021e 0x39404b890505e6 0x1c04084d30216))))) (q (q (q (q (w 0x41c0b881a080b3 0x24ac26b802e811b 0x7640ed828d14da 0x1641698b65011a) (w 0x18f43fb88ad0c96 0x11e404880d300c6 0x3940428711036a 0x25c00d87ab0b0a)) (q (w 0x1ef40ba879d0102 0x16600380030a06 0x48c0b181dd00e5 0x34c1a78425121e) (w 0xcc42658031038a 0x218c0da80ab0086 0x21dc2b684d3010a 0xb43cd87a301b2))) (q (q (w 0x140c00381770f3e 0x192016c0590006 0x1ebc02387cf010a 0xc00381030102) (w 0xe3c001402d805a 0x13841778031805a 0x190c11f40438006 0x1542b886b70caa)) (q (w 0x10e00184e10086 0x53414480290515 0x26e42f04029800e 0x3c12385b30906) (w 0x1340d7802905aa 0x208c3a0805b054a 0x4a432a86430bce 0x15c453286b70d5a)))) (q (q (q (w 0x9d41fe84e10062 0x3e02185ab0006 0x403882030b09 0x3c27080310036) (w 0x5dc0d8400f8006 0x13840188007001e 0xc02980078006 0x15c441981ae801f)) (q (w 0xa600180010406 0x106401484f70059 0x1f52014c003001e 0x364003802909ee) (w 0x267a001c003001e 0xa003c4c50b6e 0x10bc01a400380de 0x47408f81e5053a))) (q (q (w 0x3e001828f07de 0x110c1a486790371 0x2044c140298ada 0xeb41418029001e) (w 0xb600183ef051e 0xd84159856700ad 0x20409740318006 0xa3c01487d3001e)) (q (w 0xc41f783ad0506 0x73a007c02d0006 0xff401580790a12 0xa6001800f0102) (w 0xc0f2857b0f4d 0xc60018294805b 0x1f4c29181d70ffd 0xf2c24684f91096)))))) (q (q (q (q (q (w 0xcbc05487d2806b 0xab4347833303c2 0xd43ef8143091e 0xb8413e82730796) (w 0xb8a01ac003010e 0xc401a87cb08e2 0xa8c2178321005a 0x47c0f2852f053e)) (q (w 0xb60018081023a 0xc606d80810031 0xf429782990545 0xc415982050c66) (w 0x36c08e83fd0a26 0x20b43e940318006 0x1e9c28987df0a02 0xc40ba873b000e))) (q (q (w 0x36c040811d005a 0x1e00780290006 0x3e03b8003031d 0x4c1a2808306d5) (w 0x106c009c003063e 0xa6003802b0dee 0x9fc010859714cd 0xac036807a8043)) (q (w 0x15b4081402d8026 0x11c4088813f02da 0x4c01684b3096e 0x82014c0290006) (w 0x140c01440218006 0x47c27b80e68053 0x140c001802b0052 0xdc2bd40298a0a)))) (q (q (q (w 0xb62b3802b8006 0x8c01480070e02 0xa4009802d0f4e 0xa400981668047) (w 0x7f43ca4031805a 0x7d44ab802100ee 0xc42698a4702b2 0xa401187df0ad6)) (q (w 0xc016811f07de 0xc9407682488043 0x2bb457581110f2a 0x1e9c01087cb096e) (w 0xfbc0148013005a 0xe437640138006 0x8600180130052 0x84005801d0fd5))) (q (q (w 0xa400280138026 0x1f0401c8018800b 0x6600180290026 0x21c5918237018d) (w 0x1f2c23888c3021a 0x1e9c00287df0032 0x1600180290072 0x1bca00cc5630055)) (q (w 0xdc27c857b015a 0xc00586fb023e 0x22d414b874c803b 0x72010c0030e76) (w 0x1e0028007003e 0x47c18f8a430af5 0x1e7a00ec003006e 0x7e00587a10e32))))) (q (q (q (q (w 0xf2c25e82fd0d11 0x7400f815f091a 0x4c00480070016 0x1b8200fc0050042) (w 0x1b04033813b00be 0x13ec3d0831f0226 0x210c001800b091a 0x57a011c0210016)) (q (w 0x2c00f802300ea 0x840098009000e 0x741784007800a 0x4e27d8003006e) (w 0x763ea860d109d 0x1c27c800b0026 0x2c003801d000a 0x73c37b4005800a))) (q (q (w 0x22c0fc40078006 0x80c38140138372 0x7638086fd0036 0xc000800503ca) (w 0x8605b8684803f 0x754043812b00ed 0x1fc05e81730462 0x75c04340238006)) (q (w 0x4c04581d102e6 0xc09c80230372 0x7c014c11f0047 0xae00184b30b9a) (w 0x22c41b688ab0041 0x4c05e817300c2 0x4e40bb80970a66 0x8a010c003023e)))) (q (q (q (w 0x134c523803b01d2 0xac00d87a7018e 0x47c25980050042 0x740018007003e) (w 0x141400ec001000a 0xd0c51080ae803f 0x863e98199035a 0xae2d581bf0675)) (q (w 0x1f7c010c4fb0041 0x1f04380801d0056 0x7400f86ed003e 0x7e0ea8172803b) (w 0x141400181e50051 0x1400d84b30b9a 0x1400b801d0022 0x5843db4011803a))) (q (q (w 0xa4a00bc0050036 0x14940f6401d8fb6 0x276416084870c4a 0x8b422982df0f66) (w 0x2c6406640298006 0xa450d84bf0922 0xbd407880f9026e 0x6bc17c88b9008a)) (q (w 0x1adc30486430caa 0x1ab441186af10aa 0x742b886b510b6 0x15c435b86550036) (w 0x42828005002e 0x13cc01740178022 0x27cc12b826903c2 0x38200ec1330d66))))))) (q (q (q (q (q (q (w 0x6e442d80410482 0x9fc4de84690c82 0x3d415082730aba 0x114c166801d01be) (w 0x1f5c00287b5089e 0x72014c003023e 0xba015c003023e 0x6e403b81c103aa)) (q (w 0x11a4085808f0dc6 0xa842ae827f0ebe 0xc08f82cb059a 0x44014802b01be) (w 0x72014c0170002 0x53408f802915a2 0x5c00287b50022 0x8843e9401d8006))) (q (q (w 0x1f0409984fb118e 0x143da802704ce 0x7600b8011003a 0x1c8a014c6070241) (w 0x6ac120804b0be6 0x17fc30486130d26 0xae099815113e6 0xa842af827f13d9)) (q (w 0x14740c4802b01be 0x12cc0a6844d103a 0xbe412e8133163e 0x15ac3eb8001037a) (w 0x1e9c1e582910fbe 0x9c3e08011003a 0xc00b80050f6a 0x24dc31f868c8057)))) (q (q (q (w 0x97416f82c30056 0x6f417a82f904c6 0x143da80010266 0x47c00e87a70fae) (w 0x5c16681810022 0x19542ac402b8006 0x1ac09686930bb2 0x13c49f80d5126e)) (q (w 0xac38d8ad108aa 0x1ed4008814d0002 0x1e9c1e587d7000a 0x1bb2008c017003a) (w 0x4600b8011003a 0xfe200bc1270545 0x153c27d811f1616 0x94001820505d2))) (q (q (w 0x238437a856f000a 0x760088003000a 0x2c27782ab0df5 0x5a012c0030ace) (w 0x14200bc003000a 0x15bc00e8027004a 0x140b7401d8022 0x246401b856f004b)) (q (w 0xaa448c402b8006 0x194c49d40318006 0xac018820b0052 0xc2b78919006e) (w 0x1c6431987b68053 0x7401480050f56 0xc00880370002 0xc64c080088057))))) (q (q (q (q (w 0xc431980050b09 0x7401480370056 0xae00180010022 0xaa004c0270011) (w 0x1401485b509f6 0x74008800b0002 0x7600182a08023 0x9f2014c0030231)) (q (w 0xc043402b8006 0xd600182de8063 0x10da01cc0030681 0xc277403d8006) (w 0x10e00181f08083 0x47a01bc003006d 0xc0f240458006 0x12e0018138808f))) (q (q (w 0x4a001c0030329 0x114023804b01ba 0xc403f801e809b 0x11c02580170026) (w 0x13fc3e54013808a 0x166c00b401f8082 0x1140238a470046 0xc641387b8802f)) (q (w 0x8a020c4f50ae1 0x11402381f70b9a 0x7c12740238b56 0x8c28380110f3e) (w 0x7e00886f90b56 0x7c2b881b70d6d 0xb43e5401f8022 0x1f2a011c011003e)))) (q (q (q (w 0x8c008801f0386 0x4400287ad0062 0x8e00a8016803f 0x40c00f804d10f9) (w 0x5400b841a8063 0x5e00f85ab0062 0x1c04009804d00d1 0x21bc380802310de)) (q (w 0x4e00f85ab002e 0x2b4420240178212 0x4c401a8459061e 0x1b8c1318225007e) (w 0x21543258b3f05f2 0x1f40f4863d0fee 0x1604241849d137a 0x27644018a390a8e))) (q (q (w 0x4cc08287d7029a 0x13cc0bc40238a4a 0x190c59f82f912ba 0x1f4c01186cb0caa) (w 0x400280170f6a 0x4c00f802d008a 0x8c00b81668047 0xac00e4017805a)) (q (w 0x1e8c020401d80ee 0x5400985030002 0x4e00b801f0b56 0xd240eb800f015d) (w 0x15b427084eb09da 0xe40eb801c801f 0x2d7c126802e803b 0x4c085800f003a)))))) (q (q (q (q (w 0xcb4019803b0ada 0x1402284db073a 0x10c00f85ab002a 0x1414007c01709a6) (w 0x13ec43787d28027 0x5e009801f001e 0x5400580130dd9 0x3c00f85ab002e)) (q (w 0x4e00284c2801f 0x9c3de8041000d 0x600780010026 0x143da80371169) (w 0x2600486f08027 0x7c00280010026 0x4e2828001801e 0x1400080090049))) (q (q (w 0x1ed2000c00f0026 0x5402640098112 0x1400d807b0e06 0x1243e5400f800e) (w 0x1c0402e804c8027 0x1c00787a70fbe 0xa4a003c0110026 0x15c435b865500aa)) (q (w 0x5340a5400f8002 0x1e9c00087df00ba 0x1c0088013001e 0x6c3e140078002) (w 0x14003800f8f82 0x400480270002 0x502003c503000a 0x171c006803d0052)))) (q (q (q (w 0x1143808047094a 0x1f7c3e080110026 0x1f7a006c001000e 0x1c00080130006) (w 0x11344d640038022 0x2b443ef85c701c6 0x53400280010012 0x15ac252800d0006)) (q (w 0x4c00387c10fbe 0x2401380010022 0x22001c001000a 0x23042c24007804e) (w 0x4400c87cc8013 0x22006c0010006 0xc01b800d005a 0x1414001c001000a))) (q (q (w 0x1f7c01087a68013 0x141c00180010012 0x14000800f0006 0x160028001000e) (w 0x1400580111085 0x430f40078006 0x172400180050016 0x5000e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u52 Z996 52),(R (R Z2140 u44 44) u58 58),Z3433⟩,⟨Z176,(R u121 Z1280 121),(R u126 Z2375 126),Z3742⟩,⟨Z481,(R u37 (R u1 Z1672 1) 37),(R u52 Z2657 52),Z3937⟩,⟨Z671,(R u101 Z1894 101),(R u57 Z3117 57),Z4083⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1065 85),(R (R Z2195 u44 44) u59 59),Z3496⟩,⟨Z291,(R Z1339 u122 122),Z2411,Z3829⟩,⟨Z503,Z1753,(R u126 Z2799 126),Z3982⟩,⟨Z720,(R u101 Z1939 101),(R u126 (R Z3205 u122 122) 126),Z4107⟩⟩,⟨⟨Z88,(R u21 Z1132 21),(R u101 Z2313 101),Z3578⟩,⟨Z404,(R u21 Z1452 21),Z2465,Z3880⟩,⟨(R u27 (R u15 Z529 15) 27),Z1798,(R u56 (R u52 Z2878 52) 56),Z4007⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,Z3261,Z4130⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1196 32),(R Z2355 u62 62),Z3651⟩,⟨Z460,Z1532,Z2594,Z3911⟩,⟨Z605,Z1848,(R (R u121 Z2945 121) u122 122),Z4031⟩,⟨Z936,(R Z2061 u120 120),Z3333,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1023,Z2148,Z3439⟩,⟨Z180,(R (R Z1310 u28 28) u58 58),(R u15 Z2386 15),Z3758⟩,⟨Z488,(R u101 (R u65 Z1698 65) 101),(R u52 Z2667 52),Z3944⟩,⟨Z688,Z1905,(R u126 (R u121 Z3137 121) 126),Z4089⟩⟩,⟨⟨(R u1 Z43 1),(R u85 (R Z1075 u69 69) 85),(R Z2218 u108 108),Z3521⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2420,Z3835⟩,⟨Z512,(R u114 Z1757 114),(R u56 Z2815 56),Z3991⟩,⟨(R u15 Z742 15),(R u37 Z1961 37),(R u126 (R Z3210 u122 122) 126),Z4113⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1156 85),(R u101 Z2322 101),Z3613⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),(R Z2482 u108 108),Z3885⟩,⟨Z547,Z1808,(R u57 Z2928 57),Z4015⟩,⟨(R u85 (R u65 Z873 65) 85),(R u56 Z2025 56),Z3296,Z4136⟩⟩,⟨⟨Z149,(R u56 (R u32 Z1202 32) 56),(R u126 Z2361 126),Z3666⟩,⟨Z466,(R u126 Z1545 126),Z2636,Z3921⟩,⟨(R Z616 u108 108),(R Z1867 u116 116),(R u121 Z3036 121),Z4038⟩,⟨(R u27 Z954 27),(R u57 Z2074 57),Z3341,(R u27 Z954 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1039 u116 116),(R (R Z2166 u108 108) u122 122),Z3458⟩,⟨Z184,Z1316,Z2390,Z3763⟩,⟨Z495,Z1723,(R u37 (R u21 Z2720 21) 37),Z3951⟩,⟨(R Z693 u16 16),(R u37 Z1913 37),(R u121 Z3150 121),Z4093⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1103 85),Z2222,Z3563⟩,⟨(R Z377 u16 16),Z1435,(R Z2433 u79 79),Z3860⟩,⟨(R u15 Z517 15),Z1770,Z2850,Z3995⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u101 Z1986 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4118⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1168 85),Z2333,Z3617⟩,⟨(R u65 Z440 65),(R u85 Z1493 85),(R Z2487 u108 108),Z3899⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1813,(R u121 Z2937 121),Z4021⟩,⟨Z920,Z2044,Z3318,Z4149⟩⟩,⟨⟨Z158,(R (R Z1232 u96 96) u120 120),(R u126 Z2367 126),Z3708⟩,⟨Z472,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z2644 u116 116),Z3927⟩,⟨Z651,(R u37 Z1874 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4043⟩,⟨Z969,(R u121 Z2096 121),Z3388,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1060 85),Z2170,Z3467⟩,⟨Z191,Z1328,(R u15 Z2400 15),Z3795⟩,⟨Z499,Z1749,(R u101 (R u85 Z2746 85) 101),Z3956⟩,⟨Z700,(R u101 Z1935 101),(R u126 Z3198 126),Z4102⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),(R u37 Z2287 37),Z3570⟩,⟨Z400,(R (R Z1442 u91 91) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3866⟩,⟨Z521,Z1785,(R Z2856 u120 120),Z3999⟩,⟨Z821,(R u101 Z1996 101),Z3245,Z4124⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1187 32),Z2347,Z3632⟩,⟨(R u65 Z449 65),(R u32 Z1511 32),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3905⟩,⟨Z592,Z1822,(R u121 Z2941 121),Z4025⟩,⟨(R u114 Z925 114),Z2052,Z3325,Z4157⟩⟩,⟨⟨Z172,(R u57 (R u27 Z1248 27) 57),(R u126 Z2371 126),Z3719⟩,⟨Z476,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u56 (R u52 Z2653 52) 56),Z3931⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 (R Z1888 u5 5) 37),(R (R Z3101 u108 108) u122 122),Z4079⟩,⟨(R Z988 u91 91),(R u121 Z2109 121),Z3412,(R Z988 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1001,(R (R Z2141 u44 44) u58 58),Z3434⟩,⟨Z177,(R Z1282 u91 91),Z2382,Z3746⟩,⟨Z483,(R u37 (R u1 Z1677 1) 37),(R u56 (R u52 Z2664 52) 56),Z3939⟩,⟨Z677,(R u101 Z1895 101),(R u57 Z3118 57),Z4084⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1066 85),(R Z2196 u59 59),Z3500⟩,⟨(R Z298 u69 69),(R Z1340 u122 122),Z2413,Z3830⟩,⟨Z504,(R u114 Z1754 114),Z2806,Z3983⟩,⟨Z721,Z1957,(R u126 (R Z3206 u122 122) 126),Z4108⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),(R u101 Z2316 101),Z3579⟩,⟨Z405,(R u21 Z1455 21),Z2470,Z3881⟩,⟨(R u27 (R u15 Z531 15) 27),Z1799,(R (R u56 Z2883 56) u64 64),Z4008⟩,⟨(R u21 (R u1 Z849 1) 21),Z2016,Z3262,Z4132⟩⟩,⟨⟨Z139,(R u56 (R u32 Z1197 32) 56),Z2356,Z3656⟩,⟨Z462,(R u126 Z1533 126),(R u52 Z2601 52),Z3915⟩,⟨(R Z613 u108 108),Z1851,(R u121 Z3026 121),Z4033⟩,⟨(R u27 Z941 27),Z2064,Z3335,(R u27 Z941 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1029,Z2152,Z3447⟩,⟨Z181,(R (R Z1311 u28 28) u58 58),Z2387,Z3759⟩,⟨Z489,(R u101 (R u65 Z1703 65) 101),(R u52 (R Z2671 u50 50) 52),Z3947⟩,⟨Z689,(R u37 Z1906 37),(R u126 (R u121 Z3138 121) 126),Z4090⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1077 21),(R Z2219 u108 108),Z3522⟩,⟨Z359,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2425,Z3854⟩,⟨(R u15 Z513 15),(R u114 Z1758 114),Z2824,Z3992⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u37 Z1962 37),Z3211,Z4114⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1158 85),Z2325,Z3614⟩,⟨(R u1 Z417 1),(R u85 Z1481 85),(R Z2483 u108 108),Z3886⟩,⟨(R (R Z559 u79 79) u91 91),Z1809,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4016⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2028 56),(R u126 Z3302 126),Z4138⟩⟩,⟨⟨Z150,Z1214,Z2362,Z3668⟩,⟨Z469,(R u126 Z1546 126),(R Z2641 u116 116),Z3922⟩,⟨(R Z617 u108 108),(R (R Z1868 u108 108) u116 116),(R u121 Z3037 121),Z4039⟩,⟨(R u27 Z956 27),(R u57 Z2076 57),Z3351,(R u27 Z956 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1040 u116 116),(R (R Z2167 u108 108) u122 122),Z3460⟩,⟨Z185,Z1317,(R u15 Z2391 15),Z3764⟩,⟨Z496,Z1727,(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨(R Z694 u16 16),(R u101 Z1932 101),(R u126 Z3186 126),Z4097⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1106 85),Z2276,Z3564⟩,⟨(R Z378 u16 16),Z1436,Z2435,Z3861⟩,⟨(R u27 (R u15 Z518 15) 27),Z1773,Z2851,Z3996⟩,⟨Z814,(R u101 Z1987 101),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4119⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),Z2340,Z3618⟩,⟨(R u65 Z443 65),Z1500,(R u121 (R u114 Z2516 114) 121),Z3900⟩,⟨(R (R Z589 u28 28) u44 44),Z1814,(R u121 Z2938 121),Z4022⟩,⟨(R u114 Z922 114),Z2046,Z3321,Z4151⟩⟩,⟨⟨Z159,Z1235,Z2368,Z3713⟩,⟨Z473,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2645 u116 116),Z3928⟩,⟨Z654,(R u37 Z1875 37),Z3085,Z4045⟩,⟨Z972,(R u121 Z2100 121),Z3390,Z972⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1061 85),(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨(R Z270 u5 5),(R Z1336 u122 122),(R u15 Z2401 15),Z3823⟩,⟨Z500,(R u114 Z1750 114),Z2753,Z3958⟩,⟨Z709,(R u101 Z1936 101),(R u126 Z3199 126),Z4103⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1111 85),(R u101 Z2304 101),Z3572⟩,⟨Z401,(R (R Z1443 u91 91) u96 96),(R (R Z2459 u16 16) u64 64),Z3868⟩,⟨(R u27 Z522 27),Z1788,(R u56 (R u52 Z2866 52) 56),Z4000⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1997 101),Z3258,Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1190 32),(R Z2352 u62 62),Z3637⟩,⟨(R u65 Z450 65),(R u32 Z1512 32),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3906⟩,⟨Z594,Z1831,(R u121 Z2942 121),Z4027⟩,⟨(R u114 Z927 114),Z2055,Z3327,Z4160⟩⟩,⟨⟨Z173,(R u57 (R u27 Z1251 27) 57),(R u126 Z2372 126),Z3721⟩,⟨Z477,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 (R u52 Z2654 52) 56),Z3933⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1889 101),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4080⟩,⟨Z989,Z2112,Z3417,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1017,(R Z2142 u58 58),Z3436⟩,⟨Z178,Z1288,Z2383,Z3747⟩,⟨Z484,(R u37 (R u1 Z1678 1) 37),(R u56 (R u52 Z2665 52) 56),Z3941⟩,⟨Z678,(R u101 Z1898 101),(R Z3129 u62 62),Z4085⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1068 85),Z2214,Z3501⟩,⟨Z300,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2414,Z3832⟩,⟨Z505,(R u114 Z1755 114),(R u56 Z2811 56),Z3984⟩,⟨Z722,Z1958,(R u126 (R Z3207 u122 122) 126),Z4109⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1141 21),(R u101 Z2317 101),Z3591⟩,⟨Z406,(R u21 Z1456 21),Z2471,Z3882⟩,⟨(R u27 Z532 27),Z1800,(R u57 Z2924 57),Z4011⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2019 56),(R u126 Z3291 126),Z4134⟩⟩,⟨⟨Z141,(R u32 Z1199 32),(R u126 Z2358 126),Z3661⟩,⟨Z463,(R u126 Z1536 126),(R u52 Z2604 52),Z3918⟩,⟨(R Z614 u108 108),(R (R Z1865 u108 108) u116 116),(R u121 Z3027 121),Z4036⟩,⟨(R u27 Z944 27),(R u57 Z2067 57),Z3337,(R u27 Z944 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1037 u116 116),Z2161,Z3449⟩,⟨Z182,(R (R Z1312 u28 28) u58 58),Z2388,Z3760⟩,⟨Z491,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3949⟩,⟨Z690,(R u37 Z1907 37),(R u121 Z3143 121),Z4091⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1078 21),(R Z2220 u108 108),Z3524⟩,⟨Z363,(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2431 u79 79),Z3858⟩,⟨(R u27 Z515 27),Z1760,Z2832,Z3993⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u37 Z1969 37),(R (R Z3232 u59 59) u64 64),Z4115⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),Z2329,Z3615⟩,⟨(R u65 Z434 65),(R u85 Z1484 85),(R Z2484 u108 108),Z3895⟩,⟨Z565,Z1810,(R u121 Z2935 121),Z4017⟩,⟨Z883,(R u56 Z2031 56),(R (R Z3315 u96 96) u120 120),Z4140⟩⟩,⟨⟨Z155,Z1220,(R u126 Z2365 126),Z3670⟩,⟨Z470,(R Z1547 u96 96),(R Z2642 u116 116),Z3923⟩,⟨Z618,(R (R Z1869 u108 108) u116 116),(R u121 Z3039 121),Z4040⟩,⟨Z959,(R u57 Z2080 57),Z3378,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1041 u116 116),(R Z2168 u122 122),Z3463⟩,⟨Z186,Z1325,(R u15 Z2392 15),Z3789⟩,⟨Z497,Z1730,(R u101 (R u85 Z2742 85) 101),Z3954⟩,⟨Z698,(R u101 Z1933 101),(R u126 Z3187 126),Z4098⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),(R u37 Z2278 37),Z3566⟩,⟨(R Z379 u16 16),Z1440,Z2437,Z3863⟩,⟨(R u15 Z519 15),Z1774,(R Z2853 u120 120),Z3997⟩,⟨Z816,(R u101 Z1988 101),Z3239,Z4121⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),Z2342,Z3619⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),(R u114 Z2577 114),Z3901⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1817,(R u121 Z2939 121),Z4023⟩,⟨Z923,Z2048,Z3322,Z4153⟩⟩,⟨⟨Z161,(R u57 (R u27 Z1239 27) 57),(R u126 Z2369 126),Z3715⟩,⟨Z474,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2646,Z3929⟩,⟨Z663,(R u37 Z1878 37),(R (R (R Z3099 u108 108) u116 116) u122 122),Z4047⟩,⟨Z981,(R u121 Z2102 121),Z3395,Z981⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1062 85),(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨Z284,(R Z1337 u122 122),(R u15 Z2402 15),Z3824⟩,⟨Z501,Z1751,(R u126 (R u114 Z2796 114) 126),Z3960⟩,⟨Z718,(R u101 Z1937 101),(R u126 Z3200 126),Z4104⟩⟩,⟨⟨(R u65 Z71 65),Z1129,(R u101 Z2310 101),Z3574⟩,⟨Z402,(R (R Z1445 u91 91) u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3870⟩,⟨(R u27 (R u15 Z524 15) 27),Z1796,(R u56 Z2869 56),Z4003⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),Z3259,Z4127⟩⟩,⟨⟨(R u65 Z128 65),(R u56 (R u32 Z1191 32) 56),(R Z2353 u62 62),Z3644⟩,⟨Z455,(R u32 Z1514 32),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3907⟩,⟨Z597,(R Z1840 u44 44),(R u121 Z2943 121),Z4028⟩,⟨(R u114 Z929 114),(R Z2058 u120 120),Z3328,Z4161⟩⟩,⟨⟨Z174,(R u121 Z1268 121),Z2373,Z3722⟩,⟨Z478,Z1659,(R u52 Z2655 52),Z3934⟩,⟨(R Z669 u69 69),(R u101 Z1890 101),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4081⟩,⟨Z992,Z2117,Z3418,Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1020,(R (R Z2143 u44 44) u58 58),Z3437⟩,⟨Z179,(R Z1309 u28 28),Z2385,Z3756⟩,⟨Z486,(R u101 (R u65 Z1692 65) 101),(R u56 (R u52 Z2666 52) 56),Z3943⟩,⟨Z681,(R u101 (R Z1904 u69 69) 101),(R u126 (R u121 Z3132 121) 126),Z4086⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1073 85),(R Z2217 u108 108),Z3519⟩,⟨(R Z323 u5 5),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2416,Z3833⟩,⟨Z506,Z1756,(R u56 Z2814 56),Z3989⟩,⟨Z723,(R u37 Z1960 37),(R u126 (R Z3209 u122 122) 126),Z4111⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),(R u101 Z2320 101),Z3602⟩,⟨(R u1 Z408 1),(R Z1470 u31 31),Z2475,Z3883⟩,⟨Z542,Z1801,(R u57 Z2925 57),Z4012⟩,⟨(R u85 (R u65 Z868 65) 85),Z2022,(R u126 Z3293 126),Z4135⟩⟩,⟨⟨Z146,(R u56 (R u32 Z1200 32) 56),Z2359,Z3665⟩,⟨Z465,(R u126 Z1544 126),(R Z2620 u59 59),Z3920⟩,⟨(R Z615 u108 108),(R Z1866 u108 108),(R u121 Z3028 121),Z4037⟩,⟨(R u27 Z945 27),(R u57 Z2070 57),Z3339,(R u27 Z945 27)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1038 u116 116),(R (R Z2164 u108 108) u122 122),Z3454⟩,⟨Z183,(R (R Z1314 u28 28) u58 58),(R u15 Z2389 15),Z3762⟩,⟨Z492,Z1712,(R u37 (R u21 Z2719 21) 37),Z3950⟩,⟨Z691,(R u37 Z1910 37),(R u121 Z3144 121),Z4092⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1083 21),(R Z2221 u108 108),Z3525⟩,⟨Z372,Z1434,(R Z2432 u79 79),Z3859⟩,⟨Z516,Z1765,Z2849,Z3994⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u101 Z1985 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4117⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2330,Z3616⟩,⟨(R u65 Z437 65),(R u85 Z1490 85),(R Z2486 u108 108),Z3898⟩,⟨(R (R Z586 u16 16) u28 28),Z1811,(R u121 Z2936 121),Z4020⟩,⟨(R Z906 u50 50),Z2042,Z3317,Z4148⟩⟩,⟨⟨Z156,(R (R Z1230 u96 96) u120 120),Z2366,Z3707⟩,⟨Z471,(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2643 u116 116),Z3926⟩,⟨(R Z643 u5 5),(R (R Z1870 u108 108) u116 116),Z3052,Z4041⟩,⟨Z968,(R u121 Z2093 121),Z3384,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 (R Z1059 u5 5) 21),(R (R Z2169 u108 108) u122 122),Z3465⟩,⟨Z187,Z1326,(R u15 Z2395 15),Z3792⟩,⟨Z498,(R Z1735 u50 50),(R u101 (R u85 Z2745 85) 101),Z3955⟩,⟨Z699,(R u101 Z1934 101),(R u126 Z3193 126),Z4101⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),(R u37 Z2285 37),Z3569⟩,⟨Z399,(R (R Z1441 u91 91) u96 96),(R (R Z2456 u44 44) u64 64),Z3864⟩,⟨(R u27 Z520 27),Z1782,(R Z2855 u120 120),Z3998⟩,⟨Z818,(R u101 Z1995 101),Z3242,Z4123⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2344,Z3620⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),(R u114 Z2586 114),Z3904⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1818,(R u121 Z2940 121),Z4024⟩,⟨(R u114 Z924 114),Z2050,Z3323,Z4156⟩⟩,⟨⟨Z164,(R u57 Z1242 57),Z2370,Z3716⟩,⟨Z475,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u56 (R u52 Z2652 52) 56),Z3930⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1882 37),(R (R Z3100 u116 116) u122 122),Z4049⟩,⟨(R Z983 u91 91),(R u121 Z2106 121),Z3399,(R Z983 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1064 85),(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨Z288,(R Z1338 u122 122),Z2409,Z3826⟩,⟨Z502,(R u114 Z1752 114),(R u126 (R u114 Z2797 114) 126),Z3981⟩,⟨Z719,(R u101 Z1938 101),(R u126 Z3204 126),Z4105⟩⟩,⟨⟨Z87,(R u21 Z1130 21),(R u101 Z2311 101),Z3575⟩,⟨Z403,Z1447,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3875⟩,⟨(R u27 Z528 27),Z1797,(R u56 Z2875 56),Z4004⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),Z3260,Z4128⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1193 32),(R Z2354 u62 62),Z3645⟩,⟨Z459,(R Z1525 u62 62),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3908⟩,⟨Z599,Z1845,(R u121 Z2944 121),Z4029⟩,⟨Z930,(R Z2060 u120 120),Z3331,Z4166⟩⟩,⟨⟨Z175,(R u121 Z1271 121),(R u126 Z2374 126),Z3724⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),(R u52 Z2656 52),Z3935⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1891 101),Z3105,Z4082⟩,⟨(R u52 Z993 52),(R (R Z2138 u44 44) u58 58),Z3432,(R u52 Z993 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
