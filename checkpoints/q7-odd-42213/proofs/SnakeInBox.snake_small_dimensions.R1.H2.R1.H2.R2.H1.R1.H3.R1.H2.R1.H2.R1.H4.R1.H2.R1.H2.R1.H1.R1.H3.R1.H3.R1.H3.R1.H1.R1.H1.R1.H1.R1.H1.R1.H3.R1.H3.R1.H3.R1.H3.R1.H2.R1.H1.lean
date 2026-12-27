import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2686300 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988905898004) (lf 194620404039779) (lf 117660629778496)) (node (lf 14161191059) (lf 12819325111) (lf 8523735119) (lf 14161191059)) (node (lf 855771900466610318) (lf 7315529805) (lf 69827176546398) (lf 855771900466610318)) (node (lf 12483674284) (lf 999917878962077846) (lf 3211569) (lf 12483674284))) (node (node (lf 13221568645) (lf 104465887019174) (lf 9003074085041038983332) (lf 139653278580836)) (node (lf 83572884127876) (lf 141300197744817) (lf 60480119504944) (lf 83572884127876)) (node (lf 15100813457) (lf 14966989007) (lf 141303956119745) (lf 15100813457)) (node (lf 4228259887) (lf 1810525) (lf 3244383) (lf 4228259887))) (node (node (lf 13355901063) (lf 1548349) (lf 1044962122311188646) (lf 13355901063)) (node (lf 12282175639) (lf 1630279) (lf 1859763) (lf 12282175639)) (node (lf 125906229502117) (lf 6510223377) (lf 3178773) (lf 125906229502117)) (node (lf 1450033) (lf 69825498701903) (lf 1245208) (lf 1450033))) (node (node (lf 94567664820356) (lf 35738356211759) (lf 16712016103) (lf 94567664820356)) (node (lf 18143619751945) (lf 5436399625) (lf 1007675) (lf 18143619751945)) (node (lf 127005875298439) (lf 5503483924) (lf 3195173) (lf 127005875298439)) (node (lf 3691405331) (lf 9371954918371161194702) (lf 1884262) (lf 3691405331)))) (node (node (node (lf 1106053) (lf 1098981675319574676) (lf 59930162520133) (lf 136352327729216)) (node (lf 7748434236364146507923) (lf 140200551833775) (lf 69826438291503) (lf 7748434236364146507923)) (node (lf 999903581619536014) (lf 14832771277) (lf 141304358985967) (lf 999903581619536014)) (node (lf 4094009381) (lf 136903762043033) (lf 3244351) (lf 4094009381))) (node (node (lf 1543577607) (lf 855784546461073558) (lf 61029808136231) (lf 1543577607)) (node (lf 47830433718291) (lf 9445602264933595480224) (lf 1007667) (lf 47830433718291)) (node (lf 1351717) (lf 16040714439) (lf 141303889002688) (lf 1351717)) (node (lf 7449468967) (lf 6510321741) (lf 3228003) (lf 7449468967))) (node (node (lf 1140924423) (lf 35738221977645) (lf 7047274597) (lf 1140924423)) (node (lf 118209782161559) (lf 5839052807) (lf 16712114357) (lf 118209782161559)) (node (lf 56628540203047) (lf 1728595) (lf 3211543) (lf 56628540203047)) (node (lf 11215908654132681342992) (lf 12913288357932669026382) (lf 117657945423896) (lf 11215908654132681342992))) (node (node (lf 13892706439) (lf 69823216672815) (lf 893029) (lf 13892706439)) (node (lf 17593863929864) (lf 57179973926920) (lf 17114816699) (lf 17593863929864)) (node (lf 15637815461) (lf 51682885648454) (lf 3162407) (lf 15637815461)) (node (lf 12148170899) (lf 53332622934096) (lf 105565196386356) (lf 12148170899)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 486445941139456036) (lf 126458199326806)) (node (lf 3556941843) (lf 35738356260897) (lf 131407076245678) (lf 3556941843)) (node (lf 53328528744465) (lf 1695823) (lf 1153061709118554334) (lf 53328528744465)) (node (lf 12685025453) (lf 136354476007576) (lf 3227975) (lf 12685025453))) (node (node (lf 4764917767) (lf 12819341499) (lf 495453140528185382) (lf 4764917767)) (node (lf 47832446984211) (lf 630853) (lf 67076786634802) (lf 47832446984211)) (node (lf 1315106069726666756) (lf 6510223439) (lf 3227907) (lf 1315106069726666756)) (node (lf 11879702695) (lf 15034196186) (lf 3252619) (lf 11879702695))) (node (node (lf 1677860873) (lf 11658630518499585720364) (lf 860263) (lf 1677860873)) (node (lf 12282159239) (lf 12027736550504854511622) (lf 1153058410180968664) (lf 12282159239)) (node (lf 1324114368627269638) (lf 5839151123) (lf 3326231) (lf 1324114368627269638)) (node (lf 11879686289) (lf 140202833862871) (lf 136349643374616) (lf 11879686289))) (node (node (lf 6493974569610265067656) (lf 12953575611) (lf 892973) (lf 6493974569610265067656)) (node (lf 7969714099905612644488) (lf 745551) (lf 7315628093) (lf 7969714099905612644488)) (node (lf 127554490237064) (lf 119311441748167) (lf 3326247) (lf 127554490237064)) (node (lf 837769598330101906) (lf 141302345474209) (lf 126455917625396) (lf 837769598330101906)))) (node (node (node (lf 4630683653) (lf 30239925518358) (lf 9003074085041039229092) (lf 126458870415456)) (node (lf 3556941829) (lf 35738289143840) (lf 7315726417) (lf 3556941829)) (node (lf 10805780625) (lf 6375989319) (lf 1148555359906676926) (lf 10805780625)) (node (lf 15906218149) (lf 6376087579) (lf 3244363) (lf 15906218149))) (node (node (lf 13355786375) (lf 12819325083) (lf 127008828350631) (lf 13355786375)) (node (lf 10256777044238822162438) (lf 5167947781) (lf 2007219) (lf 10256777044238822162438)) (node (lf 12148056197) (lf 663629) (lf 3318163) (lf 12148056197)) (node (lf 11745419407) (lf 53332690034775) (lf 100065222246416) (lf 11745419407))) (node (node (lf 84122371432581) (lf 103916332548268) (lf 8121032805) (lf 84122371432581)) (node (lf 1253401) (lf 117661570228358) (lf 140754200363224) (lf 1253401)) (node (lf 12282290311) (lf 6241804309) (lf 3211553) (lf 12282290311)) (node (lf 3691421747) (lf 140202699612375) (lf 1572928) (lf 3691421747))) (node (node (lf 3422724115) (lf 140200686117047) (lf 1957999) (lf 3422724115)) (node (lf 972865490711117960) (lf 1794255) (lf 7248511036) (lf 972865490711117960)) (node (lf 163831125229612) (lf 122609976533143) (lf 3260715) (lf 163831125229612)) (node (lf 32988906012708) (lf 9445746397715736690848) (lf 123157516910646) (lf 32988906012708))))) (node (node (node (node (lf 155653) (lf 103915996881045) (lf 15504023779) (lf 123158187999296)) (node (lf 14161207443) (lf 140200551866551) (lf 8523735087) (lf 14161207443)) (node (lf 999887088542466190) (lf 6241755205) (lf 69827176546366) (lf 999887088542466190)) (node (lf 3288703013) (lf 999917328870719638) (lf 3309875) (lf 3288703013))) (node (node (lf 11074183301) (lf 104465887019158) (lf 1892455) (lf 136354877866086)) (node (lf 98966046916740) (lf 141300197728433) (lf 59380607877168) (lf 98966046916740)) (node (lf 15101075617) (lf 16040730831) (lf 141304291852512) (lf 15101075617)) (node (lf 7449485359) (lf 6510321755) (lf 3293535) (lf 7449485359))) (node (node (lf 13356032135) (lf 35738222026805) (lf 1071984270166769830) (lf 13356032135)) (node (lf 14429659287) (lf 5839118407) (lf 1728691) (lf 14429659287)) (node (lf 125906229436549) (lf 123159329751244) (lf 3227925) (lf 125906229436549)) (node (lf 4362477615) (lf 69825364451415) (lf 98966247473176) (lf 4362477615))) (node (node (lf 9731956871) (lf 69823350956087) (lf 16712016101) (lf 9731956871)) (node (lf 17593863946260) (lf 57179973926980) (lf 8523833435) (lf 17593863946260)) (node (lf 1035927981531652230) (lf 6174572564) (lf 3227941) (lf 1035927981531652230)) (node (lf 11289668611578937106450) (lf 1843297) (lf 2031736) (lf 11289668611578937106450)))) (node (node (node (lf 1204359) (lf 1098977826827436180) (lf 55531981545509) (lf 139650862661696)) (node (lf 1220629) (lf 17114325175) (lf 140203773452495) (lf 1220629)) (node (lf 999903581216882830) (lf 14027432077) (lf 141304358985919) (lf 999903581216882830)) (node (lf 7315234853) (lf 136904298930329) (lf 3277119) (lf 7315234853))) (node (node (lf 2617319431) (lf 4228358203) (lf 495453140528414790) (lf 2617319431)) (node (lf 30238247673863) (lf 1153027620231053472) (lf 811091) (lf 30238247673863)) (node (lf 55528894341157) (lf 13893165199) (lf 3162371) (lf 55528894341157)) (node (lf 4228243471) (lf 794717) (lf 3309923) (lf 4228243471))) (node (node (lf 1677795335) (lf 4362575925) (lf 66527500755045) (lf 1677795335)) (node (lf 12282159251) (lf 6912794631) (lf 16443547829) (lf 12282159251)) (node (lf 56628003266567) (lf 712787) (lf 3227927) (lf 56628003266567)) (node (lf 12953460911) (lf 123710025195735) (lf 123155503644696) (lf 12953460911))) (node (node (lf 13892968591) (lf 11732417495893935570990) (lf 7315693645) (lf 13892968591)) (node (lf 119307817394327) (lf 57179973910536) (lf 139654822838458) (lf 119307817394327)) (node (lf 96768164659336) (lf 51682885648406) (lf 3211559) (lf 96768164659336)) (node (lf 12550856883) (lf 53332622934048) (lf 117659824472116) (lf 12550856883)))) (node (node (node (lf 2483101701) (lf 34638307680279) (lf 468429893160960036) (lf 136353804124246)) (node (lf 29138736029701) (lf 35738356162593) (lf 139654017433774) (lf 29138736029701)) (node (lf 53330676293657) (lf 5436465223) (lf 1153061709118554302) (lf 53330676293657)) (node (lf 11879686285) (lf 6376104027) (lf 3293511) (lf 11879686285))) (node (node (lf 4765048839) (lf 12685107355) (lf 131407277777095) (lf 4765048839)) (node (lf 47832446984199) (lf 827461) (lf 2056437) (lf 47832446984199)) (node (lf 12148121765) (lf 663631) (lf 3252619) (lf 12148121765)) (node (lf 12819243183) (lf 14832845004) (lf 3187075) (lf 12819243183))) (node (node (lf 9739988966106397196292) (lf 106115557187765) (lf 8121032807) (lf 9739988966106397196292)) (node (lf 14429642887) (lf 127008023109831) (lf 140754200461544) (lf 14429642887)) (node (lf 12282355879) (lf 14698602707) (lf 3195163) (lf 12282355879)) (node (lf 106114751766673) (lf 15101321431) (lf 139648178307096) (lf 106114751766673))) (node (node (lf 7674566190327676371080) (lf 140200686117051) (lf 130307497500845) (lf 7674566190327676371080)) (node (lf 972865490711134356) (lf 181425459019852) (lf 8188166236) (lf 972865490711134356)) (node (lf 127555161342088) (lf 122610110881991) (lf 3162411) (lf 127555161342088)) (node (lf 1482805) (lf 9445746397716005191888) (lf 139650057355316) (lf 1482805)))) (node (node (node (lf 4630814725) (lf 34088551759894) (lf 8707908163813707907236) (lf 139653010145376)) (node (lf 10182836929063844724740) (lf 35738289045536) (lf 7315529777) (lf 10182836929063844724740)) (node (lf 12953329817) (lf 7449731143) (lf 141304358969569) (lf 12953329817)) (node (lf 15906349229) (lf 14967070875) (lf 3293515) (lf 15906349229))) (node (node (lf 11208351879) (lf 16845889723) (lf 131407143297191) (lf 11208351879)) (node (lf 10268893331) (lf 6778560517) (lf 2056403) (lf 10268893331)) (node (lf 15369412773) (lf 6510223437) (lf 3326211) (lf 15369412773)) (node (lf 16040452263) (lf 69825498701915) (lf 105562780467216) (lf 16040452263))) (node (node (lf 9731907717) (lf 1564735) (lf 991337) (lf 9731907717)) (node (lf 18143619768341) (lf 126457663250566) (lf 2056315) (lf 18143619768341)) (node (lf 15503646887) (lf 6241689621) (lf 3293473) (lf 15503646887)) (node (lf 3959857203) (lf 140202699579599) (lf 1753174) (lf 3959857203))) (node (node (lf 3025491222364862709779) (lf 12953575599) (lf 8523735143) (lf 3025491222364862709779)) (node (lf 155037179535378) (lf 14631420108) (lf 2089087) (lf 155037179535378)) (node (lf 1433773) (lf 999917878962176198) (lf 3309867) (lf 1433773)) (node (lf 32988906012692) (lf 9445746396616225063072) (lf 125356540198966) (lf 32988906012692))))) (node (node (node (node (lf 155655) (lf 846776247694688404) (lf 15436906723) (lf 125357211287616)) (node (lf 12013756563) (lf 17114325179) (lf 7449731119) (lf 12013756563)) (node (lf 999903581619568790) (lf 7315497029) (lf 69827176415294) (lf 999903581619568790)) (node (lf 4094042157) (lf 136904298930391) (lf 3309885) (lf 4094042157))) (node (node (lf 13221666949) (lf 100617260679318) (lf 61029808365639) (lf 139653412798566)) (node (lf 1237015) (lf 869299194305052832) (lf 1007715) (lf 1237015)) (node (lf 123705863905425) (lf 14027448463) (lf 141304291852480) (lf 123705863905425)) (node (lf 4228243495) (lf 6510321755) (lf 3318163) (lf 4228243495))) (node (node (lf 7305658333200028598407) (lf 4362575931) (lf 1071983720075411622) (lf 7305658333200028598407)) (node (lf 100615582834823) (lf 6912860231) (lf 1126034062429536434) (lf 100615582834823)) (node (lf 1026919682631049348) (lf 123159329751184) (lf 3326229) (lf 1026919682631049348)) (node (lf 4362477613) (lf 69825364418639) (lf 100065759117336) (lf 4362477613))) (node (node (lf 13892722831) (lf 69823350956079) (lf 136355080093924) (lf 13892722831)) (node (lf 13745371906056) (lf 43985163288584) (lf 8523833403) (lf 13745371906056)) (node (lf 11879637157) (lf 1761367) (lf 3309861) (lf 11879637157)) (node (lf 12282405043) (lf 53332690051105) (lf 2080894) (lf 12282405043)))) (node (node (node (lf 9798992004) (lf 9002857884217955877012) (lf 59930162274341) (lf 123159664394326)) (node (lf 29138736029715) (lf 17114325167) (lf 140203773452463) (lf 29138736029715)) (node (lf 1318945) (lf 15906480325) (lf 141304358887647) (lf 1318945)) (node (lf 7315365933) (lf 136354476007638) (lf 3326271) (lf 7315365933))) (node (node (lf 4764803079) (lf 4228341811) (lf 495453140528414758) (lf 4764803079)) (node (lf 47830433718279) (lf 1153027620096835744) (lf 811059) (lf 47830433718279)) (node (lf 55528894275589) (lf 16040845519) (lf 3187075) (lf 55528894275589)) (node (lf 7449600047) (lf 6510321741) (lf 3342691) (lf 7449600047))) (node (node (lf 1140924421) (lf 4362575917) (lf 7047274597) (lf 1140924421)) (node (lf 14429642899) (lf 56630687948871) (lf 2039929) (lf 14429642899)) (node (lf 56628540137479) (lf 745555) (lf 3277079) (lf 56628540137479)) (node (lf 106114751783057) (lf 140202833862875) (lf 125354526933016) (lf 106114751783057))) (node (node (lf 927837190414786694) (lf 11732696719620923932718) (lf 7315693613) (lf 927837190414786694)) (node (lf 119307280507017) (lf 647245) (lf 8255283293) (lf 119307280507017)) (node (lf 127555161342116) (lf 47834259308566) (lf 3227943) (lf 127555161342116)) (node (lf 12282388627) (lf 53332622835744) (lf 123157382692916) (lf 12282388627)))) (node (node (node (lf 4630585349) (lf 34088551858214) (lf 486445941139210276) (lf 139652339056726)) (node (lf 1677893637) (lf 35738221944865) (lf 7449976913) (lf 1677893637)) (node (lf 53330676293649) (lf 6376005711) (lf 1153061709118423230) (lf 53330676293649)) (node (lf 15906250925) (lf 6376087635) (lf 3162443) (lf 15906250925))) (node (node (lf 10134560903) (lf 16845873339) (lf 128108608413863) (lf 10134560903)) (node (lf 10256632912558071889926) (lf 565253) (lf 2007267) (lf 10256632912558071889926)) (node (lf 11611185285) (lf 6510223439) (lf 3260675) (lf 11611185285)) (node (lf 16040468655) (lf 15034196172) (lf 3219847) (lf 16040468655))) (node (node (lf 84122371432583) (lf 106115557138605) (lf 8121032805) (lf 84122371432583)) (node (lf 14429905047) (lf 118211393151111) (lf 140754200461528) (lf 14429905047)) (node (lf 11745419399) (lf 14430134419) (lf 3277083) (lf 11745419399)) (node (lf 12953460881) (lf 15101321423) (lf 1474612) (lf 12953460881))) (node (node (lf 7674638256168252850312) (lf 106115691372719) (lf 15906668716) (lf 7674638256168252850312)) (node (lf 972861642219094152) (lf 1695949) (lf 8188166204) (lf 972861642219094152)) (node (lf 127555161325704) (lf 122610110881943) (lf 3195179) (lf 127555161325704)) (node (lf 33538661834773) (lf 8302034753247350751392) (lf 105565330604086) (lf 33538661834773)))) (node (node (node (lf 10000343173) (lf 279253416822489110) (lf 9003056068993060733092) (lf 126459138850916)) (node (lf 99516071190675) (lf 35738154827808) (lf 60480388137040) (lf 99516071190675)) (node (lf 15100813465) (lf 7449862223) (lf 141304358969537) (lf 15100813465)) (node (lf 1433647) (lf 14698569883) (lf 3342667) (lf 1433647))) (node (node (lf 13355835527) (lf 12550824091) (lf 1071984270166999238) (lf 13355835527)) (node (lf 118207768879251) (lf 13691822212) (lf 2056371) (lf 118207768879251)) (node (lf 15369281669) (lf 794705) (lf 3350935) (lf 15369281669)) (node (lf 16040583343) (lf 53332690001999) (lf 125353990062096) (lf 16040583343))) (node (node (lf 10268778629) (lf 35738356244535) (lf 136904835916005) (lf 10268778629)) (node (lf 13745439023113) (lf 5436399685) (lf 1040507) (lf 13745439023113)) (node (lf 15503515783) (lf 6174687300) (lf 3326241) (lf 15503515783)) (node (lf 3557187603) (lf 17114587351) (lf 1835104) (lf 3557187603))) (node (node (lf 10134659219) (lf 140200686117039) (lf 7449927759) (lf 10134659219)) (node (lf 155037179789339) (lf 5436448837) (lf 69827243532351) (lf 155037179789339)) (node (lf 1532077) (lf 999917878962176150) (lf 3326251) (lf 1532077)) (node (lf 29140413874196) (lf 1859683) (lf 126456051843126) (lf 29140413874196))))) (node (node (node (node (lf 141838207991812) (lf 1098981675319574692) (lf 1876069) (lf 126456722931776)) (node (lf 14161240211) (lf 12819292335) (lf 69826438291535) (lf 14161240211)) (node (lf 999903581619568782) (lf 7315628109) (lf 69826371108926) (lf 999903581619568782)) (node (lf 7315267629) (lf 123709622509721) (lf 3211583) (lf 7315267629))) (node (node (lf 1105927) (lf 104465886920854) (lf 56631493189671) (lf 139654620758136)) (node (lf 30238247673875) (lf 1153027620231151776) (lf 1007699) (lf 30238247673875)) (node (lf 123708011454617) (lf 14966972615) (lf 141304291655872) (lf 123708011454617)) (node (lf 3154436111) (lf 761947) (lf 3342687) (lf 3154436111))) (node (node (lf 1122313) (lf 4094124085) (lf 1908841) (lf 1122313)) (node (lf 118207768879239) (lf 6912925767) (lf 16712114405) (lf 118207768879239)) (node (lf 1368103) (lf 123159329734800) (lf 3162391) (lf 1368103)) (node (lf 4362477585) (lf 12913153249393756520526) (lf 105563317338136) (lf 4362477585))) (node (node (lf 11745222791) (lf 69823216705591) (lf 1941613) (lf 11745222791)) (node (lf 17593863946248) (lf 57179302821896) (lf 17114816731) (lf 17593863946248)) (node (lf 11879620745) (lf 52232641372183) (lf 3326245) (lf 11879620745)) (node (lf 12550840499) (lf 53332689952801) (lf 100067638165556) (lf 12550840499)))) (node (node (node (lf 1089541) (lf 1098981675319459988) (lf 486445941139456068) (lf 125358687682646)) (node (lf 1677893651) (lf 1581121) (lf 140203773255855) (lf 1677893651)) (node (lf 35736342700049) (lf 8707854109071898083468) (lf 141304358887615) (lf 35736342700049)) (node (lf 11879686309) (lf 123159866687640) (lf 3350935) (lf 11879686309))) (node (node (lf 2617434119) (lf 4501284810151336230938) (lf 468430992672604198) (lf 2617434119)) (node (lf 47832447000599) (lf 1613893) (lf 679987) (lf 47832447000599)) (node (lf 1315079681447600132) (lf 16040714383) (lf 3195139) (lf 1315079681447600132)) (node (lf 4058562945784431820814) (lf 761933) (lf 3285391) (lf 4058562945784431820814))) (node (node (lf 1677795333) (lf 4094074925) (lf 8121032807) (lf 1677795333)) (node (lf 118209782145171) (lf 56630687883271) (lf 141303956283609) (lf 118209782145171)) (node (lf 1324087980348203014) (lf 679955) (lf 3293463) (lf 1324087980348203014)) (node (lf 12953460909) (lf 123710025162959) (lf 126454038577176) (lf 12953460909))) (node (node (lf 26940249612297) (lf 106115691405495) (lf 893005) (lf 26940249612297)) (node (lf 720660063086346376) (lf 745549) (lf 8255152189) (lf 720660063086346376)) (node (lf 1044931881714614408) (lf 51682885550102) (lf 3309863) (lf 1044931881714614408)) (node (lf 12550824083) (lf 53332488618016) (lf 125356405981236) (lf 12550824083)))) (node (node (node (lf 2483200005) (lf 34088551858198) (lf 9003074085041039229124) (lf 125359358771296)) (node (lf 3556974613) (lf 35738289143856) (lf 7449976881) (lf 3556974613)) (node (lf 1297089473536073744) (lf 7449747535) (lf 1153061708313116862) (lf 1297089473536073744)) (node (lf 12684992677) (lf 8255168603) (lf 3195211) (lf 12684992677))) (node (node (lf 11208302727) (lf 12819325107) (lf 131407143526599) (lf 11208302727)) (node (lf 10256777027746147745798) (lf 6778626117) (lf 2007251) (lf 10256777027746147745798)) (node (lf 15369347237) (lf 6510223437) (lf 3293443) (lf 15369347237)) (node (lf 12819226791) (lf 1826911) (lf 1179664) (lf 12819226791))) (node (node (lf 10268778631) (lf 105565801365676) (lf 860261) (lf 10268778631)) (node (lf 118209782145159) (lf 127008023044231) (lf 136905574121688) (lf 118209782145159)) (node (lf 15503581351) (lf 119861130453138) (lf 3178785) (lf 15503581351)) (node (lf 1466419) (lf 17114603743) (lf 1490998) (lf 1466419))) (node (node (lf 1543675923) (lf 12953575607) (lf 15906472108) (lf 1543675923)) (node (lf 972865490711134344) (lf 1794253) (lf 8188035132) (lf 972865490711134344)) (node (lf 385069) (lf 119311441649815) (lf 3244331) (lf 385069)) (node (lf 33538661720085) (lf 9445746397716005191840) (lf 117659958689846) (lf 33538661720085)))) (node (node (node (lf 11074084997) (lf 105015642742935) (lf 9003074083391570215076) (lf 136354743648356)) (node (lf 99516071190661) (lf 141300197744829) (lf 60480388137008) (lf 99516071190661)) (node (lf 12953329809) (lf 14027448519) (lf 141304358772929) (lf 12953329809)) (node (lf 3288719399) (lf 16846119067) (lf 3211615) (lf 3288719399))) (node (node (lf 11208417415) (lf 16845856923) (lf 1071984270166999206) (lf 11208417415)) (node (lf 10268893319) (lf 15302434948) (lf 1859795) (lf 10268893319)) (node (lf 99517413499013) (lf 663569) (lf 3211529) (lf 99517413499013)) (node (lf 16040452239) (lf 69825498701911) (lf 126453501706256) (lf 16040452239))) (node (node (lf 10268844169) (lf 69823350956091) (lf 15638257893) (lf 10268844169)) (node (lf 18143619768329) (lf 4765294601) (lf 1007707) (lf 18143619768329)) (node (lf 127005875364007) (lf 6174687252) (lf 3178789) (lf 127005875364007)) (node (lf 3959873587) (lf 17114587343) (lf 1867876) (lf 3959873587))) (node (node (lf 10403094675) (lf 17114341567) (lf 7449927727) (lf 10403094675)) (node (lf 119859250946194) (lf 6241787981) (lf 69826438225983) (lf 119859250946194)) (node (lf 1532079) (lf 972895731106496662) (lf 3178801) (lf 1532079)) (node (lf 270245118056103956) (lf 6913040483) (lf 139650191573046) (lf 270245118056103956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x83a314c2c706d1 0x88a102c2050972 0x1374282462b83ca 0x18be1a5836a8c5b) (w 0x18c627984a706b9 0x11a415984570829 0x9cc13e81808c67 0x9f6253850484e7)) (q (w 0x76431ac09703f5 0x18e61ed837a8c6f 0x108231dc3ad07d5 0x4c220dc41b096a) (w 0x14ac29684218abe 0x6fc036463d800e 0x18fe260843e80db 0x140a320c0af01c5))) (q (q (w 0x12ec288464388f6 0x191e25482168c8b 0x85a324c4af06d5 0xd2c1af464b83b2) (w 0x193e061837c8c9b 0x274328c09f0019 0x2ec05f800c8ca7 0x195e08e80f68cab)) (q (w 0x9c6138827b0301 0x165a13dc11b01ed 0xd2c1b446598b6a 0x197622784a08cb7) (w 0x104a32fc28b044d 0xa2c11146618956 0x199626e85008cc7 0xd82333c4a70a01)))) (q (q (q (w 0x137428146698696 0x19b60f286628cd7 0x1374337c2630a09 0x154e2da85528ce3) (w 0x2da339c1330301 0x73c0c046758a92 0x19e60ec81fc8cef 0x69e0d581a70429)) (q (w 0x153a0d5c3dd0701 0x16942cd45398a72 0x153e0bc82f30af6 0x88a33dc1590449) (w 0x14f42be467d84b6 0x564113457d82f2 0x193a340c2770cff 0x16c42a5464f87ba))) (q (q (w 0x1a0e23d85068a97 0x822342c4b90449 0x14f42a8468783ca 0x1a260c781808aa3) (w 0x110a345c4550b99 0xa0c0c0444382b6 0x1a3613b82228507 0x1412347c3d30701)) (q (w 0x130c112469189c6 0x1a5608d80ee8d27 0x5e234bc4af06c1 0x4cc0ba457b8af6) (w 0x12cc28a4699839e 0x1a7623484f88d37 0x85234fc4dd09ed 0xeac27b46a184c6))))) (q (q (q (q (w 0x1a96125869e8d47 0xf82353c30d08ed 0x42408083270736 0xf862d885308737) (w 0x11da354c0070aee 0x1aae20b841d0332 0x6660ca819902e9 0x13ac26246ad88ee)) (q (w 0x1c1f085988d5f 0x119c27a43e185e6 0x1ace12584f48d63 0x862339c6730415) (w 0x7640fc46b5828e 0xb9602382e48d6f 0x82a35cc24109e9 0xefc1b446bb83ca))) (q (q (w 0x1afe159835c8d7b 0x131c2e686c18756 0xd941c784d70696 0x852361c43507c6) (w 0x76410a46c5895a 0x1b2622b82e28d8f 0x1a9a29dc53d0a75 0x10640ba841d032a)) (q (w 0xd8a29ec13b032b 0x131411f80890116 0x341b8837703de 0x107409e84d70d97) (w 0x1ab4239830d0302 0x1b2c0c046cd8086 0x106409b813d09ae 0x1b2e1d580430d9a)))) (q (q (q (w 0x1732366c46709e5 0xb9436586cf88ae 0x131c36742e58582 0x131426d84f28d97) (w 0x604006837103de 0x4dc09e846709ae 0xacc2e6841d082e 0x1b2c17286cf855e)) (q (w 0x1b3a172c3ab0086 0xb0417183ab0086 0x1b3e255840e8d97 0xacc17146d186ba) (w 0x1b2c26385cd0da7 0x55c19e82c105ca 0x1b0c2e48439086a 0x1b0e0f5818085cb))) (q (q (w 0x1b1a365c4dd09e5 0x12ac1b046d584c6 0x1b6626484d28daf 0x7f236dc43509a5) (w 0xcf41f646dd8252 0x1b8612584f68dbf 0xb62371c2b30c09 0x131c26846e5864e)) (q (w 0x10c1ee86e48dcf 0x1bae23485fa8dd3 0x44c376c33d07dd 0x144425984d28ddf) (w 0x1ba621d84350dd2 0x105c2f7824b0c09 0x13cc27b846708d2 0x12cc1b985108de3)))))) (q (q (q (q (q (w 0x14421b9c4d309b2 0x13a40c046f38dca 0xefc057836e8deb 0x1be623884f48def) (w 0xd8a37dc34107d9 0x11a427946fd8566 0x17cc380c4dd0dff 0x10d426983ab0992)) (q (w 0x1c1626384d28e07 0x1c0e38184350bde 0x18da383c6cd0831 0xeac37047098496) (w 0x1bf42fd470b89ba 0x1c3e04b86fc8e1b 0x14c400347118756 0x1c442ef45318a66))) (q (q (w 0x13cc253835e8a67 0x14cc38147118756 0x1b6c26384350db2 0x105e26384168db7) (w 0x1c0e0fe84af06bd 0x1b6e17286e90db5 0x17ea389c2b30bdd 0xc1427947158566)) (q (w 0x57c36182228e2f 0x1c6e14785268e33 0x131238ec1e5040d 0x7a4006471f8476) (w 0x1c8e0ab81808e43 0x19e2392c4690bdd 0x1b3420b4727812e 0xd8a394c3ab09ba)))) (q (q (q (w 0xabc1d585d5012e 0xf0428247298e52 0x16540bc82f304d2 0x4c4381472b8ae6) (w 0xac4395852d0abe 0xd7c1a682b50566 0x13dc123824f06c6 0x1cae1d5809709ba)) (q (w 0x1c32354c6a902f1 0x1c361d580970e56 0x1c34392c72509e5 0x10e421a815b0e52) (w 0x1c92386c3ab09ba 0x1c3417247258756 0x1ca618682bc8e1b 0x106420e872b8042))) (q (q (w 0x1cb6264813b0a7a 0x1b3626e83ab0d99 0x1c34366813b0831 0x1b362638439086a) (w 0x25c386c4a903f5 0xd8a397c6e10496 0x1cc6263841d055e 0xd5427481ef0989)) (q (w 0x4f409b800d0302 0x10c1f185270e62 0x7be1d58097098e 0xeac0f786ef0bd1) (w 0x1cc4094870283df 0x7bc28e85f3012e 0x10d4366872d02ae 0x1b6c1d582e50872))))) (q (q (q (q (w 0x15de2bb817883df 0x44c2f4c3ab0dd9 0x1cb6252840e8d9b 0x6022ccc59905e5) (w 0xcf4369473184a6 0x1b4e16085df08ae 0x4e439041ef83de 0x19ca107c20f0412)) (q (w 0x13da339c4bd046a 0x1cce1ae8721894e 0x1062364c2b30d91 0x8c104447388e6) (w 0x1cde0cb82088e6b 0x176239cc09703f9 0x25c2ea473b8226 0x21604281f08e7b))) (q (q (w 0xd7239fc4a90a09 0x14ac00347418752 0x9dc152452b8a5a 0x1d0e057836c8a5b) (w 0x1d161d580970c99 0x18523a3c3bf0cb5 0x1cbc300851d0e02 0x13241d585eb0c1e)) (q (w 0x1d0c2f345eb898e 0x56c2f5834b0e8a 0x1bc22f5c2c10992 0x135a378c35d055e) (w 0x17ac21a83e3071e 0x1a8430a45eb8db6 0x7bc2f546a18c02 0xabc1ae41ef85ca)))) (q (q (q (w 0x183c23384a7082e 0xb9634e84f909ee 0x1b7a20bc1d90431 0xa2c28c45eb8226) (w 0x1d2604980e88db7 0x13da3a5c1c70539 0x1d3e0fd874d8952 0x6043a8c2850a31)) (q (w 0x21c1ab47538dea 0x1d5e1c484d68eab 0x40a3acc1470da9 0x11c174475b80fe) (w 0x1b4e26386d28ebb 0x21427587550989 0x13ae1cd81030472 0xcac275811b0d41))) (q (q (w 0x17dc16c81d905f2 0xf8c02181470712 0x1d5c37284d703e6 0xb043a3815b0086) (w 0x1b4c0f78439086a 0x7c60f886ae89d7 0x8fe11f823d0989 0x8fc08382370e3d)) (q (w 0x30405d835703e2 0x3ac16c82f90656 0x10d402184d70712 0x1b4c0f981ef0872) (w 0xde437240eb89d6 0x3ae27580eb0086 0x7c6238824f09e9 0x167a075c0eb0bc9))))))) (q (q (q (q (q (q (w 0xb9211bc2f30cb2 0xb961d586010496 0x1cc0d881930ea5 0x1ce086805f00ea) (w 0x320c9c4e90ea1 0x1cc2db437980ba 0xb64193831f0656 0x3ac21d81150086)) (q (w 0xfba039c5e903de 0x136c37844eb8756 0x19661a585190966 0x21c07984cf0989) (w 0x40c04280ff00fe 0x17d40ec821d014a 0x196412d850b0516 0x43416c82f90656))) (q (q (w 0x10c0a381930bd2 0xb941d581f30876 0x1cc21a843903de 0x10c37280eb0a3a) (w 0x135c25b864e80e7 0x131c26b407f8712 0x3ac03f8072843b 0x135a039c1ef086a)) (q (w 0x131c39240eb8992 0x1fc2f984dd09ae 0x7bc21a838901d6 0x4541f7407f80e6) (w 0x17521a0c34105cb 0xa7c107407380e6 0x8fc07f450b8086 0x41c08480bb06ae)))) (q (q (q (w 0xf8c293811b0a16 0xc9c17c84c90ca6 0x41e02182d90656 0x41a11fc2550e61) (w 0x1fc0f780730872 0x10e60cb8256820f 0xde20c9c19304ad 0x82c0ba825783d2)) (q (w 0x194c0c981970322 0x10ec083851d041e 0xb6419384c90ca6 0x1fc0f7843500e6) (w 0xeac34f40738086 0x17943a385da80ff 0xe2416c83270a22 0xb0426984d90966))) (q (q (w 0x7bc21d84350086 0xe2c26c407380e6 0x1bca0c9c61b020f 0x64c26983730966) (w 0xd2c3a141938086 0x13641c28615032f 0x174c30d85ff0582 0x10ec03981930dd2)) (q (w 0xdb20c9c15b086a 0xe2c07541ef8696 0x179428d85dc841f 0x10aa0c9c0730326) (w 0x10d61b683738956 0xba2285c38509a9 0x11ec280464f867e 0x1a8620184408cb3))))) (q (q (q (q (w 0x148428546af88ba 0x79439a871c8da7 0xd4c1e5837a8dcb 0x9e41e885148dd3) (w 0x1bce157841e8de3 0x89238fc3ff0859 0x812392c0410086 0xca424947318252)) (q (w 0x1d46201843e8e6b 0x10aa3a9c47b0e3d 0xf4c1fc4755894a 0x1d7e23484f48eaf) (w 0x3ca3b0c4690829 0x8723b1c0f7003a 0x8c421c476588ba 0xaaa21cc20b0412))) (q (q (w 0xb1c1b747678362 0x1dae13781808ed3 0x1cc23b6c2790441 0x147c378476f8116) (w 0x1dc6163836c8de3 0x1102344c1b30d11 0x1cc420a47738072 0x12d426082068eeb)) (q (w 0x1de619f82ea8eef 0x1dee25a84c10415 0x10c229dc53b000d 0xa24141477d858e) (w 0x132c0a1820a8507 0x1e060dd82208eff 0xdf239bc7370415 0x11ec24f478387a2)))) (q (q (q (w 0x1cc612087308f0b 0x128a3c3c4790a31 0x11ec3be4789867e 0x1e2e16381ee8efb) (w 0x1bd23c6c03f0441 0x5fc12c478f836a 0x9dc113417f82f6 0x1e46060866284b3)) (q (w 0xa1428a479383ca 0x1b2142c6f50302 0x132438e406d865e 0x1aee26486ba8f2b) (w 0x1a02042c23d0109 0x12cc339423d81a2 0x1a0622487528ce7 0x14f23a9c4510ef9))) (q (q (w 0x14dc003453d8992 0x14be29780068a6f 0x5e2003c535000d 0x15d40bc45358ae6) (w 0x5e62bc81788ae7 0xbca0f1c58303c5 0x165c17945758b2a 0x160e2cd82f28af3)) (q (w 0x1002179c59d05e5 0x16b420045958b52 0x10062d584008b2f 0x15a22a3c5b30a8d) (w 0x16cc29a45698b66 0x15d62d985748a6b 0x14ba2b0c5b50ac1 0x16d42b9452f8b6a)))))) (q (q (q (q (q (w 0x15e62da85788ae7 0x158a2a1c5b10a85 0x16c42b645638b62 0x16462d885908adb) (w 0x1a2cac5b10b29 0x16bc0bc40078b5e 0x156e2d2855a82f3 0x168a2c9c5a50b25)) (q (w 0x169429b459b8b4a 0x160e2d285828a6f 0x159a2c6c58f0b19 0x163c2b845678b1e) (w 0x15162c785448ae3 0x1b922aec58f0ab9 0x1c64113458f8992 0x14f6231853c8b3b))) (q (q (w 0x168e27c8467083d 0x16960ee81db0d51 0x8822d4c15b0881 0x7640fd44398872) (w 0x4ec0f4820a8b57 0x16be14182228b5b 0x16c60e384690f11 0x14c22d9c2c70be1)) (q (w 0xdac1b783510592 0x1b9612585d48b6b 0x145c38cc1910f1d 0x9fc15582a70a2a) (w 0x74c3b5478987ba 0x1dae15682a7039a 0x1e3e20884a509e5 0x1e5e1a7834d07c1)))) (q (q (q (w 0x104a3ccc33d05d5 0x22c25582050252 0x7ea3cdc36306ba 0x7340c0479d8d2e) (w 0x29c29841cd83a6 0x1a461dd86908f3f 0xcd619a833b05e5 0x15323d0c46b0939)) (q (w 0x1e9605c87a3800e 0x29c3d3c1e1042d 0x1a3606a868c8f53 0xd723d5c4090961) (w 0xeec1f547ad8746 0x2941be47af8746 0x1e7e055879e8f63 0x103a3d9c47b0939))) (q (q (w 0x13743af47b588d2 0x9b40bc858a8f6f 0x77c258426d8456 0x1ee627084f68b17) (w 0x1eee0d081a30a05 0x1ef60d0819f0435 0x1ee23dfc18509f1 0xf7430547b9848a)) (q (w 0x1f0e018842e8f83 0x1f1618c831d0855 0x103a3e1c02f0f85 0x139428247c787fe) (w 0xffc3e147c984be 0x1cb639684f48f97 0x140a3dfc1870f7d 0x93435447cd89ca))))) (q (q (q (q (w 0x1f46120869e8f9f 0x160a3e9c34d06b9 0x1eb23eac3c10776 0x35433147ad869a) (w 0x1f6625e820a8faf 0x1e6e3cd82410e65 0xeac3edc4690da1 0x1f7e0de84908fbb)) (q (w 0x323f0c4dd0c85 0x7943eb47e386aa 0xb8c18c83ec8faf 0x3fc08547e58662) (w 0x1f9e16282e28217 0x1fa613081490429 0x1e7c3f5c14d0431 0x1fb62bd85770a6e))) (q (q (w 0xc5e18b83130855 0x8823cdc2b30f35 0x137c27b47ef82a6 0x1fce1ec837a8fe3) (w 0x10b2097c18b025d 0x136c252851908f2 0x64c21f47f589ee 0x1fe627d843d0fef)) (q (w 0x10cc3fdc32905b5 0x1ff61c484d48867 0xec23ffc33d07d1 0x2d217bc3b505ee) (w 0x89a1d8c0070a9a 0x11ec33243b5814a 0x135628d84d49003 0x1cb2401c469093d)))) (q (q (q (w 0xe416d480588d2 0xe61be837f079e 0x1dca1e7c4670835 0x92c34e4773806e) (w 0x201e064837c8d3b 0xdfc1be832705b5 0xb14215432786aa 0xd407c437f88fa)) (q (w 0x1b428c480981e6 0x1cc21f406d897a 0x11643cd4073887a 0x1d1e16387468f37) (w 0x18aa3c0c1bd0f01 0x1ca3c6c1e50f1a 0x1402405c45d0806 0x2b429d480d8902))) (q (q (w 0xbcc2da880f8152 0x158c2cc45b58b32 0x14543c086f49023 0x104a3c0c2830a2e) (w 0x11a424e48138566 0x205e28e8514902b 0xd8240cc2b306c1 0xee41f546cf8d9e)) (q (w 0xeb437643a5874a 0x9343df829c87d7 0xe4c1ca835e8f7f 0x145c0df8108872b) (w 0x207609d82049037 0x42240fc04705cd 0x132c2d64325864a 0x208608d80f28b5b)))))))) (q (q (q (q (q (q (q (w 0xa9a411c5630261 0x17c07748258236 0x132410448278232 0x20ae23c842a9053) (w 0x20b61c5852109b1 0xdf2417c2630c85 0xe02418c37b0082 0x1374417483385aa)) (q (w 0x14443ef8514905f 0x20d613882a48fbf 0x22241bc4bb1061 0x2f404e81e906aa) (w 0x20ce06388328113 0x1be241cc4030839 0x98c10b46f9849a 0x128241ec1d91077))) (q (q (w 0x11da41fc1c7067e 0xd4c41844778336 0x210e23084d69083 0x106a422c24b03f1) (w 0x30c07848478252 0x212e16d837a9093 0x5c2426c3ab06b9 0x92c3db484f82b6)) (q (w 0x214e0ad822490a3 0x7ea42ac11d01e5 0x132c10541d783ae 0x274105485783ca) (w 0x3da42cc4cb0276 0x304077485b821a 0x215e09d885690bb 0x1f8a42fc6490431)))) (q (q (q (w 0x1f8e1c0837d05ae 0x81a430c1b50925 0x19da431c13b03ce 0xe4c17946778396) (w 0x9a42a74865860e 0x6a40a7486784ce 0x16a2434c42b085e 0x11441bf486b8806)) (q (w 0x147c091878886ff 0x24404c853a90db 0x1cce1d5873290df 0x3fa3adc07d0eb5) (w 0x192410b42398472 0x3041134649815e 0x8c00e816a90e3 0x16962d281fa8047))) (q (q (w 0x40a3f9c3530fe5 0x93c27b42398472 0x21d616e83e890e7 0x7640ee801b0761) (w 0x21de1ad81fb0402 0x21e606483870701 0x15da435c45f10d5 0x62c27c48239046)) (q (w 0x6fc197849090f7 0x93c43d81f890fb 0x864019836c90f7 0x27c3bf487f8166) (w 0x220e0c880229103 0x1352442c2750fdd 0x35c33d48878716 0x19ee1e8887881af))))) (q (q (q (q (w 0xdaa3a8c15f0ea1 0x130c10546678cce 0x131421b838290f3 0x222618282e2886f) (w 0xe0a3fec4c90ff9 0x134a445c5190976 0xeac326488d8a36 0x30c3b187e2911f)) (q (w 0x46c41a4891823a 0x132c1298862906b 0x10fc19482d890c7 0x31402b80ee9127) (w 0x225e23c849c912b 0x88244cc8930b51 0xc841fd489b83d6 0x227627184b087f7))) (q (q (w 0x1f2a44fc05d01f1 0x115c2d8444b8896 0xc9e00583268b63 0xd1222ac4550f69) (w 0x21621a2c34705ea 0xea4179434783d2 0x3542fa47cb8746 0x14ec2cb84b090b3)) (q (w 0xb2416380b10426 0xad41b4836b0c5a 0xd2c1ae834b0566 0x228609681fc8427) (w 0x18ba451c34b0d7d 0xb1c0cb48a5815e 0x684362842c914f 0xb1c21546c58346)))) (q (q (q (w 0x22ae05780e49153 0x5c2456c4ab06bd 0x28a457c05702b2 0xf22051c00b0012) (w 0x8622cfc5790b3e 0xd72458c0b103c2 0x1f3a459c3af0e2e 0xd7c1ae84f70032)) (q (w 0x14ac2a0809a8f9f 0x196c18a82e8916b 0x27407948b78586 0x6ec0b548b9817a) (w 0x22f623487b29177 0xfa21fdc3fb07ed 0x2cc45a48bf8756 0x1e5a460c0af0162))) (q (q (w 0x11bc1af8363056a 0xf441c148c389e2 0x67c0d484a0918b 0x2036253880c918f) (w 0x13da3b6c15b0ed9 0xbc05b48c9849a 0x140a465c217042a 0xf142a748cd8c8e)) (q (w 0x76c31a48cf8786 0x1184231861c8c6b 0x14dc2b7815091a3 0x234e31f82248adf) (w 0x100c0ad845f087d 0x235e43782f291ab 0x53e2bb856d029d 0x87246cc33d0941)))))) (q (q (q (q (q (w 0xffc409421d88c6 0x52413486c69027 0x11a420f85cc91b7 0x107e26084b908ce) (w 0x7e0b9801f02d9 0x23763f182db0701 0x7e40fd80170c79 0x140418a849c91bf)) (q (w 0x7dc20a48e18902 0x238e159845906c2 0xb240a584890861 0xbcc2cc886f0b2a) (w 0xb0c1b4414b8a9e 0x21bc2cb4595878a 0x7e2472c2c70592 0xb5c22048e78256))) (q (q (w 0x1dc45a415d82ba 0xef41dc859891d3 0x1b0e0a986c291d7 0x16ba476c2270446) (w 0x14622d7c2270d86 0xac41f046c38506 0x764057821691df 0x23ce1df862c91e3)) (q (w 0x84a222c2d90889 0x200a109c4dd077e 0x25c072480388f6 0x23de238854e91eb) (w 0x1d0a47cc0af10bd 0x7ba47dc219095e 0x32407b48fd814a 0x240639f821491ff)))) (q (q (q (w 0xa5a481c69306f9 0x6242b949058496 0x129445449078ad6 0x1dc2484c47b0c86) (w 0x634208490b814a 0x324113490d8312 0x241612d8904921f 0x89a438c28b10e1)) (q (w 0x1124401491181aa 0x245625c82209227 0x19d248bc3ab0e5d 0xe9c27946758a5e) (w 0x1a4c1c1491989be 0x96c1da491b81aa 0x247602182da876b 0x13d248fc47f0a9d))) (q (q (w 0x2bc21a492189ba 0x19a2491c2c708f6 0x249e04b89258566 0x1e72494c2771221) (w 0xacc3ee492b812e 0x24b61a4835e8fbb 0x1e7a01ec03d05b5 0xeac3cd492f809e)) (q (w 0x1fe120807e8f37 0x24c61e084870a01 0x24ce04b82b30f39 0x24ca49ac44b0a6d) (w 0xe9c3e949378496 0x1e9249cc2b30fa7 0x23c072493b83ba 0xc0c1f7493d8152))))) (q (q (q (q (w 0x1f3219bc33705d6 0xe4c279493f84be 0x6142a7494189be 0xffc15984549287) (w 0x9340e2829688ab 0x12840c3849c928b 0x252616482e8928f 0x2bc016802b11f5)) (q (w 0x252e2b9856a91f7 0x11bc27982ff0939 0xc5418c82e2929b 0x252e4a58150929f) (w 0x2546132825f0af5 0x22ca3aac7550c85 0x129421649538696 0x6940d6842c92ab))) (q (q (w 0x1e8e3d188ca92af 0x19824acc18d0945 0x26429846618566 0xc7418a84a092b7) (w 0x257e01888e892bb 0x203c29d82cf06d9 0x258e1d387f092c3 0x24e629d893905e5)) (q (w 0x13d24b2c1e50449 0x98c281496789c2 0xdb416f80e492d3 0x14ea4b5c34b06c2) (w 0x9aa4b6c2f30592 0x1994316822b035a 0x14dc0f1496f8d3e 0x25c64a982f283c7)))) (q (q (q (w 0x25ce1e183c509ba 0x8024bac11307dd 0x9aa095c2490256 0x16360d682f30b1a) (w 0x259a4bbc5670b2d 0xb0c1f04979848a 0x584220497b856a 0x9bc13a818092fb)) (q (w 0x1272111c22304df 0xbca13ac3130636 0x239444e497f8562 0xd2c15982b112f6) (w 0x8ac282489d8122 0x160c200450589ca 0x12c44c0c2c3058e 0x261618184ef1307))) (q (q (w 0x261e1d783a70b31 0xd741b4801912bd 0xba24afc34b0c5e 0xb244bd49898052) (w 0xc14251498b8562 0x1ea4c6c33505e6 0x9e428a498f8162 0xc6405a836c9323)) (q (w 0x21bc00382f30a9a 0x153604880990696 0xbaa3d3c0b10f4d 0x1dc1d849938022) (w 0x162e270858a8763 0x15143b880770135 0x17724cac01905e6 0x1d740774997824e))))))) (q (q (q (q (q (q (w 0x175c3c985e48ebb 0x266e130857a9333 0x1cc63c7873109f1 0x1eaa128c90d04a1) (w 0x47c2db44ed89da 0x94c33b478f8bb2 0x9fc28f82ab054e 0xadc43f88d68f57)) (q (w 0x170c426888f03b2 0x11a439848d78696 0x21fe0ec887e8e63 0x954139490d90de) (w 0xa9a4cec2ab055a 0x72c0e7823f04e6 0x262c174499d933a 0x13e24cfc08f01c2))) (q (q (w 0x132c120820b083e 0x107e2e6881d0276 0xee437683e7133e 0xd2c42682af0116) (w 0x2136451834b06be 0x17724cfc1230bb9 0x21342f2899f0f56 0x1cf639e85c0909b)) (q (w 0xa9c15681cf04e5 0x1934426873c9343 0x268e02482e8909b 0xde24d2c87b11bd) (w 0x3cc07c88090176 0x434045838d01e7 0x13341b283e30dda 0x147c2ee4379909a)))) (q (q (q (w 0x2943ae49a19342 0x167c18c831506da 0x13dc27c8397060a 0xd2c4d0824106ba) (w 0x21340458379132e 0x1dec12085a286f3 0x168e09d84cb103a 0x1d7618a898906d9)) (q (w 0xde632683790bc9 0x25fa2d7c28b0b5d 0x12f428a484d90de 0x25fe060828b0cc6) (w 0x198c413806d0211 0x1b644a80c10516 0xf221bcc3790bb1 0x170244ac2ed05de))) (q (q (w 0x8e40844989812e 0x1712034c0bf00d2 0x26862f38239812e 0x170c2f8808f12c1) (w 0xd2c48649618696 0x39c47d8530921b 0x24342e1808f0f3e 0x2cc3de48fb9342)) (q (w 0x9843d3829b0a62 0x1efe3df857a8f7b 0xbca4d3c6bf0b99 0xbf41f388eb11f6) (w 0x23ee00c83b9077a 0x21fc04881d91349 0x25d446b85c30496 0xee41de89a111f6))))) (q (q (q (q (w 0x235e1a5835d0c9a 0x133447dc28f0a51 0x1ee43df49a987c6 0x5423dec7bd0f7f) (w 0x1e9c4588261132a 0x150c2b6809b000a 0x641dc83bd11d6 0x150e2668528800b)) (q (w 0x4c22b6c9a906f1 0x68414c4995881a 0x1efe12587bf053a 0xd7400c87bd0bce) (w 0x17c24d4c64d0696 0x1b940a3815b0fea 0x1b96060828b0cbe 0x23ac2c189a90f7e))) (q (q (w 0xef41db82fd07ce 0x1efe1a5835d0772 0x16e402f838d01f1 0x243400247f58116) (w 0x13341b282f30fea 0xd741dc83bd07c6 0x45408680d90696 0x243612584f88feb)) (q (w 0xa4432349a98bce 0x1fd2323c95309f2 0xb41b647f58562 0x23c40780e70a76) (w 0x17124d5c34b0226 0xef417989ab000a 0xd2c1ae80190772 0xbf44ba841e9357)))) (q (q (q (w 0x1cda20fc2af056e 0x7943c0828b0d36 0x22c1db841f1356 0xde4326834b06ba) (w 0x266220fc1f30ada 0x19341a5835d000a 0x107c06c81f306f2 0x107e2d185fa800b)) (q (w 0xd2c1ae83050c8d 0xd7415880048b47 0x12a40fc40058696 0x1efc3fa83ee8c8f) (w 0xd74326800511ae 0x258234dc3790696 0x8840ad89710dc2 0xa2c28a84bd09b6))) (q (q (w 0x19341a5835d0032 0xedc002869b12fe 0x15b41bc83b9077a 0x15b637085c2800b) (w 0x107a002c0050bc9 0xabc326808b0566 0x230420fc34b06ba 0x642cf831906da)) (q (w 0xd2c00281f306ba 0x4ec375469b8c9a 0x22c27b8241040a 0xd2c4d346e18c9a) (w 0xdb416f835c8f03 0x24e42ef47bf8696 0x39c148821b0066 0xdb43c0808f0f7e)))))) (q (q (q (q (q (w 0x81409d86e11182 0xde44a084f70482 0xd7400c808b03e6 0xe5c178864d0696) (w 0x11c45b42f18d36 0x23041b6469b81de 0x640f986e18632 0x1e06326834b06ba)) (q (w 0xcc29a82610435 0x150604d88b50a82 0x1024213857d0b2d 0x1e9c45884b104c2) (w 0x23041b6854100f2 0x167c1cb89411192 0x1ee420f878100f3 0x640f9800506f2))) (q (q (w 0x364326834b06ba 0x166c3de42f185e2 0x23041e485a30b42 0xd7417782ed0032) (w 0xac41ae42ed8696 0xba2177c2f10696 0xc6418a836d01ba 0xd7400c86e085e3)) (q (w 0x128220fc64d0696 0xcc3e781a905ba 0x39c14882950436 0x167c1cb89630f7e) (w 0x168622f88388a83 0x106c215845f0bf9 0x167c2fd8319063a 0x12940fc8129081a)))) (q (q (q (w 0x119c27b89630952 0x142f389a90496 0xde4177835d055e 0x103446f45a38696) (w 0x2434125887b03f2 0xd7c048887f03b2 0x15023c0c34b06ba 0x107c0478743015e)) (q (w 0xd2c1af835d0b86 0x1b8220fc3790f72 0x107c06c80790696 0x6400285a30f02) (w 0x1ee41a5835f06ba 0xbb203cc37905de 0x1e418289a9121a 0xbbc1ae835f000a))) (q (q (w 0xa5a03cc34b06f2 0xbb60fc88df0306 0x15ea177c42702a1 0x269a20fc2430492) (w 0xbc42cf442790ae 0x19341a5800505e3 0x4cc44b86c28a83 0x13e426d8241040a)) (q (w 0xbf418289530c42 0x215c2138541056e 0xd74326808b076e 0x188217ec0790696) (w 0x22c42b88a30f26 0xbf617e80790c9a 0x109e326808b0e61 0x3442a0c0cb0019))))) (q (q (q (q (w 0x4e421386210cc6 0x90410484cb040a 0x794326808b09ee 0xbf603c82fd072e) (w 0x109e2e580970bd9 0x167c18a831d1029 0xd2c1ae8005056e 0x106c22f85ce856f)) (q (w 0xc6418e81290856 0x92c2cf846703f2 0x173425484a5121a 0xabc002856d0b86) (w 0xbf41a5837906ba 0xd2c00282f1056e 0x169c44a42f18c9a 0xb0443589610b47))) (q (q (w 0xdb440785a28bdb 0x24342e185ef0bda 0x1415b82f1060a 0xd2c1ae801900f2) (w 0xade17e83790c9a 0xd2c1ae84070e25 0xadc1cb856d012e 0xbc617e83790c9a)) (q (w 0xd9c43587710be1 0x168e2f7834b0582 0x100414d81a50861 0xba425881c3092a) (w 0x2b429b81e30f9e 0x168c1b680db01ba 0x15b4047809705e2 0x84415b83971282)))) (q (q (q (w 0xd7400c87b900f2 0xbf41bc864d0696 0x78e32384f681bb 0x15342cf83190eb9) (w 0x2434125830512c6 0xedc37285f2856f 0x1e406e837905fa 0xd7406e80d9056e)) (q (w 0x141bc834b0c9a 0x173a002c0790422 0xb241b640798ee2 0xa3440d40dd8166) (w 0xade0598770851b 0x257445b81c700a5 0xa161468284838f 0x12146c11d0bb9))) (q (q (w 0x1d0c2e042f18756 0x167c18c82fd8bae 0x141d783930696 0xebc2cf430585e2) (w 0xde617880050726 0xa342ee87ab0bb1 0x14bc29f81c6872f 0x1a6c0458669056a)) (q (w 0x7bc05280b30162 0xc6414680d9072e 0x175c18282f106f2 0x132c09d85a0838f) (w 0x198c18c88fc860b 0xebc0f283930b3e 0x71e0e382f1000a 0x65e0cb831906f1))))))))) (q (q (q (q (q (q (q (q (w 0x19fa0e3c1c70ba9 0xeac2ee42f1818a 0x25aa1cbc00506f3 0xbe40854495815e) (w 0xd82085c87d0922 0xf2418185a710de 0x26421e4c3930b3e 0x176428f8663097a)) (q (w 0xd2c1b680a50bae 0xebc2cf8319076e 0xe5c1f180050726 0x10340c584208adb) (w 0x12a400d84f50a56 0x2a449581fb0402 0x7bc2e08097015a 0x167c18c856d0496))) (q (q (w 0xe5c1f181c70726 0x1762206c005075e 0xf8c14645a1824e 0xb8c01683c88b47) (w 0x75a1e4c94f05d6 0x30403686630116 0x175c2d183b70496 0x10341cb81c70ada)) (q (w 0x14ac127842080db 0xacc15a88770cf2 0x167c18a83c906b6 0xdb405883af0726) (w 0xf8c1c9859f0632 0x65c1d7834b10fe 0xe5c00281c700da 0x1b617784b0800b)))) (q (q (q (w 0x65e265813b0e39 0x71e14382810301 0x17920ebc3ff10d1 0x2943174005800a) (w 0xbbe04c83b08503 0xeac1a5887506b9 0xc56002834b06d2 0x262a18cc3290a21)) (q (w 0x19b42eb43938152 0xe5e002862f014a 0xda432f815b0b65 0xe5c2f3862f014a) (w 0xd821cbc0050696 0x257c1af43b192f6 0x103645285c08793 0xf221cbc005072e))) (q (q (w 0x17821e4c34b01b2 0x175c0f28853058e 0xd1c006456d814a 0x15c02f805d0b7a) (w 0x5c3b087790b3f 0xc406c835b11d2 0xec405280ef008e 0xe9c1d780310696)) (q (w 0xec22d1c56d0162 0xc41a585a30116 0xa3405883a7075e 0x18bc1a583690ada) (w 0xc541cb85d50792 0x102c4c24397800a 0xda427783a70962 0x19e40fd835f06c2))))) (q (q (q (q (w 0xd840ee898a8763 0xf264b1834b03f6 0x239a18ac3150bb9 0xe4c2e044ef8492) (w 0x18bc1b0835f074e 0xe5c4c4834b000a 0xe4e002834b06d2 0xda4018809705dd)) (q (w 0xe5c002862f0696 0x239426f84b085df 0x261c1ae86bf1316 0x21fc29883690586) (w 0x141a582ef03b2 0xbbe1cb80990122 0x147c13c81cf0555 0x175c14085af0bb2))) (q (q (w 0xe4c18a80050b42 0xa040ec83b08503 0xbbc1cb80050696 0x262c4c3835c8503) (w 0x264298834b0586 0x92c4b183c90122 0xa0431783690062 0x1794002834b072e)) (q (w 0xa060f28852800b 0xbbe13081c30535 0xb9a18ac1a502a1 0xc4c1794393856a) (w 0xfb43d7863b101e 0xc4e1df80db012a 0xc4c1df83ab12bd 0x1435e83bf0c5e)))) (q (q (q (w 0x16d42e043138696 0xc0c1df8595056a 0xc4c1af83a306c2 0x262a189c0050696) (w 0xd6c3ba43978162 0x11a43af86ff0482 0x22c2e288570b9a 0xf260ad82208763)) (q (w 0x25b22d1c5e104ee 0x23c4a983c50786 0x1426e83b1012a 0x16ce40789728b4f) (w 0xec404a85a706da 0xec600284dd0696 0x23c04a80dd0a75 0xec44b9834b0b82))) (q (q (w 0x8ac12843b1800a 0x177c3af83ff0fc2 0x175c0f288570b46 0xf142c1858509ba) (w 0x141e184dd12a6 0x177c0e0880284a3 0x32296c1970a5a 0x54c12c802300fa)) (q (w 0x14b4129823f0cee 0x175c0f2823d0b46 0x14189899f04a2 0x8c24a85c08047) (w 0x8e2ea85d90762 0x94620c82410d61 0x86427e826900d9 0x261c4b7406d842e)))))) (q (q (q (q (q (w 0x170404a85310b12 0xc6c317803100ee 0x141b484dd0a02 0xc4e011840d0696) (w 0x13b425884250801 0x14042828967045a 0xc6c2c6422d89ba 0xe5c1a583690a02)) (q (w 0x140418d8583045a 0xebc1d3836106d2 0x1374316864d0c5e 0xc4c1cbc0050696) (w 0x30411140238046 0xc4e0f282050266 0x90427a84690bbd 0xc4e26e88570626))) (q (q (w 0x20d40b386550d29 0xec610281390266 0x233c3f084010b15 0x674234847110ce) (w 0xec4120823f09ea 0x13744a985830696 0xc4c2eb83c50786 0xc4e045819d800a)) (q (w 0x2c40f0898306d9 0x175c15a82b30a76 0x25cc013823d06c2 0x27404f83af001a) (w 0xd2c26e819d0c9a 0x8c18980050786 0x9c20cec5d50bb2 0x8f641282ad039e)))) (q (q (q (w 0xa92138c11b0045 0x1de2189c20502ce 0x90434f85b706b6 0x3bc023805f0626) (w 0xe5c317825b014a 0x67413880050c5a 0x15c0b540238046 0x22c1cb415582aa)) (q (w 0x17542ec819d0046 0x5442b889728047 0x86c21481a90066 0x6761a5836d119a) (w 0xad41b0801105cd 0xc4e15a88ee84e3 0xae41b083391325 0x5442b585790a5e))) (q (q (w 0x138c18d84290352 0x19bc05885071202 0xd2c1b4803104c6 0x14ea15cc0050c5e) (w 0xe5e2e0808f012a 0x262c16f893d0b81 0xf0c164839706c2 0x141a5836d12e6)) (q (w 0x103c00b812e85bf 0x17342e783ff0826 0xe5e0c1829c825f 0x4ba1d8c31306c1) (w 0x17344b982b30ace 0x2542d9412f800a 0xa0442b8005025e 0x4be2eb82df014a))))) (q (q (q (q (w 0x17342e7844b03ad 0x103642b85de83af 0x15c40eb85b30576 0xd2c097836112e6) (w 0xa0442b8367000a 0x4be2eb82df014a 0x67600282630339 0x132c102877b04a1)) (q (w 0x8441a582fc83af 0x8c097819d06ce 0x94617f82e2825f 0x25ac05480ad0625) (w 0xd841e283c30b82 0x4bc002834b0116 0xb7e2418502825f 0x175c2f080c10501))) (q (q (w 0x404d42fd8ee2 0xd2c17e8077016a 0x3644b985510a8a 0x75a000c005025e) (w 0x1c542fe813b08be 0xd2c1598771081a 0xba419f859e80ef 0xd9c07780470566)) (q (w 0xd841468077014a 0xefc1a584dd0002 0xb9a000c12f000a 0x1de164836d0052) (w 0x96c04dc7e10bc1 0x3041788281016b 0x27c00285d7001a 0x60978001013a)))) (q (q (q (w 0xc4c13888c106c1 0x1413187a70696 0x6741b380b30046 0x8c1e183c50002) (w 0xe9c4c14001800a 0x18ba097c34b09ba 0x41a583690ada 0x75e09d8838833b)) (q (w 0x8c00082b90339 0x1cd446a40018baa 0x11c42e402390d6 0x153414682ff05d6) (w 0xd2c03b83610116 0x141e183bf0002 0x1cf41b0407781b2 0x40f9819d8696))) (q (q (w 0xae403b85d68573 0x4c203bc34b06ba 0x92c10084f50316 0x56c3be85e08573) (w 0xae42ec8259028e 0xd6c000800509ba 0x159c15982b50182 0xf141e1830305e6)) (q (w 0xa5a12cc077000a 0x10240a542b98f76 0x12c44a986cb0297 0x19340fa824f048e) (w 0x141a584dd0d3e 0xf1403b82590002 0x4ba12cc0050786 0x4be159898b03ba))))))) (q (q (q (q (q (q (w 0x12c212cc2590bad 0x21cc0fa82470296 0x52e34f864d0d96 0x4bc1b685b30b81) (w 0x13744a983c3056a 0x6c4ca41f58696 0x92c27a82010316 0x1dc12c81f485cf)) (q (w 0xf0c0a580050002 0x13744a98077078a 0x1de1a58001000a 0x24404c8531130d) (w 0x9aa0a5c36106ba 0x158c2c3822d05ce 0xe9c4c385790b06 0x6b426e895306b6))) (q (q (w 0xc4332831b0296 0x1aa20fac34b06d2 0x21cc28280910132 0x6b40fa869f06be) (w 0x18bc1b486650062 0x141a584dd0c5a 0x9aa03bc0770002 0x5b20fac5730b0e)) (q (w 0x4ba0a2c01f028a 0x13744a9814b074e 0x4be002834b0b2a 0x239a0a5c1890261) (w 0x2194258859711c6 0x69427e82670ae6 0x86410b856b0ae2 0xd2c1b382c700da)))) (q (q (q (w 0xbca036c3c503b2 0x2c429d831304a2 0x21fc036836d04e2 0xf0c00080770696) (w 0x196a036c005078a 0x41a5887f025e 0xc4a036c06d00ee 0xd7400283c3078a)) (q (w 0x1b41af809110fe 0x4be00080770696 0xd7c097889d0cb5 0x21fc0ec806d06ba) (w 0x1dc00080050696 0x1606088548003 0x1102036c1e50871 0x110203bc4611126))) (q (q (w 0x131c446412f8e4a 0x42f1422d88c6 0x1314041800c84b3 0x221411f426b880a) (w 0xb9e1db878684e3 0x13240f28737038d 0x19cc13542f184b2 0x8840a9c15302b6)) (q (w 0x82409c82f10f1a 0x13240f288570d76 0x314328426b84b2 0x220c0e342f180fa) (w 0x242c2f0421f843e 0x88417ec15b0696 0xbc4050858f043e 0x9640f2826b00fa))))) (q (q (q (q (w 0xa0405a862a84d7 0x204c31240b584d6 0x54c264806c84d7 0x794264820910ae) (w 0x9aa036c6bb0272 0x1a24310817308c2 0x56401a82310506 0x1cdc094806d0f1a)) (q (w 0x79442b86bb0412 0x1f4328406d8992 0x54c10f80a082a7 0x163c006415380fa) (w 0x7941108153043f 0xa3c03682fd00fa 0x2820a9c259016a 0x2603e8009018a))) (q (q (w 0x964147806d02a6 0xa2c2f2406d816a 0x1b605a806d0c56 0x1cdc11f826f0fdd) (w 0x28626481e51052 0x87c05ac1e504e1 0x1764050807d0012 0x4cc3ca400984b2)) (q (w 0x242ec80b50446 0x260f2806d04b2 0x1cd2036c4690f8d 0x118431f85a9037a) (w 0x28611284c1044e 0x1752062c3ab06bd 0x118426940098012 0x87e3b8862282a7)))) (q (q (q (w 0x32111c08b1249 0x202412b426b80ae 0x195a07cc20b01f2 0x3412bc057017e) (w 0xa3407c809d013e 0x3e61c584c907c6 0x3e4137c1290c65 0xeac10940f984b2)) (q (w 0xd2c36085dc8427 0x66c35340f981f2 0x20743bd841d0832 0x9c609d84630992) (w 0x1ca420c42f18bbe 0x177c231820e85fb 0xd9c06285dc86cf 0x3e41a582f10116))) (q (q (w 0x9043db40f984b2 0x88e2ef8223040a 0xbc637587c70bf9 0xd9e159806d0bc1) (w 0xd9c230888d0bc9 0x1dc446843678992 0x17344468409815e 0x88c1b385fb0c42)) (q (w 0x96426480090696 0x1c54178422381f2 0x1b603685ce85e3 0x2bc3b886c10c31) (w 0xbc4159834b00da 0x17ec20485cc80db 0xe3c26b846100da 0x241a583650446)))))) (q (q (q (q (q (w 0x9bc07c82590992 0x1cac20c406d8bbe 0x132420181d70a7a 0x1ca20ebc13b08c6) (w 0x9620e8419004a 0x173c111c47b1151 0x88c2ff426f8ba6 0x9bc2f082c70e86)) (q (w 0x9c401283fd0696 0x4ec23184c9045a 0x118c26b838f03ae 0x1324004836500da) (w 0x10b2004c0f904b2 0x23da036c47f0292 0x242ea40f988de 0x88e1a5835c8013))) (q (q (w 0x10f2137c8eb07d1 0x205a0abc1570926 0x231c2b7427184fe 0xd9e28d84d085e3) (w 0x187215ec2bd0d55 0xba2116c625045a 0xf1433843fd80a2 0xae613282b8878b)) (q (w 0x102623482b30e59 0x103e004840d8496 0x104e125870d0d65 0x392212c009012e) (w 0x103c2ef44398096 0x1acc15783ce881f 0xb621e7c24b1256 0x21f428c444b8916)))) (q (q (q (w 0x2c4176447f8212 0x92c131883d0166 0x56c03b40b183b2 0xd9406880790806) (w 0x7742584079814a 0xbcc006800f0a76 0xb244c080cb01a2 0x1374203836d0586)) (q (w 0xe9c1d7834b014a 0xe2c03c80090e5e 0x131c231834b09ae 0x1e441e85d680f3) (w 0x8b203cc0a50012 0x4a43b884190806 0xd2c21284670402 0x92c2638463080e))) (q (q (w 0xe2c2e98009012e 0x294263846309ae 0xbb61c58764845b 0x1e7203cc0790459) (w 0x13741e7422d8036 0x4dc0e388ec879f 0x17040048463079e 0x146c26b838b0bca)) (q (w 0x175a1e7c4c708c6 0x2c620380090162 0x1792212c24b0b55 0x103c03c83cf0162) (w 0x1cca03cc2590a36 0x1e447d40b18566 0x13462068616879f 0x24058c24b0161))))) (q (q (q (q (w 0xdb416489a489db 0x17ec0ec874f0122 0x92c05283ab09da 0x304268834b0012) (w 0x18fa164c00900f2 0x56c42982270a1e 0x1416268800889fb 0x22c41383410b79)) (q (w 0x2412584ed0e9e 0x1e416485050756 0x172c49b80088593 0x141616480790c2e) (w 0x141448b84ed0b99 0x32164c0090592 0x118427e44ed8e4a 0xd94060838e8a0b))) (q (q (w 0x14b6263846309ae 0x1ab229ec0790bb9 0x1064006830d00ba 0x22bc26081ed083a) (w 0x1c6c2d781370cc6 0xb2429684c708c6 0xd941c78079079e 0xb24263846309ae)) (q (w 0x58a03cc079079e 0x14b60ba81710362 0x2ec296813d0019 0x4f432a40bb817e) (w 0x3b405d8403032a 0xb24263846309ae 0x269205dc079079e 0x2440ec83ab059e)))) (q (q (q (w 0x1ad435740bf8012 0xdb416080bf0b9e 0x2ec2e281d90e9e 0xb2420383cf0696) (w 0x245c1d580790496 0x2ee05280090a7a 0x22c41382e50b71 0x2fe19e83ab0c9a)) (q (w 0x2692076c3410b7d 0x2440ec878b0166 0xeac004824b0e9e 0x1d3c045882701da) (w 0x2ce1d580090496 0x11e4413883f0b6d 0x3744d240ed9016 0x3760ec824b080e))) (q (q (w 0x1d3c04580ed0165 0x241258407017e 0x24406e40b38756 0x2ec05985c50e9e) (w 0x1e429e83ab122e 0xf3c004834b0496 0x14842ec40798592 0x2ce03c82590bba)) (q (w 0x2ee1d783a70a9d 0x22fa05fc40b06c1 0x1e42ec40dd867a 0x14741df85e480f3) (w 0xeac12c80790ffe 0xa8444d40798166 0x43c3a540b38cee 0x8c143822881db)))))))) (q (q (q (q (q (q (q (w 0x34403b410f82b6 0x118c382407782b6 0xa1e20785d8832b 0xa1a150c46109b1) (w 0xa1e03c8259032a 0x1b9a164c40d0bbd 0x131c0a942cf88c6 0x118441685c085cb)) (q (w 0x3da1a0c5e10bba 0xdb61c58127103e 0xdb40cec2b30339 0x29416382b303e6) (w 0x242ee83410f16 0xd2c3608259050e 0x177a143c009124e 0x20b42e64341832a))) (q (q (w 0xa1c1a0436d8c2e 0x1aa203cc07904b2 0x45437d4259829a 0x97413086a8850f) (w 0xf3e12e899a8683 0x542205c2950945 0x1f4112440f920e 0x15160dd82268a7b)) (q (w 0x18da2a6c67702e5 0x12520a5c7270296 0x30407b4495812e 0x15b60ed854e8aa3) (w 0x107a2b8c3bf0bd5 0x11f448f45798386 0x21c1ce83568b0b 0x19c0df8444810f)))) (q (q (q (w 0x794440406780d6 0x6fe227878480d7 0x22421abc1e1131d 0x2c034439d87a6) (w 0x1a608d823c8017 0x1b12033c1b900cd 0x99c3e641b98292 0xd5e1a88356847b)) (q (w 0x2a1cec3870739 0x111c03c400b85f2 0x113e22b8078888b 0x127a2c3c4bd0451) (w 0x44c2e04589831a 0x1636148870c8b17 0x8a0f7c2c103dd 0x7740fe458f837a))) (q (q (w 0x80409685a48b2b 0x15e414d412b8256 0x422096c9510532 0x60c251406580ca) (w 0x1414050429b8316 0x6cc0c040a182b6 0x15e60ad88988367 0x15e22cbc1c512a1)) (q (w 0x4d442745798ee6 0x344065800d038e 0x4d62c788d481a3 0xa72095c41f0255) (w 0x107a2c7c2990b2e 0x4b6096858f02ee 0x5de1cc855301f9 0xdaa1ccc1db03f5))))) (q (q (q (q (w 0xd441ab856b02ee 0x13c115856f02a2 0x22ac2d581a50096 0x2bc0ec88f10432) (w 0x9a41a8856e82a3 0x2bc324885f06d6 0x9241cb820082ef 0xd5e019836e86a3)) (q (w 0x5da1b5c45b0939 0x5de057885f06ae 0x28623080a109a5 0x9aa1abc33f1345) (w 0x119c379439780ba 0x15ae133857a8aa7 0x209a080c2330201 0x14ea119c5b70182))) (q (q (w 0x7ea2c7c093011a 0x60c0df456d8ada 0x165e08a85b6837f 0x6ec21d83290921) (w 0x145c25d85870706 0x115c3ee41bb8a2a 0x141434284d28b0f 0x10ca282c15b08c2)) (q (w 0x12dc288837b1062 0x146c26a84d90966 0xe2219c38507a2 0x12dc1bd403986aa) (w 0x14461a4838289ab 0x1aca2cfc0930a61 0xc941fa45a388ce 0x6dc3b3432587aa)))) (q (q (q (w 0xacc22687c68b4b 0x169e41882da889b 0xa402781d91275 0x16be07180e903f6) (w 0xe0a021c0430451 0xc7c17d45b381aa 0xf0424085068b6b 0x122c169843c8b73)) (q (w 0x11c423488de8917 0x1074010816e8b7b 0x117421e416f827a 0x130c1bd45c38806) (w 0x179e00086008b8b 0x234a19dc33b0f41 0x5ec0af859d037a 0x8601086ac8b3b))) (q (q (w 0x4a425485a30835 0x106e125820103f6 0x5c433b886308c9 0xc0c12845a382d6) (w 0x8de11b83c684a3 0x1e8a18bc3170fcd 0x17ae0ec80910132 0x424195832f1115)) (q (w 0x17b6048895a865f 0x17be0a682cb0861 0x2442f8c34f06bd 0x17f618f82da8be7) (w 0x11ec3f083b50869 0x10d6390835e876b 0x1876071892f01d1 0x15ce2b985810391)))))) (q (q (q (q (q (w 0x1606158846f0c61 0x1d5a317c45b0001 0xc241fb46318246 0x18ee1c2837a8c67) (w 0x19261c380c30d1d 0x1602326c3dd0705 0x25429b4581875e 0x55c2204651811e)) (q (w 0xcf422888bc82af 0x19a61d587008cb7 0x145c1558719054d 0x10540fb872c854f) (w 0x2a20ac2b31032 0x20c21eac3d5023a 0x120433243cb8796 0x129c35f466d92ba))) (q (q (w 0x26409844f389e6 0x90c0ed81f903f6 0x7fe3a681fe8cdf 0xdba1aec66106b9) (w 0x1b407c436f877a 0x10f4196837a80db 0x167e046859e887b 0x6360c681870539)) (q (w 0x39e02580ab01cd 0x56c2a681eb0791 0x15360ec88448793 0x170a075c38901d5) (w 0x23722e1c4030fee 0x1ae4156466187a6 0x137423489130382 0xe2c23184d68ce7)))) (q (q (q (w 0xe24421467f898e 0x167439a88d28d0b 0x334006459d86ee 0xed2066c7e301a6) (w 0xe0a069c431028e 0xc3401043b58186 0x8609e8419083a 0x135a08fc11f0555)) (q (w 0x512039c073096a 0xbd40ab413d82f6 0x14841c282a0828b 0x1fcc42082da8d1f) (w 0x13c02585308d2b 0xc7c32286388a63 0x11ec3aa46398646 0x1a9e3e187ea8d37))) (q (q (w 0x1d020a7c033029d 0xb416846a98562 0x572168c2e305d6 0x892355c40308be) (w 0x1f7a356c1ed019e 0x115c24e46af89ce 0x6f424946b188d2 0xacc23486ce8927)) (q (w 0x9ee061827a8d6b 0x6ce11881910365 0x1d2404980130cf1 0x1d440de82288d73) (w 0x8c4104422982be 0x20c315423183ca 0x20626580810462 0x8ec343807d0c55))))) (q (q (q (q (w 0x100c04084c5046a 0x83203ec4cb03ca 0x50420c819b004a 0x794201815f0302) (w 0x14f2040c07d0996 0x832040c08103ca 0x132c0a084190336 0x60406582288107)) (q (w 0x100c03e80810106 0x943bf407d83ca 0x4ba040c4cb0286 0x340f2840302c2) (w 0x794201808100fa 0x20616b897c80fb 0x1b4203ec45f00f9 0x125c28140838566))) (q (q (w 0x92c26e86b3052e 0x5060f58688825f 0x8620a1c45d0b85 0x14620afc217062a) (w 0x58626d84a51056 0x94436583011111 0x4741c585508337 0x8a60f98008841b)) (q (w 0x18e2118c3530795 0xf7c197423b87b6 0xb4e169843c84a3 0xdba180c4511211) (w 0xacc1ae42c38586 0xcbe0468594862b 0x24340f18467108d 0xd4e12582af06b6)))) (q (q (q (w 0x132c182813b05f9 0x62c35b42fd8806 0x1802182c24f1242 0xd76304835b8c5e) (w 0x20c21b7c09f0409 0x18cc3ab43cb87a2 0x95c33043db87a6 0x30c1c3811d0ec6)) (q (w 0x10f61ca823684af 0x212a233c5b50c75 0x14f625d82f5106e 0x15460d281ad0861) (w 0xc261fb830907f1 0x5b21fbc5a709a9 0xfe609d88630cee 0xf222cac4290ccd))) (q (q (w 0x1041cd4135826a 0xca403381bd05b2 0x3641c740678e6a 0xe6e25987d885b3) (w 0xc4a1e4c4b710f1 0xd8c1af834d069e 0x2f41aa87828b4f 0xc1c3cb45c3870e)) (q (w 0x18ce15983631032 0xb9e1f482e70941 0xfda09bc13708e5 0x19442bd43f7896e) (w 0x13ce23484f288e7 0x21604380850989 0x21e282837710d5 0x100c22f85790269))))))) (q (q (q (q (q (q (w 0x7b40b7800c826b 0x1aac08781b50972 0x100c46a802308be 0x15d2011c0d502b6) (w 0x43e48c849d0666 0x5be0cf81a30861 0x14420dac2610a69 0x10c636488190582)) (q (w 0x946061827f04a1 0x10e2282c04f05d5 0x102c27a44398156 0x1aba205c33908de) (w 0x61c2b944f585f2 0xf20c3c49d0942 0xc84005403d8656 0x1d4038830b0686))) (q (q (w 0x1752005c06300aa 0x218c2ea4055847e 0x8fe181871680c7 0x153a190c4e70a29) (w 0x2034433423f847e 0x73408f427d84fa 0x7361ec84f4823f 0x6ba0b1c1b702c5)) (q (w 0x69c24481490372 0x69412c41a784d2 0x6be0ec864b0432 0x176a0dbc0970e05) (w 0xd411342598c5e 0x24b41be432b806e 0x4fe09f836e89cf 0x4221b7c0010c19)))) (q (q (q (w 0x117417e45118082 0x15ce121863485fb 0x15e60fd808d11bd 0xd0a050c0770141) (w 0x21c2ce43238646 0x56c10e886b0142 0x175c22e8403098e 0xddc28784d8810f)) (q (w 0x214c19480770926 0x12e448a85a9087e 0x1de0ad8461096a 0x13042d483770141) (w 0x13f428782210143 0x118426984d702b6 0x88405082268687 0x28623084d702b6))) (q (q (w 0x124c196815b1235 0xd0c05081bd0e6a 0x113c302432d80ee 0x63c0e343778c02) (w 0x16a426081b3040e 0x2841a181bd0e6a 0x2820c7c46100ee 0x175403b81c1120a)) (q (w 0x2cc0c783770927 0x21c03b84d302b6 0x15020c7c32d08c2 0x63c00f8173006a) (w 0x16a4260885302b6 0xd0c05081bd0e6a 0x193a01ac46100ee 0x124c30285bb08ae))))) (q (q (q (q (w 0x11c00e805b0e6e 0x32c06881c709da 0xb04269815b0166 0x7623080770142) (w 0x56c00e801f0a81 0x234c31f804108c2 0x21c0ad80350886 0x14740a9401d88c2)) (q (w 0x21c2c385fa803f 0x9c201ac01d0bf2 0x4b202dc01f0966 0x268449240778faa) (w 0xe142fb84570452 0x21c2fd80350716 0x19a42fc40a1803a 0xa8428e85210bfe))) (q (q (w 0x28400e80870bf6 0x175442885fe8167 0x135c26c84c90a36 0xd404385fb08c2) (w 0x7405080b30bea 0xd61858322803b 0x210a043c5870b99 0x13cc2ef40a18992)) (q (w 0x16a065c3ab0167 0xcf41d583e9076e 0x100c01082fc80b7 0x332068c4cf08c2) (w 0x11e4358418f87ba 0x51415e41bd867a 0x100c405802100ce 0x1792033c461098e)))) (q (q (q (w 0x17240a2c05b0426 0x51400e41c7803a 0x19c2c3860e828b 0x183a033c3e30236) (w 0x12d426387f9037a 0x11840a28067003e 0x20b43064067838e 0x6741b641458b92)) (q (w 0x172c29081950db2 0x20b42ee419d88c2 0x19c0a28461033a 0x113c30b406788c2) (w 0x1954082414585ca 0x14342848085051a 0x840a180d10a1e 0x185c26384030eca))) (q (q (w 0x118400e8211089e 0x51429384fb0b96 0x17920a1c0670c1a 0x1724083851b0f6e) (w 0x50c227824b08c2 0xbb42ef41078baa 0x41e0a181070b82 0x3442e4844f0b99)) (q (w 0x41c05086d9041e 0xdda083c14308c2 0x41c2e3838b0eca 0x32a083c0670286) (w 0x9ba065c1070eca 0x2640f181310ac6 0x12641d5824b0e9e 0x1e4238846908de)))))) (q (q (q (q (q (w 0x1e612583ab09f2 0x1b641d580d10165 0x32c03c85d508c2 0x13aa059c10700f3) (w 0x21432a8105021a 0x143c286850901a2 0x100c40582e50042 0xcf42798605098e)) (q (w 0x84405982130bca 0x32c0338461003a 0x862ed81070756 0x7f4042c02f0bd5) (w 0x764131883d0daa 0x19c03c85c68167 0x8608380210b92 0x2841c280870b95))) (q (q (w 0x8423080eb03ae 0x85c042821480cf 0x4a4422407983b2 0x2f4006805d02e2) (w 0x14341bd837d0326 0x740ec85e50ff2 0x5741c484d9096e 0x2162308685096a)) (q (w 0x1cd4430843b0279 0x32c3ac843e8197 0x12d43b285d502ae 0x21400e84fb08c2) (w 0x1a1425a84b705a6 0x19c2ea85c10712 0x55a033c02108c2 0x161c30240858196)))) (q (q (q (w 0x3ac03980850a3a 0xb4c033876509b2 0x1a1425a8389096e 0x1ce01084610b82) (w 0x1f6c35a83590829 0x180a042c45708d2 0x17040398067073a 0x1a3c2ee40678042)) (q (w 0x8403980670197 0x1f8c063800c8043 0x19c05e87e280cf 0x1ce05085d480cf) (w 0x1cc2ea80d105c9 0x1cc1c285dc8143 0x1cc16c802081d7 0x9043b7410581d6))) (q (q (w 0xacc20486b50ec2 0x15f2083c5d508ae 0x100425881df05be 0x22cc37c858305e6) (w 0x98c33883c50786 0x118444685e509ba 0x742ea84c90846 0x41c302860f0696)) (q (w 0x28607580a1020a 0x3ae30183850c01 0x284082852102a5 0x19a4050c5d50992) (w 0x1754264801f0bca 0x1cc0a980d10bbe 0x8200fc5d50992 0x7c2ec80a10d9a))))) (q (q (q (q (w 0x1ce39d86ec803f 0x1c1a050c12307b5 0x3462f284dd0dba 0x7c01089170bb1) (w 0x84299801e820b 0x4a61e085a68247 0x43407480510f1d 0x16c0684051851e)) (q (w 0x740ec80970756 0x100c2638021003e 0x16e082812308ba 0x8400e87090bb1) (w 0x176c02d80cb003e 0x7c24a801c80b7 0xfda00ec02100b6 0x7e25984d50632))) (q (q (w 0xf4c307402187a2 0x128c17f858480b7 0xabc20d40cb893e 0x41612e81b481a3) (w 0x48e00e83cd09e9 0x208209ec7bb0941 0x1ec432541438186 0x24c07241458692)) (q (w 0x5342394153809e 0x2fc39c41498292 0x2fe04b84ad0956 0x17520abc24b0e9d) (w 0xf6434a41938c56 0x7a42ea419d85f2 0x6841a8856c836b 0x4f20dec299053a)))) (q (q (q (w 0x1edc2bc413d8906 0x13740f8824703b6 0x1acc0c18646838f 0x60e124818d053a) (w 0x1752099c1330ba9 0x82c2ea418d840e 0x7a610485d483af 0x1752103c2530ba9)) (q (w 0x8142ea420984aa 0x27604e85d4840b 0x175204fc09f0ba9 0x132c2ea420b8992) (w 0x4e609c85d48427 0x17520f2c1e50ba9 0x4ec2ea41e783ce 0x80e10185d48277))) (q (q (w 0x1752114c6990ba9 0x1e4c2ea420f841e 0x9563bf85d484a7 0x5fa137c7770ba9) (w 0x16b42ea417f83e6 0xa863eb85d484e3 0x1752044c0890ba9 0x215c2ea42af8ffa)) (q (w 0xb4e1a385d4857b 0x28a16cc8b90ba9 0x1ac2ea40a383e6 0xb7e3cd85d480d7) (w 0x109a172c9650ba9 0x2d42ea41f383e6 0xa0614085d4816b 0x17520cbc1970ba9)))))))))) (q (q (q (q (w 0x168c2ea42ed933a 0x1f603e85d485fb 0x175217fc3f90ba9 0xf242ea430b8736) (w 0xc8e32985d48633 0x228209fc13f0ba9 0x1ce215dc2bb0d2e 0x540098361095e)) (q (w 0x6761c3819c802b 0x140c316831d046d 0x8b4100423789ba 0x1eec4a1422d8132) (w 0x238424f89410456 0x2534332866b1242 0x1a2c402431d89ba 0x79c262432d8b9a))) (q (q (w 0x1b8c3da434389d2 0x9642f143478c0a 0xd6618f875686a3 0xbd417c83b307f5) (w 0x89435981e486db 0x11ec26e871f028e 0x414210437788d2 0x26403c86b7020b)) (q (w 0x92c1a987328737 0x1b1a1a9c3ab02ae 0x208a0d4c1a9035a 0x21ec27c84e108d2) (w 0x10402141ad89ee 0x1bdc2ca81768087 0x24c1df80af11f2 0xa0e141851282ef)))) (q (q (q (w 0xda21e1c4770409 0xef423e82cd06e6 0xda60d48502859b 0xdce2a780bb0fe1) (w 0x92c04b80d11255 0xf1629880e881a3 0x12721b5c33d06d5 0xe1c40343c98666)) (q (w 0xf662a98362879b 0xb6a03cc09700f1 0x8c61c286e90462 0x11ec09e88c712a9) (w 0xfcc29e85b487b7 0x8c21fcc4bb06f6 0x422118c01d05f2 0x122433542f9807a))) (q (q (w 0xd54067838287f7 0xd341588810819f 0xd7c1b1801b0262 0x192a0dbc097036e) (w 0xe6a200c6c7005e 0x92c0ab81d910f6 0xfa40e1895c8737 0x157c29a85750662)) (q (w 0x78c35484470262 0x129c26f84e106a6 0x26412584070d46 0x12a443d41e382ae) (w 0x78e12586a303c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8121024599),(2,1013428675696337044),(3,220453289377796),(4,6980034612),(5,8264934066527495397511),(10,238704525488234501),(14,2040039),(15,77380661398322226495422679),(16,77380661398322226696749271),(17,1144041314314805431),(18,9003056068993060470933),(26,131406673617037),(28,69521536635570073923379337),(30,15436669071),(33,896320791733747847),(40,106113676812308),(42,106115557081140),(45,1026944425064693846),(49,125907034923060),(50,8191286718314249896081),(51,8523395679932774555780),(52,140750441906329),(53,1031424930250530868),(54,269902364435993561717459599415),(57,105559626579993),(59,38386973868998526354497568),(60,387343656505745429),(62,127008962437172),(63,12684615777),(64,8560329705974398378119),(65,59380608049244),(66,6778552373),(67,125354526908440),(68,968358592548855860),(77,15436079166),(78,84122639949876),(79,84122639835188),(80,9445746394417134674113),(81,10000326709),(88,55531847295029),(89,38386567905509370245709848),(90,106115557154868),(93,418877650191630380),(95,55531981414425),(98,6510231572),(101,267426484357400283168182239276),(102,1040453574210543748),(103,999917328065290387),(104,1044961011993845785),(105,55313042215817147497242694),(107,118209782366343),(110,794718),(115,30238717452295),(117,9187455935386055524416),(118,35738154639377),(121,118757994471572),(124,490941842641600558),(128,7010614031154278482062),(130,30225543850852327656562692),(131,827444),(133,591804860204249767501827850386),(135,1751960735435259980),(143,1153027620231135377),(145,1153061709051338971),(148,4685909896119057547270),(149,122105234316143551899140102),(150,1819524072808554528),(151,69823350947893),(153,11611185204),(154,9371986446866819063991),(155,9003056068993060806829),(156,11074052148),(157,15369281588),(158,572024229865324591),(159,846771847970201652),(160,860288146155643045),(161,972895729965277332),(162,67103352950371315500900405),(164,31131979925111422935310357),(165,10773348929249241931780),(167,2619698896935045136423),(168,3763527634444456501268),(169,29138736037893),(170,792729752691744903),(171,50581897388052),(174,1044962122311327879),(175,10847144912743133528070),(176,77077212210552893074104390),(177,1035932929870848134),(183,468430990793383983),(187,38386973832958183657906197),(188,220455974060076),(191,12685008949),(193,35737685041184),(195,33249297322492792345575440),(198,1098981675118133300),(199,1148544913069760644),(201,104465886789684),(202,17181909221),(203,125906699345972),(204,130307698565256),(205,69825968316486),(206,9408875429215923265689),(211,4685941425712012869679),(212,61026586763311),(213,1148536666665304214),(214,27807507699143587293077508),(215,255033179546553311831286497284),(217,12819341489),(218,12013690932),(219,3689763188792139022361),(220,468430989786751023),(221,77380661294731186580938902),(222,222852783929048800919285923860),(223,4686017989657678422053),(227,571989591826046982),(230,1153061707776221399),(235,1098976176620339252),(241,1031377647156338741),(242,12282388532),(243,12550823988),(244,1098981675118002228),(247,13355376662),(248,8187715629),(249,1008889885857587221),(250,2361467000100808409132),(255,414364154623983636),(257,103914923008052),(258,103365100077108),(259,106115557187636),(260,106115557072948),(261,16712114228),(262,1121520014555553928),(263,1121523865664823348),(265,16443547700),(270,16711983320),(271,9150620954450769625110),(273,6174728260),(276,1044941228032983092),(278,4026966021),(280,136904298946775),(281,100615582810128),(283,4685905389770248912958),(284,819738698689454101),(285,9445881502405955821775),(286,69826370822199),(287,36875558263498165526577196),(296,9408807865324162777241),(297,140200014716980),(298,1031422181135917108),(299,123709488218265),(300,1753209),(309,84122438541444),(310,4648867771589669011500),(311,124807187562548),(312,125904014696500),(313,140200686117036),(314,59380607868999),(317,972895729965277320),(318,38386863166019934989246508),(320,127005875159092),(321,9445881521099196784812),(322,9445881505701604622486),(323,53332622712849),(326,10805780576),(333,57179973722149),(336,140202162446388),(339,77380661425339424266764448),(343,1153058408234164276),(347,463918595878346759),(348,572024227247915055),(349,55528894136325),(350,125906363514932),(353,53332153065494),(356,125351305420853),(358,468430992605634639),(359,140754200338648),(360,98531291680774055686422596),(361,125904350240820),(364,7969961801733610037300),(367,66527232270388),(370,100616455241780),(371,631424984909501030225337253936),(374,1153061705292709940),(375,35737819275296),(376,31435834806080807165280260),(377,224306412503116),(379,1835229),(380,8486502182437828952214),(382,74961887187666913780105268),(383,1044961020584706100),(384,69825901289534),(386,69822679785517),(388,9445746397715736666272),(389,137999716352052),(393,405366852047486982),(394,57181383393316),(395,468430992672677956),(396,116009483796532),(398,69826371223656),(400,1153061707239350462),(401,84122639843380),(402,68010194893606654997430422),(403,1035946675980648595),(405,104465886683271),(406,8412399911279933227032),(407,29139474259987),(410,224306882363473),(411,468427692728123400),(413,495453140394188877),(416,19647369106213181461676036),(417,9408938480159858057268),(418,15034097808),(419,1026926275136864320),(424,2031830),(425,1044961014141427765),(427,57179302404103),(428,77379554463065167384600736),(429,117660630065216),(430,136353804714048),(435,9408961008055076266200),(436,4686022467965317193775),(437,66527836340321),(438,1153045214162182304),(439,1008923972396187744),(441,2878034382059611734060),(443,55313890842605731802030145),(444,1835101),(447,6913015887),(457,57179302330373),(458,6376087572),(459,10268852361),(460,32989308690452),(461,30226540078620597698338840),(462,127008694263961),(466,53332421566496),(472,3320783271319459479558),(474,999917328870719641),(481,1067465272879906868),(482,1787946645930016786),(484,60480388137039),(485,9408852906269715611783),(486,8302034750498168823961),(487,1819489987813892140),(490,123708950913159),(492,73752924623181821686546452),(493,572014334193565743),(496,3320765255821304053764),(501,6510190624),(507,9039940546092263465166),(508,5192918373956085552022920720220375),(509,69825901084719),(510,468418346409467921),(512,34088551882759),(516,6980149308),(517,549496334311759905),(518,57181383172149),(519,30829859164184106292781062),(521,59377990410260),(523,30240126844950),(527,1819489987679658030),(530,35737819324436),(536,8191322725117076307988),(537,140204444491991),(538,6174507028),(539,5071206587893929989214439466221718),(540,30238247649287),(542,3542202751401069215764),(546,1908823),(549,9408915964910768808070),(550,7248601189),(554,8121016421),(563,616562149832808971448243331276),(575,77078245408419437501218966),(581,9408884439714182652111),(616,8412724161109134155829),(618,1103503968993730758),(627,8191327264454120013844),(631,454899300049502253),(642,468418346275250181),(645,1153058410180911319),(648,8191250689517230866567),(661,213856219611140),(662,8560325178182092259462),(663,216055242866692),(664,218254735982601),(666,213858904293420),(667,222652312633348),(668,3318039),(669,224851335888900),(673,141302278127737),(674,1076464776828543126),(675,3186967),(677,3252503),(678,35737819324452),(679,3320765255823988736044),(680,468430990793498671),(685,3318049),(686,3350817),(688,3219749),(691,3350821),(692,3186983),(693,14905541203348301398060),(695,3763342978061292322820),(696,572010484829003801),(697,35738087759897),(698,213861052039244),(699,217707194990636),(700,30225359338372845508173830),(701,222105241501740),(702,224854020571180),(704,77),(705,222657145061452),(706,4095641104608263618604),(707,827489),(708,495453137709432877),(709,83569393803297),(710,4538191810746502094868),(711,1842001386330562566),(712,3252551),(713,3318087),(715,79171347292193),(716,217709342736460),(717,3318111),(719,1787958190802116614),(720,123705863905344),(722,1153027619224346784),(723,50582769532934),(724,1044962122311188663),(725,32989040254996),(727,3173110225794890932244),(728,6778527761),(729,999917328870719671),(732,69825498570814),(734,4021660453186738208774),(737,1148541614467260563),(738,999917878962077875),(755,963875881494577216),(756,794656),(757,25994192765706785414881286),(758,218256615055366),(759,495453140528062471),(760,6174179347),(761,6174449683),(766,126457864577158),(782,1787959290783539220),(788,56631157776466),(790,8523595838),(791,991319),(792,9445746394417134698689),(793,4021845114513342382084),(794,32989308690457),(795,32989040255001),(797,9187491980683735875782),(798,3689546993467687747588),(800,391843406298685460),(801,69827176489022),(802,1153061708313116883),(804,123709488152729),(805,34088551882774),(806,1148536116573946006),(808,222652782518278),(811,1013428673683046536),(812,69827176489054),(813,69825901404257),(814,544996034964226096),(815,140200014823574),(817,140200014921878),(818,8523726942),(821,8523726910),(822,69825968332848),(823,10773348934747202953260),(825,9445602248436826824805),(826,3172948079714691497988),(827,12953534641),(828,30240126828564),(829,9408852905718818726041),(830,100617260548159),(831,136904567431321),(832,69825901404198),(833,69825901346878),(838,118210453495986),(840,69825498669118),(841,116010759012502),(845,572014334193483838),(846,55531511750709),(847,8523579452),(848,1044962122512515238),(849,8188076092),(850,69825162911797),(851,3837386691972967055367),(854,118209782268051),(857,67077457584181),(858,6980149268),(859,32989040255012),(860,247727118711201797),(865,9408965508355497320620),(867,34088551882790),(868,6778650694),(873,1121530462735098049),(874,571992890495377446),(875,6644334612),(877,1148555359906676919),(879,6510329888),(881,125357211033664),(886,6510313504),(887,53332488495129),(888,9408965501208202059959),(890,140204578291884),(892,8187813933),(894,6778748948),(896,8523653212),(900,35737819324441),(901,69825498456117),(903,55531511652377),(904,7248551956),(906,125356539945014),(912,6174695484),(913,127006076666023),(919,50581897388057),(921,6510116924),(924,29140413874201),(925,105559626096665),(927,69825297104947),(930,53332152852505),(931,69825901371479),(937,69825901289510),(941,999887088206897294),(945,972865490711134341),(948,56631157776406),(949,9445602263833748177041),(950,1148544911525994674),(953,1044962122310688903),(956,57179168186376),(961,9408852906269715611798),(963,1148555358832672879),(964,1153061706769375392),(965,6912925718),(967,10805051408),(968,140200014921881),(972,57181114761224),(974,37387422310420),(975,1787959290313760772),(978,3173083187703512612868),(980,34088551653395),(982,6510305348),(985,572016533284118608),(992,1004420927289540672),(993,468430992672219143),(994,468430992672809039),(996,69825297129531),(997,224306882388046),(998,69826370846779),(1000,12684615772),(1001,745540),(1002,1824027674583752780),(1007,9445881521098660233422),(1008,8523669566),(1010,468427692862636064),(1012,463906499438460975),(1014,2089231806845254059076751080964100),(1021,131407076188294),(1023,6510329948),(1024,8523669598),(1035,9408965514402811355326),(1036,6778667028),(1041,3689610048812018343940),(1046,1121523865665151129),(1047,69825901109303),(1049,8191327264457945718919),(1051,1130525566757953671),(1053,571992890495352854),(1060,7969961801733610045576),(1061,69521425955105635693084806),(1062,3320765251975362289670),(1068,968379483134885942),(1069,972861642218995745),(1075,38386715538020300621275180),(1078,140202833797313),(1079,224853684822022),(1080,140200014823577),(1085,50581092057133),(1086,16040902799),(1091,1148554810553540761),(1094,1148554810553598177),(1095,6510272532),(1103,972865490711117957),(1104,454892702778163205),(1107,56630687752217),(1110,6644531220),(1117,1076457079710187656),(1121,490935244430671878),(1122,9408852905719624155286),(1123,57179973738535),(1125,84023517582450822507331602),(1130,130857387729079),(1132,60480119644208),(1133,572013781216305199),(1141,1783478785128718412),(1145,69825498636350),(1146,29138736037896),(1151,7969961814378463568008),(1153,8191327264456335212694),(1159,968378385771577497),(1160,118210252169382),(1163,53330676457497),(1164,884827),(1166,126457663250599),(1169,4685941425714160394265),(1172,118210453495974),(1176,572024229798355023),(1177,55529364168729),(1178,122408203811973330150506500),(1179,55529699713049),(1183,69826370871355),(1186,4362584109),(1187,60480119504941),(1188,468422195371114503),(1189,3763397025106856566790),(1191,57180980633668),(1195,468430992672546863),(1196,468418345805676589),(1201,745532),(1204,572024230267854903),(1211,161085299392611),(1212,7248289851),(1220,10200981525),(1222,123314270960358154520010800),(1227,106113677860960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2686300,get4 s2686300 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2686300 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14fc4a7828700a5 0x2442f6852f0b32 0x1f9414a84a080a7 0xb8c319879d0636) (w 0x14a143c457067a 0x115c3d68287012e 0xcf4171802d08d6 0x26415d405388ae)) (q (w 0xaee2788362850f 0xc0218dc1390409 0x464005430184c6 0xda613483688017) (w 0x117c031872305fd 0x1056131812e85ff 0x106e05380ab0a55 0x105c47a802b02bd))) (q (q (w 0x52c2af85690836 0x9a4182856a8297 0x117c11482fe82bf 0x10fc22584408453) (w 0x106e31785f685ff 0x227a210c1d90295 0x192213c387024e 0x147415740658232)) (q (w 0x27c21385dc8233 0xb6400642af8bb6 0xabc2ee8387024e 0x15c07b42af8bb6) (w 0x31c2ee8127070e 0x75a093c5db055e 0x4fa0dac09d036a 0x22ec28c413f8412)))) (q (q (q (w 0xc2c1ba80550546 0x17444f831b04e6 0x31c006813f0272 0xb6a09cc2ed017a) (w 0x14641c1848d091e 0xe7c12882fa827f 0x11d418783dd027e 0x82402a829f00c2)) (q (w 0x2241aa83e3068a 0x9cc1524061801a 0x184102813302ce 0x17c0068271057e) (w 0x4e4077805700ba 0x1861f182ed05ee 0x79c1a184370809 0x21f4022408989d2))) (q (q (w 0x22425f837102ba 0x5940b484e90a32 0x1242022c1e7031a 0x12dc1c182d505ae) (w 0x13a41ee8519008a 0xa9433b81cb00c6 0x80c1518154808b 0x3dc13f804500aa)) (q (w 0x27400680c700ae 0x1161768061013e 0x114030c10d0bd1 0x1a2022c5db024e) (w 0x13342918677040e 0x184156406387c6 0x90434f85e480c3 0x148c1d5806300c2))))) (q (q (q (q (w 0x49c02284cd07c6 0x1863b1826a808b 0x46c061827b05b2 0x1c0430f40638712) (w 0x176c02280630c4e 0x2261c4821c80c7 0x46c03485a500a9 0x148c1cb822905fa)) (q (w 0x18c169813b0112 0xeac2ed812707c6 0x4642f14055824e 0x11602285db00aa) (w 0x20cc03388370fbd 0x18e04f831a80ab 0x34a004c4510011 0x112033c47b058e))) (q (q (w 0x112034c5e30c5e 0x742f040458012 0x116022806901a7 0x1a628e82a7102d) (w 0x18a41db811b04fe 0x177a069c0d30696 0x4662f085e50ce6 0x49e2f087470bc9)) (q (w 0x462099c0d3003a 0x4cc4cb80d3003a 0x177441684630a42 0xc9c03040d38266) (w 0x7408d80c304f6 0x2f419340618712 0x176a05ec389003a 0x1f32030c0d300c2)))) (q (q (q (w 0x11bc3d940d38456 0x4ce00e86108233 0x4e6228845b0c45 0x223209fc2530b15) (w 0x17440aac20b088a 0x172c06a85c90c5e 0x94c1458193027e 0x5760f28662827f)) (q (w 0x3542ed815506a1 0x4fc089815d0bba 0x5562c585dc827f 0x3040f280370449) (w 0xdc1068350806f 0xd4201bc3d504ae 0xc8c002838b070e 0x165c2ee4005806e))) (q (q (w 0x43404f80ef00b2 0x177201bc0c1000a 0x4a43164005800a 0x9c045819304b6) (w 0x2742f2800d0756 0x9e01b80c1027e 0x1401381150465 0x9e0f280d6800b)) (q (w 0xde0c980d504b1 0x35412d82810135 0x4fc2f2803704b2 0x178400485da806f) (w 0x1a042ef4009803a 0xe14172821d028e 0x17942f0800901aa 0x55401b85e3003a)))))) (q (q (q (q (q (w 0xba2002c005027e 0x1f0c07240098a62 0xac42cc85a70a62 0xd8c1ca837f069e) (w 0xde22d88ad06be 0x159c437812b0cdd 0x9d43e585830a9e 0xea43cc82e3005a)) (q (w 0x71424e81a30746 0x45a02cc33d0946 0x18cc226409b8ab6 0x35e061864c813b) (w 0x1f7a08ac51b0245 0x11640414123803a 0x4a622b84088107 0x52095c4dd0571))) (q (q (w 0x11241bb4015812a 0x4fe04b85ea812b 0xc5439981f70df9 0x24ca0aec2b30756) (w 0x25c159844d0576 0x174356800c82cb 0x157c001813082cf 0x92429c8535016e)) (q (w 0x7ec0fe841f0486 0x85403c8217029a 0xf41da40b783b2 0xf7423f81090976) (w 0x63623e83c882d3 0x3920c9c05f01ed 0xe02018c02d0062 0x27c12a41a385f2)))) (q (q (q (w 0x59e0ad8166813f 0x89c112814102e5 0x7b40ac800c8283 0x16620ebc6630cbe) (w 0x6433c41e7831a 0x91c1cc40198036 0x5060a081708037 0x7de11081b302d9)) (q (w 0xe02101c26507f5 0x18f2103c2db0722 0xf2c4254209856a 0x4dc0c0420b87a2) (w 0x12cc27482fb091a 0x100c28a83210a2e 0x8360ea82aa826f 0x70403a803500e1))) (q (q (w 0xd623c887d0cba 0x81a038c67d0531 0xe0426183290086 0xf74145837d0db6) (w 0x2c40f1860e8087 0x179c22d80010756 0x78e2ee807588b6 0xf7414580d50375)) (q (w 0xdba0ddc5d70a86 0x1d622d81bb00ea 0x179c00285e906dd 0x116c2eb80750376) (w 0xa1c18b809c80eb 0x1fa405b83ff0566 0x256204ec07903b2 0xeac1cd40b7830a))))) (q (q (q (q (w 0xd9406c80b18162 0x78c2ee80750bb2 0x5cc09d84648377 0x2c0b1416b82d6) (w 0xd40e8851702d6 0xa142f0859700be 0xfbc1db810d0186 0xeac266833d01ba)) (q (w 0x176c10884cd0a52 0x1d40dd845b0002 0xf432280d68017 0x5f407f810310fa) (w 0x84c09d8285036a 0xb7c1f78605021a 0x30c29481cd0756 0x2c2f3833d0f82))) (q (q (w 0x6ec22d84fb099a 0x5541f7400b8bba 0x176400583ab067a 0x20dc3fd837a8017) (w 0xd628a85170976 0x1a9a005c00b0bb9 0x24d40d7405f894a 0xa6412e83cf020a)) (q (w 0x1d62a6824b0306 0x22c08683110379 0x1a4c07a80f7123a 0x160433d80c9079a) (w 0xf4412589630bae 0x35e2e18397070e 0x22c03a810d1091 0x35c2f084250122)))) (q (q (q (w 0x8b42e18387072e 0x1d600582590496 0x35e1c385a111fd 0xe1c2d5808b1091) (w 0x43c2af40f5872e 0x13c400c81310b0a 0xd7c1b08679074e 0x1e0c07883490116)) (q (w 0x170c1cb8455070e 0x3c6123824f0b02 0x157c2f681310cf1 0x53400785350aee) (w 0x105c325800d034a 0x91c07880a5018e 0x17d42d080f5049e 0x170c22a839701ae))) (q (q (w 0x133403a835d0c0e 0x15d203ac45b0016 0x35e098855f06fe 0x8041d7818b095a) (w 0x25c397841303f6 0x92c4b1822d0b82 0xacc0b2832c81e3 0x3c612580f1080e)) (q (w 0xccc0e184850941 0x4c42af85750a6a 0x15cc20982010316 0x173c0948581012e) (w 0x8b4078824b12c6 0x3c622d80750496 0x12a425681f101ad 0x8b44b181fb0402))))))) (q (q (q (q (q (q (w 0x13c445640d78b02 0x10b207ac37f031a 0x67c0b782dd0dae 0x2ec2c280cb093a) (w 0x3d40db83a709e2 0x160400d80d7049e 0x181c2e3809708aa 0x1d622d807501e2)) (q (w 0x95c1ea85fd07e9 0xe1c1f1828d0c92 0x22c18c820a81af 0xe841d9843505ea) (w 0xe1c2ef813b01ae 0x3da078c3d1033a 0x31c02b805507e2 0x90403180d7001a))) (q (q (w 0x170c1c3845501e2 0x2c03a85e107a2 0x12ec01e88c480ab 0x18e1e8847f0212) (w 0x155417582b5000d 0x126c10b80fb01be 0x13844bc81df045e 0x22003c7a912c6)) (q (w 0x260dc8577058a 0x16141b983330941 0x86206bc58112c6 0x12a40b0849f0852) (w 0x96c06b86f908e2 0x2206fc26104ba 0x6341d840098666 0x36c05580a7094e)))) (q (q (q (w 0x35c06f86f908e2 0x98412e8963053a 0x1c24b85ee8157 0x241b9400792f2) (w 0xa644a28581000e 0x1e14b81c30f52 0xf3c073865101c5 0x18c0e28293014a)) (q (w 0x175c003825b0156 0x3b42db81210542 0x170422d83d10bc2 0x2615085d6800f) (w 0xf3c2bb86510c39 0x18e130829101ce 0x15ec2bb86510789 0x32a055c2ef01ce))) (q (q (w 0x3d446185a71232 0x52410d40cb8872 0x2ac14a80cb01b6 0x93412280630f52) (w 0x1c22d80090bc2 0x1d400580550b82 0xbea003c5d904b2 0x16f40f340098612)) (q (w 0x258c2d580910bda 0x17c351400b83b2 0x5a2005c1d90016 0x1c08d827f0186) (w 0x35425e804280ab 0xe4400385d70d1a 0x1b2021c4cd00aa 0x1c44456839501ea))))) (q (q (q (q (w 0x6a42f7405f8756 0x1e40d7867504da 0x91c02f80910132 0x21ec06e85810016) (w 0xfa2005c1d90756 0x6dc45683310f8a 0x57443d800b012e 0x2ea005c1d90756)) (q (w 0x93c2d380cb0372 0x18dc00d843901ea 0x2e00585cb03e6 0xc4c0f4824112c5) (w 0xb2c16284d50b8a 0x3843cc82e90582 0xedc01b808b011e 0xeac19e80dd0dda))) (q (q (w 0x13ec00585dd0b82 0x13341c88365051e 0x116c02a80430bc2 0xf7401a400b800e) (w 0x13a433b403584fe 0x1de2021c5150552 0x9fc021404d809a 0x2a021c24100a2)) (q (w 0x1e1a003c00710da 0x73c0e588d90dea 0x19e2005c2a50382 0x643cc80130022) (w 0x1e00382588023 0x4e1d587210189 0x19e400d824f1045 0x16404140518b56)))) (q (q (q (w 0xa1c3cc805380a6 0x17d42fc85fb0e2a 0x2441a0807880ab 0x1b242188799005a) (w 0x13bc1b280110566 0x2c40ae8604805b 0x166223845f06ca 0x111c02c84d10c05)) (q (w 0x14c175405988be 0x14e008833d0566 0x17e2e385cb0b9a 0x111c22f805900a9) (w 0x1b1c463805080ab 0x14a409b825b00f2 0x101c266833d0022 0x122c2eb836507ba))) (q (q (w 0x116c00380550806 0xcf40ec802c80a3 0xf7402f80c30bbe 0x175c02885d908b6) (w 0x3c0c7402d8bba 0x18c1ee814480a3 0x18dc0c485731032 0x14421080970cf2)) (q (w 0x108c26680d90722 0x2fc22d8347000e 0x175c0288421080e 0x133401680d90722) (w 0xd4a016c0070846 0x183a028c00708be 0x14422d800100a6 0xd6c01685dd0836)))))) (q (q (q (q (q (w 0x59c0a0402d805a 0x100c040815b0192 0x14e2e0805188be 0x6aa02ac0c90cbd) (w 0xcf436482c101aa 0x14c02a83910b9a 0x166003815b099a 0x56c02c80550b95)) (q (w 0x34202ac02d000e 0x17e003805988be 0xd3c04b88190bbd 0x5410883650f4a) (w 0x44c07480e30052 0x116c268805f012e 0x2164481401580be 0x3641c880150f82))) (q (q (w 0x84427d84cd00aa 0x56003802d02b6 0xbfc3b980410281 0x56c201845f0d42) (w 0x443885c88053 0x183202ac15b08b6 0xd6c02a89170c5e 0x56003802d002a)) (q (w 0x54003839d0b81 0x1c2420685fa802b 0x1c00a805908b6 0x14a00ac2590bb2) (w 0xb600a800700b2 0x1764016845b0591 0xa60148006805b 0x116c014840d0c1d)))) (q (q (q (w 0x18bc00a802d06ba 0x56c4884015899a 0x5400385d704f2 0x4419e82f08053) (w 0x6b40d082e6805b 0x4c35b84db00f2 0xd9400582410d46 0x3741db801103b2)) (q (w 0x116c19e83ef021a 0x17c4016400b8756 0x116c3638401027e 0x4412d800a8023) (w 0xd9400a80070846 0x212005c0290756 0x2c2ee40118566 0x1db426085a88017))) (q (q (w 0x11a400c814a8027 0xeac04b871106c6 0x11a4041402983b2 0x111c22f80010c1e) (w 0x4c02082fe805b 0x13040ad8279044e 0x1c20d802d0eda 0x16a2009c3ab002a)) (q (w 0x130422380a503de 0x56c3b68001044e 0x4c2fc860d04f2 0x4e0058015000e) (w 0x223c08d808b01e5 0x1774266838d0bb6 0xa601485c8805b 0x54430640418c5e))))) (q (q (q (q (w 0xb402085cb03e6 0x1c211800b0026 0x12f4378400b802a 0x9fc09b40138eda) (w 0x100c22f802d8916 0x8e422d86b50bf6 0xe7400983d10a3e 0x1c00a800b04b2)) (q (w 0x10600885cc8027 0x10e04b80430c6d 0xf44009845f0082 0x2c12c839d0a3e) (w 0xb2029c007002a 0xf441ce80410806 0xf4400980430a3e 0x5400582590a3e))) (q (q (w 0xf0a005c053000e 0x106420e8025061a 0x100c22f813b0426 0x1e003800b0027) (w 0x2c00381070bbd 0xa242a286c2800f 0xf64388400b82f6 0x9bc01240158756)) (q (w 0xf428882da804b 0x1063cf8416805b 0x10e0ad8277121d 0xe5c17482c1019d) (w 0x3240774047808e 0x15600385e480a7 0x2740d4840f0b55 0x98c017850700f2)))) (q (q (q (w 0x76441d80b30daa 0x11c029402f8f92 0x1bc1588798808f 0x251c250818710ce) (w 0x14ba029c26704d2 0x1e42a483630032 0x17cc0ec84011196 0xd8c37e820880b3)) (q (w 0x1634283405f8be6 0x1c2c02a40638a02 0x1b8c028860680db 0x16fc03282da80a3) (w 0x10bc028804304ee 0xb0417480490056 0xd8c2d383490b66 0x22c05188ad06be))) (q (q (w 0x139a015c0d5008e 0x35401583911312 0xedc08683e3099a 0xf941f385d70782) (w 0x3742f4805500da 0xbc1f280588057 0xd9408985e504c6 0xbe01585e9000e)) (q (w 0xeec1e083e700a5 0x1541d5805909fe 0xd942f4802b005e 0x17a017c3ab0ffe) (w 0x1ce41d584390312 0x76401780970c6e 0x56c494402b8056 0xae22d802a805f)))))))) (q (q (q (q (q (q (q (w 0xe02021c55d05e5 0x48a016c325005a 0xf441f9823b07f2 0xe1400e851b022a) (w 0x87404a85de808f 0x179441785d701aa 0x17741c280470bc2 0x178c00e83ab0742)) (q (w 0x1260928192808f 0x1412028c65b0b99 0xb141e34053856a 0xfcc18f83f680b3) (w 0x12dc1c2801d0c76 0x178c290850b07a6 0x11c2ec83a106f2 0x17e1c2821c808f))) (q (q (w 0x196123824f0aed 0x175a036c26300f1 0xa9407c827711b6 0x4c40ff8241048e) (w 0xeec3ea84710aca 0x4643d981d51262 0x16dc37e84dd1002 0x1bb4086873b0222)) (q (w 0xcf42f0845100a6 0x178c02385c1003a 0xe142ee898900df 0x1e2203ac5e50bc6) (w 0x1bb439d810d0a3a 0x20602385e300ea 0x171a041c51d0329 0x1734231808306a6)))) (q (q (q (w 0x1d42f180810b0e 0x20c39780ea8103 0x172c0f986fd0c2e 0xe1402383650102) (w 0x177a03ac0750bc6 0x1892040c5e50cb6 0x178c04b801d00de 0x178c03a821d0102)) (q (w 0x173c02885d280df 0x178c00e821d00de 0x1d410e405180ea 0x147401a406f8bc6) (w 0x14403a85e3003a 0x171a01ac04700e6 0x1bc04340518d3a 0x7cc37e4035806a))) (q (q (w 0x1814380860a80df 0x1a9434e86208103 0x87430b40858102 0x119a043c61b0e02) (w 0xd9402d86310142 0x16e38085210462 0x16c047c70f0c41 0x16e369821d096e)) (q (w 0x204125869f011d 0x16e043805b043a 0x174c380821d0b99 0xd403a804700b6) (w 0x1cbc301405b8bc6 0x118c263808306ce 0x10cc03786168103 0x1442e6406f8102))))) (q (q (q (q (w 0x146c01082cf0da6 0x16c00e806f0b96 0xd403a85e3008e 0xfbc061885a8043) (w 0xcf405e83970712 0x180c34e8616806b 0x2240308047006a 0x21201ac0210bc6)) (q (w 0x221a028c08900c2 0x1441e8851b003e 0xe2400e8047006a 0x46200fc0210bc6) (w 0x861dd87d5066a 0xd626e81f50c85 0x2342c785311291 0xb0c475864105e6))) (q (q (w 0xeb4057833d07ca 0x163c07140478772 0xb0c17482f30096 0x1461638113074a) (w 0x176a02dc4511245 0x178c00e801f024e 0x11c1f7406f8bba 0x1144057833d0ed2)) (q (w 0x832023c01d0bc2 0x44428e85b704fe 0x11e023810d0e76 0xedc03483fd0f1d) (w 0x1144163833d07da 0x9e4147801d0bc2 0xf8203ac0470bae 0x2b40eb800f059a)))) (q (q (q (w 0xfac02880a50152 0xcf41d280750bb2 0x175c00e85e108a2 0x178c00f85db008e) (w 0x8d4248828280a3 0x47c0bf83df03a6 0x16dc3b580690556 0x1cec088851d04f2)) (q (w 0x11c2eb8051021a 0x7c2ed85e3003a 0xef415b884c808f 0xd2c11181570772) (w 0x742f083ab0ffe 0x1462e080610bb2 0x7b4005810b0db5 0xa2c06084bd03d6))) (q (q (w 0x37400e83b70f22 0x11c2e080510bae 0x1bc2f1801f0bb6 0x1ad42ef400b8bba) (w 0x742f08451032a 0x178c03089890a42 0xe2c1b68008808f 0x18dc2e0811d07ae)) (q (w 0x20bc2f281150a36 0x1764125801d0bc2 0x223403385e48013 0x24dc2ef84c708c6) (w 0x14600e85e108a2 0x2942d880490b6d 0xe2c10e85df0f16 0x742f080510b82)))))) (q (q (q (q (q (w 0x7c2ed80090bae 0x2c02385d90bc6 0x2e3a2861a8013 0x10200fc17702a1) (w 0xda403280419296 0x22840c484dd048e 0x11e0ec843903fa 0xa2020c0410aed)) (q (w 0x7e004802b003e 0xac00f800b0c29 0xd3413e400b8012 0x3341b08339076e) (w 0x1084007801900a6 0x1ce4023860d0312 0x186422d862f0c6e 0x764005861b03e6))) (q (q (w 0x2e00484cd0722 0x172c000802b0b91 0x6004800b08b6 0x24005c02b04b1) (w 0x6a40dc88d8801f 0x6fa00fc00908a6 0x5c04687ed0316 0x240ec86b703f6)) (q (w 0xc7427880368053 0x11ec11e80291002 0x240ec8453034e 0x7640d385770b3e) (w 0x11ec11e84530bde 0x6142c4402b8012 0x69c11e80290056 0x764007861b08f6)))) (q (q (q (w 0xa6004800108a6 0x15ec2be80211001 0x11ec00f8947047a 0xa42e585d3067a) (w 0x6004800108a6 0x39417480310171 0x77439f8531077e 0x7e2a5833d03f6)) (q (w 0x1e6408881c91319 0x7c0468531066e 0x15fc34885b90b06 0x15ec2be853503ea) (w 0x8631a801f8aee 0x14ec2bc833b05e5 0x7ec04681f9002e 0x8426e813c802f))) (q (q (w 0x23542eb4021867a 0x1042014c5e10bbe 0x7e4256802908da 0x844a384790536) (w 0x8fc1684021867a 0x7d42c8869111e6 0x120426e824700ca 0xcf401080b70906)) (q (w 0x19ac09e81f48053 0x2dc01480d309ba 0x86000833d0042 0x82011c0230269) (w 0xb42010c00908b6 0x1dc1e085930606 0x1bbc2b886df025a 0x8422d8113067a))))) (q (q (q (q (w 0xba2010c5e50012 0x5a014c2cb0096 0x76c32c89310776 0x251c1ed801f09ca) (w 0x114c19e802908f6 0x34c01a40178012 0x11ec1ed8947002e 0x5e0048453067a)) (q (w 0x1b7c1b5830700ed 0x44c004847b0dde 0x401085e5002e 0x54a000c5c10bba) (w 0x2001c0030172 0x102000c009000e 0x39c35c8369038e 0x45a00bc4dd03e2))) (q (q (w 0x1042ad8019009a 0x116c00d84390af6 0x2426e8369060a 0xcc1ab809a803f) (w 0x105c10b856f02be 0x7c049808d01b6 0x76422d84dd06d2 0x175a00fc4150012)) (q (w 0x12c2010c5e1005e 0xcbc1a7813112ee 0x12c02787a503ba 0x25c00880e301d2) (w 0x5e00b84dd03e2 0x3442ec80230bfd 0x1884027845f0842 0x189404b801101d2)))) (q (q (q (w 0x7c0104017802e 0x41f180170bb2 0x97c3368372803f 0x4bc205812b0526) (w 0x13740f8801f0496 0x7e00b800908b6 0x1f4c08b83330085 0x108400c804d00a6)) (q (w 0x34430580230bfe 0x1604008862108be 0xf8c00b801f0c4a 0x964004800108b6) (w 0x138c02c40118012 0x11ec13189690d36 0x10ac0a7842c802f 0x7ec14886428033))) (q (q (w 0x5c00c84ad094a 0x15ec2cd845b00c6 0x25c23d8009127e 0xf6c1708550802f) (w 0x16bc125802b03ea 0x1f8422d801b01d2 0x25c00484dd03e2 0x151c00181308033)) (q (w 0x7f42ac85570ac2 0xcfc25682cb022e 0x7d41ed89570aa2 0x13740f887e10056) (w 0x6423d831d08d2 0xe004801b08b6 0x13740f88203002d 0x25c00140178032))))))) (q (q (q (q (q (w 0x41f185e5002e 0x1c00440018022 0x18bc00440018002 0x22000c5c10002) (w 0x1b4212400384b2 0x5e1a7807a8023 0x1784001839d0001 0x108c00580198bba)) (q (w 0x96c016400b8012 0xa3411b80c307a6 0x258c18383870742 0x92c35985f90d3e) (w 0xd9400580010022 0x10f2008c4dd0006 0x19ac3168079090e 0xb040d1825b0336))) (q (q (w 0x168432480c307a6 0x442fa8603070e 0xd9400780190002 0x2402a800b0006) (w 0x178422980088023 0xe5a004c0110016 0xf4c32b803d0eb6 0x177432481430186)) (q (w 0x408d80030016 0x661c385dc8023 0x3c00180010022 0xe41cb40098012) (w 0x400480c90016 0x3c2ee400b8006 0x2c14688fe8023 0xc00080090022)))) (q (q (q (w 0x40078019001e 0x9bc20c40018006 0x5c40d9832a8007 0x14b2004c15902da) (w 0xa005c00d00ba 0x5d410981910332 0x52001c0010276 0x4ec102826f0116)) (q (w 0x1a8c12080010426 0x1e00385e509ba 0x178a007c0250409 0x84c0074007800e) (w 0x409d84630002 0xfc0808180801f 0x5c40d981b10076 0x2c02b81750006))) (q (q (w 0x4ec231800f036a 0x1c086801d0426 0x162c001c5e90002 0x1f442e9400b8bd2) (w 0x171c1d58083001e 0xe003800b0006 0x1ca005c07f001d 0x20c2f2400f8756)) (q (w 0xc003800b001e 0x1e00082128007 0x83a005c00103c9 0x4035400f8002) (w 0x56000807c8023 0x4ea00cc001020d 0x4022401b8002 0x160008004803f))))) (q (q (q (q (w 0x65a010c0010369 0x415e40238002 0x9e0008026804b 0x27a014c0010169) (w 0x4009402b8002 0x14dc29883928003 0x2ec2bd8577058a 0xb600185dc8027)) (q (w 0x32017c38f0439 0xe042e280c70056 0xedc252842b0582 0xae23d86830a06) (w 0x192408e835904ad 0x13ec00f83870a4a 0xc62e084cd005a 0x188c13181390055))) (q (q (w 0xe1c04480210c12 0x174400d8007003e 0x4016805f0062 0x29c0f080168057) (w 0xe5401b801301fa 0x15542bd85ef0ca2 0x8f418e847102f2 0x1f84134847b0cca)) (q (w 0x4e2f0802b08b6 0x4c016805f0bc5 0x4cc30940138002 0xae0098258802f) (w 0x430483010c45 0x176c01585d1003e 0x410f401f8026 0xac30980af0696)))) (q (q (q (w 0x171a000c013003e 0x3aa00fc5cf105e 0x5e2668017105e 0x7c00b805b0bc1) (w 0x65410e800f0a42 0xc000801d08c6 0x154000c013005a 0x19fc2e9400f8bc6)) (q (w 0xc00385dd111a 0x229c312400388c6 0xb402f888d0c2a 0x3c00e84630006) (w 0x62eb8001000e 0x2c07180a500e1 0x9404580230482 0x32001c001000a))) (q (q (w 0x6c00380110042 0x9c2e080058002 0xa42ec400d8002 0x32007c0010046) (w 0x361a880038006 0x240028003005d 0x34011801b08c6 0x1d4c2f240058002)) (q (w 0x1444685e10bb6 0x3423181f7028e 0x5400580070006 0x3c00080230036) (w 0x190bbe 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h20 h28 h36 h42 h44 h58 h59 h62 h64 h78 h79 h92 h100 h106 h120 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u56 := (R (R (R Z3957 u14 14) u78 78) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2686300 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4069⟩,⟨(R u65 Z441 65),(R u79 Z1591 79),(R u56 Z2814 56),(R u65 Z441 65)⟩,⟨(R u79 Z771 79),(R u37 Z1908 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z771 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2221 u123 123),Z3546,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1389 u92 92) u123 123),Z2593,Z4147⟩,⟨(R (R Z507 u78 78) u106 106),Z1641,(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z507 u78 78) u106 106)⟩,⟨(R u79 Z812 79),(R u101 Z1986 101),Z3309,(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),Z2329,Z3753,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R Z2644 u123 123),(R u65 Z129 65)⟩,⟨(R u79 Z544 79),Z1765,(R u121 Z2943 121),(R u79 Z544 79)⟩,⟨Z927,(R u56 Z2031 56),Z3412,Z927⟩,⟨Z1182,Z2390,(R (R Z3918 u14 14) u78 78),Z1182⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1558,(R u84 Z2682 84),(R (R Z294 u69 69) u78 78)⟩,⟨Z576,(R u36 Z1825 36),(R u62 (R u57 Z3112 57) 62),Z576⟩,⟨Z982,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3489,Z982⟩,⟨(R u57 Z1251 57),Z2429,(R (R Z3954 u14 14) u78 78),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1337 u92 92),Z2547,Z4076⟩,⟨Z455,Z1597,Z2824,Z455⟩,⟨(R u79 Z775 79),(R u101 Z1933 101),Z3239,(R u79 Z775 79)⟩,⟨(R u21 Z1081 21),Z2259,Z3609,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1393 u123 123),Z2613,(R u1 Z90 1)⟩,⟨Z516,Z1656,(R u57 Z2925 57),Z516⟩,⟨Z883,(R u101 Z1996 101),(R (R Z3316 u120 120) u126 126),Z883⟩,⟨(R u21 Z1142 21),(R u42 Z2340 42),Z3769,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1511,(R u56 Z2648 56),(R u36 Z148 36)⟩,⟨Z548,(R u36 Z1774 36),(R u121 Z2976 121),Z548⟩,⟨Z954,Z2064,Z3424,Z954⟩,⟨(R Z1203 u20 20),(R Z2406 u15 15),Z3930,(R Z1203 u20 20)⟩⟩,⟨⟨(R u79 Z344 79),Z1571,(R u62 (R u56 Z2764 56) 62),(R u79 Z344 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z3144 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1028 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3498,(R u84 Z1028 84)⟩,⟨(R u121 Z1271 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4035,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,(R (R Z2563 u58 58) u178 178),Z4126⟩,⟨(R u42 Z469 42),Z1609,(R (R Z2855 u117 117) u120 120),(R u42 Z469 42)⟩,⟨Z795,Z1958,(R Z3258 u123 123),Z795⟩,⟨(R u85 Z1104 85),(R (R Z2275 u100 100) u106 106),Z3645,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),(R (R Z2619 u59 59) u179 179),(R u1 Z103 1)⟩,⟨Z528,(R u42 (R u36 Z1723 36) 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z528⟩,⟨(R (R Z906 u17 17) u20 20),(R u36 Z2016 36),Z3321,(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1156 85),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3854,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1521 u14 14),(R u56 (R u36 Z2653 36) 56),(R u36 Z159 36)⟩,⟨(R u79 Z555 79),(R Z1791 u33 33),(R Z3099 u123 123),(R u79 Z555 79)⟩,⟨(R (R Z959 u17 17) u20 20),(R u57 Z2080 57),Z3430,(R (R Z959 u17 17) u20 20)⟩,⟨(R u84 Z1220 84),Z2414,Z3937,(R u84 Z1220 84)⟩⟩,⟨⟨Z400,(R u79 Z1582 79),(R u62 (R u56 Z2768 56) 62),Z400⟩,⟨Z613,(R u37 Z1879 37),(R u62 Z3178 62),Z613⟩,⟨(R (R u84 Z1039 84) u92 92),Z2198,Z3506,(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1282 u81 81),Z2477,Z4043,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2589,Z4134⟩,⟨(R u42 Z479 42),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u56 Z2871 56),(R u42 Z479 42)⟩,⟨(R u79 Z808 79),(R u37 Z1969 37),(R Z3263 u123 123),(R u79 Z808 79)⟩,⟨(R u85 Z1109 85),(R u37 Z2291 37),Z3665,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1487 85),Z2636,(R u65 Z118 65)⟩,⟨(R Z538 u15 15),(R u42 Z1730 42),(R u121 Z2934 121),(R Z538 u15 15)⟩,⟨(R u84 Z923 84),(R u56 (R u36 Z2023 36) 56),Z3326,(R u84 Z923 84)⟩,⟨(R u85 Z1167 85),Z2383,Z3902,(R u85 Z1167 85)⟩⟩,⟨⟨Z178,(R (R Z1551 u78 78) u126 126),(R u36 Z2661 36),Z178⟩,⟨Z565,(R (R Z1813 u97 97) u100 100),(R (R Z3103 u92 92) u123 123),Z565⟩,⟨(R u84 Z970 84),(R u42 Z2124 42),Z3470,(R u84 Z970 84)⟩,⟨(R u57 Z1239 57),Z2420,(R (R Z3946 u14 14) u78 78),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z414 1),Z1586,Z2806,(R u1 Z414 1)⟩,⟨(R Z617 u92 92),(R u101 Z1895 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z617 u92 92)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2214,Z3522,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2486,Z4056,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1331,(R u121 Z2516 121),Z4070⟩,⟨(R u65 Z447 65),Z1592,(R u56 Z2815 56),(R u65 Z447 65)⟩,⟨(R u79 Z772 79),(R u37 Z1910 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z772 79)⟩,⟨(R u21 Z1077 21),(R Z2222 u123 123),Z3560,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1390 u92 92) u123 123),Z2594,Z4151⟩,⟨(R (R Z510 u78 78) u106 106),Z1647,(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R Z510 u78 78) u106 106)⟩,⟨(R u79 Z813 79),(R u101 Z1987 101),(R (R Z3311 u120 120) u126 126),(R u79 Z813 79)⟩,⟨(R u21 Z1133 21),(R u42 Z2330 42),Z3755,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1501,(R Z2645 u123 123),(R u65 Z130 65)⟩,⟨(R u79 Z545 79),(R u36 Z1770 36),(R u121 Z2944 121),(R u79 Z545 79)⟩,⟨Z929,(R (R Z2058 u100 100) u120 120),Z3415,Z929⟩,⟨(R u56 Z1191 56),Z2394,Z3923,(R u56 Z1191 56)⟩⟩,⟨⟨(R u79 Z331 79),Z1560,(R u84 Z2688 84),(R u79 Z331 79)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z3117 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z988 u81 81),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3491,(R Z988 u81 81)⟩,⟨(R Z1256 u17 17),Z2435,(R (R Z3958 u14 14) u78 78),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1338 u92 92),Z2551,Z4078⟩,⟨Z459,(R u79 Z1598 79),Z2849,Z459⟩,⟨(R u79 Z776 79),(R u101 Z1935 101),Z3241,(R u79 Z776 79)⟩,⟨(R u21 Z1083 21),Z2268,Z3610,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1449 21),(R (R Z2615 u59 59) u179 179),(R u1 Z91 1)⟩,⟨Z520,(R Z1657 u92 92),(R u57 Z2926 57),Z520⟩,⟨Z901,(R u101 Z1997 101),Z3317,Z901⟩,⟨(R u21 Z1143 21),(R u62 (R u42 Z2341 42) 62),Z3773,(R u21 Z1143 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u62 Z1513 62),Z2649,(R u36 Z150 36)⟩,⟨(R u79 Z550 79),(R u36 Z1775 36),(R u121 Z2981 121),(R u79 Z550 79)⟩,⟨Z955,(R u57 (R u42 Z2067 42) 57),Z3425,Z955⟩,⟨(R u84 Z1213 84),Z2409,Z3931,(R u84 Z1213 84)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1574 u15 15),(R u56 Z2765 56),(R u79 Z346 79)⟩,⟨Z598,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z3155 u117 117) u126 126),Z598⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u121 Z1274 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4040,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1353,(R (R Z2565 u58 58) u178 178),Z4130⟩,⟨Z473,Z1614,(R (R Z2856 u117 117) u120 120),Z473⟩,⟨Z796,(R u37 Z1959 37),(R Z3259 u123 123),Z796⟩,⟨(R u85 Z1105 85),(R u37 Z2278 37),Z3649,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),Z2626,(R u1 Z104 1)⟩,⟨Z532,(R u42 (R u36 Z1726 36) 42),(R u121 Z2931 121),Z532⟩,⟨(R u84 Z920 84),(R u56 (R u36 Z2017 36) 56),Z3322,(R u84 Z920 84)⟩,⟨(R u85 Z1157 85),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3866,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z162 u20 20),Z1527,(R u36 Z2655 36),(R Z162 u20 20)⟩,⟨(R u79 Z556 79),Z1808,(R (R Z3100 u92 92) u123 123),(R u79 Z556 79)⟩,⟨(R u84 Z967 84),(R u121 Z2102 121),Z3443,(R u84 Z967 84)⟩,⟨Z1222,(R u79 Z2415 79),Z3939,Z1222⟩⟩,⟨⟨Z401,Z1583,Z2798,Z401⟩,⟨(R Z614 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R Z614 u92 92)⟩,⟨(R (R u84 Z1040 84) u92 92),Z2201,Z3517,(R (R u84 Z1040 84) u92 92)⟩,⟨Z1288,Z2482,Z4049,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2590,Z4140⟩,⟨(R Z480 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2875 56),(R Z480 u14 14)⟩,⟨(R u79 Z809 79),(R u37 Z1970 37),Z3296,(R u79 Z809 79)⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3668,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1488 85),Z2639,(R u65 Z126 65)⟩,⟨(R u79 Z539 79),(R u42 Z1732 42),(R u121 Z2940 121),(R u79 Z539 79)⟩,⟨(R u84 Z924 84),(R u56 Z2025 56),Z3327,(R u84 Z924 84)⟩,⟨(R u85 Z1168 85),Z2385,Z3903,(R u85 Z1168 85)⟩⟩,⟨⟨(R u84 Z179 84),Z1553,(R u56 (R u36 Z2664 36) 56),(R u84 Z179 84)⟩,⟨Z566,(R (R Z1814 u97 97) u100 100),Z3105,Z566⟩,⟨(R u84 Z971 84),(R u42 Z2135 42),Z3473,(R u84 Z971 84)⟩,⟨(R u57 Z1242 57),Z2425,(R (R Z3951 u14 14) u78 78),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z429 u137 137),(R u79 Z1587 79),(R u56 Z2811 56),(R Z429 u137 137)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3211,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1060 85),(R Z2217 u123 123),Z3524,(R u85 Z1060 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2487,Z4057,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1335 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4071⟩,⟨(R u65 Z449 65),(R u79 Z1595 79),(R u56 Z2816 56),(R u65 Z449 65)⟩,⟨(R u79 Z773 79),(R u37 Z1911 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z773 79)⟩,⟨(R u21 Z1078 21),Z2255,Z3603,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1391 u92 92) u123 123),Z2606,Z4153⟩,⟨Z512,(R Z1653 u92 92),(R u57 Z2923 57),Z512⟩,⟨Z821,(R u101 Z1988 101),(R (R Z3312 u120 120) u126 126),Z821⟩,⟨(R u21 Z1140 21),(R u62 Z2332 62),Z3756,(R u21 Z1140 21)⟩⟩,⟨⟨Z139,(R u62 Z1504 62),(R Z2646 u123 123),Z139⟩,⟨Z546,(R u36 Z1771 36),(R (R u121 Z2945 121) u123 123),Z546⟩,⟨(R Z934 u81 81),(R (R Z2062 u100 100) u120 120),Z3420,(R Z934 u81 81)⟩,⟨(R u56 Z1197 56),Z2399,Z3924,(R u56 Z1197 56)⟩⟩,⟨⟨(R u79 Z335 79),Z1562,(R (R Z2694 u100 100) u120 120),(R u79 Z335 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z3118 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1016 84),Z2170,Z3495,(R u84 Z1016 84)⟩,⟨(R u121 Z1265 121),Z2439,(R (R Z3960 u14 14) u78 78),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1339,Z2560,Z4124⟩,⟨Z462,(R u79 Z1599 79),Z2850,Z462⟩,⟨Z777,(R u101 Z1937 101),Z3245,Z777⟩,⟨(R u21 Z1085 21),(R (R Z2270 u100 100) u106 106),Z3612,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1458 21),(R (R Z2616 u59 59) u179 179),(R u1 Z92 1)⟩,⟨Z521,(R Z1658 u92 92),(R u57 Z2927 57),Z521⟩,⟨Z903,(R u101 Z1998 101),Z3318,Z903⟩,⟨(R u21 Z1144 21),(R u62 Z2343 62),Z3774,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z154 36),(R u62 Z1515 62),(R u36 Z2650 36),(R u36 Z154 36)⟩,⟨(R u79 Z551 79),Z1782,Z3052,(R u79 Z551 79)⟩,⟨Z956,(R u57 (R u42 Z2070 42) 57),Z3427,Z956⟩,⟨Z1216,Z2411,Z3932,Z1216⟩⟩,⟨⟨(R Z349 u69 69),(R Z1577 u15 15),(R u56 Z2766 56),(R Z349 u69 69)⟩,⟨Z600,(R u37 Z1873 37),(R u62 Z3166 62),Z600⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u121 Z1277 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4041,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2567 u58 58) u178 178),Z4132⟩,⟨(R u42 Z474 42),Z1620,(R u56 Z2862 56),(R u42 Z474 42)⟩,⟨Z797,(R u37 Z1960 37),(R Z3260 u123 123),Z797⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),Z3661,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1482 85),Z2630,(R u65 Z116 65)⟩,⟨(R Z533 u15 15),(R u42 (R u36 Z1727 36) 42),(R u121 Z2932 121),(R Z533 u15 15)⟩,⟨(R u84 Z921 84),(R u56 Z2019 56),Z3323,(R u84 Z921 84)⟩,⟨(R u85 Z1159 85),(R (R (R Z2381 u78 78) u106 106) u126 126),Z3868,(R u85 Z1159 85)⟩⟩,⟨⟨Z172,Z1537,(R u56 Z2658 56),Z172⟩,⟨(R u79 Z557 79),Z1809,(R (R Z3101 u92 92) u123 123),(R u79 Z557 79)⟩,⟨(R u84 Z968 84),(R u121 Z2106 121),Z3446,(R u84 Z968 84)⟩,⟨(R u84 Z1225 84),(R u79 Z2417 79),(R (R Z3944 u14 14) u78 78),(R u84 Z1225 84)⟩⟩,⟨⟨Z404,Z1584,(R (R (R Z2801 u117 117) u120 120) u126 126),Z404⟩,⟨(R Z615 u92 92),(R u101 Z1889 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z615 u92 92)⟩,⟨(R (R u84 Z1041 84) u92 92),Z2203,Z3519,(R (R u84 Z1041 84) u92 92)⟩,⟨Z1294,Z2483,Z4050,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1367 u59 59) u155 155),Z2591,Z4141⟩,⟨Z488,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R u56 Z2880 56) u64 64) u184 184),Z488⟩,⟨(R u79 Z810 79),(R u37 Z1972 37),Z3297,(R u79 Z810 79)⟩,⟨Z1129,(R u101 Z2320 101),Z3670,Z1129⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1490 85),(R Z2641 u123 123),(R u65 Z127 65)⟩,⟨Z542,(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z2941 121),Z542⟩,⟨(R u84 Z925 84),(R u56 (R u36 Z2028 36) 56),Z3328,(R u84 Z925 84)⟩,⟨(R u85 Z1170 85),Z2387,Z3910,(R u85 Z1170 85)⟩⟩,⟨⟨(R u84 Z181 84),Z1554,Z2675,(R u84 Z181 84)⟩,⟨Z567,(R u36 Z1819 36),(R u62 (R u57 Z3106 57) 62),Z567⟩,⟨(R u84 Z972 84),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3475,(R u84 Z972 84)⟩,⟨(R u57 Z1245 57),(R u79 Z2427 79),(R (R Z3952 u14 14) u78 78),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z434 65),Z1588,(R u56 Z2812 56),(R u65 Z434 65)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1906 37),Z3227,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1062 85),(R Z2219 u123 123),Z3525,(R u85 Z1062 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2488,Z4058,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1336 u92 92),Z2541,Z4072⟩,⟨(R u65 Z450 65),(R u79 Z1596 79),Z2823,(R u65 Z450 65)⟩,⟨(R u79 Z774 79),(R u37 Z1913 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z774 79)⟩,⟨(R u21 Z1080 21),Z2256,Z3608,(R u21 Z1080 21)⟩⟩,⟨⟨Z88,(R (R Z1392 u92 92) u123 123),Z2610,Z4166⟩,⟨Z515,(R Z1655 u92 92),(R u57 Z2924 57),Z515⟩,⟨Z822,(R u101 Z1995 101),(R (R Z3314 u120 120) u126 126),Z822⟩,⟨(R u21 Z1141 21),(R u62 (R u42 Z2335 42) 62),Z3757,(R u21 Z1141 21)⟩⟩,⟨⟨Z141,(R u62 Z1507 62),Z2647,Z141⟩,⟨Z547,(R u36 Z1773 36),(R u121 Z2974 121),Z547⟩,⟨Z936,(R (R Z2063 u100 100) u120 120),Z3422,Z936⟩,⟨(R u56 Z1202 56),(R Z2404 u15 15),Z3925,(R u56 Z1202 56)⟩⟩,⟨⟨(R u79 Z343 79),Z1566,Z2753,(R u79 Z343 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z3143 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1027 84),Z2188,Z3496,(R u84 Z1027 84)⟩,⟨(R u121 Z1268 121),Z2444,Z4034,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1340 u92 92),(R (R Z2562 u58 58) u178 178),Z4125⟩,⟨(R u42 Z463 42),Z1606,Z2852,(R u42 Z463 42)⟩,⟨Z794,Z1957,Z3246,Z794⟩,⟨(R u85 Z1103 85),(R (R Z2271 u100 100) u106 106),Z3613,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1470 u157 157),(R (R Z2618 u59 59) u179 179),(R u1 Z102 1)⟩,⟨Z522,Z1712,(R u57 Z2928 57),Z522⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z2000 101),Z3319,(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1154 u151 151),(R u62 (R u42 Z2346 42) 62),Z3823,(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 Z156 36),(R u62 Z1518 62),(R u56 Z2652 56),(R u36 Z156 36)⟩,⟨Z554,Z1785,Z3090,Z554⟩,⟨(R (R Z957 u17 17) u20 20),(R u57 (R u42 Z2074 42) 57),Z3428,(R (R Z957 u17 17) u20 20)⟩,⟨(R u84 Z1219 84),Z2413,Z3933,(R u84 Z1219 84)⟩⟩,⟨⟨Z370,Z1580,(R u62 (R u56 Z2767 56) 62),Z370⟩,⟨(R Z612 u92 92),(R u37 Z1875 37),(R u62 Z3168 62),(R Z612 u92 92)⟩,⟨(R u84 Z1038 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505,(R u84 Z1038 84)⟩,⟨(R u121 Z1280 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4042,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2588,Z4133⟩,⟨(R u42 Z475 42),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 Z2863 56),(R u42 Z475 42)⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1961 37),(R Z3262 u123 123),(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1107 85),(R u37 Z2290 37),Z3663,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1484 85),Z2632,(R u65 Z117 65)⟩,⟨(R Z534 u15 15),(R u42 Z1729 42),(R u121 Z2933 121),(R Z534 u15 15)⟩,⟨(R u84 Z922 84),(R u36 Z2022 36),Z3325,(R u84 Z922 84)⟩,⟨(R u85 Z1166 85),Z2382,(R (R Z3896 u14 14) u78 78),(R u85 Z1166 85)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1550 u78 78) u126 126),(R u56 (R u36 Z2659 36) 56),(R u84 Z175 84)⟩,⟨Z558,Z1811,(R (R Z3102 u92 92) u123 123),Z558⟩,⟨(R u84 Z969 84),(R (R Z2112 u97 97) u106 106),Z3469,(R u84 Z969 84)⟩,⟨Z1235,(R u79 Z2418 79),(R (R Z3945 u14 14) u78 78),Z1235⟩⟩,⟨⟨(R u1 Z408 1),(R u79 Z1585 79),(R (R (R Z2803 u117 117) u120 120) u126 126),(R u1 Z408 1)⟩,⟨(R Z616 u92 92),(R u101 Z1891 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R Z616 u92 92)⟩,⟨(R u21 Z1044 21),Z2205,Z3521,(R u21 Z1044 21)⟩,⟨Z1305,Z2484,Z4055,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1384,Z2592,Z4145⟩,⟨Z499,Z1636,(R (R (R u56 Z2881 56) u64 64) u184 184),Z499⟩,⟨(R u79 Z811 79),(R u101 Z1985 101),Z3300,(R u79 Z811 79)⟩,⟨(R u21 Z1130 21),(R u101 Z2322 101),Z3752,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1493 85),(R Z2642 u123 123),(R u65 Z128 65)⟩,⟨(R u79 Z543 79),(R (R (R Z1762 u97 97) u100 100) u106 106),(R u121 Z2942 121),(R u79 Z543 79)⟩,⟨Z926,(R u56 (R u36 Z2030 36) 56),Z3352,Z926⟩,⟨(R u85 Z1171 85),Z2388,Z3911,(R u85 Z1171 85)⟩⟩,⟨⟨(R u84 Z184 84),Z1557,(R u84 Z2677 84),(R u84 Z184 84)⟩,⟨Z570,(R u36 Z1822 36),(R u62 (R u57 Z3111 57) 62),Z570⟩,⟨Z980,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3488,Z980⟩,⟨(R u57 Z1248 57),(R u79 Z2428 79),(R (R Z3953 u14 14) u78 78),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z437 65),(R u79 Z1589 79),(R u56 Z2813 56),(R u65 Z437 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1907 37),Z3231,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1066 85),(R Z2220 u123 123),Z3545,(R u85 Z1066 85)⟩,⟨(R (R Z1313 u58 58) u154 154),(R u57 Z2490 57),Z4064,(R (R Z1313 u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
