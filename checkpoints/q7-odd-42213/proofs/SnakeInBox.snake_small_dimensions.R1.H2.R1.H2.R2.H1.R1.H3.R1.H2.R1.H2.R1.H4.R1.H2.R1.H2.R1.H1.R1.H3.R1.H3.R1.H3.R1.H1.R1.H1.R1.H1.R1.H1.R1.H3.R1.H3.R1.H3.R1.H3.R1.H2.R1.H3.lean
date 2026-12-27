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
private def s2721147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001443) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 7047094341) (lf 136904835899561)) (node (node (lf 684626317392527492) (lf 15301640259) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 123709085573265) (lf 16712114405)) (node (lf 47832446984211) (lf 104465887019158) (lf 6510321755) (lf 3227925)) (node (lf 999903581619536014) (lf 17114325179) (lf 141302345375905) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 12215189558) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 1925325) (lf 15906676909)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 6241804309) (lf 17114816731)) (node (lf 118209782145171) (lf 12550824091) (lf 123160135155916) (lf 3162407)) (node (lf 15100813465) (lf 141300197728433) (lf 55531981545509) (lf 125353990062096))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 119311441649815) (lf 69826371108926)) (node (lf 88520954929301) (lf 33538661785629) (lf 15101321435) (lf 3178813)) (node (lf 1859747) (lf 1859779) (lf 57731273252903) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 14966989007) (lf 1007667)) (node (lf 3556974613) (lf 846776247694688404) (lf 136354476007576) (lf 17248821441)) (node (lf 1270064576834265106) (lf 69823350956079) (lf 53332690051153) (lf 3244383)) (node (lf 8412526040113556504708) (lf 6912925767) (lf 1071984270166769830) (lf 15435874332)))) (node (node (node (node (lf 548871) (lf 15301640227) (lf 548871) (lf 548871)) (lf 8486322024707295297670) (lf 57179302821896) (lf 909419)) (node (node (lf 9887797121270329483268) (lf 1925187) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 15101206673) (lf 141303956283609)) (node (lf 10256777044238822162438) (lf 1531963) (lf 6241869853) (lf 3227927)) (node (lf 35736342732825) (lf 17114325167) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 4630585349) (lf 14362673238) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 1794243) (lf 69826438291535)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 5503483924) (lf 8255283293)) (node (lf 118209782145159) (lf 35738222026805) (lf 53332690034775) (lf 3326247)) (node (lf 106113677861009) (lf 1153027620231151776) (lf 486445941139456036) (lf 139647641436176))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 13758931085) (lf 16040730801)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 999917878962176198) (lf 1153061709118423230)) (node (lf 119307817394325) (lf 95507501207548606221221916) (lf 140202833862863) (lf 3350935)) (node (lf 10773132750418740527108) (lf 5167947781) (lf 495453140528414790) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 16040714439) (lf 67076786634802)) (node (lf 3556941829) (lf 9002857884217955877012) (lf 8255152219) (lf 3195139)) (node (lf 33537319477269) (lf 11732696719620923932718) (lf 53332622934096) (lf 3195235)) (node (lf 56628003266567) (lf 98531217821735768159698950) (lf 7047274597) (lf 17046683676)))) (node (node (node (node (lf 1204357) (lf 1925155) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 745549) (lf 1958123)) (node (node (lf 113809185431687) (lf 16644595832) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 745555) (lf 136905574121688)) (node (lf 10268893319) (lf 4228341811) (lf 6510321741) (lf 3195163)) (node (lf 53330676293661) (lf 35738221944865) (lf 6913040483) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 1376363) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 5436448837) (lf 13503584176538449985582)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 52232641372183) (lf 8188166204)) (node (lf 13745439023113) (lf 4094124085) (lf 69825498701903) (lf 3309867)) (node (lf 1335331) (lf 1597507) (lf 9003074085041039229124) (lf 11275534360))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 1695823) (lf 1153052362330144976)) (node (lf 29139004465171) (lf 29140480991253) (lf 999917328870719638) (lf 141304358969569)) (node (lf 7969714099905612644488) (lf 105565801365676) (lf 14967070935) (lf 3195211)) (node (lf 125905692598437) (lf 6778626117) (lf 495452590436827174) (lf 12080021532))) (node (node (node (lf 1677860873) (lf 12885778496) (lf 1677860873) (lf 1677860873)) (lf 4228243471) (lf 6510223439) (lf 2007219)) (node (lf 83572884127876) (lf 34638307581975) (lf 4501428942933745877018) (lf 3293443)) (node (lf 3394471143134332141580) (lf 106115691372719) (lf 141302345490649) (lf 3211625)) (node (lf 100617059377319) (lf 1035945575865442498) (lf 15638257893) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 12175328519692063703106) (lf 7315693645)) (node (node (lf 927837190414786694) (lf 125358687682646) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460911) (lf 6107586579) (lf 1007707)) (node (lf 118207768879239) (lf 16845873339) (lf 6241755165) (lf 3178789)) (node (lf 53330676293649) (lf 35738289045536) (lf 1876069) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 7315497029) (lf 17114718415)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 51682885550102) (lf 69827243532351)) (node (lf 17593863946260) (lf 4362575925) (lf 12913288357932669026382) (lf 3309873)) (node (lf 811043) (lf 811075) (lf 9003074083391570215076) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 6375989319) (lf 1153052362061512880)) (node (lf 29139004497941) (lf 29140413874196) (lf 136904298930329) (lf 141304358772929)) (node (lf 972865490711117960) (lf 35738356244535) (lf 17114587351) (lf 3178833)) (node (lf 99517413499013) (lf 125357547602052) (lf 131407143297191) (lf 1597468))) (node (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 53331750395921) (lf 1859795)) (node (lf 47830433718291) (lf 34088551759894) (lf 14832853147) (lf 3178761)) (node (lf 855771900466610318) (lf 140200686117039) (lf 141302345474257) (lf 3342701)) (node (lf 127005875314855) (lf 7047012421) (lf 15638257833) (lf 12886237248))))) (node (node (node (node (node (lf 155653) (lf 14362632278) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 5436383241) (lf 16712016041)) (node (node (lf 756683911430455428) (lf 15302418532) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226767) (lf 15101206733) (lf 16712114357)) (node (lf 47832446984199) (lf 100617260679318) (lf 53332555816989) (lf 3326229)) (node (lf 999903581216882830) (lf 12819292335) (lf 9445746397716005191888) (lf 3342703))) (node (node (node (lf 1089541) (lf 12886278208) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 1695939) (lf 15906480301)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 6241689621) (lf 17114816699)) (node (lf 12282159239) (lf 16845856923) (lf 14832845004) (lf 3211559)) (node (lf 12953329809) (lf 141300197728417) (lf 57731139018789) (lf 126453501706256))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 15906513101) (lf 17248936173)) (node (node (lf 12013756563) (lf 16643981419) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 122609976631495) (lf 141304358756543)) (node (lf 84122774184073) (lf 4094074925) (lf 123710025162959) (lf 3211583)) (node (lf 1351717) (lf 1613893) (lf 61029808365639) (lf 10201423896))) (node (node (node (lf 13355901063) (lf 139650191573046) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 16040730831) (lf 811091)) (node (lf 29139004465157) (lf 1098981675319574692) (lf 1794139) (lf 1157564758855778496)) (node (lf 119859250946194) (lf 69823216705591) (lf 53332690051105) (lf 3293535)) (node (lf 1368103) (lf 5839052807) (lf 1071983720075411622) (lf 876572)))) (node (node (node (node (lf 286739) (lf 15302156388) (lf 286739) (lf 286739)) (lf 97318121824421) (lf 57179973926920) (lf 876643)) (node (node (lf 112711552868493) (lf 1597547) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622097) (lf 1008921229322190992) (lf 1153058410180968664)) (node (lf 10268893331) (lf 4228358203) (lf 6510321741) (lf 3277079)) (node (lf 53328528777241) (lf 9371810785588751548590) (lf 9445746397715736690848) (lf 83572547584016))) (node (node (node (lf 2483134469) (lf 15033761888) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 1925339) (lf 69826438291503)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 12953460905) (lf 50583038361620) (lf 8255152189)) (node (lf 7896026202252887867526) (lf 35738222026781) (lf 69825498701915) (lf 3162411)) (node (lf 123705863905425) (lf 9445602264933595480224) (lf 468429893160960036) (lf 10200776728))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 15906611405) (lf 17248919729)) (node (node (lf 15944596496403) (lf 139654620758136) (lf 15944596496403) (lf 15944596496403)) (lf 6863008549520194945170) (lf 999917878962176150) (lf 1153061708313116862)) (node (lf 119307280490633) (lf 106115557187765) (lf 15101321423) (lf 3211591)) (node (lf 10773348923200854310916) (lf 827461) (lf 495453140528414758) (lf 286748))) (node (node (node (lf 1140924423) (lf 123158187999296) (lf 1140924423) (lf 1140924423)) (lf 4228243495) (lf 13893165199) (lf 2056437)) (node (lf 83417800140907063963435012) (lf 1098981675319459988) (lf 6376087635) (lf 3227907)) (node (lf 51129505521685) (lf 106115691405495) (lf 53332622934048) (lf 3228003)) (node (lf 56628540137479) (lf 127008023109831) (lf 8121032807) (lf 1376291)))) (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 97318121808009) (lf 745551) (lf 1925347)) (node (node (lf 11745239183) (lf 17046683715) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 679955) (lf 140754200363224)) (node (lf 12282175639) (lf 4228341787) (lf 53332555702301) (lf 3244315)) (node (lf 35736342700049) (lf 35738289143856) (lf 106993846205060452603936802) (lf 11275468816))) (node (node (node (lf 9463472261) (lf 1925288) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 6241787981) (lf 17114718439)) (node (node (lf 3422740499) (lf 15301697636) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 51682885648454) (lf 8188035132)) (node (lf 18143619768329) (lf 4094124061) (lf 69825364451415) (lf 3326251)) (node (lf 303139) (lf 565315) (lf 9003074085041039229092) (lf 98966247473176))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 5436465223) (lf 1153052362330144944)) (node (lf 1946329107) (lf 33538661720085) (lf 136904298930391) (lf 141304358969537)) (node (lf 972865490711134356) (lf 103916332548268) (lf 17114587355) (lf 3244363)) (node (lf 99517145063557) (lf 6778560517) (lf 131407277777095) (lf 12214255644))) (node (node (node (lf 9739988966106397196292) (lf 15772155968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 53331750412305) (lf 2056419)) (node (lf 98966046916740) (lf 34088551858214) (lf 14967087323) (lf 3318163)) (node (lf 3394471141484863324172) (lf 12953575607) (lf 123710025179297) (lf 3178861)) (node (lf 96218610196615) (lf 963883583311200390) (lf 136904835916005) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 17046683683) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 1695949) (lf 7315693613)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 11879702673) (lf 14698602707) (lf 1007675)) (node (lf 118209782161559) (lf 12819325107) (lf 761885) (lf 3227941)) (node (lf 10625756967207516209168) (lf 35738154827808) (lf 57731139264549) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 7315628109) (lf 17114718383)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 119311441748167) (lf 69827176546398)) (node (lf 13745371906056) (lf 35738221912093) (lf 12913288357382577635406) (lf 3326257)) (node (lf 1351843) (lf 1614019) (lf 9003074085041038983332) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 7449731143) (lf 1153051262549885104)) (node (lf 1946361877) (lf 270245118056103956) (lf 136354476007638) (lf 17249018081)) (node (lf 1269787) (lf 69823350956091) (lf 17114587343) (lf 3211601)) (node (lf 125906229502117) (lf 1630279) (lf 1071984270166999238) (lf 14362001436))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 6510223377) (lf 1859763)) (node (lf 30238247673863) (lf 105015642841255) (lf 14967070875) (lf 3211529)) (node (lf 999887088542466190) (lf 17114341567) (lf 123709890896033) (lf 3211631)) (node (lf 127004935774343) (lf 4765294601) (lf 136904835915945) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 8486322024707362447522) (lf 57179973926980) (lf 1925227)) (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 123709085556881) (lf 16443547829)) (node (lf 10256632912558071889926) (lf 104465886920854) (lf 761947) (lf 3162391)) (node (lf 1318945) (lf 140200551833775) (lf 8302034753247350751392) (lf 3252619))) (node (node (node (lf 1409359877) (lf 1376323) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 1794255) (lf 1067481769849749676)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460909) (lf 6174687300) (lf 16846119099)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 15034196172) (lf 3227943)) (node (lf 15100813457) (lf 869299194305052832) (lf 59930162274341) (lf 15771762704))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 14832738501) (lf 17248936169)) (node (node (lf 14161240211) (lf 16644923512) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 118211661586583) (lf 1153061709118554334)) (node (lf 119307280507029) (lf 4094074909) (lf 140202833862871) (lf 3244351)) (node (lf 55528894341157) (lf 630853) (lf 56631493189671) (lf 15771828248))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 14027448463) (lf 811059)) (node (lf 1946329093) (lf 1098981675319574676) (lf 6376104027) (lf 3162371)) (node (lf 33537319477275) (lf 69823216672815) (lf 53332689952801) (lf 3318163)) (node (lf 30239724199943) (lf 6912794631) (lf 1908841) (lf 1925148)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 57179973910536) (lf 1007723)) (node (node (lf 112161729912964) (lf 1925315) (lf 112161729912964) (lf 112161729912964)) (lf 35737416605713) (lf 1728595) (lf 140754200461544)) (node (lf 100615582834835) (lf 4094124083) (lf 794717) (lf 3293463)) (node (lf 35736342732817) (lf 1581121) (lf 9445746396616225063072) (lf 9663905808))) (node (node (node (lf 2483200005) (lf 15302197348) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1053962173398220994) (lf 13503584176538450182222)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 11879653521) (lf 6174572564) (lf 7315628093)) (node (lf 1253401) (lf 4362575931) (lf 53332690001999) (lf 3195179)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 486444291670442020) (lf 10200834072))) (node (node (node (lf 4764852231) (lf 136351522422836) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 14832738445) (lf 15906513073)) (node (lf 29138736029715) (lf 1482805) (lf 972895731106496662) (lf 1148555359906676926)) (node (lf 119307817394313) (lf 106115557138605) (lf 17114603743) (lf 3293511)) (node (lf 99517413531813) (lf 565253) (lf 468430992672604198) (lf 1335324))) (node (node (node (lf 1677795335) (lf 125357211287616) (lf 1677795335) (lf 1677795335)) (lf 3154436111) (lf 16040714383) (lf 2007267)) (node (lf 99516071190675) (lf 1499191) (lf 8255168603) (lf 3252619)) (node (lf 51131384569877) (lf 12953575611) (lf 53332622835744) (lf 3309923)) (node (lf 10846928735012479320070) (lf 118211393151111) (lf 8121032805) (lf 1376419)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 876623) (lf 2056427)) (node (node (lf 13892722831) (lf 17047249022) (lf 13892722831) (lf 13892722831)) (lf 11879702697) (lf 6107619411) (lf 2056315)) (node (lf 14429659287) (lf 4501284810151336230938) (lf 6510321693) (lf 3326235)) (node (lf 53328528744465) (lf 35738289143840) (lf 15504023779) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 16644374648) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 7315529805) (lf 16040911055)) (node (node (lf 5570224147) (lf 15772450916) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 51682885648406) (lf 7248511036)) (node (lf 18143619751945) (lf 35738221977645) (lf 69825364418639) (lf 3178801)) (node (lf 319523) (lf 581699) (lf 8707908163813707907236) (lf 100065759117336))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 6376005711) (lf 1071986469257216176)) (node (lf 3556941843) (lf 32988906012708) (lf 123709622509721) (lf 17249067233)) (node (lf 972861642219094152) (lf 105565801316524) (lf 140202699579599) (lf 3293515)) (node (lf 125906229469349) (lf 125907840311429) (lf 128108608413863) (lf 12885426204))) (node (node (node (lf 84122371432583) (lf 136352327729216) (lf 84122371432583) (lf 84122371432583)) (lf 4058562945784431820814) (lf 6510223437) (lf 2056403)) (node (lf 1237015) (lf 34088551858198) (lf 14832853203) (lf 3326211)) (node (lf 3394471143134332092428) (lf 140200686117047) (lf 141302345490641) (lf 3244397)) (node (lf 127005338443943) (lf 1035941177349128326) (lf 128108608659625) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 17046986878) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 44533509398537) (lf 14362173526) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766697) (lf 14430134419) (lf 8523833435)) (node (lf 12282159251) (lf 12819325083) (lf 6241755165) (lf 3309861)) (node (lf 10805780625) (lf 141300197744829) (lf 59930162520133) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 7315496973) (lf 140203773452495)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 122610110881991) (lf 69827176546366)) (node (lf 17593863946248) (lf 4362575917) (lf 123710025195735) (lf 3227955)) (node (lf 1368227) (lf 1630403) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 12214689846) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 7449862223) (lf 1007715)) (node (lf 29138736029701) (lf 32988905898004) (lf 123159866687640) (lf 17249018049)) (node (lf 1270064574820999186) (lf 35738356211759) (lf 9371954918371161194702) (lf 3293521)) (node (lf 125906229436549) (lf 5839118407) (lf 1071984270166999206) (lf 15033171996))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 12396644407632502292496) (lf 1728691)) (node (lf 47830433718279) (lf 105015642742935) (lf 1810525) (lf 3326221)) (node (lf 999903581619568790) (lf 12819325111) (lf 141302345441489) (lf 3244399)) (node (lf 127005875364007) (lf 5436399625) (lf 16712016101) (lf 1335363))))) (node (node (node (node (node (lf 286727) (lf 15033720928) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 43985163288584) (lf 893035)) (node (node (lf 24740957921293) (lf 15436636262) (lf 24740957921293) (lf 24740957921293)) (lf 16040452239) (lf 14027432081) (lf 2039929)) (node (lf 10256777027746147745798) (lf 855784546461073558) (lf 6241869853) (lf 3211543)) (node (lf 18143888220177) (lf 17114325175) (lf 9445746397716005191840) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1597608) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 1925327) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 6174687252) (lf 1144052309766652090)) (node (lf 14429905047) (lf 1548349) (lf 1826911) (lf 3309863)) (node (lf 15101075617) (lf 1153027620231151792) (lf 486445941139456068) (lf 136349106503696))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 15906480325) (lf 17248936113)) (node (node (lf 7748434236364146507923) (lf 17046683755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 122609976533143) (lf 1153061709118554302)) (node (lf 119307817394327) (lf 4094009373) (lf 15101321431) (lf 3326271)) (node (lf 55528894275589) (lf 6778626117) (lf 61029808136231) (lf 136349643374616))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 14966972615) (lf 679987)) (node (lf 3557007381) (lf 1098977826827436180) (lf 6241869907) (lf 3187075)) (node (lf 33537051025429) (lf 11732417495893935570990) (lf 53332555735073) (lf 3342687)) (node (lf 56628540203047) (lf 56630687883271) (lf 66527500755045) (lf 16643981340)))) (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 647245) (lf 1941739)) (node (node (lf 9731956871) (lf 16643981379) (lf 9731956871) (lf 9731956871)) (lf 1369121227842879504) (lf 712787) (lf 140754200461528)) (node (lf 118207768879251) (lf 8254890043) (lf 6510321693) (lf 3326231)) (node (lf 53328528777233) (lf 35738356260897) (lf 1859683) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 15436415078) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 12953460881) (lf 1761367) (lf 8188166236)) (node (lf 18143619768341) (lf 33539064504349) (lf 69825498701911) (lf 3244331)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 486445941139210276) (lf 10939990040))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 15906480269) (lf 17248886993)) (node (lf 1677893651) (lf 33538661834773) (lf 999917878962077846) (lf 17249067257)) (node (lf 720660063086346376) (lf 105565801365684) (lf 140202699612375) (lf 3162443)) (node (lf 95119098552453) (lf 6778560517) (lf 495453140528185382) (lf 1376284))) (node (node (node (lf 1677795333) (lf 126456722931776) (lf 1677795333) (lf 1677795333)) (lf 7449468967) (lf 1712209) (lf 2007251)) (node (lf 99516071190661) (lf 34638307680279) (lf 6376087579) (lf 3260675)) (node (lf 3394471143134332141588) (lf 140200686117051) (lf 53332488618016) (lf 3342691)) (node (lf 10847144907794593103878) (lf 127008023044231) (lf 1621361843598311524) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 128104984289417) (lf 876635) (lf 1941613)) (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 106114751783057) (lf 5839151123) (lf 1040507)) (node (lf 100615582834823) (lf 12819341499) (lf 761933) (lf 3293473)) (node (lf 53330676293657) (lf 292768064666468384) (lf 8634112179769926238370) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 17047027838) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 6241755205) (lf 16040911023)) (node (node (lf 3025491222364862709779) (lf 136354743648356) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 47834259308566) (lf 2089087)) (node (lf 144128933447761928) (lf 35738221977629) (lf 12913153249393756520526) (lf 3211569)) (node (lf 417827) (lf 680003) (lf 9003056068993060733092) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 7449747535) (lf 1153052362329948336)) (node (lf 15944596496389) (lf 32988906012692) (lf 136903762043033) (lf 17249067201)) (node (lf 972865490711134344) (lf 1564735) (lf 14967038159) (lf 3342667)) (node (lf 125905424130181) (lf 112163408068740) (lf 127008828350631) (lf 548892))) (node (node (node (lf 92919001325703) (lf 139650862661696) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 5436448785) (lf 2056371)) (node (lf 30238247673875) (lf 30239925518358) (lf 16846135515) (lf 3350935)) (node (lf 14966841505) (lf 12953575599) (lf 123709890961617) (lf 3309933)) (node (lf 100616656707719) (lf 5436399685) (lf 16712016103) (lf 12885426211)))) (node (node (node (node (lf 1597587) (lf 12080971828) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 1794253) (lf 15906676941)) (node (node (lf 114908697059465) (lf 15772336214) (lf 114908697059465) (lf 114908697059465)) (lf 97318390276241) (lf 981902380672499858) (lf 8523833403)) (node (lf 14429642899) (lf 16845889723) (lf 15034196186) (lf 3326245)) (node (lf 12953329817) (lf 141300197744817) (lf 59930162520101) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 14027432133) (lf 140203773452463)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 122610110881943) (lf 69827176415294)) (node (lf 17593863929864) (lf 4362575901) (lf 140202833862875) (lf 3309875)) (node (lf 1466531) (lf 1728707) (lf 61029942616135) (lf 125354526933016))) (node (node (node (lf 13355835527) (lf 15772074038) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 14027448519) (lf 1007699)) (node (lf 1677893637) (lf 103915996881045) (lf 136354006220952) (lf 141303956119745)) (node (lf 1270064576834273307) (lf 69823350956087) (lf 1843297) (lf 3211615)) (node (lf 8412526040113757855906) (lf 6912860231) (lf 1044962122311188646) (lf 15301640220))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 15101206735) (lf 1126034062429536434)) (node (lf 47832447000599) (lf 104465887019174) (lf 6510321755) (lf 3178773)) (node (lf 999903581619568782) (lf 140200551866551) (lf 123709622460577) (lf 3285391)) (node (lf 127005338427527) (lf 7047012361) (lf 15638241449) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4e2466c3e10965 0x19c417548cf81c2 0xafc18042e185c2 0x234e34b86be91a3) (w 0x129246ac48f0969 0x8f246bc6af0cbe 0x1afa1b7c36f06f2 0x38416b43798cbe)) (q (w 0x155426448d98566 0x2376288856a91b7 0x16d62da866d0b75 0x1b9437387190395) (w 0x8341d245bb801a 0x2386143809891bf 0x4e2471c67b0bb9 0x19d436248e581fe))) (q (q (w 0x23a6038813c91cf 0x10b2475c66105e9 0x12d22a0c54b0a82 0xacc17a48ed8cce) (w 0x23c624784a691df 0x82479c1150995 0x8247ac0ed01de 0xb5a47bc10b0222)) (q (w 0x23e6333833701b2 0x8f247dc1a102ad 0x55a1b6c36d06ee 0x16442e448fd833e) (w 0x24063c4875091ff 0x8f2481c48f0965 0x23f443549058712 0x218a483c1570342)))) (q (q (q (w 0xc12484c37b06e6 0x198c2d5490b870e 0x243e1c38300921b 0x132a488c6970d75) (w 0x197c35d49138a8e 0x245e24784a8922b 0x243a48cc6970d79 0x22d411e491b857e)) (q (w 0x24760dd81cd03aa 0x1a5c48fc35f0d7d 0x1c463c487109243 0x8f2491c7070209) (w 0xa7411e4925839a 0x24a615982d8924f 0x9b6138826d05e5 0x1c32138c2ab075d))) (q (q (w 0xaac32946f38de6 0x1cc43b287548e1b 0x8f2495c22b0832 0xc0a496c6110c76) (w 0x1a0c40f492f83ee 0x24ce1ab83009263 0x24d60cf837b0759 0x1cce11586f70e65)) (q (w 0xc1249bc66f0999 0x24ee1b9893983ee 0x19a49ec2c70601 0x19942d5406783ee) (w 0x23ce2ac88f2927f 0xc0a384c7850e11 0xafc17249418ce2 0x5de0bb84ca9287))))) (q (q (q (q (w 0x8f2387c6f70e1d 0x2244010494584a2 0x7e42f048919032 0x25261bf823c928f) (w 0x20ea4a5c3730601 0x88a4a6c843035a 0x6f410f494f8556 0xd7c1cc49518376)) (q (w 0x25562a6818092a7 0x1afa4abc547099d 0x19f418149598d3a 0x257605d817892b7) (w 0x12a24afc19f029d 0x1cc411549618cce 0x258e23486408e63 0x10b24b2c6e10cb1))) (q (q (w 0x163423384f3088a 0x73411149678b16 0xaac1d64969853a 0x200c43d88f692d7) (w 0x14540ba48f7822a 0x6fc18187f492db 0x434010496f837a 0x25c644a8863022e)) (q (w 0x25ce28a83450d65 0x1acc34b86cf1145 0x25de0fc882892eb 0x1aca4bcc6250ca9) (w 0xd7c179497b8d2e 0x25fe28686b292fb 0x15724c0c33912f5 0x6040bc846709f6)))) (q (q (q (w 0x260e352867e89f7 0x1dea4c2c34505a9 0x18bc4c3c4191202 0x262e330891e9313) (w 0x1e14375498d92fa 0x2646006872f131f 0x1d4a4c9c6a70cfd 0x263e20c800d131e)) (q (w 0x19fc180831f0d4d 0xc8c3534995858e 0x265e161867f018e 0x1ac24ccc5150add) (w 0x2494173499b8672 0x26760f182f6924b 0x101a4cfc2b305a9 0x19742d449a180d2))) (q (q (w 0x269615f82e69347 0x12924d3c52f0965 0x26ae28689a98796 0x1a4424786810f7e) (w 0x17542af84af09ba 0x26be33282f2935b 0x16ca4d8c2b305e5 0xc741c549b383aa)) (q (w 0x1bd24dac18102f6 0x192c11146f58dee 0x1f22325c1d50b66 0x1b3c3db86f79302) (w 0x32425649818dba 0x26e64c087b2936f 0x8f435289b7132d 0x14343e281bd039a)))))) (q (q (q (q (q (w 0xb8a352c2c30cfe 0x8f4160867f0632 0x1aba4cbc2230542 0x1a9401049bb8c2e) (w 0x12ec260899703a6 0x1b3c4c087b30d22 0x1f1403281bd077a 0x1a961ed89a10a1a)) (q (w 0x1aba4c0c6831371 0x12ec164867f0d2a 0x185c348823d0042 0x16dc2d881d103ae) (w 0x1a941e183cb0f7e 0x1940de83bd1302 0x169a164c50d0f8a 0x1012352c4a50cc6))) (q (q (w 0x1a5c4dd49818796 0x1b3c15687c90caa 0xb24237847b0f16 0x175c2ec85d503ea) (w 0x8f2164c50d0f76 0xb9c172837d04ae 0x1a424d0c2bf11a2 0xb243d849b98982)) (q (w 0xb1411e42c9935a 0x26f634b86ae935b 0x129a4dfc35f1361 0x1a324e0c50f01ce) (w 0x175434649c38d06 0xb62164c2c9138b 0xce435949c78386 0x272e07387aa9393)))) (q (q (q (w 0x1efc28683cb095a 0xb2434186810f66 0x27361e5886c8593 0x15aa4e7c3571361) (w 0xef41f949d1832e 0x1a2a4eac46713a7 0x15644ea49d78d02 0xc9c1d549d580ca)) (q (w 0x117c311842c93b3 0x276e1de86590ca6 0x2754362866b0d19 0x19424eac5d90baa) (w 0x1b1212ac65904aa 0x1a34349866b097a 0x194412a862493bb 0x278623383f293bf))) (q (q (w 0x137434949e38d8a 0x279e351823c93cb 0x27a629780ff0971 0x12b24f5c0f50279) (w 0x185c38649ed8796 0x27be0cb89528e1b 0x27ba4f8c6170ca5 0x1c344f8883b0512)) (q (w 0x1f424f7c6970d5e 0x27bc42749f181b6 0x17642ea86831072 0x15ba4f7c1f90a1a) (w 0x27bc34649f388de 0x1a0434649ef8baa 0x27de4dd85b293eb 0x21dc4fcc33911b1))))) (q (q (q (q (w 0x27f628689c893f7 0x27b442c49ff8d2e 0x143407089ec9403 0x1bb4375800c9407) (w 0x1bb650187de8dd7 0x1a5c28686b3068a 0x1abc32f84a6940b 0x384504c50d140f)) (q (w 0x27bc2ec870d1417 0x281443189fb0baa 0x7e44f789c50d02 0x271634085b08e1b) (w 0x27be13e8277074d 0x27ee16c8667094d 0x175450189f51059 0x281616489d50e1a))) (q (q (w 0x194c32c84430c49 0x1754498868c941b 0x281416489d50e1a 0x10c21f83d68e1b) (w 0x260a502c5b30caa 0x8f421689838936 0x283e30786210c3e 0x207a508c3cb1089)) (q (w 0x1e0a509c50d1392 0x25f44104a158e66 0x286630b8654942f 0x285e2528667142d) (w 0x343bd87890dd1 0x3ec29886090c5e 0xbe448f86bd036e 0xf2c42c4a1b85e6)))) (q (q (q (w 0x287e21c86ae943b 0x286c35e82690731 0x143434b84a701be 0xbe407b83b3032e) (w 0xe6250dc2f30cce 0x78c50d4a218512 0x28740fc87ce9437 0x28960ea87ce9447)) (q (w 0x289441c81f9103d 0xcfc51186810b6e 0x65c2de8a1b072a 0x1a5c28689c90786) (w 0x7f44d683009437 0x7544104a23837a 0x183c2608a231072 0x271431086910b6e))) (q (q (w 0xf0c2eb85d50d02 0x1a0c4dc88d0944b 0xd7c5128a11143a 0x17544e48a1b06ae) (w 0x26e628686970bae 0x7f451182fb141d 0xbee3078621037a 0x28163408a051389)) (q (w 0x281413b820b0405 0xef435786170b66 0x17642ea8065037a 0x1a0428686970bae) (w 0x107c2108994940b 0x16cc021802107ae 0x281417d8995938a 0x1a0434884c10976))))))) (q (q (q (q (q (q (w 0x175403281bd077a 0xbee35b83eb0bae 0x1434502c9f30ca9 0x185418f823c941f) (w 0x77c15f867f11a2 0xafc17141df84a2 0x289628684ac9437 0x286c51280e1103d)) (q (w 0xc7c33f4a2584a6 0x8f451182c5144f 0x289441981fd037a 0x130425d8a0f03be) (w 0x17642ea81bd0d12 0x7f40fc81970bae 0x284e34b8a1283bf 0xd7c17986670949))) (q (q (w 0x284c0fc8839144b 0x14344e489b903c6 0x8344cb4a138d2e 0x824cbc1bd0416) (w 0x265c5024a298586 0x7d4512850d10be 0x285c0cb850d03c6 0x1a0c34884bb03be)) (q (w 0x17642ea81e31426 0xbec4dc850d0bae 0xbee0fa823c83bf 0x1c3416489bb03bd) (w 0x20ea0efc50d0d2e 0x1b7441149978dba 0x265634089949373 0x26524dcc1f91371)))) (q (q (q (w 0x1a0434884c10976 0xd5c35e44bb877a 0x28160708928932b 0x2712509c18b0fa1) (w 0x285e28686971376 0x14344cb80e10959 0x1afa50bca170786 0x10641b28a258a62)) (q (w 0x28ae395874f0456 0x1b9c38c81cb13f5 0xf1440488b31456 0xecc24883cd0796) (w 0xcc41a184ad094e 0x143407086970d66 0x26464c8822a9457 0x2802516c9cd0959))) (q (q (w 0x265c28680e11456 0x175c2ea89b9142e 0x26e60ef870d0592 0xf5a500c1db1435) (w 0x16cc2db8039088e 0x285e34181d50c96 0x1a9c11a84bb0405 0x1274161841f0cfe)) (q (w 0x16cc021802107ae 0x1940de83bd138a 0x14344dd44bb8d02 0x108425d4a2b8d2e) (w 0x16cc02181d507ae 0x1adc4dc8a2b138a 0x1a042eb85d5077a 0x26e623d856e8977))))) (q (q (q (q (w 0xef450b86cf106d 0x28be33082d69457 0x28c64e4833901c2 0x12b2519c823103e) (w 0x28d634085b70786 0x143451886cf10ed 0x28e6367884e946f 0x70c4fd4a37946e)) (q (w 0x1b4c42780e1146a 0x175425d8a2b146e 0x1c3428682c90bae 0x28ae4f688b88977) (w 0x169a397c72f0455 0x1b3c5154a358cba 0x1b745164a378a1a 0x1d4c20c4a3b8a1a))) (q (q (w 0x28f61a5823c8ea7 0x1c3451b81df1475 0x1b743ea44bb8976 0x12ec06d870d03be) (w 0x74c51441df8592 0x1fa2175c2eb05ca 0xc644924a298d9e 0x1aca492c6150cee)) (q (w 0x28ee2528a378cbe 0x12ec0ef80db1451 0x1fa20efc2c90e1a 0x143c25644bb8a1e) (w 0x28fe01f82e49453 0x12b2520c50f0f9d 0x29162878a4381b6 0xb62523c25705c9)))) (q (q (q (w 0x62c3ea4a4981c2 0x3844f84a4b832e 0x30e06182ca93e3 0x12a2526c0710f25) (w 0x198435f4a4f8786 0x294e037813e94a3 0x3252ac50b0949 0xe92372c6e70dca)) (q (w 0x143c25346e786e6 0x296607f84b694af 0xe9252dc0c10cfd 0x143c2b54a5d864e) (w 0x298607088f094bf 0x14bc4814a638a1a 0x299e07a84b894cb 0x20a40fc8a631261))) (q (q (w 0x1b74434493183f2 0x1a0c28688411462 0x298c52c883894d3 0x1a0c4988a69091e) (w 0xd5c468493187b6 0x279e30a89e694d3 0x1a42535c50d0ad5 0x17542af8a6d89ba)) (q (w 0x228a386c70d1262 0x1c32498c86912fa 0x208a0efc2c903be 0x7e441b42c983f2) (w 0x3d406481388e1b 0x18bc1ad8a1494df 0x285635d86bf04e6 0xbda538c2b305ed)))))) (q (q (q (q (q (w 0x7744bc4a738cce 0xb9417082c30042 0xe1c36649798d06 0x29de338830094eb) (w 0xe5253cc0dd027d 0x19843594a7b86ae 0xb5a53fc2d714fb 0xacc540c0d9068a)) (q (w 0x15a2542c7e91507 0xac41804a878a5e 0x2a2e34b88369513 0x2a36414852f106d) (w 0x1b32547c52f0ad5 0xb244284a918702 0x316062849e8593 0x2a4e073850f11e1))) (q (q (w 0x29254ac4d70d21 0x78c4df4a9780fe 0x2a6e36e88769533 0x2a761a280e705ad) (w 0xf6c54e89a70fd1 0x1f6a54fc48f0566 0xacc54f8aa1953a 0x2a8e05d817a953f)) (q (w 0x1fa2552c9730fa9 0x2a9448f8aa7953a 0x2a9a554c2b30dba 0x132c2938aa90d2e) (w 0xacc344866f022a 0x214254fc1df153e 0x39c2564aa98dba 0x1a5c4e48aa89557)))) (q (q (q (w 0x2a7e54f88630a1a 0x2a92554c0c9094d 0x29dc1b98a8b13fa 0x273425249fd8226) (w 0x2a7c0fc89fc9517 0x135c41449fd83be 0x77c2ea81f90d22 0x31433f4a9f93fa)) (q (w 0x5ec18e80c30d4e 0x24c2061c3bd09f6 0x109423580c3033e 0x215444f83f30566) (w 0xef40de81e309ae 0x1a44166855f00ca 0x1941de8a9513c2 0x17541ed8a65153e))) (q (q (w 0x30e4fe81df0bae 0x19fa062c2cb1325 0x289a190c3230642 0x314190817f0636) (w 0x11ac089810b093e 0x135c0a383f3084a 0x1941de81bd0d22 0xb340ef85d70baa)) (q (w 0x2782062c0c313fa 0x1940a3c3bd098e 0x109c08a83f282ff 0xef4061817f018a) (w 0x2a9a061c1df00ca 0x5fe43180c58566 0x5fa18dc069029d 0x1d7a061c0c30e1a))))) (q (q (q (q (w 0x14ec190c4191202 0x13ee3518a908647 0x262353c0f5096d 0x14342b7490184fe) (w 0x30e36780c29263 0x1a424c9c65f0965 0x1a0c34849e18d02 0x1f440c8856a93fb)) (q (w 0x19bc08a84cb0a4e 0x135c4fe850d0d22 0x175426b89fd132e 0x1f424cbc0c303be) (w 0x299451c4a278322 0x30c4cb884107b6 0x28e61a68a3c8187 0x25e251ec25706a1))) (q (q (w 0x8410181d904ee 0xb8417282c3057e 0x76634181bd05d6 0x1954175c6170d69) (w 0x7642868277064e 0xfcc213841b08be 0x77c0de88f5132e 0x1942ea85d90186)) (q (w 0xab454b4979877a 0x25d628689749523 0x19fc51180c1093d 0x95c11e8319062e) (w 0xef40de82bf134a 0x22e254bc6830bae 0x123c5328a9f9352 0x285c28686cf12ea)))) (q (q (q (w 0xc9c4bc8a970406 0x106c212845f03b2 0x30c47a83f3084e 0xef41ed81bd132e) (w 0x17642eb85d500ca 0x8c41aa40c383be 0x14344bd41d9869e 0x1fa40738a2a869f)) (q (w 0xd56286834f109e 0x213a47ac18f0ad5 0x25d61a2884114ca 0x25d43f48a650fb5) (w 0xfcc23386c506aa 0x1a4c335868109ae 0xef41ed89c30d1a 0x77c2ec85d500ca))) (q (q (w 0x136434940c38186 0x278a1aac8af03bf 0xef434689dd0cd6 0x29621aac06506aa) (w 0x134c45183f3891e 0x22bc43183db0d26 0x30c1aa89d50f92 0x275438685d50bb2)) (q (w 0x16dc22385b286ab 0x25d624784b68e1b 0xb5c4bcc0e70fd1 0x20dc0fc88630566) (w 0x22bc36f88770672 0x27f24cbc3550186 0x27f442749d589b2 0x23924eec5d5132e)))))))) (q (q (q (q (q (q (q (w 0x218c3f480db0312 0x134c451883703f2 0x213c4ea87c913ba 0x1b7c43b85d5132e) (w 0x23961aa80c3115e 0x265e06180d90fb9 0x277619f81890735 0x278e1598a9d0fb9)) (q (w 0x2294515c51b1351 0x278c4218a170fba 0x215c2eb85d5091e 0x1b4444b882b03f2) (w 0xef4061835511ca 0x2a9628d89ec952f 0x1f744528aa781b6 0x17541de8a17155b))) (q (q (w 0x2394368882b0bae 0xb5a2ebc0c306aa 0x210c19c82b3132e 0x215c369886b0bae) (w 0x2394368882b03f2 0x1ef22ebc0c306aa 0x175454b85d7152a 0xd5447286d10186)) (q (w 0x7e44f188568baf 0x175c34188431056 0x30c1aa88e50da2 0x175e089830086ab) (w 0xd14472c51b0d65 0x278e28d88f0932f 0x110c3294a1781ce 0x132442044438cb2)))) (q (q (q (w 0x12dc33185c8952f 0x2ac606d87d2955f 0x1a3a559c0db13c5 0x146c2534ab589a6) (w 0x17dc36d868c956f 0x17cc2ca85de9573 0x2af631f823c9577 0x28fe15f8a3f1435)) (q (w 0x2afe090849d0999 0x2b061e5890d0951 0x2b0e1d7825105c1 0x1332562c0f5026d) (w 0x232a563c4d10ae6 0x2b2636c86b30d2e 0x12a2565c54d0d91 0x16442e54acd939a))) (q (q (w 0x2b4634b88e4959f 0x2b4e03180650605 0x2b56314862b1255 0x177256bc6630b99) (w 0x78c2e54ad98b2a 0x2b7602c815695b7 0x3bc0ac803705cd 0x2b8614c83ac95bf)) (q (w 0x150641f884b0a81 0xea41d782a506d9 0x2b9608d896e95c7 0x2b9e23f85430b15) (w 0x189c574c3db0bc5 0x2bb61ab88d295d7 0x175626685d50605 0x2bbe0ab803502a5))))) (q (q (q (q (w 0x1b6c578c5f70d25 0xb9418b8a3c95e7 0x9dc1d64a3d85ce 0xdc4152823c95eb) (w 0x2bde1d483af06d6 0x194a57ccad7096d 0xf8425c4afb8dc2 0x2bfe1ba82fe95fb)) (q (w 0x2c0601a803705c1 0x9f417e80610405 0x2c1626a81569607 0x2512583c3e1096d) (w 0x2adc3f3494584f2 0x16c2ef4b098192 0x2c3601c85b69617 0xb8a587c6730d8d))) (q (q (w 0xb9a588c66d0cf6 0x232589c66d0cf6 0x1bd40064b15889e 0x2c5e2a284ce8deb) (w 0x2c662ca85f10bbd 0xc0a58dc2991471 0xdc451c4b1d8402 0x1fa258fc3af075a)) (q (w 0xe144a44b218a36 0x252611a8350870b 0xb9a591c51b0d69 0xbfa592c68503ba) (w 0x9f41814b278502 0xb9a594c2bf11a2 0x15142654a47948e 0x2cb61f0886e9657)))) (q (q (q (w 0xe0c182827f0301 0x2cc61c288d0965f 0xf84599c5910b99 0x268659489a0966b) (w 0x1b1a59bc37511a1 0x1740504b3993ce 0x2f433f40a180b2 0x69c1b683ac9677)) (q (w 0x2cfe1f08974967b 0x2d0600b800f01e1 0x2b925a1c06105fd 0x9ec4f34ae585da) (w 0x2d1e0738ab6968b 0xc125a4c5950bb5 0xcfc3e94b4b86e6 0x1b2431d89e6969b))) (q (q (w 0xcfc3f04b4f8d96 0x2d4e089890e96a3 0x24145a74b55857e 0x2bda482c63309f6) (w 0xeba57bcb1f1636 0x1b2258dc34d054a 0x2c7e4f3823d0702 0x2402470c46d11c1)) (q (w 0x6f4581490180ba 0x8160de82049607 0x1902165c1bf0595 0xef41f846418c22) (w 0xfd61de83f487e3 0x127a2cbc3c10b2d 0xeec1eb449f877e 0xf661dd83d887af)))))) (q (q (q (q (q (w 0x822101c1bd0405 0x6f41034209837a 0x18963078624840f 0x258a0f0c1bb03c1) (w 0x1a0c50d49638c22 0x269634189a496af 0x18724a2c1bb1289 0x6d40f6461d8c0e)) (q (w 0x7be0da81ee83db 0xfa215ec1b70579 0x6cc0e443e9876a 0x18c630486308393) (w 0x18ba316c6090c59 0x182c2c9462f8c12 0x72e0d981ca8b27 0x25c249dc1231275))) (q (q (w 0x17a459a4971903a 0x259e1dd8966966b 0x24924edc23313b5 0x1b7c56449258cd6) (w 0x2b563048ad49593 0x16ea325c6830c95 0x1bc400645bb8366 0x1ba6374800c8de3)) (q (w 0x8aa006c6ef0019 0x1cb411546ef8e56 0x1cae39e82bc8457 0x106215ec73f0579) (w 0x1d4420c472d8e9e 0x1cfe3aa84188e7b 0x164a20cc7570831 0x1dbc2c9474f8ed6)))) (q (q (q (w 0x1d563b485928ea3 0x1c122c9c76d0b25 0x1e1c39047058f0e 0x1bbe3c386ee8e43) (w 0x1ba2396c7870e59 0x1e2411546e98f12 0x1cf63c4873c8457 0x1c023aac7890ea9)) (q (w 0x1e1438d47018f0a 0x1c963c287248e37 0x1d3a395c7850e55 0x1dfc006474f8f0a) (w 0x1c5e3b28716801b 0x1d723a6c7650e99 0x1d943b147578eca 0x1bc63b286f08ebb))) (q (q (w 0x1d1a39fc7650e7d 0x1d2438f47478e92 0x1c563a487148e3f 0x1c0a394c7490e51) (w 0x1d2437e47038e92 0x1cee3a4873a8dfb 0x823a4c88d0041 0xefc01044238846)) (q (w 0xeee1dd8020877f 0x823b1c7fb0041 0xec401047659116 0xef61de80208763) (w 0x821e0c3c10041 0x10a4010441d883a 0x1da641380208853 0x823b5c8830041))))) (q (q (q (q (w 0x2254010476d90ce 0x1dfe43d80208edf 0x823c2c8530041 0x1ee40104787910e) (w 0x1ee643f80208f13 0x823fdc83f0041 0x1f64010479b8f36 0x7e00f842c8043)) (q (w 0x10b23ecc7ff0859 0x6c2164015802a 0x10b640a87d88037 0x165a3a4c8150e91) (w 0x6c43b145978382 0x1d9640987648ec7 0xf021d8c7fd0761 0x1a0c51f43c18382))) (q (q (w 0x1d460dc87508fb3 0x1d522c9c1b90b25 0x6e43a747558372 0x1da63f687688e9f) (w 0x1db23b5c80b0ed5 0x20743b7476d8ff2 0x1dfe401877e8edf 0x1e1a3c2c7f50f09)) (q (w 0x1ebc3c44787901e 0x1ee640387b88f13 0x1e6a3fdc7f10ff5 0x1f3401047918f22) (w 0x1e6e51183048043 0x1db2325c6010c95 0x16e23ffc117021a 0x2642413c6b50c2e)))) (q (q (q (w 0x224241fc2b7056a 0x231400a801b003e 0x45c086889090a7 0x21ee0fc85de90cf) (w 0xd4243fca3d05fd 0xb9c2d982c10c42 0x7543428b1305c2 0x120c32848838bfe)) (q (w 0xd4417248878c3e 0x222e33b86a3148e 0xb9a446c2b305ad 0xc0244ac1d50586) (w 0xcdc1cd4a23870a 0x28fe1f08846947b 0x12e424b83e30dd5 0xf2c45c4b59896a))) (q (q (w 0x2d762f688b896b7 0x222a5afc5ed10b1 0xcfc3e8488b8cd6 0x11fc2c14b618672) (w 0x17b44224b638a92 0xbfc1bf894496cb 0x17e44718221043e 0x238a5b3c1f90c66)) (q (w 0x1fea5b4c6330bf2 0x17725b5c117021a 0x2dbe3198b6d83f2 0x2d125b8c5ff0b2a) (w 0x1b243658b4584a6 0x15641bd83ad0752 0x2dd631386bc96e7 0x1aba5bbc03f05c5))))))) (q (q (q (q (q (q (w 0x263a5bcc5a90cba 0x16aa4c7c4930922 0x32433182e10386 0xb5a5bdc4ad094a) (w 0x49c4684b7d92c2 0xa8c14b823c96ff 0x2e0607b86ea8547 0x25625c1c3570749)) (q (w 0x2c40ae49598a56 0x2e1e06d84a6970b 0x3dc5c4c2bb05e9 0x2e36093894a9717) (w 0x2e464308b8f857e 0x12925c9c59d0cd1 0x14ac2b54b9589fe 0x214a5ccc4ff172f))) (q (q (w 0x199c17a4b9b8a9e 0x140e2818b96973b 0x1db25cbc0cb0de1 0x2e7e00a801b003e) (w 0x1dba5d0c66105e5 0x2e8e46480150036 0x2e025d2c37b0755 0x18343584b8181f6)) (q (w 0x1d041a44ba78c0e 0x1d0630686ae8693 0x25ec35986990645 0x2eae15c86689753) (w 0xccc5d6c69b0d65 0x99c13486bc975f 0xedc1d984a49763 0x2ed624889a89767)))) (q (q (q (w 0x99c1328ba11761 0x2e9636b8ba49743 0xbe23acc72d0eb1 0x1d025dbc26704ca) (w 0x90c35a47418c0e 0x18641e886a49773 0x1d045da83229777 0x2eb61968bac976b)) (q (w 0x21da5d2c1a31749 0x1442e64bbd8ab2 0x9a41328ace977f 0x2f0e2c885a89783) (w 0x129c25683d1131d 0x11742e44bc59766 0x13c5df4bc788b2 0x2f2601785aa977f))) (q (q (w 0x169a5e5c6330cb1 0x11c43a94bcd8b22 0x2f461ba83a6979f 0x2f4e30686090d75) (w 0x2f561ad869f0d7d 0x2efa5ebc6330d95 0x115c35d4bd98b22 0x1ac25edc5310ada)) (q (w 0xe525eec61b0486 0x167c3344bdf86b6 0x28d43584be18d52 0x2f8e02183ba946b) (w 0x2f725f2c6ad0b5d 0x1f7a4d1c61b1346 0x6c3b54bdd81b6 0x10625f3c015003e))))) (q (q (q (q (w 0x91c5dc4be98872 0x2fae31986cc9773 0xc1a5f1c1bb17c5 0x21cc5cf4bed824e) (w 0x2fbe34a86cc973f 0x169a5f8c77d0c5d 0x1af25f9c6070c16 0x10d446b4bf58d3e)) (q (w 0x1ddc30e4bf78862 0x2fee1268bf98e7e 0x13425fec7830c5d 0x2642581c6cd1606) (w 0xcb45ef4991867a 0x2ffe1b0839897bf 0x300631b81fd0bb9 0x7c00a801b0efd))) (q (q (w 0xc9c4bd4c03913e 0x301e33986cc980b 0x12920b3c16709e1 0x262c17a4c098922) (w 0x1b5c1b78b4e9317 0xa641b78b389817 0x102259cc6d7054a 0x1e043174c0d879e)) (q (w 0x30462128520981f 0x1022609c4550ad5 0x19cc2ee4c158786 0x17dc36786330d8a) (w 0x1b1433985da982f 0x305c31980c31833 0x2d3a60bc6cf0bee 0xcfc3594c1b8712)))) (q (q (q (w 0x14ac39f4c1d8a2a 0x14ac3a94c1f8a62 0x12445ca4c218a62 0x232400f8ba2972b) (w 0x308e093890e9747 0x8f2612c4790add 0x15b2613c2a50532 0x6ec1714c2988f6)) (q (w 0x19dc1734c2b837e 0x30be1ed84d0985b 0x30c626886790bbd 0x2dec619c3271475) (w 0x262e1af898a986b 0xb922cbc6130b2d 0x12741df4b7796ee 0x30e615f8c22986f))) (q (q (w 0x1a2a61dc63913bd 0x11642b64c3d8d9e 0x1c7c0e44c3f880a 0x9242d38419079e) (w 0x2de435a865d0d32 0x11c461f4c418d5e 0x310e22a8322987f 0x4f2622c1630305)) (q (w 0x2f041cc4c4787fa 0xf1c30c85a69783 0xa8414a823c9893 0x1b32625c65509f6) (w 0x2f1c2b64c4d8ab2 0x313e1ef8404978f 0x235a625c6331895 0x15ba628c61907a2)))))) (q (q (q (q (q (w 0x79c1794c139826 0x7ac17b4c5386ba 0x1cc439786f11702 0x115c22985c898ab) (w 0x312a5e3cbc718af 0x100c09f4c4b8bf2 0x3240e185ab18b3 0x316e15882e505c6)) (q (w 0x30d262ec77b0c61 0xcc0514c5f8796 0x18cc32a4c61814a 0x7c417f4c638bf2) (w 0x319e53788d098cb 0x11546288bb31769 0x2ed635b856f0ad6 0x15bc06d8c591475))) (q (q (w 0x14345da87df067e 0x316634c86b2976b 0x2ed62af8bb50dc5 0x1322634c3cb1475) (w 0x92c0e44c6b8a9e 0x19a41938c5a98db 0x310c34c84eb1752 0x185c631886f0b22)) (q (w 0x11c43cc8c41055a 0x15ac237847508f6 0x17b43ea85150ade 0x21b441186b7059a) (w 0x2ed443a887110ca 0x2ea6525855f0dc6 0x12b25b7c5f916dd 0x172a5dac3d301be)))) (q (q (q (w 0x1a5432e86cd0c4e 0xd542ee4c418d66 0xfd21aac6b70bb6 0x174e2e98c4388d2) (w 0x1a3a0a3c063028d 0x107c28f4c5b89ae 0x1dcc30e451f8a4a 0x31be0c58a5e8a4b)) (q (w 0x31c6006870b0209 0x232639c1951851 0xce05180a50066 0x1f3a63ac19114bd) (w 0xa0c04c4c778a36 0x1a3a141c17d02f6 0xd345614c798da2 0x19fa561c6d906de))) (q (q (w 0x46c0a94c7b893e 0x2ce63198b3898fb 0xfd263fc3cb0811 0x132c266854300b6) (w 0x135408a89129903 0x320e30b85b49227 0x1f3a585c0591615 0x1642f14c8581ce)) (q (w 0xc0c02c8154990f 0x322e30b85a69913 0x81a646c11b0995 0x323e03282810bb2) (w 0xc0a648c07902b1 0x256c2664c938186 0x1b3c3494c958236 0x132c23383f4992f))))) (q (q (q (q (w 0x326e24e8c99899a 0x55a64ec0790ed1 0x327e03a819d0222 0x328658d836f0751) (w 0x562651c5eb105d 0x16da652c15300ae 0x23843664ca79626 0x2b5c4664ca98cee)) (q (w 0x3d418281e315af 0x17ac4698afd06ae 0x76c2d94cab87c2 0x32418d4cad8c42) (w 0x176c06185dc995f 0x32ce2ca85b29963 0x299265ac5ed18bd 0x32e641b8cb787c2))) (q (q (w 0x32ee36785fd0d19 0x271265ec48f1199 0x2c9a65fc5f30b2a 0x48c3b44b27850a) (w 0xcfc4bd4cc1823a 0x33160f18b349987 0x2d0e15f8b4311a1 0x331e30b846f0cad)) (q (w 0x81a521c3cb1485 0x16546584cc980c2 0x17cc3464ccb8be6 0x3e407e86f4999b) (w 0x333e3a9841916b2 0x724668c71b0ea5 0x1b2459389e699a7 0x16aa66ac3850d96)))) (q (q (q (w 0x16442f48cd78796 0x68c15183a499b3 0x336e36986c88547 0x15aa66ec3cb0951) (w 0xe6a66fc5010a52 0x129a5dcc33d1772 0xbca670c4e509d6 0x2462671c1b5036e)) (q (w 0xc744a24ce586ae 0x2b42673c3af0752 0x14345d94ce9867e 0x33b628d84aa99d7) (w 0x33be3eb83b3076e 0xedc678c2b30cd1 0x14bc63a4cf38772 0x33de28d8bb299eb))) (q (q (w 0x60267cc63b0d95 0x1f5a143c6cb050e 0x1f5a677ccef01ce 0x12242c44cf799ee) (w 0x33f60ea82e099f7 0x2eaa67fc6330d89 0xed425b430f861e 0x340e19b82d69a03)) (q (w 0x341e1598d0581ce 0x602684c0690811 0x1a1444a4d0b88ca 0x1b5c15589349a1b) (w 0x34460cf81529a1f 0x1b2a673cce705c1 0x156c3654d138a9a 0xd144464d158c72))))))))) (q (q (q (q (q (q (q (q (w 0x346638d81ca9a2f 0x4fa68dc35f0725 0x67c1d44d1d80e2 0x132c23384cc9a3f) (w 0x13640d681529a43 0x67403f814e9a47 0x349e1af83949a4b 0x110a694c3390729)) (q (w 0x1a0c1724d2b8542 0x32ee3408cba9a5b 0x34be26c86df0d25 0x1a2a698c5f70d15) (w 0x18c2654d338be6 0xfb42674d358992 0x134c36d868a87db 0x134c266866f1a6f))) (q (q (w 0x34e61f785df00c2 0x1a4a69dc3d70b6d 0x14bc4904d3d8bfa 0x35061b683a49a7f) (w 0x34d26a1c46f0ad1 0x6241ca4d458cea 0x53a6a4c33f1a8f 0x19241d54d4b8222)) (q (w 0x35362a685888c93 0x31a6a7c1d505cd 0x43c07682c3093a 0x35462a28582818f) (w 0x354e10d827d0759 0xfb26aac18d0735 0x16542db43ed8232 0xecc1da84089aaf)))) (q (q (q (w 0x118423186ca9ab3 0x119404f82829ab7 0x1560bd815100aa 0xbd204fc2b31539) (w 0x1196159828386be 0x1a426aec49b1a69 0x180c3494d5f8bf6 0x358e19c82d49ac3)) (q (w 0xe526b2c1c30b69 0x18e432c4d678322 0x35ae1fa84c89ad3 0xbda6b6c50d0949) (w 0x126c2654d6f81ea 0x35ce16383029ae3 0xe4a644c1171911 0x9bc3184d7586ae))) (q (q (w 0x35e61ba83049aef 0xc0a6bdc67d0601 0x6840a94d7d83f2 0x360608d88fa9aff) (w 0x325602c805b1929 0x360e1ab82890725 0xb9a6c2c2b105ad 0x362615f8d878d0a)) (q (w 0x1a140ea80ed05cd 0x3636089814e9b17 0x17326c7c5450d89 0x1d5c3934d918bd6) (w 0x364e0ea8d888eaf 0x1b5420d847f1875 0x365647682f69877 0x133c26583ef186d))))) (q (q (q (q (w 0x75416082e2986f 0x249e14889269b2f 0x366621d84e50831 0x24aa6cdc6330bc1) (w 0x7b26cec36306ca 0x367e2e485cd04de 0x2dca6d0c59510f5 0x3a437a4da3834e)) (q (w 0x143451d4da581aa 0x2a8e05c8aa29b4f 0xbd26d4c31d02c5 0x3662476c0ff11da) (w 0xb5c358802d0dea 0xc126d5c2d50d66 0xd410c4dad8226 0x20fc16b403f807e))) (q (q (w 0x31ae24d8c6a907f 0x25ca6d4cda902f5 0xd0c35949738d2e 0x36c60778a469b5f) (w 0x15a26d9c4db02a5 0xc46384db587ee 0xb5c16e82b3056e 0x13542674c718946)) (q (w 0x17d46d04db78236 0x346668c872e9b43 0xd0c16a824b0d69 0xbdc02984b69b73) (w 0x25f440d4dbb8206 0x200424786689b7b 0x370629788d49b7f 0x1d8a4c2c9850f95)))) (q (q (q (w 0x370e03b807d112a 0x37160db81b505ed 0x1d8c6e3c0ef1649 0x372615f8117021a) (w 0x2e46e5c1230ec5 0x1f6434182bf05ca 0x165c18f8b3a9b9b 0x7dc0fc823d0ec6)) (q (w 0xafc40881b1039a 0x6243e54b3b8d06 0x94c01f4a6f94de 0xbae17585b4807f) (w 0x17326e7c5fb0fd5 0x20046e7880d07c2 0x1b6c4e18ab50bca 0x374634181b9036a))) (q (q (w 0xbfa6e9c6030fd5 0x375619382bf14f6 0x1d8c492859714b5 0x375403081f103f2) (w 0x6c43f58d9303a6 0xb946e88805032e 0xafc53789a50d06 0x29be1b88c6494b7)) (q (w 0x1fdc3f58dcd1472 0xafc40881b114b6 0x1b3c4bd881a94b7 0xc9c28d86030d1a) (w 0x37363f586830f96 0xb8c3f581d51675 0xc0c6e687d905ca 0xafc52d88d11652)))))) (q (q (q (q (q (w 0x2d543d64a5b8d06 0x136463c4b3b94b6 0x136436d868e9b9b 0x296c3d68dd18d06) (w 0x6e40d98cd69bab 0x20026ecc8091baf 0x374c34884d7196e 0x296c3d68683101a)) (q (w 0x37544028b3b1036 0x1a4426b8dbe9bab 0x1eb434181b9036e 0x2cec40d869714b6) (w 0x133252dcdd51b9e 0x17fc3f54b3b8236 0x36fc66b88089b7f 0x36fe2f281b90366))) (q (q (w 0x36da497c129125d 0x7dc3b14dcf8a8a 0x362c18180ef1bab 0x372615f8dc91b26) (w 0x179c3e5851b18bd 0x44c18181f9101a 0x205c6e48809057e 0x3bc3b14a5b94b6)) (q (w 0xdcc3fb4c5f81da 0x1eb43e583571a92 0x87a6e4c8d114b6 0x372c6edc1d3006a) (w 0x372e05c8dbf05fa 0x1fda6eec1890271 0x1f2c1118ddd0556 0x1843b181d3006a)))) (q (q (q (w 0x3d405c8dcb05fe 0x1eb46df82bf1b92 0xc126dfc0c914b6 0x1f2a6e4c1f10706) (w 0x372e52d87ad1566 0x372e6e581271001 0x296c3d68d490f95 0x296e6e588d106ae)) (q (w 0x234417f80bf1ba9 0x73411e836b064a 0xb94170866b03a6 0xafc40881b11472) (w 0x29bc52d87f71b7e 0x2fe15f8a5b0fee 0xc9636685270969 0x1faa52dc1fd15b1))) (q (q (w 0x245425a40bf817e 0x6dc0da897c922b 0x36fe07f8dc495b3 0x316a6e2c4390809) (w 0x1b3c3464dcb8d06 0x1fac6eec6031bab 0x111c1eb4ddf8d06 0x13426f1c0391bc3)) (q (w 0x132a6f2c6cd0cea 0x377c6de4de78cea 0x6d40db80bf0fe6 0x374c36e868c9b7b) (w 0x36f66de87f70d06 0x1a326e9c6df0d19 0x14bc35d4ddf8da2 0x1b4c4e14de98d2e))))) (q (q (q (q (w 0x37b66df87ac9bd7 0x1e3c3e5847b1331 0x143447849999a4a 0x26626f8c0c91bdf) (w 0x3d4692878f0332 0x6d405f87f305ee 0x1874358478f836e 0x37c43c787ea9333)) (q (w 0x2fc3f98dbf0f5a 0x3244f187ca8f1f 0x1f403b87629b7f 0x28ac3e54df3829e) (w 0x37cc1618d8b1012 0xbdc07a81a10fd6 0x1fcc0db81b5091e 0x36fc3c78805017e))) (q (q (w 0x1e3e05f87f31bda 0x189c33a8c2f0ba1 0x6d43658acb0f97 0x30be36a85590372) (w 0x30bc40686d517ad 0x30be3c788010ab2 0x7d42d9862113cd 0x17c4339866b03aa)) (q (w 0x2ea42f885dd0fd6 0x1b34365866b0ce6 0x15641c681b10c66 0x30bc402878f1002) (w 0xbdc07a8ce306ae 0x2b6440d81b7036a 0x1eb405f87f31b7a 0x1b2c3e586c89753)))) (q (q (q (w 0x26ca3e5c1b9036a 0x1fac404866f0cf2 0x172c1ed85e709a2 0x189c32186450ba2) (w 0x36f440b81b9036a 0x13441ed8d908c8b 0x1f2c32286cd0cea 0x1e3c40085590372)) (q (w 0xbdc07a8ce306ae 0x2b6440d81b7036a 0x2fc3f98dbd102e 0x19145d4880c8c8b) (w 0x1514490881a8c8b 0x200405f87f30a4e 0x17ac40b47cb8f1e 0x37924d9c80d1b7a))) (q (q (w 0xd5c31383db0ab2 0x172c2e6881b01ea 0x26cc56c82f719c6 0x6e40db81b5101a) (w 0x1e3c40080bf0fe6 0x15bc22a853a9367 0x1acc248838f0ad6 0x14345f586950cd2)) (q (w 0x41c2ac870f0ece 0xbdc671881b06ae 0x6dc0da880515b2 0x1fcc0dc800b000e) (w 0x26cc322812d017e 0x30da003c78f1002 0x2e0d0811515de 0x200426a89b30362))))))) (q (q (q (q (q (q (w 0x1c3e586450f1e 0x6d662f8dc2800f 0x6e651c8d970479 0x86c2d981f50c42) (w 0xaac342859503aa 0x17942f688090fd6 0x36f440b88110362 0x6e229dc0070fee)) (q (w 0xaac310821b03ea 0x1c3fb88110362 0x165434281d50b66 0x14ec6ec87eb0bea) (w 0x14ee0cf8d408373 0x1916342834b1b2d 0x6d23c7c187027d 0x25720dac68500ee))) (q (q (w 0xd409f8763030a 0x1d8a3e5c0690192 0x1a1444a8b13161a 0x17fc10d822300b2) (w 0x20440d88645124e 0x1fce0ea80070fee 0xd43b180b90f95 0x1eb413e827f0fe6)) (q (w 0x86c02c81b50412 0x191449385ff0446 0x2fc40881b103aa 0x1fac0dc80070fee) (w 0x28e41b78ae0800f 0x375a05fcca11636 0x203400388090bce 0x1e6de88170372)))) (q (q (q (w 0x274a0d8c37512d5 0x53a0dac5dd08d2 0x8820dcc11700ee 0x26123b1c2ab0bf2) (w 0x6dc00387ef0366 0x6ce0da887a800f 0x129a0dbc63306a9 0x1a7433447ad81c2)) (q (w 0x12e457589148f97 0xc1417f80f50cf6 0x19b41aa47eb8a5e 0x1b3c2fb86330d1a) (w 0x6de2fb81b686ab 0xfd23f7c4d711e5 0x1f40ac47f383f2 0x200602183d68fef))) (q (q (w 0x1d3a2c9c3b90b25 0xee43a8474f8772 0x1d561dc87548ea3 0x2cca402c6d516c5) (w 0x179c56748098bce 0x20462f38bd8901b 0x366240bc2af1749 0x179c5e1481b8c0e)) (q (w 0x257628b8c50912b 0x30ea4c2c0171935 0x1b5c05f49b3884e 0x2b661488d52817f) (w 0x362a4d1c2411345 0x145c5dd4ae18586 0x2c3628b8bf695d7 0x142e27f850b0831))))) (q (q (q (q (w 0x2cce00380d7172d 0x19a25b1c12710a1 0x40417786f50ea2 0x12d446983e307c2) (w 0xf340038cf70966 0x123c252848f0796 0x2e5e0e382d885df 0x33ea5d2c48f1351)) (q (w 0x3fc46a4ba98daa 0x2f0e1f083f29777 0x26a42548da50a15 0x3e425b4bd9800e) (w 0x30be1f08bf7892e 0x86a61dc6030d19 0xc341794c518c02 0x26bc2e54c5f8616))) (q (q (w 0x17224d7c26904ce 0x338e2c88ca187c2 0x2f9a67dc0ff0275 0x198c2534be7916a) (w 0x5c00780f29a83 0x1cf43af85389aa7 0x126e24d84d09b17 0x364608082bb05ed)) (q (w 0x365e28b8a1f0949 0x1294359802f1321 0x3aa4c8c007094e 0x366600386e50dfe) (w 0xf7448184550815 0x32460778c909b7b 0x36fe08780ed02a5 0x15ba6e1c51512f5)))) (q (q (q (w 0x375e28a847b031e 0x1ee26ecc63f0d99 0x37ce0888ded8216 0x2af62f186111579) (w 0x36626fac6711af9 0x37de07f81010206 0x1aca6fcc37b1595 0x13c0834dfb867a)) (q (w 0x133a6fec2f505e6 0x133a6ffc06100ca 0x1aea700c05700b6 0x1af2701c69d0a66) (w 0x14d44954e0591d6 0x1012703c0070a66 0x120400a4e098bda 0x1c50a4481890a))) (q (q (w 0x28560038ad4890b 0x32372c0070dc9 0x1c374400d800e 0x263e003898e8dd3) (w 0x1baa37ac0070de9 0x1c37846eb800e 0x1cc600387308de3 0x1cba399c0070e65)) (q (w 0x1c377472f800e 0x8ae003822a8ddf 0x2f1256ac00716b1 0x1c4954b59800e) (w 0x2e060038b809257 0x333a5e2c00718a9 0x1c6ce4c55800e 0x31c60038c70999f)))))) (q (q (q (q (q (w 0x36aa41fc007107d 0x1c6d24d9d800e 0x1e0038d189b4b 0x346603b81f70441) (w 0x36ae378872703dd 0x72a705c6f10e61 0xa344954e0d8e32 0x384647183029c1f)) (q (w 0x16540fc85f50bb9 0x385603f82189c27 0x195270bcda50831 0x1fc0ab4e198c82) (w 0x1cbc39281ec9c37 0x278630089e09c3b 0x1ee270fc59119ad 0x22ac00f80150036))) (q (q (w 0x388e37a84189c43 0x389623883dd0809 0xb8c58082c30f11 0x127409084ca9c4f) (w 0x1a6430c892a9c53 0x38ae35986b50d36 0x38b611080370435 0x16360d684d50b19)) (q (w 0x54217dc1bd05f5 0xc02717c1191c02 0x133a718c67d0236 0x16ea719cc3707ea) (w 0x38d616a82d7005a 0x17b425482d30b5d 0x18ac2e745af8796 0x36943a783e303d2)))) (q (q (q (w 0x7a649584190ea6 0x1d3e29a83dd0965 0xf841f18da50ea1 0x248e37489229c6f) (w 0x177a71cc1c505a9 0x366271dc1fb07de 0x11c44c74e3d8156 0xf141e6856f094e)) (q (w 0x14b429487529c7f 0x390e134862e9c83 0xc044d6c1f11359 0x26b45114e45860a) (w 0x39c53f49ad860a 0x388a724c51b1c8f 0x3940698e4b878a 0xf7424789e3094a))) (q (q (w 0x1040ac4e4d87c6 0xbd2727c3d70072 0x178a728c2b301fe 0xaac4194e5383f2) (w 0x16c440085b29cab 0x2006309860f0842 0x37d272bc3751191 0xd143f24df58236)) (q (w 0x396e02d89d29cb3 0x177272ec5b51169 0x1942ed4e5f8be2 0x184c3088e618bba) (w 0x80456985e29cc7 0x20ca732c6130c22 0x278c3f24e67841e 0x9bc0f74e698192))))) (q (q (q (q (w 0x80c4e985e29cd7 0x39be08d83029cdb 0x39c634b852f05dd 0xb5a739c8ef10bd) (w 0x2e40ac4e759cb2 0x45c3a44e7782ae 0x285435e4e79821a 0x39f6070813a9cf7)) (q (w 0xc0273fc3310e61 0x1782664c2ff1992 0x3fc6ca4e8187b6 0xc1c1ed8a669d07) (w 0xbdc3338a5894cf 0x3a1e07a89749d0b 0x24f20adc15b02f9 0x12d249ec7491cf2))) (q (q (w 0x3bc3a44e798202 0x3b40b14e8981da 0x3a361938ad09d17 0x2b72747c3cb1169) (w 0x46c0ab4add80c2 0x18c02f89b49d23 0xf0c1e58e5c9d27 0x3a560e18e5d8c1e)) (q (w 0x184430a852714e9 0x3a6622a8e229d2f 0x1f9274dce6313a5 0x39544398e9d8322) (w 0x395451088729d3f 0x184430a86cd06ae 0x20ca750c8ab1d3e 0x254c42f4ea38bf2)))) (q (q (q (w 0x232475185dd03f2 0x184c3088e9f1d42 0x20cc72a88730512 0x24742d94e9f9156) (w 0x183c11d8237116a 0x18445b64ea18c26 0x29441794b6d8c26 0x3a9e19f87e49d4b)) (q (w 0x2e7452c4ea98726 0xcdc3f24b9d81fe 0x2322756c3931d57 0x18541ab835f0d9a) (w 0xa247544eaf8c22 0x3aa672a88731d5e 0x217a758c95b0995 0x2df2759cea9024e))) (q (q (w 0x1f1407083cb1d56 0x3ac415f84d51096 0x39544398eb31afa 0x384c45a81f91d3e) (w 0x20cc754885f0c22 0xd5c756884a9d3f 0x3994756c305057e 0x178c74f89d300c6)) (q (w 0x1844754885f03f2 0x21cc1448613084e 0x1772732c8331caa 0x184c30880651d46) (w 0x1c8c124822a9d3f 0x3ace2ac8e649d53 0x21cc759898d1191 0x78c73285271caa)))))))) (q (q (q (q (q (q (q (w 0x3a8c30886130bba 0x2db475685d4931b 0x130c4c6885f03f2 0x51c74f89d3097a) (w 0x39544398289084e 0x394a2eace651066 0x17824c6c6130c22 0x176a729c6111d46)) (q (w 0x184c3088e53041e 0x1f922eac5d51066 0xe6415687a5031a 0x3954439828906be) (w 0x395475388729ca7 0x3a7e0c487e49ccb 0x3aac751ce490fc9 0x21ca756ce5510e6))) (q (q (w 0x2322759ce551d56 0x1b32626c35f189a 0x3ad630886150a8a 0xa2475bce9d0735) (w 0x15344558e5510e6 0x35d430886150d9a 0x35d672a88730512 0x360e72a8d8310e5)) (q (w 0x217c75cc2bf05fd 0x35d44648d831a36 0x212c72a88730512 0x1a147504d759d5a) (w 0x3d45834d83916a 0x3ab601681c89d43 0x31326bace651ae9 0x3136308861506ae)))) (q (q (q (w 0x6443e28b051155 0x53a582c1850312 0x4543e24e65822a 0x21cc3f28189160a) (w 0x1d22582c3991caa 0xc1275dc0771b7e 0x18546c74ebd8236 0xe1c6d64d8f8c22)) (q (w 0x3b060cb83989d7f 0x2332761c3571b59 0x14d46ce4ec586f2 0x3b2619c8d1a9d8f) (w 0x3b22765c1130605 0x14345184ec98512 0x2b5e1f08ad69d9b 0x2be61f3810315f1))) (q (q (w 0x3b3e34c85050d5d 0x2b2a768ce87029d 0xd5c6894ed3870e 0x256c2684ed58c22) (w 0x6141cc495b824e 0x3d459f4e939d26 0x2b7408d82089daf 0x8341034ed982ae)) (q (w 0xbf4104420d80b2 0x82c2d94edb9bfe 0x35d4309860f041e 0x217c72982049dbb) (w 0x81611b85d51aea 0xfd2729c7330f05 0x82c2da4edf80ca 0xf5c4198ee1841e))))) (q (q (q (q (w 0x35d43078421001e 0x1a5c4cb87e49dc7 0x3b961078d831096 0x8dc45a8ee3040e) (w 0x133a771c5d51aea 0x151c0c9807113d6 0x1f124f5ce5510e6 0xab43d289eb1b02)) (q (w 0x8dc2ea8d75041a 0x2cd444f82051066 0x22f42138edf1dc6 0x8166ba81e30baa) (w 0x1f924f5cee51ae9 0x39544398289147a 0x36061f0889e947b 0x319c42f4ee389aa))) (q (q (w 0xd5c1af884b05c2 0xe6c1cc8a3d064e 0x1f140c9820b0512 0x1e9410288091dc6) (w 0x35d40f189eb055a 0x175445e8e5510e6 0x15c436642059066 0x6141ab8ed502b2)) (q (w 0x12a41cd83930192 0x184430a848f1d56 0x83472a88730512 0x175410288c9046e) (w 0x35d44198ee10786 0xd5c75a45718c1e 0x15c419c889f0726 0x20cc1078d831096)))) (q (q (q (w 0x35d472a88730512 0x15c645a82051192 0x15146ff8db70411 0xf6c77183e1113e) (w 0x78c11b85711012 0x23242ea88bd1aea 0xd5c5824571840a 0x83414484df1d6a)) (q (w 0x175434382371aea 0x21cc2b882051192 0x399c6ba49eb9caa 0x27ae4f588aa960b) (w 0x151475a8edb162d 0x202476f83e1113e 0x35d40f18427046e 0x81446485d5117a))) (q (q (w 0x2df2102c9eb1156 0x38419c82dd1d2a 0x1f1440086851096 0x395443988ab0ae2) (w 0x35d47338205116a 0x39740e182d4840b 0xce43598da70cc2 0x2004342884b0a1a)) (q (w 0x39544398205160a 0x20066c188328ae3 0x1bec0cc819700e5 0x11d4374839b081a) (w 0x71c4c784931d66 0xf2c1f285ab17b2 0x164414488890c0a 0x179c4048acf08b6)))))) (q (q (q (q (q (w 0x22d472a8873040a 0x78c2ea88bd0ae2 0x14344f646fb9aea 0x15c445a82e10192) (w 0x82c37d884b040a 0xc9c75b45719aea 0x21cc10282890ae2 0x27b2102c8331caa)) (q (w 0x1f9445585718a1e 0x32405e849f09a6 0x1a4415f89a50cfe 0x10ac11b86150412) (w 0x1a0c10585d50c26 0x83c6c18205118a 0x2f0c3e2449f9aea 0x2ad4349889f09b2))) (q (q (w 0x231434185d5117a 0x7dc42f820f040a 0x231436d8d75093e 0x3a7451046fb840a) (w 0x1bec4558e5510e6 0xd7c36788c88df7 0x395443989c30df6 0x83c24f81f710be)) (q (w 0x127e10288c51aea 0x2b7434484d718f5 0x5c1658a3d030a 0x8dc30a82ed0412) (w 0x1754309842b0476 0x212c6ba8205118a 0x2cd445a42cb893e 0x22f4344c6891dba)))) (q (q (q (w 0x23146ba81e30baa 0x39a40ac46fb840a 0x1754106889f0df6 0x1bee0c28d75046e) (w 0x61437d84d71db1 0x231411b85d5041a 0x29da37dcd75040a 0x1a440ab866f02ee)) (q (w 0x1754106811b09ae 0x217c6ba820f046e 0x5de10288c50596 0xa2453b8357072d) (w 0x83c34883390df6 0x2314165885f1aea 0x21cc24f884b040a 0xb2c42f81131caa))) (q (q (w 0x22f40bb889f0d12 0x81446281e30baa 0x397425241779aea 0x22ac44f850d091e) (w 0x5dc34984d909ae 0x82c1078205118a 0x2cd445e41779aea 0x22d46ba81e30baa)) (q (w 0x1a3410288c50d02 0x35d41078205118a 0x134c76688aa8417 0x2314349820b113e) (w 0x1f146ba820f040a 0x212c72a887302ee 0x1b6c455420b893e 0x1f141058ecd041f))))) (q (q (q (q (w 0x21cc24f884b02ee 0x20cc10288c51caa 0x81634b86b082ef 0x384105c3cb122d) (w 0x18440bb86528597 0x127e36e83978c1e 0x22f22eac6cf072d 0x18443098cb1196e)) (q (w 0x23243418a95113e 0x27fc43946898baa 0x212c2ea88c9093e 0x2a6442f45d58d12) (w 0x184c3088b6d0bba 0xe5c2ea820e8d13 0x18440cb8a0e8bab 0x127c43981770c1e))) (q (q (w 0xe5c10785d50f8a 0xe5e2808a14841f 0x83e10786031065 0x1f9224fc3cb0b4d) (w 0x3845be45d58316 0x27ae24684a68df7 0x24c2507c05f07e9 0x175623788ab0baa)) (q (w 0x1c46c78d810815 0x109c21087a50916 0xdec3634a2188de 0x28f636b86110c2a) (w 0x29de06e80cd1789 0x183c30885d50cad 0x133c44f45d582ee 0x2c161b983ac959f)))) (q (q (q (w 0x212c58bc9730fc9 0x10342ff8e8e978b 0x12243d2807108de 0x5dc32985e50cae) (w 0x2f66419860f0c22 0x1752633cb810e5d 0x4e22eac7c517b2 0x143465a4bd981ee)) (q (w 0x32ae2978caa98f7 0x83c4628c7b1b05 0x28f44648833178a 0x2f1643986e11156) (w 0xadc09d80b50cd1 0x10341e786eb019a 0x297652e82d6816b 0x169a58bcb171191))) (q (q (w 0xd3a6bac5ab18da 0x31ec4254d81864e 0x28f42ff88b5162e 0x83c46286e11156) (w 0x2c5e4398bc51066 0x2f1629886290d75 0x24c22eacb170ba9 0x11bc3e28b17832e)) (q (w 0x5dc30786110caa 0x3b342ea4d838baa 0x334c2d54d8f8f8a 0xf2c5ca8bb51772) (w 0x65c44486050a1a 0x22d42c88bc71892 0x23142f581970bfe 0x360c6c78833041e))))))) (q (q (q (q (q (q (w 0xe526c1c5d50f8a 0x217c4e98c4d1d4e 0x17e45b685db1cc6 0x65c30984270c22) (w 0x17546c188bd1066 0xf845674d838f8a 0x23142f5840b07b6 0x2644da4acf841e)) (q (w 0x217c07f889f1c76 0x3d456788bd16da 0x1e940388193027a 0x15d42c0857d0912) (w 0x8dc308865508de 0x5dc309860f084e 0x2d22bac6d5071a 0xa3c038813d1022))) (q (q (w 0x2ec4397822b0e6e 0x22243028bdf0736 0xce4358861b0b22 0x2d634b820f118a) (w 0x3842bec3cb16f9 0x1032567c3390b03 0x268c7054d8f8796 0x24641cc8b8b0c56)) (q (w 0x2f7c444860506be 0xf7c30d8cd29bff 0x141420285a70b56 0x363c03783cb186a) (w 0x164462488890c0a 0x1c740e44c359096 0x16ac378861b1b1f 0x20441e580df0b4e)))) (q (q (q (w 0x222409e813f0156 0x22d42c8820f118a 0x11f43ab8d9e9cab 0x1c403683fd1bfe) (w 0x164462b8c4900de 0x30223abc8b51caa 0x37fe1e58c098a0a 0x2b3c61a8e9f0ead)) (q (w 0x17e42ff88bd116a 0x1b5446485750bca 0x1bbc3b945759156 0x1d663ac847c8eaf) (w 0x1f146c185751065 0x33c09d45758baa 0xf9c4044d8381f2 0x22ac24487a49cab))) (q (q (w 0x30d272ec1970326 0x122451088c9016a 0x22f42f28e5d08de 0x20cc2ff88b50bf2) (w 0x18440bb86530cae 0x24c445540b58c1e 0x195c2378e5d016a 0x5dc30786110aea)) (q (w 0x1cda05ac7c50baa 0xd6c5fa45758dd2 0x1f1613787328bab 0x288634c84e50d5d) (w 0x2fd646a812f11e1 0x30d607c80fd0de9 0x263272ec5a505a9 0x1baa731c8bd07b6))))) (q (q (q (q (w 0x18c4e94e67804a 0x7e44c683051d2b 0x1a142dc4e9f884e 0x245a753c8b5123a) (w 0x65c6944eb38786 0x14bc74b88c89a53 0x12c0248e849d2f 0x263445e4eb581fe)) (q (w 0x3a9e1e18ea6931b 0x101275bc22b0e45 0x7ba76ac45508b2 0xd6c3984eb79d6e) (w 0x24040c04ed986c2 0x3b6e0c683949203 0x3b7605a811311a1 0x5c02e816302f5))) (q (q (w 0x10ac11d8237040e 0x3a246c988b49dc3 0x23140f181f71012 0x25d2772c0b5041e) (w 0x3b941814ee79022 0x20cc6be88bd07c2 0x3ba605a8113057e 0x23ec5778ebb1dc1)) (q (w 0xc0c0d085470016 0x3ba444f84d50236 0x3aee05a8815057e 0x262770c48f1b2d) (w 0x8dc692814f00ee 0x5f474580b5084e 0xe2c05a842b136a 0x8621c5c2370476)))) (q (q (q (w 0x1d240f1807d03a6 0x3d4085811105f2 0x5dc0d088330716 0x149c1af86b7016a) (w 0x21cc75d885f1242 0x3aee37083ac9d17 0x2d40d6817706e6 0x5dc1ab8eba9dd3)) (q (w 0x39b275dc0b5035a 0x184c21382370c22 0x53c02d8c869cdb 0x6b430986111cd2) (w 0x8442ed4c87816a 0x321c73689d30bc6 0x12bc30984270c22 0x2d40d68e69029e))) (q (q (w 0x4041e686f4990f 0xf8458384090206 0x3b8420c8c87117a 0x18140a78069091e) (w 0x217c05a81ad1112 0x186c4954c879cd2 0xebc19386b11892 0x9bc59288b50dc2)) (q (w 0x1d2415886650572 0x42c08882f505f2 0x14cc7348c8701ea 0x3aec46986bd08ba) (w 0x1a5c0bb88890c0a 0x3ba442f80b5035a 0x38043a44c879d16 0x380605a815715de)))))) (q (q (q (q (q (w 0x13546df8547022a 0x3a2c0d68c87113e 0x68405a4c87816a 0x212c72c8ea29cdb) (w 0x3a22643c8ab190e 0x2d40a9815700ee 0x3a8e08980b49d17 0x2d41ed8ee31319)) (q (w 0x35f477288bc931b 0xafc1818833131a 0x22f417e8abc931b 0x45c583832513a6) (w 0x1854119898d01ea 0x109c11d88150c22 0x123c25788c90c26 0x1b5432b4325816a))) (q (q (w 0x22d41e5840d08de 0x1dc03e874915c2 0x5dc307861100d2 0x78c17c498d816a) (w 0x149c7578abd1d77 0xf6c77188d5117a 0x26340a78ed101ea 0x217c7348e6d1066)) (q (w 0x8ec40a8233064a 0x21cc46480b50c26 0x20cc4c68158864b 0x2d41928e691cda) (w 0xc9664388c91156 0x5dc19286d91269 0x321c46488ab016a 0x212c5a387e4864b)))) (q (q (q (w 0x1f92192c48f064a 0x1274700481581ce 0x135408a81a111e6 0xc9444f8545016a) (w 0xc964558c871192 0x83c46285ed1001 0x263619288018bca 0xc9410785eb1189)) (q (w 0x13c0808ec6990f 0xce44df82f511a6 0x2224302835f0d2e 0x184457d4e018566) (w 0x179445581770c1e 0x1a2445e4afb864a 0xc942f28833190e 0x2bec439898d1096))) (q (q (w 0x153475789b08d13 0x21cc4c6884b1156 0x20cc5b6885f15f6 0x1a2446485dd03c6) (w 0x184464388bd0c26 0x1e92192c3250bca 0x36045c1468988f6 0x22ae192817711a6)) (q (w 0x22f476e83571d89 0x20cc75182bf1afa 0x263619288c90a5e 0x23741cc8e0f0f49) (w 0x269c0c2819d08b6 0x1b044ac838b04de 0xd7c07a8ea506f2 0x2f544c6885f1316))))) (q (q (q (q (w 0x2d44448605071a 0x10ac213855f0aba 0xc94464852f095e 0x614535438b9066) (w 0xc9429788ab1317 0xe2e464838b10e6 0x3a7c0f18ad71179 0x263605a84af1b5a)) (q (w 0xde44d388cd1cc5 0xc94297898d06ae 0x23244198e0110be 0x22aa1c5c38b1096) (w 0xc94464852f033e 0xe2e1c58873016a 0x3afa455ce9b0bb5 0x2dbc45e8ad703c6))) (q (q (w 0x3a5c05a86131066 0xc92464c3250716 0x17e4104498d9d3a 0x74c57dc2230432) (w 0x349408581110e92 0x2d40bb823700fe 0x30a6614832496db 0x24aa612c5111849)) (q (w 0xe54133828d06b2 0x217c44486050736 0xd741cc4c879192 0xcb419e87330516) (w 0x14a46128419190e 0x2db43d28c290a5a 0x21cc4198e69131a 0x217c19288890c0a)))) (q (q (q (w 0x3932145c84b1192 0x1f9425b8b6d8d32 0x36cc19380f50d66 0x18141bd819f074a) (w 0x123c25781771112 0xc9405a855f0a1a 0xe2c1458e69041e 0x30a608186ea8517)) (q (w 0x109c30885f91155 0x66414748ab8c26 0xe4c1ca87370482 0x2bf408082f10dd2) (w 0x22f46298ad703d6 0xb5c16a802d1156 0x217c15984af1112 0xc94419828b1192))) (q (q (w 0x22ae26d815685e3 0xbc61458eab05e1 0xe2c1788a3d10e5 0x22f60f58af885e3) (w 0x144438d8e2b0395 0x2224302892b0e5e 0x158c1cd4a3d864a 0xd7451e82411b72)) (q (w 0x28f619282b306b2 0x40c0808575051d 0xbd413282410332 0x28f41c983951362) (w 0x222416b82d5005a 0xa2c464885f0566 0x21cc17885290a5a 0xa2c4398eab064a)))))))))) (q (q (q (q (q (w 0x9ac13985ca8517 0xa2c1bd86cc8aeb 0x18541c582f10a4e 0x26341ca428b8c22) (w 0x46c468835705e3 0xe2e145889f016a 0x32403e898b029d 0xb1c0fb82d70e92)) (q (w 0x184618083050562 0x2d408d83251066 0xe2c425828b113e 0x21cc178887306ae) (w 0x37f4006870a8717 0x13c055802d0c2b 0x223447789b105aa 0x313417848c98566))) (q (q (w 0xe2c42f828b113e 0xe41eb42f190e6 0x31ec7538da68717 0x184c307823b046e) (w 0x20cc192820f118a 0xc9408d8610841f 0x20cc145889f06ae 0x1846107884b016a)) (q (w 0x184442f88151119 0x2472308c20f1096 0x1f9410c850f13da 0x8ec11b80c90296) (w 0x8de19280b502ee 0xc940c28a5f0fc9 0x2b84747840c918b 0x1dc3d2874908f6)))) (q (q (q (w 0x2d4034807d00fe 0x63c3d24749864a 0x1f940468a5f0142 0x53c0778e89046e) (w 0x10841198e8b0e92 0x2d419288c502ee 0x227c05a8833022a 0x395c18040a18516)) (q (w 0x22d20bbc2b114a2 0x1042dc87e50ae2 0xc040fb8671127a 0xc94309860f060a) (w 0x53a119c373016a 0x7dc49e807d118a 0x8cc1b980b5060a 0x5dc40a82db0386))) (q (q (w 0x5dc464885e82ef 0x1844145812d1112 0x2d4419820f1096 0x46c739417785e2) (w 0x227c05a817701ea 0x83c42586110516 0x286050884b1cb2 0x27020bbc3cb1219)) (q (w 0x8ce682820f8cce 0x6140d486890add 0x38fa178c325016a 0x32474484ad008a) (w 0xc9405a88890c0a 0x11ec69287a48843 0x20cc05a856f0842 0x1f9428788730322))))) (w 0x421864a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,32040223829836485148057604),(5,69823768117495883099291801),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,80273342496796),(25,62871669684270893737582734),(31,6973648475517619445893),(42,549710667148427715454281367700),(51,59848580340445931772117127),(79,3691421725),(80,15771435102),(90,1925272),(95,9408893426019696132256),(97,1121523314164293729),(98,139646432895029),(99,968373436022988947),(163,14966907031),(173,999903581619535899),(179,302085782737004513073710735381),(187,57181383319588),(191,139650191573045),(216,9445881489759424290976),(217,574474002033391384641664237702),(218,70126220951341722831732870),(219,140204444541154),(220,6752269527285920596103),(228,1315079681447600132),(229,1315106069726666756),(236,12886450356),(239,1153058409375604889),(240,1026919682631049348),(244,95042366073926828306492360847609303329589477415157781),(246,1324087980348203014),(247,1324114368627269638),(257,819750800968704134),(258,8523710524),(259,1035923583082487942),(260,1035927981531652230),(261,6778707988),(262,1035925232752582793),(263,53329871134749),(277,1769972931565568044),(281,53330676457501),(283,8670947095279773728917),(298,1153052362061512877),(310,30239925592079),(312,1153027620096778400),(321,571992890495352854),(323,77380661294717441678770326),(325,15771435095),(337,70729281746455554384216209),(350,14905230450026009223186),(356,1040437078246555702),(357,55531176108057),(368,103366241058964),(373,8560320682279045922876),(375,4686022485559986544695),(376,129205569593436),(381,8634116660276118233255),(391,441397847553171511),(397,720660063086346249),(400,12950091770787864870978),(401,311992929939422362203222278210),(402,1925216),(420,117268165960611931365933084),(423,8523620412),(426,17114800359),(438,1053948428495978658),(439,9408893426020367302818),(444,69825297276990),(450,9408893424920318804130),(453,13691822217),(459,2576140873485902440565880637571116),(472,80273342496835),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(491,13691822212),(492,15302434948),(500,12027736550504854511622),(502,8191327264457945718919),(504,126458200178887),(505,47833453879321),(506,126457663250566),(524,15053020595190753755202),(526,923326993851793540),(528,129205502648470),(529,932334193106534532),(532,986377388634980484),(534,119860593524899),(545,1153052362061488304),(562,571992890495377430),(576,8634089656273022886021),(578,314473646127153998484904353836),(589,999919528229519510),(591,59380608049250),(605,139646433239133),(637,140203706269883),(641,572010485097168925),(645,15053020599040051101762),(655,1835229),(658,1747456585514975276),(669,70729281737441757120184473),(672,1013432525396541492),(698,468430992672546863),(702,55529364168724),(704,55529364168729),(710,77379554481079565961142425),(713,222108194734179),(715,15436906723),(727,4464598510128308133941),(730,1062977070777794724),(733,30225580658762184805892100),(745,131407277514886),(746,69826370871355),(747,104465887019161),(778,1744450652739608897723787269685252),(782,1639370194458083372),(786,130307430383788),(790,1648386740300070990),(791,1648378493358686254),(792,1648386740299874350),(800,1144045712428351662),(802,1031430430090764457),(804,77380070940361938091606176),(805,77682671420237203461447816),(850,486445941139406916),(851,83018967040070),(882,1751936540138848260),(883,869298094457880736),(884,1769950938648330244),(885,1787965337157812228),(886,1026874044911419417),(887,1751958533056086060),(888,1823994134176776196),(889,3318039),(890,1842008532686258180),(891,9371630587169709924376),(893,37387422310425),(894,3350797),(896,3252501),(897,3350805),(898,3186967),(900,3252503),(902,9003056068993060806820),(903,3350807),(904,3219739),(906,3350811),(907,3318049),(909,3252517),(911,3350821),(912,3186983),(914,3252519),(916,3350823),(917,14646976032994075500562),(918,14352044320389790793794),(919,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(925,3350833),(926,14499618272979467206722),(927,14942340130748496445506),(928,876636),(931,3350847),(932,1058445429576900712),(934,3318087),(935,69824827506767),(936,224307217989731),(937,14610298737421724516418),(938,216060880781411),(939,1643872141999194156),(940,262472305868950137102397882384),(942,3318111),(945,1040437628137422984),(946,80273342496875),(948,92368775725188),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(959,963850593599782998),(962,819735405523927094),(963,1035908187637710950),(964,684627416702812184),(967,130618134431408136),(968,657604719426961424),(973,8634116662475879710870),(982,50583038238745),(988,1008886589873487968),(994,15089936610131060293671),(997,572011034853392434),(1004,1121499673590669445),(1013,69822476669742844266422359),(1015,1148554808607260825),(1017,7600954875310838702214),(1019,7969754636150751002757),(1021,810728206269186100),(1023,7084373967159050666048),(1024,15772065897),(1026,1148541614803321039),(1028,544992186539229222),(1030,544996034964398118),(1032,544992186538844167),(1035,140200686092433),(1037,15053034108739421585474),(1043,73752924623199417563578428),(1055,2150098844208105591415719610859524),(1065,1117012568181407864),(1075,9150409303414520447096),(1085,8560329705973257527465),(1087,73751559370474933682749588),(1089,1031429879932199060),(1091,9445804950009323200717),(1093,1148555906575147156),(1094,32989040254996),(1096,1116972980930379896),(1098,544994935452770340),(1109,74961665921310322167300232),(1118,468430991934283783),(1126,56631157776466),(1127,29139205824534),(1128,104465887043734),(1129,8523595838),(1130,6308945942),(1131,7248511044),(1132,32989040255001),(1133,9408812373322977894598),(1134,53332622811168),(1135,58337681405923517195878537),(1136,131401304367238),(1137,1071984270166614182),(1138,8187772957),(1139,1153061708313116883),(1140,17593863946257),(1141,67624126308374),(1142,423386197889835033),(1143,34088551882774),(1144,6174728212),(1145,1148536666665402521),(1146,436900847075696657),(1147,84122774044758),(1148,373834506756661273),(1149,1013428673683046536),(1150,972883632652992648),(1151,495453140528439366),(1152,67102983902946036691419280),(1153,6308945990),(1154,77380661348783180349800610),(1155,7969682573058013659200),(1156,106115690905654),(1157,140200014823574),(1159,140200014921878),(1160,8523726942),(1161,123709488251033),(1162,572017632124526614),(1163,5839028244),(1164,8523726910),(1165,140200014946454),(1167,572024229194113079),(1168,69825297129527),(1169,19949268380100378662846468),(1170,75867068865325044331724948),(1171,8633945523490613698722),(1172,30240126828564),(1173,262470492037476332793191841836),(1174,1148549309102653602),(1175,968374537145360519),(1176,6510215200),(1177,100617260548159),(1178,1153061705292841113),(1179,1103500670391599254),(1180,855784545856962695),(1181,106115154387079),(1183,468429891147554852),(1184,134702456684694),(1185,1098981675453816980),(1186,1053947328648847525),(1187,8781695141206178586793),(1188,105565801275564),(1189,106115154460822),(1190,6641553030194527731764),(1191,1044941227764777096),(1192,127554691555464),(1193,571992890495336480),(1194,9408852891972372971662),(1195,1013428677844189334),(1196,69825498669118),(1197,999917328065290406),(1198,827469),(1199,869278850789572744),(1200,4563820564),(1201,1144045712428294318),(1202,8781695137908314874032),(1203,633896030576569881606447734944),(1204,8560158544446727987336),(1205,1153027620230996128),(1206,3578938583871427608588),(1207,10939973686),(1208,9371635123209427206198),(1209,69825498357789),(1210,5839044630),(1211,1040449173949046870),(1212,139646432878613),(1213,8523579452),(1214,571992890495352870),(1215,8188076092),(1216,57181383295046),(1217,9003029041897000100018),(1218,1035946675980648595),(1219,13540387581146570522690),(1220,274854729019115366590001463342),(1223,32039596730626465721270276),(1224,20272877098943706781923050151796162566),(1225,67626274054214),(1226,105011884277870),(1227,8187715613),(1228,13429779179795774930988),(1229,67077457584181),(1230,91812912316438),(1231,32989040255012),(1232,73753108896977124211212436),(1233,57181383041069),(1234,1121496924677243028),(1235,572010484829143110),(1236,6778749010),(1237,6778789970),(1238,631420149206578397316054794390),(1239,3837386668333064380454),(1240,34088551882790),(1241,1148545463630962895),(1242,628940642424331266672850813070),(1243,9999974468),(1244,53332488224785),(1245,15905800284),(1246,8523710556),(1247,571992890495377446),(1248,53331817308189),(1249,140754200363189),(1250,9187541525778134745284),(1251,90713266470932),(1252,67076383842357),(1253,83566440677397),(1254,125357211033664),(1255,105007051874342),(1256,436900847075991577),(1257,117661570228358),(1258,1121523865665052825),(1259,1153058409375637720),(1260,9445602264932790042685),(1261,77380034150470326601253037),(1262,35737349365785),(1263,77380034159485224383807692),(1264,136904567357609),(1265,5838708756),(1266,9445854489604888641688),(1267,1148555905367113890),(1268,4685909891719534927897),(1269,14160723988),(1270,6778748948),(1271,1153027620096827559),(1272,12079800341),(1273,114905475416096),(1274,140754200363237),(1275,73753035317191151377662044),(1276,35737819324441),(1277,50581091942420),(1278,136904768684213),(1279,69825498456117),(1280,9003042535651304448173),(1281,55531847196697),(1282,30240126828569),(1283,7248510996),(1284,7248551956),(1285,59380137893913),(1286,77380034159485224383545516),(1287,126457663250575),(1288,125356405727284),(1289,810701262730567705),(1290,314470321470415540720478142508),(1291,5838905373),(1292,1071984268623085677),(1293,1098981675453816996),(1294,125356539945014),(1295,67076383940677),(1296,7248535643),(1297,77077654900915705845399702),(1298,572024229395554366),(1299,810701263603138593),(1300,53330877587476),(1301,6778667037),(1302,1026926274331279380),(1303,67623992074260),(1304,50581897388057),(1305,864790095776677913),(1306,486445941139210300),(1307,6174695484),(1308,8633945525140149616802),(1309,6174572604),(1311,1035926876180766772),(1312,11275083869),(1313,55531511455769),(1314,53330877587481),(1315,1098977826827509908),(1316,29140413874201),(1317,105559626096665),(1318,92368640614409),(1319,13221117972),(1320,69825297104947),(1321,17593863929861),(1322,53331817504836),(1323,53331817111572),(1324,391858252256043033),(1325,8781695141208258961583),(1326,58337681351875366213795860),(1327,53332622442525),(1328,50583373783065),(1329,53332152852505),(1330,69825498636358),(1331,60151070112832410555760727),(1332,100617461874751),(1333,6510329888),(1334,9187577554574818066584),(1335,869295345343258793),(1336,30240126844950),(1337,45633423851542),(1338,1148555359906676919),(1339,144296838723706290810587421937615168020501),(1340,238708374114467845),(1341,105007723020320),(1342,6174507059),(1343,50581561843732),(1344,29140413816857),(1345,30240126771225),(1346,1143983578276077593),(1347,572010485164728400),(1348,104465886789683),(1349,1026926274331426880),(1350,1144031964371361887),(1351,572010485164728352),(1352,7674606730971398152334),(1353,53332152852509),(1354,1121530463204860057),(1355,67103352927916547201744948),(1356,752170961121763381),(1357,1157564758922084416),(1358,3557179421),(1359,1144039658134143058),(1360,117653515968562),(1361,999887088206897294),(1362,6778232852),(1363,6778232857),(1364,9999974482),(1365,50582098714653),(1366,125359358738457),(1367,4058752127208035762198),(1368,100059182211093),(1369,5838708761),(1370,1153058410180911319),(1371,5503164436),(1372,136905574113505),(1373,1121523316177813670),(1374,631419243840446821342454792354),(1375,972895730301067411),(1376,57181382934548),(1377,5172593872878760172897590335242388),(1378,680061137596874760),(1379,8302003222551192674454),(1380,9482639869913793790012),(1381,1153061709118447806),(1382,1026926273660190740),(1383,55529699713049),(1384,8523317277),(1385,109413689344135),(1386,14647138180723541983236),(1388,77379812613877415105822880),(1389,752161617890566242),(1390,972869339471618183),(1391,73752444805181622010978437),(1392,1031423831812808851),(1393,9445786914167584997536),(1394,118209782243481),(1395,9445746394417134690464),(1396,1071983720075149383),(1397,6980149325),(1398,12818833502),(1399,972865490711134341),(1400,140754200355032),(1401,136904701649112),(1402,9445602264932722991264),(1403,77379886400858108795830432),(1405,55012618830098828113281158),(1406,56631157776406),(1407,1148524020133937318),(1408,103366240837765),(1409,5172633490890096238072543470485671),(1410,1153027619761291424),(1411,56630687973398),(1412,136349442048082),(1413,1044962122310688903),(1414,663629),(1415,1153061708313157822),(1416,124807187701924),(1417,124806717800596),(1418,130303671771268),(1419,53331683188761),(1420,127008962560166),(1421,1153027619627049120),(1422,1040432131183132807),(1423,77380661348778229326250146),(1424,17046683741),(1425,7248248861),(1426,1031423832416747653),(1427,131403921899695),(1428,100617462079638),(1429,9408852906269715611798),(1430,1035933473250533440),(1431,999899734335553686),(1432,77077654900917355112841366),(1433,14942159953224739758086),(1434,56631627538470),(1435,1148524020133961878),(1436,9408893446911222489250),(1437,7969961829224420925593),(1438,77379886544978794094362786),(1439,6912925718),(1440,10201768071),(1441,104465887043719),(1442,9408970012502665863330),(1443,5503361053),(1444,1071984270167023814),(1445,106115154362518),(1446,100059920703542),(1447,9445881505702812680354),(1448,126450682830909),(1449,140200014921881),(1450,140200014946457),(1451,1121499673590669476),(1452,32040260876464610472935428),(1453,139653278580805),(1454,1144039658134380649),(1455,1026920778719633462),(1456,12080128061),(1457,968379483134885942),(1458,1026919679208005684),(1459,9408893446910551335048),(1460,1148544910586355878),(1461,6752319063033396625460),(1462,37178380077272472786321437),(1463,1148544913740587177),(1464,1148544913941913769),(1465,9445881501854723227808),(1466,131400163344446),(1467,1098981675319574661),(1468,486445941139406884),(1469,6936790980428728860740),(1470,37387422310420),(1471,118210252169397),(1472,14647012062339038109700),(1473,869298093987987519),(1474,1270064574820999191),(1475,50583038042137),(1476,34088551628819),(1477,34088551653395),(1478,118210453495986),(1479,118210453495989),(1480,9150553440594842026038),(1481,4501496501875354673202),(1482,6510305348),(1483,454892702778163205),(1484,69825498669088),(1485,77078171589914098054824056),(1486,391851654649405465),(1487,981897982156210240),(1488,69822679752751),(1489,1144034165945630846),(1490,6778749015),(1491,876604),(1492,9408852909568585629841),(1493,549493036112371767),(1494,6174548027),(1495,6174498845),(1496,69827176046639),(1497,753731),(1498,55531511422981),(1499,30239858483222),(1500,50581897322528),(1501,51682885427225),(1502,1004420927289540672),(1503,468430992672219143),(1504,31435871794158843363450912),(1505,56630687752217),(1506,572024229798355023),(1507,3837386691975785865248),(1508,3837377684772437008389),(1509,9445881511203122577584),(1510,486445941273698372),(1511,119687567288490562035482690),(1512,9445881489759759950000),(1513,8523702366),(1514,69825297129531),(1515,1153061707843354814),(1516,247715573369307155),(1517,572024229395554336),(1518,125351036657685),(1519,69823350923296),(1520,4021845122763840700453),(1521,108312969494662),(1522,3837377682025805750308),(1523,1026940575633997924),(1524,123314455468331288261861442),(1525,1148555359436914878),(1526,968378385771675814),(1527,1148548761762906235),(1528,1783486482179801134),(1529,58830852235332),(1530,423388948346445849),(1531,47833453633555),(1532,269902968788186869195566759980),(1533,269902968788186869195566759997),(1534,1837529677708247086),(1535,571992890025566240),(1536,1044962122311065775),(1537,981902380337037398),(1538,12684615772),(1539,1148548762098712766),(1540,745540),(1541,9408893441963420123298),(1542,468429891281420293),(1543,1819515279198765102),(1544,123160135065804),(1545,53332488609824),(1546,108308875231240),(1547,1148554809681100897),(1548,77380661366798129219485894),(1549,9445881505701806047394),(1550,67076719386653),(1551,122408425186410819356295234),(1552,119688342092277903713206338),(1553,140202162446514),(1554,53331481591825),(1555,1053948428160475298),(1556,119989097627488584571437060),(1557,134153036538019),(1558,1130537659036631188),(1559,56630687506451),(1560,70126220933327874010955926),(1561,12684329028),(1562,15089828501747556081668),(1563,69823657410009289765077124),(1564,140202162446517),(1565,140754200461481),(1566,1148554810553598168),(1567,468427692862636064),(1568,631416522428763731119649030182),(1569,131407076188294),(1570,67103426624814250410000526),(1571,364830604627484694),(1572,57181383442509),(1573,631420755293017883389604470946),(1575,468430991464718404),(1576,9187509969790390550692),(1577,463906499438460975),(1578,2150168177918503742550628370685956),(1579,468430992672694351),(1580,6174761020),(1581,1153058410180829337),(1582,1765480330611507246),(1583,33539064520742),(1584,7674638256168252850309),(1585,9408902454111483855017),(1586,855784546461147305),(1587,2150098843603716468584700197396484),(1588,6778748988),(1589,1148538315999994054),(1590,1315111018065862660),(1591,53332622417945),(1592,230277703712709546330472767494),(1593,53332622385169),(1594,53332622712861),(1595,1376349),(1596,1148554810553540824),(1597,99513923313761),(1598,7969961814378463568020),(1599,57181383213064),(1600,69521536635570077949935753),(1601,1044961020786016365),(1602,11274723349),(1604,7969817696441138839687),(1605,1067410293070250052),(1606,8191327264458147291289),(1607,131404995559591),(1608,7969808679346279424133),(1609,75264155563089663045582945),(1610,7969961814377993674887),(1611,140204444549336),(1612,8486475169637499846790),(1613,8486475169633473290374),(1614,6198795139783477764230),(1615,118757524643975),(1616,495453140528414807),(1617,126455112474729),(1618,972865490711117959),(1619,73753035317174659844440212),(1620,77077212210583682084364422),(1621,6752080354657738432599),(1622,9003056068993060610221),(1623,720660063085305865),(1624,9187550532977523703905),(1625,9003074085041173471396),(1626,99513923313756),(1627,69825901371479),(1628,1144006671241846871),(1629,17114800357),(1630,6912983127),(1631,1121526065091354820),(1632,100616589467780),(1633,69825162911773),(1634,91816133959767),(1635,1153052358302605393),(1636,8486358058452854882472),(1637,1121527164602982497),(1638,1153058410180960485),(1639,2576128490155799620174094440783916),(1640,10810269458237556883522),(1641,2150158270771006118238528899162116),(1642,633902377769191259588846256290),(1643,57181383442468),(1644,6913040420),(1645,9408965514402811355326),(1646,6778667028),(1647,53332421566496),(1648,6376087572),(1649,495453140528439383),(1650,12818833518),(1651,633896029395852145253445492884),(1652,8523358237),(1653,794691),(1654,45084540379156),(1655,548917),(1656,549493036112338997),(1657,67074706038837),(1658,572010484829003805),(1659,67),(1660,1153061707239112879),(1661,391843405828882440),(1662,1031427680908943508),(1663,1153061709118496990),(1664,47834259283990),(1665,292763116192899092),(1666,35737685082141),(1667,35737819324445),(1668,75323526398020),(1669,8191295734861366821014),(1670,1031423831812767891),(1671,140200685936793),(1672,972883632652992660),(1673,1153061708313141438),(1674,140754602811582),(1675,30240126771220),(1676,8560113505701406646407),(1677,571992890830938160),(1678,17593863929873),(1679,1153027620231151769),(1680,972895731106570390),(1681,9187491964736656031892),(1682,761192459732680849),(1683,571992890830938144),(1684,436884902144024601),(1685,9445804950007712161961),(1686,1121499673456427156),(1687,1121523865665151129),(1688,1153058410180960472),(1689,9445854496202428293336),(1690,999917878962176135),(1691,1121530463204942039),(1692,75264192600716641195188359),(1693,73753035317191154062360708),(1694,140754200338648),(1695,572010484829003831),(1696,6644531220),(1697,114905475432540),(1698,1130525566757953671),(1699,292768064666312729),(1700,35738288889881),(1701,720660062952030343),(1702,9445881507354093682848),(1703,9003042531802678108308),(1704,77380661308244735987212496),(1705,12080816263),(1706,292766964349378577),(1707,9003056070092773687460),(1708,6979870728),(1709,1153061706366836926),(1710,999919528296767623),(1711,1121530463137759401),(1712,140754200232105),(1713,35737685082148),(1714,1062977070777794597),(1715,436884902144081949),(1716,9445881511201579065520),(1717,69521425955105635693084806),(1718,6510231620),(1719,83016819294246),(1720,999919528296767638),(1721,100616455241875),(1722,88255422209552704338296836),(1723,1648386740299874343),(1724,1148524020133838998),(1725,116011228913814),(1726,1040432131183288470),(1727,1013428673683046548),(1728,12684615777),(1729,47830433685512),(1730,98410317651988),(1731,1031423832416878740),(1732,1031424932129833108),(1733,311992929976338370547801489474),(1734,824246703007891592),(1735,1819482839713095684),(1736,47832447107091),(1737,1031424932129874068),(1738,423386197419933718),(1739,8187953229),(1740,163423802254450952530827460612),(1741,1148545463832068262),(1742,20272877106370138091793196425368715270),(1743,88859885128367218314625030),(1744,1040457421293019305),(1745,9445881507353758015650),(1746,1842008535035191302),(1747,6510116924),(1748,67103426629303556386209934),(1749,30830043577577798159613956),(1750,104465886920857),(1751,67076383744045),(1752,9002826357370961207429),(1753,74961665921310322167300244),(1754,436900847076040773),(1755,8302034750497363517593),(1756,50581092057133),(1757,391858251249369095),(1758,57180443762696),(1759,7969961813278951940243),(1760,69825498636310),(1761,69825498415133),(1762,490949539357368390),(1763,1031423832416788613),(1764,100617059377302),(1765,1153058408234393753),(1766,1148554810553540761),(1767,9408852905718818726041),(1768,136904298635417),(1769,1121530463204942017),(1770,140204444647656),(1771,6509797393),(1772,9408965504507206680751),(1773,8560104494653659848837),(1774,140204444647593),(1775,1148554810553598177),(1776,15906414724),(1777,15906414729),(1778,77077802650529023699435670),(1779,1130525566757953686),(1780,69826371133527),(1781,1148554809747972277),(1782,8264830478786988376160),(1783,6510272532),(1784,10000015447),(1785,1008890439305035872),(1786,9039945045841385169049),(1787,215421516141055859897210675204),(1788,1153061709118447809),(1789,67076383842349),(1790,84023517582450822507331602),(1791,827483),(1793,69826371084375),(1794,572017629976780822),(1795,2576128491667288936085707345477676),(1796,544991085618315332),(1797,262463237744553761983627837444),(1798,1747451633954234372),(1800,8781695141205171814550),(1801,1071983720276615337),(1802,6494015113553259995281),(1803,262470492037476332792856092678),(1804,628944875140655635248625090734),(1805,7969754636150751019153),(1806,32038674285319895036256262),(1807,57181517684772),(1808,1008926177124515936),(1809,262470492037476332790507159556),(1810,468427693399597124),(1811,604171565363247490315808981016),(1812,999917878961954963),(1814,1044931881915957381),(1815,67103352950413652806238343),(1816,968389931113570457),(1817,549710667369995814319500083332),(1818,247607957346947703477347958790),(1819,30226798337544528532512789),(1820,454896551270432813),(1821,8560329705974398263431),(1822,163423802254450953630540414980),(1824,119687567288493311217205314),(1825,1648378493358686257),(1826,70729171034457117501440150),(1827,50581561843741),(1828,4026966045),(1829,262470492037444807593115566084),(1830,32039928826069035671633949),(1831,972889682919817369),(1832,391847256133115929),(1833,1652879341253935148),(1834,4464575992130506637319),(1836,15771082805),(1837,117661570228361),(1838,4021845109568224796722),(1839,1071983720276967590),(1840,1071984270166999175),(1842,968361891083747464),(1843,14647012043646870560774),(1845,1324119320187691014),(1847,968374537145335961),(1848,572010485164728375),(1850,129196173443092),(1851,972865490711109768),(1852,423386199232012307),(1853,2576168108166508387948204992708652),(1854,29138736037896),(1855,14905446626656480772140),(1856,1071984270166507591),(1857,423386197419933721),(1858,3210048751038498021398),(1859,10134151238),(1860,1058445428503257222),(1861,8670942591680146309270),(1862,12684615709),(1864,7969961814378463568008),(1865,42207492053861260425851385450760486960),(1866,117661570228375),(1868,2150170653798360943369593620054020),(1872,83020040822866),(1874,572008833883758630),(1876,10884056418588134064165),(1878,1315079681447600149),(1880,8191327264456335212694),(1881,13221158932),(1882,391843405828792327),(1883,32040297616812779986280454),(1884,104465887043750),(1885,91813382119446),(1886,968378385771577497),(1888,436884902143983641),(1889,100616455266367),(1892,797206957395468341),(1893,100617260679321),(1894,53330676457497),(1895,884827),(1897,1153061709118447799),(1898,57180980633668),(1899,10134282327),(1900,14905541226988472623148),(1901,292768064666312721),(1903,126457663250599),(1904,8187994189),(1907,4464575992130506899463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721147,get4 s2721147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9421082331095 0x5ea210c32510e6 0x149c745823700ba 0x58c74488330142) (w 0x10ac11d80b501da 0x5ee21080b5033e 0x5ec1788749029d 0x143c41980b50842)) (q (w 0x13420bdc3250fca 0x12341b98dad0fe6 0xa2c44f84271382 0x108419280a10a4e) (w 0x212c3f28833016a 0xacc73a40a182f6 0x1f940bd884b01ce 0x217c49d80a082f7))) (q (q (w 0x454419842102f6 0x28605a828b113e 0x20044258e591c8d 0xc9405087e50a1e) (w 0x2d60288e3c8143 0x30d437a83e7096d 0x8de274866882f7 0x3b9a11dc45b1221)) (q (w 0x15345d4428b87ce 0xc962828c5885e3 0x108637a8dff0831 0x1f3a213c61b0d61) (w 0x2cdc3ea442b81b6 0x2342274c7e90fa6 0x1a6c4cc457186e6 0x1414396892b0ee6)))) (q (q (q (w 0x183e15f83028c0b 0x1af2308c69b0d61 0xfec09d461386be 0x2adc3e74689896e) (w 0x1a24254472d891e 0x171c17c4689891e 0x10641f186f48e93 0x1f96218856e8f4b)) (q (w 0xb723f9c42b0e59 0x9cc1b348018d5a 0x25ec48888d30616 0xaf637882bc902b) (w 0x14d434b8ee10831 0x65c2b748338a66 0xcd40e282dc9097 0x10643a38366838b))) (q (q (w 0xcf4213485f84e6 0x24ac1968604884f 0xcb430846058a0a 0xf341ee8e2290e7) (w 0x227e1ba83009113 0x8f245ac2010bbd 0xc0c1b58371037a 0x388a462c0a10602)) (q (w 0x232607285070a32 0x24361ee87590819 0x2476306860b0cd1 0x26f249ec3c50831) (w 0x38dc3e5498b8c0e 0x123c1e583c51112 0xc2c35f498d81aa 0x18cc5a449998d3e))))) (q (q (q (q (w 0x164a56bc5f1147b 0xf741f08af98e7e 0x1aac62cc669189b 0x14143a94c87886e) (w 0x24f42524e018a2e 0x26a45f988c8927b 0x1a640b34e0f8796 0x59e28d848f064a)) (q (w 0x383e24783dd1c1d 0x1f42711c6610d5d 0xbc05a44e989d2 0x123c46a84a50966) (w 0x11c20540b599ee 0xf141f188889c57 0x6fc0de82fe9c7b 0x2de08080b69c7f))) (q (q (w 0x391e2ca86331cbd 0x12da72bc3750d91 0x10643858459020a 0x33dc2478da5001a) (w 0x2322006c0d501d2 0x17c42d8470b81a6 0x2e260808b889cb3 0x2840d68ac30751)) (q (w 0x5b40b583949cbf 0x5b62ca8e5882d7 0x8f21b7c0a106dd 0x2844b3423d8142) (w 0xdb6050836c92cf 0x26823cdc0a10f35 0x28450649a18142 0x28e60508a38941b)))) (q (q (q (w 0x2b8a4efc0a113bd 0x2844824ae38142 0x2bde0508af6920b 0xe124a2c0a11289) (w 0x28459e43858142 0x2c7e0508b1e967b 0x288a598c0a11661 0x2845b34a238142)) (q (w 0x56050801496cf 0x7a00dc0a10035 0x284605401f8142 0x2b0e0508ac29817) (w 0x309a625c0a11895 0x28405f4c278142 0x2ce60508b38817f 0xa8a66ac0a119a9))) (q (q (w 0x28467342a38142 0x249e050892699cf 0x14ea240c0a10901 0x284722453b8142) (w 0xbee05082fa9c8b 0x1062050c0a11359 0x366437a81910fca 0x248a3f2c02f19ee)) (q (w 0x203a4d6ccf70156 0x6f4405881d1c8e 0x398e51c82e09cb3 0x397c1d6827b1471) (w 0x2eaa72fc6d9035a 0x2ac0754bab8d36 0x33dc20c8703160e 0x69c3de4e69805e)))))) (q (q (q (q (q (w 0x397c3654e6d833e 0x2bde3708af69cbf 0x252a739c0150ff5 0x1cc273ac2bf0226) (w 0x1aa45c94e8986ba 0xd2637783488d53 0x12a25c9cccf1b15 0x1fcc3d84e8b8e16)) (q (w 0x398e0e98e628fe7 0x33c1e8817b0831 0x2ed425384a51766 0x68c3c64e8f891e) (w 0x28e41d44e978faa 0x1c9c11281ec9d37 0x172c1f386f1057a 0xaf20f6c59111fe))) (q (q (w 0x18c4112826f1caa 0x2bc0bd878303da 0x123c3348bb5094e 0xd2c49341ed8b22) (w 0xdec36c83ad0752 0x1f243de8e6d0c63 0x1baa72ac7af0f6e 0x12dc07280d307ce)) (q (w 0x123c57584a70ea6 0x3a7e2fc8d9a9d3b 0xacc1e88dbb1c2d 0x123c3d98d6d1bde) (w 0x1eb43e44e1799ee 0x1b6472f47ad909e 0x2b0e3f6882b1586 0x36ea72fc0c911e1)))) (q (q (q (w 0x3a9e6d28ea38566 0x1b841558b1b1679 0x6b45548ac29d57 0xdba554c48f1056) (w 0x2b0e1d683af069a 0xa7451c836f0751 0x1a9a561cac30522 0x1a1465346a787b6)) (q (w 0x1efa653c1d50bfe 0xf0c6538bdd97ba 0x3243f9848f1ada 0x35b65d2848f094e) (w 0x2b0a757c1a70fb9 0x3abc3ee86d90f9a 0x2b0e3f98e5501b6 0x3afe3e480db0fd1))) (q (q (w 0x28e2561cd6d1586 0x2b0c4784d6d83e2 0x3b164e587b29587 0x2b0c7624ec793e2) (w 0x7c00d8e729d8b 0xebc14e836e9ce7 0x27c47624ed18752 0x18842d94ac39586)) (q (w 0x23c2762c5ff03a2 0x39343e74ac39586 0x136c0a980f5096e 0x2aa42af8529033e) (w 0x33dc2938687095e 0x2aa624784a70192 0x129c5548c85103d 0x2aa6561848f106e))))) (q (q (q (q (w 0x6fc0dd8d871015 0x361e6dc8e34990b 0x2b0e5618d0f1551 0x17fc0e886210b69) (w 0x25e64bc884e9dbb 0x2b660ea8ad91471 0x28e449383770759 0x209a771c64519fa)) (q (w 0x33f45898827864e 0x12da772c1d50d0a 0x25e2715c4551c56 0x22e425283c31dca) (w 0x2e9424780c91586 0x2824bcc8f11552 0x19dc3644aa9870e 0x2b0e0898387121e))) (q (q (w 0x20ec773c0e70fa9 0xf5c03e82229dd3 0x349465481809dd7 0x6e40898387121e) (w 0xf0c7728ee88373 0x21b4064848f094a 0x25e65d289791046 0x32a620784110a71)) (q (w 0x272a4bcc97911e1 0x7c3b449cb81c2 0x249c1d64ee9802a 0x3bbe06d87d49ddb) (w 0x8f2778c38919f1 0x36a40c04ef38712 0x216a04bc111012e 0x2de474786171896)))) (q (q (q (w 0x2de63f987b510b2 0x19dc160892d0d99 0x20e407087b4925b 0x1efc14587c09897) (w 0x2844145c0e11b4a 0x33c0bd4da997d6 0x5ee24787b3108e 0x1baa747c48f1d4d)) (q (w 0x33c5c0813d1d6a 0x3a9e6258e8f0f66 0xe643758103176d 0x1cc275ac35d1712) (w 0x8f41848ef59772 0xb9433586cd0c76 0xc2617081bb125a 0x90c6dd82b90e65))) (q (q (w 0x2e241cc83950dd6 0x1cfc75a830906ae 0x10c42b28e410832 0x1294294852d0a4e) (w 0x1efa184cbb3091e 0x3bde425892d9352 0x3be607a83f7096d 0x11bc1848b791662)) (q (w 0x6ec0e181cd1dee 0x14b429382e1194e 0xbc1e180c90a52 0x1fcc478848f094a) (w 0x390475384188613 0x14a429684310aca 0xacc6c34b79805e 0x1ecc19c8ea301aa))))))) (q (q (q (q (q (q (w 0x312c5bc884b1c2e 0x129447885290a5a 0x2825bccbb3091e 0x385e71f848f1df2) (w 0x19cc5b7828b02f5 0x106470b8edd1b52 0xa2e01783c30862 0x3b743e08ea10141)) (q (w 0xa2c4258ef716e2 0x149c5bc83871c7e 0xf0c5d985290a5a 0x1fcc478848f094a) (w 0xe541ac8ef48143 0x1cfc478802f1d6a 0x2ecc24784a50862 0xafc77c83008517))) (q (q (w 0x39041458a1d14f6 0x3bdc19384310aca 0x14b40508ca70612 0xf0c5d980c90a52) (w 0x1fcc478848f094a 0xa2e5d68ef48143 0x29ee41083099d6a 0x29ec65383091439)) (q (w 0x29ee01783c30192 0x29ea5b8cbbf1b3d 0x1594720873f16aa 0x23c4294852d0862) (w 0x28424784a51766 0x1da426d8c9094f7 0x1e4c6d9810b0222 0xd7473481ee96f3)))) (q (q (q (w 0x3ac0028b891b22 0x14b472087010e4a 0x1c060c8802f0a52 0xf143808b551439) (w 0x6140cc8b79194e 0x12bc1668a7b0ade 0x12941e18bb30192 0x157c34388f1091e)) (q (w 0x29ee4bc80a1025a 0x1c6c5bcc5a50395 0x198472082d51b72 0xce435a86b30872) (w 0x99c1ca4da9903e 0xce470bc28b0736 0x2ecc18488391cd3 0x23c424784a5005e))) (q (q (w 0x7e462088469d4f 0xe1c4858b6103c6 0x3a9c7348c418226 0x10c42b28e410e7e) (w 0x36a4294852d0a4e 0x12945d988f1005e 0x136c0ac4ea7891e 0x3ad6064879700fe)) (q (w 0x106475a8e8f0e01 0x14b42af8687095e 0x123c2528bb30a52 0x3ad60cc8185025a) (w 0x20e477ac3390d69 0x1ad41c788ea9def 0xf1475a48eb9dc2 0x12945d9802f1b52))))) (q (q (q (q (w 0x15bc0c281b9091e 0x149c53d8da91d4e 0x12940178bb30192 0x25e405088f1091e) (w 0x1bd402584b68143 0x65c0678c35027a 0x1c041844a7b891e 0x3a9e77288588e03)) (q (w 0x123c252843911d5 0x3ad633082d491d7 0x10624e4c9c90f65 0x2ecc4258a7b0862) (w 0x23c424784a5005e 0x390439f87009097 0x1c0601785290a5a 0x1c041e88ee51171))) (q (q (w 0xf0c5d980c9059a 0x1c0641b848f094a 0x213c7478be91de9 0x23c405088630e02) (w 0x212c5d9848f094a 0x1c064bc852d0a52 0x34c74e88110fc9 0x22e46be88c10fd2)) (q (w 0x20dc3e48d930226 0x32416682bf0142 0x2ecc24784a511e2 0x25e429685291096) (w 0x6643d447e58e02 0x213c0898e691a4a 0x212c06480a10f92 0x36a4380852d0a52)))) (q (q (q (w 0x2ecc478802f0fca 0x1c064bc848f094a 0x213c39f84391de9 0x2ecc3f280a10e02) (w 0x123c2968529094a 0x33dc6c540a192f2 0x1f961e58ea68e03 0x12941e188f10192)) (q (w 0x36f2425c7f3091e 0x1be470b818d00e6 0x40c19f86e50de2 0x212c52c80739bee) (w 0x116425b80ab19ee 0xb34252802f0e02 0x23c424789790142 0x1b54482885a8df3))) (q (q (w 0x215c3da8ea703da 0x12941e182cd19ee 0xb840e681bb091e 0x23c406486b3064e) (w 0x123c49647018fe6 0x12dc1fd84a49097 0x10843ef4a7b891e 0x4f41c782f900a6)) (q (w 0x12dc42580cf14f6 0xb840ea87011bee 0x149c3598327067e 0xb3467b80a112f2) (w 0x123c252802f0192 0x13b420987f311e2 0x1f9441046f98df2 0x12941e188f10192)))))) (q (q (q (q (q (w 0x1a46de4701891e 0x2ac03947e5829e 0x212e22c84b700e7 0x123c252802f059a) (w 0xbe25f4c12d11e2 0x1bfc02986ef06ba 0x1d4237fc0eb1b32 0x16742e28da98e66)) (q (w 0x2e246c8866906ba 0x37dc25b86ff015e 0x28841928dfb067e 0x2fa437fcd8b09da) (w 0x2844bc8bad0e02 0x129401782cd19ee 0x1c0609688f1091e 0x1d7418446f98df2))) (q (q (w 0x37dc29c88eb0ec2 0x103c01786b5067e 0x123c25284390822 0x123c1e284a48613) (w 0x22e40298420881f 0xb841c781d505f2 0xc9453d8327027a 0x296407f84591b16)) (q (w 0x218c38087c9019e 0x25e420786f9106e 0xbc0648cf70142 0x103e478848f094a) (w 0x115425b81310815 0x296403946f988b2 0xbc4bc8459096e 0x1ce478848f094a)))) (q (q (q (w 0x1bac3ba84210c39 0x4f41c782f900a6 0x28841928dfb14f6 0x355a210cd8b09da) (w 0x17d442d47018bea 0x116422e85b50b92 0x70c2d28d8b10b2 0xc94330865d05aa)) (q (w 0x3bdc19c86170d66 0x33dc05088211072 0x25e420784a50786 0x169471a4761891e) (w 0x3bd419c8db905aa 0x129c06a8ea30566 0x1082475c48f094a 0x1cc0678a5901fe))) (q (q (w 0x129c252802f0f66 0x212a039c979091e 0x4b437f812d091e 0x2843b088eb00e6) (w 0x129c252802f19ee 0x25e42078bad091e 0x3bdc77a830880e7 0x33dc05080730872)) (q (w 0x25e420784a5094e 0x9041c94073891e 0x7ba184c2d51c6a 0xcd4398440f8b8a) (w 0x364c49644218652 0x1be637c8d8a8dff 0x23c42478bb30142 0x73436a8cd48ec3))))) (q (q (q (q (w 0x229435a832705c2 0xf4421c8c851172 0x1fcc6c986ff0ec2 0x23c406480a10a4e) (w 0x1cc15f848f094a 0x212e19f87ce8ec3 0x23ae0398b55106d 0x364c5d28b551171)) (q (w 0x1cc47880c911d6 0xe4413a47618ec2 0x12c026813d071e 0x1cbc25b862d00a6) (w 0xaf439580fd0efa 0x2ecc0f6859d0cd2 0x123c252802f175a 0x33c6fd86b3059a))) (q (q (w 0x4743b5404d91e2 0x13445c890f0246 0x123c3f986ff03a6 0xb9434282e105da) (w 0x23c406486b3064e 0x2d545ad404d857e 0xc9c1728685009a 0x104c2768a210d66)) (q (w 0x32403982bf0ec2 0x123c4bc84a511e2 0x1ef40708842809b 0x3bd419c8e5c83db) (w 0xe464e487b30cc2 0xe1c0fc8b69060d 0x12dc47f80f5108e 0x3846c5845908ba)))) (q (q (q (w 0x2ecc05083d10722 0x1fcc4bc88f1094a 0x1cc247804d0f5a 0x16d42fa87c08723) (w 0x116422e81c30b92 0xce46c5861705aa 0x1efc330865d1dea 0x2ecc05089c90f66)) (q (w 0x123c4bc84a50786 0x1be41c887f3009a 0x23c42478bb30142 0x18b63b38ca88827) (w 0x5ee1ed8da102f6 0x5ec25b8c350c59 0x10e477a87b3108a 0x1cc05083910826))) (q (q (w 0x123c252802f1766 0x1fcc026897911e2 0x12942cc8a1082f7 0x13b44e480e1091e) (w 0x1344bc88f102f6 0x368458388468723 0x211424783db0962 0x18b63bc861c8827)) (q (w 0xe4420984b7186a 0x28844e48dfb01c2 0x1fcc0bd841109da 0x12940178bb300e6) (w 0x1344bc88f1091e 0xe4675a86b282f7 0x346c584591c55 0x3bd419c8439064a)))))))) (q (q (q (q (q (q (q (w 0x2ecc176881f0827 0x1294026817b025a 0x28403988f1091e 0x310442744ed92f2) (w 0x13b44bc804d0a4e 0x4b4209807302f6 0x23c42528bb302f6 0xbb40508979091e)) (q (w 0x64c3c6404d80e6 0x28658387c080e7 0x5ee08183e3096d 0x104e0df81bb05cd) (w 0xa1a276c5910b55 0x3843df42878712 0x1bfe1c48dd88df3 0x1f4a3b0c103160d))) (q (q (w 0x23ae41c87ad81ce 0x23c2496c1a10fb9 0x6743c649799d8e 0x29ee286804c9393) (w 0x2da63e98a590f55 0x13942478d8b08b2 0x146c026851719ee 0x1f4a5f4ca7b009a)) (q (w 0x145c6c54c418a36 0x33dc02684e51953 0x19342da4dbd94f6 0x1b542ff85890446) (w 0x1dc1e587df03aa 0x3bc48b80210786 0x1f743f280c901da 0x149c4ba80f50f9e)))) (q (q (q (w 0x36f422c892d09fa 0x146c5f48a7b009a 0xcb41ca464d809a 0x1a140ea87008fcb) (w 0x2fa61e189cd0e03 0x362c48784591d0d 0x145c15f84e50fae 0x193453d804d0a36)) (q (w 0x13942868ca88c9b 0x29ee1f98459009a 0x134654c51b0fa1 0x143c3e8464d8c9a) (w 0xf6c6d08a3e9b7b 0x24e608b89389bb3 0x38ae14a82a10479 0x143472ec51b0fb9))) (q (q (w 0x1a22743c04d1cd3 0x36942544e8f81fe 0x14e421b87671d3b 0x395a753c4e51b16) (w 0x1f5436c890f0cee 0x123c25b80f50fa6 0x145c6c584590a4e 0x3a1c2af804d09ca)) (q (w 0x16941258e0c9d6b 0x198401886b10dca 0x3e437d82d705ba 0x25d43d580e101fa) (w 0x362c22c8eb50672 0x3a1c2af864d09ca 0x1934677804d0a2e 0x2b0a75ac04d0a36))))) (q (q (q (q (w 0x3b963e987d50db2 0x3b9277bc1ad0fa9 0x3b967438eb50a4e 0x3a9a77cc55f1259) (w 0x3b5420684050096 0x243c0648d849d4f 0x149c19c81130372 0x3b943e787d31df2)) (q (w 0x146c75a8e870c9a 0xd0c70641b9809a 0xf3463889290dca 0x115475384a30796) (w 0x145c2728cf71b16 0x362c22c84b70202 0x123c751855f09ca 0x6e467b8a7b0a2e))) (q (q (w 0x6e6743804d0c9a 0x286a207c40f0cd1 0x8f2326c68503aa 0x367a53dc38306fa) (w 0x2c840264c718b22 0x3684460404d8372 0x2c8607a88d48373 0x12926c2c0e91359)) (q (w 0x12cc286848f1b6a 0x1b126cfc04d091e 0x6146d94db588d2 0x23c4064856b1d0f) (w 0x3d42af8687095e 0x3ad62868ea791aa 0x3b564218d931149 0x2352558cab10f69)))) (q (q (q (w 0x69c3184ee5809a 0x215c3fa88511072 0x36c59b87b69df3 0x13a477c88f11d8e) (w 0x1fcc6cf8ee501ea 0x3d428d84e89dcb 0x13a60268ee511aa 0x13a45dd8e550f65)) (q (w 0x13a66cf804d0fe6 0x3a6a72ac51b0fa9 0x3d42a6837b050e 0x207c46a81ad0db2) (w 0xa1e3f6882b1046 0x129431883cb1909 0x12bc47880c91b66 0x3a6e0cf8687091e))) (q (q (w 0x12942598be91659 0x3d474d8b2d891e 0x146c3e64be991aa 0x395472e81ad0c62) (w 0x367c274828717d2 0x2db42594631809a 0x146c67b848f0d66 0x1b643e88ed1064e)) (q (w 0x253441d87f11086 0x13427482870c62 0x246c42b42879b3e 0x235436a84e981ea) (w 0xb840e68b1e8c63 0x385c13183270a9a 0x1fcc3da8bf50516 0x12cc02886f10192)))))) (q (q (q (q (q (w 0x2ecc24784a5005e 0x3d44b788f10156 0xa1c318891b11aa 0x235407a8d9f09d2) (w 0x3e471e428b809a 0x146c48d87d289d3 0x13414588d501ea 0x242c0fc8a3e8517)) (q (w 0x20e446a80f50966 0x1fcc026848f0516 0x18c634c84f08517 0x393248dc8890951) (w 0x12cc25380b502ce 0x146c3d54167891e 0x2eec67b816716db 0x22220b3c04d0516))) (q (q (w 0x1ad435984390d32 0x129405580b5067e 0x1440968cf7094e 0xa2e46a848f0966) (w 0xafc6be83e10fc1 0x3d428d87cf0fa6 0x10342378d4c9113 0x3d40a780690daa)) (q (w 0x1e8457087909767 0x2fa603b807f00fa 0x246c27e84a31765 0x145c0288cf7091e) (w 0x2ece44481010a0a 0x123c5d980c91235 0x141428b805119ee 0x146c444892d0202)))) (q (q (q (w 0x235424784b30fba 0x146c3e8828b0a36 0x329c50e428b8516 0xa2c0b348898786) (w 0x59e0268d9f050e 0x123c1ee8e3d1d15 0x285c3ee42878a0e 0x19a42d08c868517)) (q (w 0x12a425986ab0a0a 0x141e49482d7094e 0xb5c25482b71c79 0xa2a48dc325091e) (w 0x38e25d9c1671b3e 0x13a43d54bf5866a 0x129c1da8b470a0a 0x123c02688d50952))) (q (q (w 0x123c25981671396 0x3846c244e9809a 0x123c2598c8780a2 0x329e0b3804d11aa) (w 0x38f471b86990cd1 0x353670084a51352 0x3a8c37584b307ba 0x1342478ca70566)) (q (w 0x59c07480d519ee 0xdd414e83ac994f 0x25bc55487d50db2 0x3bdc3e987cf1642) (w 0x13a45d9804d13c6 0xacc28344e9994e 0x59c026848f09d2 0x1292274cca719ee))))) (q (q (q (q (w 0xf7471e85079c02 0x35407486eb091e 0x33dc19c83251236 0x6c774491b80a2) (w 0x235448d84b29767 0x123c0b384e91237 0xdac11e4167809a 0x13a61f088c086d7)) (q (w 0x235407a890911a1 0x1f245dd8863109e 0x329e5a387e89213 0x1344848d85891e) (w 0x24260b3887702ce 0x24240268eb5115d 0x278c3f44d9f82ce 0x38de0d68eaa9c2f))) (q (q (w 0x242440e884f1b3e 0x24260b38877106e 0x35f433d85f910f5 0xf6c1f088c11b3f) (w 0x123c43184b3106e 0x3a43758d4c9c9b 0x40475182b31126 0x123c72684b307ba)) (q (w 0x13448488d501ea 0x141471e490982ce 0x12cc48484a9094e 0x224c2478e4d0202) (w 0x59c02688d501ea 0xafc6be84e89213 0x218c41b80f5109e 0x235424784b31776)))) (q (q (q (w 0x2d6a274c167009a 0x12a41ed83e10372 0x218c25984e901c2 0x13424787c91776) (w 0x35f20dcc167106e 0x383c3f444e9857e 0x1dc3b78ae11172 0x1440d0814f00fa)) (q (w 0x22bc07a80ab0966 0x1342478eb511aa 0x59c41b81b91126 0x1c0446041b98192) (w 0x12cc1e183e116b6 0x20dc026848f0952 0x213a0dcc1b902ce 0x59c48481b91236))) (q (q (w 0x1f3a026c48f009a 0x3d40a9818514be 0x157c29784db11aa 0x59e3f98687095e) (w 0x2e240dcc26b03dd 0x3943e749099b22 0x5ec58389090dea 0x123c3f98e751042)) (q (w 0x209402688330e52 0x1a41e684089237 0x12c4055814f0dea 0x2094419891b01ea) (w 0x39d4410817b0192 0x123c3f981ad009a 0xbbc38587ce9237 0x3d402888d11042))))))) (q (q (q (q (q (q (w 0x1afc46a84b306ae 0x59c41586971236 0x123c3a788250192 0x2c1c4844167809a) (w 0x20840bd86f50202 0x1cfc20c8e750e4e 0x1f3a393c8250a66 0x15c44108101050e)) (q (w 0x235425980f500a2 0x129c21b83cd0e4e 0x207c3a781670952 0x123c41287f31046) (w 0x114c20c4167809a 0x15b45cc88dd186a 0xed4297812f01be 0x2d40b4897a850f))) (q (q (w 0xa1c297850d14d6 0x1344d3852f11aa 0x31543d540b5891e 0xed4297874f079a) (w 0x13fc2548437134e 0x123c05a84a70a1e 0x40471e40b5809a 0x1ebc7368eaa89ff)) (q (w 0x7e417f45718f7a 0x14cc1da87a48e4f 0x37c0678ee10a6a 0x2d40b386970ae2) (w 0x30d4419491b809a 0x246c25b8cf718ab 0x59c247857101be 0x1f5248dc04d016a)))) (q (q (q (w 0x246e48d87b71566 0x1f743e987cd15ed 0x246c05a89e31d5e 0x353474787aa9a9b) (w 0x278c3ea891b13c6 0x2acc3e8491b9236 0x103a48dc91b0f66 0xbd417b86b906ca)) (q (w 0x1d147008814881f 0x2ac2b880df0dd6 0x116c46a8051076a 0x13425986970d76) (w 0x2eec2b84815891e 0x59c48d80b5102a 0x19a42e18592816b 0x266430883110d52))) (q (q (w 0x217a188c6970d76 0x12cc35d845b0766 0x1cfc18884ff091e 0x12cc35d83b308b6) (w 0x235428b85050952 0x123c34b88d311e2 0x246c05a84ff809a 0x1edc77784fe816b)) (q (w 0x13fa05ac91b016a 0x2d648d80b51d8e 0xb840e681131189 0x37cc6d94571857e) (w 0x12bc17081d31c6e 0x1f72308c19f0d0e 0x18441938ad11d56 0x1846026852f033e))))) (q (q (q (q (w 0x6ec1708e8d0f99 0x24f2308c04d0c22 0x1842354c70b0dea 0x316425b470b8192) (w 0xf2c37a81010576 0x24ec25487d3079a 0x145c0108833008a 0x184447880ed01de)) (q (w 0x33dc247869713c6 0x59c385804d0a66 0x39544d44611816a 0x352a385ccfd10da) (w 0x2b443ea481580ee 0x134247870b064e 0x217e4f187d48e17 0x1aa2385c70b0192))) (q (q (w 0x1c2a354c0e501a6 0x832308c1670c22 0xe940a781f103f2 0x8361b981131b5a) (w 0x19a46268ca91351 0x1fec01186f50576 0x33dc07a810b096e 0x83441c817b102a)) (q (w 0x3943e8470b891e 0x1bac1e684a91237 0x53c03e87fb0152 0x83441c817b0e16) (w 0x83640a8cf7091e 0x8341938ad10fa1 0x1a5c4198ee10ea6 0x20ec29a853319ee)))) (q (q (q (w 0x14bc05a894d02ce 0xdb2106c611009a 0x347c1d7870b853a 0x347e4938b3c927b) (w 0x3246a5c9e30fa1 0xdaa106c611041a 0x67c05a436b86e2 0xb8410983a48c23)) (q (w 0x14141f089889a9b 0x9cc6a6832712f6 0x53c259891108b6 0x23541ab80f51dc2) (w 0x134247869711a6 0x2d4106861119ee 0x1dc10c461182ce 0x32427f4d4d83e6))) (q (q (w 0x1846106861109ff 0x303a707c50f1d4d 0x244439f83e104e6 0x3b8428284b30e9e) (w 0x123c34b88d3165a 0x59c026820d19ee 0x383c3e846118c22 0x85c2f04b2d929a)) (q (w 0xd5c31383a511be 0x262210bc8d31222 0x25ec77082730a0a 0x33dc34b88d31222) (w 0x12cc1f0804d0e9e 0x85c193820d091e 0x53c25983db147e 0x20ec24788d501ea)))))) (q (q (q (q (q (w 0x59c05a820d165a 0x83427f8611009a 0x242401186f4816b 0x44c08588210ed2) (w 0x59e39488250222 0x20c1e5809b1219 0xc0c3428201105a 0x14cc3f682bf1342)) (q (w 0x1a441786971dc2 0xf8c0b3814f1602 0x20cc2478b07096e 0x14bc41581a1104a) (w 0xbe20b3c7f3009a 0x20841af8e051cd6 0x12dc58383e302ce 0x20944198729091e))) (q (q (w 0x4043754167809a 0x268415888211b76 0xf34416868505ca 0x53c03484090796) (w 0x123c0b380f50962 0x14bc41581a10fda 0x1a5c77087530fe6 0x209402685330a6a)) (q (w 0xc9c56887ce82cf 0x1cb20b3c04d02ce 0x20ca0b3c1670192 0x9bc02981ef0e52) (w 0x12dc70282f90b8e 0x94204420d891e 0x392a10bc3cd0952 0x59c05a44ff879a)))) (q (q (q (w 0x208453488d282cf 0x7bc3948bfc8c23 0x3a9422d85c704de 0x12cc028835f0d82) (w 0x1cb602688d5091e 0x59c46a80f50c22 0x1ee20b3c04d016a 0x1bd2308c11d0246)) (q (w 0x1eac3f9c0cf01be 0x360c3d548df8d52 0x12a44f18e3d07f6 0x14d429983e311be) (w 0x123c25b83b51066 0xb463648df809a 0x1f042c885ab0b4e 0x13a43f049098f7e))) (q (q (w 0x2c06120839a921b 0x2ac4596c4ff0951 0x33dc3da80f901fa 0x13429a8533091e) (w 0x1c7c4844c0f91be 0x33dc3df88330796 0x356462a4909809a 0x134484813101be)) (q (w 0x237c07a84e91b26 0x31c2098c167181e 0x24263df87c11022 0xf4c636cd930fbd) (w 0x20cc394890918aa 0x4c425489e30766 0x364c258804d091e 0x303c46f80f509d2))))) (q (q (q (q (w 0xecc27f413182ce 0xd7c67b820c91bf 0x18ac302420d809a 0x123c0728b689213) (w 0x20cc37a84b105da 0x834081835f1712 0x13405a813119ee 0x14d4299848f165a)) (q (w 0x1341af8b8919ee 0x4c405a820d0206 0x2cb621984048263 0x1a2407c80fd09fd) (w 0x14d429989e30f56 0x123c06484a90766 0x1872098c131009a 0x128c6fd89bd0796))) (q (q (w 0x1a5c770873f0eee 0x1f8408984e88d13 0x3aa5b4cb070fa6 0x2da405581050002) (w 0x123c34484a50a36 0x1c0c29a853302ce 0x4b467b88330e1e 0x3ae02680b50262)) (q (w 0x278c1e58c6d1111 0x59c24780eb0952 0x12dc023840881d7 0x29ec6d6470387c6) (w 0x8fc1e589089067 0xd5c53d87e10d7a 0x84089893909d2 0x1a5c4f187d30f9a)))) (q (q (q (w 0x123c254843719ee 0x3bc444c04d11e2 0x2d407580c901da 0x4c40b3804d0a6a) (w 0x12a43548df681d7 0x2e2424784ff042e 0x40c05a804d06be 0x3ac098c20d0962)) (q (w 0x2d4299853519ee 0x38044c840eb809a 0x234c08283610e12 0x1441da8bd50d2e) (w 0x13446a848f0966 0x1d3c46a80ab020b 0x3ac096804d091e 0x141462c420d816a))) (q (q (w 0x1c261da848f0d2e 0x1f43c28d930ed5 0x215a484c14f102a 0x68448449919daa) (w 0x4b407a89230152 0x2a602883b51322 0x2a42af8e870ad9 0x12a41e683cb07ee)) (q (w 0x12cc34384af041a 0x3ac46a80f5091e 0x1d3c44440a982ce 0x123c06480ef01da) (w 0x59c05a80a9009a 0x106406f8c348153 0x1a5c77081050a0a 0x2ac25284b3076a))))))))) (q (q (q (q (q (q (q (q (w 0x13446a848f0952 0x3d448687d2820b 0x1ed427487c0841b 0x2ac464820c9113) (w 0xf8402884a9094a 0x1d3c25983b511aa 0x1f2a055c04d091e 0x38f461a82bd0ea2)) (q (w 0x2ac07c83cd0796 0x2f540b383e11112 0x12cc02883b501ea 0x2d407588d5091e) (w 0x412054c0a9009a 0x123c259891108b6 0x7546ab40ab809a 0x3ac39680a881f3))) (q (q (w 0x1aa43e840a9816a 0x14d4299883d0e06 0x123c02684a90152 0x20f434480b481d7) (w 0x2a402685350a66 0x3ae0548d4b01d6 0x2842055c0b50156 0x3ac25980ab1bb2)) (q (w 0x2a440f848f1072 0x14cc29a81308157 0x2a441e80ab0e5a 0x3632054c04d016a) (w 0x24b4219840d00d2 0x12a406480e7001a 0x14bc054848f0e06 0x36096804d0a66)))) (q (q (q (w 0x2ae2478ec70951 0x12a205ac0a9059a 0x34054848f0f5a 0x3624784a5016a) (w 0x324073892d029d 0x1af47218392816b 0x41618d840c81d7 0xb74358824b0395)) (q (w 0x1b844b541318672 0x4c43ea816786e6 0x2a402686970a36 0xf2c1e681a10946) (w 0x14cc21b84190e3e 0x341d9804d0a6a 0x8365d883928263 0x26f40f4c59d03d1))) (q (q (w 0xd0c19886691dc2 0x1a5c4bd88f1059e 0xecc054804d091e 0x14cc29a800d0262) (w 0x2d1c3ee4131809a 0x4c414580a88637 0x1c22098c04d0a5e 0xf2c1d98e3d056e)) (q (w 0x16765a387d28867 0x4c6098848f0152 0xb3c19881e90cd1 0x25ec47889bd1b5e) (w 0x12dc62a87aa83d3 0x3b8429983cd0866 0xecc2478b470d2e 0x92c0188b788d13))))) (q (q (q (q (w 0x1aa619c86b105ba 0x2a400681310d11 0x14d429981e9009a 0x1a5c770800d0766) (w 0x3624780a9009a 0x2a42478b470f9d 0x1bac700400d801a 0x129406a80e90263)) (q (w 0x1aa41b341e98952 0x1cfc38d87430622 0x128c2828e010e7a 0x7a413986971dc2) (w 0x12cc028891108b6 0x382a188c48f19de 0x36bc4cc80d501d2 0x9cc188897b094e))) (q (q (w 0x2354259891100a2 0x123c34b88d319de 0x3600680a9009a 0xc460df8d7d101d) (w 0x1a26115874306cd 0x3b840f485050865 0x134247874f0d2e 0x10ce12481ca83d3)) (q (w 0x19a43a885af1c71 0x1ae41b1822b1036 0xbd4391872904d6 0x12c41f0840f05ee) (w 0x14d467b82b3091e 0x13fc5968418881f 0x12dc10b81010dea 0x33dc2478ea3081e)))) (q (q (q (w 0x14d429980a9001a 0x7a44814217809a 0x33dc054848f1d46 0x13fa0f4c217001a) (w 0x129402685330a6a 0x129c06a8cf71d46 0x2a4006848f03d2 0x85c4c68902842f)) (q (w 0xacc0f484a5094e 0x13467b848f1d46 0x22ea006c00d0152 0x18240f181f90b96) (w 0x127c459404d8c16 0x328445d8da10153 0x20c430586090c0e 0x1c0445941e9801a))) (q (q (w 0x182465088bb0796 0xf0c00688310c16 0x22cc0648d4e842f 0x22ca207cbf30952) (w 0x85c5f9840f0d0a 0x182c30686690562 0x34424848f1062 0x7a43538302842f)) (q (w 0xacc42e804d0562 0x182c247860d0cd2 0x360068831042e 0x1f9a0f4c0f50605) (w 0x103e26c821799d2 0x21fa24fc1131afd 0x103c24f44ff857e 0x1fc44d28818881f)))))) (q (q (q (q (q (w 0x44c4d045af8376 0x103c45688430d06 0x6d42ef46a78b5e 0x1f1a354c5fb036b) (w 0x1e1a35cc7e701b6 0x48c08e81f9160e 0x268427f81d301ea 0x3b1c35c8683134a)) (q (w 0x14bc353838d0b5e 0x1a9e247800d0192 0x177a381c0db0041 0x1a046ef470995a6) (w 0x94c1c2472d8c02 0x1ae23a1c2ff0432 0x3afa3d6c8cb16aa 0x32417689a112e2))) (q (q (w 0x1f2c3678cd48f97 0x1a0c4d28a4703a6 0x32400682bf0f5a 0x1b3c561481b8a4e) (w 0x206c426884f1d8e 0x3242d785270d4e 0x233445f46a7801a 0x34247811309d2)) (q (w 0x206e353800d0d72 0x206c3418b211341 0x1a9c00680c90b5e 0x235414384b29037) (w 0x3242074287891e 0x33d4421440f9d8e 0x3440d87d1081e 0x206e0cb8a6a881f)))) (q (q (q (w 0x165c33f80c1077d 0x2d0c17f81f90b2f 0x1f2c4458b31070a 0x1a0c4d28a4703a6) (w 0x3415f8d930f5a 0x211a3d6c38d0192 0x13646b047cb86aa 0x21fe763884d0da2)) (q (w 0x1f4443f8c751085 0x1a9c20787ad109e 0x103e00680c90b5e 0x1ae46d68d6d0ae1) (w 0x15c6064887506e6 0x47417f8d6d0ed9 0x268415f812314f6 0x26941728a4703a6))) (q (q (w 0xafc06485710d06 0x1a9e4d488b68ae3 0x15c606485af0ae1 0x9cc3d6c24d0691) (w 0x210c0898d2290ff 0x1fdc5b548898a5e 0x232669184d9035a 0x1e52484c6711295)) (q (w 0x44c0648d2511ea 0x222446488430a1e 0x213441d87d11d8e 0x398a2b8c0c90ae2) (w 0x2cdc57f886703e2 0x32446588750d72 0x1ffc3db4867857e 0x21dc3ea8b3101b6))))) (q (q (q (q (w 0x22265378a388fff 0xb9452381d30ffe 0xafc4338683134a 0x44c44f47ff8192) (w 0x219c3388c3a90cf 0x213c41d86d31d8e 0x103c2b887ff109a 0x103e00680c90b5e)) (q (w 0x65c2b8c50d151d 0x219e4f187e68fff 0x23d620788c9801a 0x1a0c15f8a4714f5) (w 0x24942cb490d91ea 0xbfc2cbc1f103f2 0xb940e9890d1686 0x1a0c15f8d93134a))) (q (q (w 0x33a4010490d91ea 0x2e408b80ef1247 0xbf401f8a7a924b 0x33a475087e0807f) (w 0xfc17f81f9091e 0x2e449280f10fb2 0xbf647a82bf121a 0x4c209811301e1)) (q (w 0x23d434182fd003a 0x3bc076892285fb 0x248e36d8c3a921b 0x33a43d587ff0fba) (w 0x6f40fb89a1121a 0x1a0c15f82fd0606 0x387c46042fd91ea 0x165c34184fe8fff)))) (q (q (q (w 0xafc34182e51b26 0x1ffa27fc9a503a6 0x251445c82210bf6 0x7dc02b8317070a) (w 0x291c0e184ff1686 0x16bc6c989a505ca 0x13fe34182bf001a 0x3bc0a187430edd)) (q (w 0x50e16f80b9057e 0x2e40a1803f01e1 0x1dbc0e68384807f 0xbfc01f87d916ae) (w 0x8201fc0b9057e 0x2adc3f0414393c6 0x123c58382df891e 0x13fc01f81f901ea))) (q (q (w 0x23d417e840f071a 0x50e3ec8142807f 0x2e4007811701e1 0x8e41a88c2a8b2f) (w 0x13fc2cb803f045e 0xbf447a8683071a 0x23441c38e16807f 0xfe20782fd007e)) (q (w 0x291c51c836b18c9 0xbf634182bf1a5a 0x50c27fc2bf1111 0x217c17e80b90b2e) (w 0x51434741439192 0x38fc61580f1073a 0x7400987f90826 0x50e46486830286))))))) (q (q (q (q (q (q (w 0x13fc46281cd16ad 0x50c18181bd10be 0x103c15f803f1192 0x50e72d8220807f) (w 0xa14234823d0542 0xc142fd88e310f6 0xbf618182c50cf6 0x352a1cec50d094d)) (q (w 0x1a3201fc40f007e 0x2c1c45f440f8bf6 0x42c08888908b2f 0x1d0e31b85dc8b5f) (w 0x65c52c8c470add 0x6644dc47d981fe 0x217e14a82228fff 0x123c444c6b9156d))) (q (q (w 0x146c5d248c98fce 0x34486c7e711eb 0x25c603b8890924b 0x1f4140827b0431) (w 0x20541c488910d9a 0xe2628d87e684f7 0xf8445f498d801a 0x88c2fa82089323)) (q (w 0xd4403e82530432 0x2054160889104f6 0x75434282e71116 0x6842a68e5f15c2) (w 0x16e41e18a3a84f7 0x2c4c160835104ba 0xc9c0ea868505ce 0x33a413d88ca9333)))) (q (q (q (w 0x9ee45b838d0fce 0x22dc13d8e5f19f9 0x34456898d1192 0x53c03e889084f7) (w 0x23265708b09102a 0x2c240ea899905c1 0x9ec247850d071a 0x3449288b7007e)) (q (w 0x3b8c1938ac884f7 0x146c72f851b19fa 0x263640c81ad0fce 0x20644ccc19f017d) (w 0x26344568dc11196 0x263444487e6931b 0x21d449288b7091e 0x2322444c00d04f6))) (q (q (w 0x3d407f87c7033e 0x123c13d88751112 0x249445b803f10c2 0x9e40c0427b801a) (w 0x232608587849113 0x180c492c6db0d25 0x9ec523c4d9131b 0x217e301885e94df)) (q (w 0x1f72561c50d1ce1 0x123c5618a2b9456 0x123c4d58a2a9593 0x42c3b54a2b94de) (w 0x1a3436e835094df 0xb9c2d982c104ba 0x18043418cfd1626 0x32455b4aff83aa))))) (q (q (q (q (w 0x123c42c87d315fe 0x37344bd88b89643 0x377445c4b318d06 0x2cc45a1c8a51586) (w 0x2bfc19387df0a36 0x241a57fc68305c2 0x22e403b8ce90222 0x16ca598c7df0ed6)) (q (w 0x18044ea4b579bc2 0x157c26c8dcd1662 0x2adc3ef49d58d06 0x2adc3ee4b69891e) (w 0x27541ce8b6b891e 0x2bfc06480ed01de 0x9ec5158b21091e 0x29bc0a949d5807e))) (q (q (w 0x3b45984a6f902a 0x13646e681a114de 0x74c5a186830abe 0xfc59089d503aa) (w 0x2756515827b0d06 0x1f7a515ca1d0951 0x14345d24a6f99d2 0x2c863f9841895ff)) (q (w 0x2cc613d86831245 0x1a0c5a1c6030d21 0x12bc59884dd04f6 0x36c48b427b93aa) (w 0x2cc607f8dc093ab 0x103c3258de30b65 0x1804341859501f2 0x1046f040f983aa)))) (q (q (q (w 0x8f2020c5b70b66 0xb9417082c1039a 0x2de608587fa8c97 0x210a5d2cce90fa1) (w 0x26ac006884d148e 0x9ec422848f0f66 0x27564ea87d097e7 0x69c59e8257075d)) (q (w 0x1aa400781e084af 0x28444ea425184a2 0x8824eac27b17e6 0x946336821f04a2) (w 0x2fce286848f0949 0x210c5618cbb109d 0xfc41c87b3148e 0x3413d884d13aa))) (q (q (w 0x2f0c55c8846981f 0xfc41c8c0f0d02 0x9ec4ea800d109a 0x1a04607812d14da) (w 0x213425789d50c02 0x336a01fc27b001a 0x64c474427b86f6 0x29b660d8b1e93ab)) (q (w 0x1025e1c6011385 0x22c2607ccfd1622 0x1e52396c8c10e5a 0xb442d54c1b80e2) (w 0xb462c886690952 0x123c2fc88bf0796 0xb4261ac00d007e 0xb461e5803f091e)))))) (q (q (q (q (q (w 0xb1c68c8e2d1121 0x44c4198d7d0542 0x1f1a419c1f91032 0x2182419c8330df6) (w 0x232c19c883308ca 0x38ac0a148338daa 0x367c16288e308d2 0x10620a1c1f91afa)) (q (w 0x311e28285171d3a 0x40c62385351241 0x3d40a18861188f 0x1acc16888bf1066) (w 0x223c24784af0796 0x232c34b8c351032 0xfc19c86d5001a 0x311a419c00d116e))) (q (q (w 0x832447c3cb091e 0x28bc4cd420d86c2 0xfc0708a2f8672 0x311e036813a986b) (w 0xbf262ac6270bc1 0x1b6c4194c5983f2 0x319607387de9067 0x320a636ca170fcd)) (q (w 0xce437d899b0786 0x34636803e9907 0xacc54e87e698db 0x40c08083089943) (w 0xacc19c835f08ca 0x33d60fc86a899ab 0x12bc09180a10b2a 0xadc33440a181ea)))) (q (q (q (w 0x10643c380230dea 0x313408e81231b42 0x12dc1ed83dd07c6 0x3d434b8599160e) (w 0x28c42828517091e 0x13640508d01007e 0x1a04300848f0d22 0x285c3e940a181ea)) (q (w 0xfc0508465189b 0x165439640a181ea 0xb740e18b070b66 0x16642478c350c2e) (w 0x38419c86810c02 0x1a4426c87c9007e 0x28407a86810c02 0x1cb60188b7c8143))) (q (q (w 0xfc583ca170f55 0x320e34b8c82986b 0x74467eca7b1c89 0xfc3008c830376) (w 0x1a4426c8d85186a 0xfc34086010da2 0x33dc66a8c4c9907 0x2232680c599007e)) (q (w 0x34040bf4d198672 0x20cc01f80a11906 0x2322050cc6d0da2 0x42c3b7417f8222) (w 0xf2c6d348338222 0xfc19c88b71193 0x320e00680a1115a 0x12dc1ed8a3d1321))))) (q (q (q (q (w 0x26462ff848f01ea 0x3b7451ec3c31b4d 0x3440c8aa91a03 0x2aa465088609553) (w 0x1b8c19c8c831322 0xe3401f800d115a 0x119445749918142 0x25ec4314aa990ae)) (q (w 0x328646488b89907 0x143419c8c831586 0x1b3c0898aa91907 0x2322554c0f5007e) (w 0x352e01f8d238672 0x35425b83e31b0d 0x352c42c82b314fe 0xce407a850d19ee))) (q (q (w 0x2aa26a7c48f007e 0x229a554c9910142 0xb444534d57967e 0x22bc62c86971ab3) (w 0x35b62578807114a 0xce46b689ff1941 0x167c3584ca1807e 0x1aca2cfc66905aa)) (q (w 0x1a5c2cf488f911e 0x215c45288af0566 0xfa2cfc339091e 0xfc650859f1906) (w 0x2aa655489910142 0x32469287ff0f41 0xfc19c8d4b14fe 0x1b3c5544c838a1a)))) (q (q (q (w 0x2b3c01f4aa99322 0x35b646c88569943 0x2844528ca10f79 0x352c3df4ca19552) (w 0xfc5548ca11d9a 0x12bc08984dc9553 0x328634086010d22 0xfa6bfc0690169)) (q (w 0x33f26c1c0a10516 0xce465d881d1a02 0x2844c88aa91942 0x28601f8d8313fe) (w 0x217c3238ccb0411 0x1f40eb8223043e 0x1804088810b0ede 0x217e13b82088217))) (q (q (w 0x264455486cf0215 0x360c19c834f0142 0xf9c6c3410b807e 0xfc06a82b30a1a) (w 0x1f044ce8aba869f 0x29fc25b83db069e 0x123c08587b50566 0xce455485991322)) (q (w 0x3b3428680a119ee 0x42e07a803f1b06 0x1ea21a7c9ff10c5 0x32469f8d250ffe) (w 0x143419c834f14fe 0xf9e3ff87a2869f 0xacc59f81031b0d 0xfc19c8a7f01aa)))))))) (q (q (q (q (q (q (w 0x32469283e70a1a 0x143401f833914fe 0x16640bd8d8687cf 0xd3a55dc2b30672) (w 0x2aea1a7c03f0d9e 0xd3c3da8a7f01aa 0x360c2868ecd0216 0x123c19c80a119ee)) (q (w 0x2865548991007e 0xa2c36f8a170fa9 0xd14568410b98da 0xfc050810a869f) (w 0x145c282892a8217 0x16862d084a89323 0x1f9a554c3271705 0x42c006803f1526))) (q (q (w 0x1d5e3ab861c9527 0x2aee6f78ee7007d 0x2a4c36e80a10216 0xce44478cd48143) (w 0x1aa2085c4650d2e 0x3164354c1f90246 0x1a5c16887c1111f 0x12bc3df87af0f92)) (q (w 0x1f5456787de85a3 0x31b461d8681142e 0x1364168803f0142 0x30ec3368681131a) (w 0x1eda168cc6d0142 0x33dc01f87b50216 0x2a4e34089228217 0xce42c08cd510b2)))) (q (q (q (w 0x123c5664acf99ee 0x2332650c0e11707 0xcc41a183651c0e 0x103c46c8e5110de) (w 0x2842478ca10d02 0x23c2650c03f18da 0x2b3c4288ca10a2e 0xfc0708cf718da)) (q (w 0xb446368a470216 0x21dc4fc88628217 0xfc168810b0f92 0x2b2a085cc6d148e) (w 0xb4661d83870cd6 0x2b3e6368a471869 0xce424788d90b39 0x167455b87d48b3b))) (q (q (w 0x2b3c070848f05a2 0x31b4050803f0216 0x233c1c78e508217 0x27d2168c0ff11b2) (w 0x17ec349438f8c02 0x84610883028b3b 0x7e467a8b0b04a1 0x9462fd840f0cda)) (q (w 0x942467c2cb007d 0x27fc6ac4251871e 0x22ba567c03f0d2e 0x9445a98acf15fe) (w 0xfc16684af13ca 0x28461d86710c06 0x2d4c45c4acf98da 0x2b3c45287bf13fe))))) (q (q (q (q (w 0xe3c01f8c3b0ce2 0x21b2567c0a118da 0x123c567886b1356 0x284636838f0216) (w 0x3b3446788a4959f 0x284636838f007e 0x233c1c78b82919f 0x28401f8acf01c2)) (q (w 0x2d2467c10b18da 0xf8407a84a91a12 0x1ef445383cb167e 0x320a567c03f091e) (w 0x352c5674b0b9a9e 0xfc1aa859e959f 0x31b45678d4b0b32 0x2b3e1c788a48b3f))) (q (q (w 0x353a5c1c38f10b1 0x31b405083e7071e 0x18044eb43e799ee 0xf9c4ebc7bf09ba) (w 0x167c5678b83095e 0x196a1f3c0a118da 0x1a045854b838c42 0xf9c25789d7081e)) (q (w 0x284636859f159e 0x167e7668d6c87cf 0x42c01f833907ce 0x2aec43543e7919e) (w 0x1f82085c10b07ce 0x19c410843e7968e 0x13640d6868f02ae 0x23d43d542119a5e)))) (q (q (q (w 0x84659f80f50422 0x84610888f50fb9 0x12bc108825107cd 0xf9a108c2cd091e) (w 0x33b43d543e7891e 0xf2c24782cd1d8e 0x1f72467c5fb1a5e 0x33b43ee48f581ce)) (q (w 0xd5445748f591ea 0x84446788571592 0x34240ab421187ce 0x2aa1f3c4d9035a) (w 0xb341f380ab8796 0x2cfc07a83e10796 0x123c1e588f50422 0x31b408580a1007e))) (q (q (w 0x216c1aa88628217 0x123c4d5810a8423 0x6ec0de821a8217 0xfc165810a87cf) (w 0x2c9c23f86408217 0x2da2467c6530cb6 0x1efa47ac38f18ca 0x23d24d5c8a51a5e)) (q (w 0xfc0508c6d0216 0x42e1a787d28143 0x31521a7c1eb1c15 0xa4c11e48f587b6) (w 0xd647444293853e 0x2aee1b68eec93af 0x19ec16287430479 0xb72564ca7b060e)))))) (q (q (q (q (q (w 0xf0c5be4acf804e 0xebc38583a89617 0x3aa40f7470b834e 0x30d600783d696d3) (w 0xc0a62ac0f51afd 0x123c6784c658172 0x1f447638a5698db 0x254449382209907)) (q (w 0x254631f85dc924f 0x32527c0c9149d 0x10cc46c4ca18bd6 0x33c44244433940a) (w 0x33b60708e8e99ab 0x2542607c1d5181d 0x324a8c23d05f6 0x17ac4374cf58bda))) (q (q (w 0x34260c487dc9a03 0x3bca6a5c1e311e9 0x17c465943818702 0x353e53d879a9967) (w 0x2eca6acc11302ad 0x1cfc76c4d6d8aa6 0x8f416285d69aff 0x153c24d45d794f6)) (q (w 0x360e15f8dc68937 0x34ca0bfc11302fd 0x1b646fc4d338d02 0xbc60d282f09b0f) (w 0x36624c7c3b7131d 0xaec05b4d8d99ee 0x6c636b81b0816f 0x192a12bc1bb04ad)))) (q (q (q (w 0x104c4d0464b9856 0x2e2a3800a8827 0x24f204bc017012d 0x1a14607493d833e) (w 0xbbe34b82ee9343 0x50a4d7c1e7135d 0x2f4c24241438bf2 0x303e2f48ce2890b)) (q (w 0x392205bc497016d 0x13540054ce3868a 0x25e21280968017 0x2826cccc750f9d) (w 0xf5c2da4dc18bca 0x37360c98d1c9b8f 0xc1a6ecc3f914c9 0x11a474a4de18cee))) (q (q (w 0x378e7098da10286 0x37e63e381890fcd 0x383e0c881970f55 0x1ec20a8c07902a1) (w 0x22244da442b8856 0x385e2f488449113 0x2a270fc5e9007d 0xa1a054c6070c16)) (q (w 0x20b271bc52f17a6 0x352c3604e398bda 0x352e29789a71d4a 0xc0271ec43f07ad) (w 0xd7c4104e3f8cf6 0x392e5ae800c9c8b 0x393671589db12a1 0x396e45c85e71181))))) (q (q (q (q (w 0x1b0272fc5eb1161 0x19ec313830706ae 0xf6c07a85df0bc2 0x398e29789a7096a) (w 0x12ca735c5eb114d 0x17ac42345bf8b7e 0x3a1e091876e9ce3 0x1f62744c5eb10b5)) (q (w 0x179c3e047d9891e 0x17b44524e8b8f7e 0x4fc1fd89a69d2b 0xfee2478197122e) (w 0x17724d3c5ed1cbd 0x6f40e0881d0c66 0x3a6e2f687be9cbf 0x2de274ec5ed1015))) (q (q (w 0xadc16c4b798222 0xb740e3883e9d43 0x4743fd41c5838a 0x6fc0de83029d4b) (w 0xb5c1ab8a889d4f 0xac41834a89872a 0x353e7538d4e9d53 0x152c04ac0950301)) (q (w 0x16f418882fc9d57 0x9e411e42fd83f2 0x6ce0fc81b28623 0x189c2f088e314cd) (w 0x197c1bc86bb06ae 0x21ea533c52f1cc6 0x1cc2731c3c1077a 0x24fa75ac32b0676)))) (q (q (q (w 0x24fe0e38b97079e 0x57a768c1890fa5 0xb5a0afc4ef0e22 0x19ec17f42b5856a) (w 0xf6c31383570bc6 0x12d425c891506f2 0x189c57484b289df 0x2e722f1c6c106f2)) (q (w 0x3fc70286271d02 0x57a574c0ff1d76 0x2dc39184b502ca 0xc2c6d581ef092e) (w 0x2234135806d00de 0x394417b8cfb0272 0x57e07f8cf70566 0x12d41b284971b55))) (q (q (w 0x3fc67b88ed1b2a 0xcd458082dc99f7 0x14bc1bc8d4a9603 0x381602984b89a97) (w 0x17e4533c1f914cd 0x102c1e387a49d03 0x116c5f843c7881a 0x116e25c891515aa)) (w 0x245425a827306f1 0x45b88b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,32040223829836485148057604),(5,1040455223410442393),(6,8121024599),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(25,62871669684270893737582734),(31,92915712581684),(32,9003056068993060470933),(38,824251651749404776),(42,549710667148427715454281367700),(51,59848580340445931772117127),(57,648554082684076057),(74,8191286718314249896081),(75,999912927468396679),(79,3691421725),(80,92915846938711),(84,15301697640),(85,98966247874647),(90,5645379301272461942805),(91,391843405895991315),(95,1148524019999588512),(97,1121523314164293729),(98,139646432895029),(99,968373436022988947),(117,906210496653136089734894305340),(124,1121523316177674409),(130,48362678163893037057048644),(133,100064081395765),(152,32039965665502439132938244),(161,8523359632990726799510),(163,14966907031),(168,65287897906426778783719557),(173,999903581619535899),(175,3763527634444456501268),(179,1013416031312748704),(181,418870503634346005),(182,1099008066954502340),(187,57181383319588),(189,47834259185671),(191,84122774044726),(216,1148524020133863584),(217,70126220951341721758015622),(218,8560329705974331129990),(219,140204444541154),(220,1324114369768120326),(226,2150185501824687082370019671310342),(228,1315079681447600132),(229,1315106069726666756),(236,12886450356),(239,1153058409375604889),(240,1026919682631049348),(244,100617260679191),(246,1008905282778824725),(247,1324114368627269638),(257,819750800968704134),(258,8523710524),(259,1035923583082487942),(260,1035927981531652230),(261,6778707988),(262,572024227247915055),(263,53329871134749),(264,1121496371229933622),(267,136347965653057),(277,1769972931565568044),(281,53330676457501),(283,441403896880578610),(285,69825297244231),(286,102266259734690),(296,77380439974334148487053481),(298,1153052362061512877),(299,1153045212618424485),(310,30239925592079),(312,1153027620096778400),(317,1148555360644874433),(321,571992890495352854),(323,38387305919408949461983253),(325,123151745474613),(329,837766848812695697),(337,7121298999747663904913),(346,32989308690452),(350,163425616602537183589726994436),(356,1040437078246555702),(357,55531176108057),(360,391848905400557593),(367,126450683011092),(368,103366241058964),(373,8560320682279045922876),(375,572008835897286711),(376,140202833838225),(381,1040433780048076967),(382,9187518997881305768086),(388,2028404388097684947838993942331398),(391,441397847553171511),(392,860289795288826018),(397,123151745433653),(400,12950091770787864870978),(401,311992929939422362203222278210),(402,745532),(420,262462633392378466706752110620),(423,17614360195764928077432756408097587204),(426,17114800359),(437,869299743725289634),(438,106115691282594),(439,1148524020670759074),(444,69825297276990),(448,140200551743650),(450,1148522920622260386),(452,16643981405),(453,13691822217),(455,140754200338601),(456,50581561843748),(459,2576140873485902440565880637571116),(462,6510231572),(472,80273342496835),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(483,144297005587169337887797071298041693143044),(491,13691822212),(492,15302434948),(499,127555161366691),(500,12027736550504854511622),(502,8191327264457945718919),(504,126458200178887),(505,47833453879321),(506,126457663250566),(509,4685909891719199137812),(519,1153058410180960425),(521,1098978926540275860),(524,15053020595190753755202),(526,923326993851793540),(528,14905446628856040955950),(529,932334193106534532),(531,67076987822125),(532,986377388634980484),(533,11275534357),(534,119860593524899),(537,10773348929249241931780),(545,1153052362061488304),(557,38387158331941711203450884),(562,571992890495377430),(576,1013429776952729733),(578,38387896237737305700835372),(589,1148538315932745878),(591,1013428675696337044),(605,139646433239133),(628,1040432131384615062),(630,468430992873914404),(631,69822218338743175975985174),(637,140203706269883),(639,7121294493398921978018),(641,572010485097168925),(643,14610298733023677939778),(645,15053020599040051101762),(655,1835229),(658,1747456585514975276),(669,7121289985950399873177),(672,1013432525396541492),(696,69825498636320),(698,468430992672546863),(702,55529364168724),(704,55529364168729),(710,77379554481079565961142425),(713,222108194734179),(715,9150620954450769625110),(718,1153058409308422313),(719,8264961035892215423001),(720,454917993693224980),(727,1116976830361927800),(730,1062977070777794724),(733,30225580658762184805892100),(735,4095650118955552137298),(745,131407277514886),(746,69826370871355),(747,824254400864469145),(753,69823804758733514997424190),(770,2150183034105337481418875389460524),(775,100617462005910),(776,1008906931979452512),(777,572024230267854903),(778,1744450652739608897723787269685252),(782,1639370194458083372),(786,130307430383788),(790,1837528578062385196),(791,1648378493358686254),(792,423388948615282714),(800,1144045712428351662),(802,1031430430090764457),(804,77380070940361938091606176),(805,9002857884217687482516),(806,1031427681043259561),(836,32038895686787773938122796),(850,486445941139406916),(851,1117018059967266898),(852,75264155684703895750516887),(860,136349643374613),(882,1751936540138848260),(883,869298094457880736),(884,1769950938648330244),(885,1787965337157812228),(886,1026874044911419417),(887,1751958533056086060),(888,1823994134176776196),(889,3318039),(890,1842008532686258180),(891,9371630587169709924376),(892,1026904284635504661),(893,37387422310425),(894,3350797),(895,1148555359436914863),(896,1040457421158785193),(897,657599221733728277),(898,3186967),(900,70126220951324678992216199),(901,9445746381770938720418),(902,9003056068993060806820),(903,3350807),(904,3219739),(906,3350811),(907,3318049),(909,3252517),(911,3350821),(912,3186983),(914,3252519),(915,1040435979809603753),(916,3350823),(917,14646976032994075500562),(918,270245117183557637),(919,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(925,3350833),(926,14499618272979467206722),(927,14942340130748496445506),(928,876636),(929,1044962122311000230),(931,3350847),(932,4095641094161963606038),(934,3318087),(935,69824827506767),(936,224307217989731),(937,14610298737421724516418),(938,216060880781411),(939,32947139744644019507281964),(940,262472305868950137102397882384),(942,3318111),(944,463918595878346759),(945,1040437628137422984),(946,80273342496875),(948,92368775725188),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(959,963850593599782998),(962,819735405523927094),(963,1035908187637710950),(964,684627416702812184),(967,130618134431408136),(968,657604719426961424),(973,1040435979809554582),(982,269902967459890680502558244892),(988,1008886589873487968),(994,15089936610131060293671),(997,1148554806257565748),(1004,3579082729298489434137),(1010,35738289135648),(1013,69822476669742844266422359),(1015,1148554808607260825),(1017,1842008533156143110),(1019,7969754636150751002757),(1021,810728206269186100),(1023,53332488495121),(1024,490943490231140372),(1026,1148541614803321039),(1028,544992186539229222),(1030,544996034964398118),(1032,544992186538844167),(1034,761196308224704647),(1035,140200686092433),(1037,53332622712857),(1043,73752924623199419241889884),(1049,1143998428126150782),(1055,2150098844208105591415719610859524),(1061,11274821693),(1065,1117012568181407864),(1071,1035927981732978822),(1075,136347495620628),(1081,7248289851),(1085,8560329705973257527465),(1087,2251617368972795316747496375877660),(1089,1031429879932199060),(1091,9445804950009323200717),(1092,628940642424331268322118254734),(1093,1148555906575147156),(1094,32989040254996),(1095,75264155684703895750516898),(1096,1116972980930379896),(1098,544994935452770340),(1103,1148524020133937302),(1109,74961665921310322167300232),(1114,8560329705973257527431),(1118,468430991934283783),(1122,869295345343234198),(1124,6778789948),(1126,56631157776466),(1127,5192925803409968284175089259659440),(1128,104465887043734),(1129,8523595838),(1130,6308945942),(1131,7248511044),(1132,32989040255001),(1133,9408812373322977894598),(1134,53332622811168),(1135,3911115110478472429574),(1136,131401304367238),(1137,1071984270166614182),(1138,8187772957),(1139,1153061708313116883),(1140,17593863946257),(1141,100067638165525),(1142,423386197889835033),(1143,34088551882774),(1144,6174728212),(1145,1148536666665402521),(1146,1044962118283944007),(1147,84122774044758),(1148,373834506756661273),(1149,1013428673683046536),(1150,972883632652992648),(1151,495453140528439366),(1152,67102983902946036691419280),(1153,6308945990),(1154,9445881510652762488994),(1155,7969682573058013659200),(1156,134703127912598),(1157,140200014823574),(1158,136347495735383),(1159,140200014921878),(1160,8523726942),(1161,123709488251033),(1162,572017632124526614),(1163,5839028244),(1164,8523726910),(1165,98959536332805),(1166,7181320242),(1167,572024229194113079),(1168,69825297129527),(1169,136905574064297),(1170,136904768757976),(1171,8560158547195238596744),(1172,30240126828564),(1173,262470492037476332793191841836),(1174,88520954478620),(1175,968374537145360519),(1176,6510215200),(1177,100617260548159),(1178,1153061705292841113),(1179,1103500670391599254),(1180,855784545856987271),(1181,106115154387079),(1182,9445602263832808669337),(1183,468429890140667909),(1184,134702456684694),(1185,1098981675453816980),(1186,105015844151461),(1187,8781695141206178586793),(1188,105565801275564),(1189,106115154460822),(1190,6641553030194527731764),(1191,1044941227764777096),(1192,631419546256495266526410383522),(1193,571992890495336480),(1194,9408852891972372971662),(1195,1013428677844189334),(1196,69825498669118),(1197,999917328065290406),(1198,827469),(1199,869278850789572744),(1200,4563820564),(1201,1144045712428294318),(1202,8781695137908314874032),(1203,77379554463061318557016224),(1204,8560158544446727987336),(1205,1153027620230996128),(1206,3578938583871427608588),(1207,10939973686),(1208,74959636504734939191738488),(1209,69825498357789),(1210,5839044630),(1211,1040449173949046870),(1212,98966247800919),(1213,8523579452),(1214,571992890495352870),(1215,8188076092),(1216,57181383295046),(1217,9003029041897000100018),(1218,1035946675980648595),(1219,13540387581146570522690),(1220,274854729019115366590001463342),(1221,8523702364),(1222,136904298922153),(1223,3911083585281550499844),(1224,32039965665502441817620524),(1225,67626274054214),(1226,105011884277870),(1227,8187715613),(1228,1148524019999588505),(1229,67077457584181),(1230,91812912316438),(1231,32989040255012),(1232,1044961020249284777),(1233,57181383041069),(1234,1121496924677243028),(1235,126459139006569),(1236,6778749010),(1237,75264192587187691981635608),(1238,1992356458997481521156),(1239,468430989786751023),(1240,34088551882790),(1241,1148545463630962895),(1242,628940642424331266672850813070),(1243,9999974468),(1244,53332488224785),(1245,15905800284),(1246,8523710556),(1247,571992890495377446),(1248,53331817308189),(1249,140754200363189),(1250,9187541525778134745284),(1251,90713266470932),(1252,88520953921552),(1253,10200981525),(1254,125357211033664),(1255,105007051874342),(1256,436900847075991577),(1257,117661570228358),(1258,35735805804561),(1259,14905446628856175190060),(1260,9445602264932790042685),(1261,77380034150470326601253037),(1262,35737349365785),(1263,9445804950009255952588),(1264,136904567357609),(1265,5838708756),(1266,9445854489604888641688),(1267,1148555905367113890),(1268,4685909891719534927897),(1269,14160723988),(1270,6778748948),(1271,1153027620096827559),(1272,12079800341),(1273,114905475416096),(1274,140754200363237),(1275,73753035317191151377662044),(1276,35737819324441),(1277,50581091942420),(1278,136904768684213),(1279,69825498456117),(1280,9003042535651304448173),(1281,55531847196697),(1282,30240126828569),(1283,7248510996),(1284,7248551956),(1285,59380137893913),(1286,9445804950009255690412),(1287,126457663250575),(1288,125356405727284),(1289,810701262730567705),(1290,314470321470415540720478142508),(1291,5838905373),(1292,1071984268623085677),(1293,1098981675453816996),(1294,125356539945014),(1295,67076383940677),(1296,7248535643),(1297,9408663734191759048854),(1298,572024229395554366),(1299,810701263603138593),(1300,53330877587476),(1301,1026920776101969940),(1302,1026926274331279380),(1303,59377990410260),(1304,50581897388057),(1305,864790095776677913),(1306,486445941139210300),(1307,6174695484),(1308,869298644079460514),(1309,6174572604),(1310,13221240892),(1311,1035926876180766772),(1312,11275083869),(1313,55531511455769),(1314,53330877587481),(1315,136904298537113),(1316,29140413874201),(1317,105559626096665),(1318,92368640614409),(1319,13221666898),(1320,69825297104947),(1321,17593863929861),(1322,53331817504836),(1323,53331817111572),(1324,391858252256043033),(1325,8781695141208258961583),(1326,58337681351875366213795860),(1327,53332622442525),(1328,50583373783065),(1329,53332152852505),(1330,69825498636358),(1331,70126220757662195010773079),(1332,100617461874751),(1333,6510329888),(1334,1153061707238965410),(1335,125352849211457),(1336,30240126844950),(1337,45633423851542),(1338,1148555359906676919),(1339,144296838723706290810587421937615168020501),(1340,238708374114467845),(1341,105015642783906),(1342,6174507059),(1343,50581561843732),(1344,29140413816857),(1345,30240126771225),(1346,1143983578276077593),(1347,572010485164728400),(1348,55313890563358362293239828),(1349,1026926274331426880),(1350,1144031964371361887),(1351,572010485164728352),(1352,7674606730971398152334),(1353,136904567431337),(1354,1121530463204860057),(1355,67103352927916547201744948),(1356,752170961121763381),(1357,1157564758922084416),(1358,3557179421),(1359,1144039658134143058),(1360,117653515968562),(1361,999887088206897294),(1362,6778232852),(1363,6778232857),(1364,869291495843684413),(1365,50582098714653),(1366,125359358738457),(1367,4058752127208035762198),(1368,100065759117333),(1369,5838708761),(1370,1153058410180911319),(1371,5503164436),(1372,136905574113505),(1373,77378373736312819101745312),(1374,631419243840446821342454792354),(1375,972895730301067411),(1376,57181382934548),(1377,69825498636343),(1378,680061137596874760),(1379,8302003222551192674454),(1380,70126220757663846895992982),(1381,1153061709118447806),(1382,1026926273660190740),(1383,270245116042616837),(1384,8523317277),(1385,109413689344135),(1386,14647138180723541983236),(1387,140203236565190),(1388,5192871331931180512407868379775136),(1389,752161617890566242),(1390,972869339471618183),(1391,73752444805181622010978437),(1392,1031423831812808851),(1393,1153027620096721056),(1394,118209782243481),(1395,9445746394417134690464),(1396,70126220505415531538866201),(1397,6980149325),(1398,12818833502),(1399,972865490711134341),(1400,140754200355032),(1401,136904701649112),(1402,9445602264932722991264),(1403,8301904128514842706080),(1404,262474119626695511910847709250),(1405,55012618830098828113281158),(1406,56631157776406),(1407,6778789975),(1408,292763115857379348),(1409,5172633490890096238072543470485671),(1410,1153027619761291424),(1411,83568722616344),(1412,136349442048082),(1413,108305922301972),(1414,663629),(1415,1153061708313157822),(1416,124807187701924),(1417,124806717800596),(1418,130303671771268),(1419,53331683188761),(1420,127008962560166),(1421,1153027619627049120),(1422,1040432131183132807),(1423,9445881505701738938530),(1424,262470492037476332790977044486),(1425,7248248861),(1426,1031423832416747653),(1427,131403921899695),(1428,100617462079638),(1429,9408852906269715611798),(1430,468425493705179204),(1431,999899734335553686),(1432,572010484828921881),(1433,14942159953224739758086),(1434,56631627538470),(1435,1148524020133961878),(1436,1148544911525945506),(1437,7969961829224420925593),(1438,9445746381770133438626),(1439,6912925718),(1440,10201768071),(1441,136905573990569),(1442,9408970012502665863330),(1443,5503361053),(1444,1071984270167023814),(1445,106115154362518),(1446,100059920703542),(1447,9445881505702812680354),(1448,126450682830909),(1449,140200014921881),(1450,140200014946457),(1451,73753035317191153592598660),(1452,32040260876464610472935428),(1453,139653278580805),(1454,1144039658134380649),(1455,1026920778719633462),(1456,12080128061),(1457,968379483134885942),(1458,1026919679208005684),(1459,1148544910854791304),(1460,262474118187664802384907116550),(1461,123151745474580),(1462,10201309208),(1463,1148544913740587177),(1464,88859885128367218314625047),(1465,9445881501854723227808),(1466,131400163344446),(1467,1098981675319574661),(1468,810732055700734004),(1469,6936790980428728860740),(1470,37387422310420),(1471,118210252169397),(1472,14647012062339038109700),(1473,9445777926760881848493),(1474,1270064574820999191),(1475,50583038042137),(1476,47832917008403),(1477,34088551653395),(1478,118210453495986),(1479,118210453495989),(1480,9150553440594842026038),(1481,17614218290707897049534109230584750124),(1482,6510305348),(1483,454892702778163205),(1484,69825498669088),(1485,77078171589914098054824056),(1486,391851654649405465),(1487,981897982156210240),(1488,69822679752751),(1489,1144034165945630846),(1490,98964569858100),(1491,876604),(1492,9408852909568585629841),(1493,53881573171255),(1494,6174548027),(1495,6174498845),(1496,69827176046639),(1497,119860593524904),(1498,55531511422981),(1499,30239858483222),(1500,50581897322528),(1501,51682885427225),(1502,1004420927289540672),(1503,468430992672219143),(1504,31435871794158843363450912),(1505,1153058409173917865),(1506,572024229798355023),(1507,3837386691975785865248),(1508,3837377684772437008389),(1509,9445881511203122577584),(1510,486445941273698372),(1511,119687567288490562035482690),(1512,9445881489759759950000),(1513,8523702366),(1514,69825297129531),(1515,1153061707843354814),(1516,247715573369307155),(1517,572024229395554336),(1518,125354526933013),(1519,69823350923296),(1520,4021845122763840700453),(1521,108312969494662),(1522,3837377682025805750308),(1523,1026940575633997924),(1524,6678482547141717557264),(1525,1148555359436914878),(1526,968378385771675814),(1527,1148548761762906235),(1529,6510272580),(1530,454899300049502253),(1531,47833453633555),(1532,269902968788186869195566759980),(1533,269902968788186869195566759997),(1534,1837529677708247086),(1535,571992890025566240),(1536,1044962122311065775),(1537,981902380337037398),(1538,12684615772),(1539,1148548762098712766),(1540,745540),(1541,1148539963723579554),(1542,468429891281420293),(1543,60480052568151),(1544,123160135065804),(1545,53332488609824),(1546,108308875231240),(1547,1148554809681100897),(1548,77380661366798129219485894),(1549,810727101253754889),(1550,67076719386653),(1551,122408425186410819356295234),(1552,119688342092277903713206338),(1553,140202162446514),(1554,53331481591825),(1555,106115355779234),(1556,119989097627488584571437060),(1557,134153036538019),(1558,1130537659036631188),(1559,56630687506451),(1560,70126220933327874010955926),(1561,12684329028),(1562,13691822215),(1563,69823657410009289765077124),(1564,140202162446517),(1565,140754200461481),(1566,1148554810553598168),(1567,468427692862636064),(1568,12214575158),(1569,131407076188294),(1570,67103426624814250410000526),(1571,13745371906055),(1572,57181383442509),(1573,819754098428919829),(1574,100061397041205),(1575,468430991464718404),(1576,9187509969790390550692),(1577,463906499438460975),(1578,5645136061257952174089),(1579,468430992672694351),(1580,75264155630643656852258966),(1581,1153058410180829337),(1582,1765480330611507246),(1583,33539064520742),(1584,7674638256168252850309),(1585,9408902454111483855017),(1586,824256599484965011),(1587,2150098843603716468584700197396484),(1588,6778748988),(1589,1148538315999994054),(1590,549493036447883317),(1591,53332622417945),(1592,88859885128368867582066694),(1593,53332622385169),(1594,53332622712861),(1595,1376349),(1596,1148554810553540824),(1597,99513923313761),(1598,7969961814378463568020),(1599,57181383213064),(1600,69521536635570077949935753),(1601,810731502320631860),(1602,99516742271076),(1603,319785263914213397),(1604,7969817696441138839687),(1605,1067410293070250052),(1606,8191327264458147291289),(1607,131404995559591),(1608,7969808679346279424133),(1609,75264155563089663045582945),(1610,7969961814377993674887),(1611,140204444549336),(1612,8486475169637499846790),(1613,8486475169633473290374),(1614,6198795139783477764230),(1615,118757524643975),(1616,8121016407),(1617,126455112474729),(1618,972865490711117959),(1619,139646433116213),(1620,12080357428),(1621,6752080354657738432599),(1622,9003056068993060610221),(1623,720660063085305865),(1624,9187550532977523703905),(1625,1099008066954502308),(1626,99513923313756),(1627,69825901371479),(1628,1144006671241846871),(1629,17114800357),(1630,6912983127),(1631,1121526065091354820),(1632,100616589467780),(1633,69825162911773),(1634,91816133959767),(1635,1153052358302605393),(1636,8486358058452854882472),(1637,1121527164602982497),(1638,1153058410180960485),(1639,2576128490155799620174094440783916),(1640,10810269458237556883522),(1641,2150158270771006118238528899162116),(1642,6641377364520427208759),(1643,57181383442468),(1644,6913040420),(1645,9408965514402811355326),(1646,6778667028),(1647,53332421566496),(1648,6376087572),(1649,434205),(1650,12818833518),(1651,77378373745324965554774164),(1652,8523358237),(1653,794691),(1654,47832447229977),(1655,548917),(1656,549493036112338997),(1657,67074706038837),(1658,8121000023),(1659,67),(1660,1153061707239112879),(1661,314467601055266492131557031940),(1662,824253301151514774),(1663,1153061709118496990),(1664,1035933475532513344),(1665,292763116192899092),(1666,35737685082141),(1667,35737819324445),(1668,1008859097451470873),(1669,8191295734861366821014),(1670,1031423831812767891),(1671,140200685936793),(1672,972883632652992660),(1673,1153061708313141438),(1674,140754602811582),(1675,30240126771220),(1676,35737819324436),(1677,571992890830938160),(1678,17593863929873),(1679,77379554359466430687420578),(1680,972895731106570390),(1681,55531847295029),(1682,761192459732680849),(1683,571992890830938144),(1684,436884902144024601),(1685,9445804950007712161961),(1686,1121499673456427156),(1687,1121523865665151129),(1688,1153058410180960472),(1689,1153058409308528856),(1690,999917878962176135),(1691,1121530463204942039),(1692,75264192600716641195188359),(1693,73753035317191154062360708),(1694,140754200338648),(1695,572010484829003831),(1696,6644531220),(1697,114905475432540),(1698,1130525566757953671),(1699,292768064666312729),(1700,35738288889881),(1701,70126220505421030774784055),(1702,6494042136800291659911),(1703,127005875339414),(1704,77380661308244735987212496),(1705,12080816263),(1706,292766964349378577),(1707,1035951066040688662),(1708,972878135564640392),(1709,1153061706366836926),(1710,999919528296767623),(1711,1121530463137759401),(1712,140754200232105),(1713,35737685082148),(1714,1062977070777794597),(1715,436884902144081949),(1716,9445881511201579065520),(1717,69521425955105635693084806),(1718,1148540514352070824),(1719,83016819294246),(1720,999919528296767638),(1721,100616455241875),(1722,88255422209552704338296836),(1723,1648386740299874343),(1724,1148524020133838998),(1725,116011228913814),(1726,1040432131183288470),(1727,2576128490155799620174094575067180),(1728,12684615777),(1729,1031424932129742981),(1730,139646433157173),(1731,140204511600833),(1732,1031424932129833108),(1733,311992929976338370547801489474),(1734,15717068780756244143063044),(1735,1819482839713095684),(1736,47832447107091),(1737,1031424932129874068),(1738,423386197419933718),(1739,8187953229),(1740,92365487063105),(1741,1148545463832068262),(1742,20272877106370138091793196425368715270),(1743,1040440377856041110),(1744,1040457421293019305),(1745,9445881507353758015650),(1746,1842008535035191302),(1747,6510116924),(1748,32040297805993102333558828),(1749,30830043577577798159613956),(1750,104465886920857),(1751,67076383744045),(1752,9002826357370961207429),(1753,74961665921310322167300244),(1754,9445881521098123239623),(1755,8302034750497363517593),(1756,50581092057133),(1757,391858251249369095),(1758,98962556821556),(1759,7969961813278951940243),(1760,128104446902359),(1761,69825498415133),(1762,490949539357368390),(1763,8707908163812231250052),(1764,100617059377302),(1765,1153058408234393753),(1766,35735805788177),(1767,9408852905718818726041),(1768,136904298635417),(1769,1121530463204942017),(1770,140204444647656),(1771,6509797393),(1772,572014883546783813),(1773,8560104494653659848837),(1774,140204444647593),(1775,1148554810553598177),(1776,1130507972356915350),(1777,8523427204028507168930),(1778,77077802650529023699435670),(1779,1130525566757953686),(1780,69826371133527),(1781,1148554809747972277),(1782,8264830478786988376160),(1783,6510272532),(1784,10000015447),(1785,1008890439305035872),(1786,9039945045841385169049),(1787,215421516141055859897210675204),(1788,1116976278525190177),(1789,67076383842349),(1790,84023517582450822507331602),(1791,827483),(1792,1783483732796751938),(1793,69826371084375),(1794,423386196346060807),(1795,2576128491667288936085707345477676),(1796,544991085618315332),(1797,262463237744553761983627837444),(1798,1747451633954234372),(1799,83569393803297),(1800,8781695141205171814550),(1801,1071983720276615337),(1802,6494015113553259995281),(1803,1026919678134247476),(1804,628944875140655635248625090734),(1805,7969754636150751019153),(1806,32038674285319895036256262),(1807,761164968653152308),(1808,1008926177124515936),(1809,7248511027),(1810,468427693399597124),(1811,604171565363247490315808981016),(1812,999917878961954963),(1813,102266461036706),(1814,1044931881915957381),(1815,67103352950413652806238343),(1816,968389931113570457),(1817,549710667369995814319500083332),(1818,247607957346947703477347958790),(1819,572010484828676117),(1820,125355600846953),(1821,8560329705974398263431),(1822,14027366532),(1823,124807321936022),(1824,119687567288493311217205314),(1825,1648378493358686257),(1826,819747499681521727),(1827,140203236565158),(1828,4026966045),(1829,1144039658134380631),(1830,348491517697194590451075377167460298203298),(1831,972889682919817369),(1832,391847256133115929),(1833,1652879341253935148),(1834,12885663808),(1835,9445881521098123124919),(1836,89618654216292),(1837,9371981942711529709673),(1838,15033172061),(1839,127558852305022),(1840,1071984270166999175),(1841,574474000446768720772995268740),(1842,968361891083747464),(1843,14647012043646870560774),(1844,1835101),(1845,1035951067718557792),(1846,106113677393944),(1847,968374537145335961),(1848,1035926878462746676),(1849,981897982156111924),(1850,106115154485401),(1851,972865490711109768),(1852,423386199232012307),(1853,2576168108166508387948204992708652),(1854,29138736037896),(1855,14905446626656480772140),(1856,8523220013702877814871),(1857,423386197419933721),(1858,3210048751038498021398),(1859,9371770231199187894398),(1860,1035927977974374454),(1861,8486529178192438960152),(1862,12684615709),(1863,47832447000596),(1864,7969961814378463568008),(1865,42207492053861260425851385450760486960),(1866,1026943868463816800),(1867,88514981232656),(1868,2150170653798360943369593620054020),(1869,1026904286045216792),(1870,125355265302633),(1871,1148544911861424294),(1872,29139474219027),(1873,391858251249393671),(1874,6752319061932744146996),(1875,12282257558),(1876,855784545655636019),(1877,8301967182756507205777),(1878,1315079681447600149),(1879,106113677393948),(1880,8191327264456335212694),(1881,13221158932),(1882,14905446628856040898589),(1883,32040297616812779986280454),(1884,104465887043750),(1886,968378385771577497),(1887,139648178307093),(1888,436884902143983641),(1889,100616455266367),(1890,1099004218327802025),(1891,12080840725),(1892,797206957395468341),(1893,100617260679321),(1894,53330676457497),(1895,884827),(1896,819690869933482009),(1897,1153061709118447799),(1899,10134282327),(1900,14905541226988472623148),(1901,292768064666312721),(1902,125907236135081),(1903,126457663250599),(1904,8187994189),(1909,70125224696536460587991193),(1912,140754602934447),(1914,59379802447925),(1915,1013398437112578076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc6ca8e0519f5 0x2fc60c387948f4b 0x33ee29984950969 0x2f3a24bc4971cf1) (w 0x237646e856d0a06 0x2ff24b8c07d12e1 0xdac3cd4bcf8e66 0x36560e682e297fb)) (q (w 0x1e4a662ccc505fd 0x26742ef4e059a3a 0x3aee29f8cfe9cf3 0x4f2474c18711d1) (w 0xab41104ed581fe 0x3b961b187309dc7 0x24aa6b6c55b1ad9 0x144c2b74ee784de))) (q (q (w 0x6443e7451388ea 0x28c12d80329dd3 0x28e14d823c8067 0xbfa14dc1131695) (w 0x30ac3f84eed8402 0x8c611882a29857 0x18ba151cbd3118d 0x1e6a317c6bb04e6)) (q (w 0x12e2118c3730462 0x23341f0866316e2 0x1e6e0c283ac8d77 0x34925b8c4750831) (w 0x2f4e3e9878d0226 0x6ec0de8e150f21 0x385600e80130032 0x22ea614c1011851)))) (q (q (q (w 0x3172777c609181e 0x303c59a873d04de 0x1245394c0f9dde 0x12c473c4a7382f6) (w 0x47474344b187b6 0x39e62f6886c98bb 0x3a1e1ab852711d9 0x1f7a777c5eb0fc1)) (q (w 0x17ac4604ef38bda 0x3bee2f587c09df3 0x2b3c09f4efd832e 0x3bfe0d38822959f) (w 0x3032780c1a50b11 0x1bc2044c0d80de 0x362c3af86e90792 0x1254304845d0a72))) (q (q (w 0x296467b8aaf0972 0x30bc1f080ff117a 0x14e61af8ae88793 0x22f65998a530de1) (w 0x1ee2529c1f91d71 0x1bbc39a4aaf80ee 0x6643c64735851e 0x391441b4ae98322)) (q (w 0x1a7c1b186be9b17 0x8ac19482d49c8b 0x7bc6d58723038e 0x2e2417a810317ea) (w 0x8f20f7c2b31362 0x1a8c60085db13b6 0x2ce436386730d42 0x3ae61ba86d70c66))))) (q (q (q (q (w 0x3c0e45d84e91061 0x24de26b89370d21 0x231c40985f91d71 0x21c2782c8bb10ba) (w 0x20c47828f079336 0x3c0a782c60d0c0e 0x21747828849024e 0x3b7c1824f03913a)) (q (w 0x3ac40f185d09e0b 0x182c30483db098a 0x78c4ad44c58a8a 0x18242e485cb07b6) (w 0x15142f5885d0c16 0x2274093885c92b7 0x21c460e87e29d63 0xc1259bc60d166e))) (q (q (w 0x21c41ba85eb15b6 0x182430686071336 0x231c59b88490c16 0x256c454885d1d62) (w 0x256e44e88c71e06 0x1b4c1c789ed1165 0x384766850d10e2 0x174a56dc8c71062)) (q (w 0x19bc36284c91a6a 0x1b4463c86930cd6 0x21222e9c4d30a8a 0x174c4548adb1872) (w 0x227442e895b1186 0x2caa2e9c7c3118e 0x46c26a8dcf098a 0x22a42868740898b)))) (q (q (q (w 0x231c78185d3098a 0x2122262c89d10ba 0x7e441845d39e0e 0x31124adc11b060a) (w 0x3b7c56dc42508d6 0xc1429384d112b6 0xc0416282c70cfa 0x265435b82a30236)) (q (w 0x256e42e86090c1a 0x320259bc5270d81 0x18d45a44c45893a 0x373e33784c89693) (w 0x14dc1b387470ecd 0x105c1138229082a 0x89e30686071336 0x89c424812714d1))) (q (q (w 0x227430489191222 0x89e2af84c510ba 0x22ea114c3f509a1 0x1360fc804d0bd6) (w 0xc021b3c6830d1d 0x29a448c4415824e 0x105e44e8609024e 0x21c433488f90fc5)) (q (w 0x1341838b4b0562 0x183435e83570c16 0x20c43e181270c12 0x22744ad84171092) (w 0x297a026c85d098a 0x62c26887478a4e 0x21c44a587e30cfa 0x23e642481271d9a)))))) (q (q (q (q (q (w 0x78c06185d11175 0x3b344388373060a 0x49c1ed860b0c12 0x13446188f91092) (w 0x1f0c11388a9082e 0x217444e84c512b6 0x89e30b899a809b 0x1612098ccf70261)) (q (w 0x22220bc54b1a16 0x46c18344c5887a 0x23e621c861c8ba3 0x274a4adc603192d) (w 0xc0c31a84c115a6 0x80a534c5dd0bbe 0x80e2ee85db00ca 0x2cf464bc34b184d))) (q (q (w 0x2bd2685cb1b15c6 0x16446454af584fa 0x17a45e64c8b8bd2 0x34d41fa4eb18796) (w 0x3c1e03283069e07 0x20b2784c3cb1799 0x49c2684f0b9486 0x3c3e1c68efe9e1b)) (q (w 0x2232572cae51005 0xfac2ed4f1181ce 0x23d42594f138c7a 0x9409c48f59222) (w 0x2eb43974f15827a 0xfc4204f179772 0x4fc0238b589e33 0x391a5accbb50272)))) (q (q (q (w 0x263a78dcad700ca 0x12b425380470052 0x173278ec139027e 0x204409e80490096) (w 0x2ede5db83989e3f 0x4f415c80491c15 0x2edc17a82f91e2a 0x19f42644bb79716)) (q (w 0xef41df84c89c17 0x3c8e00688689e43 0x2bca061c0c31281 0x354c644494189b2) (w 0xc04181827d040e 0x1b6c523868f0ce2 0x1b447694c8989b2 0x17ec4e182509da7))) (q (q (w 0x59e0d3816684a3 0x3c9671682a114f5 0x16d24c6c4d31319 0xb5c0e18661044e) (w 0x3862113c33905ba 0x2aba70cc41b087e 0xaac10c4aaf80fa 0x3ca630183e69e4f)) (q (w 0xf9a4fac5fd13e9 0x256c3b44f2b8556 0x135c00e80190026 0x1fb47648f289e5b) (w 0x27f43fd811512de 0x64009801d0eda 0x25be796881d09ae 0x4c00e86030ed1))))) (q (q (q (q (w 0x1da24b7c96f0032 0x6440985e90142 0x25bc401801d0026 0x203c2fb81b49d93) (w 0x25bc0e081bd1d92 0xf5a4b7c0191032 0x16dc2d984470026 0x70434081bb0bfa)) (q (w 0x1ebc40c896f1016 0x4c00e876892df 0xd7c72f4ec98032 0x741ab85d10f0a) (w 0x6f400c8013037e 0x189c48c8e5e8ba3 0x17440de81c10bba 0x640da45d1901e))) (q (q (w 0x1db42e881c1037a 0x7400c8013101e 0x17465b0897a836b 0x10dc5964f2989fa) (w 0x203c2fc8768965b 0x6d400e80190026 0x259e71e8966836b 0x37fc190c3210a6d)) (q (w 0x161c220842c9e5b 0x344014f2f8b16 0x1a5c34c8c0e9e63 0x32840da4c0f8b7a) (w 0x313a0dac96f0f5e 0x6446934c4f98ae 0x8bc1a88c2a98af 0x146c65a43518472)))) (q (q (q (w 0x84342876b1a4f 0x6400987f106a2 0xc821a8c96f003a 0x3a430a496f8c52) (w 0x1f32799c2b301aa 0x2b943c282b31a0a 0x743b681b506a2 0x6d63d780190026)) (q (w 0x37921a8c4591255 0x126a236c46b08da 0x2b9600c842d07ea 0x1eba236c46d0301) (w 0x173a082c47b020a 0x129a2e7c1eb07ca 0x5f26f2c0d50926 0x74212855702c6))) (q (q (w 0x6d43d7819f0472 0xf14495416386ae 0x143c44684ad0682 0xd8c1b2802101ce) (w 0x10b457284e3103a 0x64009801d02c6 0x58e2de88130ffa 0x198c24885751255)) (q (w 0x9241ce88130ffa 0xacc44682d90616 0x8e407387cc8473 0x23dc0b1842f0bd6) (w 0x74009877f0f5e 0x11ac1fa41638032 0x13542a38181099e 0x3cc0a942398032))))))) (q (q (q (q (q (q (w 0x201c0b1881909ae 0xb342de83570472 0x743bf81b5033e 0x1ebc00988f70032) (w 0x8e62f5840a82c7 0xb34009801d01e5 0x1c6418786ee885b 0xf141e581cb131e)) (q (w 0xb640828249079a 0x11ec11c85c5111a 0x1a444888070bd6 0x34440a784d709aa) (w 0xacc4098791085a 0x67c3bf81e703d6 0x4c3d788f7036a 0x3852082c01d0032))) (q (q (w 0x3ccc082809b0552 0x58c4d887ed03d6 0x26e0da87af0ffa 0x6d2082c3450041) (w 0x206476486031e56 0x8a204dc09b1942 0x1b2436586750c72 0x8a622f83f482c7)) (q (w 0xc12187c0c902b1 0x26c3c2837302fe 0x6f400c8013003a 0x23da04dc1b50f5e) (w 0x5fe00987af1942 0x202c19386851855 0x1fc42868c7b12f6 0x2adc2468c80885b)))) (q (q (q (w 0x55c0a980c90042 0x10b440384d5035a 0x32843bf85bd02fe 0x6400987af036a) (w 0x31ac291417f803a 0x162c2c384410452 0x13540d686d90a8a 0x10b63d781b50032)) (q (w 0x17162538327146d 0x321434280c91856 0x201c2868c7b1016 0x129a216c7f1085a) (w 0x3242e24ae5946e 0x5fc216876e8b8b 0x26c650877f0b7a 0x5fe00c801d0026))) (q (q (w 0x1794401803f0ed1 0x1dbc3698deb1b96 0x64009801d1d1a 0x206434187cd1856) (w 0x1fc43d781b502fe 0x17a44c0409b8136 0x1b4c3f6838f0ed6 0x11c400c8013003a)) (q (w 0x5fe0da809b07be 0x1da40de81bb1e4d 0x5fc448823900d2 0x11c400c8013003a) (w 0x5fe0da809b07be 0x17ac2e4865d1789 0x5fc40e862907be 0x180479542398136))))) (q (q (q (q (w 0x10b647f87ed1016 0x202c3f682ab18a1 0x10b40de81bb0bd2 0x207431482391032) (w 0x26c0da83df02fe 0x1dfc47b84ce82ff 0x4c00e85270a6a 0x291c3f642398032)) (q (w 0x10b60bf88070f5e 0x13542a28c6b1e5d 0x260465088029303 0x5fc40381ad0db2) (w 0x10b444887af036a 0x11441fa801d0026 0x10b62de80190136 0x24424c0c5351221))) (q (q (w 0x26043bf84d50472 0xfd4216881d0c52 0x4c00e817f100e 0x11442de87af0032) (w 0x6ec386409b8136 0xf7425c417f8382 0x10b60bf8d3a8473 0x1aae33086ab05ad)) (q (w 0x2ada386c3571a51 0xbfa40ec51b146e 0x338c3e6498186e6 0x314626984c89857) (w 0x255e26a811512ad 0x1bc2640c55909a1 0x9ea694c0cf01be 0xea213dc66b0ab2)))) (q (q (q (w 0x2d1636583ad168a 0x25a347c4d90d1d 0x176a04bc54b0342 0x19cc35086a31c9a) (w 0x1b5467f86330bf2 0x34ee33c8cb08a97 0x37ae07680ef0efd 0x385608681170efd)) (q (w 0x393603b807d0efd 0x2f062c885751781 0x129216dca7d05b5 0x2f04495417782ee) (w 0x317662e830294fb 0x15ba746c6951839 0x2d22764c4750a22 0x1b744fa4b4987d6))) (q (q (w 0x2314162823c9e5f 0x1b4027813c918b 0x1b407d813c9e6b 0x3641a282dc9e6f) (w 0x3cee1598d629e73 0x3cf622984550965 0x34f26aac33f1aa9 0x14f46b84f3f8db6)) (q (w 0x3d0e26b89fc9e83 0x38ca7a2c2ab0435 0x1b545e54f478a8e 0x187c2ff865a9e93) (w 0x13c40b286b29e97 0x1d4c2b584950d32 0x20e2278c5151c82 0x20ec19388470462)))))) (q (q (q (q (q (w 0x28dc07a88110206 0x1fc425984b918ea 0xf8c6eb87950a2a 0xcfc40b883a8463) (w 0x93c04444b3864e 0x58425981710d6a 0x106442787150dfa 0x8c4294852f0aca)) (q (w 0x2ebc6eb87950dd6 0x212423884f10a2a 0x5840b94089907a 0x1064016802b0e2a) (w 0xae1e78e250b56 0x303c36b8cff108d 0x644293852d1076 0x145441e856f0ad2))) (q (q (w 0xac04441618d2a 0x5c2015c849107a 0x5ca044c175015a 0x2b5424b80b1135a) (w 0x131404485650316 0x1bf40158003000a 0x58423884f10832 0x197434c86190c36)) (q (w 0x213c5d786b30d6a 0x20f45b2897b1bae 0x1628a88451092 0x13cc23084411ce5) (w 0x226523881e8057 0x244a056c03f103d 0x151c42040b18cfa 0x46408787fa82c3)))) (q (q (q (w 0x8c6142823c82e7 0x35f2127c4d71abd 0x47c79043cf824e 0x39ca230cc37024a) (w 0x6da259c47f0906 0x207a262cd310cda 0x13ce36884f18b3a 0x21122d5c98d103d)) (q (w 0x211c40f86811c3e 0x207a37ec5ab1082 0x1bf46e948178c06 0x97411846fd902e) (w 0x8c618b865b0cb2 0x2fc240bc3e50811 0x29143d949ad8912 0x26a4247884109ae))) (q (q (w 0x1a4c79788450796 0x2b5628a86dd0c06 0x32c25f8c5270ad5 0x17a43e54b0f961e) (w 0x303e1c7803f108a 0x256c40f4d31903e 0xd8c1b283489ba7 0x389633686909c3f)) (q (w 0x14bc54b4e419962 0x1b745784a978a4e 0x358636e8d6095e3 0x9441c78e17108d) (w 0x213456a87d09c2f 0x1a046664ad5903e 0x1b7c26984f0999b 0x213456a88430dfa))))) (q (q (q (q (w 0x3fc4d6813889e3 0x20e43e889f10462 0x1c2c1558b05075a 0x2243d987f1103e) (w 0x17dc2788841034e 0x210c42686fd0dbe 0x35741fa423195aa 0x1b437544f198d6)) (q (w 0x3442046fd80de 0x20ea4d6c4d50e17 0x13f44f94ad5944e 0x2b5c78d89d29e43) (w 0x152c2e8884e93a7 0xac27e87f1103e 0xd4a2e8c51f1ce2 0x393c1d683171dba))) (q (q (w 0x20ec40f82ab075e 0x20e41b9817c9c9f 0x1c409b80f501fe 0x393c3d98ec7030e) (w 0x2d9425984f90fa2 0x15dc2bc84410056 0x147c24487950af6 0x4de2e8883b1082)) (q (w 0x1eca0bec0f511d1 0x35c43e8817d1226 0x1e5409b84b309ea 0xac28f85770912) (w 0x5f6543884e826f 0x1c45088e4f0f65 0x2d841ed840b080a 0x213c420897b0992)))) (q (q (q (w 0x13dc27a8cff001a 0x15ec24484b30f2a 0x13f423785790aee 0x61e09b84410056) (w 0x147a27ac6d719fd 0x4546b84187830e 0x1746509856e89ef 0x152489c55f0a3d)) (q (w 0x255c08a82291aa6 0xac2bb84b309f2 0x61c48988430af6 0xf941ef88de80ab) (w 0x129c256840b0926 0x1543d98ec700e2 0x1224259879509c6 0x11bc42489131086))) (q (q (w 0x61c423813709fa 0x61e47388da80ab 0x1c2a27cc35f1c3d 0x20ea02ac13700aa) (w 0x4de02a82311e52 0x210c04484fd12f1 0x61a2bdc055109a 0x8a20c3c46308be)) (q (w 0x39cc6ae8c6b09e6 0x213c2bd8841030e 0x210c2bc8577026e 0x15442684410056) (w 0x31ac60b8228826f 0x213409b802b1aba 0x17a4056418780aa 0x15442684c5108e)))))))) (q (q (q (q (q (q (q (w 0x34f442281871082 0x2102056c055109a 0x15442684d71a62 0x61c58b87b2830f) (w 0x20ec09b846f015a 0x213a056c0550462 0x8c441d80ad1e52 0x135c27b40ad80aa)) (q (w 0x157c0568520830f 0x5f2056c441026e 0x4dc27e846f0d9e 0x2b60568055109a) (w 0x30420becf21026d 0x61c3d944638882 0x20ec0be84f3832e 0x21042318e730462))) (q (q (w 0x213409b855f015a 0xae220802b00aa 0xcfc57289571d8d 0x15600688410a36) (w 0x1fea056c7f10015 0x24c0194137823e 0x2952019c2970346 0x17c45a4417d878a)) (q (w 0x118e31786be852f 0x1014206804b07d1 0x14c4238856889ef 0x1abc43f89108a43) (w 0x1a5c469897b0616 0x23612d808c8aef 0x18403b8d53029d 0xaac110425b833e)))) (q (q (q (w 0x15e612d80770bca 0x9641d7864f014d 0x210400281e1064e 0x88410c85ff0462) (w 0x3c6eb87950552 0x163e8825b00ee 0x53a0f0cb7902ad 0x3c00b811901e6)) (q (w 0x162c0158586802f 0x210c4d681e084b3 0x8c42bc8017000a 0x160cf8077001e) (w 0x5e06f898f0949 0x195432d86d70c81 0x132c2468c8283c3 0x484181425b825a))) (q (q (w 0x26e43ca4579858e 0x18be19f8dc28af7 0x68412c46418fa2 0x21fe30988388c9f) (w 0x20ec46dcc750fa1 0x244e2ff865491cf 0x15da092c125026d 0x15ac49081378316)) (q (w 0xbe415c8ee692f3 0x14ac667891905ea 0x15d435e497992f2 0x15ac0cb8136935b) (w 0xb1c56d83f4826f 0x24ec4a581f9058a 0x237249dcb4b06e6 0x91c10248dd9842))))) (q (q (q (q (w 0x36f442149b98736 0x2b6e509884294ab 0x2eda5a4c6d717ad 0x268c53e4b4b8486) (w 0x12f625e86cc9347 0xf5a53ec19f1b65 0x23f201ec03d0892 0x94c1884449822a)) (q (w 0x376c4d24253862e 0xc460e981f90bf6 0x29e406e80271251 0x17840a3830691fb) (w 0x26962fc81f911c6 0x1f6a53cca4d0275 0x21045bcc7bb01b2 0x2f5e03f8ee2976f))) (q (q (w 0x7f452d8285060d 0xafc18b82e49823 0x320c06088d09907 0x234205ec685017a) (w 0xc6418f89430172 0xafc2ca80bd0cfe 0x10417440bd8d0a 0x8f40ed85b304ba)) (q (w 0x1a1415f859503fa 0x3192060c0bd003a 0xba2060c0c1057e 0x1a140ed85b304ba) (w 0x8f408e8c1083fb 0x7405e80c103fa 0x2c9205ec2bf0b2a 0x30634281dd0082)))) (q (q (q (w 0xafc2ca82010e11 0x7f4731876883fb 0xafc2ca80c1017a 0x3063428cac817b) (w 0x10b20fec3ef1169 0x165405e80130376 0x20a205ec5f10d0a 0x28e45004201801a)) (q (w 0x2c7212ec68506d6 0x10ac40e431f8252 0x1c2619f8ae4885b 0x2a8442048b58a36) (w 0x280654e87ce9287 0x18c2385c70b1099 0x2622318c4910a0a 0x1af4134845d09ca))) (q (q (w 0x10ec5d383930d7e 0xce44bd86971336 0x2516162894484d3 0x1ad413384351255) (w 0x2ee45d6839b072a 0x1eb618587ac9823 0x9ac32f86af0d66 0x3fc4768e83096a)) (q (w 0xda418980b691db 0x1c940cb81350e8a 0x30bc1fe81b90ade 0x14bc6c88b8904d6) (w 0x3643c740b7892e 0x106c20f855c86d3 0x754020888287fb 0x107e2fc85950d0a)))))) (q (q (q (q (q (w 0x1ac4075843b130d 0x1acc272869712f6 0x2464469845d0d2e 0x19cc351895081d7) (w 0x397c2fc87ec892f 0x17ac72c455d901e 0x1adc2ae47458bda 0x20246bb88fe8abb)) (q (w 0x1bf423e840c9107 0x337425684930a1a 0x220c1f287f31b9a 0x106439e875b0ef6) (w 0x37fc2c88c4f0ea6 0x8223ec3cb15d6 0x4c00e875b916a 0x2ea43c8477b8032))) (q (q (w 0x6140c984fd0a8a 0x369c1ca8a3b100e 0x1fc434282e9064e 0x743bd80c901c2) (w 0x6ec00c8013037e 0x1d142ae847d1016 0x1dee35b87fd1026 0x1fc4342882705d1)) (q (w 0x6fc06480e10946 0x1d6c1e181c10376 0x202c00c8013003a 0x204c3a2855d08fa) (w 0xd5c3bd86b70ffa 0x6d43fc87451e62 0x6e417b41c18d6e 0x124c66e41b985ea)))) (q (q (q (w 0x1c6438e86e51a52 0x12b223ec06d00de 0x12743fd4017802e 0x12067a084808abb) (w 0x1c767218ba11ca5 0xcf41c982470d61 0x26f421a8dc48eb7 0x9cc488477b965a)) (q (w 0x3562405c8d30ffb 0xe4a409c1a109b2 0x3852413c35f067e 0x1b3c26248b58236) (w 0x61e2a88186898b 0x3aaa4a8c34d1b29 0x67c40a4987834a 0x24de08d8936902b))) (q (q (w 0x972596c60317ad 0x17b463f425d86e2 0x11b62ad846c86e3 0x2f3a3d6c6070f59) (w 0x1b846854ba98c12 0x111e2238e18979f 0x3a820bbc3cb02ed 0x1d0478b4bd7819a)) (q (w 0x319667b8f32985f 0x304263fc5e71e3d 0x346c4344c118e82 0x3b72641c8a310aa) (w 0x2172656c1d11dd6 0x182e306860b19aa 0x342f28eb3044d 0xe4430b8d6499ab))))) (q (q (q (q (w 0xce41e184a31dea 0x191417d8f449a17 0x34c62ca80c103aa 0xd5c07a8ea90cd1) (w 0x123c34b891912ea 0x174e30385d29a7b 0x6c00a83bd15ad 0x80a5d1cba3003e)) (q (w 0x356632a85dd04ee 0x357636a86a11d75 0x16d2283c6eb0a0d 0x293e0ea8d93149e) (w 0x293c19386170409 0x16fc4884a4f8c9a 0x35de1c28b4e8b7f 0x7061bd81c10709))) (q (q (w 0x17726cac54d0a95 0x9de33989e704ee 0x120c5d185ed17cd 0x18cc6ae825508fe) (w 0x8bc36a86b70bca 0xf5c01c8222845f 0x74432d84831747 0x269c15086211dba)) (q (w 0x1b542f2822f1946 0x1adc3a28380845f 0x1d145a7800d045e 0x8bc2a686d50d6e) (w 0x2be43344b4f801a 0x7545ab491d923a 0x1c062ca86850e02 0x384c1ed86271a79)))) (q (q (q (w 0x369448b4af99b42 0x2be4305841911be 0x23d4770874f0a66 0x198400685e5091e) (w 0x11467782b70cca 0x1794007870103f6 0x378c4314b57801a 0x12bc6f14be7895e)) (q (w 0x23d4299873e9a7b 0x368633485930e9e 0x33dc42e86971dc2 0x123c5f38b571a7a) (w 0x642de800d0bca 0x36825abc1fb0b32 0x123c34b8ee10c16 0x33dc2de800d0bca))) (q (q (w 0x3c38081fb0b32 0xbb4159800d0bca 0x8725f3cb4f16ae 0x70c3e482ab00ee) (w 0x3354494815f10ee 0x2d269ec00d0bca 0x1dc39181b901ea 0x3a406a87c90dd2)) (q (w 0x33dc5f38d3d01c2 0x2d3c2af8b570566 0x2d60fd80450b7a 0x1bd446f891b122d) (w 0x164c57c88390576 0x14cc39f891d0832 0x1a5c77088f50e9e 0x2d4424884f107a))))))) (q (q (q (q (q (q (w 0x179424781fb0e02 0x3c2de8b4f001a 0x3a4a05ac599008a 0x2ea438e85e104c6) (w 0x184c3ad86270c12 0x1a5c17685bd06be 0x149c299891d0572 0x1a5c47a874f1dc2)) (q (w 0x16f400685e5091e 0x2f3a2c9c82319ee 0x164c1c6881f1dfe 0x23d4299891d0566) (w 0x642de8b4f0bca 0x1d3c34b8ee10b32 0x3405a8cf7091e 0x1fcc4af87b08b27))) (q (q (w 0x246e41880c90832 0x246c282853305dd 0x1d3c34b8ee1008a 0x26d2177ccf7091e) (w 0xae438e8399030a 0x1d6c4be85270c12 0x208c1af89210c26 0x18402e81ff05de)) (q (w 0x2d3c2c981e300b2 0x123c3a786970b7a 0x237a0ffc0b505da 0x247415d82ef9062) (w 0x7fc48b84a70a0a 0x166402285bd19ee 0x2d43a786971dc2 0x2f440f41ff891e)))) (q (q (q (w 0xadc17745939042 0x129c1d98505123a 0x166402285bd122e 0x123c3a786971dc2) (w 0x2e9c20c42ef8b26 0x118c3348533059e 0x33bc6d287830ea2 0x1d3c0ff859305de)) (q (w 0x16f424786971dc2 0x20dc05a8599008a 0x2d9205acb4f016a 0x21b4274835704d2) (w 0x16f40b381231dda 0x1f7a0ffc8811c72 0x237c375891701ca 0xac40ff8b5f0576))) (q (q (w 0x22cc4408753123a 0x3b8402285bd0bda 0x23d4299874f0d2e 0x38e40fd85e5091e) (w 0x2d40068b4f16ba 0x26f46d7861c816b 0x3546d281310ef2 0x1492098c69701d2)) (q (w 0x26f435986e5049a 0x1a5c28d80e501a6 0x1a5c77087df01a7 0x17b44408b4f16ba) (w 0x2cc46f40e5801a 0xfe42828975123a 0x3b842478917094e 0x118a0ffc00d0bda))))) (q (q (q (q (w 0xaee3c184190a66 0x22cc44080e503fd 0x1a5c247874f0bda 0x2d3c2de800d16ba) (w 0x2d7c07a814281cb 0x3941f1817b12ea 0x342578e391d3a 0x1c0447540e5891e)) (q (w 0xb3e064814f00fa 0x68416789e30fa5 0x179425781b30f6a 0x3d42ca80b5001a) (w 0x1f3a167c0e512ea 0x1a5c1678593132e 0x6cc43142cf81ca 0xf8c0bd82cf106e))) (q (q (w 0x342f2848f095e 0x3942ca80b5169e 0x3f41f18974859f 0x6cc42e40fd859e) (w 0xecc0ff42cf9062 0x123c3a78697122e 0x33dc3f982ba83ff 0x179425782cf03fe)) (q (w 0x1d3c00685950b7a 0xaee34b8ee1091e 0x161c20c86e110e1 0x12940c287f309fa) (w 0x149c299813d0276 0x14e45dd83ff07f2 0xaec67b8a5901fe 0x123c34b874f1dc2)))) (q (q (q (w 0x39405a800d0bca 0x12bc09684df01fa 0x33c28342bb8d0e 0x3a3c1ee83f901be) (w 0x20dc0d9886314b2 0x12bc15d88c71126 0x2d3c00685e5091e 0x3f40728595016a)) (q (w 0xbbe67187e88577 0x101a1d9cd31109e 0xf7479e81b918aa 0x1bac3748e010e46) (w 0x342c07480d5094a 0x107c42782b319aa 0x231c2de85e5091e 0xecc43b800d106e))) (q (q (w 0x1f2441b81b310c6 0x165405a85e50abe 0x39415d8cf701fa 0xece00684af169e) (w 0x7fc06981310fa1 0x16f420f83e38c16 0x123c3a78cf70b32 0xffe17686971dc2)) (q (w 0x20c40ff80d30f9d 0x33dc2cc85bd07fe 0x20e21ffc6971dc2 0x4c42c981b3083e) (w 0x12bc1ff82cf03fe 0x16542cc85bd0bca 0x123c3a7800d19ee 0x20e21ffc6971dc2)))))) (q (q (q (q (q (w 0x4c42c981b31a62 0x179425782cf03fe 0x33dc2ca85990b7a 0x3b84247874f001a) (w 0xf8a167c3ff0d2e 0x16642de85e51a62 0x3b84247874f19ee 0xb3c17683ff0d2e)) (q (w 0x2d407280fd001a 0x2f3c40f42cf8766 0x1fb441881ff0262 0x3b841ff8e6d059e) (w 0x157c1d986970e9e 0x166405a85bd091e 0x39415d8cf701fa 0x396698841e816b))) (q (q (w 0x5ec0ff80d30fc1 0x1a5c77088850bda 0x2d477c848f1176 0x34e5a7800d0bd6) (w 0x293c7388ce30fc1 0x269c65180d31d12 0x2d3c77c848f0bca 0x2d605a800d0bd6)) (q (w 0xd0c102824b133d 0x3f6116894881a7 0xef41df8b3b0f09 0x5ee36e89c28263) (w 0x139435941ff8c06 0x3ec3f942bb8d32 0x1bf4167c13f027a 0xece2988c210832)))) (q (q (q (w 0x1b437a87f317b1 0x16a21f1c2cf00de 0x2d443442418482 0xc2c17a43ff90ea) (w 0x2504644430d861a 0x137e2a28d34883f 0x7740ea8e3d1ab1 0x17c40b68cb30b2a)) (q (w 0x17f469b45078d0a 0x14e62e08a588a4b 0x2bbc0ab805b1e8d 0x4544ab84d50342) (w 0x164e670832080b7 0x244211dc4590475 0x8f22d4c45708aa 0x170633d82c51d8a))) (q (q (w 0x11062c384410b15 0x1a3a2c5cf031b9d 0x252a347c1131212 0x171c48a470181ea) (w 0x1c8e36e8c3a8e3b 0x2c3a3a8c1f914d1 0x1b2245dc6cf0c66 0x1292475c6a10aa6)) (q (w 0x137247ac48f1bb2 0x11c5394909825a 0x245e36b8bca922b 0xe6a48dc3571acd) (w 0x19ac6164949830a 0x124424988de9297 0x2caa4afc4ad094e 0x265e26a810f093a))))) (q (q (q (q (w 0x2f324dacb3317b1 0x10ec4c749e38bce 0x293e1e584ad19ba 0x29a628285170eb1) (w 0x16441f28c491641 0x62c06d8f1c94e7 0x333c3878dfc95f3 0x199c24884930832)) (q (w 0x12f664784bc8e1f 0x1892587c8091089 0x202a227c25f089e 0x1f143c146258a5e) (w 0x1e044418bf88f8b 0x1a5c3094b218e7e 0x178442786271657 0x20ec25b83db1d3e))) (q (q (w 0x3fc0f186870462 0x16f451f44b79072 0x2c9e5938cc89667 0x3fc247853905f1) (w 0x12dc17c453986be 0xd7c07f848f0c06 0xfc41c8539108e 0x1ecc34382311076)) (q (w 0xfcc3d944b78112 0x1f2a044c8390112 0x12dc42780891666 0x1b6c257803f1c2e) (w 0x28e15380a28113 0x2102044c089103d 0x1492044c0890b56 0x19bc2c543f38d02)))) (q (q (q (w 0x14966948730896f 0x20ea29cc9910d5d 0x494265458b974a 0x13ce2a884f28b57) (w 0x109426283f518d5 0x1544320884e8aa3 0x1a1c118883b001e 0x2fc22a8c0891086)) (q (w 0x13cc0928d710a1a 0x210c34382311076 0x1eca279c5510112 0x13342b58197022a) (w 0xfd4348866f152e 0x1a1c118883b0836 0x22442186030a1a 0x33c76483b28aa3))) (q (q (w 0x65c4e889590272 0x348407a81150f66 0x143441e88490cde 0x20ec044884306be) (w 0x39cc34886870462 0x180c00784f30aa2 0x18d469d8a968767 0x1546044884307d6)) (q (w 0x210c286848d1351 0xf8c3d946358112 0x211431a84cb022a 0x18d641e88490832) (w 0x18d430f83d5197d 0x14c42a88015085e 0x13cc4ac856b0a4e 0x210c1af850d0c06))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c118883b0112 0x2244218a270766 0xece34382311076 0x277a1eac66f1879) (w 0x8a4340841b0c72 0xf542648c3d07ea 0x180c26286cf001e 0xece1d9884f0ab2)) (q (w 0x32621eac08914a9 0x19c433783cf024e 0x20e400786030d22 0x19bc2d583b38766) (w 0x386c3ca44c59686 0x6140cb81990f66 0x8c441d84c70ad6 0x22442183d50d0e))) (q (q (w 0x1332262c4c50a4e 0x2d0c33784c5024a 0x213a092c81f0766 0x20ec0c88a8f1ba6) (w 0x1f4428a86870462 0x22442181251082 0x353c11f8484824b 0xf7451f83e10226)) (q (w 0x14bc5618a651072 0x1a1c118883b0d2e 0x135c42080891086 0x1b3c60743b3824a) (w 0x21041d9884f103e 0x207a092c12509ae 0x213c69f8839111e 0x210c3f88841036e)))) (q (q (q (w 0x1a1c118883b0112 0xa8471687fa8767 0x49c0fc8cfd0af2 0x20ea1eec5f70fe2) (w 0x1a5c343823110fe 0x7f41ee881e898b 0x17dc6588627098a 0xecc42780891086)) (q (w 0x299c42743b3836e 0x224421840f0d9e 0xf7640f88410bee 0x213c60b8e871175) (w 0x21041ee88391a7e 0x20ec04488430f66 0xf762fb86870462 0x20ec04489d11085))) (q (q (w 0x13ce1ea86870462 0x65c41e83e31071 0x8c441d80891086 0x324c78645518d0e) (w 0x3b2420c8551024e 0x13cc29385310a56 0x210c0cb883d1092 0x1a1c118883b0112)) (q (w 0xd5442786790cf6 0x1ecc1d9866d07ba 0xd5c66243b3824a 0x1bf409e43dd91a6) (w 0x5c036881689e7 0x17a4609895d1092 0x1a1c118883b032e 0xf5450880891086))))) (q (q (q (q (w 0x211c42281250f66 0x36f42b545518766 0x210c29780891086 0x65c65d884f0112) (w 0x22442181250f66 0x154434382311076 0xa842238ba28b57 0x372467e81d11dba)) (q (w 0x285231ac601024e 0xd7c4ac87e51d92 0x20e44bd833d098a 0x20f43f8884f0c6a) (w 0x210c09287b3032e 0x1a1c118883b0112 0xf542a883b3108e 0x982044c5ab1082))) (q (q (w 0x3b74150803d03b2 0x3bc458f862103a2 0x1b3c2a887f10ab2 0x1a1c11885ab1082) (w 0x3b3a044c81f0112 0x4963bc84190c3a 0x1e04297869708c5 0x20f44248bdb0e7e)) (q (w 0x144428086970b7a 0x1aca118c52f0ad6 0xece34b89bd0f5a 0x8c64278a130461) (w 0x17e40fc88e3060d 0x189c25c80f5103e 0x234c488823b06ae 0x2d8410243d58a6a)))) (q (q (q (w 0x20ec76c873f0c32 0x1af411f884502ce 0x189c11e85c11c06 0x19ec16288e30e86) (w 0x20f442487f10ce2 0x7e42fc83d50d2e 0xd5c77681b2898b 0x12bc2ee86270d7a)) (q (w 0x16b20d9c1f90bf2 0x8c35781c9086e 0x4743fd871b0c32 0xc1c776872f1c0e) (w 0x21241ab835b06c2 0x8e34b8427107a 0x20ec3e88b611a8d 0x7e40d9858f0046))) (q (q (w 0x21142138485098a 0x1a5c2de883b07aa 0x8c2ca81b28047 0x207c0b384c50d2e) (w 0x8e42782311086 0x38242378a190b4d 0x1fc40938ac90542 0xf6c0fc85dd0b1e)) (q (w 0x2844044884d16ca 0x6ce2cc85f9128e 0x1fec09483ef1b3d 0x7e415585791c5a) (w 0x138426642318bf2 0x177c61886790a8e 0x224426837107b6 0x33746948ed887ab)))))) (q (q (q (q (q (w 0xfbe32e86630d7a 0xfbc5b28a111ae9 0xf54037806d08fa 0x189c0938ac9047e) (w 0x21243f885990366 0x17e40fc812d107a 0x22442682311076 0x8c633885c08367)) (q (w 0x189c48c835717da 0x21142ca8e130e86 0x1fc40fc85f90366 0x8e42780231082) (w 0x207a0d9c4a30aed 0x2bb43f540238046 0x17e470843d58a5e 0xc141ab86bd0c4e))) (q (q (w 0x1a5c1ea88410236 0x207c0fc80230f66 0x2b442143ef909e 0x2b601187b307de) (w 0x2b440f87f10285 0x8e01187b30226 0x20ea056c1f91216 0x86a0a1c29d13aa)) (q (w 0x1ecc3ca81430bf2 0x3d40fc807d00f6 0x2d9c011407b815a 0x15c03d8ea48287) (w 0x3a9203dc0ad0286 0x1ec0e78b6700ae 0x1b3203dc023015a 0x8f455e863f028e)))) (q (q (q (w 0x1c9c33b867b058a 0x8c3f8807b070a 0x35d2011c0ad03f2 0x3374037847d0cc6) (w 0x8c40f407b827e 0x2b601e82608047 0x50e3108edd03a2 0x15ea0a3c4710ad9)) (q (w 0x308a1f7c185033a 0x18e41fa8f0d0cfa 0x19d478644858ab2 0x121423683f50d9a) (w 0x6043ff8795011e 0xe1c089850d07de 0xfbe011884f0ab2 0x156436a84d50c9d))) (q (q (w 0x11b41f7884288db 0x1b8c66343ef909e 0x21145088f09080a 0x32b2236c0890d6e) (w 0x11b42ff8edd088e 0x1fc41be8a7b1c56 0x1adc4b183db108e 0xdf601181131b92)) (q (w 0x19c40f185c1161d 0xf6c1be83011b5a 0x8c423884d0fe2 0xdf60898dc90112) (w 0x3b142878a110949 0x19e41808a7b0fa2 0x3c34337867d091a 0x1c2c08987f106fa))))) (q (q (q (q (w 0xe3440f80891086 0xdf6044870b07de 0x6842598f290b09 0x44c1be84d51e82) (w 0xdf6044870b07de 0x151c1f7c8db1085 0x224385837d0a4e 0x8c044884d1ce2)) (q (w 0x2ee45fc89bc86fb 0x14345cc8bc51d92 0x39c2236c697032e 0x1216044884d0046) (w 0x38fc51186710b61 0x19a2251c5ff1dba 0x20f42c88c7f057a 0x2134011884705da))) (q (q (w 0x128c40f42bd8112 0x185c1e182bd108a 0x1a642488ecf172a 0x3c7419180df019e) (w 0x14347648455175a 0x1fc40cb8a6b162e 0xdf43d9883d1092 0xe1c093884d001a)) (q (w 0x224242870b109e 0x378476f84d0819f 0x1b545658d150cea 0xe1c2ac80cf1086) (w 0x1c2c0938023109e 0x35ea067c089090a 0x224242870b024e 0x1e547638dcc857b)))) (q (q (q (w 0x13163d989870947 0x17c0c081a50945 0xaf426884c507ea 0x49c1be87b30046) (w 0x224242870b0a8e 0x284476e881e80bf 0xaf603884090786 0x35d2251c6211225)) (q (w 0x1644606837108fa 0x20f425188451422 0xa9c40f8089109a 0x258c15e87950912) (w 0x1c2c42384d107b6 0xa9e42186b70112 0x37c0e4871b1c01 0x33744d484ed189e))) (q (q (w 0x3b144228a110b22 0x207c11f883d1092 0xa9c337848d0cf2 0x151c02f838314f6) (w 0x8c42387f11086 0x1c2c093837d0f66 0x17e0678089090a 0x25745ef8bc51345)) (q (w 0x65c5cc869708da 0x20f442483571d82 0x8c423805f090a 0x33e067837d0f66) (w 0x35ec2668d211e09 0x1c2c093802309c2 0x17c2af8089090a 0x15ba02fc0cf06fa))))))) (q (q (q (q (q (q (w 0x145419f80cf9822 0x15a421a86ae8393 0x19dc25e42a78a22 0x227c6bc84d1191a) (w 0xaf61ba811b1c62 0x68c3ca8dd70fa1 0x81a1bec05f1076 0x2cbc268805d1276)) (q (w 0xdcc0c08e31060a 0x138412d4207824e 0x8c04482070f66 0x49c02f883b0abe) (w 0xabc60283a4840f 0x15a4427847b0f2a 0xdcc10385270ab2 0x81e1be805f1076))) (q (q (w 0x21040118ca1108d 0x36f4044884d040e 0x17c0b3883a8047 0x8e0118843103e) (w 0x17e5fc870f1351 0xf140b3c1690959 0x25e2103c50d1d92 0x20e441e87531702)) (q (w 0x212409b852b0046 0x14ac41e8bf9176a 0x143442481370a62 0x25d40c88df6826f) (w 0xabe1ae86ee84b7 0x18c21bec23b1311 0xd941d9892b02ca 0x2444469856908ae)))) (q (q (q (w 0x15ac15389211c8a 0x26f4126883d1092 0x20e434b897f0a1a 0x10e40b341658046) (w 0xd941d98ccf1d92 0x93441e884906be 0x1a5c4bf850d137a 0x14c429580231072)) (q (w 0x4dc02f416582ca 0x1484257883d1092 0x1a5c35989bd049a 0x1f4202fc0231072) (w 0x1a5c359805f040e 0x59442189591086 0x17e4218dbd1086 0x4de02f8f19103d))) (q (q (w 0x262432a85011375 0x1a5c1b28de90c4e 0x11bc23a84711a96 0x20ec155883d1092) (w 0x21042f585e51a7e 0x210c011883900be 0x213409b8e71103e 0x36f454341378112)) (q (w 0x210c02f8841026e 0x4de36b896a80bf 0x207c02f8d0f109d 0x210c29688e702cb) (w 0x1ecc07f823882cf 0x8c41c852d02ce 0x2dc5fb41679086 0x4f448a8f150dea))))) (q (q (q (q (w 0x20f44248b7101fe 0x210c3d98cdf02ce 0x23b205bc0231072 0x2dc2b281970316) (w 0x20e442187b31092 0x210c3d985d10046 0x72205bc8431b7a 0x1f440c88c750a52)) (q (w 0x59e0b38843107a 0x20ea05bc165016d 0x72205bc0b702ce 0x343c41d41678322) (w 0x17c427881f07de 0x210c5098a6a840f 0x1eca103c2070f66 0x2be43e8423995b6))) (q (q (w 0x8e4764893108aa 0x210c42487b30a1a 0x15742684239840e 0x81c293846b0122) (w 0x8e405b884102e6 0x97e12f8b148123 0x213c7398a0f0935 0xe0e05b884100be)) (q (w 0xcfc1c0815b02e1 0xe0c0458c0b1076 0x1fc4048825f18c6 0x81c293805f109e) (w 0x2a4442187d10a1e 0x1fc15680a7010a 0x722042c239103e 0xcfc15d856f08aa)))) (q (q (q (w 0x21401d814e8117 0xab411c807f014e 0x21611c819d103e 0x143c103883d0115) (w 0x15ea045c8430fa2 0x210c3e8850f010a 0x210c3e8850f13e6 0x1f40e78afa810b)) (q (w 0x302c116808502e6 0x22c41d80050556 0x213c40f80230fe2 0x149c05b884100be) (w 0x8e2002c239040e 0x210c0028ad502ca 0x151426a8258800b 0x22442680b51082))) (q (q (w 0x140d080050daa 0x1a5c5b088e480bf 0x20ec3e8805f109e 0x135405a884080bf) (w 0x2160028089109a 0x1f4203dc18900f5 0x1447f83db00aa 0x2244268e711076)) (q (w 0x1fc458f4055908e 0x22e00285450daa 0x88c048c0590411 0xa842ff81d10436) (w 0x2dc02a8844816f 0x189c40f80230116 0x39c41e440558c76 0x20e442380050abe)))))) (q (q (q (q (q (w 0x22442680231082 0x17c3d980550117 0x22c3d940558d6e 0x2112045c6b700be) (w 0x39c42ff86171e12 0x38ac25986590cae 0x151436286a30d42 0x1fc436a80550116)) (q (w 0x207c044884d000a 0x306c2064055908e 0x185c32b846f0912 0x144228a111e12) (w 0x2f7c79b85248117 0x1a5c3ad81931b9a 0x37fc092415b86be 0x1d9c29b841102cb))) (q (q (w 0xa3c1968d1a82e3 0x56c0b8873b0e66 0x234c3ad862b0c52 0x20f442486971232) (w 0xd7c42380050abe 0x20e402f87b3095e 0x15442780231076 0x24643a48b9c82b7)) (q (w 0x8c41c884101fe 0x154427835f02b6 0x8c41d8839108e 0x213a02ac05f0f66) (w 0x207c02a858b1b2a 0x103202ac0050fe2 0x29cc2378a4f00de 0x185c59085cf03c2)))) (q (q (q (w 0x3c246ff8c4f0c4e 0x20f44248a110116 0x15437080231072 0x3124002884f1366) (w 0x39c442388450b22 0x8fc1168089109a 0x15143f88c0b054a 0x17e02a8005109e)) (q (w 0x15425986a11b0d 0x2e0c02f415b800a 0x1fc460582a50dc2 0x154002884f0a8a) (w 0x2844654801680bf 0x164462488ff07be 0x20e42e78849108a 0x2244268e710046))) (q (q (w 0x189c02f85ff108e 0x15143f8854b0056 0x22442680b51082 0x17e002881f109e) (w 0x302c02f84a30115 0x15142a588470556 0x22442680b51082 0x1b8440f884f0fe2)) (q (w 0xae015800500aa 0x151402a822f1815 0x22442680b51082 0x162202fc0050fe2) (w 0xac0ad808b834e 0x2d4420854500be 0x1402a86e1109e 0x22a015c089109a))))) (q (q (q (q (w 0x151c00280550dc2 0x12541be405f800a 0x244457e880b085e 0x149c2a084b50972) (w 0x210407f81a70b12 0x1b8441e884900be 0x8c41c800500aa 0x14dc0d9405f8056)) (q (w 0x2e043af88e90276 0xf141e687530e7a 0x157c41e8849016a 0x8c41c8071000a) (w 0x102c11d8089109a 0x1e542718071081a 0x17c23784890966 0xac0028055071a))) (q (q (w 0x15042418f4a8047 0x1b845b2881f0556 0x224426800500aa 0x27c43c740238046) (w 0x12243ca80710fa2 0x1b8401181a70b12 0x311a011c00500aa 0x22e4af805f81f6)) (q (w 0x1a5c359832715c5 0x15437087f1034e 0x8c27e802b000a 0x96405a81608047) (w 0x22442686e1010a 0x157c02a838d129a 0x1601187b3000a 0x1dfa011c46b141d)))) (q (q (q (w 0x327c47b8db301da 0x1eec3ce84db1922 0x15ac0c2818b031e 0x225c3ed850f0d0e) (w 0xb0c0768d2c8057 0xea464b83ac80ab 0x200c49e40858dba 0x249c0a683ac8113)) (q (w 0x2f0c5068281050a 0x53615586030d26 0xd341558ad91419 0x17fc693889882b7) (w 0x67c1d6828502b6 0xd343ed814d1142 0x200c044834b1472 0x31ec45040898556))) (q (q (w 0x22437088970dba 0x17fc72682228113 0x22444c8ae103aa 0x2fc00240898556) (w 0x53651c8004817f 0x120adc5ed1131 0x10dc50f41618c8a 0x145db888c82e3)) (q (w 0xc9c09688031472 0x14fc2a48c0282e7 0x146c06d8ae48367 0x16542f880c0839f) (w 0xae41b183148183 0x11745fc41e18d3e 0x2e6a103c8d30d7a 0x9f410442398aaa)))))))) (q (q (q (q (q (q (w 0x97e1bd83a684b3 0x18ac0f389af04e9 0x2e02136c36504da 0x9ac1a7427591fa) (w 0x9ae15988ef05ee 0x3a62142c54f1ae1 0x1244014843101f6 0x4e42b7813f0926)) (q (w 0x36c52b8a4514be 0x2d62014c18b0a1e 0x83c54042a59826 0xd3e2a28d76841f) (w 0x228a1bec0e113f5 0xf0c6b24383816a 0x2d43ed43b38c2e 0xfbe05a8c028793))) (q (q (w 0x15e02c80570609 0x1221ac23b1751 0x27ac2654437971e 0x81412582dc88af) (w 0x38dc6f7446b8686 0x234c554897a88db 0xe5e288839688fb 0x602242c5150fa5)) (q (w 0x338c3e9449580c6 0x215c54988208937 0x1419c8da68967 0x27142d983c303aa) (w 0x1a0436e864310a2 0x17cc2ca84b31962 0x1d42259c821199a 0xe3c32383e70462)))) (q (q (q (w 0x8c62ca85f31802 0x33343218a3d1389 0xce42ca85f31962 0xbf21c7c0bd000a) (w 0x143477a42fd8d52 0xe3e1c784b2896b 0x208c118c23113c1 0xe3c2f985951962)) (q (w 0x2ae21c7c4b31e5e 0xe3e1c7882b0d02 0x12cc1c782311c25 0x21ec26082fc8463) (w 0x7e417f83050cf6 0x103a17ec5fb0d22 0x28442a438f8da6 0x28aa259c85d09ae))) (q (q (w 0xcf439944bd9896 0x49c2408584898b 0x338c3e744818a8e 0x1eaa294c005099b) (w 0x16043de453f8a2a 0x15046fa824e8a83 0x3c9430845418672 0x3164354866d05fa)) (q (w 0x229440385f70a82 0x215c41581f90462 0x19b4338875085fb 0x21ac3918af10a83) (w 0x215c2fb882b05fa 0xc4430884e885fb 0x215c17e80051056 0x1ec4165882885fb))))) (q (q (q (q (w 0x134c12882cb905a 0x270c002894115e6 0x9462fb86db0462 0x2084523898d0255) (w 0x4ae007801104a2 0x8c455c86830979 0x94617e8855091e 0x19b469c811f0f09)) (q (w 0x17dc09582511a6e 0x47e17e894105fa 0x134c33686a91981 0x4ac08f8af31572) (w 0x3164165411f85fa 0x8c45798ea709a6 0x270c002811f083e 0x47e2fb82fd0db6))) (q (q (w 0x20844c6820b10a9 0x4b411888591896 0x1b6c4e182fd023e 0x2082095c2fd0bee) (w 0x47c09587b5148e 0x23d4259411f85fa 0x147a189fd10aa 0x2152095c50d1a46)) (q (w 0x5ec26b8005189a 0x4ac42886dd0b3a 0x17dc2de87b50422 0x20841188859023e) (w 0x5ec50180048257 0x4ac11888590bee 0x2d34359412b823e 0x214410886970a1a)))) (q (q (q (w 0x4ae2de811f0256 0x1a4a108cc750fa5 0x17dc095840f0a82 0x17dc4e1852884a3) (w 0x3894354425184a2 0x157c2fb8c5909ba 0xef2165c12b023e 0x21ec0fe86471c5a)) (q (w 0x94408f85f71962 0x38b217ec12b0af2 0x130473189470c8e 0x19ec3488d7d125e) (w 0xb2c2bc82fd0cda 0x4ac2fb88230592 0x4b412886dd0ff2 0x46c0618936881f))) (q (q (w 0x2bfc43480c3952a 0x8c4436840f0f6e 0x1b74095811f0bee 0x17dc061423184a2) (w 0x12061c12b023e 0x8c409582bf13fe 0x25dc095440f823e 0x103c0958ecb0186)) (q (w 0x200c1658828881f 0x8c4425897a8597 0x1d4220fc11f0a1a 0xc44348831f0782) (w 0x15e42fb8683057e 0xbf2259c12b03f2 0x3b340da83cf0cf6 0x47c0fc84b3000a)))))) (q (q (q (q (q (w 0x8c412886dd0256 0x3a0420782cb083e 0x8c620f811f0256 0x20da165cc750fbd) (w 0x4ac061811318b2 0x1b3c11885f71cbe 0xc4462e40c384a2 0x7e47668005057e)) (q (w 0x21dc06187c9106e 0x94436e86cf0462 0x2a7a061c11f0256 0x228c247850d01ca) (w 0x1b6c457411f8bf6 0x47e2fd89c3023e 0x4ae26c8ced0f91 0x14342478ccd153d))) (q (q (w 0x30c002812b115e 0x369c6858b5a8463 0x143419c8a7f0672 0x22bc11882519536) (w 0x30c08f80050256 0x1a4a08fc5fb1146 0x1672095c5fb04a2 0x16043e442318dbe)) (q (w 0x17ec69981df1172 0x22bc11888770672 0x4ac45786db0256 0x47c4fe811f000a) (w 0x17dc0bd411f8bf6 0x47e08f88368257 0x8c2062c0c50185 0x7d43a141df89a6)))) (q (q (q (w 0x9463418d5e8463 0x1408f84d3106e 0x93c41b42fd818a 0x3140028683023e) (w 0x1407c8836823f 0xaec0e440c5818a 0x31452188b88393 0x47c3e487e90a1e)) (q (w 0x16ca062c2fd115e 0x9940f7411f8c86 0x40c01686f083df 0xb5416b8bf513ae) (w 0x33dc4d882f71b22 0x2b0c06242d58566 0x144b987da85ef 0xd540628ac302f6))) (q (q (w 0x225a17ec5fb0186 0x12188c7bb1a5e 0x17ec697817b0636 0x2ac4d5431b891e) (w 0x17ec18d817b1e5e 0x2ae2fd82fd0622 0x1eea17ec6831571 0x1a5c63643119282)) (q (w 0xc6c2cd899e8637 0x1d54678431b8672 0x1a5c18d85ef0ee2 0x1edc0508d95018a) (w 0x16f434389410f86 0x30c17e8005036a 0xc460558311091e 0x1acc18dc33f0fb9))))) (q (q (q (w 0x3141e7c6971cba 0x2ac188886b06aa 0x103e1aa80c48623 0xbde061835505ed) (w 0xacc4a1441f8622 0x3492259c0c3000a 0x88c6f581d311ee 0x1fc59682ad03f6)) (q (w 0x1ffc3ce44bd8bf6 0x107c43484b3097a 0x2ae18880ab0a1a 0xb6420fc04f18c9) (w 0xacc1af8465137e 0x2ac17b87ba88cb 0x30743d540ab8622 0x134c3de840f0d2e))) (w 0x2ac2fd8f4304a2 0xd7c59b84c884a3 0x623 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1474612),(3,32040223829836485148057604),(5,1040455223410442393),(6,8121024599),(10,119860593524869),(11,32039928772019792627572742),(13,119860593524871),(15,119860593524883),(16,80273342496796),(17,15436669071),(20,3911146629077854822425),(21,8265105214856059666518),(25,7674764375102714142865),(30,1613965),(31,92915712581684),(32,9003056068993060470933),(38,7181353014),(42,1121499673456222355),(43,104465886683271),(45,1013428127484100761),(47,30238247649287),(51,59848580340445931772117127),(57,648554082684076057),(61,2109620683221883567335034415423508),(66,9187347847901191880864),(68,7896075757792915562582),(69,3911124117676787703828),(70,112162870763652),(72,1035927981531652233),(74,8191286718314249896081),(75,123708950913159),(77,10939588632),(79,3691421725),(80,92915846938711),(81,102266460979345),(84,15301697640),(85,1121523315170943000),(86,8707750515283405938852),(88,123709487997081),(90,15100485719),(91,8486533698288298074281),(94,127008962437301),(95,1148524018724503604),(96,127008962420909),(97,16711999542),(98,139654688727166),(99,968373436022988947),(103,240188176235980160128348815392),(105,69822679785517),(114,1044962122512375977),(117,38387305941911552959955004),(124,1121523316177674409),(126,12886450351),(130,657599221734023221),(133,100064081395765),(143,77682486997835764396212388),(146,123314344760838651036319788),(149,136904701386933),(152,534855082711522775972787028022),(155,1148524020603625632),(161,1031427680573431977),(163,53332622827552),(166,869298643609600052),(168,65287897906426778783719557),(173,1026938370905677910),(175,3763527634444456501268),(176,1031430430090666036),(177,633902377621617324592161013894),(178,123314344720306254389985324),(179,3579073717151499558941),(181,418870503634346005),(182,1099008066954502340),(184,8187912261),(185,64684652643871105590157337),(187,57181383393316),(189,136904768495797),(190,6510231629),(191,1099005867796832419),(195,136903896260761),(216,1148524020133863584),(217,9408852910117939150934),(218,12886237208),(219,140204444541154),(220,10847144912743133528070),(224,1148522920622260345),(226,2150185501824687082370019671310342),(228,240189082487568969585580572701),(229,1315106069726666756),(231,4026769433),(236,12886450356),(239,9187519003930767401129),(240,571990141984759834),(244,100617260679191),(246,1008905282778824725),(247,144296673280162957671179105701973771821095),(254,8560329705974398378119),(255,136902151151785),(256,117659019452520),(257,71939646596776408078729384),(258,8523710524),(259,21103969156960153774326526741991374892),(260,1035927981531652230),(261,6778707988),(262,572024227247915055),(263,53329870954521),(264,819708464804143158),(267,136347965653057),(275,8560320682272401825812),(276,126457864577158),(277,1769972931565568044),(279,1148541611648426089),(280,1044962122311000233),(281,53330676457501),(283,441403896880578610),(284,9408956492909435781240),(285,8523472967),(286,102266259734690),(288,3984965149814423953453),(295,9187577554024457904281),(296,9187518979738423533592),(297,105016045478050),(298,1153052362061512877),(299,1153045212618424485),(300,1035932929870848134),(301,16118654191859177828586880035285278724),(302,8449478085502700003490),(303,1153061705292939440),(308,4685932398172464201781),(309,17614360195764928077464281604348329988),(310,4685941425712012869679),(312,1153027620096778400),(314,119988322814696793961603095),(315,631425288912419899384035377314),(317,1148554810620567745),(321,571992890495352854),(322,1148538315999994006),(323,38387305919408949461983253),(325,123151745474613),(329,837766848812695697),(331,127008962699471),(333,106115154362521),(337,17046528094),(338,32040260898990305996644372),(339,67076719624269),(343,117571946960034927953240108),(346,32989308690452),(349,6376087612),(350,77077212323181371967471769),(356,1040437078246555702),(357,1026875697132191809),(359,15089733920108537126920),(360,391848905400557593),(362,262473816915472123455556984870),(365,414364154623983636),(367,126450683011092),(368,103366241058964),(373,8560320682279045922876),(375,17046683701),(376,140202833838225),(379,136904700600407),(381,1040433780048076967),(382,136904701649077),(388,2028404388097684947838993942331398),(390,33539064520726),(391,972865490711019541),(392,534855084482612858585164030007),(397,123151745294397),(399,1040449723704950919),(400,262472306053458114634320543810),(401,311992929939422362203222278210),(402,745532),(420,262462633392378466706752110620),(423,77380661308241984993198242),(424,2150170653798176453410861072367660),(426,17114800359),(435,140754200232117),(436,238706724847099912),(437,869299743725289634),(438,106115691282594),(439,1148524020670759074),(440,66527232049160),(444,69825297276990),(446,50581091942425),(448,140200551743650),(449,1144038014772559993),(450,1148522920622260386),(452,16643981405),(453,13691822217),(455,9408961008055008895145),(456,50581561843748),(459,314470321470447075263718572076),(462,6510231572),(472,80273342496835),(473,1044961014946766885),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(483,144297005587169337887797071298041693143044),(484,123709420412956),(487,123153825923137),(490,8523220012053610373207),(491,13691822212),(492,15302434948),(494,55314923860273309646831703),(497,1842008535169499161),(499,127555161366691),(500,12027736550504854511622),(502,8191327264457945718919),(503,8302016735549635264633),(504,126458200178887),(505,136904567431383),(506,126457663250566),(509,4685909891719199137812),(510,1144037465621446861),(511,1117016417008877632),(521,1098978926540275860),(522,118210252169394),(523,68010194893606654997430422),(524,15053020595190753755202),(526,923326993851793540),(527,212944427136669994365246169109),(528,14905446628856040955950),(529,932334193106534532),(531,67076987822125),(532,986377388634980484),(533,11275534357),(534,92369177772061),(537,10773348929249241931780),(538,38387490409355038364647468),(539,118210453495860),(544,9445746397715736666272),(545,1153052362061488304),(547,76775349870719781284741294),(548,972895729965277320),(551,15906668685),(555,8191327264454120013844),(557,38387158331941711203450884),(560,8523395679932774629508),(561,13503588686185123004494),(562,38386567905509370245709848),(565,69822545502228),(566,69825498636313),(574,7121235933955757949020),(576,557139516568461742687678242949),(578,100062068449334),(586,8191250689517230866567),(587,77078282310919730769502370),(589,12214255669),(591,1013428675696337044),(593,8781681617761436278953),(600,574474002032855403502871437362),(602,59380137992245),(603,9039940546092263465166),(605,139646433239133),(610,15089914069593136513070),(614,1376309),(623,9408852906269715611783),(628,1040432131384615062),(630,468430992873914404),(631,69822218338743175975985174),(632,77077507502626044578029774),(633,14647012049694654382098),(634,1148555359436914881),(635,98531291680774055686422596),(636,314468808837270880602240155676),(637,140203706269883),(639,7121294493398921978018),(641,572010485097168925),(643,8781713155606768435381),(645,15053020599040051101762),(649,53331481591837),(655,1835229),(656,69825498677327),(658,262463237744553761984097722374),(668,302090014493823442748239626284),(669,7121289985950399873177),(671,83569394032664),(677,9408879932815751585954),(696,69825498636320),(698,468430992672546863),(700,118209782268051),(702,55529364168724),(704,55529364168729),(710,77379554481079565961142425),(713,262472306053440095837630251028),(715,9150620954450769625110),(719,8264961035892215423001),(720,454917993693224980),(724,8523489359),(727,1116976830361927800),(730,1062977070777794724),(733,30225580658762184805892100),(735,4685945929314257789010),(738,12684795996),(743,495453140528062471),(745,105565196861547),(746,69826370871355),(747,824254400864469145),(753,69823804758733514997424190),(770,2150183034105337481418875389460524),(773,100067638599762),(775,100617462005910),(777,572024230267854903),(778,1744450652739608897723787269685252),(782,1639370194458083372),(786,69825498636335),(790,1837528578062385196),(791,69825498456093),(804,77380070940361938091606176),(805,9002857884217687482516),(806,1031427681043259561),(836,32038895686787773938122796),(839,9445854485754517315737),(850,486445941139406916),(851,1117018059967266898),(853,67626206666772),(860,136349643374613),(861,10847153946333620658230),(882,1751936540138848260),(883,869298094457880736),(884,1769950938648330244),(885,1787965337157812228),(886,1026874044911419417),(887,1751958533056086060),(888,1823994134176776196),(889,3318039),(890,1842008532686258180),(891,9371630587169709924376),(892,1026904284635504661),(893,37387422310425),(894,1787965337627672585),(895,1148555359436914863),(896,106115154460695),(897,657599221733728277),(898,3186967),(900,50581897191444),(902,860240859504222233),(903,21103644581454301405289671686556581912),(904,3219739),(906,3350811),(907,3318049),(909,3252517),(910,38387195225429858958237718),(911,3350821),(912,3186983),(914,3252519),(916,3350823),(917,14646976032994075500562),(918,270245117183557637),(919,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(922,3910970979345934680080),(926,14499618272979467206722),(927,14942340130748496445506),(928,876636),(929,1044962122311000230),(930,89618654371945),(931,122602056319005),(934,3318087),(935,69824827506767),(937,14610298737421724516418),(939,32947139744644019507281964),(940,262472305868950137102397882384),(941,67074571878445),(942,3318111),(944,463918595878346759),(945,1040437628137422984),(946,80273342496875),(948,92368775725188),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(957,69825968316486),(959,963850593599782998),(962,819735405523927094),(963,1035908187637710950),(964,684627416702812184),(968,657604719426961424),(973,1153027620231053345),(978,38387158331941710465277956),(988,1008886589873487968),(994,13540410107939457957927),(1004,3579082729298489434137),(1015,1148554808607260825),(1017,1842008533156143110),(1019,7969754636150751002757),(1022,69825297113135),(1023,53332488495121),(1024,490943490231140372),(1026,1148541614803321039),(1028,544992186539229222),(1029,8523595823),(1030,544996034964398118),(1032,544992186538844167),(1033,1121520014555553928),(1034,869287647083921543),(1037,53332622712857),(1038,4026769428),(1043,571992890495336477),(1049,1143998428126150782),(1055,2150098844208105591415719610859524),(1061,11274821693),(1065,1117012568181407864),(1071,1035927981732978822),(1075,136347495620628),(1081,7248289851),(1089,906210194384796718875747663942),(1091,9445804950009323200717),(1092,628940642424331268322118254734),(1093,1148555906575147156),(1094,32989040254996),(1096,1116972980930379896),(1098,544994935452770340),(1103,1148524020133937302),(1109,74961665921310322167300232),(1114,824242854582845526),(1117,9408961001457939103841),(1118,122406174350330066272141318),(1122,7121267466852751392918),(1124,6778789948),(1126,56631157776466),(1127,5192925803409968284175089259659440),(1128,104465887043734),(1129,8523595838),(1130,6308945942),(1131,7248511044),(1132,32989040255001),(1134,980486898419940576772554489885),(1135,3911115110478472429574),(1136,131401304367238),(1137,1071984270166614182),(1138,8187772957),(1141,140754602909886),(1143,34088551882774),(1144,6174728212),(1145,1148536666665402521),(1147,84122774044758),(1148,1639370194458026028),(1149,1013428673683046536),(1150,247727118711201797),(1151,495453140528439366),(1152,67102983902946036691419280),(1153,6308945990),(1154,9445881510652762488994),(1155,7969682573058013659200),(1156,123159866687513),(1158,136347495735383),(1159,140200014921878),(1160,8523726942),(1163,9408884439712974512304),(1164,8523726910),(1165,860240859504279581),(1166,2474706541639984282934696663859250),(1167,572024229194113079),(1168,69825297129527),(1169,136905574064297),(1170,136904768757976),(1172,30240126828564),(1173,262470492037476332793191841836),(1174,88520954478620),(1175,968374537145360519),(1176,6510215200),(1177,100617260548159),(1178,1153061705292841113),(1180,855784545856987271),(1182,9445602263832808669337),(1183,468429890140667909),(1184,136904701649049),(1186,860288146155643045),(1187,8781695141206178586793),(1188,88515048603696),(1189,138000857333908),(1191,1044941227764777096),(1192,9002880402216092803241),(1193,571992890495336480),(1194,9408852891972372971662),(1195,123709488152729),(1196,69825498669118),(1197,140204444418217),(1198,827469),(1199,477432143270805510),(1200,4563820564),(1202,8781695137908314874032),(1203,77379554463056370620170372),(1204,8560158544446727987336),(1206,3578938583871427608588),(1207,21103746043025966528323443807335579714),(1208,9150346253019401756792),(1209,69825498357789),(1210,5839044630),(1213,8523579452),(1214,571992890495352870),(1215,8188076092),(1216,106115154460838),(1217,9003029041897000100018),(1218,1035946675980648595),(1220,274854729019115366590001463342),(1221,8523702364),(1223,3911083585281550499844),(1224,32039965665502441817620524),(1225,67626274054214),(1226,105011884277870),(1227,1148541614467260563),(1228,1148524019999588505),(1229,67077457584181),(1230,91812912316438),(1231,32989040255012),(1232,1044961020249284777),(1234,8781690633207967834281),(1235,126459139006569),(1236,6778749010),(1238,38387896273771601955930159),(1239,468430989786751023),(1240,34088551882790),(1241,1148545463630962895),(1242,1002751381126467643290396286982),(1243,9999974468),(1244,571992890830856224),(1245,15905800284),(1246,8523710556),(1247,571992890495377446),(1248,53331817308189),(1249,140754200363189),(1251,90713266470932),(1252,88520953921552),(1253,10200981525),(1254,125357211033664),(1255,105007051874342),(1257,1148544913942167758),(1258,35735805804561),(1259,14905446628856175190060),(1260,9445602264932790042685),(1261,77380034150470326601253037),(1262,35737349365785),(1264,136904567357609),(1265,544994935452770372),(1266,9445854489604888641688),(1267,1148555905367113890),(1268,4685909891719534927897),(1270,6778748948),(1271,1153027620096827559),(1274,17181909221),(1275,73753035317191151377662044),(1276,35737819324441),(1278,136904768684213),(1279,69825498456117),(1280,11274723378),(1282,30240126828569),(1283,7248510996),(1284,7248551956),(1285,59380137893913),(1286,9445804950009255690412),(1290,314470321470415540720478142508),(1291,5838905373),(1293,1098981675453816996),(1294,125356539945014),(1296,7248535643),(1297,9408663734191759048854),(1298,572024229395554366),(1300,53330877587476),(1302,1026926274331279380),(1303,59377990410260),(1304,50581897388057),(1305,864790095776677913),(1306,486445941139210300),(1307,6174695484),(1309,6174572604),(1312,11275083869),(1313,55531511455769),(1314,53330877587481),(1315,136904298537113),(1316,29140413874201),(1317,105559626096665),(1318,92368640614409),(1319,32947139749148716095815684),(1320,69825297104947),(1321,1040435979809628329),(1324,391858252256043033),(1325,8781695141208258961583),(1326,58337681351875366213795860),(1328,50583373783065),(1329,53332152852505),(1330,69825498636358),(1332,32040076413529126165037072),(1333,6510329888),(1334,1153061707238965410),(1335,125352849211457),(1336,30240126844950),(1338,1148555359906676919),(1339,144296838723706290810587421937615168020501),(1340,756683903913345044),(1341,105015642783906),(1342,74961665921328464109158548),(1343,50581561843732),(1344,29140413816857),(1345,30240126771225),(1346,1143983578276077593),(1348,55313890563358362293239828),(1349,1026926274331426880),(1350,1144031964371361887),(1351,572010485164728352),(1354,1121530463204860057),(1356,752170961121763381),(1358,3557179421),(1359,1144039658134143058),(1360,117653515968562),(1361,999887088206897294),(1362,6778232852),(1363,6778232857),(1364,869291495843684413),(1365,50582098714653),(1366,125359358738457),(1367,8264902537481343279200),(1368,100065759117333),(1369,5838708761),(1370,1153058410180911319),(1371,5503164436),(1373,77378373736312819101745312),(1375,972895730301067411),(1376,57181382934548),(1377,69825498636343),(1378,680061137596874760),(1379,8302003222551192674454),(1380,70126220757663846895992982),(1381,1153061709118447806),(1382,1026926273660190740),(1383,2213847997219260760069),(1384,8523317277),(1385,109413689344135),(1387,140203236565190),(1390,972869339471618183),(1391,73752444805181622010978437),(1392,1031423831812808851),(1393,1153027620096721056),(1394,6174507028),(1395,9445746394417134690464),(1396,79171347292193),(1397,6980149325),(1399,972865490711134341),(1400,136904701575361),(1402,1153027619224346784),(1403,8301904128514842706080),(1408,292763115857379348),(1409,5172633490890096238072543470485671),(1410,1153027619761291424),(1411,83568722616344),(1412,136349442048082),(1413,108305922301972),(1414,663629),(1416,124807187701924),(1417,124806717800596),(1419,53331683188761),(1420,127008962560166),(1421,1153027619627049120),(1422,1040432131183132807),(1425,7248248861),(1426,1031423832416747653),(1427,8818579599613347905704),(1428,100617462079638),(1429,69826370871351),(1432,572010484828921881),(1434,56631627538470),(1435,122604070223934),(1436,1148544911525945506),(1438,9445746381770133438626),(1439,6912925718),(1440,10201768071),(1442,633902378396380563593334374560),(1443,5503361053),(1444,1148544913472233662),(1445,17613609744134922034277388468646780950),(1448,126450682830909),(1449,140200014921881),(1450,140200014946457),(1453,139653278580805),(1454,1144039658134380649),(1455,1026920778719633462),(1457,968379483134885942),(1460,262474118187664802384907116550),(1461,123151745474580),(1462,10201309208),(1463,1148544913740587177),(1465,9445881501854723227808),(1466,131400163344446),(1467,1098981675319574661),(1468,963853888912793621),(1469,6936790980428728860740),(1470,37387422310420),(1471,118210252169397),(1472,14647012062339038109700),(1474,1270064574820999191),(1475,50583038042137),(1476,47832917008403),(1477,34088551653395),(1478,118210453495986),(1480,9150553440594842026038),(1481,17614218290707897049534109230584750124),(1482,6510305348),(1483,454892702778163205),(1484,69825498669088),(1486,391851654649405465),(1487,981897982156210240),(1488,69822679752751),(1491,876604),(1492,4095636594410358423596),(1493,53881573171255),(1494,6174548027),(1495,6174498845),(1496,69827176046639),(1497,119860593524904),(1498,55531511422981),(1500,50581897322528),(1501,51682885427225),(1502,1004420927289540672),(1503,468430992672219143),(1504,3837386693622905561120),(1507,3837386691975785865248),(1508,3837377684772437008389),(1511,1013416031178473632),(1512,9445881489759759950000),(1513,6235688629024300695568),(1514,69825297129531),(1515,29139474259987),(1517,572024229395554336),(1518,125354526933013),(1519,69823350923296),(1520,4021845122763840700453),(1521,108312969494662),(1522,3837377682025805750308),(1524,6678482547141717557264),(1525,1148555359436914878),(1526,968378385771675814),(1527,1148548761762906235),(1528,122602056810528),(1529,6510272580),(1532,269902968788186869195566759980),(1533,269902968788186869195566759997),(1534,8523265057398753345686),(1535,571992890025566240),(1536,1044962122311065775),(1537,981902380337037398),(1538,12684615772),(1539,1148548762098712766),(1540,745540),(1542,468429891281559557),(1545,53332488609824),(1546,108308875231240),(1548,77380661366798129219485894),(1551,122408425186410819356295234),(1552,119688342092277903713206338),(1553,140202162446514),(1554,53331481591825),(1555,106115355779234),(1556,14647106643980540108804),(1557,1335349),(1559,1783476034336047136),(1560,70126220933327874010955926),(1561,12684329028),(1562,13691822215),(1563,69823657410009289765077124),(1564,140202162446517),(1566,1148554810553598168),(1567,468427692862636064),(1568,12214575158),(1569,131407076188294),(1570,69521536635570073923379337),(1572,57181383442509),(1575,468430992672677956),(1576,9187491980683735875782),(1577,463906499438460975),(1579,4685909879624235933725),(1581,1153058410180829337),(1583,33539064520742),(1584,7674638256168252850309),(1585,9408902454111483855017),(1587,2150098843603716468584700197396484),(1588,6778748988),(1591,53332622417945),(1592,88859885128368867582066694),(1593,53332622385169),(1594,53332622712861),(1595,1376349),(1596,1148554810553540824),(1597,99513923313761),(1598,7969961814378463568020),(1599,36573806527539157284364295),(1600,1148536116573946006),(1601,76774685616783690067050544),(1602,99516742271076),(1603,319785263914213397),(1605,130299040931908),(1606,8191327264458147291289),(1608,7969808679346279424133),(1610,7969961814377993674887),(1612,8486475169637499846790),(1613,8486475169633473290374),(1614,6198795139783477764230),(1616,8121016407),(1617,126455112474729),(1618,972865490711117959),(1619,139646433116213),(1621,6752080354657738432599),(1623,720660063085305865),(1625,1099008066954502308),(1626,99513923313756),(1627,69825901371479),(1628,1144006671241846871),(1629,17114800357),(1630,6912983127),(1633,69825162911773),(1636,8486358058452854882472),(1637,1121527164602982497),(1639,2576128490155799620174094440783916),(1640,10810269458237556883522),(1641,2150158270771006118238528899162116),(1643,57181383442468),(1644,6913040420),(1645,9408965514402811355326),(1646,6778667028),(1648,6376087572),(1649,434205),(1650,12818833518),(1651,77378373745324965554774164),(1652,8523358237),(1653,794691),(1654,47832447229977),(1655,548917),(1656,549493036112338997),(1657,67074706038837),(1658,8121000023),(1659,67),(1660,1153061707239112879),(1661,69825095983126),(1663,1153061709118496990),(1664,1035933475532513344),(1665,292763116192899092),(1666,35737685082141),(1667,35737819324445),(1668,1008859097451470873),(1669,8560320612453413462037),(1670,1031423831812767891),(1671,140200685936793),(1672,972883632652992660),(1673,1153061708313141438),(1675,30240126771220),(1676,35737819324436),(1678,17593863929873),(1679,77379554359466430687420578),(1681,55531847295029),(1682,761192459732680849),(1683,99513923313693),(1684,1823994134646661126),(1685,9445804950007712161961),(1688,8560329707622189408425),(1691,1121530463204942039),(1695,572010484829003831),(1696,6644531220),(1697,114905475432540),(1698,1130525566757953671),(1699,292768064666312729),(1700,35738288889881),(1702,6494042136800291659911),(1704,77380661308244735987212496),(1705,12080816263),(1706,35737349365777),(1707,1035951066040688662),(1708,589330793883527979947219402920),(1709,1153061706366836926),(1710,140203236532443),(1712,136903694753961),(1713,35737685082148),(1715,436884902144081949),(1716,9445881511201579065520),(1717,69521425955105635693084806),(1718,140202699489448),(1719,83016819294246),(1721,100616455241875),(1722,88255422209552704338296836),(1727,2576128490155799620174094575067180),(1728,12684615777),(1729,1031424932129742981),(1730,139646433157173),(1732,1031424932129833108),(1733,1144014372185055295),(1734,15717068780756244143063044),(1735,1819482839713095684),(1736,47832447107091),(1737,1031424932129874068),(1739,8187953229),(1740,92365487063105),(1741,1148545463832068262),(1742,20272877106370138091793196425368715270),(1745,9445881507353758015650),(1746,1842008535035191302),(1747,6510116924),(1748,32040297805993102333558828),(1749,30830043577577798159613956),(1750,104465886920857),(1751,67076383744045),(1752,9002826357370961207429),(1753,74961665921310322167300244),(1754,9445881521098123239623),(1755,8302034750497363517593),(1756,50581092057133),(1757,391858251249369095),(1759,7969961813278951940243),(1760,128104446902359),(1763,8707908163812231250052),(1765,1153058408234393753),(1766,35735805788177),(1767,1103503968993730758),(1768,136904298635417),(1770,140204444647656),(1771,6509797393),(1774,140204444647593),(1775,1148554810553598177),(1778,6174449683),(1779,1130525566757953686),(1780,69826371133527),(1781,7896021699202881994838),(1782,8264830478786988376160),(1783,6510272532),(1784,10000015447),(1785,1008890439305035872),(1787,215421516141055859897210675204),(1788,1116976278525190177),(1789,67076383842349),(1790,84023517582450822507331602),(1791,827483),(1794,756683904383131668),(1795,2576128491667288936085707345477676),(1796,544991085618315332),(1797,999917878962077875),(1798,1747451633954234372),(1799,83569393803297),(1800,8781695141205171814550),(1806,32038674285319895036256262),(1808,1008926177124515936),(1809,7248511027),(1811,604171565363247490315808981016),(1812,999917878961954963),(1813,102266461036706),(1814,1044931881915957381),(1815,67103352950413652806238343),(1817,549710667369995814319500083332),(1818,247607957346947703477347958790),(1820,125355600846953),(1821,8560329705974398263431),(1822,14027366532),(1824,9187550532977523621985),(1826,69825297080375),(1827,140203236565158),(1828,4026966045),(1829,1144039658134380631),(1830,7895967656007152246870),(1832,391847256133115929),(1834,12885663808),(1835,9445881521098123124919),(1837,9371981942711529709673),(1839,127558852305022),(1840,1071984270166999175),(1842,968361891083747464),(1843,14647012043646870560774),(1844,1835101),(1845,1035951067718557792),(1847,968374537145335961),(1850,106115154485401),(1851,972865490711109768),(1852,1026926276277772352),(1853,2576168108166508387948204992708652),(1854,29138736037896),(1855,14905446626656480772140),(1857,423386197419933721),(1858,3210048751038498021398),(1860,1035927977974374454),(1861,8486529178192438960152),(1862,137995219378205),(1864,7969961814378463568008),(1866,1026943868463816800),(1867,88514981232656),(1869,1026904286045216792),(1873,391858251249393671),(1875,12282257558),(1878,1315079681447600149),(1879,106113677393948),(1880,7248601189),(1882,14905446628856040898589),(1883,32040297616812779986280454),(1884,9408884439711967797410),(1886,968378385771577497),(1887,139648178307093),(1888,436884902143983641),(1889,100616455266367),(1890,1099004218327802025),(1892,6510190624),(1893,100617260679321),(1894,53330676457497),(1895,884827),(1896,819690869933482009),(1897,1148555360644898999),(1898,391843406298685448),(1899,10134282327),(1900,14905541226988472623148),(1901,292768064666312721),(1903,126457663250599),(1904,8187994189),(1906,122106193731488467680346156),(1908,92365486825505),(1911,126451958226972),(1912,140754602934447),(1913,125352446599196),(1914,59379802447925),(1915,1013398437112578076),(1916,1144040757646008425),(1917,1035911485299957784),(1918,69518842983032871031676961),(1919,123706333732928),(1920,9445746397716005126289),(1923,7342659925882862485639),(1925,1026913080191459353),(1926,999917328870719671),(1927,123708011511969),(1928,32989040255005),(1929,9408884439714182652111),(1934,32039928772019790211653652),(1937,963875881494577216),(1939,869287647956467848),(1941,127556302217379),(1942,262473817247648639066344882242),(1943,16711983297),(1946,21442624430087),(1947,30238717452295),(1948,29139474292761),(1949,35737819324452),(1951,136904567431384),(1953,1121523864993964185),(1956,9408884439714115485872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721147 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141598a9d0f55 0xbca207c0c304a2 0x107e15982f5083e 0x3120c1c5270305) (w 0x12ce127866d036e 0x93c3368a990bb9 0x12f606184b30bf6 0xef40878b37186d)) (q (w 0x191c18885d91c5a 0x12cc1af84bd0c4e 0x1a4c336866f1c76 0x1420784d7049e) (w 0x2ac2fd80c304a2 0x24c2128c38d036a 0x6140d1878b08f6 0x103e1938da68623))) (q (q (w 0x1efc1e58311075e 0x1ef436e82ab1e5e 0x94405587b703be 0x2ec47081788623) (w 0x2bbc0a9807f0eda 0x454313899502ae 0x132c2938a6b030a 0xd540628697022a)) (q (w 0x19b471d866f15e2 0xc4426b8e41049e 0x5e612885fb0156 0x9440da800b10d5) (w 0x2bc4055831102f2 0x2ae055831109ae 0x2ac3d841799056 0x93c4a08178849f)))) (q (q (q (w 0x93e055882282f3 0x20a2128c4d715e1 0x94612883118156 0x93c12882f702f1) (w 0x312127c0ab0f62 0x30c1ab835f1176 0x9462fb824f02f2 0xc42259ca4112f5)) (q (w 0x2dea17bc17905ee 0x1ec2188c50d081e 0x17dc17b80ab1e86 0x5e46b387ce85ef) (w 0x94417b80050672 0x208a055c0ab049e 0xcfc3ed41799096 0x1a42128c869049f))) (q (q (w 0xbde00286830bee 0x137417ec2fd0009 0x12f617b80ab025a 0x12f426980f91055) (w 0x2ab207cc2f7000a 0x3e417b80ab09a6 0xbdc48480aa81f3 0x21a207cc2fd01f2)) (q (w 0x1f7217bc86b09a6 0x4ac00242fd9a8e 0x75408f8cca8257 0x270c07c86830b2a) (w 0x31208fc5fb000a 0x332c0db86271656 0x3c2c41180c30b2a 0x1f3c28780ab0256))))) (q (q (q (q (w 0x98c39841b781f2 0xcf42b58c1f0c96 0x25ec4ae8327065a 0x32406d87d50fc6) (w 0x12f65258cf713da 0x14a6436862f0fbd 0x12f6294850d0979 0x14a63ed862f10d1)) (q (w 0x47c1aa84bd0189 0x3e4055812b0d06 0xa9207cc1b7000a 0x30a08fc18b0a1e) (w 0x4ae05580f91506 0x27da0dbc3c5199d 0x3160628697138e 0x3e40558ecd0fa9))) (q (q (w 0x1bb407c42a58256 0x14c44af43558156 0x4fc0388e96897b 0x1f3a2a0c38d030a) (w 0x3141aa8681071e 0x30c15980e10a1a 0x165434080ab01f2 0x4ac15283550be6)) (q (w 0x1f3c0ef87dc818b 0x30c4fc87d483bf 0x77e0ef80f90156 0x77a152c1e31b35) (w 0x1f6a062c12b018a 0x30a062c0c50256 0x2ac06280f919da 0x30e1a287dc8157)))) (q (q (q (w 0x19ac6e78db5096d 0xf0c11340c58a8a 0x106c291858281f3 0x624039412b884a) (w 0x77e1ac82ae80e7 0x12113c3670009 0x13641b387cf168e 0x19dc59342af891e)) (q (w 0xe1c2a68ed30d96 0x2eca1aac0ab0da2 0x28c63043678a7a 0x1ec462d88288147) (w 0x1b741e58a4317e6 0x1a0c797882d0a2a 0x1f3c4158ce3000a 0x208220dcf0f071f))) (q (q (w 0x2b8c193868f111a 0x143e780e70dba 0x1fb41c7841b179e 0x151c57384b68aa3) (w 0x29822aec0ab156a 0x157441485778a36 0x1f3c00285510f62 0x1b743f6841b179e)) (q (w 0x15dc002441b871e 0x1ec43f68bcf0f9e 0x106c269882909b2 0xe341c78eff071e) (w 0x106e2478b86871f 0x1bac71a86190ea5 0x1a6406880e31b76 0x1acc44686b50cbe)))))) (q (q (q (q (q (w 0x154615983451b72 0x154435984531325 0x26643d84453868a 0x20946718029000a) (w 0x34422aec7ed1062 0x157441b4577822a 0x195c34a89ba8abb 0x15743e7457b8d8a)) (q (w 0x1ec421581388abb 0x83c00288d101ea 0xdd43a382bd0f62 0x156415e45858f9e) (w 0x1f3c2c2818b0f62 0x338c00242bd9042 0x2ddc00245859cea 0x20842c287b08b17))) (q (q (w 0x1f3c15e88291566 0x4ea15ec8370aba 0x14922aec06f01ba 0x2dca292c1e703d6) (w 0x1fb436c838d1dfe 0xe3c41a80b51052 0xaf641b82bd1056 0x199433185a11491)) (q (w 0x2fec4de458581c2 0x1a5c286877b12fe 0x3b622c7c5310a56 0x2ac41a459b9372) (w 0x5e4568459d905e 0x43c64e45a18f9e 0x6a40a98159194a 0x31415788288b57)))) (q (q (q (w 0x16b626c80ab18f2 0x1a0c51987ef0f61 0x1706286838f0cde 0x1a2c2fe88c91059) (w 0x3b3419c87b109ae 0x35d22e8c38f1046 0x304c6ff8bb519a2 0x20941e585e90b22)) (q (w 0x1434055882f1062 0x146e587b1032e 0x1b3c21785c10ba2 0x29b22e0c38f1046) (w 0x32ec41645d18ab2 0xce425945c18b82 0x170441b838f1046 0x17941e583108967))) (q (q (w 0x17f44168f430bb3 0xcb473d45ef9e86 0x143434b897b067a 0xd5c5bf8d8a8be7) (w 0x14342b5852b0be6 0x142f787b1032e 0x20942e088370966 0xe3c41180ab105e)) (q (w 0x1b3c364442f885e 0x5e4445839506ae 0x51a259c38f1046 0x3ba441145c18a5a) (w 0x12cc00245ef871e 0x299441b8527099a 0x2ac41783e10ad6 0x10bc41485ef0a1a))))) (q (q (q (q (w 0x3246f788288967 0x17ee19c8a7e8bef 0x10be21785f70965 0xfb2259c38f0b41) (w 0x20dc1428bb30aaa 0x3b43b481190966 0x14342fd800501de 0x208c6f8882909ae)) (q (w 0xa16064842f071e 0x58a259c8d10009 0x359c41b83570d9e 0x1f3c0bc8b410b42) (w 0xe3c41180f50156 0x65c5f882850bee 0x1ec41c788230a1a 0x65c0648139050a))) (q (q (w 0xa143d8838f1046 0x5460ce815082c7 0x1da40a887ff0f25 0x2ecc4c2855707da) (w 0x208c0558187022a 0x10bc0b1850d071e 0x49c209415189ae 0x25642f941878d06)) (q (w 0x20bc41288371b16 0xa161c788230156 0x32ec34685d91059 0x1a0c0c382850d9e) (w 0xe3c0a887b11466 0x58c2f78ec90a1a 0x10942a784f082a3 0x61e547883682c7)))) (q (q (q (w 0x20da142c2c30009 0x35b465c42c392f6 0x20a421780ab105e 0x3a3436243ed82a2) (w 0x15ac54686390d9e 0x1b22212c38f1046 0x208c35086cf1236 0x10945d98187071e)) (q (w 0x17bc0bc87cf1052 0x10bc0a883ed1482 0x3645804187871e 0x17d44d043ed8312) (w 0x5d628d8174884b 0x120e6c1cd0009 0xb9c00242e385c6 0xb96172800485cf))) (q (q (w 0x121a5c34b0009 0xba4002434d869a 0xb86170800485d3 0x12079c2cd01e5) (w 0x3bc00240ed81da 0x10be341800481df 0x12278c6850009 0xafc00241d383a6)) (q (w 0xd4e1668352857f 0x12160c2c10009 0x76c00241d583aa 0x7760ee800483b7) (w 0x120ecc2cd03b1 0x270c002455792d2 0x17be50d80048bb3 0x12209c4130009))))))) (q (q (q (q (q (q (w 0x2c6c00245f393fa 0x18465aa80048bef 0x12317cb290009 0x2c94002463195be) (w 0x18e658880048c6b 0x1231fcb130009 0x343400246419722 0x191e61c80048c8b)) (q (w 0x12325cce70009 0x372c00240c7818e 0x19766d880048c9f 0x12336cd930009) (w 0x2b8400246839b12 0x1a2e6df80048d0b 0x12354cc910009 0xb346a946ed996a))) (q (q (w 0x1c8e71380048e17 0x12393cd830009 0x183c002473b98f6 0x7b616681ec8c1f) (w 0x1227fc4ff0009 0x193400244e989d2 0x1d1e57b80048c9b 0x123a4cbe90009)) (q (w 0x25440024751990a 0x1d5652980048ea7 0x123afcbcf0009 0x3d0c00247679ba2) (w 0x97612e80048ed3 0x122e9c2cd0ba5 0x7fc00247719a62 0xb36166860a83ff)))) (q (q (q (w 0x12072c0e50009 0x141c00240bd817a 0x182e4a580048a0f 0x123c0cd270009) (w 0x5ec002402b8056 0x216042800482f7 0x123c5cdeb0009 0x15400240898112)) (q (w 0x306060800480ab 0x12188c3110009 0x3ad46a34005884a 0x6241af89531742) (w 0xf4c4b08b96884b 0x12a43338a4887a7 0x58e26a81628953 0x2243c7c2b31541))) (q (q (w 0x2574495479390aa 0x9bc22e8ce11132 0x26c435e88d30286 0xaac1d5835706da) (w 0x21e4401889d0dc2 0xc9c07081a70d2e 0x1eec46c83430662 0xeaa0a1c8550f26)) (q (w 0xe0c36c837b0556 0x69c46c83270286 0x50e3c987bb10aa 0x234c3c9c45d0641) (w 0x1d7a3cac6970d7a 0x50e0d388030286 0x1eb62d4823b0815 0xb720a1c1431051))))) (q (q (q (q (w 0xf22396c0e90e5a 0x50c3a387b399c6 0xda20a1c803034e 0x10fc2da436980e2) (w 0x178221fc61f0cb6 0x251c33986791606 0xfac2aa8f130c7a 0x154628a85508aab)) (q (w 0x154429684530ad1 0x33dc28a86b30c1a 0xb0433f4453868a 0xcc0a645518d46) (w 0x178631f85b68067 0x1e22262c32d0989 0x1872098c1b50262 0x28843b986f1181a))) (q (q (w 0x1dec50a86ef0e62 0xbd42e381eb0572 0x2e2c48c862b05f2 0x25ba2e3c5eb11a6) (w 0x25ec48c88d30a12 0x18f428e897a8c7b 0x91c120463d867e 0x19fe0d480be8483)) (q (w 0x193a351cce30fa9 0xf243f347478db6 0x1f4604488288f97 0x1f961e58be502ed) (w 0x1fae15586d717a1 0x129c25684390e1d 0x266c21d861c8873 0x24aa387c3390d66)))) (q (q (q (w 0x291c41447ef97b6 0xf2c18847f19142 0x225a40bc5e90ff7 0x377240fc7f10a52) (w 0x383241cc8a1085e 0x107c4cf81df83be 0x232444c483b81d2 0x228c41c83391976)) (q (w 0x21a43f88897103e 0x3244f6481f9142 0x2284797881e9073 0x22455587da907b) (w 0x1fc444b850d0796 0x20a441e8899103e 0x1fc639388b48113 0x17ec19c8d0b1b4d))) (q (q (w 0x1794111481f8a1a 0x223407387da907b 0x21064018327029a 0x9ce13782731361) (w 0x225c3ce8dd70fb5 0xea41d286d90552 0xea6451837b1082 0x1e045728749061d)) (q (w 0x1f6c28684db1bae 0x1b64193889706a6 0x8d414883ad074a 0x22434383a9045a) (w 0x8d641488a306f6 0xc3e14485ff0445 0x24e404789551905 0x6441ab879d112e)))))) (q (q (q (q (q (w 0xe6c1c98185031a 0x1f6c47b830f071a 0x75412780ef0f16 0xc3a1a9c6851c9a) (w 0xc3e0ea86851c9a 0xa4e149899d0431 0x1e741cd818d0fb5 0x93c40180f50526)) (q (w 0x1a0c42a86851c9a 0xd4c17382c10562 0xa4e18781d509e2 0xc3c1498949029d) (w 0x1a14726824f06a6 0x1d4455424f9052 0x50c3438db30f16 0x93c43481a90112))) (q (q (w 0x23dc26d86a880eb 0x6a404481430d0e 0x1d6127886900ea 0x1a5c4de8bfb0d65) (w 0x14c4295856f08f2 0x1f6c015850f031e 0x225c0448879113a 0x1e7404481430b32)) (q (w 0x93c434823500ea 0x9743f883008057 0x93c4348803057e 0x21540cf802a80eb) (w 0xae127886900ea 0x67c1bd81371051 0xd04633407590d2 0xb5c09c8541065e)))) (q (q (q (w 0x23f45bc81850566 0x1eec43c889d030a 0x5cc1d5413790aa 0x1eec42a837b026e) (w 0x4dc0a6825e826f 0x79c15586d71006 0x21a403a8855101a 0x18cc44d863b0c4e)) (q (w 0x1eec54087da826f 0x8f20b9c8550566 0x22640b98161016e 0x200c319863b026e) (w 0x300a05bc86900ea 0x110c09bcd5b0aa6 0x4da0b9c6cb0cb2 0xaac3cd4137890e))) (q (q (w 0x4f45c0877c8353 0x2f1c1fb84031106 0x16444f188950062 0x215435b88790bda) (w 0x1e7409b86570c2e 0x1b2c293856d18e6 0x4dc2ff8898826f 0x5cc2fc889b0352)) (q (w 0x2dc0a1889706f6 0x1eec43486d70556 0x1f6a05bc82900ea 0x20a43f584ff041e) (w 0x200c05b8143112e 0x2de03a87bb10d2 0x21540d885731cad 0x256c33589e50f1e))))) (q (q (q (q (w 0x1b5c0ff8ddd0c06 0x1d405b88a11052 0x69c3af407590d2 0x15ac29681c8816f) (w 0x20a441581790f9e 0x18e0318f06826f 0x5ce31081db0b69 0x3a0c4f4871d0f49)) (q (w 0x6a606e852f01fe 0x4da0d8c3850d8d 0x208c3e78191104a 0x157c28a81379056) (w 0x76e2cd83948393 0x14041238bdf0fdd 0x65c106839b0a22 0x1a5c19c897b1336))) (q (q (w 0x307c3fe895883cf 0x1dcc3bb8bf90dde 0x8d6356861d0a42 0x31d2123c2730d79) (w 0x1a642b7816708aa 0x20aa127c5150d66 0x136479f425d830e 0xfcc0a8882a84bf)) (q (w 0xa4e2448f0082a3 0x20c44c8817912f5 0x37ea187c38d104a 0xd8434b830f18ee) (w 0x234c488862906b6 0x6140d78e04861f 0xd4e2c4832f8856 0x20d4100854308fe)))) (q (q (q (w 0xea63d886e1071e 0x161c573848306cd 0x1b840d684d50b1a 0x1fcc0598a7886cf) (w 0x263c20c88df0cd2 0xf341e283e50b86 0x2934271840d0816 0x11bc24184891766)) (q (w 0xd4a059c8251062 0x8041b387b10dc2 0x151c1a9c38f106a 0xd9c3d883a90166) (w 0x80434b89110c52 0xe3c41a85bd1946 0x8d2059c30f1046 0x26f4153830b049a))) (q (q (w 0x1a5c469897f0a1a 0x2cc185c82b046b 0x2ce2cc88251062 0x2cc15e8d991045) (w 0x1f3c0bc842c861f 0x120c2c184d507ef 0x20145d944038a8a 0x16f41fb84d502c6)) (q (w 0xaf436a84038806 0xc3c41580b3106e 0x38407c86fa8167 0xabc41a40f98672) (w 0x32f441442af816a 0x8d415e40b38166 0x2094418881b1046 0x151c414430f8b32)))))))) (q (q (q (q (q (q (q (w 0x1304480442d816a 0xd5c31385db0bba 0x162424488d31222 0x165415e86e10b0e) (w 0x2d44148297085a 0x17c43d8830f1056 0x2cc41780ab106a 0x234c05e8d8a8983)) (q (w 0x2eca07cc6b701f2 0x18cc6ae86d5110e 0x2d441482970be2 0x1302288c0ab106a) (w 0x20dc07c8823065e 0x17c4187882b0a22 0x3e6059882f0f62 0x11840c084810131))) (q (q (w 0x300408d81fd0342 0x234c21683571b16 0x1adc2f885950fda 0xd9c41184d5052e) (w 0x2ac41a80b51052 0xc2c07c80b3105e 0x2662cc88251062 0x14444118d991055)) (q (w 0x20bc04c8837057a 0x362c48c40998166 0x189c31980b3906e 0xc2e40f80bc81f3) (w 0xc2c41140f981f2 0x1abc5f788368617 0x185c283430f937a 0x80c13e881f061e)))) (q (q (q (w 0x208c07c85dd0616 0x14342ca80990a4e 0x199c6b7818081f3 0x24ac764817d030a) (w 0xddc13f882118be 0x2094418826314b6 0x26f434b897f049a 0x9f60f182bd0a1a)) (q (w 0x80a185c4cd0179 0xc2c2ca85dd04fa 0x12b40b487ce8407 0x24646678ec9078a) (w 0xc2c41082030c4e 0x14c44de897f049a 0x3e415e86970a56 0x149c41288310a1a))) (q (q (w 0x31dc4de40f98132 0x20ac30b8511106e 0x384254420381f2 0x2f471484d50f62) (w 0x10c5f18e3d1ab2 0x16c42d983c30386 0x20ac04c85270406 0x10e2ca8e6101f2)) (q (w 0xdf2101c4d51919 0x13c213ec0e11002 0x1622021c043099a 0x18dc370814d0c92) (w 0x2cc1ab88231dfe 0x149c3f686b71232 0x189c07c882b0132 0x2ce26680bd0086))))) (q (q (q (q (w 0x10c0598633106d 0x62445e84248087 0x3e6070841e8167 0x10da021c5f10085) (w 0x208c41086651402 0x24641b083650aea 0xc2e021882f0c56 0xc3e1e284750809)) (q (w 0x103422c83c50641 0x2ecc52684e30816 0xd4c23784830912 0x20c43d883f70752) (w 0x12bc04c8527104a 0x20bc0a888350bd6 0x1682190c55f0086 0x3632190c32106ce))) (q (q (w 0x9409a86f11cfe 0x3b24206849302d2 0x2fe41e284751b2e 0x26f41f2824d12be) (w 0x14c4286897f0b1e 0x4d634b85eb0a56 0x124c20683e51ccd 0x12b42528b0d0ef6)) (q (w 0x17ac4de88f90c3a 0x1d5c22e85d482d3 0xc84415432f97f2 0x20d42f5830b026a) (w 0x1664412883102a2 0x546021882f0132 0xaec125817d17f1 0xce477a8a370722)))) (q (q (q (w 0x14342cc88251062 0xc8c0bc82ba8617 0xc8615e88251062 0x2c5c1f280251b19) (w 0x59c20684ad0926 0xf140be8475061e 0xc2c190850d0822 0x20940c388350bd6)) (q (w 0x10c41784af0132 0x59e0a882bd1046 0x102c08a8caf1a81 0x6140cb87b10b92) (w 0x143441a85eb0ade 0x117422c8471030e 0x10c417809902ce 0x59e0a882bd1046))) (q (q (w 0x59c41582bd0805 0x10c4178151106e 0x20dc0b3882b0daa 0x16f4651404382a2) (w 0x12c44ba41518402 0x208430b8df71c46 0x20bc2ca80bd0b62 0xf0c01784f102a2)) (q (w 0x7245f98def103e 0x14bc28682bd1046 0x80405a85e51056 0x10c4148099104a) (w 0xd5452c88208133 0x1b441f082af0f62 0x2ac4178829091e 0x26441a81871056)))))) (q (q (q (q (q (w 0x168441b40438086 0x26441a838f0086 0x20a450b85d88087 0x1f3c1f985fd0db6) (w 0x13f438487ce8133 0x328c2ba41518086 0x20c40b68757105e 0xf1410386170b32)) (q (w 0x12b433184910786 0x1acc1a38333156e 0x54441182bd0d2e 0x16644128831140e) (w 0x338c278804309fa 0x54604c88350f9e 0x56465281dd0105 0x5e417081ad0b56))) (q (q (w 0x3243e78ce3064e 0x20a40a8842b09aa 0x20e04c8835016a 0x185c2dc81dd077d) (w 0x1ad41e186791c5e 0x265c51d88f30342 0x20c4bd88370a8a 0x544064842b09aa)) (q (w 0x13f43f68ce309e2 0x2d441487cf0086 0x602041c099106a 0x18ac48c40998046) (w 0x127409084d082a3 0xbe40f283488243 0x23ba0b3c0fb061a 0x20ea0b6c9b1009e)))) (q (q (q (w 0xce42fd82b31b72 0x72c38f862c82f3 0x197c1c8817d1dea 0x3a419c859912fe) (w 0x19846dc417d8bf6 0x5f619c897f02fa 0x10e041851f0085 0x20e1cc8ba11d69)) (q (w 0x61e25684311e39 0xf4a0e4c9b705d1 0x70c27641e581d2 0x38e42f4859c840f) (w 0x363a157c043105a 0x373440880df1a52 0x128451b42bd93aa 0xba45f084a485d3))) (q (q (w 0x9c1f4837085d3 0x1c7c3a58d750002 0x335c24884190e7a 0x1ab425640018cc6) (w 0x1ec42d682c2804f 0x20d436d884b1566 0x12bc1c68137016a 0x80209bc7cf0a36)) (q (w 0x208c1c78835055e 0x341209bc4af026e 0x1f3c11384ab0cce 0x20b41e5838f1046) (w 0x4dc41484d30086 0x8063e7851b0db6 0x80421580e70c9d 0x4dc41487cf0db6))))) (q (q (q (q (w 0x338c376413784ba 0x36c03d42018a36 0x10c100882c80f7 0x10e09b88350f9e) (w 0x228209bc53d10a5 0x74c170425d8286 0xb0e1e587be855f 0xc2e4d48bdd094d)) (q (w 0x22e256808b0585 0x62479b8b8b0165 0xb0e3ed80b386be 0xc36024805306e1) (w 0x91a187cd250085 0x1d54021424786ca 0xcfc07583570643 0x16f43e18cf70f56))) (q (q (w 0x19b402143338f6e 0x1934193897e8693 0x2d43d88e8b0f7a 0x1f2434b8333001a) (w 0x7460e880428667 0x3cb21a9c5ff0085 0x24644de845d0c32 0x1f0c67b87bd016a)) (q (w 0x49c274804286ab 0x14bc4bf87bb0672 0xd5c469869706aa 0x129a1aac3730f6e) (w 0x13ac334872b015e 0xce4196872f142a 0x25ec31586190c36 0x16444698919137a)))) (q (q (q (w 0x1f0c67b83550f82 0xdcc3db82ed06ae 0x2d43ca40af8d2e 0x143428b85050f7a) (w 0xd5c3e18cf7015e 0x16f413480bc815f 0x21cc29c435599ee 0x1cbc3bc816886cf)) (q (w 0x5a619686ad098a 0x25ec15d851717f1 0x18a4315836702d2 0x33dc3ad86bf0d7a) (w 0xd543e086970f86 0x1edc1ab80af0f7e 0x193402140af86e6 0x2bc1c387c882d3))) (q (q (w 0xd561938638815f 0x10a1b3c1f90085 0x36321b8c5450a96 0x103420280250096) (w 0xdde1af8268804b 0x1fa42a884c309f5 0x3ec372438f8fb6 0x1240dc40f781ee)) (q (w 0x1c8407b8a711cfa 0x3b920dcc4330e32 0x21521d4c36501a6 0x6e21dfc857016a) (w 0x6b43fb41b98566 0x1fc02143d389aa 0x1bc5c088dc87d3 0xfde09f81390a26))))))) (q (q (q (q (q (q (w 0x10a201cb750cad 0x67404a44058bf2 0x13145d88bfe812b 0x2e6439f841903b6) (w 0x76e34b8199184a 0x10a212c0ef0aed 0x88c021442b83a6 0xe8c25f814e885b)) (q (w 0x182c14086c70d9a 0x74c03e82910432 0xd340a6836f0086 0x10a148c0ef0026) (w 0x3bc14882af855e 0x10c63c087dc8523 0xb840ee8433914a 0x2b443ee41dd81de))) (q (q (w 0x22bc0ee8459864e 0x109426b88ad0522 0xf4c02141dd8fa2 0x7763e880ef03ba) (w 0x1e1c02187710ed5 0xa462f285eb0bda 0x9c41938ad10041 0x6b434580430dc2)) (q (w 0x26c3c3427189aa 0x151405f837b1692 0x13540d6868b025a 0xf4c138876e87a7) (w 0x9c60d684d50d16 0x17b402186451149 0x13c422c82e487a7 0xb9607682850866)))) (q (q (q (w 0x192c17286d7115d 0x9c43dc80ed018e 0x22ba172c7d103ba 0x1f7428d897b017e) (w 0x201c1728425864e 0xb963e881dd04e2 0xb92230c1cd0085 0xe8c34542e5833e)) (q (w 0x22b426b864f00aa 0x77413887b905ca 0x1dc02140558fa2 0x464138c15703bb) (w 0xe8e300804285cb 0xb9626b819f05c9 0x229c02180051149 0x10a002c5eb0bda))) (q (q (w 0x1276452848183aa 0x12a627887811149 0xe94255c2ab0085 0x24f2212c019084a) (w 0xf2c103439f873e 0x58416088a505c6 0x1b0c46988ae82c3 0x19f403284d10a4e)) (q (w 0x8f40e687531e4e 0xe7c1d784a902c2 0x46400c80770fba 0x10c17288ad06ae) (w 0x1dc0fd876282c3 0x10940b088a70086 0x58617288ad000a 0x53c0648ac10939))))) (q (q (q (q (w 0x10a0fdc1c303ba 0x58413c81fb1a9a 0x22b400284250232 0x1f4402a819f05ca) (w 0x146c4bd88ae800b 0xc9c1a687dd06de 0x640cf8425000a 0x1354138400580aa)) (q (w 0x15408c8005035a 0x26c40740058fa2 0x3b414282e680ab 0x7ee687804282c3) (w 0x81e4bd8a37153d 0x172c5d783471429 0x22e44588491078a 0x129c2568d410fbe))) (q (q (w 0x3242868cf70dda 0x78c103832705c2 0x253c10c85f90bfe 0x10c28681fb0556) (w 0xc9c29d4219800a 0x75413cc50d040e 0xaac10c81bb039a 0x866002804303f6)) (q (w 0x269c17d834b0a75 0x155c111822103aa 0xaac10c85e507ce 0x73413c42198086) (w 0x191400e82ab05c2 0xd3413c428581da 0x9e61558645050a 0xa160108dd70f21)))) (q (q (q (w 0xa14076801d04f1 0x1f403b800503f6 0x1de021821900fe 0x14ec0e6883905c1) (w 0xf2c619850f1032 0x25c4111407f8a1e 0x75634281d50bfe 0x1f9c0ea807f116d)) (q (w 0x1403b82ab03fe 0x1de08d862e800b 0x10a002c0050085 0x3bc157407f83ea) (w 0x3b24191856a83ab 0x7fe3ff87a683eb 0x28c1fe85af0301 0xd2c00284af0066))) (q (q (w 0x67c40c814d0126 0x140c78a8e8067 0x24e3f385151196 0x24c3d38d430065) (w 0xd343f3836d0a2a 0x14297855f1032 0xaac29d40339196 0x10c17081bb039a)) (q (w 0x28e6ee80428127 0x347a0c0c9e10085 0x2d41a5834d1032 0x136411341bb800a) (w 0x8640dd80928433 0x122a0ddc0430dc2 0x18ec22186591ab6 0x8662f2867f184e)))))) (q (q (q (q (q (w 0x20640a682991269 0x8640a642798126 0x9e4006837b0e8a 0x6ec049834b000a) (w 0x10bc05142198d6e 0xcc45642198432 0x1541b680848067 0x3cac55d42798156)) (q (w 0xcc00685e50086 0xd34002812d04f2 0x8640dd80930696 0x36040494033833e) (w 0x88e0e982228433 0xfc03e81d31079 0x1b7453e86d71066 0xe840dd8005095e))) (q (q (w 0x86402180930066 0x86636e803283a7 0x440218aaf0445 0x29f2008c5e50742) (w 0x4402188151bda 0x74c10c88ad001a 0x1425781bb0066 0x13fc02140118126)) (q (w 0x24e05a80048067 0x10a0ddca470085 0x123c58441d39ac2 0x24e00280110126) (w 0x24c26c86df044d 0x2142fb836c8127 0x1b74096809b033e 0x26e77c800c810b)))) (q (q (q (w 0x37c400842199196 0x32844564223800a 0x1404980850446 0x229c07288a4810b) (w 0x67c08882708127 0x1405a84af09b6 0x4407680ef0522 0x1400880c910ce)) (q (w 0x39401f804281cb 0x2ac16f403f800a 0x440648085007e 0x4650b8005800a) (w 0x336a01fc0ab0fc2 0x67c1bd86d3168a 0x2ac02a88cd0a4e 0xfe01f848f025a))) (q (q (w 0x2163ee868f0fa5 0x2ac3f08cb70fd1 0x4436e8085007e 0x123c5618ca68023) (w 0x460028011007e 0x440028a470515 0x135c0e940118086 0x4634380110112)) (q (w 0x135c055810f1309 0x21610f8042807f 0x110c48b8d5b1c41 0x1b1c35088071672) (w 0x101436b863306f6 0x87e6aa87dc81cb 0x274c111ccf51149 0x22b42ac855b112e))))) (q (q (q (q (w 0x10c404942278156 0x24e05588ad0b7a 0x266c45284a117c1 0x1a5424b8ec50d66) (w 0xd5c5f58c070cd6 0xce46b1888d083e 0x201c09680930566 0x17e41138633095e)) (q (w 0x1e7a138c0e510d6 0x30342438b8113aa 0x185c39785ed18c6 0x8fc1ed8e21114a) (w 0x176c7898ec50d62 0x19ac34a86a1092e 0xd741ac8beb180e 0x22b443e88a906ae))) (q (q (w 0x17e427d8e2b0156 0x18cc11380e510d6 0xbf413887bd100e 0x9c43de80e510d6) (w 0x215c072886b0636 0xf6c0f18e8484e3 0x9e607f85db0bba 0x2e7417c83db0549)) (q (w 0x3fc13c8c0706ae 0x73410d42798c66 0x7be0f789b0850b 0x17e440382850701) (w 0x198447287dc850b 0xa2414281e305e6 0x229418d839303de 0x22a4603859506ae)))) (q (q (q (w 0x89c31985bd10fa 0x24a0f7c0e510d6 0x3b41de40939362 0x19ac0e6860b0cba) (w 0xce416a41cd8cee 0x19ac76288a5039a 0x8f4049835717d6 0x177473081e309f6)) (q (w 0x1ef40f785db0462 0x89c138889704f2 0x17e431988071152 0x24e072886b10ae) (w 0x38843618d2b0381 0x2ac456854f134a 0x24c2fc85550c66 0x2dbc339863314ea))) (q (q (w 0x18cc53a41c18126 0x7360498b6f0ce6 0x73429381e90971 0x238c1ed81c1112e) (w 0x17e404981f9128e 0x2ea2049c0430c66 0x294430981c188ba 0x99c41f41cd8cc2)) (q (w 0xe6c023839507da 0x36419b813f0272 0x7a63088e0e808f 0x344c2f280a1164d) (w 0x1f1c21786d11bbe 0xe1c3e182bf016a 0x162c07e8cc88143 0x2843dd41ef857e))))))))) (q (q (q (q (q (q (q (q (w 0x12cc0f487bd024e 0x243a050c611070e 0x37040f741f9857e 0xe343e5842f1bbe) (w 0x47401087db0fc6 0x1f741c381270246 0x2840cb818903f2 0x4761c383208143)) (q (w 0x64401040a18142 0x34243de41238f72 0x2d43d341ef9c1e 0x16418141f98f3a) (w 0x10a113c113057e 0x6340fc808f00ce 0xfc411388130f96 0xafc04b8b1d00b6))) (q (q (w 0x44c1c6812d036a 0x224405a878a80b7 0x204c07780ed09aa 0x19e089814f02ae) (w 0x1d9c3c580b510a5 0x107421181310852 0xbb407780ed0296 0x7e204bc12d036a)) (q (w 0x13543e5818d061e 0x19c04b849f09b2 0xe340c2811300b6 0x1e7c0c687dc80b7) (w 0x3bc0a7807915d2 0x19e089805b030a 0x22ba03cc92f0085 0x25e02d80a1079e)))) (q (q (q (w 0x12cc1ab84bd11a5 0x143402287e30192 0x28407687e90246 0x644033811300b6) (w 0xbb45e98042808b 0x25c02281990322 0x16e15f8078808b 0x10a033c3330f75)) (q (w 0x49c1e4407983ee 0x62402281ef0966 0x48e09384b2812f 0x128c3ef895d1e59) (w 0x1174021829f0912 0x12bc48c88d30c4e 0x29ec1ab87e30fae 0x1fa404b83c90f9a))) (q (q (w 0x383c050818900e6 0x12ca039c04503de 0x1cc0338127015e 0x19e02280a1071a) (w 0x1ce21789230085 0x1140f780671bf2 0x19e2088536808b 0x25e30c817113c5)) (q (w 0x28620f816d12bd 0xeec098c17f07ad 0x3840828b7c82ff 0x5fe1e1817f09e2) (w 0x1b840d689671631 0x1ebc0da805509aa 0xd4c1dd81bd02fe 0x63636a8d5082ff))))) (q (q (q (q (w 0x10a0bfc17f07b1 0x1a0409841bd843a 0x1dfc05a88190bfa 0x4c61ec83bb02fe) (w 0x3caa0bfc6030085 0x10c02a81b50bf2 0x369c19381c883ef 0x32cc02a41f98a1a)) (q (w 0x7e4256861701c2 0x1560df850d11ae 0x15427881051b4d 0x4c43dc8be30786) (w 0x3ac202ac3bb07b2 0x4b40fb4105949e 0x6fe08a8c808263 0x174a0d9c5450365))) (q (q (w 0x3a9c46241f78c1a 0x89e36a834e843b 0x1782118c6070ead 0x18244c4427189e2) (w 0xa463038bf8850b 0x220a143c52f050d 0x143453442998bce 0x83634b820c853f)) (q (w 0x10a152c59118fd 0xa84021429d853a 0xaa615480428543 0x10a155c5f50085) (w 0xa5402142ad855a 0x84e1098042852b 0x10a03ec07d0085 0x7cc02141f183e2)))) (q (q (q (w 0x75e0eb804283e7 0x10a10ac2150085 0x884021421b8436 0x47e06d811e8087) (w 0x8861cc8b4b0729 0xabe27884810b6d 0xabc16fcce30041 0xb961a983c100aa)) (q (w 0x2a5217dc4ab0085 0xd9c2ef42fd8d02 0xc8631589ac861f 0xaba199c73b0ed5) (w 0x1bb43b5434b86a6 0xd3e02a83c10696 0xd663dc895707dd 0x10741de834f0a1a))) (q (q (w 0x140da84230852 0xb4c4f641b5825a 0xf2c28681771b4e 0x1dac1a7c5ed05a7) (w 0x108c1ac81b505ca 0x4c41de841d0852 0x1dbc4ff85f2836b 0x443b686930d9e)) (q (w 0x22440dd87b902fe 0x17a41694359836a 0x32ec346876b085e 0xf84532876f0d9e) (w 0x1ee41ac84d70efe 0x2ac3c3817f0376 0x1daa0dac1b51122 0xef42ed43598bda)))))) (q (q (q (q (q (w 0x1dbc1e086331cbe 0x3ac4013858086db 0x1bea1b7c0e10796 0x38413e85a5004e) (w 0x9f6202836c804f 0xdb61b984ab0759 0xe7e19384ab0755 0x1ca1d0c17f13c9)) (q (w 0x5fc2f9407385be 0x12bc0da84dd05be 0x5fc349407380e6 0x1cc44843bb8db6) (w 0x1dac40b87b880e7 0x1540bf834b1a6e 0x1e1c16f842f0782 0x2244039877f0156))) (q (q (w 0x1e24381813e80e7 0x2ec439a43bd836a 0xe641ab812287af 0x1a5c5ef842707ae) (w 0xf041a5876b0eca 0x1dba091c2df00aa 0x1c415f81231846 0x6d43c483bd05be)) (q (w 0xf7c39f41238eda 0x23fc3988c491bfe 0x2ee45d685911782 0x195c27e87870c4e) (w 0x1adc36a82f104fa 0xd643b587650762 0x694053844f00e6 0x1e44156848900d2)))) (q (q (q (w 0x1e241de834b00e2 0x1541e082df036a 0x2f7c21383d6834b 0x6943b7869712a6) (w 0x1d943b681230f0a 0xef41a5876b00e2 0xf0416f81b50f12 0x1134046412380aa)) (q (w 0x6bc2c483af014e 0x122403481230dc2 0xef40388791055a 0x2362a381b50f12) (w 0x3c40108aa70ea1 0xb7c0da8789016e 0x164c28b895e8043 0x732091c0fb025e))) (q (q (w 0xbd417c82b904de 0x1d6c22e81230b8e 0x1a5c1af89211232 0x48c13e87868247) (w 0x157c16f80450f0a 0xec43b28073095e 0x6d43c480210eda 0x173c4c741a5811a)) (q (w 0x26a45da8627189e 0x15ec1e58aeb0b22 0x17ac1a582ad0ed6 0x1b5417884fd034a) (w 0x12242a381230ede 0x1140c987850f22 0x1d941d880210eda 0x6d43c483c100aa))))) (q (q (q (q (w 0x157c257807305be 0xaec0674021811a 0xcca046c56f08aa 0xb7c1e080550696) (w 0x15603980210f72 0xa945e086eb185d 0x1e1c236827c819f 0x1ee4172876b0bce)) (q (w 0x6d43c4800d016a 0x48e02a877f00e6 0x14c1f0855d1b55 0xd9c20281bc80a7) (w 0xa840e881bc834b 0x86a0decac9036b 0x7362558bfd03a2 0xdc02ac57900a9))) (q (q (w 0x15603e8054806f 0x36419b8acf008d 0x9f603c8122808f 0x21ba023c189008d) (w 0xa9605587c10022 0xaee15082950479 0x41c38c80030395 0xca419a86f30dde)) (q (w 0x7ac16b82d90842 0xacc17980f905ea 0x4de2a18136820f 0x12ac37083530cb5) (w 0x48a0f5c4830c3e 0xb9673b8157022e 0xb9417ac1dd0245 0xd5c33d85e285cb)))) (q (q (q (w 0x13bc07a83050606 0x4a4182432986ce 0xfa40ab412980f2 0x12c028813a8667) (w 0x1461ba83ac8097 0x2faa17ec3a305f9 0xcdc724433586ae 0xdd6156842c86b3)) (q (w 0x133a1d6c44910d5 0x119c76f40998132 0xef61b380548763 0xf06216885f0109) (w 0xf660558ed7114d 0xc1418189450085 0xc140f8823c87cf 0xe165118385058a))) (q (q (w 0x5fc1f6c2a10859 0xfc659a88a487df 0x441e7c3cf10d5 0x10460f885d687fb) (w 0x2ac4538cbb07e1 0xfc60f183fd115e 0x1cc0ee817f0109 0xfc4343842f02c2)) (q (w 0x3364452428b8516 0x29ec1fec1d107e3 0x229c4038857060a 0x21aa20ec1c30156) (w 0xfc220fc0111e76 0x2ac453841f0902 0x104220fc28b0386 0x107c42b841d07fa))))))) (q (q (q (q (q (q (w 0x229c403828b0386 0xfc2145c3d90156 0x2ac45381c303ae 0x104404243d98516) (w 0x1f4403817f07de 0xf021f7c3d90516 0x1f41ec83ef02fe 0x3e055828b001e)) (q (w 0x1ce08b810d00e5 0x45e007800d1159 0xa2e00788ad0bd6 0xd9c43e8ec304d1) (w 0xafc76543d9914e 0xfbe14588a706ce 0x229c14dc3670535 0xa2c1f783d910d6))) (q (q (w 0x48c0868d7287b3 0x36721f7c1dd00fa 0x39141b183311712 0x8321f8c2b30d2e) (w 0x106415c87330636 0x247c3ad8533123a 0x21f4002886b06be 0x3b8414585991152)) (q (w 0x215c247874f0d2e 0xfc46d443fd87b2 0x34c1238ea319e2 0x1664247874f07fa) (w 0xa2c34b88a910fa 0x118a1f8c3d910ae 0x1e0c34b86191c0e 0x30c10243fd8e66)))) (q (q (q (w 0xfc445288a907fa 0x21f434b824701a6 0x30e1ec88570516 0x17b45cb81c71791) (w 0x8ec33184b91852 0x1cbc061874f0a6a 0x34c1f888a51152 0x21f434b82470566)) (q (w 0x3c45683d910ae 0x2e240b68d9c8187 0x39141b183310a6a 0x22a443e82b30186) (w 0x30e1ec88570d2e 0x89443986190509 0x2ea20e3c6970c26 0x1a5c3ad8613041a))) (q (q (w 0x14d40e3831b06be 0x14435891f0a66 0x215c1f888a50186 0x21f434b828b07b2) (w 0x71e0648b6a8187 0x8961b384050085 0x24a2145c2c7113d 0xad2017c031005e)) (q (w 0x43414540318662 0x30c0fd88ae8517 0xc6e1b38e6a856b 0x179418d83ef0085) (w 0x10e00788ad022e 0x17b44538e471149 0x22bc00788ad0bd6 0x3c456800d0186))))) (q (q (q (q (w 0x48c1e9800c8187 0x3c45681dd00fa 0x2cd44534117838e 0xc6e1a98405114a) (w 0x55400784af09b5 0x3cec0e3842b1be6 0xad4435842d0386 0x38d4146821e801f)) (q (w 0xacc53882d50206 0xfa408b879f0672 0x3644454887d001e 0xc6c15a886b03c6) (w 0x10c42b80c303c6 0xad410f886a801f 0x3c15682890f3e 0x10e1f38084801f))) (q (q (w 0xd42061c36102a1 0x1af447f89110aea 0x40e34b8591142a 0x133a08bc46106d5) (w 0x16ea0a8c3f509c2 0x118421641c7879a 0x7ce0f98059047a 0x87e55f83b11c51)) (q (w 0xa363f483690f51 0x1fe202807f0e85 0x6344028483173d 0x4aa15ac4d502c6) (w 0x12042da412b88fe 0x137c6b542d586a6 0xf94404431b8a8a 0x2bac6278017061a)))) (q (q (q (w 0x21c44e6886d0b22 0x1f1414c430d8bd6 0x221a14cc80911fe 0x95413b43518be2) (w 0x86a12ac6331e92 0x5409141f383e6 0x11fc00ac01f0036 0x12ac48b84430037)) (q (w 0x7e3198d5d080a 0x9de24186230cad 0x17ba1b5c1af1609 0x12ac01983a7022e) (w 0x1fc2ca8a0c822f 0x17dc1d7814d0c6e 0xb7a1d7c4ab080a 0xb1c16fc1dd00fa))) (q (q (w 0x43407684128763 0xafc31882e487a7 0x183c077827c85cb 0x542077c3d30826) (w 0x133c33e846900c6 0x15641c384cb14ea 0x348c0be889880c7 0x225a0a8c00d0a1a)) (q (w 0x3442a427d801e 0x7946278104870f 0x314c08385910796 0x3e2082c0f90566) (w 0x14340bc410786ae 0x79609681799a46 0x5e21ecc09f0fa9 0xa43ea43e793f2)))))) (q (q (q (q (q (w 0x351462184c887df 0xfc636486cb0cea 0x120415683e90859 0xff642c879706a6) (w 0x12140be8d2310b1 0x1434046856a82fb 0x1f7a208ccf70672 0x1ffc3fd83fd02d2)) (q (w 0x234193833f0a1a 0x33dc208850d0ad6 0xff639d83fc8827 0x10760e5871b0ee9) (w 0x1cb41c88da711f2 0xce425a8d230a1a 0x4c408d8385047e 0xff2098c17d02a2))) (q (q (w 0x104c0cc813103d2 0x5140a082e48263 0x13c41a480ef07a6 0x5062f2881e81df) (w 0x4c44d38e8901de 0xe644d787e081df 0x33dc092873306ba 0x1154046833f0e76)) (q (w 0x15bc2b58bad0e82 0x10442868ec91772 0x792098c0ef19ee 0x3be07781f7001a) (w 0x9c417083c3081d 0x39920a2c3530902 0x7960a287a107d2 0x7a630b83c305a9)))) (q (q (q (w 0x32450484ad0fbe 0x79639d850d03ca 0xac138c6ed1131 0x644077850d03ca) (w 0x3409881850332 0x28240f484ac81df 0x143440f81450192 0x3be07785e5134e)) (q (w 0x49c2ac8de700c5 0x341f340638d0e 0x5f403181508263 0x1a1c27081f70262) (w 0x7a442c406381de 0xc8c6ff8c091d9e 0x3b24675800d009a 0x14342b7856b08aa))) (q (q (w 0x1ed2098c6b70c8e 0x4c60988197008a 0x302476781e90f7d 0x1d0400683231bfe) (w 0x5940fa41518a1a 0x33dc006815107c6 0x11545dc8ec90e82 0x546286856f0ad6)) (q (w 0x17441c086430d99 0xabc16a81730ce6 0x334a0b2c3530ab2 0x7bc0a8417d805a) (w 0x2262098c6b70262 0x7d419381691bfe 0x54422a808d070e 0x65c5358b170a1a))))) (q (q (q (q (w 0x4c43dd889d10f2 0x3bc35b800d00c6 0x4c60a089a680c7 0x10f413383130461) (w 0xe541cd816f048a 0x3245048eef12da 0x1140b48349064e 0x50628689a70bda)) (q (w 0xbcc158840103f1 0x1ccc1ae839904ca 0x2ee42b78455024a 0x2eb4675856b1d92) (w 0x3a2477e850d0e82 0x4c424084f10282 0x3bc03189a70bda 0x3be273823680c7))) (q (q (w 0x982098c24113ad 0x7442da803d03b2 0xf61a982a10c42 0x1fe4428811b0709) (w 0xb4c436803d07b2 0x18c43785eb1e46 0x1041aa881c807b 0x13c40a287d50192)) (q (w 0x1cec43683530902 0x12b201ec063007a 0x3841be8a090766 0x17140a241418a1a) (w 0x21420a2c50d02d2 0xd4c0a0814507de 0x143401e87b7061a 0x18c432887110de)))) (q (q (q (w 0x18e67187dc807b 0x146c51d83c302c9 0x10cc40387dd067e 0x3444b886b00c6) (w 0xf601e88a70bd6 0x516097852505f1 0xfd20a8c1cf0fa9 0x36dc095867d15a6)) (q (w 0x1eaa0b7c4d50406 0x1074387419999c6 0x28c416e86ab03b3 0xce439680e10b02) (w 0x89c11f816f0332 0xf42a28c2b0daa 0x135408383f083cb 0x1eac2a280b50daa))) (q (q (w 0x79424d89f9111a 0x1ecc671803d0672 0x1bb43ef4107807a 0x11141a58395067e) (w 0x11040c6818509fa 0xc6c00a86790906 0x58c1f8812b06ae 0x151408386d509aa)) (q (w 0x73c3e9418d807a 0x5423f8d6883cb 0x1b541a98481087e 0x1884056816483d3) (w 0x5a0fcc4610542 0x313c356829907ca 0x5e4ae85911d62 0x17440fc8859143a)))))))) (q (q (q (q (q (q (w 0x794193833d065a 0x1adc3fa885b0f6a 0x2d402681070daa 0x41c323818d007a) (w 0x1d141138e8883cb 0xf435b81e5045e 0x80e36a85d083cb 0xc2c1e1835302e5)) (q (w 0x1eac28d8a371476 0x5f404541738406 0x3ac43f28c4f0d5a 0xf2c4ae8dff0b22) (w 0x22e3e18cf70f7e 0xcf404581f90ba1 0x1b543e08173064e 0x6340f28107007a))) (q (q (w 0x1a6c15c83148117 0x1cdc388822b02ba 0xaf43c64173851e 0x13f41e582f109da) (w 0x1a540f486b30fbe 0x73c36a86c911d6 0x64c4d7817282fb 0xd5c5c583950726)) (q (w 0x8fc15087e102fa 0xc940e78ba70ba2 0xf42a281070daa 0x5ce04581e519ee) (w 0x2d443ef83cb002d 0xcb42e881f90152 0x5cc193833d067e 0xf436a86b70116)))) (q (q (q (w 0x640104017820e 0x1742010c01d0026 0x1b540108017045e 0x1e041e44017807a) (w 0x22e05a802b1132 0x1eec3e58251039d 0x2d408380170116 0x5ba00bc03d0d0e)) (q (w 0x2a2a045c5450daa 0x112c04f848d05aa 0x148c3ea831b088a 0x22c27e88510256) (w 0x1b5426a8163056a 0xf434383ff0a8a 0x7e4186408b802e 0x1f540e7851b064e))) (q (q (w 0x22c3db86a30ba2 0x5c3fc83ff10de 0x5e343803d0daa 0x5a01ec02f0959) (w 0x15641f8408b83f6 0x1a1c04584e106f6 0x368a045c0170dae 0x22c010c6d90042)) (q (w 0x18846e3408b802e 0x70c16f842c8153 0xd1474482db0516 0x143477780e708a6) (w 0x342f284ab001e 0x3846f78e6a820f 0x1d400681071df6 0x41e0458017071a))))) (q (q (q (q (w 0x41c095c0b50285 0x3a22083c08b002e 0x45c0c280691daa 0x120427880bf085a) (w 0x17944d387451df6 0x12ac36b8075001a 0x14045838d0d6e 0x4e200bc017020e)) (q (w 0x73a03accf704ea 0x11841f6408b867e 0xf0c33d81c8817f 0x41e27885b50b66) (w 0x94459141178c2e 0x48a0b1c6870f96 0x4e00e80130032 0xe7200cc0690859))) (q (q (w 0xbaa00ec50d146e 0xcfc0b7ca3b0786 0xf020bec51b02e7 0x45a032c08500ca) (w 0xd0c0034117864e 0x1e44689290062 0x3c4c1f58679037d 0x64e13e87bc831b)) (q (w 0xd9c08d83bd0085 0x6fe155859503fa 0x1f720e4c2e91469 0x5c2028ce3103e) (w 0xd9c4718e6e83cb 0x28742428a3a83d3 0x17b40e441f990ae 0x7dc0bc88a50796)))) (q (q (q (w 0xce41598f3b1a32 0x301c263830682f3 0x2bc6cd85dd11c6 0x5e40fc836703d2) (w 0x101431981e50672 0x167a0e4c4af002e 0x391c1b381e58672 0x3b3404941e9802e)) (q (w 0x32ca049c0170392 0x19ac4f381d10c42 0xbcc1ab8bbd0d9a 0x1fc0f182c90566) (w 0x4c35b85951c8e 0x21b20e4c0170c66 0x24c43581c9069e 0x726202881e8127))) (q (q (w 0xdfc16f82bb0449 0x238c70882ff021a 0x436319840506ce 0x4343dd8cf50df1) (w 0x14342fd81c903f2 0xce400b80131d9a 0x340f48e94821b 0x77a0f1c8970326)) (q (w 0x17b416683091b72 0x3a4006848f1b76 0xbb41598f3b01aa 0x43467b85fb02f2) (w 0x78c766850d0392 0x35604980170672 0x4046dc86f50249 0x12944ba83cd078a)))))) (q (q (q (q (q (w 0xb2422882b31d46 0x2b5c72389d307b6 0x21c443285ed10da 0x3c8c2868869091e) (w 0x5c04980d510d6 0x3c4c24180148127 0x151467f867304aa 0x9da06acd5d0daa)) (q (w 0x1b140d881b30542 0x18cc1b385dd0ce6 0x2a82074c6d5080a 0xacc00980d5016a) (w 0x35405a80e910aa 0x4c00b84050126 0x1a5429384f48127 0x185c28686af0ad2))) (q (q (w 0x39448b865308de 0x12ac36b8633080a 0x3a6049801701cb 0x24c07486d9003d) (w 0xf0c46b401f802e 0x13c42d985b70c2e 0xb9a049c5950902 0x1fc020823d0582)) (q (w 0x1654060848109e2 0xe62074c4050026 0x1cfc16789d7013a 0x65c67b84730832) (w 0xaac049409d88f2 0x1fc33986fe8127 0xb84193808c8203 0x38cc574814b0ad6)))) (q (q (q (w 0x2fc0f983e900fa 0x40415d823d08c2 0x4542ac818d09f6 0x18cc286840519ee) (w 0xcfc2388024811b 0x27b46d384930002 0x17b41e58aeb1352 0xcd2000c50d0f7e)) (q (w 0xa8414a8ec113ce 0x3b3c30b86550512 0x11bc29384550646 0x65c58b856b1d92) (w 0x10143198cf70d6e 0x205fc50d0e82 0x33dc25785bd011a 0x2fc28687410126))) (q (q (w 0x1cec4364001895e 0x4c000850d0126 0xe3a000c017003e 0x24c03f823d0a36) (w 0x165456b80c109e2 0x7c31984af0d6e 0x7c2198013002e 0x2d7c1c340018002)) (q (w 0x7c049811d00ff 0x236000850d002e 0x10041fc825b0add 0x37bc1e6800d19ee) (w 0x24c138850d17e6 0x400f808d0a1a 0x24c73c408d802e 0x5c286808d1e46))))) (q (q (q (q (w 0x9e2046c001003e 0x47442b8bbb0a4e 0x101404688970326 0x39400f80170002) (w 0x2d40b14001802e 0x1b5424186510c2e 0x35407489b3002a 0x4c31984051aba)) (q (w 0x7e000801f002e 0x400f80210255 0x306415d89da8003 0x18cc2a684fb120a) (w 0x7e36a8d5d080a 0x260a010c6390081 0x143da408d8582 0x46c25940bf90a2))) (q (q (w 0x369c47c86b481ab 0x93435740e58a1a 0x143df41018d66 0xd4400a410d90da) (w 0x47631986d51aba 0x1f4a095c33f049d 0xfd20a5c857041e 0x34720b1c023092a)) (q (w 0x6440954179832a 0x6360a587b48257 0x22f20cac12b0f55 0x4ac3e941b1936a) (w 0x6560ca87b68367 0x1420d8cf370361 0x4c1b840518dae 0x65667b81948393)))) (q (w 0x77e4de8daf0521 0x78e43b82330fd1 0x7a61b383731d79 0xb7c20583db0241) (w 0x12180d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089081),(2,12953264180),(3,32040223816329534690721796),(5,1040455223410442393),(6,8121024599),(7,123155570753623),(8,16711688345),(9,163),(10,14631420108),(11,17114644601),(12,127555161325577),(13,123709689569484),(14,6510051348),(15,140203236532386),(16,73753035317170260656955444),(17,15436669071),(18,257515709196742786362407821330),(19,59930162143257),(20,3911146629077854822425),(21,1031441972680376372),(23,37936842579973),(24,3959857172),(25,869298644213579828),(27,7932924201697455186054),(30,414361405844783109),(31,136903627317395),(32,9003056068993060470933),(33,1044935730005196936),(34,100609676443681),(35,3911007016939516305433),(37,39034340671495),(38,7181353014),(40,1148524020133920928),(41,1764745442952505436582666146332690),(42,7932924201696649879686),(43,104465886683271),(45,118209782014004),(47,30238247649287),(49,15033172021),(50,8560325187529149284488),(51,12913153249393488019533),(57,824242854582845560),(58,14646962521644095184916),(59,968374536943902772),(60,12282290311),(61,257522056057358833903202443289),(62,10268778629),(63,1026938374999449654),(65,8194407948684185913638484961394717),(66,127554490237064),(68,117658012811350),(69,4362313753),(70,9003029041897000099892),(72,1035927981531652233),(73,127008961691700),(74,8191286718313780134033),(75,549505681905721421),(76,69521425955105634350530710),(77,1144040757646008407),(78,2150175605558518035345051746508817),(79,3691421725),(80,262471096795543050287162236952),(81,17114800372),(84,8560320686677697003652),(85,2040039),(86,8707750515283405938852),(87,860288144343244824),(88,123709487997081),(89,38387305779781415947444249),(90,15100485719),(91,123708011462708),(94,127008962437172),(95,819690320177823768),(96,127008962355252),(97,69825901109295),(98,77380661398322226696749271),(99,968358592548855860),(103,164713947643017701094407874076626286428164),(105,69822679785517),(106,968378385771470900),(114,1639365246454300716),(116,15504023604),(117,38387305941911552959955004),(118,84122639949876),(119,53882311630898),(121,81923415244853),(123,14351864157159685283844),(124,387343656505745429),(126,12886450351),(128,8188035117),(129,21103644626026188297274718012517597228),(130,17614380569790557485965568218589495302),(131,71335183677941002307076148),(133,100064081395765),(134,1026875694917255192),(139,70126146885084519554588724),(142,1148544913942257870),(143,477437092348272665),(144,549710363957710585417561669685),(145,9798992004),(146,123314344760838651036319788),(148,118210252169351),(149,53330743664669),(152,8194355954599401345564717844193329),(154,2576165633193603905347979225612334),(155,9150598493086072537208),(160,1044961014141329433),(161,1013427576855535702),(162,17614360195766137113973367875773341717),(163,53332622827552),(165,1008906375713431577),(166,869298643609600052),(168,105557411725337),(173,1026938370905677910),(175,3763527634444456501268),(176,1098968479300739124),(177,8486502186286723874976),(178,9408870920117193818164),(179,17613569171887772042394912835011551239),(180,125906699345972),(181,418870503634346005),(182,34088551882759),(183,1044961018637942844),(184,8187912261),(185,8560320664682027819037),(186,270233571774595084),(187,57181383393316),(188,53327991832593),(189,136904768495668),(190,1044961018637721629),(191,2040041),(192,16711983320),(193,855768601663225951),(195,32039928785531688605392916),(198,1008906382290108469),(201,123159664394264),(202,105563317608472),(204,10200981528),(210,1040432131049029768),(212,38386973832958183657906197),(216,14942159967518860746777),(217,819708462925094966),(218,1044961019242528904),(219,2576128490155799588648897049190444),(220,30831298046255601398521860),(221,16711950489),(222,574474002143932228149154332808),(223,1040457422433869977),(224,4095636603756207259692),(226,2150185501824687082370019671310342),(227,30225691438309668431216646),(228,140203236532439),(229,1315106069726666756),(230,574474002143977273491545407638),(231,4026769433),(232,15369347237),(233,16711876801),(234,103364361756724),(235,15369281669),(236,36875927139824047529172996),(237,38387305919400151960002577),(238,10268778631),(239,2576168107259887873270520742428725),(240,571990141984759834),(241,1144019866924884021),(242,1008906376451629081),(243,38387305919393554823028761),(244,1040449724376080537),(245,125909182554305),(246,1008889885857587221),(247,123155503390753),(248,12282355879),(250,2555846082668284705971203018866720),(251,12885778485),(254,8560329705974398378119),(255,9150233644883486933057),(256,8120999965),(258,8523710524),(259,139653278302268),(260,1035927981531652230),(261,6778707988),(262,69823350931503),(263,53329870954521),(264,819708464804143158),(265,11879620745),(266,15637717129),(267,136347965653057),(268,1144050660230021207),(269,127555161342116),(270,869295345074798742),(271,8486475169635688046739),(272,262463238002880242657853120534),(273,1026943868463743063),(274,127005875372168),(276,126457864577158),(280,4021840609816753848364),(281,53330676457501),(282,4685950431264819101762),(284,9408956492909435781240),(285,8523472967),(286,102266259734690),(291,572024226576769071),(296,117660629778493),(297,105016045478050),(298,633902378396425620482678194338),(299,1153045212618424485),(300,1035932929870848134),(302,1117016417008885846),(303,136904567431321),(308,4685932398172464201781),(309,17614360195764928077464281604348329988),(310,4685941425712012869679),(313,61026586763311),(317,1148554810620567745),(318,123159664861280),(321,571992890495352854),(322,33551455035463848864268334),(323,4685950429614880006165),(326,1143993478645456921),(328,32946918338680239438708780),(329,1153045214564941969),(331,127008962699471),(333,127006546518169),(334,12953460909),(335,3911128622927226355728),(336,1450157),(337,17046528094),(338,136896043286552),(339,67076719624269),(340,12953460881),(342,1450129),(349,12483698850),(351,12282388532),(352,12550823988),(353,529876724120012611615747137561),(356,1040437078246555702),(357,1026875697132191809),(360,391848905400557593),(361,57181383434293),(365,414364154623983636),(367,84122438541365),(368,103365100077108),(369,1098981675118133300),(371,1098976176620339252),(375,17046683701),(376,140202833838225),(378,84122438541444),(379,9187455935386055524416),(381,127556302192776),(382,136904567349401),(391,1044962122311188663),(392,468429893093851188),(399,1040449723704950919),(400,4686022491058282971183),(402,745532),(404,1040432127760121943),(407,172881555277462343628405728030493577166892),(409,972865490711134353),(420,125906363514932),(422,106115557072948),(425,1908965),(428,4362510365),(435,15503646887),(436,29139004497937),(437,9445746381770603233425),(438,140750441865376),(439,56631627259929),(442,127554355863688),(443,4685932398172464144437),(444,69825297276990),(449,1144038014772559993),(452,16643981405),(453,13691822217),(459,314470321470447075263718572076),(463,1153027620230922301),(464,1153058408838643864),(465,16712016101),(468,14905541226988338339893),(470,67707815860217117961617472),(471,9445773403366958039092),(472,824257148368265269),(477,16711950552),(479,963870383936372790),(480,8560325178182092259462),(483,144297005587169337887797071298041693143044),(487,123158188253280),(490,8523220012053610373207),(491,38387896255731911054688272),(494,55314923860273309646831703),(500,10268844169),(505,136904567431383),(506,126457663250566),(507,2576128492270976988047640312881172),(509,4685909891719199137812),(511,1117016417008877632),(513,77379960255384546129690686),(514,1908967),(522,118210252169394),(523,68010194893606654997430422),(524,15053020595190753755202),(525,50583373586457),(531,67076987822125),(534,127555161325704),(535,16712114228),(538,38387490409355038364647468),(539,118210453495860),(540,172881555277442533867251300913365521727508),(543,9445777926760680521892),(547,76775349870719781284741294),(555,8191327264454120013844),(556,123157986926688),(557,38387158331941711203450884),(560,11611185204),(562,38386567905509370245709848),(565,69822545502228),(574,7121235933955757949020),(576,15369281588),(578,100062068449334),(589,12214255669),(597,1581233),(601,104465886789684),(603,9039940546092263465166),(605,139646433239133),(610,1842030526073380910),(632,16443547700),(633,14647012049694654382098),(635,98531291680774055686422596),(636,314468808837270880602240155676),(641,572010485097168925),(643,8781713155606768435252),(645,15053020599040051101762),(649,53331481591837),(656,69825498677327),(660,963875881897173078),(671,83569394032664),(686,29138736037893),(696,69825498636320),(698,468430992672546863),(699,972895729965277332),(700,118209782268051),(702,55529364168724),(704,55529364168729),(706,55531981414425),(713,262472306053440095837630251028),(715,9150620954450769625110),(724,8523489359),(730,1062977070777794724),(735,4685945929314257789010),(736,53332153065504),(744,1153061706769203362),(748,140754200363060),(765,50581897388052),(770,2150183034105337481418875389460524),(775,100616455241780),(776,140200014716980),(777,572024230267854903),(778,1744450652739608897723787269685252),(786,69825498636335),(794,1031422181135917108),(796,124807187562548),(798,2576128494085472661744289210417181),(799,124805576818740),(800,9150553440590747844660),(803,140202162446388),(836,32038895686787773938122796),(837,7969961801733610037300),(849,12885426229),(850,486445941139406916),(851,1117018059967266898),(860,136349643374613),(861,10847153946333620658230),(883,869298094457880736),(884,1769950938648330244),(885,1787965337157812228),(888,1823994134176776196),(889,3318039),(891,9371630587169709924376),(894,1787965337627672585),(896,106115154460695),(898,3186967),(901,10000326709),(902,860240859504222233),(906,3350811),(907,3318049),(909,3252517),(913,604171564736004140367616573464),(914,3252519),(915,1031424930250530868),(916,3350823),(919,1783483730447679532),(920,1819512527466643500),(925,66527232270388),(927,14942340130748496445506),(928,876636),(931,1121520016703037492),(934,3318087),(940,262472305868950137102397882384),(941,67074571878445),(942,3318111),(944,463918595878346759),(948,1121523864993734708),(957,69825968316486),(969,274854728797776962301364633666),(970,314468810054886610900305330238),(982,69825968332808),(997,136354543091740),(1004,3579082729298489434137),(1023,53332488495121),(1029,8523595823),(1039,1044961014141427765),(1043,571992890495336477),(1081,7248289851),(1092,628940642424331268322118254734),(1094,32989040254996),(1124,6778789948),(1127,5192925803409968284175089259659440),(1129,8523595838),(1130,6308945942),(1132,32989040255001),(1134,980486898419940576772554489885),(1143,34088551882774),(1144,6174728212),(1149,1013428673683046536),(1153,6308945990),(1155,7969682573058013659200),(1158,136347495735383),(1160,8523726942),(1164,8523726910),(1168,69825297129527),(1170,136904768757976),(1173,262470492037476332793191841836),(1174,88520954478620),(1176,6510215200),(1177,100617260548159),(1183,468429890140667909),(1193,571992890495336480),(1195,123709488152729),(1196,69825498669118),(1198,827469),(1199,477432143270805510),(1202,8781695137908314874032),(1209,69825498357789),(1213,8523579452),(1214,571992890495352870),(1215,8188076092),(1216,106115154460838),(1221,8523702364),(1229,67077457584181),(1231,32989040255012),(1235,126459139006569),(1236,6778749010),(1243,9999974468),(1245,15905800284),(1246,8523710556),(1247,571992890495377446),(1248,53331817308189),(1252,88520953921552),(1253,10200981525),(1254,125357211033664),(1255,105007051874342),(1258,35735805804561),(1260,9445602264932790042685),(1262,35737349365785),(1270,6778748948),(1271,1153027620096827559),(1274,17181909221),(1275,73753035317191151377662044),(1279,69825498456117),(1282,30240126828569),(1285,59380137893913),(1286,9445804950009255690412),(1291,5838905373),(1294,125356539945014),(1296,7248535643),(1298,572024229395554366),(1300,53330877587476),(1302,1026926274331279380),(1303,59377990410260),(1304,50581897388057),(1309,6174572604),(1313,55531511455769),(1314,53330877587481),(1316,29140413874201),(1317,105559626096665),(1326,58337681351875366213795860),(1329,53332152852505),(1330,69825498636358),(1335,125352849211457),(1336,30240126844950),(1339,144296838723706290810587421937615168020501),(1341,105015642783906),(1343,50581561843732),(1344,29140413816857),(1345,30240126771225),(1346,1143983578276077593),(1348,55313890563358362293239828),(1360,117653515968562),(1361,999887088206897294),(1362,6778232852),(1364,869291495843684413),(1368,100065759117333),(1369,5838708761),(1370,1153058410180911319),(1377,69825498636343),(1378,680061137596874760),(1379,8302003222551192674454),(1380,70126220757663846895992982),(1381,1153061709118447806),(1382,1026926273660190740),(1384,8523317277),(1390,972869339471618183),(1396,79171347292193),(1399,972865490711134341),(1402,1153027619224346784),(1411,83568722616344),(1412,136349442048082),(1413,108305922301972),(1414,663629),(1432,572010484828921881),(1438,9445746381770133438626),(1439,6912925718),(1448,126450682830909),(1449,140200014921881),(1453,139653278580805),(1454,1144039658134380649),(1457,968379483134885942),(1460,262474118187664802384907116550),(1462,10201309208),(1470,37387422310420),(1472,14647012062339038109700),(1474,1270064574820999191),(1477,34088551653395),(1478,118210453495986),(1481,17614218290707897049534109230584750124),(1482,6510305348),(1483,454892702778163205),(1484,69825498669088),(1488,69822679752751),(1491,876604),(1492,4095636594410358423596),(1493,53881573171255),(1494,6174548027),(1498,55531511422981),(1503,468430992672219143),(1514,69825297129531),(1515,29139474259987),(1519,69823350923296),(1526,968378385771675814),(1528,122602056810528),(1538,12684615772),(1546,108308875231240),(1551,122408425186410819356295234),(1552,119688342092277903713206338),(1560,70126220933327874010955926),(1562,13691822215),(1566,1148554810553598168),(1567,468427692862636064),(1568,12214575158),(1570,69521536635570073923379337),(1572,57181383442509),(1576,9187491980683735875782),(1579,4685909879624235933725),(1588,6778748988),(1591,53332622417945),(1592,88859885128368867582066694),(1594,53332622712861),(1598,7969961814378463568020),(1603,319785263914213397),(1605,130299040931908),(1610,7969961814377993674887),(1612,8486475169637499846790),(1613,8486475169633473290374),(1616,8121016407),(1621,6752080354657738432599),(1627,69825901371479),(1629,17114800357),(1633,69825162911773),(1646,6778667028),(1649,434205),(1650,12818833518),(1652,8523358237),(1655,548917),(1657,67074706038837),(1659,67),(1660,1153061707239112879),(1661,69825095983126),(1663,1153061709118496990),(1664,1035933475532513344),(1665,292763116192899092),(1667,35737819324445),(1675,30240126771220),(1676,35737819324436),(1678,17593863929873),(1681,55531847295029),(1684,1823994134646661126),(1691,1121530463204942039),(1695,572010484829003831),(1696,6644531220),(1700,35738288889881),(1707,1035951066040688662),(1713,35737685082148),(1715,436884902144081949),(1722,88255422209552704338296836),(1727,2576128490155799620174094575067180),(1730,139646433157173),(1739,8187953229),(1746,1842008535035191302),(1749,30830043577577798159613956),(1750,104465886920857),(1756,50581092057133),(1766,35735805788177),(1770,140204444647656),(1771,6509797393),(1778,6174449683),(1780,69826371133527),(1783,6510272532),(1788,1116976278525190177),(1789,67076383842349),(1790,84023517582450822507331602),(1791,827483),(1796,544991085618315332),(1797,999917878962077875),(1799,83569393803297),(1806,32038674285319895036256262),(1826,69825297080375),(1829,1144039658134380631),(1832,391847256133115929),(1834,12885663808),(1835,9445881521098123124919),(1837,9371981942711529709673),(1844,1835101),(1852,1026926276277772352),(1860,1035927977974374454),(1864,7969961814378463568008),(1867,88514981232656),(1869,1026904286045216792),(1878,1315079681447600149),(1879,106113677393948),(1880,7248601189),(1883,32040297616812779986280454),(1884,9408884439711967797410),(1886,968378385771577497),(1887,139648178307093),(1888,436884902143983641),(1892,6510190624),(1894,53330676457497),(1896,819690869933482009),(1897,1148555360644898999),(1901,292768064666312721),(1911,126451958226972),(1912,140754602934447),(1913,125352446599196),(1914,59379802447925),(1915,1013398437112578076),(1916,1144040757646008425),(1917,1035911485299957784),(1926,999917328870719671),(1928,32989040255005),(1937,963875881494577216),(1943,16711983297),(1946,21442624430087),(1948,29139474292761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721147 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a0f9c3730251 0x46c0a741f98af2 0x2f7c0ed83d683f7 0x89e00082ee8407) (w 0x14c434b82d303bd 0x24c42b081df8a56 0x8ae1138ec919ee 0x15ac23d8471053d)) (q (w 0x33dc11582a30ada 0x2da4446422b8002 0x1b0407c810504e6 0x11944df835f009e) (w 0x13e5ea82b30506 0x183430486130099 0x48609081fa820b 0x4d41e2874d09ed))) (q (q (w 0x14840ef82d30752 0xbc374413586ca 0x37f407c8707095a 0x37941598cf702da) (w 0x12b44f681c683bf 0x10b20e3ccef1bca 0x27fc113422f83a2 0x27340df886e846f)) (q (w 0x1e8c04a83f48483 0x173412081e906e6 0xf6c205806b0092 0x12b44af848d1e1a) (w 0x3243858d41094e 0x115a024c1270242 0x49c02484e11396 0x149c0c2855f0d0e)))) (q (q (q (w 0x158c2b2849b0a62 0x1341158227046e 0xb1c4994049895e 0xec25380f306f2) (w 0xfa40fd80a70192 0x1ae3cc82ad0236 0x7c411e829d08f9 0xdcc5c68ebd058a)) (q (w 0x15a423d846f00d6 0x12424d81850a1a 0x4c1158227046e 0xd9c64c40498332) (w 0x7cc09383050cfa 0x13843e98373171a 0x124096818b1496 0x126115855f0d0e))) (q (q (w 0xd7c027856303bd 0x65c0c881e30fc6 0x8ac00084af071a 0xaa41d2404f8092) (w 0x77c3d4832706ae 0x12ec0f1818f1e22 0x61400084af0fd2 0x12441a081b680d7)) (q (w 0x270478880a1095a 0x1f54438852101ce 0x12bc09a409599ee 0x77c3a0856519ee) (w 0x8ac024806b0a1a 0x12ac23e40a1895e 0x143404a81850142 0x8ac024804f00d6))))) (q (q (q (q (w 0x9240e3404f895e 0x2364524850d00be 0x124159804f01c2 0x1f240df8b5c8093) (w 0x13e0008ef910c6 0x1ae73c81bf1a01 0xd9c11280370435 0xdcc77d81290956)) (q (w 0x34041b381bc812b 0x28600985e51cf2 0x269c10e84ab045d 0x284021836703e2) (w 0x4e409f80f500d2 0x39e2021c0e10bca 0x1eaa050c5e50282 0x3bcc77787d3037e))) (q (q (w 0x1f4a090cecd0466 0x1ac3db412992e6 0x2e341d8842c80d7 0x39c1a282db0386) (w 0x12ac2f28eef0a1e 0xd9c0fc8224826b 0x1ac04a84ab026a 0x4842f2804f0252)) (q (w 0x49c0e6404f8092 0x62c7798eef06ce 0x13c0a580a10086 0x1242f2855f0242) (w 0x338c77740438026 0x12ac0cf8aa8809f 0x25ec0ef87ab0faa 0x89c4ff850d12e6)))) (q (q (q (w 0x22ca035c043095e 0x3bcc0148a450b46 0x143401e409599ee 0x292404a85990372) (w 0x13c2de806b01c2 0x12402182b319ee 0x10e5df8108807b 0x2fb2024cb8109e5)) (q (w 0x2b42da404f8e1a 0x1ae150862103a2 0x25620b8163099d 0xeea050c3cd03b1) (w 0x49c54440ad89a6 0x7bc19b888d10ae 0x143405689cb0fba 0xbf42be88a48243))) (q (q (w 0x6ec3ee80e7066e 0x39e1c4850d0242 0x21aa090c1ab0665 0x117c25b41298a1a) (w 0x134c0558c510b06 0x1b7c55a85470cde 0x395427e8e690712 0x43c16f40e781ce)) (q (w 0xa42087c15902a6 0x12b43578491078a 0x338c3f34135894e 0x52e009823c8283) (w 0x2cf20a6c0130299 0x4c00541538026 0x5660098a7a8017 0x3ae20b1c0131591)))))) (q (q (q (q (q (w 0x4c129418f8026 0x6de00985d08357 0xeba05bc013016d 0x4c15d41b98026) (w 0x5960098164837b 0xca0dfc01304a9 0x4c00f40338026 0x7e370836a8027)) (q (w 0x18520e6c33718ad 0x34615980d101c6 0x27b2071c35f01f1 0x6043df41d983da) (w 0x7660ec88a483bf 0x78e79789730fa9 0x10b42da84470715 0x8b4150862103a2))) (q (q (w 0x3cbc0f1887683d3 0x78e1f98f2f10d6 0x7b645c89730fbd 0x78c0f689cb13d9) (w 0x7620f6c14101ce 0x21aa0f7c1d309a6 0x7b40f782f7124a 0x5fc07384af03c6)) (q (w 0x24421641e38282 0x9ec6ea40918436 0x27d451641ed82fe 0x1b3c0f687b701c2) (w 0x3160628c3c83db 0x50407381ed03c5 0x39c51886f683c7 0x3b340f141ed83c6)))) (q (q (q (w 0x2ac26980c483df 0x32ec0bf81d90d9e 0x5040f680e703de 0x1efc19c8c68818b) (w 0x78c0f680c51976 0x552062c14101ce 0x19bc08a8c990e16 0x135c0bf82df0d22)) (q (w 0x50406280ab007e 0x234c4058688807f 0x31bc3f340c58a66 0x7661588a8081cf) (w 0x160416e824b0141 0x28619c8a2f16fa 0xca20b1c36702c5 0x30d42da41e38a5e))) (q (q (w 0x6d40e886210412 0x1b841b641ed86a6 0x2a621f80a883df 0x7ce43b80110f91) (w 0x463df801110d9 0x1eea0fcc67116a5 0x298c45740898112 0x77e26e81de83f7)) (q (w 0x1de46918db901c9 0x123c15987611b4a 0x2c2c2da40e58672 0x28634b80a08413) (w 0x95c0a9822d0121 0x226455287da82a7 0x38401f88691e5e 0x384050421d8282))))) (q (q (q (q (w 0x226210ec21d0143 0x8744518cbb06de 0x50401f80ab1136 0x50409683a0843b) (w 0x2ac0a94227807e 0x74c26e817f02a7 0x12ac0a0803f025a 0x1f8475887de8457)) (q (w 0x19c44678617142e 0x1adc1158f2f0d1a 0x12ac10e817f0156 0xfc09681d309ba) (w 0x15cc028422b8282 0x233a028c4ab1cae 0x230445c8b5b1916 0x1a34335867100a2))) (q (q (w 0x137411581531e5e 0x2ac01f81d30956 0x1460a0817f025a 0x50402889f51599) (w 0x14610e80e1091e 0x1b6c36e8129094d 0x50424780e100a2 0x3643e94051843a)) (q (w 0x74e0f2805082a7 0x1e5a0f2c0a100a1 0x8ae07082f11a3a 0x38411584fd14fd) (w 0xb4443181d30672 0x3b440f2821d00a2 0x74e028821d05a2 0x3b4c070820b1171)))) (q (q (q (w 0x27d410e81e5044e 0x74c0bf868d0cd6 0x3b3445741d38282 0x74c36781e50db6) (w 0x17ea028c0510282 0x2ac0f988c101ca 0x2b0c2868cf70282 0x74e01f80510112)) (q (w 0x143424789a90021 0x2ac07288b083cb 0x2242868cf70282 0x17ec4d4803f00a2) (w 0x5040e98cbb03ca 0x144044850d091e 0x29940f940e5807e 0x2240a080111976))) (q (q (w 0x792008c03f00a2 0xa941f080110b32 0xfc02880890282 0x23040fc8dd48023) (w 0x1f0442d86b30d2e 0x5fc072850d0156 0x14400883390282 0x1cc0ac830083a7)) (q (w 0x16d42d881d70cf6 0x28ec77a83c30c2e 0x7a434083390a1a 0x2994431817f0156) (w 0x14404481d307c2 0x5040728011007e 0x74c1f08a651172 0x157c02881df0112))))))) (q (q (q (q (q (q (w 0x2162039c141007e 0x375465d867116a6 0x3942af81df00e6 0xfc028814102fe) (w 0x4600883391192 0x440c981bb160d 0xfc02880890282 0xfe0c583f68023)) (q (w 0xfa028c1a902bd 0x2e04389403f99ee 0xc5429588ef02ba 0x33dc34f8e4506c6) (w 0x33406c899f005a 0x102a016c2b305ae 0x1572039c3e500da 0x1f72001c0030212))) (q (q (w 0x72a072c2b11502 0x400840038006 0x1f4c1b487968213 0x1f841b487a28283) (w 0x161401385a682bb 0x234c0e08918804f 0x11dc20341a98d12 0x1c5c0e5c1710336)) (q (w 0x75e00088c083a7 0x218a0f2c0470fd1 0x11c3f041f98002 0x7f433d831e8417) (w 0x12ac17d821b006e 0x116a01bc367080a 0x17c0e341fd8aba 0x34c0708a050a1a)))) (q (q (q (w 0x71e0c68a830fba 0x1f843ed80370fa9 0x25cc176804d03ce 0xac4027886483cf) (w 0x21e43348367006e 0x79c1db83b9110a 0x11bc704404f8d2e 0x8c432d85a507b6)) (q (w 0x8fc1508d63061e 0x2fb40b182b10cf6 0xd5c30b843b024e 0xd841ad899b12f6) (w 0x1b8c435833904d2 0x225c2028367006e 0x71c027887d114e 0x4434b86b70d0e))) (q (q (w 0xeac75b89ce809f 0x3abc018805f064e 0x272c46c86e10956 0x34c541855f0faa) (w 0x13c1bb8697048e 0x440a1886880bf 0x2a0c3f1805e8287 0x57202fccf70936)) (q (w 0x71e2558037003e 0x18840348c150b69 0x9a0dac1b503a2 0x9e0da886d139a) (w 0x74431083270411 0xf6c0138e7900d6 0x445b181631862 0x38420282ed0592))))) (q (q (q (q (w 0x50c0e3886f0a8e 0x1022013c05f009e 0x1bf42f681c50096 0x1cbc11882b70b4a) (w 0x83423582d705ba 0x25ec34b899b0876 0x9a025c0110672 0x1b40e540278142)) (q (w 0x14c29a8b930e2e 0x7f41d486f11e6a 0x3740668cfb14e2 0x3fc72882471152) (w 0x144541815f01a6 0x33dc013818d0d2e 0xea40e98b92809f 0xe7a028c0d30d2e))) (q (q (w 0x1440fb8ba70dc2 0x14d40368f35030a 0x7f41ab8dab00a6 0x3740668cfb14e2) (w 0x57c07f8e51048e 0x1462af86971506 0x14e23580310351 0x5044bd84fd0525)) (q (w 0x202c29387d3068a 0x2144370815300a6 0x33dc027805110ba 0x78c3f0404f804e) (w 0xb241ea40518fba 0x17e176886f10d6 0x1f741b381d905fd 0x1ae1b98625114e)))) (q (q (q (w 0x1b63048de91151 0x1ac02980d900a1 0x9c036805f05da 0x95c10d4051809e) (w 0x7c0ae840506ce 0xf1a02fc6e10956 0x1d6403485ed127e 0x147415681a50522)) (q (w 0x8143cc82b70386 0xda45408f3912f6 0xc40628865068a 0x4423582ed03ee) (w 0x14c40585350faa 0x21bc0fb855f05da 0x3643ea405380be 0x13c028805f00a6))) (q (q (w 0x21da013c0a1004e 0xdc451404f8002 0x7e2028c405031e 0x40278051150a) (w 0x4401381d70022 0x14e00087e880a3 0x22ba035c011041e 0x4403580a18002)) (q (w 0x231c44981e4818b 0x75c0628013019b 0x14601380510022 0x22bc02f8a8510c5) (w 0x9c084887714c6 0x40fd405f80a2 0x14602880270022 0x17a062c8850415)))))) (q (q (q (q (q (w 0x3140098027019a 0x17c1c681f700a2 0xb6198802c804f 0x40a028c2b314ed) (w 0x164462486690932 0x1442ae826b000e 0x9b4069869719e6 0x1e00882b30bd6)) (q (w 0x11d42b382311379 0x4cc0178b97081a 0x14403a80071702 0xacc2f5826d0e5e) (w 0xb434b8cf301a6 0x181c505402d8022 0x170c077402d805a 0x8c451089bd1222))) (q (q (w 0x10341ef84770e7e 0x66c0178b970812 0x1c5c03a8b810266 0xc4398872f000e) (w 0x34c15985eb04da 0x4434b8cf31506 0xb445480e1000f 0x18640398002805b)) (q (w 0xe5c60f89bd08ea 0x1bcc38d891911a6 0x17ac398872f0d12 0x442358031009a) (w 0x1bf4021813a8007 0xc84398872f0de6 0x17ac5eb82d90cca 0x2972017c04d0022)))) (q (q (q (w 0xc8448c866506ae 0x3a5c01780030c56 0xb425586970bd6 0x11ac0188179041e) (w 0x3872001c011004e 0x241dc85cd0642 0xc42358003076a 0x13434b80110bd6)) (q (w 0xe0708027005a 0x225c42b80e51719 0xe013802d0006 0xc9c3048ce50755) (w 0x2a0c757888d000e 0x1b842af84ab01c2 0x100c241801a800f 0x14dc2718a210c2e))) (q (q (w 0x2464469875d0c52 0x157c34b86890e62 0x3abc4ec401b809a 0x15d43328a8105ae) (w 0x6c315891906ae 0x11ac01886e10abe 0x1c25580110bd6 0x1a8c013800301c2)) (q (w 0x440008a848007 0x22bc00f828c800f 0x12ac00381f900d6 0xc0088001009e) (w 0x243928c708007 0x12c3978231076a 0x17ac68c803108d6 0x25ec102843b0186))))) (q (q (q (q (w 0x4144e580110672 0x231a003c0270006 0x11c02940098002 0x4400180070012) (w 0xc00088928007 0x42001c011000e 0xe01380031942 0x140c60f81470e7d)) (q (w 0x1f22003c1910a26 0xc0cc401b8002 0x7e0718d188007 0x22e2013c38d0329) (w 0x974434402d8002 0x12ac4b2402f912e 0x10e0df8cfe8063 0x228a023c00b0005))) (q (q (w 0x344681404b8002 0xacc001812d19ee 0xc02028c35f02da 0x17e08d83570162) (w 0x17c3f083371db5 0x135408d81210f46 0x1443f0405f8006 0x440eb805f10b6)) (q (w 0x8ec2d48e0880a3 0x11fc2a4804280bf 0xd5c1b38dac8087 0x33dc1bb826910aa) (w 0x12c035c89b0006 0x11c039c0110286 0x2bbc62280f2808f 0x216c08d8c7d1d22)))) (q (q (q (w 0x27c00184d5035a 0x11c028886f0fc2 0x472023c06300e6 0x3a021c6d50086) (w 0x440238003016a 0x14614d8854801f 0x228a035c06b10d1 0x1ce00880011b0a)) (q (w 0x37a472284351205 0x91c069800f0a5e 0xacc55080758d2e 0x3c01e80730b7a) (w 0x2d7204fc0110b7a 0x228c00685e5103e 0x2c6008800110ee 0x27c19489ff10a1))) (q (q (w 0x2c42de800f0a5e 0x2c403585bd001e 0x8d2035c5bd001e 0xca4036807f0b32) (w 0x442af809f19ee 0x16f400780730a5e 0x37bc64388d480e7 0x142058ca650a5e)) (q (w 0x27c001806b00e6 0x442de800f007a 0x14609587da801f 0x1d2035c0b504f9) (w 0x123c0068e890b7e 0x1ac00780110a5e 0x5c00186870432 0x26a039c011001e)))))))) (q (q (q (q (q (q (q (w 0x5e008800f002e 0x5c03982ed0161 0x5e008800300d6 0x1ae28b85050f29) (w 0x5e00b8ce30fb5 0x14a039c011007a 0x1d60fc804f1a0e 0x4542a383570129)) (q (w 0x135427e892d0f2a 0x25ec192843b06b2 0x7c19c899b10ae 0x12bc007800319ee) (w 0x164a00fc697002e 0x246446980f90c52 0xf6c04c83570ef6 0x3bdc4ab81150a8e))) (q (q (w 0x21444358ce309aa 0x11c0018cf7003e 0x5c0fb84af00e6 0x7e0088075001e) (w 0x7343f085eb0021 0x11a03ac01f001e 0x12bc00880750bd6 0x44744801f002e)) (q (w 0x3c680801f001e 0x7c77c801f0022 0x7e0088001001e 0x23ec0118aa305bd) (w 0x255c2bb81150a8e 0x67c00b800f0fba 0x32408740238006 0x67c00b80231a2e)))) (q (q (q (w 0x135403140238006 0x5c0018023008f 0x218a00fc01f00e6 0x44000801f0216) (w 0x3c62282de803f 0x5c001801f0236 0x6140648a888047 0x7c08d8e9102aa)) (q (w 0xb7a03ac0170006 0xcdc03a8c951936 0x46c007886b0fba 0x1cc00b8003003e) (w 0x24b419b8074812b 0x2540118e91120e 0x5c001801f0236 0xc039804700e6))) (q (q (w 0xe341d64047802e 0x1d602380170006 0x325416f821f00a9 0x7c007807300ea) (w 0x3a42007c0170006 0x5c00181ad0046 0x3e0078047003e 0xc26a803d00c5)) (q (w 0xe0088017001e 0xac3dd400f811a 0x18e42d940118006 0x2da00bc3270c2e) (w 0x2cc3ee401f8006 0x28941018ec08047 0x33dc1af81970eb6 0xcfc3f3403d8d2e))))) (q (q (q (q (w 0x1aea023cdf9072a 0x140439482850bd6 0x1704312806d0a16 0x14bc6f482a70ad6) (w 0x15a02ac6970abe 0x1e410d80850356 0x18e08b89bc80af 0x10433c8bf109a1)) (q (w 0x6f457482c105ce 0x4642168065055a 0x3a428684f103ba 0x1b600183530902) (w 0x1ce091807d0781 0x1ca03ac1730fd1 0x13c40b080e900da 0x1b600183530902))) (q (q (w 0x14fc4de801702dd 0x1204278806d0f92 0x5e001801106a6 0x77421682ad03fd) (w 0x14340b080e900e6 0xd4c00b80010f8e 0x5e001848109e2 0x1b6001806312f5)) (q (w 0x15aa03cccf70365 0x18c4bf407d8306 0x1a5c2af812900c7 0xdd43cc408d8006) (w 0x1f540398dd703ba 0x3a4278800502c2 0x25600183530902 0x86c19380590e45)))) (q (q (q (w 0x1edc255897b085a 0x120427880950a7e 0x1f2204ac00306a6 0x254001804f000a) (w 0x14434404f8002 0x13a04ac0030f76 0x1443a404f802e 0x5c02780998f8e)) (q (w 0x34fc10840178006 0xd4c28680750a5e 0xc00b80010902 0x4445848154809f) (w 0x136c074807303ba 0x13c4240835302c2 0x12bc24787c70abe 0x13e001804f002e))) (q (q (w 0x3c8c2f284810119 0x140008877095e 0x2b0c3e440758006 0x2fc00b800100ea) (w 0x13c04c8003009e 0x41401e40178006 0x231c0148052807b 0x61a01ec001007a)) (q (w 0x15ac2b785311562 0xf442e81f9090a 0x5c096819719ee 0x1f6459884ba807b) (w 0xa1c1fd404f8002 0x4027885d10c6 0xa3a01ec017007a 0x61c04e8d290e72)))))) (q (q (q (q (q (w 0x14342b5856f0a62 0xe545d0824301f6 0x4144a98b990442 0x18a027c19706be) (w 0xd4c28680030d2e 0x1fa2031c0030902 0x33dc03188c70052 0x1f2031c001002e)) (q (w 0x9fc05d80b90316 0x24412c803501e2 0x1f4c4fb85950c7e 0x12ac10d842d00b2) (w 0x4b4278848106a6 0xc34b8485002e 0xf4428800110c6 0x26ec083403d80c6))) (q (q (w 0x1d619380638006 0x1f634b848112f6 0x72010c02105c1 0x2b1464c401d867e) (w 0x19e42ca806900b2 0x12ac4fb842d0436 0xc278848106a6 0x15c445084e10d2e)) (q (w 0x21d40c5850f0abe 0x1f9c09686b9003a 0x2282046c03d002e 0x9644788cf90472) (w 0x86c02c80e90122 0xd4c255843f085a 0x232c00186d70902 0x7443a850f011a)))) (q (q (q (w 0x5c3f3812d0d72 0x5241734017807a 0x6f402e82c11112 0x444293842d010a) (w 0x1cc0c08c7503ba 0x13c424081610fd2 0x2ac65d85fd000a 0x2b0c0f98003002e)) (q (w 0x17f43b4802b1976 0x218a01ec003002e 0x32ec01e885b196e 0x17f405587690056) (w 0x1f2015c003002e 0xc29f80170bfa 0x32ec3e4403d8056 0xae00b802b007a))) (q (q (w 0x1ea41568019027d 0x28c0368ebf1b9a 0x17f409684f10902 0x66001850d032e) (w 0x1e6201ec00302f5 0x15bc048847b055a 0x1a5c0318a4b01fa 0x13c424080a310ee)) (q (w 0x17f401e81290156 0x64001855f002e 0x8200bc0170056 0x26da00cc00309e2) (w 0xe8c00c40218a1e 0xb8a015c0030902 0xc173405d8006 0x1f600184b280c7))))) (q (q (q (q (w 0xb82046c0030699 0xc07640998006 0x276001842e8137 0xafa04fc00309e1) (w 0xc16040b18006 0x2de001814c8167 0x184205cc0030bb1 0xc31a40bb8006)) (q (w 0x3160018640817f 0x31a066c0030c8d 0xc34540c78006 0x34e001872681a3) (w 0x1da206cc0030e75 0xc27c40dd8006 0x38e0018d7481c3 0x141a05ec0030179))) (q (q (w 0xc30740e58006 0x30600180c081db 0x10da077c0030621 0xc3a340f18006) (w 0x3e6001816681e7 0x1207dc0030901 0xc01240058006 0x1160018044804b)) (q (w 0x1ea083c00308c1 0xc03b407b8006 0x426001816080ef 0xd22085c00302d1) (w 0xc0ea410f8006 0x45e00181b88223 0x3ab208cc00302c9 0xc02d411d8006)))) (q (q (q (w 0xce001803280b7 0x432049c0030125 0xc074410d8006 0xe00180d481d3) (w 0x3ec3ee851b02dd 0x10433c8ac681ab 0x18403284d515ba 0x42403981dd010a)) (q (w 0x2b2a020c0fb013e 0x2d467488cb0daa 0x10400887cb07fe 0xc5c18c80d50376) (w 0x2cc02e8063064e 0x1cc0ee842d037a 0x5c04f80050212 0x1061a980fb0b7a))) (q (q (w 0x1d6c03685170c09 0x166448c862b0c52 0x43e486970f86 0x1f2407d8cf706be) (w 0x27c69b87c70002 0x1041a980170f7a 0x2db460289ee80bb 0x1b84255821b0122)) (q (w 0x43e4805d0f6e 0x16f404f8d370f8e 0x1043de835301f6 0x1b6c4fa405d802e) (w 0x1eec05a87c700c3 0x5c02087bd00ba 0x814192832e8083 0x52a02ec125098a))))))) (q (q (q (q (q (q (w 0x545d4800f04c6 0x39430b861f10e6 0x24843ad862708ba 0x2841af86971232) (w 0x1414b88ad10d6 0x64c05585950182 0x5c04f88a70f7a 0xa24413400f8082)) (q (w 0x3f43f088c10122 0x3ec1a9801901d2 0xcf40e04015800a 0x3ac4698919065a) (w 0x4020801480c7 0x54074886e802b 0x22fa00ac0050082 0x1ce1f9806581d2))) (q (q (w 0x10c4658ce90f95 0x22fc039825f0be2 0x54007825f0082 0x1400a825f10ea) (w 0x3a43e0400f801e 0x1aca007c041001e 0xd4c3ee851b00ea 0x4457869701f6)) (q (w 0x11640154015802e 0x5c04f80a3115e 0x5600b8015115a 0xae34e84e50d7d) (w 0x2464304806b00d9 0x1061af801719ee 0x12bc021c0fb06a6 0x8c43ae806680d7)))) (q (q (q (w 0x19e3ad86af0e62 0xd4c07d817d00a5 0x10fc01c81ec80e7 0x46477882a10152) (w 0x15141a980fb036e 0x1ac03988cb0daa 0xe600a83f30b7a 0x75c049851b00a5)) (q (w 0xd4c01c80650082 0x541f984af01f6 0xe0c05a80428073 0x10601c80150002) (w 0x3fc24780e90b2d 0xe402080611142 0x86a01cc015001e 0x12ac01880910502))) (q (q (w 0x146c00f87d48063 0xe41a980fb00da 0xc9c0e74041802a 0x3c020801900a6) (w 0x2fa00cc35301f6 0x2042bf8e0b006a 0x16457a84890452 0x10b404881370062)) (q (w 0x12ac0f585bd0436 0x6443a80650dc2 0x3c09680fb06a6 0x3e00a83f30072) (w 0x6600f806107fd 0x3e00a8039001e 0x5628b8bad00cd 0x2c3409a84930049))))) (q (q (q (q (w 0x17428b8d9702e2 0x2464469875b0c52 0x310403640258d2e 0xc600780fb06a6) (w 0x1a5c3ad805d11a5 0x40308860806b 0x3c42b803110c6 0x2e14141400f802e)) (q (w 0xae419681e10e2a 0x22b200bc92b0832 0x12c45040318142 0x10604d81228073) (w 0x15a021c01b0f8d 0x49c03e404b86a6 0x1660f4814b062e 0x27c06981090245))) (q (q (w 0x105202ec00f01f6 0x17405887c7015e 0x162032c00f00b6 0xd4c07e80651976) (w 0xe34007810b017a 0x15c02e804280b3 0x340c985e50ae2 0x42c07d8687016a)) (q (w 0x172008c011001e 0x42c07d87c70096 0x1840ef404b801e 0x12c1d1805700ba) (w 0x3ec2cc80590022 0x4600780450216 0x4fc03483530859 0xc9c07d839b0512)))) (q (q (q (w 0x11408780c90216 0x86a008c011001e 0x12e25580b703e2 0xcc02e81510f6d) (w 0x3c085832700b6 0x32ac02140338022 0x2540c987c10f8e 0x21da021c00f017a)) (q (w 0x292c00080598ae2 0x15c02e804310ea 0x12c435803310d2 0x3c07d810b06a6) (w 0x32ec02c40438022 0x21ac02187b71496 0x15c02e804b10d2 0x3c08580fb06a6))) (q (q (w 0x62007c0330022 0x3e00780330022 0x383c00380831acd 0x2372003c35f0f56) (w 0xfc28980d70092 0x2832008c03f0196 0x53c0838213042a 0x76c06489c90132)) (q (w 0x289421c83270c4e 0x1abc4bd89190dc6 0x1a5c286812b1bf6 0xd7c67b81050d6e) (w 0x33dc003800f022a 0x184a003c079020a 0x337432f83790f26 0xd7c28c802b02d6)))))) (q (q (q (q (q (w 0x37f438287188033 0x199c249824b023a 0x129425686a502ee 0x25743ca40338796) (w 0xcc00c87dc807f 0xd7c45488a50bda 0x37fc01f4019801e 0x1c00c88568067)) (q (w 0x47c3e9400799ee 0x41467b804f10b2 0x8c42b4019801e 0x1c0828cf70032) (w 0x23c01d8040800f 0xfa405280a7029e 0x11bc3d382ad033a 0x1f9c287856f0ffe))) (q (q (w 0x1f9a00cc7c7022a 0x1c45680190322 0x8e28787fe8033 0xfa40ce8021029d) (w 0x24ac1e88a288043 0xcac19d83991742 0x1ae4637853118ae 0x4b40cb89590fce)) (q (w 0x22dc456835f0032 0x33dc00388611186 0x3644364007801e 0x21d400cc00f10d6) (w 0x3e43754007800e 0x257408080e11842 0x2ed4014869712f6 0xec0708b8a8077)))) (q (q (q (w 0xa434b897b0202 0xc74083814a8077 0x48c04d80c70132 0x1434103403f8222) (w 0xc03b803f064e 0x3c35b805b004e 0x15bc2988186804f 0x26428680c90ad6)) (q (w 0x5641ca8107064e 0x9c093830106ae 0x114176804d0162 0x8043ee4027800e) (w 0x10e0078041914a 0x1e9a00cc019004e 0xf2c3f380230042 0x1f1c08d88b710ea))) (q (q (w 0x1ae400e4021801e 0x22b4010812d0fce 0x1e003801910ea 0x21a444b887900a1) (w 0x62c0084007800e 0xd1c04381748023 0xe3406c810c8033 0x234a00ec00f000e)) (q (w 0x25fc01d810101c2 0x8667b86970a1a 0x33dc45980290fbd 0xa40104023801e) (w 0xe3428680231316 0x76003801d19ee 0x3c07880d910b1 0x3c0208007003a))))) (q (q (q (q (w 0x21e400887da803b 0x7404a8897113a 0x1b9a008c007071a 0x25ec3ce83270346) (w 0x1f6c28a84ab1bae 0x1c44b801110aa 0x14545214011803a 0x22dc00287c70fce)) (q (w 0x1c008800f115a 0x17a41e580ee800f 0x762f480ee8023 0x21b43db8a430fa9) (w 0x8e0078a6e8043 0x8c0088b5112f5 0x1434010850d0156 0x3c003817f01ba))) (q (q (w 0xf2010c3cf0a52 0x1c010802382fe 0x152010cac3000f 0x12bc03f4027808a) (w 0x9e67b8027001e 0x2144655832910dd 0x15c2013c52f004e 0x9c43a8861008a)) (q (w 0x1eaa013c021000e 0x2c41ee40299986 0xf600782ca8077 0xf463a83dd0fc1) (w 0x2ac29782110162 0x214401d886e807b 0x1c297803d10da 0x84013800f0156)))) (q (q (q (w 0x1f1c74d800c8043 0x2602013c00f000a 0x3c05888b106ce 0x12bc03f8cab01b2) (w 0x9c59880e7001e 0x8c01080070a5e 0x2c438040218042 0x841118006804f)) (q (w 0x2ac6ab403b801e 0x64c07f803b115a 0xf60038021095e 0x2cfa020c021079d) (w 0x2ac4538041004e 0xf442b803b115a 0x92003c021000e 0x269c48c862b0c7a))) (q (q (w 0x22cc440855f0b7a 0x1efc07988b706be 0x3c08680071132 0x22c400580068043) (w 0x3c44c87bf0042 0x117400a80348017 0xd7c49086130186 0x1a5c45988810abe)) (q (w 0x21b200ac00f000e 0x3c0038015003e 0x199c6cb8592802b 0xe644be82f9025e) (w 0x1c2af8ba104de 0x184c490845d06be 0x35243ef40218d2e 0x2e007800b06be))))))))) (q (q (q (q (q (q (w 0x21b437081a7022d 0x1c00a88b10016 0x2b445b400b801e 0x81c28d87de802b) (w 0xc02d803f064e 0x1efc00786b700ee 0x3c44c800b10b2 0xc04587de8007)) (q (w 0x6409a4025801e 0x1c43d6851b01b6 0x6140d787df0f42 0x9443681ef0bd6) (w 0x2c42c86971102 0x6600780070006 0x27541cc875b07ad 0x3b417f80f506ae))) (q (q (w 0x2c434b88b306ce 0xc5ef80191162 0x3c0058859008a 0xc01b886c8007) (w 0x22c444c800b10b2 0x226400a800f0032 0x1a001c00f000e 0xe001800b816a)) (q (w 0x5636d817f0171 0xc45b8019800e 0x2bbc17a4003801e 0x68408a80d102ae) (w 0x9e003802589aa 0xca01ac3570065 0xc01bc0070abe 0xda01dc35f113a)))) (q (q (q (w 0xd5c03e4037913a 0xefc0018113006e 0x1c2af80270076 0x2db4014403799ee) (w 0x2b43e34029806e 0x1c0148089004e 0xa401380948053 0xde00f8006804f)) (q (w 0x9e01380290f6e 0x37c5d58145019d 0x164c248802b0b22 0x844ae801700c6) (w 0x1174003855f1a92 0x33dc48c860911a6 0xc5c586970eb6 0xc2f6835f004e))) (q (q (w 0x37fc02f8d7e802f 0x157c67b8a1d0066 0x1a5c213804d000e 0xd2010c00f12ba) (w 0x84093807d0fae 0xc003855f0116 0x5e0138017009a 0x1f52010ccf70361)) (q (w 0xdc00b80030402 0x9c1618868802f 0xa600b889d10f2 0xa4015c38d005d) (w 0x5c34380070abe 0x1a414482248053 0x3d4022813d0732 0xd9c17f83570606))))) (q (q (q (q (w 0x14244bd402f8162 0x25c08187db04a2 0x227443c802f1136 0x21a4213804517be) (w 0xc013815b0d2e 0x3c00b802910aa 0x1c2af80170056 0x1ae409f40038d0e)) (q (w 0xc0968046802f 0x21d2013c35f004e 0x2b40018027006e 0x4b400b4027800e) (w 0x31410b8874802f 0xc0038027015a 0x7c1288ad08007 0x2c00187db000e))) (q (q (w 0x21d2005c2170007 0x1c001800b003e 0x143e340038032 0xf2c03d400590ea) (w 0x3c01688b6800f 0xc00d400b8006 0x1e00380528033 0xc005820100a5)) (q (w 0x46008800a8037 0x228400880250061 0x46001801b0f8e 0x277401081311a91) (w 0x7e400480530312 0x4400585910bce 0x3dc38c40098006 0x1ae4037813901c6)))) (q (q (q (w 0x17a41e58df9002e 0x44096800910c2 0x26005859119ee 0x2400585e70019) (w 0x24486800a8023 0x36402140098022 0xb400c8039004a 0x32005c00f0006)) (q (w 0x16f400580011cb6 0x14a005c003001e 0x2e001800b0116 0x2446580cd0071) (w 0x232a006c0030016 0x2c3e380030176 0x2acc3f340098012 0x26005800d0012))) (q (q (w 0x12ec0c88c3f03e9 0x231c0128031172a 0xc02980191146 0xc67b8b5d16b6) (w 0x2d74003400b801e 0xc45c8cf70016 0xc7254007801e 0x1e0008007001e)) (q (w 0x1f9c19f851518d1 0x22fc45b81c90062 0xc45088cb0012 0x1a9a005c007001e) (w 0x1c005848f0a1a 0x4c45f400b801e 0x2c45688cb0012 0x72003c003000e)))))) (q (q (w 0x2ac46088b916b6 0x28c0078003000e 0x28a004c007013a 0x54003400b813a) (w 0x2c0018009115e 0x8043f44007800e 0x3c00188cb1172 0x6dc04683a68013)) (q (w 0x21d425586d706f6 0x2e0048001000e 0x14005841b1141 0x2400087e70a36) (w 0x28c43b4001800e 0xc0038001013a 0xc01180008007 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h58 h59 h62 h64 h78 h79 h92 h100 h106 h120 h123 h188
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,(R u36 Z1830 36),Z2688⟩,⟨⟨(R Z189 u100 100),Z4087,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1168 85),Z2046,(R u121 Z2974 121)⟩,⟨Z528,(R (R Z1390 u92 92) u123 123),(R u62 Z2332 62),Z3415⟩,⟨(R u79 Z775 79),(R u79 Z1595 79),Z2481,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4018 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),(R u101 Z1892 101),(R u120 Z2792 120)⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,(R u120 Z1221 120),(R u42 Z2124 42),(R u121 Z3143 121)⟩,⟨Z554,(R u85 Z1490 85),(R (R Z2379 u78 78) u126 126),Z3498⟩,⟨(R u79 Z810 79),Z1647,Z2551,Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u101 Z1933 101),Z2858⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),Z2205,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z592,Z1517,(R u79 Z2412 79),Z3598⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),Z2604,Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨(R u42 Z475 42),(R Z1335 u92 92),(R (R Z2275 u100 100) u106 106),(R u120 Z3310 120)⟩,⟨(R (R Z644 u5 5) u15 15),Z1562,Z2437,Z3753⟩,⟨Z934,(R u36 Z1773 36),(R Z2645 u123 123),(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4001,(R u1 Z11 1),(R u1 Z11 1)⟩,Z988,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4092,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R u120 Z2057 120),Z3090⟩,⟨(R Z538 u15 15),Z1447,(R u62 Z2339 62),Z3425⟩,⟨Z789,(R u79 Z1599 79),Z2485,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4024 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R u101 Z1898 101),Z2823⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,Z1225,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨Z558,Z1501,Z2383,Z3506⟩,⟨Z820,(R Z1655 u92 92),(R (R Z2563 u58 58) u178 178),Z3917⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u120 Z2895 120)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R u121 Z1280 121),(R Z2217 u123 123),(R Z3260 u123 123)⟩,⟨Z604,Z1521,Z2416,Z3613⟩,⟨(R Z904 u20 20),(R u36 Z1725 36),(R (R Z2615 u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u42 Z479 42),Z1339,(R u37 Z2284 37),Z3319⟩,⟨Z683,(R Z1577 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3767⟩,⟨Z955,Z1791,(R u36 Z2650 36),(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,Z4098,Z333,Z333⟩,Z1213,(R u57 (R u42 Z2070 42) 57),(R (R Z3102 u92 92) u123 123)⟩,⟨(R u79 Z543 79),(R u21 Z1458 21),(R u62 Z2343 62),Z3443⟩,⟨Z793,Z1620,(R u57 Z2490 57),Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,Z2188,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z567,(R u62 Z1507 62),Z2390,Z3524⟩,⟨Z830,Z1659,Z2588,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),Z1958,(R u120 Z2906 120)⟩,⟨Z465,Z1296,(R Z2222 u123 123),Z3296⟩,⟨Z613,(R (R Z1550 u78 78) u126 126),(R u79 Z2421 79),Z3663⟩,⟨Z922,(R u42 Z1729 42),(R (R Z2620 u59 59) u179 179),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4073,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1143 21),(R u36 Z2016 36),(R u121 Z2934 121)⟩,⟨(R (R Z507 u78 78) u106 106),Z1358,(R Z2299 u173 173),Z3325⟩,⟨(R Z695 u142 142),Z1584,Z2467,Z3794⟩,⟨Z967,(R Z1812 u100 100),(R u120 Z2674 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1036 u92 92),(R u37 (R Z1888 u5 5) 37),(R u62 Z2770 62)⟩,⟨⟨(R Z349 u69 69),Z4125,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1217 120),(R u57 Z2083 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z547,(R u85 Z1482 85),(R u42 Z2347 42),Z3488⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u37 Z1911 37),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u62 Z1513 62),(R Z2406 u15 15),Z3550⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),Z2592,Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u120 Z2910 120)⟩,⟨Z471,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2268,Z3300⟩,⟨(R Z617 u92 92),Z1554,(R u79 Z2427 79),Z3689⟩,⟨Z926,(R (R Z1762 u100 100) u106 106),Z2639,(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,(R u85 Z1157 85),Z2026,(R u121 Z2942 121)⟩,⟨Z516,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3351⟩,⟨(R u79 Z771 79),Z1588,Z2475,Z3817⟩,⟨Z971,(R u36 Z1821 36),(R u120 Z2680 120),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,Z983,(R u36 Z1831 36),(R u120 Z2691 120)⟩,⟨⟨(R Z190 u100 100),Z4088,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1169 85),(R u120 Z2051 120),(R u121 Z2976 121)⟩,⟨Z532,(R (R Z1391 u92 92) u123 123),Z2333,Z3420⟩,⟨(R u79 Z776 79),(R u79 Z1596 79),Z2482,Z3825⟩⟩,⟨⟨⟨Z35,(R Z4019 u20 20),Z35,Z35⟩,(R Z1041 u92 92),(R u101 Z1894 101),(R u120 Z2795 120)⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,Z1222,(R u42 Z2135 42),(R u121 Z3144 121)⟩,⟨(R u79 Z555 79),(R u85 Z1493 85),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3500⟩,⟨(R u79 Z811 79),Z1648,Z2557,Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),Z2207,Z3247⟩,⟨Z593,(R u62 Z1518 62),Z2413,Z3608⟩,⟨Z883,Z1712,Z2606,Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨Z476,(R Z1336 u92 92),Z2276,(R Z3313 u126 126)⟩,⟨(R (R Z669 u69 69) u78 78),Z1566,Z2439,Z3755⟩,⟨Z936,(R u36 Z1774 36),(R Z2646 u123 123),(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4002,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1016,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z289,Z4093,Z289,Z289⟩,Z1190,(R Z2059 u100 100),(R Z3099 u123 123)⟩,⟨(R u79 Z539 79),(R u21 Z1449 21),(R u42 Z2340 42),Z3427⟩,⟨Z790,Z1601,Z2486,Z3895⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4025 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),Z2824⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1226 120),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u62 Z3168 62)⟩,⟨Z562,Z1503,Z2385,Z3517⟩,⟨Z821,Z1656,(R (R Z2565 u58 58) u178 178),(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R u120 Z2900 120)⟩,⟨⟨Z460,Z4166,Z460,Z460⟩,Z1282,(R Z2219 u123 123),(R Z3262 u123 123)⟩,⟨Z606,Z1527,(R u79 Z2417 79),Z3644⟩,⟨(R Z906 u20 20),(R u42 (R u36 Z1726 36) 42),(R (R Z2616 u59 59) u179 179),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4070,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u121 Z2931 121)⟩,⟨Z480,(R Z1340 u92 92),(R u37 Z2287 37),Z3321⟩,⟨Z684,Z1580,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩,⟨Z956,Z1808,(R u36 Z2655 36),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1027,(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z334 79),Z4101,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1214,(R u57 (R u42 Z2074 42) 57),(R (R Z3103 u92 92) u123 123)⟩,⟨(R u79 Z544 79),(R u21 Z1461 21),Z2344,Z3445⟩,⟨Z794,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2511,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4029 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1239 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z570,(R u62 Z1510 62),Z2394,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2589,Z3923⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R u120 Z2907 120)⟩,⟨(R u42 Z466 42),Z1305,Z2255,Z3297⟩,⟨(R Z614 u92 92),(R (R Z1551 u78 78) u126 126),(R u79 Z2424 79),Z3665⟩,⟨Z923,(R u42 Z1732 42),Z2626,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4074,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1144 21),Z2020,(R u121 Z2939 121)⟩,⟨(R (R Z510 u78 78) u106 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3326⟩,⟨(R Z696 u142 142),(R u79 Z1585 79),Z2468,Z3810⟩,⟨Z968,(R Z1813 u100 100),Z2675,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),(R u101 Z1889 101),(R u62 Z2771 62)⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,(R u120 Z1218 120),(R u121 Z2102 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z548,(R u85 Z1484 85),(R u62 (R u42 Z2348 42) 62),Z3491⟩,⟨(R Z801 u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2545,Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),(R u37 Z1913 37),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),Z2198,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1514,(R Z2408 u15 15),Z3551⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2593,Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u120 Z2911 120)⟩,⟨(R u42 Z472 42),(R (R Z1313 u58 58) u154 154),(R (R Z2270 u100 100) u106 106),(R u120 Z3307 120)⟩,⟨Z618,Z1557,(R u79 Z2428 79),Z3690⟩,⟨Z927,Z1765,(R Z2641 u123 123),(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,(R u85 Z1159 85),(R u36 Z2029 36),(R u121 Z2943 121)⟩,⟨Z520,Z1378,(R u101 Z2317 101),Z3352⟩,⟨(R u79 Z772 79),(R u79 Z1589 79),Z2476,Z3820⟩,⟨Z972,(R u36 Z1822 36),Z2682,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z984,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2700⟩,⟨⟨Z247,Z4089,Z247,Z247⟩,(R u85 Z1170 85),Z2052,(R u121 Z2981 121)⟩,⟨(R Z533 u15 15),(R (R Z1392 u92 92) u123 123),(R u62 (R u42 Z2335 42) 62),Z3422⟩,⟨Z777,Z1597,Z2483,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4020 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R Z2804 u126 126)⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,(R u120 Z1223 120),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u79 Z556 79),Z1496,(R (R (R Z2381 u78 78) u106 106) u126 126),Z3501⟩,⟨(R u79 Z812 79),(R Z1653 u92 92),Z2560,Z3913⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u21 Z1079 21),(R u101 Z1936 101),(R u120 Z2890 120)⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),Z2211,(R Z3258 u123 123)⟩,⟨Z595,(R u62 Z1519 62),Z2414,Z3609⟩,⟨Z901,(R u42 (R u36 Z1723 36) 42),Z2610,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨(R u42 Z477 42),(R Z1337 u92 92),(R u37 Z2278 37),Z3317⟩,⟨Z674,Z1571,Z2444,Z3756⟩,⟨Z953,(R u36 Z1775 36),Z2647,(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4094,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1196,Z2064,(R (R Z3100 u92 92) u123 123)⟩,⟨Z541,(R u21 Z1452 21),(R u62 (R u42 Z2341 42) 62),Z3428⟩,⟨Z791,Z1606,Z2487,(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4026 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R Z2827 u56 56)⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1227 120),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u62 Z3178 62)⟩,⟨Z565,(R u62 Z1504 62),Z2387,Z3519⟩,⟨Z822,(R Z1657 u92 92),(R (R Z2566 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1085 21),(R u101 Z1940 101),(R u120 Z2901 120)⟩,⟨Z462,Z1288,(R Z2220 u123 123),(R Z3263 u123 123)⟩,⟨Z609,Z1537,(R u79 Z2418 79),Z3649⟩,⟨Z920,(R u42 (R u36 Z1727 36) 42),(R (R Z2618 u59 59) u179 179),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4071,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨Z488,Z1341,(R u37 Z2290 37),Z3322⟩,⟨Z690,(R u79 Z1582 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773⟩,⟨(R Z957 u20 20),Z1809,(R u36 Z2661 36),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,(R u37 Z1880 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z335 79),Z4102,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1215 120),(R u57 Z2076 57),Z3105⟩,⟨(R u79 Z545 79),(R Z1470 u157 157),(R u62 Z2345 62),Z3449⟩,⟨Z795,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4031 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z576,Z1511,Z2399,Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),Z2590,Z3924⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u120 Z2908 120)⟩,⟨(R u42 Z469 42),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2256,(R u120 Z3298 120)⟩,⟨(R Z615 u92 92),(R (R Z1552 u78 78) u126 126),Z2425,Z3668⟩,⟨Z924,Z1757,Z2630,(R Z3946 u78 78)⟩⟩,⟨⟨⟨Z172,Z4076,Z172,Z172⟩,(R Z1154 u151 151),(R u36 Z2022 36),(R u121 Z2940 121)⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3327⟩,⟨(R Z697 u142 142),Z1586,Z2469,Z3813⟩,⟨Z969,(R Z1814 u100 100),Z2677,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨Z372,Z4127,Z372,Z372⟩,Z1219,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R u62 Z2349 62),Z3495⟩,⟨(R u79 Z808 79),Z1636,Z2547,Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1915 37),Z2849⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,Z2201,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u62 Z1515 62),Z2409,Z3557⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2594,Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨Z473,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2271 u100 100) u106 106),(R u120 Z3308 120)⟩,⟨(R (R Z640 u5 5) u15 15),Z1558,Z2429,Z3694⟩,⟨Z929,(R u36 Z1770 36),(R Z2642 u123 123),(R Z3952 u78 78)⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,(R u85 Z1166 85),(R Z2035 u56 56),(R u121 Z2944 121)⟩,⟨Z521,Z1384,Z2329,Z3380⟩,⟨(R u79 Z773 79),(R u79 Z1591 79),Z2478,Z3821⟩,⟨Z980,(R u36 Z1825 36),(R u120 Z2684 120),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4000,(R u1 Z10 1),(R u1 Z10 1)⟩,Z985,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z261,Z4090,Z261,Z261⟩,(R u85 Z1171 85),(R u120 Z2053 120),Z3052⟩,⟨(R Z534 u15 15),(R Z1393 u123 123),(R u42 Z2336 42),Z3424⟩,⟨Z788,(R u79 Z1598 79),Z2484,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4021 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R u101 Z1896 101),Z2806⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R u120 Z1224 120),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R Z3155 u126 126)⟩,⟨(R u79 Z557 79),Z1500,Z2382,Z3505⟩,⟨(R u79 Z813 79),(R Z1654 u92 92),(R (R Z2562 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R u120 Z2894 120)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R u121 Z1277 121),Z2214,(R Z3259 u123 123)⟩,⟨Z598,(R u62 Z1520 62),(R u79 Z2415 79),Z3612⟩,⟨Z903,(R u36 Z1724 36),Z2613,Z3937⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨(R u42 Z478 42),(R Z1338 u92 92),(R u37 Z2281 37),Z3318⟩,⟨Z677,(R Z1574 u15 15),Z2450,Z3757⟩,⟨Z954,Z1785,Z2649,(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z331 79),Z4097,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1205 u20 20) u56 56),(R u57 (R u42 Z2067 42) 57),(R (R Z3101 u92 92) u123 123)⟩,⟨Z542,(R u21 Z1456 21),(R u42 Z2342 42),Z3430⟩,⟨Z792,Z1609,Z2488,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4027 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1228 120),Z2170,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z566,Z1506,Z2388,Z3521⟩,⟨Z823,(R Z1658 u92 92),(R (R Z2567 u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1086 21),(R u101 Z1941 101),(R u120 Z2902 120)⟩,⟨(R u42 Z463 42),Z1294,(R Z2221 u123 123),(R u120 Z3295 120)⟩,⟨(R Z612 u92 92),(R (R Z1549 u78 78) u126 126),Z2420,Z3661⟩,⟨Z921,(R u36 Z1728 36),(R (R Z2619 u59 59) u179 179),(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4072,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1142 21),Z2011,(R u121 Z2933 121)⟩,⟨Z499,Z1353,(R u37 Z2291 37),Z3323⟩,⟨(R Z694 u142 142),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774⟩,⟨(R Z959 u20 20),Z1811,(R (R Z2669 u20 20) u56 56),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u37 Z1885 37),Z2753⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1216,(R u57 Z2080 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z546,(R u85 Z1475 85),(R u62 (R u42 Z2346 42) 62),Z3473⟩,⟨Z796,(R (R Z1630 u64 64) u160 160),Z2537,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4033 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R u120 Z2839 120)⟩,⟨⟨(R Z429 u137 137),Z4145,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨(R (R Z587 u44 44) u140 140),Z1512,(R Z2404 u15 15),Z3546⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),Z2591,Z3925⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u120 Z2909 120)⟩,⟨Z470,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2259,(R u120 Z3299 120)⟩,⟨(R Z616 u92 92),Z1553,(R u79 Z2426 79),Z3670⟩,⟨Z925,(R (R Z1760 u100 100) u106 106),Z2636,(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z175,Z4078,Z175,Z175⟩,(R u85 Z1156 85),(R u36 Z2024 36),(R u121 Z2941 121)⟩,⟨Z515,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3328⟩,⟨(R u79 Z760 79),(R u79 Z1587 79),Z2472,Z3816⟩,⟨Z970,(R u36 Z1819 36),(R u120 Z2678 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4017 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨Z386,Z4128,Z386,Z386⟩,Z1220,(R Z2112 u106 106),(R u57 Z3118 57)⟩,⟨(R u79 Z551 79),(R u85 Z1488 85),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3496⟩,⟨(R u79 Z809 79),Z1641,Z2548,Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u101 Z1932 101),Z2850⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),Z2203,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u62 Z1516 62),Z2411,Z3560⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),Z2600,Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨(R u42 Z474 42),Z1331,(R (R Z2273 u100 100) u106 106),Z3309⟩,⟨(R (R Z642 u5 5) u15 15),Z1560,Z2435,Z3752⟩,⟨Z931,(R u36 Z1771 36),(R Z2644 u123 123),(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R u85 Z1167 85),(R u120 Z2045 120),(R (R u121 Z2945 121) u123 123)⟩,⟨Z522,(R (R Z1389 u92 92) u123 123),(R u42 Z2330 42),Z3412⟩,⟨(R u79 Z774 79),Z1592,Z2479,Z3823⟩,⟨Z981,(R u36 Z1828 36),(R u120 Z2686 120),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
