import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2722615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 1044928033423917192) (lf 7449731143) (lf 137454121795762)) (node (node (lf 110512261243017) (lf 138552693194836) (lf 110512261243017) (lf 110512261243017)) (lf 12148170899) (lf 14564384979) (lf 3326217)) (node (lf 117110136348821) (lf 17114325179) (lf 6376054815) (lf 3539285)) (node (lf 10551960966121102983182) (lf 47833655336967) (lf 136904835899593) (lf 3539327))) (node (node (node (lf 2483134469) (lf 15302197348) (lf 2483134469) (lf 2483134469)) (lf 4094009381) (lf 5436465225) (lf 16980599003)) (node (node (lf 113809185431687) (lf 16913358972) (lf 113809185431687) (lf 113809185431687)) (lf 103366241058964) (lf 977398781112287384) (lf 3309861)) (node (lf 1302675) (lf 17248542897) (lf 140202699514015) (lf 3514795)) (node (lf 2214830097) (lf 12101532530700077023240) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 1728595) (lf 1139548160517701820)) (node (lf 1220755) (lf 1548349) (lf 6241869853) (lf 3424565)) (node (lf 14563942553) (lf 811075) (lf 1859683) (lf 3375473)) (node (lf 1351717) (lf 1794253) (lf 909391) (lf 86871887822876))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (lf 8781505959783715618958) (lf 12544200348022960848916) (lf 141304291885304)) (node (lf 46732801122309) (lf 12685058205) (lf 139103053766813) (lf 3408201)) (node (lf 1286173) (lf 117111747322053) (lf 1062975421309026468) (lf 3539321)) (node (lf 1026919682631049348) (lf 7315496973) (lf 1657385143260282928) (lf 11275583518)))) (node (node (node (node (lf 286739) (lf 15301640227) (lf 286739) (lf 286739)) (lf 876591) (lf 14027448519) (lf 140754200363224)) (node (node (lf 86321394720901) (lf 15772336214) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 999917878962176198) (lf 3178773)) (node (lf 7822230220957885309074) (lf 12819226783) (lf 69825364451415) (lf 3473751)) (node (lf 10805829775) (lf 5839052807) (lf 136355080077512) (lf 11275468816))) (node (node (node (lf 10000343173) (lf 16912810108) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 663629) (lf 2072701)) (node (node (lf 927837190414786694) (lf 139654620758136) (lf 927837190414786694) (lf 927837190414786694)) (lf 12752142502) (lf 6376104027) (lf 3326247)) (node (lf 14429708423) (lf 17248526497) (lf 1144036915530023070) (lf 3424613)) (node (lf 10805829789) (lf 119310502109321) (lf 8389501005) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 14228676692) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 6107619411) (lf 1720444884832075838)) (node (lf 1220629) (lf 33538661785629) (lf 6241820749) (lf 3178813)) (node (lf 1269787) (lf 1859779) (lf 59930430971973) (lf 3482023)) (node (lf 10773348923200854310916) (lf 1925327) (lf 8523735119) (lf 10469531676))) (node (node (node (lf 92919001325703) (lf 117661166649416) (lf 92919001325703) (lf 92919001325703)) (lf 1369121227842879504) (lf 121510330671253) (lf 3252619)) (node (lf 117108257235091) (lf 16980091037) (lf 139103053652125) (lf 3162443)) (node (lf 85837127663781805736230924) (lf 117111478853765) (lf 1612345847780524070) (lf 3391869)) (node (lf 96218610196615) (lf 14027432077) (lf 1007699) (lf 109961766567966)))) (node (node (node (node (lf 1597573) (lf 16912449571) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 14966972615) (lf 140754200363224)) (node (node (lf 112710479126669) (lf 15301697636) (lf 112710479126669) (lf 112710479126669)) (lf 4094074901) (lf 136903762043081) (lf 3473689)) (node (lf 1253523) (lf 12819226783) (lf 69825364418591) (lf 3277149)) (node (lf 12819095695) (lf 927851487757353094) (lf 893035) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 5436416017) (lf 1711436586065690684)) (node (lf 97316510998665) (lf 4228358203) (lf 104576584825608357357961242) (lf 3309867)) (node (lf 1253401) (lf 140750240579744) (lf 6376005665) (lf 3359079)) (node (lf 10805813401) (lf 7969930299079227113608) (lf 110016824868412175078228012) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 15302418532) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 14295916691) (lf 1153061709118554302)) (node (lf 46732801122323) (lf 11658617006051033448476) (lf 6241755165) (lf 3350935)) (node (lf 102815008792731) (lf 55531042054213) (lf 13134550210374361710628) (lf 3391859)) (node (lf 99517145063557) (lf 1679437) (lf 131407344681134) (lf 117658213859356))) (node (node (node (lf 92918464454789) (lf 136352864600136) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 990909030104334484) (lf 3416479)) (node (lf 86321931657349) (lf 139100905906333) (lf 1135028616763637916) (lf 3293515)) (node (lf 121508719730829) (lf 125908377182341) (lf 7047258185) (lf 3506557)) (node (lf 92919941079177) (lf 14832738445) (lf 679987) (lf 10604077086)))) (node (node (node (node (lf 106662426886276) (lf 1597608) (lf 106662426886276) (lf 106662426886276)) (lf 1417261) (lf 14966972559) (lf 8389615675)) (node (node (lf 918828892453707908) (lf 139653278580836) (lf 918828892453707908) (lf 918828892453707908)) (lf 103915996881045) (lf 119311307448473) (lf 3522845)) (node (lf 14429708441) (lf 12819341489) (lf 140202699612319) (lf 3408225)) (node (lf 2214846493) (lf 57729259987013) (lf 1941739) (lf 15771762704))) (node (node (node (lf 13221798021) (lf 12080472116) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 114912791199944) (lf 141304224522429)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 9224371956933029675162) (lf 3244337)) (node (lf 2214797321) (lf 1597507) (lf 193520355475488) (lf 3506535)) (node (lf 303139) (lf 8560262142083443753096) (lf 1067481769849749676) (lf 15771828248))) (node (node (node (lf 40133315338247) (lf 1925315) (lf 40133315338247) (lf 40133315338247)) (lf 11745419407) (lf 1744981) (lf 141304359002361)) (node (lf 46730922074117) (lf 103916399665309) (lf 68725718491165) (lf 3342661)) (node (lf 102815008776339) (lf 55531042021381) (lf 130307497435301) (lf 3424633)) (node (lf 125905692565637) (lf 6241755205) (lf 7315726385) (lf 136349911810076))) (node (node (node (lf 110512261111941) (lf 125358553464916) (lf 110512261111941) (lf 110512261111941)) (lf 1466419) (lf 188022797295698) (lf 3547567)) (node (lf 117108257235077) (lf 69823216607263) (lf 8523604059) (lf 3391829)) (node (lf 8117414157133615939724) (lf 1630279) (lf 8121032805) (lf 3408255)) (node (lf 128104984289445) (lf 5436465223) (lf 2056371) (lf 139648580960286))))) (node (node (node (node (node (lf 155653) (lf 13422362659) (lf 155653) (lf 155653)) (lf 1044931881915957384) (lf 7449862223) (lf 2039929)) (node (node (lf 6198790635083801870468) (lf 139652204838996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532083) (lf 14967054551) (lf 3178765)) (node (lf 117110136283269) (lf 1564847) (lf 8523604047) (lf 3359063)) (node (lf 10551960982613844549658) (lf 4899528711) (lf 136904835899561) (lf 83572547584016))) (node (node (node (lf 4630683653) (lf 1376363) (lf 4630683653) (lf 4630683653)) (lf 3020201997) (lf 663631) (lf 16980598971)) (node (node (lf 96217938927759) (lf 17046683755) (lf 96217938927759) (lf 96217938927759)) (lf 1564851) (lf 1117012018962432152) (lf 3326245)) (node (lf 14429708435) (lf 17248542881) (lf 1144036915530088654) (lf 3539297)) (node (lf 2214797329) (lf 12101532530700077006856) (lf 8389501029) (lf 86871619387416))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (lf 4228259887) (lf 5839167571) (lf 1153060608667254972)) (node (lf 10403094675) (lf 33539064504349) (lf 68725718605909) (lf 3506485)) (node (lf 14563877001) (lf 1614019) (lf 827491) (lf 3408241)) (node (lf 55528894341157) (lf 1925325) (lf 909359) (lf 10469269532))) (node (node (node (lf 9740205138888510980100) (lf 17046683715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450033) (lf 1531274456545656852) (lf 3162371)) (node (lf 83418980732527781374738436) (lf 16980091061) (lf 139103053717709) (lf 3424585)) (node (lf 33537319477269) (lf 125907840344261) (lf 1062977070777794724) (lf 3187075)) (node (lf 1368103) (lf 14027432133) (lf 1657385142991847472) (lf 98966650126366)))) (node (node (node (node (lf 9518817198302440767492) (lf 876579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483363) (lf 14966989007) (lf 17181909224)) (node (node (lf 95117487743109) (lf 136353804124246) (lf 95117487743109) (lf 95117487743109)) (lf 4094074931) (lf 119311441764553) (lf 3375385)) (node (lf 7822230218758660702340) (lf 17114325167) (lf 52232909938719) (lf 3490135)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 136355080077480) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 17047027838) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 5436448785) (lf 68727732019261)) (node (node (lf 927837191354310790) (lf 139654889193596) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120606745) (lf 6241869907) (lf 3162411)) (node (lf 1761439) (lf 17248428193) (lf 1144036915261587614) (lf 3457381)) (node (lf 10805829785) (lf 128107668971721) (lf 8389500973) (lf 10201096216))) (node (node (node (lf 1171591) (lf 14362001475) (lf 1171591) (lf 1171591)) (lf 4228243471) (lf 5839151123) (lf 1720444884831944766)) (node (lf 29138736029715) (lf 68723570810925) (lf 8389369941) (lf 3244351)) (node (lf 50029859676187) (lf 1613893) (lf 59930162274341) (lf 3506545)) (node (lf 99517413531813) (lf 1794243) (lf 8523735087) (lf 13087506460))) (node (node (node (lf 110511187370119) (lf 125357748158536) (lf 110511187370119) (lf 110511187370119)) (lf 11879702697) (lf 990910679573217476) (lf 3293443)) (node (lf 99516339626131) (lf 103915996946589) (lf 1135028616763703500) (lf 3195211)) (node (lf 121506572230797) (lf 125907571875973) (lf 1908841) (lf 3416479)) (node (lf 11342766215) (lf 14832738501) (lf 1007667) (lf 116558836432926)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 16040714439) (lf 2056315)) (node (node (lf 95118293049477) (lf 15772450916) (lf 95118293049477) (lf 95118293049477)) (lf 3557072917) (lf 119311441666201) (lf 3522841)) (node (lf 14429659283) (lf 17114325167) (lf 105785658223678075989245982) (lf 3211615)) (node (lf 8191210140627843104910) (lf 963880284776317062) (lf 909419) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 663569) (lf 1711436586065559612)) (node (lf 6493974569610265067656) (lf 8254890043) (lf 14967087323) (lf 3326251)) (node (lf 18143619751945) (lf 1153025970829394080) (lf 6241787937) (lf 3408231)) (node (lf 10805813393) (lf 8560226109437932765320) (lf 139104127590605) (lf 117657945423896))) (node (node (node (lf 1630343) (lf 876611) (lf 1630343) (lf 1630343)) (lf 11879702671) (lf 14698602707) (lf 1153061709118423230)) (node (lf 29139004497941) (lf 12685107381) (lf 8389369885) (lf 3547567)) (node (lf 120407194837147) (lf 46734143692805) (lf 13134568226422339960868) (lf 3252619)) (node (lf 125906229469349) (lf 5436448837) (lf 7449976937) (lf 125354795368476))) (node (node (node (lf 110510650499205) (lf 138551887888456) (lf 110510650499205) (lf 110510650499205)) (lf 11879686289) (lf 990910679573102740) (lf 3449251)) (node (lf 99516339658901) (lf 9298010295745849426076) (lf 1135028616360984732) (lf 3342667)) (node (lf 6936696433977169445004) (lf 7822338331541218279556) (lf 991337) (lf 3539325)) (node (lf 128104447402149) (lf 15906480269) (lf 1666398938913718322) (lf 15771877406)))) (node (node (node (node (lf 1089541) (lf 13423149128) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 16040714383) (lf 8523833435)) (node (node (lf 43432789811215) (lf 16643981419) (lf 43432789811215) (lf 43432789811215)) (lf 103366241173668) (lf 136903762026649) (lf 3522847)) (node (lf 1253511) (lf 12819341473) (lf 140202699579599) (lf 3440993)) (node (lf 2214846489) (lf 57729796874309) (lf 1958123) (lf 136349106503696))) (node (node (node (lf 7231862348606289805445) (lf 15772057652) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 114912791199888) (lf 1153060609606910172)) (node (lf 7674638256168252850312) (lf 16845873339) (lf 1810525) (lf 3326257)) (node (lf 1261025489527668744) (lf 565315) (lf 1585318752055590944) (lf 3309933)) (node (lf 319523) (lf 12175328519692063703106) (lf 1135037413930401964) (lf 136349643374616))) (node (node (node (lf 40133852209159) (lf 16643981379) (lf 40133852209159) (lf 40133852209159)) (lf 16040452263) (lf 1531274456545771588) (lf 17249067261)) (node (lf 46732801155093) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 120409073901723) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3449251)) (node (lf 125906229436549) (lf 7315497029) (lf 7315529777) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 14227955796) (lf 92919001391241) (lf 92919001391241)) (lf 3557187603) (lf 188022327492678) (lf 3383707)) (node (lf 117110136316053) (lf 1432179320012783646) (lf 6376087583) (lf 3424597)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 7047258185) (lf 3441023)) (node (lf 128104447385737) (lf 6376005711) (lf 1859795) (lf 1376291))))) (node (node (node (node (node (lf 286725) (lf 14227767331) (lf 286725) (lf 286725)) (lf 1044931881915941000) (lf 7449731087) (lf 25233924200)) (node (node (lf 1155085) (lf 125358687682646) (lf 1155085) (lf 1155085)) (lf 1466515) (lf 14564384967) (lf 3326221)) (node (lf 6641530511650192507012) (lf 1564831) (lf 6375989279) (lf 3408215)) (node (lf 10551960982613844549646) (lf 5839118407) (lf 128108474212521) (lf 85771570872336))) (node (node (node (lf 4630814725) (lf 1925288) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 5436448841) (lf 17114816731)) (node (node (lf 113810124972175) (lf 17047576702) (lf 113810124972175) (lf 113810124972175)) (lf 1466535) (lf 1117012018828214424) (lf 3227943)) (node (lf 1761427) (lf 12685025441) (lf 1004422578034032798) (lf 3375461)) (node (lf 10625473221738958618640) (lf 119310502125765) (lf 7315693645) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 13423370312) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 6107603027) (lf 2089087)) (node (lf 14161191059) (lf 68723570860085) (lf 51133398294557) (lf 3522869)) (node (lf 119307817394325) (lf 1630403) (lf 128658163130562) (lf 3441009)) (node (lf 55528894275589) (lf 1695939) (lf 8523735119) (lf 11275567132))) (node (node (node (lf 92918464454791) (lf 17047249022) (lf 92918464454791) (lf 92918464454791)) (lf 3288719377) (lf 121510599237829) (lf 3187075)) (node (lf 86321931657363) (lf 12684992669) (lf 121510330736797) (lf 3457353)) (node (lf 85835946946058649289785356) (lf 112713432342661) (lf 1612349146718289990) (lf 3219847)) (node (lf 1324083581831888902) (lf 14832771277) (lf 1657384043480219696) (lf 10603749406)))) (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 16040730831) (lf 17181909208)) (node (node (lf 112709673787525) (lf 138552827412566) (lf 112709673787525) (lf 112709673787525)) (lf 29140480991253) (lf 136903762043093) (lf 3408153)) (node (lf 7822230220957885309060) (lf 17114325151) (lf 69825364451359) (lf 3539287)) (node (lf 10671579279) (lf 118211393167559) (lf 128108407095464) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 663625) (lf 68726792364093)) (node (lf 1187857) (lf 20938948632) (lf 6376087635) (lf 3195179)) (node (lf 1761415) (lf 104466222547104) (lf 6376104017) (lf 3506533)) (node (lf 10805829777) (lf 128107668906121) (lf 68726792429645) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 14430150867) (lf 1720444884026638398)) (node (lf 46730922074131) (lf 68723570810909) (lf 6241820701) (lf 3277119)) (node (lf 10404369013426501148690) (lf 46734412161093) (lf 13134568226422340206660) (lf 3539313)) (node (lf 95119098552453) (lf 1925339) (lf 140203773255855) (lf 109961632350236))) (node (node (node (lf 110512261111943) (lf 13422649416) (lf 110512261111943) (lf 110512261111943)) (lf 11879702673) (lf 990910679573217428) (lf 3326211)) (node (lf 117108525670547) (lf 139100905971885) (lf 995415378645057692) (lf 3244363)) (node (lf 121506840682645) (lf 125908377247941) (lf 860261) (lf 3441021)) (node (lf 95668787273862) (lf 15906480325) (lf 811091) (lf 117658348077086)))) (node (node (node (node (lf 1597575) (lf 12080971828) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 13893165199) (lf 8523849851)) (node (node (lf 774704907479523460) (lf 136354743648356) (lf 774704907479523460) (lf 774704907479523460)) (lf 33538661720085) (lf 136903762043033) (lf 3326235)) (node (lf 10671562887) (lf 17114325151) (lf 140202699612375) (lf 3318163)) (node (lf 1318945) (lf 963883583311200390) (lf 876643) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 114912858284177) (lf 14020088513050138345532)) (node (lf 7674566190327676371080) (lf 4228341787) (lf 14832853147) (lf 3178801)) (node (lf 2214797333) (lf 140750240481440) (lf 193520355475536) (lf 3424615)) (node (lf 10805780625) (lf 8560262138234951729288) (lf 139104127590573) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 14430134419) (lf 1153061708313116862)) (node (lf 46731190542357) (lf 12685107357) (lf 68725718556749) (lf 3178821)) (node (lf 102814874558611) (lf 55530236715013) (lf 130307766132901) (lf 3375481)) (node (lf 125905424130181) (lf 6241787981) (lf 7449976913) (lf 10469859356))) (node (node (node (lf 92919001325701) (lf 139651399532616) (lf 92919001325701) (lf 92919001325701)) (lf 11879653521) (lf 1761367) (lf 3482023)) (node (lf 117108525703317) (lf 1564735) (lf 1826911) (lf 3359055)) (node (lf 8117288054694580748428) (lf 8412634141899923931268) (lf 860233) (lf 3359103)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 2056419) (lf 136350046027806)))) (node (node (node (node (lf 2483101701) (lf 14228455508) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 8781650092566125265038) (lf 8523833403)) (node (node (lf 9961593105863934074886) (lf 16644923512) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103366241173652) (lf 136903761928345) (lf 3326241)) (node (lf 14429659271) (lf 17248542909) (lf 122609976598687) (lf 3473761)) (node (lf 2214846481) (lf 12101532530700077023300) (lf 1925347) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 114912791167120) (lf 1153060609606910140)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 6241869909) (lf 3375413)) (node (lf 10805780629) (lf 581699) (lf 193520355377184) (lf 3342701)) (node (lf 417827) (lf 1695949) (lf 1957999) (lf 138548666662936))) (node (node (node (lf 13745036271621) (lf 16644595832) (lf 13745036271621) (lf 13745036271621)) (lf 16040583343) (lf 1531274456545771540) (lf 17249067257)) (node (lf 46731190509573) (lf 139100906021021) (lf 139103053766869) (lf 3227975)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3473785)) (node (lf 810742502202318980) (lf 5167947789) (lf 1657385143260479568) (lf 139648446742556))) (node (node (node (lf 110511187435657) (lf 15772319828) (lf 110511187435657) (lf 110511187435657)) (lf 1482931) (lf 188022797295686) (lf 3178761)) (node (lf 99516339626117) (lf 1564859) (lf 6376054863) (lf 3473749)) (node (lf 8117414157133615890572) (lf 5302198343) (lf 66527500738633) (lf 3473791)) (node (lf 792726454291169416) (lf 7449747535) (lf 1859763) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 385059) (lf 100949364644900102929432590) (lf 141303956185305)) (node (node (lf 9887797121270329483268) (lf 14362173526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 14430134471) (lf 3293455)) (node (lf 7822122132367603810436) (lf 2089151) (lf 8523603999) (lf 3424599)) (node (lf 10805829787) (lf 5302181895) (lf 136904835670185) (lf 86871082516496))) (node (node (node (lf 9463472261) (lf 16644374648) (lf 9463472261) (lf 9463472261)) (lf 7315234829) (lf 5436448841) (lf 17114816699)) (node (node (lf 113811198713999) (lf 138555109113976) (lf 113811198713999) (lf 113811198713999)) (lf 1564839) (lf 1794139) (lf 3309863)) (node (lf 1302663) (lf 17248526513) (lf 1144036915530088606) (lf 3391845)) (node (lf 88521357631633) (lf 128107668906183) (lf 7315693613) (lf 11275534360))) (node (node (node (lf 9597689991) (lf 14227767363) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 5704933395) (lf 1720444884832075870)) (node (lf 1269907) (lf 68723570860061) (lf 68725718605853) (lf 3211577)) (node (lf 972865490711117960) (lf 1728707) (lf 1876069) (lf 3457393)) (node (lf 10773132750418740527108) (lf 1794255) (lf 8523735087) (lf 98966515908636))) (node (node (node (lf 110510650499207) (lf 116561655005256) (lf 110510650499207) (lf 110510650499207)) (lf 3288702993) (lf 121510599237781) (lf 3227907)) (node (lf 99516071190675) (lf 16980091053) (lf 139103053717661) (lf 3490121)) (node (lf 85837127663781805736280084) (lf 125908377215173) (lf 1612349146718289958) (lf 3375485)) (node (lf 11745435815) (lf 15906513101) (lf 1007715) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 16643981347) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 14027448463) (lf 16712007896)) (node (node (lf 95118293082253) (lf 139652339056726) (lf 95118293082253) (lf 95118293082253)) (lf 4094074917) (lf 119311441764505) (lf 3424537)) (node (lf 10671562899) (lf 140200551866527) (lf 69825364418639) (lf 3391835)) (node (lf 12819095707) (lf 118210990497927) (lf 1925227) (lf 109960827043856))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 5436416017) (lf 1711436586065690716)) (node (lf 26940249612297) (lf 1531963) (lf 6376087579) (lf 3244331)) (node (lf 963857191877623942) (lf 140750240579760) (lf 6376103969) (lf 3539301)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 68726792429613) (lf 109961363914776))) (node (node (node (lf 13355835527) (lf 15301640259) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 14698586323) (lf 1153061709118554334)) (node (lf 46731190509587) (lf 68723570745373) (lf 8389369933) (lf 3309887)) (node (lf 87421711769747) (lf 55530505183301) (lf 13134568226422340206628) (lf 3359091)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 139654017663182) (lf 116558702215196))) (node (node (node (lf 84122371432581) (lf 15772221512) (lf 84122371432581) (lf 84122371432581)) (lf 11879686313) (lf 972894631594852500) (lf 3350935)) (node (lf 117110136283283) (lf 139100905971869) (lf 1135028616763703452) (lf 3260747)) (node (lf 121506572181645) (lf 117111747289221) (lf 8121032805) (lf 3473789)) (node (lf 97318121824421) (lf 15906611405) (lf 811059) (lf 125354929586206)))) (node (node (node (node (lf 1597587) (lf 1376323) (lf 1597587) (lf 1597587)) (lf 128655344124076) (lf 16040845519) (lf 8389615707)) (node (node (lf 918828891648401540) (lf 138553766936676) (lf 918828891648401540) (lf 918828891648401540)) (lf 11363464594523139899412) (lf 136903762026697) (lf 3391773)) (node (lf 1302681) (lf 140200551768223) (lf 122610245099679) (lf 3375457)) (node (lf 18144022470681) (lf 1646665) (lf 1007723) (lf 9664552976))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 114912724066449) (lf 1711436585126035516)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 16846119067) (lf 3211569)) (node (lf 1677893641) (lf 140750106263712) (lf 1585318752055590944) (lf 3457383)) (node (lf 725166411895472272) (lf 8560262142083443769480) (lf 139104127393965) (lf 10201423896))) (node (node (node (lf 13745036271623) (lf 1597547) (lf 13745036271623) (lf 13745036271623)) (lf 12819226791) (lf 14698569875) (lf 1148555359906676926)) (node (lf 29138736029701) (lf 16980091067) (lf 68725718556701) (lf 3227973)) (node (lf 120407060603027) (lf 55531042086981) (lf 128108474179749) (lf 3408249)) (node (lf 125906229502117) (lf 7315529805) (lf 7315726417) (lf 15771861020))) (node (node (node (lf 110511187370117) (lf 117661971955796) (lf 110511187370117) (lf 110511187370117)) (lf 797232803100295312) (lf 1540282755446358086) (lf 3514795)) (node (lf 99516071190661) (lf 69823216705567) (lf 6376087639) (lf 3375445)) (node (lf 8117414157133615939732) (lf 8412670172895966150788) (lf 8121032777) (lf 3383707)) (node (lf 97318121808009) (lf 1695823) (lf 2056403) (lf 138549069316126)))) (node (node (node (node (lf 4630585349) (lf 14362673238) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 1712209) (lf 17114833147)) (node (node (lf 87420906365063) (lf 16912449643) (lf 87420906365063) (lf 87420906365063)) (lf 99517749035156) (lf 1117012018962530504) (lf 3227941)) (node (lf 1761433) (lf 12819243169) (lf 140202699579551) (lf 3490145)) (node (lf 2214830105) (lf 12101532526851584983048) (lf 2056427) (lf 139647641436176))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 114912656949392) (lf 1153060609606779068)) (node (lf 1812111379) (lf 9224227824150620029082) (lf 8389369947) (lf 3391797)) (node (lf 14563877013) (lf 680003) (lf 193520221159456) (lf 3285391)) (node (lf 811043) (lf 1679555) (lf 1040495) (lf 139648178307096))) (node (node (node (lf 40133852209157) (lf 16912449603) (lf 40133852209157) (lf 40133852209157)) (lf 16040452239) (lf 1531270608053633044) (lf 17249050873)) (node (lf 46732801187861) (lf 12685058221) (lf 121510733455517) (lf 3375433)) (node (lf 981886983952621714) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3506553)) (node (lf 1026915284316102788) (lf 7315628109) (lf 1657385143260479536) (lf 10603487262))) (node (node (node (lf 110512261177481) (lf 136353669906516) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 1540282755446358086) (lf 3227913)) (node (lf 117108525670533) (lf 12819325087) (lf 8523604055) (lf 3490133)) (node (lf 1302559) (lf 5839069255) (lf 8121032777) (lf 3506559)) (node (lf 1044931881915957412) (lf 6375989319) (lf 1728691) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da456c3ab0871 0x13f423b48af86fe 0x1d6c38d48b1870a 0x744150468f8d1e) (w 0x185432548b381fa 0x22de2218478916b 0x22e631785e908b5 0x19cc33a876d0dfa)) (q (w 0x15ec2a987290e56 0x85a45dc5a306a2 0x192a180c3010616 0x1dac39348bd8bd2) (w 0x11f2460c743117f 0x146c24448c38a02 0x231e3bb8702918b 0x1dac3b448c98dbe))) (q (q (w 0x18bc466c7191197 0x133c468c539119f 0x97c05448d38b5a 0x23562df86488153) (w 0x5d40be82b902bd 0x235e2fb846c8573 0x117246cc61f0c75 0x1ddc3ba48db8886)) (q (w 0x6246fc76711bb 0x11ba470c10f022a 0x239608188e386d2 0x177431788cb0e85) (w 0x23a632c88d891cf 0x23ae17f8309042d 0x20ca476c5430ac9 0x23be41e8831092e)))) (q (q (q (w 0x23c624d849d10cd 0x23c4438849910fd 0x1ebc24b87b091e3 0x1a5a479c8f10f76) (w 0x20ca34bc7190ed6 0x1d5247ac8310932 0x18fa47bc7750eee 0x11b247cc61f0cb6)) (q (w 0x1ddc37b48fb81f6 0x1d3c2f948fd8e06 0x197c455474f8cf6 0x1d9437548ff8cba) (w 0x240e17188f89203 0x1dd4482c7770e2d 0x1822484c53d120f 0x1c5c29e46098cb2))) (q (q (w 0x24362b985e29217 0x243e33b871f0a79 0x23fc453865b1151 0x1cdc3a487089223) (w 0x24562c386109227 0x1be248bc5ed0aa1 0x246e38c89198ed6 0x1c0a48ec5850ab5)) (q (w 0x1c6429f4905920a 0x11da48fc6f90ce2 0x1c8438f4921920a 0x248e30a86468e3f) (w 0x191a492c75b0df5 0xd8423549278bd2 0x24ae30f863c9253 0x1f3a496c1b10f81))))) (q (q (q (q (w 0x85a497c7c701f6 0x16fc326493184de 0x24d63bb87409267 0x161c30749378e62) (w 0x210407d88829273 0x1ac438a86f09277 0xa7249ec20d0776 0x6249fc0ef0502)) (q (w 0x17ac14b4941871e 0x2516171863e9287 0x251e0d5830d0669 0x1ace106866f0d65) (w 0xb8c0e58301065d 0x252e31182169293 0x24bc07980f51065 0x2536273846c925f))) (q (q (w 0xeda4a7c27d0539 0x85a1f1c3b507c6 0x1dac35f49518452 0x217642e80188d7f) (w 0x254e39587490df9 0x11ca4aac55108be 0x255e1b084e501da 0xa724acc5790f69)) (q (w 0x15b4473495b85de 0x257630a85a30b7e 0x11c24afc91f08c5 0x1c8437f49618bfe) (w 0x259632c860a92c7 0x25024b3c4cb0f79 0x16843214941868a 0x25ae3ad875892d3)))) (q (q (q (w 0x1cc24b6c9190ead 0x25be39287318eee 0x12e24b8c61b0c95 0x1ac410649738c42) (w 0x1dd649a87748d63 0x19d43ae49358c92 0x115c0ab84b88ceb 0x115e4b6860482af)) (q (w 0x25d60d880f3028d 0x44c3f3c7e70031 0x1fb24bbc119023a 0x23864bb884d11c2) (w 0x256a4bbc4d302d1 0x44400c495b84fa 0xcda4bcc8650236 0x1db24bdc1b105d2))) (q (q (w 0x168c31b497d8eb6 0x2606269863292ff 0x18ca4c1c0890165 0x197444149858976) (w 0x26260788146930f 0x157a4c5c3ed0b75 0x125c307498d86ce 0x1c1e3ad8706931f)) (q (w 0x264e23b89918ef6 0x1c6c4cac75b0dc5 0x14f44ccc3a1132f 0x267630f864e9337) (w 0x16ea4cfc7530ccd 0x26862ad855f046a 0x16ec11782350409 0x269617682169347)))))) (q (q (q (q (q (w 0x26924d3c4bb08e1 0x267c37642db85b6 0x14d24cfc3bb0016 0x233431948cf919e) (w 0x1bb24d4c53f134b 0x179c2a749ab8ea6 0x26be13e829e935b 0x1b824d8c4ff08ed)) (q (w 0xe744d9c6f90ed6 0x54c27084b8936b 0x26e62d9855a936f 0xb7616e82f1042d) (w 0x19b24ddc9070c95 0x1d8c374466d8cde 0x262a337c3bb0d06 0x1574102855f045e))) (q (q (w 0x17b42a6468383a6 0x1be4393845b1317 0x1c7c29a47278ce2 0x1c2a4dfc77f137b) (w 0x3ac4ad470b8e42 0x270e07e895a9383 0x11724e2c6150c5d 0x14fa4e3c4cd01be)) (q (w 0x248429c49c9919a 0x272e48d85389243 0x236a4e6c42d0a7d 0x269429c49cf81b6) (w 0x274e482853893a3 0x1b9a4eac627042d 0x19e434946e78e42 0xcd417288ea8d27)))) (q (q (q (w 0x14f2390c1a9066e 0xd4422d49d78866 0x276e06a87c693b3 0x11724eec9250ed9) (w 0x1bfc4efc6330bd2 0x1b0c33986770eda 0x199c00546c18d82 0x1bec22e46678cd2)) (q (w 0x23f44d846698ce6 0xcba339c44308ba 0x18ca361c257049e 0x168c43546fb8582) (w 0x20c41a8883693c3 0x279613e829a93c7 0x5e24f3c5a31041 0x19e436249e982a2))) (q (q (w 0x1b1613a832c8cf3 0x14fa4f5c1d713c9 0x10b41ce49ed932e 0x1abe357820c93df) (w 0x18bc4f8c9dd08b9 0x27d62f4862e93e7 0x27de37b876708ba 0xeea4fcc5e70a99)) (q (w 0xb4c10b46ed8dda 0x27f6170894e93f7 0xb6617582d9042d 0x1da422d85e90c65) (w 0x1d1a175c6710df2 0x280638e89ff8e92 0x195a501c53f0bca 0x265c1ce4a0589ea))))) (q (q (q (q (w 0x15ec504c53f140f 0xe72505c42d06a2 0x12e2506c3510af6 0x283e312851902a6) (w 0xa72508c8bf0dc1 0x8c414e4a13806a 0x285e32f860a942b 0x1a4450cc7490dc9)) (q (w 0x276e06d89da9437 0x287621684330f1d 0x118a50fc08902f9 0x1572510c6710df2) (w 0x198c0054a238b6a 0xc1419646638cca 0x2896266845c8ccb 0x14e2513c4cd0a71))) (q (q (w 0xc1c3284a29833e 0x27562cf89d49457 0xcb2516c6131409 0x1c0c23d4a2f835a) (w 0x19ee22e86f70cf6 0x1942518c283057d 0x110c4d84a338c3e 0x28de1b8855e946b)) (q (w 0x18ba33bc6770ee1 0x195a338c6710ed2 0x6cc0be4769862a 0x28ee0a781769473) (w 0x14f251ec08f0171 0x20aa51fc47d120a 0x183a520c81f09fe 0x13343394a43891a)))) (q (q (q (w 0x1bc05a467381be 0x291e24d860e948b 0x2ec05983e90871 0x133448f89c69493) (w 0x6540a3491f8886 0x293636082969497 0x293e166819913a1 0x18c2528c5a30c5d)) (q (w 0x1c4a529c5ab0596 0x144e28983bb1202 0x51a389c0891489 0x292a480c49d0102) (w 0x1dc45284a4580ea 0x27ee16f89fa9497 0x295632387750bbd 0x1c9252bc44d08dd))) (q (q (w 0x9640554a598eee 0x24d649a85de84b3 0x159252dc4891069 0x297e23d8a5d8bda) (w 0xcd4198826d13f5 0x298e26b88da94c3 0xc02532c0c1020d 0x299e198833704e6)) (q (w 0x1b943a4870908f5 0x29a621883a08dcb 0x191a535c0a30175 0x135c22e4a6d8b7e) (w 0x191c3ba85e294df 0x29ce3ad877a94e3 0x29d6007800d025d 0xe8a53bc08f02f9))))))) (q (q (q (q (q (q (w 0x25f43944a799366 0x284e50989e494f7 0x245c22f4a7d84fa 0x49442e4a7f86a2) (w 0x22dc47e845c9503 0xb8c45089fa9507 0xb541728216950b 0x2a26349813a950f)) (q (w 0x18ca545c5810c1d 0x77c14d49f193e2 0x4ea546c21104fe 0x2a3e1d08a1b9436) (w 0xa82548c76b0e65 0xd442e4a938382 0x9f414e89e50182 0x2a5e119817c952b))) (q (q (w 0x17262e485cb1279 0x177c2e5c75b0e89 0x78c2b34a998e6a 0x2a6654c85669537) (w 0x19ee221837f0cf5 0x150c2df85a31531 0xcdc1818a869533 0x179c2b24a9d866a)) (q (w 0x1ca63ad8728953f 0x59a550c9530a99 0x29cc39a4aa38296 0x29c630a8a7094e7) (w 0x1be239bc7490e6d 0x1dc4c446f99522 0x2a962d186309523 0x1b8a395c7490e55)))) (q (q (q (w 0x93c19a46e38b96 0xb7c4fd88eb0e93 0xcdc13988ea954f 0x28c1304aa98662) (w 0x27ec55388eb04da 0xa72553caa905be 0x12ec064863f0bf2 0x1d62555c45b08be)) (q (w 0x25f6302863312fa 0x231c3aa4aad8c2a 0x2ac6302847d155f 0x23dc3024ab386fe) (w 0x18145578478956b 0x85a55cc443156f 0x54415f4abb85fa 0x26464c888b6957b))) (q (q (w 0x22d255fc3070551 0xac1504ac1956a 0x3245494ac38052 0x18144b6845c958b) (w 0x166431e88a092db 0xcdc11482170b3e 0x1c0a563ca8513ca 0xd4423d855114b2)) (q (w 0x2542381c54306fe 0x2abc302495184a2 0x2abe07d846e94b3 0xa6a535c32714d5) (w 0x2b2e2ae8ac98bfa 0xa7a566c4310745 0xfcc04c4acf8bfa 0x19b6336800a95a3))))) (q (q (q (q (w 0x2b4e18187490551 0x18ca56ac09f0175 0x76c14f4ad789ae 0x2b6e12d82a895b3) (w 0x2b7630f83130ca2 0x16fc2f186e30741 0x150c2b34adf8862 0x1d1c33a860495c3)) (q (w 0x1d1e50a829e8ceb 0x18122e5c5cb0eb1 0x16fc2ef47598eae 0x2a4e1608a92942b) (w 0x15a2571c5bd0cad 0x18f2572c37f0a86 0x1902573c5a10c26 0xb6a574c5a10c26))) (q (q (w 0xaa2575c27d15ba 0x29cc3264aed80a2 0x1cd63ad873495df 0x27523adc4310f05) (w 0xb5c10b4af184aa 0x37c5374af385ce 0x83c10982f295eb 0x2bcc12a8a3285e7)) (q (w 0x2a0e2218a8295ef 0x18da57cc02d08dd 0x1a6a33bc6ff0cee 0x26ac36b469b8da6) (w 0x26ae1ae86ff8776 0x158257dc5a30b52 0xd4444b4afd8bea 0x144445a4aff90e6)))) (q (q (q (w 0x2a620d80a89603 0x173a026c04d04b1 0xd141ca42598b36 0x173e2cd85d0872b) (w 0x15121c8c3450721 0xd0c1bb45458692 0xdce1a1837286ef 0xe4a1bac34306e9)) (q (w 0x16642dc4393868a 0x16ee2cc85ba8b73 0x7922d8c5910b61 0xcec1af41e58376) (w 0xd7619d835c86bf 0x71a1c5c33d0715 0xcec1ad41c78372 0x7260dc81c886b7))) (q (q (w 0x2b922e8c1af0e25 0x16644d147138ae2 0x2aa60d68aa89347 0x293a54cc56d1531) (w 0xc9c57b4a4f89a6 0x2bde2c88afa95cb 0x2a9a2e4c5930b91 0x15d456f4aa7835a)) (q (w 0x2e335800a95bf 0x832335c6ab0419 0x1ba41dd420d8d5a 0x1ab637583ba8d57) (w 0xeea374c6ef0775 0x1bcc1dd46eb8de2 0x101e37a84068777 0x17ca258c70f0961)))))) (q (q (q (q (q (w 0x1ddc20345f38ea2 0x12c63b584b0880f 0x1a622f9c76b0be5 0x1d8c33546998da6) (w 0x1aae3b186aa8cd7 0x1ab2106c7650419 0x1d4c33f46ad8eca 0x1a7e3a9869e8cff)) (q (w 0x1b5a352c7530d49 0x1d4c36e46d38ea6 0x1b7639f86e88daf 0x2a343c7150d0d) (w 0x1c54375400b8e2a 0x1a8e36886a28dd3 0x1aa234ac6d10d29 0x1b4434046a98da2))) (q (q (w 0x1a1636886848d03 0x1aea34ec6d10d39 0x216400c46bb8da2 0xf161e280188da3) (w 0x621a3c3470031 0x200400c43438686 0x1bbe42b80188dd7 0x6219cc3390031)) (q (w 0xd2400c4345868a 0xefe1df80188693 0x621e5c3cb0031 0x214400c46f19032) (w 0x1bd642280188de7 0x62387c8490031 0x219400c471590c2 0x1d4642680188e7f)))) (q (q (q (w 0x623a9c7ad0031 0x1e3400c4763905e 0x663e580188ecb 0xf3a00bc017079d) (w 0x541e740118022 0xf3e2bb8ab2802b 0x2bda3b5c31915c9 0x160c34147778676)) (q (w 0x1c0e2b887028d07 0xa7c3a3802b03bd 0x5400b885c83bf 0xee23a3c89d0022) (w 0x4441a1478d86d6 0x44442e47ad8236 0x37c33d47cb8236 0x206611c863e9003))) (q (q (w 0xa0414f482f8b72 0xdfc418484583a6 0x112c1c086669093 0x21d2426c47908fa) (w 0xed2428c89906a2 0x44408d87ad068a 0x21660e8829e90af 0x15fc435486184fa)) (q (w 0x20bc31d48658af2 0x23ec2288342905f 0xfb441748fb88e6 0x4443784ab388d6) (w 0x1d8a57bc11b15cb 0x179257dc11b0222 0x2bc22e5c6050b96 0x194c32a8af18456))))) (q (q (q (q (w 0x147c18683350662 0x2c16395854e9607 0x1dac583c30b0669 0x9cc55d4b0995e6) (w 0x2aee19b833104da 0x11c2585c3030669 0x2c241984b0d8696 0x9fc01a829a9613)) (q (w 0x1b541ad4a8d951a 0x153c2f3862e961f 0x267a588c8bf1196 0x118a4cfc447088a) (w 0x10b41d14b1381aa 0x133406a895e962b 0x27b64f683a2962f 0x17b415081c10aa1))) (q (q (w 0x2c66231845b0192 0x2c6258dc2350b71 0x252a58cc919117e 0x252e321863f045e) (w 0x194a58ec48d0c19 0x2a3414e4b1f8c3e 0x9b410b4a8d84fe 0x13e44b84b2184e6)) (q (w 0x108c21483ba9647 0x2c9e075870e964b 0x14e2594c5a50bb9 0x13d43274b2b89f6) (w 0x114c4db4b2d8b7a 0x1d324dbc6210a2e 0x2a345904b2f8d26 0x1ba439d85b0951b)))) (q (q (q (w 0x2cc609587f48e77 0x2cce25e84f90a71 0x1fe259ac4bb12d1 0x2caa59bc305060e) (w 0xfbc2dc4b2b897a 0x237445e845c9673 0x14e438c87171232 0x2cf628a87469677)) (q (w 0x2cfe5198b1f082e 0x147c5a0c30d163d 0x9cc04c4b438cb6 0x2d1e01c8374968b) (w 0x18fa5a4c10108d9 0xe344624b4b87de 0x24a62718928918b 0x2d362a185bf0ac9))) (q (q (w 0x2ba62ee8ae90c8d 0x24f25a7c0890179 0x14d42e2861d0992 0x2d46591864d0c96) (w 0x2d4e04480730179 0x2b525aac65b163d 0x16842ee4ad580ce 0x2d66214853e96af)) (q (w 0x177217bc2f70c95 0x20225adc5910b26 0x2d760dc81bf0a9e 0x1e1a5afc1c113c9) (w 0x1cfa5b0c1b30352 0x168c2a64b63825a 0xcec1a0884f10be 0x165c318889e96cb)))))))) (q (q (q (q (q (q (q (w 0x18545524b678b22 0x2dae440887916d3 0x19ac168c6c905a1 0x1acc59242b38566) (w 0xcb418386608d93 0x132c5884b6d866e 0xc1c32b4b6f8b46 0x18bc2cb82b296e3)) (q (w 0x165c31742b38c6e 0x2dd6245846c96e7 0xb1c5bbc6190c65 0x2d4c56a885c96f3) (w 0x2a060968a8095ab 0x2dee12182450c91 0x2df619f833b08b5 0x153a5bfc65b1255))) (q (q (w 0x49438a4b818b2a 0x1aec1dd4b83825a 0x2dce2c88b728d77 0x2b825c2c21d0c6d) (w 0x15925c3c2450482 0x1f6a5c4c3ff0806 0x253a5c5c2e305c2 0x150c2a64b8d85c6)) (q (w 0x2e4617189e4971f 0x2dd25c9c2fb0c91 0x164c3234b75889a 0x18743254b958b2e) (w 0x2e661ef854c972f 0x18ea5cdc44d08e1 0x16445c04b9d8b42 0x16bc10e86309703)))) (q (q (q (w 0x2e864fc8630973f 0x2d225d1c0390685 0x26b45cf4b49889a 0x543794ba58b5e) (w 0x2e125d3c011002e 0x141c5604b85843e 0x2eae08187149753 0x19225d6c1a902bd)) (q (w 0xfac2784baf8c3a 0x1cdc3ae4bb188de 0x2ed600b83449767 0x2ede1e983d71171) (w 0x5c00880150ea1 0xc141974bb99112 0x14f44cb83a29777 0x2b560d38ad4932f))) (q (q (w 0x14fa5dec5f50cad 0xd541cf49999332 0xb84080894e873f 0x18bc53d854c977f) (w 0x2da5e0c5ad07a6 0xdd25e1c0bd0312 0x2f16236846f07d6 0x18ba5e3c00f01de)) (q (w 0x22aa5e4c45b0a92 0x27425e5c7f70a0e 0x2f3e2838bcd8c2a 0x1ba25e8c01106e9) (w 0x1bb25e9c50309f2 0x1faa5eac50309f2 0x11b25ebc8830a3e 0x22d25ecc44d091a))))) (q (q (q (q (w 0x19644954bdb91ba 0x2f7e1a5899697bb 0x27ea5f0c5a30bc9 0x2aa45538a6104ba) (w 0x132c29c4a61835a 0x10ae215853e954f 0x166c2cf864f1149 0x132c2d1872697c7)) (q (w 0x404081801897cb 0x2fa617082a097cf 0x2ed25a8c5c716a1 0x15325dac38d071e) (w 0x3bc1a243d387a6 0x239622688e497d7 0x12225f6c6170c5d 0x2f9a5f7c38d0a3a))) (q (q (w 0xf8c21d4be781de 0x16742a243e3876e 0x2fc6077846e8a8b 0x11725f9c2c10c6d) (w 0x173a48dc5391236 0x2c7c4ce8bf584ba 0x2d2e5a58bdc97ef 0xec25fcc71f0a71)) (q (w 0x10dc1d84bfb8092 0x191a5fec07306ca 0x300629c8bff920e 0x2440be4c038b7e) (w 0x301e04f80b2980b 0x29ba566c0611599 0x16b42a64c0981aa 0xfb41ba45ad869e)))) (q (q (q (w 0x2e265c4853c9817 0xd1a1c5c0450715 0xfe42b24c0d871e 0x210a1fecb8907fa) (w 0x2e2619e833b073a 0x303e05d80270171 0xaa2608c5050a79 0x14542444c1383ce)) (q (w 0xd6406c8462982b 0x195c2de8566982f 0x306631986130bce 0x1d5c3aa88cb0e62) (w 0x17a44be4c1b8c0a 0x30764b5860492fb 0x308629c8c1f8e36 0x57a209c4130721))) (q (q (w 0x14044e84c23818e 0x309e24a860c984b 0x13ba614c42d0a69 0x1f82277c4f30782) (w 0x134c46844f38a02 0x17a45364c2b833e 0x9c04c4c2d88f2 0x239a013c0b90176)) (q (w 0x2952617c5bf0c2a 0x2bda52ac5bf0c2a 0x10441ca4c319522 0x168c30a89349867) (w 0x30d6221896c926b 0x177a61bc11f103d 0x181261cc5bd0ad6 0xc1c5844c3b8aee)))))) (q (q (q (q (q (w 0x30f64ff85dc9613 0x11ea61fc1170fc1 0x17a431a4c4186fe 0x1cac4b1876f08c2) (w 0x1d62230c54d0e5a 0x3e457b4635917e 0x2b7e1bf8ade8eb3 0xe82621c8c7115d)) (q (w 0x19743064c4586fe 0x11e4220846e988f 0x12ec29b8717118e 0x11cc280842f033a) (w 0xb43f0881b0f12 0x45c40f807700de 0x1d640a3811f15ee 0x312646384788eb3))) (q (q (w 0xdfc23e4c4b8e2e 0x14e438b88c7189b 0x233429d4c4f832a 0x314e2808c3e98a3) (w 0x315e08f8c55903e 0x206a62cc5e908f1 0x11b41b484bb189e 0x315c57b875908de)) (q (w 0x10b4625853c989f 0x14e262dc3691036 0x317625d8c4b9896 0x6542208c5b08e6) (w 0x313c62b8af70eb2 0x4f43ac4c4f986e 0x16842a6413d989e 0x313e60f853c8eb3)))) (q (q (q (w 0x293a62dc4d31841 0x1f143f08af50bd2 0x274262fc1b10356 0x246457a82cd0bd2) (w 0x318626585390e32 0x11dc22d83990c09 0x206c08f881f0886 0x317c63087c51862)) (q (w 0x1c6c48c88c712d6 0x132c29c87190e2e 0x317e279881e8733 0x4f440e8c570731) (w 0x318e32d8b0898af 0x3196412811f1482 0x1f842838b551055 0x319627a8c650356))) (q (q (w 0x30da633c65b1465 0x1c6448c89c70886 0x31940d887c5144e 0x25ac61d881a986f) (w 0x14f43e2871b1862 0x47c40f8433123e 0x315c4148c65186e 0x313a61bc13d103a)) (q (w 0x2a0a62bc57f085a 0x1f140648c69899a 0x206c03e8c31028e 0x47c40f8c6518ae) (w 0x314c1cc4c31836a 0x47c40f8c311052 0x4f440e8c370f12 0x30c603781468733))))) (q (q (q (q (w 0x6743e2878901e2 0x2bdc08b87e10332 0xe661cc8c37832a 0x207c52084431895) (w 0x311c2658c65823e 0x197c3064c6b986e 0x209c635882918db 0xe6609e881d0732)) (q (w 0x132c4e882911675 0x4f440e8c370c2a 0xc143f0850705ea 0x31ae1cc83071056) (w 0x37c59dc4cd1675 0x31be0ca81b10f8a 0x1f1404980f102f9 0x30dc63284bb099a))) (q (q (w 0x20a45798c6f15ee 0x20ac3f0850718d6 0xbf41838305042e 0x20941cc82f50606) (w 0x28fa09ec13d103a 0x3196216839986fe 0x25fa621cc430e2d 0x1a145924c6b9196)) (q (w 0x31c6148845c98df 0xd1a639c685010d 0x14046254c7580d6 0x207c3f0844318ef) (w 0x31e608f8117186e 0x256c63c84cb1051 0x4f440a80f3103a 0x10b4280839898f7)))) (q (q (q (w 0x31fe1be856498fb 0x280429f4c818b82 0x307c5134c838bc6 0x1f142668c78990b) (w 0x22da63ccc7b103a 0x4743f0881f0a02 0x110462e4c7b822a 0x14fa62ecaaf08e6)) (q (w 0x3ec4a74c87983e 0x322e53d86369913 0xe440f850118b9 0x30dc57b811f0fc2) (w 0x3ec13e829f022e 0x4f609e881518f2 0x312a61bc049028d 0x31e64e88c5d8bd2))) (q (q (w 0xdfc4578b2d0ac9 0x323e1f985ba991b 0x4f462ac49318a9 0x20842b78ab89923) (w 0x3256567855e9927 0x2ae42b58c9303b6 0x1c1448c845b0696 0x2074648844308f2)) (q (w 0x207c24e88270932 0x1f12648c13d0926 0x132c266882912b6 0x126440e8c9112b7) (w 0x256c40e4c91827a 0xeca4adc13d0932 0x14d42b5834b083e 0x246438b8ab908b6))))))) (q (q (q (q (q (q (w 0x1f8438288c70a02 0x1ac08a805318f6 0x1b541ae4c7b8886 0x272431b4c938cc6) (w 0x207463d8ae49393 0x209c249881f0932 0x256c648813d093a 0x2aa4adc13d027e)) (q (w 0xecc1368ae5882a 0xd2c20f80b5017a 0x1e2422d85350112 0x67448c87170f8a) (w 0x1c1446380df0ad6 0x2a0c6258ab90fc2 0x2bdc03b811708f2 0x126440e844318f6))) (q (q (w 0x12744138493103e 0x24644e34c7b902a 0x6c429c87c50e32 0x110c62a8c7b032a) (w 0x126440e8493103e 0x15cc3024c55902a 0x324638d896b18f7 0x6c409f8a1f15ed)) (q (w 0x14f40ce8c3e992f 0x325c3c484331922 0xcc432d8a4105d2 0x24f264bc2e90362) (w 0x192c20085c70c3a 0x231c46e84770c9a 0x326e3aa8c7a9933 0x208c40b87fb1932)))) (q (q (q (w 0x20ac52082190886 0xc0c17e8307042e 0x20a43e28c9705ea 0x132c26484cd097a) (w 0x207c4ad8c550976 0x1274249881d104e 0x256e09e88250932 0x237438f8b510c99)) (q (w 0x2d4630287550ebe 0x23c3c4819d18ad 0x2d4440e80f502fa 0x208c40b87fb0afe) (w 0xbd417481b1085a 0x209417e82170432 0xc143f085070606 0x2a7262ac3071056))) (q (q (w 0x3154413865f1296 0xba40d888250606 0x9dc0448af698ab 0xcb409f817d045a) (w 0x11c2116c1b105d2 0xcc24f815f089e 0x47c08b817d02ee 0x84c09f811115ee)) (q (w 0xba4198865f045a 0x47c24f422d8362 0x206c62a822c992f 0x27fc2df85e2845b) (w 0x209c2bf86050eba 0x196c32f82631056 0x206c2168331065a 0x2d4262ac2e90362))))) (q (q (q (q (w 0x8325a8c42d0afe 0x2d4415686c7172e 0x1c5c46e864d0b8e 0x20ac28382190a6a) (w 0xbf418387e1042e 0x315417a83050606 0x8b425d84e7103a 0x208c40b87fb104a)) (q (w 0x206c216813d0262 0x514563422d92b6 0x209c40a865f171a 0x205c3fd8b51138e) (w 0x85c10c86291046 0x2464181882505fa 0x1c5c46e88bd0e32 0x141c21681990a7a))) (q (q (w 0x20ac17a83050fc2 0x30ec41342ad860e 0x25ac156881d0936 0x141c0cc853d0e36) (w 0xc1418387e11056 0x66461f42ad885a 0x2d5452046c798ae 0x123c41386c709ea)) (q (w 0x14d2363c2ad0936 0x180c64b4ac7983e 0x2e325a8c81b0d8e 0x2c7c5204b97827e) (w 0x246438c853509ea 0x110c5cb8815138e 0x209c24a865f103e 0x1b1c40e84cd16a2)))) (q (q (q (w 0x4f411687c5055a 0x8b64ad881b085a 0xab60cc850718ad 0x1f84363c501158d) (w 0x10b408f8117103e 0x256c40d88270afe 0xdec42686ec96a3 0x1fec57b847d0036)) (q (w 0x45c2798823102e 0x207c3028755118e 0x12fc267881d091e 0x20a409e8b510996) (w 0x206c413857f045a 0x310c29a44f392b6 0x314c22184cb109b 0x125424d881f103a))) (q (q (w 0x10b4116882909e6 0x4f64ad881b027a 0xc343c4819d0fc1 0x654412833114ce) (w 0x13ce25d8c20845b 0x14d42f3839b0ad1 0xbac39b87170c66 0x1c1438488c71196)) (q (w 0xdfc2658443115e 0x97612e8ada8737 0x256e06081030de1 0x1f8462585e91849) (w 0x1bc40928121103e 0x2bde07586f095b7 0x18fa576c27d15d9 0x2d4630f865915d6)))))) (q (q (q (q (q (w 0x173a5cbc5e91891 0x12405b4c25882e 0x26405b81b6987f 0x23e417382e90ed6) (w 0x1241e084b3115a 0x4bc53a85250096 0x9da04cc18b0906 0xcbc12a822f1642)) (q (w 0x2c4a13bc82518ce 0x2efc40a48ad86a2 0x2c4e09e87a70556 0x209c2a3858d0c15) (w 0x207426987c51626 0x197430684970996 0x20743e28b13104e 0x19a2621c4cb09a6))) (q (q (w 0x18dc40a876d01b6 0x312a334c2c105c2 0x207c2218669045a 0x1e9c24b8491103a) (w 0x168c32e8c43027a 0x312602881ec8cd3 0x19a632e86690c19 0x1632629c65d0c15)) (q (w 0x19a63348c530a8e 0x1f8462ac19b1841 0x310c55c881f0256 0x19a44138b13103a) (w 0x209c2b7813d0f4e 0x15e460f46698cd2 0x182c61c8650992f 0xcbc1318c97104e)))) (q (q (q (w 0x168c3178613060e 0x1c744ff87191196 0x19a43e2819f0a72 0x30e6621813d0f4e) (w 0x326632e8c97104d 0x30e44bfc2c112fd 0x14e464c87191196 0x1e9c33487c5033e)) (q (w 0x207a334cc43027a 0x17a432988af0906 0x4ea61cc8c70c26 0x1f140d9878900c2) (w 0xb0416682910662 0x1e9c1838c3913a2 0x1a4c38b860d027a 0x206c21685350e46))) (q (q (w 0x208432e860b0b02 0x1b0c55f4c398cd2 0x17e414d822913aa 0x98c2f185bd0ca2) (w 0x1c744ff842d065e 0x24f42de8c7e8453 0x179c30b86190ca2 0x8fc2d585a90c26)) (q (w 0xb044fd86370c66 0x205c3fd88250452 0x1c64465856b1046 0x10b429a87170e62) (w 0x197430585811036 0x30e440a86691042 0x2c843904229860e 0x1e243e28c3985aa))))) (q (q (q (q (w 0x68c0cf822d0fc2 0x4f43d388250336 0x2c741cc881e845b 0x8b411484cb103a) (w 0x182c2c0881b085a 0x8a633488210cba 0x134c40e8b130f89 0xb0456d43998996)) (q (w 0x1f144a78ad9033e 0x205413e8b1312b6 0x14409e87a70556 0xb04509495b8732) (w 0x17a409289d10de2 0x2464531845d103e 0x67c51380d50e32 0x1e9c155881504fa))) (q (q (w 0x2bda56cc399027a 0x1f14170894f1426 0x1444ad881d15b2 0xaac40a827d157e) (w 0x19a44108229104e 0x23e2114c13d0f4e 0x262334c2e909ce 0x2c7c2e68add050a)) (q (w 0x1dac180833518ce 0x4f441282e715e6 0x26632d860b18da 0xcbc2de82630bbd) (w 0x15ac183865b18ce 0x14e438e89ff0b42 0x2645ee88f90976 0x20a432d822d0c16)))) (q (q (q (w 0x12cc0ae40998452 0x62c15f80c102da 0x2e345bf8b1f04ee 0x240c183827d1612) (w 0x209c155881505c6 0x20a432d861f0132 0x4f43d388250452 0x30402886f08133)) (q (w 0x26ec29c416d8552 0x8b613e816c8453 0x14f42e3861d0d91 0x1c7c3268b230c96) (w 0x18143aa875f11ba 0x8640eb88210af2 0xbf43f082170336 0x8b417a83050606))) (q (q (w 0x20945c68b911426 0x20ac41188170ff6 0xaac40a827d0132 0x2fe20ebc13d0f4e) (w 0x22d43f0877f0336 0x14d2116c2f5060a 0x1c7c31786050bae 0x1dec3bf88cb12d6)) (q (w 0x20a41cc86150ef2 0x9de04c882b03ae 0x8b40ca86610661 0x209c0eb88290732) (w 0x4f43d380991056 0x25ac2e98604845b 0x8b446885390e36 0x18541cc82770c8e))))))))) (q (q (q (q (q (q (q (q (w 0x26441581d71052 0x67c4e841d7904e 0x20a43e286150732 0x75c16082e305c2) (w 0x1e9c41382ab102a 0x75e04c882b027a 0x20ac116c6151805 0x36c22e42778132)) (q (w 0x9f440e88150ba7 0xdfc40f82a9163a 0x159c2b2881b03c6 0x17a4305856b0b02) (w 0x193432382f50bce 0x197c09e87a70b7e 0x264616882a8d93 0x207c248858c8ed7))) (q (q (w 0x20ac0eb86c90ed6 0x197c636860b0132 0x1cc446e82771052 0x1c6438b8919118e) (w 0x2c7213bc1d70a72 0x171432346c98cbe 0x231c46e876a92b7 0x26ee069813a8ed7)) (q (w 0x11f456cc9130ac9 0x1c742d08c3c95b7 0x10b4174853d0c86 0x133441487c50b7e) (w 0x182c40e856b0996 0x29b257bc4bb163a 0x2c4e38b8b0991ba 0x30b62168bf98a7a)))) (q (q (q (w 0x2bdc32f88290c2a 0x2bdc632881e95ef 0x9dc0eb80991056 0x6cc590833695ef) (w 0x310c21987889887 0xba429e863f0c46 0x13343b587c50e2e 0x125c248881d103e)) (q (w 0x12ec0eb88250c1a 0x1dae57b881b04ee 0x132c40e84970c19 0x9dc0eb876b1052) (w 0x1bb23b5caf71036 0x9414781c70d3e 0x15345528b9f07fa 0x232c39a871f0a9e))) (q (q (w 0x1de43bd877f117e 0x150c52a85bf0c8e 0x15ac2c0882113ce 0x12fc267881d131e) (w 0x197c41486150996 0x9dc57b881b0ed6 0x2644158823102e 0x1c2c23e427783ae)) (q (w 0x18bc58487668ed7 0x1772299c6150a66 0x16fc53687758eea 0x20744c7856b15ef) (w 0x185429988cf0996 0x171c35d82688a67 0x17742f2821d0b8a 0x1df446589ff154a))))) (q (q (q (q (w 0x205235dc6150ef2 0x19e42f782e1052e 0x23ac3b9854f065a 0x8645cf821d0436) (w 0x27fc2f2826304d2 0xcb210ec8250e56 0xb2c4758815151a 0x17be16088250432)) (q (w 0x17bc49e82b11169 0x1adc10e876f154a 0x1fec2e285c70d5a 0x208435d86150f12) (w 0x1aec32388171046 0x15ec46784bf099e 0x279c299881b085a 0x65441188171042))) (q (q (w 0x66c3f081350346 0x1e9c13b819f0f8a 0x197c4148615027a 0x87604c882b03ae) (w 0x206a299c2c10cc9 0x17be2b58575131e 0x290c40d8c45103d 0x113423546bb931e)) (q (w 0xdfc1a5881f1043 0x181c40d83a10746 0x12ec2f786bb0b02 0x1dfc4ca871f0a6a) (w 0x9dc09c8a6d0ef6 0x20a430a813d0f4e 0x20ac0eb821d0cbe 0x16044c745ef8132)))) (q (q (q (w 0x75c2f7842d1036 0x124430745ef843a 0x206c4f3c5810d77 0x207c5ff8535085a) (w 0x16fc30a84cb1506 0x206c2f7881c9037 0x20ac32f8829043a 0x9dc09a81d70132)) (q (w 0x2aa204cc13d0f4e 0x1f1404c81d79872 0x1f840d18789033e 0x4f43d382770336) (w 0x9545434099904a 0x6a418683310caa 0xd444aa421d8e42 0x141c09587e084ef))) (q (q (w 0xcb22f7c82b1482 0x2ca3c4c1ad1642 0x257a3e2c02b0062 0x239a40dc9ed026e) (w 0x197432949558b46 0x20ac28387e093db 0x317a3f0c307060a 0x2afa520c12d024e)) (q (w 0x17e412e8a8d83da 0x17bc32e86530caa 0x26427a87e11482 0xe642b98c1a9483) (w 0x1f8416082e31052 0x17bc55f81e309ea 0xaac40a827d0132 0x4f43d38a41104e)))))) (q (q (q (q (q (w 0x284c0b6894e8733 0x20543f0839904fa 0x26452088270556 0x297a04cc13d0f4e) (w 0x254209ec8c70e62 0x12220b6c9e505fa 0xb045af439980a6 0x1f861a884628bdf)) (q (w 0x25462a1856d0a9d 0x13dc520c4491895 0x233431b4a5f897e 0x2d7e26785a9139a) (w 0x12b625484ad08b9 0x213c2bc863516c9 0x11ac01b846c973f 0x30e603a898897ff))) (q (q (w 0x2df2622c19f0a7d 0x13342314c5f8996 0x6744eb4c7f81aa 0x14040cc8c4a9933) (w 0x3fc1b48472993b 0x32860e982a0993f 0x18fa651c2e90c85 0xdc42384ca585d2)) (q (w 0x32a61b3846e994f 0x18f2655c4e70c81 0x32b62da861f05ce 0x205a657c69f0391) (w 0x196458f4cb19272 0x11b41f5846e9967 0x2ec65d8846c996b 0x159265bc19b0a71)))) (q (q (q (w 0x160c40b4cb98b7a 0x32ee1f685b8902f 0x32f619d833d13dd 0x32fe226848d0731) (w 0x23062a688c10bb9 0x15ec1ce8a1116c9 0x330619d833d109e 0x193e3278bf50ca5)) (q (w 0x24e25fac587131d 0x1a41014cc3893a 0x11342458928998b 0x331e0d189d69253) (w 0x113424780f51299 0x332e2fb83989993 0x11b2666c56f0c09 0x8ec2dd4ccf88a2))) (q (q (w 0x334e2288ca899a3 0xe6266ac7371699 0x1b9c5c44cd788a6 0x33662ba85650e72) (w 0x2e2266dc4910c19 0x10b445785751192 0x3362464c33f1086 0x210c1a0833d0b7e)) (q (w 0x2426484864c9713 0xec266cc367075d 0x140429c4cdd8816 0x33861c8848899bf) (w 0x338e265845708b5 0x2082672c57d0c09 0x39c422482186ce 0x11ec4638c9a99cf))))) (q (q (q (q (w 0x47c425833f067a 0x33ae0748cd299d3 0x33b6674860f10b5 0x296423d4817902e) (w 0xcf408f884b14b3 0x216c676856b067e 0x14044644817902e 0x205c674885b093a)) (q (w 0x45c3f2811f1096 0x33a60f18568902f 0x12ec2d088e910c5 0x231c4ec854d1362) (w 0x1b7c6608919117e 0x15ec65e842d0dc2 0xd0419d833f067a 0x19643064cbd909e))) (q (q (w 0x2d944a98c5e99db 0x33543844b6590be 0x2d9467688631362 0x15b4427833f067a) (w 0x213c65e8843093a 0x11fe280847e96cb 0x218c27f8cb11191 0x2d94423849b188e)) (q (w 0x15e452c4b65902e 0xcfc19e8b6510b6 0x183240bc817109e 0x12ec5ce484f8936) (w 0xa342f94a598a9a 0x317e0ca84f296cb 0x212a658cbb30c09 0x11fa40bc817023e)))) (q (q (q (w 0x316a23fc33f067a 0x12745454c5b8332 0x32f62b5860e9517 0xec20acc159057d) (w 0x5c3874cd580e6 0x33be43e80150022 0x33c607380f70e1d 0x33ce07280f10e1d)) (q (w 0x33d60e9827f0535 0x272a498c26b1261 0x33de26689c70332 0x33e6265861511a1) (w 0x15942b4824903c9 0x168c31a854c99f7 0x18bc1ec839c8c6b 0x3002213c5a9084e))) (q (q (w 0x320267ec4cb0c2a 0x3843364c818aea 0x132c1754cff81a2 0x5400b87529a03) (w 0x28ca681c7b90022 0xadc10b4d058602 0x341e31f863b0472 0x342601a802903f9)) (q (w 0x260260ac4531829 0x51a4c0c615059a 0x14f2685c0810932 0x173a686c42f033a) (w 0x22da687c25f0836 0x160c3fd4d118e16 0x1c0e22187029a27 0xdfc389891308f9))))))) (q (q (q (q (q (q (w 0x34562c387fa9227 0x144440489131005 0x80c40385830b0e 0x204c0dd8049025a) (w 0x20340e581f90602 0x49c3ef805115da 0x202445d88029a2f 0x34660dc85830b0e)) (q (w 0x80a68dc42d1331 0x1240288d1702da 0xa6c06086eb15da 0x9f44068a7d053a) (w 0x34761818c129a2f 0x20343fd8d1713f6 0x10b44264d1784fa 0x6ec1bf8568909b))) (q (q (w 0x34863988d1f837e 0x2aba691c11f100d 0x29ec3174d258936 0x29ee40485a316ba) (w 0x6ec693c5bf0acd 0x1cc42b58d29837e 0x168c5ae4d2b8eaa 0x34ac3024b5d9012)) (q (w 0x345e68b880f0ad6 0x239242cc10310b1 0xd442a848e58916 0x34b60df81b91a57) (w 0x79c0f989fb0535 0x345c4098abf101a 0x2ae268bc7fb04fa 0x1cc46934d2f8a02)))) (q (q (q (w 0x46c08886ea9a4f 0x74401482009a63 0x80c14c816c9a67 0x34cc37580490402) (w 0x30468b880d054e 0x168c588875682db 0x27ec5094d178c0a 0xaa402881e70dd6)) (q (w 0x9f440680c102da 0x7ac063812e82db 0x20344fd829c8dd7 0x9f468e816d04fa) (w 0x195c27a8ab682db 0x5b60b687fa901b 0x11e2699c5010fbd 0x32c468f4927924e))) (q (q (w 0x34de0d583309a6b 0x32a6226848b1951 0x2b2e0e985851595 0x2022577caef0acd) (w 0xfb41b948bb9176 0x6e42c188ba9a73 0x344c53d48bb8996 0x185427f8a6c94f7)) (q (w 0x185427f86469a27 0x34f6269853e9a77 0x1f0a46dc4cb11b5 0xb4c67a4d3f833e) (w 0xa5c16687c29a83 0x6e40de80c901ea 0x1fea6a1c16d0ffa 0xb343e181b11a16))))) (q (q (q (q (w 0x1afc6a1816d0ffa 0x34c26a2c803100a 0x351e24c847306d2 0x1afc6a188cb130a) (w 0x351640288031a8a 0x232c24d898508d9 0x11f24c2c6bf1a86 0x15fc5584d49918e)) (q (w 0x1a2435584fd06f6 0x18cc1ef84d301c6 0xa5c4c2880f0c62 0x1ffc0dc8009000a) (w 0x232c35f88051016 0x11046a281310892 0x6fc0b687fd0be6 0x15dc69a4005837a))) (q (q (w 0x51c0168d308013 0x24407849b08de 0x1416687c30362 0x351440286bf1a86) (w 0x5b43fe85f30882 0x14d2002c1bd037e 0x16f42ee40e39626 0x38c3168af68d13)) (q (w 0x160c5ae462d89fe 0x2f7c23849858ad6 0x12ec0648135026e 0x6e431680e3052e) (w 0x1ff42f984410d7e 0x10b40de81bf02da 0x1974409857509fe 0x22fc3fd89850c16)))) (q (q (q (w 0x15ac2c08b5c826f 0x22fc09b8803131e 0x18b61b38470826f 0x4dc558c2ab101d) (w 0x1e940b687fd100a 0x66c66f4005800a 0x1f7c25d8c76826f 0x342c0ca81ab1a8e)) (q (w 0x5b43fe82ab0f4a 0xaac3d24bdf8bd2 0x1ff45ef8d4318ef 0x263c4074bdf82da) (w 0x2f7e3fd856b17be 0x203c66fc56b18a5 0x204c5ef88030aee 0x26143fd4bdf8c2a))) (q (q (w 0x1854409865d0c16 0x7545ae4d35917e 0x35166988075040a 0x7542b18c8f0075) (w 0x35141378b5d06e2 0x1e946a18d3100ea 0x5b43fe82ab0ff6 0x203c45f8bdf0c52)) (q (w 0x1afc40280051a6a 0x200c2c28b5c991f 0x22fc5ef87fb0012 0x20140028d35101e) (w 0x31ea002cc8f0d7e 0x1fea5aec0050eae 0x347c4014bdf9272 0x126c002873317be)))))) (q (q (q (q (q (w 0x2f7e4028b5d101e 0x66c36e86cd05f5 0x14f42e284bf099e 0x13fc69d80e3116a) (w 0x1ffc10582070c2a 0x1e943bc87191016 0x263c401842d17be 0x20145ae880f000a)) (q (w 0x1b3432e88128d9b 0x1b365ae880f0c16 0x1b3468f8d151005 0x2d7440780050e66) (w 0x263c2ba8802800b 0x15ac5ae880f100a 0x1de46894005800a 0x2d7662988128d9b))) (q (q (w 0x25bc69646cd8d9a 0x2f7e14182a892df 0x323e08b8d33116d 0x158a68ac0050e0a) (w 0x15244048d3103aa 0x34c62d0834b0ad6 0x34c408b8d2f0fbd 0x117422d82910c6e)) (q (w 0x345448c88cb0996 0x1ff43fd80050886 0x14046304d1582da 0x6ac0d887df0f86) (w 0x1f0e0b687fd032a 0x1ff40dc81bd1499 0x14041cd4a4d82da 0x200c0dd81170fbe)))) (q (q (q (w 0x1f0c52680c91202 0x132c68a880f000a 0x2464638439b800a 0xe6c2658d190d9a) (w 0x14221816d0ffa 0x200a1cdcd15101e 0x26142c387251a42 0xe6c3fd46cd8ad6)) (q (w 0x1f0e265845c8737 0x1bdc3a7861516b9 0x1fec36684cb08ba 0x36c22181bf037a) (w 0xe6c3d2816d0ffa 0xe6c3d28ab1000a 0x1ff2002c16d0ffa 0x16e20dec16d0556))) (q (q (w 0x2d621cdc3f30476 0x231c64746cd8992 0x326c40781bd0f4a 0xb0419741bd901e) (w 0x200c69688088e9f 0x1d3e131874e8fbf 0x2024401896f1a3d 0x182c2b585830b0e)) (q (w 0x6f432f81bd0ff6 0x20420dec0051022 0x11c24b7c005142e 0x126c6364a4d8bee) (w 0x2cdc65988129563 0x1dac46184f509fe 0xdfc38987390e16 0x161c2c188031012))))) (q (q (q (q (w 0x1440881bb0ff6 0xf5426d496f92de 0x2af61418abc96b3 0x2d7627a841f0a79) (w 0xee4204811b0729 0x2041b38585076a 0x11d400488030932 0x1e943fd81bd100a)) (q (w 0x1ff44b7880f0556 0xc1c633400982da 0x34a42de8813037b 0x31c60df81bb0ace) (w 0x15e430287550e62 0x1440880091012 0x290a002c96f101e 0x2600288070ad6))) (q (q (w 0x25be0028a43100d 0x201c647c65d1639 0x34fc4e64c9b800a 0xd2c23584bb09ce) (w 0x1c7c4c285511022 0x159c3998739117e 0x200c64d88130b7e 0x25bc2c185871012)) (q (w 0x6e40dd87fb0012 0x201c246844d037e 0x197c6134009800a 0x243d28005100e) (w 0x6ec69386bc8373 0x29ea35ec56b037e 0x1af46a1846d0976 0x204462388130c2a)))) (q (q (q (w 0x1234226856b0372 0x243d28005100e 0x2600487a5148e 0x15ac2c185870fbd) (w 0x20420dcc009100a 0x200c3988c711176 0x1fec0dc85870e4a 0x6e600488050ad6)) (q (w 0x2f4c3be86cf1725 0x38c2d487370a0e 0x6fc0dd8c2f0ace 0x202c3ff820b040e) (w 0x2440284cb0c2a 0x204421685750b7e 0x197432f88031026 0x201c307860b0922))) (q (q (w 0x243a004c1b9000a 0x1d40a340e38866 0x6ee25d86428373 0xdca002c0051a45) (w 0x1463b41bf8072 0x5b43fe8009101e 0x265398a6c800b 0x1eaa0b6c4f518ad)) (q (w 0xfcc6684207902e 0xdce32d8cac8417 0x208235ec0fb19e1 0x126467547a58916) (w 0x1f7e2b78ae08f57 0x2d323fdc2ab040d 0x187c5a547fd8ada 0x200e32d89488fff)))))))) (q (q (q (q (q (q (q (w 0x1cea402c0fb11f5 0xf545e0473b8b22 0x18d62bc8634900f 0x2e92404c19f162d) (w 0xef421e480b8436 0x3c086443d887e 0xf1c29541098212 0x11445e3410d8a4e)) (q (w 0x149e32c87fe887f 0x1e6a295c4d5176d 0x21723ffc82700fe 0x117a407c82700da) (w 0xe6c0be481196ca 0x324a40bc6431027 0xfb43214821800a 0xdfc225847a9177))) (q (q (w 0x25262c181fe91f7 0x32d401c855706e9 0x10b42d189c88aaf 0x77c034834692df) (w 0x15920efc5ff0056 0x29ee2a1898586fe 0x11dc1ce84411619 0x1d7c3738755118e)) (q (w 0x2c5e4498ba6961b 0x328a5a5c61f0c01 0x17b44b64b4d8cb6 0xfe01f81e496cb) (w 0x11e25c9c1170fed 0x1aac5d2c4f70892 0x1c625d3c35b0daa 0x2ede2d189cd1622)))) (q (q (q (w 0x2f0608e81130e7d 0xd3c5e3c5a50a99 0x40c5f54c718bda 0x11c41d2846c97d7) (w 0x130c22d43a597d6 0x1433688210776 0x30c607b8c3098ef 0x321a42cc27d10b1)) (q (w 0x324e269842f0342 0x27ec498825b03f9 0x13c42384c9b8b36 0x32b61df83cb0686) (w 0x32b402885890401 0xb8c14f85ff0502 0x14044474cd185c2 0x13fc3fc4ceb8a0e))) (q (q (w 0x315a675cceb0fda 0x134c4e44cf18a02 0x23c421685a30332 0x1fd445387d9112a) (w 0x22144b7886891e3 0x6642698c210a02 0x34662f684789a2b 0x1d5445f88c70a9e)) (q (w 0x14042d186050eae 0x345668a87d30fa2 0x1fbc3e084d31a2d 0x6646784d159a2a) (w 0x1f6c3fb8873111a 0x33c44328d1499e3 0x444656486591e2 0x216417082e30236))))) (q (q (q (q (w 0x45443248f181f6 0x7044788451068e 0x216407d845919a2 0xb0424d848f0932) (w 0x21960a182e105c6 0x22744448ceb079d 0xc64498865110de 0x45402881fd064e)) (q (w 0x17e42ff8c9b195a 0x219467381d3053e 0x126442c80fb0286 0xb4c171849b091e) (w 0x77c656414385c2 0x50c4a741df81f6 0x7a40fe414381f6 0x23c64d68aa490cb))) (q (q (w 0x25424d6c329109d 0x26b43e54c8b9916 0x322407d81fb028e 0x77a4d6c8590286) (w 0xb8c42c8203198a 0x51a0efc1d305c2 0x10fa0fbc32503ee 0x74c10181df0102)) (q (w 0x77e07d814303ee 0x2ec41e3839507c5 0x7de228843f0226 0xca4028861110ba) (w 0x77c0f88147036a 0xb8c07d81d3135a 0x21640a18c8905c2 0x24c44328216935b)))) (q (q (q (w 0x2ec465683cd00d2 0xa7c432c5ff0502 0xb8c16982e1135a 0x216407d8c8905be) (w 0xb8443249ad8286 0xa7c16f82e305a6 0x50c42c80fb0542 0x21961a38cac85a7)) (q (w 0x74c42c82e303ee 0x51c0da897503e6 0x3ec16981f100a2 0x7de07d894f0286) (w 0x25d64428d171119 0x321c28084330f0d 0x22324bac9751842 0x25d25d8c7d109a6))) (q (q (w 0x201443284bb0226 0x6540da81ab0236 0x77c2b581fb028e 0x7dc64482e305c2) (w 0x26b416981c103a6 0x50e07d88590286 0x5400880170ec9 0x19644ce41df8f32)) (q (w 0x14d448288b683ef 0x9242f142d38996 0x87c39d48058482 0x10fa432c5dd0bc6) (w 0x24f221fc0ef108a 0x15442a783db0b4e 0xda466a4975800a 0x186c2848646935b)))))) (q (q (q (q (q (w 0x326e28889269913 0x11c2285c50b08f1 0xf5429c4cad8bf6 0x142e44cc58a7a) (w 0x198e00286628b93 0x19b24cfc005133d 0x14333466d800a 0x2e002800a8ccf)) (q (w 0x1aca358c0050d61 0x1435746b3800a 0x19ae002866a8d5f 0xaca106c0050419) (w 0x1449e42b3800a 0x160028cfe927b 0x24f2668c4b30a49 0x160c3074cd58842))) (q (q (w 0x1eec247888a99cf 0x123424d87b299e3 0x7ac1014cf199e2 0x21dc24a87b099ff) (w 0x394078885c9a2b 0x1b7636e871081cb 0x2fc0c1471196b2 0x180c6788d14817f)) (q (w 0xc40af817a96b3 0x2bba678c00f006a 0x2bbe2a185bf0ada 0x198e03186630cf9) (w 0x19f635786a503c9 0x178a357c5870d75 0x12f448d4d15885a 0x13fc3264d1789ee)))) (q (q (q (w 0x348661c87ca9a3f 0x34ea13bc54304ed 0xeea4c8c4ff1322 0x105c6814d238cda) (w 0x196c6338b1f0966 0xb8c5bf890307de 0x349e21689aa96ff 0x2dfa694c1991841)) (q (w 0xfac45d4b7f860e 0x168c2b087b487d7 0x7fa45dc5fd0b42 0x18ea696c2030056) (w 0x1d6c3d74d2f8bf2 0x36c06987ce8eb7 0x8ec11c817c9a63 0x7660ec85628473))) (q (q (w 0x171432383fb0bb9 0x1d744ff875511ba 0x13f427b86ec9a67 0x34fe18086569a6b) (w 0x33c6a1c34d1a45 0x110c531845b01ba 0x51a067c38106f6 0x126423940dd806e)) (q (w 0x35161b480f914c7 0x11cc6a3c0290761 0x17f415f4d4b86d2 0x14c3684d4d8bea) (w 0x354618388a49a9f 0x354e2cc859f0c79 0xf0c2ad81bf0ab9 0x1b420dfc59d0b32))))) (q (q (q (q (w 0x284c14e8601018a 0x1492062c59d0b3e 0xf244528be3061a 0x4743684be3879a) (w 0x2b7e56f88889aab 0x1b4608d81110da1 0x11826abc0c1028d 0x118616684d70b46)) (q (w 0x23526acc433190d 0x229417a8d5b8c2a 0x20ea6aecab5060e 0xc846a94d5f8556) (w 0x35744504d618632 0xd9c2ad4d5d9ac2 0x24d26b0c59d0b32 0x15cc6ae49358b7e))) (q (q (w 0x98c49a8d509abb 0x2c7443e4d5185ea 0x354c6a888a09ac7 0xc662b683210632) (w 0xc846a8c5830c15 0x357444e83191126 0x13346434319904a 0xd2c2314d5d8342)) (q (w 0x355c6aa4d658ac6 0x6fe52181be9aab 0x338665f844d19c1 0x65446586fb0661) (w 0x13fc69d8cfd0ef2 0x1bee44484cb0c2a 0x1d2a67ec5ab1279 0x26f668a842d137a)))) (q (q (q (w 0x1ff26b3c65d0ca1 0x197c6a94d6986f2 0x312662482a89ad7 0x172a6b6c2e909d9) (w 0x319c45085a30866 0xf2413a81df04c6 0x15cc41283c3079a 0x166c18c8d67113a)) (q (w 0x196c6a945cb8b3e 0x35be10a88a1150a 0x35c62cf859b0ca1 0x204249878d1aa9) (w 0x67462b886f0b0a 0x195c27a851f0fe6 0x14923c6c59b0b3e 0x224c3c68657022e))) (q (q (w 0x167c2cd8d67113a 0xf0c1e683c903be 0x1c7c502853c8f1b 0x340c0d186050ebe) (w 0xcac21d84330f1a 0xf2413a81df1ae2 0x15cc41283c3079a 0x166c18c8d67113a)) (q (w 0x24322e5c5cb0b3e 0x51a33ac4330cea 0x98c33a478d81f2 0xf341e4827503be) (w 0x20942b985bf0786 0x26f2502c5cb114a 0x126c48a886f09fe 0x167c2cc863b0976))))))) (q (q (q (q (q (q (w 0x13b24decc271112 0x18ec6aac3cd0786 0x35ac174859f0b32 0x2284502889d0cbe) (w 0x22942df8263137a 0x281444e865f0b96 0x21ba4dec8251142 0x15ac2ba8611093a)) (q (w 0x281444e865f137a 0x125c27649bd9142 0x2b7a6b8c3cd0786 0x21bc0308d55163a) (w 0x26f46818c6d1ae2 0x197c6b5863b05d2 0x98c4508a05113a 0x9d40ef85990b3e))) (q (q (w 0x22941e183cd0792 0x1aca4dec8250b96 0x32041dd82210562 0x12a42d6854f154a) (w 0x91c45f88cb0e62 0x168c3a18741185e 0x178c2a18a99126a 0x160c2188b1714e2)) (q (w 0x2454308886f0ad6 0x163c1e683c90786 0x24d630a85bf10aa 0x88415884a91279) (w 0x3204123862f0a9e 0x2a642d185ad154a 0x185442a858f0a86 0xdfc1ce44a98aea)))) (q (q (q (w 0x6fc1a58889140b 0x16742cc85830ab6 0x12a458b4a99872e 0x23744ca86491532) (w 0x1d1445f88cb0e62 0x29c42f187430e82 0xf241e185750862 0x12a630a85bf079a)) (q (w 0x125c24886fb10f9 0x16fc49a84a910de 0x19d62df86748df7 0x16742cf844d0c01) (w 0x15cc33a474584fa 0x172c45286fb113a 0xf341e4827503be 0x98c18c88250786))) (q (q (w 0x25ac61d4319937a 0x141c01b88e08ceb 0x127453883b909fe 0x10cc2c380811202) (w 0x77c254843b10de 0x16fc1e183cd0792 0x1bee45286290cc2 0xdc6ab8d4f07c5)) (q (w 0x156c0408901093a 0x15d4449889d10de 0x1bec2b5856d0ae6 0x16742cc83c904c6) (w 0x26f42e5882504ea 0x30021f1c3190656 0x222426584ff0346 0x21bc6b089e710fa))))) (q (q (q (q (w 0x15cc2ba8893113a 0x18542df856b0ada 0x14fc265887c8b3b 0x1d2c5dc871f1486) (w 0x161c53885e309fe 0x12a443784330346 0x16fc1e683c90786 0x2b2c6af44a98b3a)) (q (w 0x168c218889310de 0x1d744ff8a15121a 0x1674254889d0c0a 0x340c45285bf0b32) (w 0x26f418c832707c6 0x209413a81df0b96 0xf341e483c304c6 0x16642cf863a83bf))) (q (q (w 0xf8e25d8c868633 0x10c601b80c30689 0x153a254c4bb08b5 0x5da2cec221044a) (w 0x22822e5c179005e 0x1f41db43198632 0x47c29246fb8926 0x24d61e683c9022e)) (q (w 0xc6625d84cb0631 0x26f60fa81ef0ac5 0x18c2538c5c31279 0x13fc4444a998c2a) (w 0x26462df89909597 0x10b42ba89551125 0x16fc30a886f037e 0x21f4265865d114a)))) (q (q (q (w 0x182c32f88a11486 0xf540128ba6837f 0x2bdc2a6862f070a 0x15b42a189510ffa) (w 0x21f46b088930b46 0x22fc30a88550b1e 0x21bc39a87791196 0x34ec3bd8707189a)) (q (w 0x1c1c45b84ff0b7e 0x16fc27f8d3b0ef6 0x222435d81be8b1f 0x197c45288a10b1e) (w 0x26120dfc60b0cba 0x2fe438b85e70e62 0x16fc21685750a7a 0x7040ff458f89fe))) (q (q (w 0x25565f2871890ab 0x33ec005c00b0d4d 0x215642a854e95bf 0x1cc46468a351149) (w 0x110c4ec86f7118e 0x21f4437837f0632 0x309c427849d1112 0x150c0df856b0b3e)) (q (w 0x2f8c6b34ba78c1a 0x2f8e2cd859f114a 0x10b443785871049 0x10b46174c8d95ee) (w 0x338443e4cfb8b46 0x33ec57b84cb09ea 0x15ac1e4886f085a 0x353e2d18615037e)))))) (q (q (q (q (q (w 0x6fc2b584ff1919 0x197445285a30c2a 0x22bc2f68984991b 0x34ec3bd87070e6a) (w 0x66c5fc4d5589fe 0x134c3eb4d5f8a0e 0x160c5d388929ac3 0x358c4444ba7837e)) (q (w 0x163c5f143198632 0x13b40cf8b1d1112 0x354c31d82e90fae 0xf341e1859f1142) (w 0xd444aa43c38b32 0x2c740cd887d154e 0xc345f184f50fe6 0x167c452864f1ace))) (q (q (w 0x224c2b583c90b36 0x2e9c3dc83c30b06 0xf260df858710de 0x16fc67d8d550631) (w 0x2e9c3dc83c30792 0x21bc2c188930ad6 0x24f218cc1bf0b0e 0xc6441243c38562)) (q (w 0x353c64688888633 0x181c2c185871126 0x228432e88a5037e 0x6fe18c88250cbe) (w 0x10b418cc4ff0a69 0x1534508839c8793 0x169c2d2893c879b 0x18bc4ee89d8904b)))) (q (q (q (w 0x25564c98a6c9127 0x1dec2f687351309 0xdfc2df8a6d12aa 0x277638f89cc9327) (w 0x117a027c04f0721 0x2e9e06d8a1186a2 0x28ae2cd859f1455 0xb041708d611559)) (q (w 0x348a5f1c1bf113a 0x140c4ad4c8d8196 0x1f5c1748caa92b7 0x32ae2cc859f033e) (w 0x14e429e84bf1649 0x186416286309a9f 0x6fc2b9889c9aa7 0x358e30a8a6c9ac3))) (q (q (w 0x1772655ccab10f9 0xcb26b5c5e3043e 0x20ec542864118be 0x8542cf8d610556) (w 0x6fc44e81df0b32 0x317e17a88a10f72 0x32aa515c65b1455 0x1c7c45e853908ba)) (q (w 0x1d543af891911ba 0x32425d86050eae 0x2e3454288a50c82 0x3584155883b1456) (w 0x8542cf88a118be 0x1ee40df889d0b32 0x22862698a288b33 0x2ae443e8bbf0fae))))) (q (q (q (q (w 0x2274302875f0e3e 0x132c6104a29837e 0x1d143f9887d0336 0x20ec51488890256) (w 0x22742cc8d610556 0x3122ccc7b9037e 0x2f2062c27d025a 0x3145654745810a)) (q (w 0x20ec6b78a85114a 0x6fc44e82150556 0xcd2062c5990f72 0x167c5b84215860a) (w 0x2eec3f9459b8b36 0x2294330850717c6 0xaac41d8d610b36 0x166427a80c50c52))) (q (q (w 0x6fc44e81df0f72 0x166608f8888818b 0x29b42cfc5e70acd 0x45c06247b98b7e) (w 0x664513887c9077 0xba431c87d71a8a 0x77c19683350cc2 0x1e620efc1bf018a)) (q (w 0x3140ca81b513ae 0x1e640ef86d08f33 0x21ba0efc0c50fe6 0x16fc0ef85e7130a) (w 0x1cc441d84ff14da 0x1d7c38f875511ba 0x6fc44e88a50c0a 0x77c17a893283bf)))) (q (q (q (w 0x2274302875511ba 0x6fe45284ff037e 0x6fc06289350b35 0x77e267842a837f) (w 0x10ae123824d0acd 0x245a2cdc41f0761 0x6fc2cc46d186a2 0x11ea062cd61018a)) (q (w 0x17920dfc66d0712 0x116a295c52b0b52 0x41a2ccc3571732 0x1e665c68b91006a) (w 0x18c23ebc4cb14a1 0x1a2432b47f38c32 0xd4c1bd8d228d13 0x1ef45bf87be86f7))) (w 0x10042ee483b8f52 0x3f987f2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,197370861011038),(5,1328598175166021636),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,515044718053547161499015979150),(31,161631296610313),(38,113260906135695),(39,113263121064079),(76,168),(84,131401304367238),(95,86441664369572614550757395),(98,235),(103,462804790350073675779050220645598882185245),(110,7969880736940317278341),(113,235851552653329),(114,9150292209824074612856),(132,954862087519273109),(134,139652943757470),(155,1585317652208017433),(158,1860047126223577158),(161,117110136447129),(171,9224371956933029240979),(172,75564874335441879278280851),(182,122603667267616),(220,7969754636150751002757),(221,1153060608666992733),(222,17114833134),(223,123625283020400502434316292),(227,1315079681447600132),(228,1315106069726666756),(235,1153050158138892433),(236,8707908163811694452869),(239,1585335793478795281),(242,161631296610310),(251,1148557009912447198),(259,548888),(261,16913375373),(262,1769972931565568044),(266,140749300826271),(270,9445881512302029824157),(276,4686022485559986339872),(278,572025878461775904),(284,8744747577974843482260),(300,17047609550),(302,16040476847),(315,31435797935134301074259988),(342,572023678028734493),(345,940872212773663045762414903324),(348,544759509646406076895413289100),(360,14314948152665208881180),(361,563001636306985040),(364,1053946228801650845),(365,1139539361270243502),(366,1139539361270186141),(373,15385147558010427047996),(377,1135011022027219100),(379,14093884496543291498527),(384,140203437580460),(396,1585336893997506640),(412,80273342496835),(417,108311694327940),(418,109411205955716),(419,116008275722372),(420,124804368744580),(429,11953868503918762827780),(430,11953940561512800755716),(431,11953940565911115702276),(441,140204712960173),(442,1026932878649892996),(443,1026937276964839556),(445,144294679154210597108698960016868626284550),(453,12027664488512367419431),(456,113263121064070),(457,117661167575174),(458,117661570228358),(460,999917878962176135),(461,15906668685),(463,99135754586070623149162501),(466,66498779337646440900370566),(477,15053020595190753755202),(479,112709740839044),(481,2150158270771006118244577354039340),(482,113809252466820),(484,1585336893997506633),(485,120406322233476),(486,267426484283635819374929559620),(487,66526762426441),(489,107598382910851810973065293),(497,995362045082337312),(501,1153060606586691772),(508,1657384043480211527),(510,13209454081026055331872),(515,124825649582289029129879566),(521,131405062922374),(531,940933566386332923277360046150),(533,1612345847780466735),(536,896324638145159302),(542,14027391120),(543,7969952816526467080339),(555,22885113960),(560,2535558722513623052041774440882196),(575,188022327369759),(596,1531345375045763140),(598,1531276106215890964),(600,126035018123768025208995866),(631,138553297895580),(633,995362045082452000),(645,1540281106178916383),(649,2555846082063747991168796903096350),(659,1148557009912176828),(661,940945663576642532063633317936),(665,96767761965117),(674,1868003),(683,576945348160505239364827390100),(711,69824827432992),(716,881516070503235683983752314957),(717,7969898772232433369169),(718,13134550210374361653293),(719,1612356293946572838),(726,107599010100150317097787465),(728,13429788191944442740780),(732,130307430383788),(733,138554371571884),(740,38387490355314592152240172),(741,8117414157133615939717),(743,16040706222),(744,7674552683927042113669),(745,12544200348022960726041),(759,12147204133),(761,1878068121400131634),(772,1148557009912398040),(790,8449599694789079015572),(794,563016480653590596),(807,1153061709118423246),(817,21763099804354644795244548),(818,103365905481887),(819,1787965337157812228),(820,140204712829085),(821,1751958533056086060),(822,1842008532686258180),(823,9924825742699498405954),(824,1878069772278399068),(825,4685864854623749578781),(826,28253823049),(827,1535796199658586172),(828,3547445),(829,414379000178745364),(830,3910970977696532979718),(831,3252489),(832,3350793),(833,623997044066210344282984095880),(834,3350797),(835,3318031),(836,911200947159412255368548253776),(839,2892057),(841,3547417),(842,3350811),(843,2892061),(844,3547421),(845,3547423),(846,3350817),(847,3252517),(849,3350821),(850,3252519),(852,3350823),(853,14352044320389790793794),(854,14499618272979467206722),(855,136903627710633),(856,1819512527466643500),(857,1842030525603495980),(861,136904768676041),(862,815235655193903188),(863,3416373),(864,11400650838089163833364),(865,140750106255527),(866,855787294636114065),(867,4464580490782332026911),(868,139104932782293),(870,193519751372832),(872,107598235323379625314820132),(873,3252549),(875,3252551),(878,12876304794493026664514),(881,3023177),(882,180875501912134),(883,3514697),(884,14942340130748496445506),(885,7895967663704539095192),(886,14610298737421724516418),(887,80273342496875),(888,92368775725188),(889,1026900988382969956),(890,900800198816596040),(892,2941269),(893,70125630574459423940616337),(895,11990861078954968186946),(897,454911396825079844),(899,3449175),(901,3514711),(903,954843394345042004),(904,20605184100368234344513846969725632540),(905,1612344197774909478),(906,1134987379439861884),(911,3514721),(912,1153050159279759517),(915,126034501659974905484714052),(916,3449189),(917,3481957),(920,3383655),(922,3449191),(923,3481959),(925,307042076661112988414421516332),(927,1143994578694602878),(930,7674638256168252801037),(931,1117012568181407864),(932,1153025969956905120),(935,140750239539249),(936,963850593599782998),(937,684627416702812184),(940,13135149190774271000644),(941,900803498022150168),(945,810728206269186100),(946,657604719426961424),(948,1148555359906676895),(949,235851553103942),(954,1724939137671037008),(955,37782953658532082641051652),(964,8633932013791847112849),(966,7969952794534355206277),(972,9335007363934308204690),(978,1031445275377049801),(981,1031441426146336915),(982,13221699716),(988,14094924830806664527910),(993,1531292598487629844),(994,6493997095854940471429),(997,136349710581880),(1003,1711436586065633365),(1007,1612355194434920486),(1008,12544240884268099248148),(1011,711649014467035166),(1017,1711436585125773371),(1021,8120721461),(1022,196821105025094),(1023,1117003217701371920),(1024,3394592769464282292253),(1025,77078356106875737340190885),(1026,1657381842846081063),(1027,37783433336941040001228877),(1028,382849953355243545),(1029,114861087508177387602190381),(1030,631424986680775784064352968786),(1031,9150490364358582894712),(1032,8458606640825314068308624958464037),(1033,71637267518359673010102420),(1035,633901773084911518938060529812),(1036,9445872513899875238061),(1037,257519336601517054287587573785),(1040,247610980104290664207699984388),(1042,269902968825080357342314709038),(1047,9445872513899271258316),(1053,684616420914790424),(1058,1031423831812767891),(1060,900818887359651892),(1062,423388948346847305),(1063,140754200207513),(1064,9371972920119111884869),(1066,7221112276277194897570290918531170),(1067,8560262138231931338884),(1068,117110136447109),(1070,1116972980930379896),(1072,99517144924293),(1074,61147003097275227364555517762478899266),(1097,309521886043794948981476966473),(1104,1585335794619621401),(1110,102762421323924269040902169),(1111,1540282755446358089),(1112,188022327492687),(1113,846776247090651269),(1114,1720444885033271358),(1115,188022797295701),(1116,114860497212369227316109380),(1117,59243969834169127742054424),(1118,1720444882952806462),(1119,3416421),(1120,33249445004552116728627268),(1121,188022327394335),(1122,9408812373322977894601),(1123,3383639),(1124,109957471723587),(1125,3416445),(1126,3121505),(1127,4612235516961863991376),(1128,4612235516961863991328),(1129,4612235513113573171232),(1130,210015244730430),(1131,1130524467246309524),(1132,1153061709319864540),(1133,1531292598621872148),(1134,3383679),(1135,3137917),(1136,84121498599454),(1137,7969952822025367224453),(1138,968391031363379333),(1139,37783433363966486458892368),(1140,1148557009912430812),(1141,128655679651999),(1142,1612349146718314566),(1143,8006697641899207491636),(1144,940942028867007175288410308644),(1145,977347095474798616),(1146,8006697660041149349940),(1147,3137913),(1148,140204712886460),(1149,188022327418899),(1150,2810197),(1151,141303955308668),(1152,9187383865151929393300),(1153,140204712886453),(1154,2892119),(1155,3137889),(1156,4685968442363652587552),(1157,226505704210464),(1158,1657391190708453424),(1159,235851553046560),(1160,141295700902008),(1161,454915245249994790),(1162,1153058408301666473),(1164,3416405),(1165,3468402263757861158932),(1166,8707894651363880632489),(1167,3210116318777810616349),(1168,3468402264857373098016),(1169,1720444885033402462),(1170,3449173),(1171,14094852773213029253207),(1172,1139528917520589001),(1173,1153061709319864508),(1174,725166411693146140),(1175,689132662241525788),(1176,128655344148649),(1177,210015244501054),(1179,3023207),(1180,136903694819497),(1181,9371635122109512581172),(1182,262470492037476332793191841836),(1183,117110606307475),(1184,968384434159108228),(1185,11363748325148156264468),(1186,1153060609606779061),(1187,1153061704151851161),(1188,9187509969790390550692),(1189,77380587561800835915980974),(1190,9335025395928627650708),(1191,12617949332),(1192,195720318328868),(1193,2924885),(1194,4686022485559650959430),(1195,7969952819276588228755),(1196,1026904286045216792),(1197,210015244730447),(1198,572025878931538000),(1199,3394583759515912765460),(1200,990909029164671124),(1201,3514709),(1202,140204713124072),(1203,1134990675222896664),(1204,1153060607593250925),(1205,3449209),(1206,4464580490782197825556),(1207,4612140932572186640416),(1208,1720444882952871998),(1209,9335052421375286984858),(1210,484579704875981214396874133141171615416356),(1211,85838345148890670566637580),(1212,139648245465214),(1213,1153060604640207001),(1214,4612231011163079073852),(1215,1711471770639048796),(1216,1711437685778194461),(1217,53198639728292136364343429),(1218,13208364209916231737417),(1219,1157562007659987028),(1220,7969714102104837128325),(1221,13134568226422340083780),(1222,8560320698775009566884),(1223,136904768659657),(1224,69827377684565),(1225,4686022491057678901321),(1226,3449161),(1227,31435539658194322865782792),(1228,31435465871218028161794056),(1229,31435539658194323000000520),(1230,1153061709319880926),(1231,262468981064678267941168398340),(1232,76170960756909156876255428),(1233,9298226493818341236872),(1234,1589839396126556220),(1235,959382182505381981),(1236,4612235508164831182880),(1237,2150183033198643116711202311913476),(1238,65289853509024612403519621),(1239,12148048020),(1240,1540300897388216390),(1241,2793801),(1242,12581147876616525365316),(1243,1139531116677685405),(1244,9335097462319832735940),(1245,10330415389651731947528),(1246,8707894634869595381927),(1247,210562785706064),(1248,139100368904339),(1249,139100368904325),(1250,1711437685778645084),(1251,1531270608053510173),(1252,4612172457770047995936),(1253,187473041522720),(1254,193520221102112),(1255,12544200349122673680409),(1256,4612235509265148117024),(1257,188572553150496),(1258,140204578291884),(1259,193520354983953),(1260,12544240884268099321929),(1261,810733700538114069),(1262,235851418771488),(1263,114860497212360430753120276),(1264,1026930674592751688),(1265,8412616116498780954676),(1266,12617949348),(1267,136904567349449),(1268,66497856896837421320347788),(1269,125906699329709),(1270,1148555360644874430),(1271,1477237857281687620),(1272,37783433282889047305846804),(1273,37783433354950489835978772),(1274,1711436585126035539),(1275,15200680126069894455316),(1276,13134635782615975370820),(1277,128655545508014),(1278,12147990676),(1279,3481969),(1280,3023201),(1281,3984965144865413660704),(1282,12101532534548837507140),(1283,13023869734385554604100),(1284,31435465871218028162088992),(1285,3726656680789191213088),(1286,12101519022650443767878),(1287,9408830389920510238877),(1288,12544240880419607224340),(1289,103366241173637),(1290,1657394489109315632),(1291,16980582632),(1292,3481929),(1293,1481701871268823048),(1294,13422952529),(1295,66497856775238581375606917),(1296,1878051627853185044),(1297,9335097462319832473764),(1298,1531270608053313556),(1299,1585318751585435677),(1302,1148548759614873695),(1303,855787295105867921),(1304,1126004373065261210),(1305,1153061709319880894),(1306,1540300897388240966),(1307,8560320698775009263749),(1308,8117414155483744444556),(1309,66497856775239681491239059),(1310,62870636653085369849487502),(1311,423386199097917472),(1312,423388948615323680),(1313,136904768676053),(1314,7969754632302124638241),(1315,136904768659609),(1316,62267059200504391397392520),(1317,1927609368179417180),(1318,1130524467044843668),(1319,4612235509262530633757),(1320,1711436586065633372),(1321,1711436586065240109),(1322,4686036004056255414320),(1323,972895731307806868),(1324,7221171720673890716718013046562884),(1325,67103352927916547201744948),(1326,1612349146718167110),(1327,68725584355360),(1328,1153050159615303825),(1329,8117526769666905809044),(1330,954848893111279748),(1331,9445881512299748130961),(1332,12101532526851584565256),(1333,636364051308962899783836639368),(1334,210015244730462),(1335,12544348966810663755796),(1336,274854728576339464525260996652),(1337,3137895),(1338,117658348617861),(1339,66497856833787026402869393),(1340,12581147876616525348872),(1341,13208364209916433064009),(1342,12617949317),(1343,881516070503235676836121051156),(1344,136353871331448),(1345,423388948346871828),(1347,128655545450653),(1348,1950076232515354632),(1349,136904567234713),(1350,1148515773192667270),(1351,257515709381291294091886362632),(1352,7969898751339095335045),(1353,99515734925349),(1354,1116996073828696184),(1355,66497856833789775383339156),(1356,1711437685778645052),(1357,1612380483202383970),(1358,1153050159279767709),(1359,1612356293946572870),(1360,12581165904211053658180),(1361,703177750965524787600768081940),(1362,1711436586065633340),(1363,1585335794620080160),(1364,1153050160085065873),(1365,841876607301413200737071677508),(1366,4686036011203080978492),(1367,7969952822025031950489),(1368,139104932765849),(1369,5192923331761314540496532849467602),(1370,25703686248),(1371,544992735825420370),(1372,544992735825420373),(1373,1153050160085074065),(1374,9224227824150619873437),(1375,17114218662),(1376,4686036011203080994878),(1377,103366240837765),(1378,103366240018453),(1379,544992735825461328),(1380,124807187701924),(1382,12101532526851450413073),(1383,124806717800596),(1384,1067447680156934276),(1385,140749435166880),(1386,5030552625516973389041000359534712),(1387,14020088513048594579485),(1388,1544795152307732550),(1389,4058752124459726594118),(1390,1153061709319389359),(1391,886396503815519383892395081732),(1392,1612349146718314534),(1393,1148555358832672879),(1394,896311993962717318),(1395,1153060605445234797),(1396,63478101351928034480901812768012484688),(1397,9445881522748195840181),(1398,12752167047),(1399,572012684321996838),(1400,1148555909729329329),(1401,139103925936302),(1402,12544348966810663952413),(1403,4686022493257373302864),(1404,7969952822021810364549),(1405,98966315237428),(1406,1130533264211607716),(1407,9298185943824139460677),(1408,14093884498192089202719),(1409,1153061706769105055),(1410,15680218908594258329636),(1411,1153061704151982240),(1412,227057674960990),(1413,140749300949152),(1414,62644331958884154706329068028169887814),(1415,14315051745353585434628),(1416,126035128867289459990429732),(1417,194072326127710),(1418,1477237857281671176),(1419,1026940575633997924),(1420,1032498818955718821412696924228),(1421,130307430383781),(1422,140754200223957),(1423,1153061709319749822),(1424,128655344148625),(1425,210015244476478),(1426,1837526928123895874),(1427,64079746868077093224218708),(1428,13577299091390624038989),(1429,1585317102317994015),(1430,1153061709117513823),(1431,3023129),(1432,136353871233054),(1433,1585336893930381344),(1434,1153060605445120093),(1435,12818825246),(1436,130307430523052),(1437,38386863143490389027299348),(1438,77078171589914098054824056),(1439,633902378470284645574051872888),(1440,1153061709319749791),(1441,140204712845471),(1442,7527068804979180544132),(1443,1026932878649893029),(1444,8117540288163510395037),(1445,1148557008368713906),(1446,1148557009039884445),(1447,62870636594536924620849285),(1448,9408979025202498994357),(1449,62871559003799854209179781),(1450,140204712902846),(1451,1657454962383061072),(1452,1121515609998917656),(1453,202317321011280),(1454,193529013477408),(1455,562992289518420000),(1456,88521222373392),(1457,1144032512651067518),(1458,4464580494630958309396),(1459,208924121587772),(1460,1711437685778587708),(1461,114857251049340193007632444),(1462,1135043458157117600),(1463,15385147564608570695716),(1465,208915598762076),(1466,990910129817329812),(1467,1711436584052031547),(1468,1711436584052023325),(1469,1720444884831576111),(1470,186923151433795),(1471,1148557005348339736),(1472,1603340298196131876),(1473,138552894587004),(1474,1711436584051941421),(1475,1612345847981678639),(1476,109959686258755),(1477,103915996545052),(1478,16980025492),(1479,1603340847951945796),(1480,16980025508),(1481,138548733771806),(1482,210015244607582),(1483,227057406296151),(1485,990910129817288852),(1486,1153060609606778989),(1487,138553766912067),(1488,940942028867007175288410374204),(1489,108312969494662),(1490,22951977047),(1491,102762421292397422382063641),(1492,4686036011203080732703),(1493,76170185763930494244798588),(1494,8043618174189278814354),(1495,1720444884026376251),(1496,1135024764311281750),(1497,3088743),(1498,70730204196258027646017668),(1499,37782769240638638094843936),(1500,981902380337037398),(1502,1148548762098712766),(1503,14295670941),(1504,1144032513120829566),(1505,7674638255618497020040),(1506,68916741670855888258367620),(1507,13134550210374361784388),(1508,7708157486397782161131526119137362),(1509,1144052854421422175),(1510,4686035996358868434976),(1511,4686035995257209094175),(1512,70730573144651400432124101),(1513,14942434715137905098818),(1514,14610393321811133169730),(1515,8228216247351033626654),(1516,1121517267924459668),(1517,1860056473481756734),(1518,1148557009912430780),(1519,12752216230),(1520,13577366645385034596400),(1522,15385147564608570695748),(1523,959366236432547868),(1524,99516809453716),(1525,959376134184804486),(1526,1711436585126035547),(1527,7969961829225025052831),(1528,7969952822025031950483),(1529,1711471770639106140),(1530,136903493492905),(1531,1153061709319749838),(1532,572024229194235936),(1533,7969930299079227113607),(1534,7969916788280344584325),(1535,990910679573217413),(1536,4686022494356213825568),(1537,572024229194334240),(1538,66498484090639526938181777),(1539,53198639737299335484866695),(1540,12544348966810663755801),(1541,1067478469435760772),(1542,7933050321730756821124),(1543,7674638256168252850309),(1544,1585311054601388063),(1545,104465551450281),(1546,1148538315999994054),(1547,12544240884268098854917),(1548,63145591533838133689800915740856385574),(1549,5172564151737207329654653166518310),(1550,28253823080),(1551,23690420328),(1552,544992735825461280),(1553,119859250970779),(1554,16040845486),(1555,140754200223897),(1556,193520355475529),(1557,4612235516961863475225),(1558,572024229194178592),(1559,4686036004056255397968),(1560,7969808679346279424133),(1561,122609909424262),(1562,4464580490782332067860),(1563,972865490711117959),(1564,7969754636151019479173),(1565,25233924169),(1566,1914090322020597840),(1567,7674638247921714299015),(1568,188022327492681),(1569,9445786911418671669393),(1570,1585317651738239001),(1571,17114800344),(1572,104465551442088),(1573,423388948346847264),(1574,188022797295689),(1575,544992735825362976),(1576,1715923141249335328),(1577,17114800360),(1578,4464580491882178797593),(1579,66526762311712),(1580,188024743510103),(1581,4612231011163212865565),(1582,553994437387804704),(1584,4612109403525161943069),(1585,140204713001120),(1586,51682885574688),(1587,140204713033918),(1588,423386199433125908),(1589,1878069770868981820),(1590,16980582616),(1591,1211526579919396930),(1592,13134550210373355151433),(1593,15089778950056423038980),(1594,7785431306752970793092),(1595,31058303734152935824407730688187686110136752979972),(1596,4612109407375734571040),(1597,3080313),(1598,47833655017503),(1599,1531270607113789465),(1600,196819158687817),(1601,4058752121160251867168),(1602,4464580491881709043741),(1603,544992735691145248),(1604,1720444884026613847),(1605,4612172462718655627300),(1606,17614096554156082120614521895129235460),(1607,140204444410069),(1608,2891897),(1609,4612231011161803563025),(1610,8560320682280187363476),(1611,23690420325),(1612,193520354975761),(1613,14094852773213029195807),(1614,414378999977074717),(1615,8117540287063193264261),(1616,1031427680908943508),(1617,1153060608667254941),(1618,1153060609606779037),(1619,8449599694789078581381),(1620,1031442526463664276),(1622,1022438075987951764),(1623,1787984030600568836),(1624,24093073512),(1625,1148557009912316094),(1626,972894631594926228),(1627,1585318752055189529),(1628,1612420065218281542),(1629,130307430326444),(1630,16711876713),(1631,1121518367436087431),(1632,1135032455792238659),(1633,136902687924377),(1634,193520355352608),(1635,193520354926609),(1636,1139528917520195737),(1637,1130525566757953671),(1638,25233924197),(1639,990910679572709523),(1640,1004424227301474462),(1641,8449581680389965119635),(1642,2150158271677700514482395692777516),(1643,999919528296767623),(1644,70126147119328882568274118),(1645,140754200223945),(1646,67405584369311056089612424),(1647,17114800233),(1648,75263823598275124474265800),(1649,4612231011162609303620),(1650,206716307021897),(1651,136904567357609),(1652,1612380482799681606),(1653,139652339318879),(1654,140204713124056),(1655,981901280825409620),(1656,544759510679549850211432243333),(1657,7822126636516986896468),(1658,1031427681311695017),(1659,3468370736909255958557),(1660,4686036004055584251936),(1661,4686036001857030815817),(1662,2535571103424878000936832075251758),(1663,1044931881915711623),(1664,1878069769795043388),(1665,981897982155882520),(1666,9445881522748464644268),(1667,77380587633866128682901678),(1668,792726454291046533),(1669,7859218291844841676948),(1670,1585318750780121105),(1671,1958031),(1672,235851553103957),(1673,210015244755031),(1674,1657385142991790128),(1675,3357699281317466996756),(1676,188023132897367),(1677,3837337138634177118216),(1678,11946811561),(1679,1720444884026581054),(1680,74961370570743159851262072),(1681,262470492037476332790507159556),(1682,9187437930889862357145),(1683,2150183033198753806185042847219716),(1684,4464580491882178797597),(1685,107598235323386772274618404),(1686,1044931881915957381),(1687,1153060608667254963),(1688,954848886466486293),(1689,13909417055807135875151),(1690,14610298740171107565634),(1691,1153025970829254809),(1692,1067469673342738564),(1693,1720444885033402455),(1694,1585335793680121885),(1695,9408965508356302946476),(1696,125906632220841),(1697,17614096571487847391846150224063021060),(1698,990909029500002437),(1699,65289669010057028514783365),(1700,227055460081734),(1701,66498890031625530464845957),(1702,1022421581635739802),(1703,123323420671528301190725664),(1704,140754200338601),(1705,1711436585125765173),(1706,4686036005155766984777),(1707,972865490711109768),(1708,544992735690752017),(1709,210015244755006),(1710,4464580486933571149841),(1711,572024228254310425),(1713,210015244755038),(1714,841870561897736514734740119572),(1715,1148555360645005502),(1716,196825937076325),(1717,1657385142991847469),(1718,9335047916675678175421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722615,get4 s2722615 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722615 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea217bc61d05ed 0xac43254401971a 0x314682486f8c3a 0xc06062830090fb) (w 0x222626a84c30dd9 0xdea44ec3db0c6d 0x17921bdc34d0702 0x229659283bb07b6)) (q (w 0x194a48bc30716a9 0x46c38a4935860e 0x24d2515c1111453 0x156a542c8410c3e) (w 0x196c5424acb8bea 0x31410b4a859082 0x23ae06288ea842f 0x1c82401c0c51005))) (q (q (w 0x3143414721818a 0xb7606282dc8d07 0x268216cc0c505b1 0x3144fd49a1818a) (w 0x2a1e0628a8693f7 0x2aa254ec0c51539 0x3145794aa9818a 0xb6e06282da95e7)) (q (w 0x42575c0c515d5 0x31455d4011818a 0x299e0628a669577 0x2c824a5c0c51295) (w 0x31400a4b21818a 0x5e0628016802b 0x29825b8c0c517a1 0x3145a84a61818a)))) (q (q (q (w 0x2e660628c6296a3 0x1e225dac0c51769 0x3140eb4789818a 0x876062821c83af) (w 0x341a5ddc0c51885 0x3144984bd1818a 0x3160628d3e9263 0x1efc5f1c11719d5)) (q (w 0x317e4fd82a09887 0xcb2631c4cb1869 0x443b14cab84c6 0x2c4454986369a0b) (w 0x341e0d887dc9527 0x20fa168c66b05a1 0x8e42dc4d3f950a 0x35860be864107e6))) (q (q (w 0x79c3a981d118bd 0x9f415480c90242 0x1e8c1828c63024e 0xeea62fc0990f7a) (w 0x2df40668357037e 0x110c60b845d08b6 0x6b40d48784837f 0x18dc11081c696fb)) (q (w 0x35be46585a316de 0x1d5448c88c7037d 0x13dc27e86050eae 0xc5415441bf98be) (w 0x2a4e4658a9298bf 0x18da0dfc501037d 0x2dbc2d18d71852a 0x318c30287571196))))) (q (q (q (q (w 0x20fa6b9c7bd0f52 0x35ba631cc630556 0xd5c3ab8d350d3e 0x20b441f8ce30c0a) (w 0x35cc63180db01b2 0x1efa0dfc1bf0886 0x2a1a631c8410556 0x2a4c3ab4d7384d6)) (q (w 0x35ba549c5a30c0a 0x232c2d18b6f1ae2 0xd5c69a869f1726 0x1d5c48c845b06b2) (w 0x4c410384430c0a 0x310a0dfcc35037e 0xc021acc13108ea 0x310e19a833705be))) (q (q (w 0x27ec6b7c3010661 0x310e621826b04de 0x15420dfc501037d 0x1b346934d718a86) (w 0x1d7c38f833b190e 0x58c1594d278c0a 0x18dc2ee8b85048a 0xcec4d587770a56)) (q (w 0xdec1d041638046 0x33619d80cd0266 0xb0414f88bb0c6d 0x3343da8ca103a6) (w 0xa24693853102c6 0x32427b84fd0132 0x110c67180230696 0x1b9c3ab88cb1232)))) (q (q (q (w 0x18143ae89ff0ebe 0xace06a8b8a8267 0x4cc44b87bd1942 0x110c4b680990192) (w 0x79c4fd4133837e 0x24c44ea8abc9177 0xc345b6826b04de 0xf6c67e496d8352)) (q (w 0x18cc31b823f0c32 0x25b255ec2c1150e 0x37c3d080990c06 0x1e843ab88cb157a) (w 0x1e8c67180df0c0a 0x110c10387bd0f52 0x14c40668162957b 0x232c37389ff1a4e))) (q (q (w 0x1d5c3af875d1232 0x36c41f8ce30c0a 0x13f427b8abd01b2 0x3412066c4430a02) (w 0xc0206cc017002a 0x2af6198833704de 0x4cc63181bf0199 0x1641d040cd986a)) (q (w 0x1a74002837b034a 0x81c29588a51356 0x16606880df0046 0x1bcc24f8c390fa5) (w 0x43c08a8397019e 0x116444b87ef02c6 0x4c4103860308ea 0x116c3ae89ff1196)))))) (q (q (q (q (q (w 0x11ec0ca87571232 0x110c3028755118e 0x17e42d08688819f 0x2b3c14f8561063a) (w 0x310c06781d31942 0x8c69381950a62 0x24644ff845b0696 0x13dc30287570eba)) (q (w 0x13d4221850109fa 0x2032067c0c90512 0x5440c981150152 0x9d4137893113aa) (w 0xc340d8832d04d6 0x43c03a87628267 0xe5c24f8147186e 0x116441f87e302c6))) (q (q (w 0x1620b1c1950192 0x4cc19687db04c6 0x24640988443061a 0x1d7c37387571196) (w 0x654302875d13fe 0x2cdc196413381be 0x4cc3fb805904c6 0x1d7c37388cb0262)) (q (w 0x349c0ca875d13fe 0x1d5c48c845b0046 0x692099c4430c0a 0xeec49e869d04ca) (w 0x18dc5c2861907b6 0x232c10380590c66 0x1d744ff875f0dce 0x246422d80231a4e)))) (q (q (q (w 0x37c22186050eae 0x4c409982c11726 0x8c693853102c6 0x246446589ff08b6) (w 0x13dc30287570eba 0x110c23a850109fa 0x26406784f50c06 0xcd2067c1bf019a)) (q (w 0x32844fd89310612 0x98c39041339a82 0x210406f80590fba 0x349c0d585310266) (w 0x13f427b8ceb0cc2 0x4c430184750a02 0x1b9c46588990192 0x8c3ae89ff0ebe))) (q (q (w 0x18143ab891908b6 0x6fc06680991156 0x16661a8443019e 0x164066c4f5122d) (w 0x4ce498832c819f 0x9fc0d4816391d6 0xa8414e87dd0396 0x33ac61a80c901aa)) (q (w 0x1efc63182e308ea 0x16604c8059019e 0xa74401827f1261 0x24c206ac2e30542) (w 0x24c419a41a585ae 0x2af417382d70602 0x6ac49641bf8cb6 0xcc417e89308613))))) (q (q (q (q (w 0x24c4585437b866e 0xf6e1bd82d715e6 0x16602c80cf06b1 0x1baa067c317042d) (w 0xa0c15f82a9030e 0x36c3f14187842e 0x45c3f1452b8f46 0x74c2c28c948d13)) (q (w 0x1c5416c88b28d3b 0xaa4093812103ce 0x802375c27d062a 0x37c3d441e983d2) (w 0x1ed2401c9db0f42 0x2442dc480d81b6 0x16e60be8641011e 0x29ea452cd590f15))) (q (q (w 0x1bac3ed46f98df2 0x12ec04c89030fee 0x16426684cb0a02 0x181461e875c8dd7) (w 0x154e2d185529167 0x2ca481c3011825 0x45c3d4492d8146 0x13d42658d3e93b7)) (q (w 0x2f42375c6eb00b2 0x162567c6530626 0x196c5a04b0b8996 0x13d415587bd0f46) (w 0x1bae58586eb0a02 0x13341848b991725 0x2c2c375850100b2 0x2e165c3893c8dd7)))) (q (q (q (w 0x1fe25c5c1d313c9 0x270439f4b93822e 0x33ac26681270fba 0x210413e82e31426) (w 0x69410a4c139156 0x11d41558c12834b 0x1bac3df8b0b00b2 0x4ce0a8813280b3)) (q (w 0x1624dac9b508bd 0x16655c86eb06b2 0xcbc135826f030d 0x105c2924187860e) (w 0x2e621accb1f1466 0x72c4f246eb8362 0x5c00a80189617 0x8c43214c138022))) (q (q (w 0x30f60298394986b 0x85a621c04903f9 0x13343ee4c6385fa 0x100620087bc992b) (w 0x16602c84ff1571 0x5dc0b1c15102c5 0x1ee2671c32d04de 0x188c10b4d0583c6)) (q (w 0x350628886889a4f 0xcdc6acc26f11d5 0xc0c6314d379a6e 0x350e1a98d4298c7) (w 0x22fc48c85430b31 0x35de04781e09aeb 0x1d4a099ca870265 0x171c2ef4d798556))))))) (q (q (q (q (q (q (w 0x34b40f081fe9af7 0x35f635286ec83ff 0xf541ce4d7f83ca 0x360e0f285669b03) (w 0x2a6e2ca85931535 0x14044518c5f0fe1 0xaac3db4c5f89fe 0x1cc454d8c5e9b0b)) (q (w 0x16542cb85f304f2 0x110c30287570eaa 0x2a7202ccab900b2 0x6c41bdc37b1ae6) (w 0x2ae6090885c9537 0x82c01d4c5f824e 0x28042f14d738ac6 0x45c28087f49b0f))) (q (q (w 0x1a2628086889b13 0x11f26c5c58f1061 0x20da6c6c8c71092 0x160c26588491416) (w 0x1284676860f107e 0x363e23a84591062 0x1fd245dc8bb0551 0x6645e74d918332)) (q (w 0x1f9c38a8019099a 0x45c08d8111171a 0xa7416089af03a2 0xbd445d4d9384fa) (w 0x100245dc27d116a 0x1dfc6c988bb0566 0xa744fe88b70e16 0xace064827d09fe)))) (q (q (q (w 0x103c303804d1a59 0x2240598a9d017a 0x1c5c686878b04ea 0x1d461c87e3118e) (w 0x6c457d8117116e 0x13fc0d889011062 0x93411282d08803 0x248c319862f0562)) (q (w 0xac630a84cb116a 0x1284168c5870c15 0x20fc32f8c6d116b 0x34443b8877f0562) (w 0x11640b084ff0802 0x1f8a200c0c908ea 0x22ee08b8c4b0332 0x1f1c4018d41099a))) (q (q (w 0x110c159883d0802 0x100668e89fa8567 0x324688c27d053a 0x182c2c38d8e9a83) (w 0x19741bd81950362 0x1a2445d4d8f9082 0x363c3e38803099a 0x110c1598d41107a)) (q (w 0xb6458542b380b2 0xa6a188c31111d6 0x13d457146898396 0x1cc43b88c189177) (w 0x2a0c37b896309ea 0xb6c45384d714de 0x284c02c84430582 0xc5415481e303ce))))) (q (q (q (q (w 0x1164060810714ea 0x1643ec827d08ea 0x944621812e9617 0xb640f382a90622) (w 0xb4a14cc29904fa 0x1bd41d9841f09fe 0xaa40f981f104ee 0x23ac5d183450de6)) (q (w 0x7c60e08443024e 0xaa430081e71a4d 0x23ac1a48715068e 0x3ac14c4277824e) (w 0x18040f389d48533 0xd241a382a905b3 0xc4609388eb0e7e 0x330c26b867b0de9))) (q (q (w 0x116408380190e2a 0x3408d81069833 0xea42504c438182 0xea62b1860f040a) (w 0x9da693cc630551 0x318c576812f03e2 0x7c60e5827d08ea 0xc446318aed025d)) (q (w 0x27945c581cb03e2 0x3cc13e84750532 0xacc4fe80fd01d6 0x185455f88a883e3) (w 0xb044fd863303ce 0x1dc44a7827784fa 0x229c26b8a6f12c6 0x294444a4299971a)))) (q (q (q (w 0x258c3b882771716 0x229c30a84d714de 0x3dc58587991152 0x11640608c4310ba) (w 0x110c02c87d90532 0xa6613e840084ef 0x41c09f8c6d1831 0x304621829914fa)) (q (w 0x7c413b84591a22 0x132c54141f18566 0x24144eb427789fe 0x133433d4311916e) (w 0x1dc415844019062 0x117437b896311ba 0x161c6c542b18996 0x197c1bd860b032a))) (q (q (w 0x363c27f82b1107e 0x344a158c44302c2 0x29bc37b837b91ba 0x1be422f47998886) (w 0x161c41b89e31062 0x197c30585bf0b06 0x20f42218799107e 0x161c20046f980b2)) (q (w 0x1be4420865d0c16 0x7c441e82b10f8e 0x4ba0f8c0590566 0x288a158c0c11886) (w 0x45442e42b3839e 0x29cc5704401821e 0x1e6628c87468df3 0x1e6a4fec1a30f35)))))) (q (q (q (q (q (w 0x16fc54f4a6f8176 0x2a7e2da821694e7 0x33d45648a23042d 0x804102824f05b6) (w 0x74c0408585049f 0x85c40781e89617 0x288c14080370686 0xa84564829b0abe)) (q (w 0x7a62c281d319ea 0x294260cc1b30659 0x74c12749f993f2 0x33d62df8d54849f) (w 0x10b4688c5a30799 0x35ee5bd8d7a9a83 0x34e26c5c21b0bbd 0x34e62af855d006e))) (q (q (w 0x85a6c7c23f042d 0xa74150827f0396 0x108c1c28a3e84ff 0x66c6254d9389fa) (w 0x33f62d48cfc9b2b 0x1a7634e88450685 0x116a6cbc10f0ec5 0x179c5254aa19542)) (q (w 0x168c22d8aa112c6 0x366618689ec9497 0x14046ca4d9b8fc6 0x25d62f389749b2b) (w 0x1f1a52cca5908b5 0x355c3b14d9d85d2 0x10cc3cd4d9f9522 0x14842e686569b43)))) (q (q (q (w 0x368e2ff8a0f0e8e 0x13b23ccc5210f31 0x2b2469c4da58966 0x161c2504ac99942) (w 0x2a861a88aa09943 0x2af269cc49d1229 0x35617180d5028a 0x366e27a85011b35)) (q (w 0x1c0c38289191021 0x150c1a884431882 0x117c14685508e07 0xa3648c88bf0be6) (w 0xed41dc84090729 0x369e1bf87fc9023 0x36a6287838515b5 0x16140ea836b0ac5))) (q (q (w 0xe061c08d229b57 0x43e08a810f0e7d 0x2542506c6e11419 0x14c1a24dad8382) (w 0x23f647e88ae9b5f 0xd44216837f1369 0x63c0bb49b58886 0x58c0bc418f99c6)) (q (w 0xec20b1c26f064e 0x79c6964ce3882a 0x58a193c327150e 0xc9c0c7832d005e) (w 0x58e3228660805f 0x21c40c7c27516a5 0x67420f842d0f36 0x312c16987d9032a))))) (q (q (q (q (w 0x1f2c3fa8501193a 0x34b62658443022e 0x1f62525c3511495 0x229c16082cd12da) (w 0x168c6d5889492db 0x21c44b686370b42 0x258c62f87710cf6 0x36c6ca845d0fea)) (q (w 0x132c2218d2d0f76 0x153a4b6c059114e 0xa3c31b4d2d8526 0x58c4b688a89b63) (w 0x2d3a0b1c05903e2 0x63c3c1496d84ea 0x107c21684330f5e 0x312c1698803032a))) (q (q (w 0x1d4c3df84ff1506 0x110c09381170242 0x1d44b6418f8996 0x24043e686f50f1e) (w 0x18ba480c11b0222 0x1efc30a8d3b0baa 0x10cc465877f1202 0x1c2c0ca841f085a)) (q (w 0xb4c06480df0e0a 0x33ac54188b71896 0xa242218475031e 0x58c32e81f10996) (w 0x12ec50f879c831f 0xc9c43983c91a1a 0x30e40788607093a 0x44408b8a290fee)))) (q (q (q (w 0x271c3ed81b109fe 0x1c1446389190e2e 0x58c0f88443116e 0x63c48884ff0f7a) (w 0x179c56c418f80b2 0xb4e4c9837f115e 0x110c193c5bf09fe 0x240627f8a828793)) (q (w 0x25b60d184330a7d 0xa5c2c181c10751 0x16842d185eb1132 0xcb416086370c66) (w 0x1e7c13a81ad166e 0x4dc13b87f912da 0x258c33c87190ee2 0x132c22e87011232))) (q (q (w 0x4c4221847508b2 0xbc38a43a981b6 0x49c18281210352 0x151c6bb8204805f) (w 0x26ac13a81b3017a 0x7c20f84230f3a 0x4ec29e89d700aa 0xbc3fb8a750336)) (q (w 0x21cc3ed845f0b0e 0x12f434989190e2e 0xf2425d84cd0992 0x2a0c3868705118e) (w 0xa242218475116e 0x13fc42f80db0262 0x19740c783a91222 0xbe02c81f102c6)))))))) (q (q (q (q (q (q (q (w 0x271c266819f1395 0x24c41908bde82c7 0xf2654d87d8831f 0x1eea4e5c1ab0429) (w 0x33dc1e44a29822e 0x110c51487f50a02 0xbc1e4c1f10f76 0x6b410a4ad980b2)) (q (w 0x25b43fa879b04ea 0x117448c8719026e 0x110c56c80db0996 0x164453802f03e2) (w 0x2d3e08d86f495b3 0x54c0ba4d778222 0x292e2658a4a82a7 0x29426d9c1cd11d5))) (q (q (w 0x2a1c55e4db58c2a 0x36de1608aa4957b 0xcda6dcc1c31279 0x2af26ddc1b1150e) (w 0x110c5254abd8362 0x19de16686769497 0xcd26dec4cb138e 0x2af655e830b04d6)) (q (w 0x1f340d8899110ea 0x110c69c89e11b7a 0x30944f64dbd8a8e 0x9bc13583011ace) (w 0x36f416887ae984b 0x2b6401781f11496 0x128462383a89497 0x4c456c847508b2)))) (q (q (q (w 0xea2525c1f11496 0xb4452543a98c8a 0x1f4a525cad9005e 0x246457a8dbd9536) (w 0x1fbc28088af0e0a 0x1ed469c89cb10d6 0x21aa4e5c4431aa2 0x33d46a887b51a72)) (q (w 0x2bd65258ad9005e 0x9bc13589d51849 0x2bd40f888991396 0x35440178ad91496) (w 0x22624e5cad9005e 0x22d43088583188e 0x292c4e581310752 0xbc0f8847508b2))) (q (q (w 0x26d444b43a995b2 0xe5c25086110b06 0x26d245ac47508b2 0x21cc54d87db01be) (w 0x6c455e49b59a72 0x22d416888729397 0x225c4da87bd01b6 0xbc0f883a91aa2)) (q (w 0xe14691402f95b2 0x16451443a98712 0x1f640d88d20916b 0x13fc45a87f519ee) (w 0x1643dd849f0886 0x18a4488845908ea 0x22d601781f100b2 0x32241c482471afd))))) (q (q (q (q (w 0x1ff449987b91b52 0x110c2a185bf1aea 0x1dfc38487370e0a 0x91e42d88b70e16) (w 0x8024dac05909fe 0x1dfc3e581d51a0a 0x22dc384870b0e6e 0x16427f85850102)) (q (w 0x244402c89b5112a 0x22d402c802f0c52 0x17723e5c0590f76 0x28c10b46e38dc6) (w 0x18a427f8910916b 0x28a602c802f136b 0xbc31482471221 0x1992123c0591452))) (q (q (w 0x1e6c3fa8a4b84ea 0x2af60ca81a30336 0x7c21684231355 0x117c55e813b0a7a) (w 0x231c34989190e2e 0x132425e870d0e0a 0x216c1748a83116e 0x110c0b187d901b6)) (q (w 0x1f2c514824708bf 0x91e02c802f03e2 0x1f2e27f8b411151 0x6960d581a51a6d) (w 0x140438c84330a6d 0x1fd43cd8a299232 0x6ac0da89c7099a 0x2a6c1ed87d9032a)))) (q (q (q (w 0x1641e44abd8886 0x2b2c31d43c9848e 0x1f2a565c5b306c6 0x245c45447cb89ea) (w 0x14043e587f495b3 0xf6c30f81868f97 0x6cc188879a830f 0xc463e583db032a)) (q (w 0x1f2c1888c690fb1 0x91c1e4831181b6 0x91e01781f100b2 0x91a1e4c07f0409) (w 0xb4a017c02f0cbe 0x22fc52c42d38b7e 0x1c0c38286131232 0x150c1a884431882))) (q (q (w 0xa343098a588e07 0x1832146c919117e 0xa4c4a847cb8942 0x1774500853c94b3) (w 0x150c1a8828c9403 0xa346a88dbc851b 0xdfc45786730e0a 0x7c2146c4ff0886)) (q (w 0x23f2339c02f0e06 0x36f448b89c709ea 0x7c422186731132 0xa343058583005e) (w 0x11d422c83970f96 0x1e3a146c1f1005e 0x1fa426689c71452 0x6943e68195036a)))))) (q (q (q (q (q (w 0x161c2508a9b07b6 0x1164146860b0c1a 0xbc0f8844308ea 0x1c846ac8330851b) (w 0x328430646738352 0x11d409887038c16 0xa3404c47cb88b2 0x22be128894a851b)) (q (w 0x194c47ec3730601 0x2a6e17488f89453 0x2c7a57ac1b11add 0x2bd427683010966) (w 0x149c47c858d06e6 0x105c58f458d8c16 0x163220bc61f0ca2 0x163622c8c6d093a))) (q (q (w 0x1e543f781d70fa5 0xcd416b8b2095eb 0x2d0618281ad1576 0x2e52612c33b1a85) (w 0x13fc45b870b0efe 0xcc4117830098d3 0xba40d8897b1256 0x1274400886c92f7)) (q (w 0x197c4bd87d518da 0x3542c64801851a 0x1334400883905c6 0x31a4451897b0faa) (w 0x356146865f18da 0x3543db87cb1045 0x26206ac28d0cbe 0x15ac50b428d9aa2)))) (q (q (q (w 0x200c51240d581aa 0x8c40ee458d8f8e 0x171c2e2897483bb 0x1f2e17b864d0c96) (w 0x1fd2400cc990f35 0x6c40d587d919ee 0x25ee123882692eb 0x2252634c4230a69)) (q (w 0x24c41014ca18af6 0x341638c853499ef 0x173a4bdc89b12f5 0x2af441e4d2184aa) (w 0x209c2b688951616 0x35443887bb12f6 0x1cc446e87b8957b 0x1fd413a88008f73))) (q (q (w 0x24cc17a8117065a 0x231c38587170efe 0x20f423c844312ea 0x15b441388951616) (w 0x2af448889b512f6 0x18a422187bb10e2 0x15cc02c480181aa 0x25ea400c80112eb)) (q (w 0x79c67b497b81aa 0x15ac4138081157b 0x21c43dd82d712f6 0x25d406a880115e6) (w 0x25ee55e8af29003 0x20044138575048d 0x16255ec0d51136 0x200455e8b0b8aee))))) (q (q (q (q (w 0x2af618287f49003 0x34de0f4856d1129 0x350e06a83111001 0x91c6a18d371079) (w 0x34de06a889b104e 0x22540f4845f1079 0x26d441382470ada 0x21c444d88011a6e)) (q (w 0xc4441341e981aa 0xb8c41e88010623 0x58a69bc0d503d2 0x1f6441e8d37136a) (w 0x110c0f482e905c6 0x1bd20b1c80101aa 0x7a600b8011002a 0x58a69bc1b30f8d))) (q (q (w 0x79c0ff416392ea 0x354188883c83ff 0xc460b18b0b1002 0x209c123857b08bd) (w 0x35444d883d136a 0x2c2c18881631002 0x74c564431182c6 0x209c123856b1942)) (q (w 0xb8c0b1839708b2 0x2c2c06a889b0622 0xd8c4dc40d582c6 0x1884270864082c7) (w 0x33e18780ce8623 0x28ca187c4350169 0x2a444bc445f8b9e 0x26d63118a9e9003)))) (q (q (q (w 0x18ea2f0c5a10bc1 0x20ba4dcc5b309d2 0x26d43214a9f87ce 0x117a16ec2dd0c7e) (w 0x2a7c31d445f882e 0x16d461a8a22936b 0x2a7e46e8b949447 0xfd2538c5c114e1)) (q (w 0xd8c27484370122 0x3c450f4ac98b66 0x5dc08a80e4943f 0x2c2e07a8cf281cb) (w 0x267a61ac57b18e1 0x1124285499f867e 0x28562b98a148a17 0x3382410c33b1041))) (q (q (w 0x141c64c4c71891a 0x26ae19d89aa99c3 0x2092679c59119f9 0xcf41d448258b22) (w 0x29c62c98a708753 0x345a230c0df08c1 0x15d44c94cfd8892 0x4ce0d481329327)) (q (w 0x61a169c57505a5 0x15ec5db41878cb6 0x345e2fc8da2976f 0x32ea63bc99f18ed) (w 0x17fc2388559046a 0x139c14e85f90c82 0x156617781010542 0x345a53dc57114f5))))))) (q (q (q (q (q (q (w 0x15e45494317862e 0x21d466187be9527 0xc3e052830e9977 0x345e3e680df1061) (w 0x365a6a1c1270e7d 0x18844174d59822a 0x35d66c3853c9adf 0x361e07684511299)) (q (w 0x105a6cbc4bb1399 0x245c3df4da3860e 0x1e826d4c4f509fe 0xcc43c182e90342) (w 0x36f60ca83051682 0x1e843c182e91575 0x36f43d18199033a 0x1a1c3534dbd832a))) (q (q (w 0x328e2738ca28d4f 0x252a6dfc03508e5 0x23626e0c33304da 0x5f240cc61f1032) (w 0xcda6e1c08901fe 0x1d1a457c331115e 0x85a6e2c4dd09c6 0x17d45e8425184a2)) (q (w 0xb0c16486b09b8f 0xb2600f85508587 0x28ea6e4c0ed0ec5 0x3b442e4a3b81da) (w 0x1a1e343809c9b97 0xdb400a80170685 0xd1c238436d86e2 0x540088b71002e)))) (q (q (q (w 0xe841a7838096e3 0xcfc23b43818746 0x1b541af4dcd867a 0x37460cd87e29b9f) (w 0xcfe19e833f1361 0x20524d8c1b31575 0xd842384dd39272 0xef41e085249bab)) (q (w 0x37662de87689baf 0x376e26e84e301b1 0x3776019802d0169 0x20ba6efc09f0169) (w 0x375c1ac8de189ba 0x378e30f8917060e 0x379626e844f08d5 0x379e1ed818b122d))) (q (q (w 0xf6a6f4c5ff0551 0x1844384deb8282 0x3c6054ded8f36 0x37be6a888149817) (w 0x11c26f8c9051185 0x4400a8347020a 0xdb62d9836d002e 0xc34659818b1731)) (q (w 0xaa40f189129be7 0x32962738ca49beb 0x24526fbc0610f3d 0x11246914915892e) (w 0x348e62088fb1902 0x4126fcc2ab1509 0x2eb40bd4dfb8182 0x37f60da879e975b))))) (q (q (q (q (w 0x14e409b81990f41 0x3806268853e9bff 0x8de05c8237004d 0x9a701c1ad0171) (w 0xb5c5798b21014e 0x6843c14e0585ce 0xb8c6ce4e078f42 0x382603e83b89b3b)) (q (w 0x29b25cec6131739 0x17a41694b97972e 0x23745cb42d39326 0x2e5e2148e009327) (w 0x14d226dc6dd09b5 0x23b236ec42909a2 0x298a700c5c1070a 0x11046534a6386ce))) (q (q (w 0x1f740cc87f8994f 0x14e42608b249c17 0x16fc6444e0d8a7a 0xf6c6f18dfc9913) (w 0x19320d2c1a50866 0xb4c3ee4dfd85f2 0x16141dc4e0f9732 0x38461b384990102)) (q (w 0x329e6bb8ca708f1 0x329c07c80e9169d 0x1fe25a7c41f1c22 0x329e5cc811705a6) (w 0x139c07a837f1619 0x664302842d1c1e 0x329a586cc57032a 0x2c365868c57032a)))) (q (q (q (w 0x329e0df899310e9 0x25e26bbc78f036a 0x35144c981a50cb6 0x26423a84331aee) (w 0x12ec29e8755161a 0x18143af871f0a72 0x14f429c84bb169e 0x1d543af88c70e3e)) (q (w 0x69658680990c0a 0x329a5a7c441156d 0x6643f34ca7832a 0x3d408b811b0032) (w 0x2046858d5701f2 0x1d526bbc1950932 0x6946bb8605194e 0xd7a0d2c099161a))) (q (q (w 0xd7e1d0839d003e 0x2c361af86d31a69 0x6945f180cd0349 0x32c33640cd88ea) (w 0x41431641a581ae 0xa1453a87af194f 0x378c227825d18ae 0xd645198cd115e6)) (q (w 0x368c0c381951bce 0x196c3348b7f060e 0x26423a89171732 0x264c3aa41879b52) (w 0x1efc6d48b7f8c0a 0xeca0c3c0cd030e 0x93a6bbc58506ce 0x2d3c5a5424f8b0a)))))) (q (q (q (q (q (w 0x240c16d4b4f8a8a 0x2d3a481c27d05da 0x9f404c89031716 0x2d3e15581869207) (w 0x29d41428ca71061 0x378c12e844f18ae 0x379c22f835919a2 0x19a41838da318ce)) (q (w 0x19145a78a850cb6 0x336066809908ea 0x3345a78b7f1081 0x13d46fc8186819b) (w 0x2b8a066c0cd09fe 0x1f9418a85650c3e 0xd0619e834110c6 0x198a1acc9030199))) (q (q (w 0x11f444c80410592 0x22fc46389930276 0x1d542f6844b0d26 0x181455b87610eae) (w 0x3240e08433085a 0xb8c5c68b911716 0x2640668359030e 0x1cfa020cc1f0a7a)) (q (w 0x21645c6812701de 0xb2627a891719d6 0xb221acc5851319 0x264066804109fe) (w 0x4846a1404188ea 0xcfc27a8340819b 0x231c3988dcd08fe 0x10602086050eaa)))) (q (q (q (w 0x1b12164c2ab1b39 0x1e2a19fc79f166e 0xb2415587e31496 0x66c0cf81950132) (w 0xb260c380410346 0x253c3e0812717cd 0x66c16482e30ab2 0x1060c38041033e)) (q (w 0x20c20c3c011068d 0x15dc3d742c98aee 0x1062b980408683 0x1d4a23fc44f141d) (w 0x17c1cf46638206 0x1b161c4847c873f 0x2b7a3b0c44b08f1 0x4f242cc37f11f6))) (q (q (w 0xbf451848fb8712 0x283e13a8a2e9207 0x1c5c463873110b1 0x14f4517c05b00be) (w 0x1f2a518c37f1336 0x24bc0a347cb92e2 0x2abc65a8b4692e3 0x126c150829d0bfe)) (q (w 0xd445f24a4b81f6 0x197419a4aaf8af6 0x2d1e357882295bf 0x9f450982991045) (w 0x4b437782ab1072 0x21b25a7c887024a 0x2e3a5f2cb5b085a 0x22441a887e112a6))))) (q (q (q (q (w 0x1644265865d1aa2 0x111c0054ca781b6 0x2c5450881e500be 0x1cc437389630ace) (w 0x2e3c1c187250e5a 0x22442168351079a 0x329c44f89650b06 0x16542c982090b22)) (q (w 0x21b441180db10a6 0x323c43d8c470922 0x8264518cdf1146 0x1f522cacb47110d) (w 0x132c269887b1692 0x1d2c38f89cd0976 0x1654436842d16b6 0x33b4307889f0ad6))) (q (q (w 0x221c09587f10336 0x15d421688e68b2b 0x164432c889f0996 0x227a411c5930b2e) (w 0x214e25d84cb16a2 0x214c5b989dd0ee1 0x149c2aa8b1a90a7 0x182c57589e517ba)) (q (w 0x2244429889e9123 0x1234436887b1046 0x1fc40cd85950922 0x226c10488390256) (w 0x1edc4518887169e 0x1bba104c887023e 0x165653e8125025a 0x2d9c2838a9f0ecd)))) (q (q (q (w 0xb0409582e30fe2 0x20e22cac8870b2a 0x82408f85951b0a 0x165c6164595910e) (w 0x4ac3f8819b0a0e 0x102c6a3459790da 0x226c5a385969047 0x82408f87b70b2a)) (q (w 0x168c67c4209910e 0x134c16689d08b2b 0x14ea429c19f0b2f 0xf8404348918a0a) (w 0x2596269896e87c3 0x254453d81c314e1 0x1c1438488bf0e6e 0x1fcc2f4861708f6))) (q (q (w 0x16b41bf85a30c62 0xcd23f9c7670e4a 0x1d224e8c2030c0e 0xaac3d8425784ae) (w 0x20cc06a88348e93 0x1ecc155888a94fb 0x7f42aa81e0953f 0x18443345558406)) (q (w 0x3543874b1b8f22 0x24c41974b478082 0x1b0e36182a89693 0x2d2614182a31691) (w 0x38125a7c351171d 0x3546774b5185d2 0x161404c4b679772 0x30b60fe809897bb))))))))) (q (q (q (q (q (q (q (q (w 0x1932653c06d0131 0x11fa66fc5030b8a 0x16142b1447f89be 0x15d45024cef86ce) (w 0xe4e2428392940b 0x121609681250685 0x20c26a1c60511e5 0x5626a3c78b00fa)) (q (w 0x12220acc62305ae 0x16c26c2c345068e 0x2ca22d8c6b30e7a 0x74440e473d8852) (w 0xa7c08d81110e1e 0x310c35e4b2984fa 0x11f2079cb2901e6 0xb4a35ec77b0e0e))) (q (q (w 0x45c3f54b2989fe 0x36a6217899a9887 0x373630c861719e5 0x18340f6814104ad) (w 0x2ca443c89871aa2 0x14040f1811b1226 0x45c3f5811f10ee 0x23cc623888283db)) (q (w 0x34ea6f1c1310c06 0x15b46f185bf0df2 0x2a2c63688791102 0x180c0f6886711e6) (w 0x78c08f88770262 0x1be60e681fc83db 0x5045948b991105 0x4c43018c6d11e6)))) (q (q (q (w 0x2c826f1c11f10ee 0x2afc3c883350506 0x28fc441819d060e 0x5041bf842d1652) (w 0x1fac280813111e6 0x183408f8877022e 0x2a420f6c1ed0c06 0x2ca4098886711e6)) (q (w 0x232c4c087cf0362 0x261c2df8d3b0ef2 0x180c6f1888103da 0x47c43b80f31066) (w 0x3ce088811b0e1e 0x1fca0f6ca710bb9 0x11f23f9c5710a86 0x2cb6463813d165a))) (q (q (w 0x20726f1c645130d 0x378c07984750e06 0x20745948882903b 0x378e01689a2903b) (w 0x36213fc9fb04fd 0x29f26f3c51b0a2a 0x1bc26fcc8350082 0x196422f4e058b06)) (q (w 0x36061ec8d809c1f 0x176e2d185db06bd 0x1172709c3ff1279 0x2ad44914e1592fa) (w 0x132c5578d04956b 0x83435b82689c2f 0x17942ee8245041b 0x385a35bc5a3058a))))) (q (q (q (q (w 0x16a445c4e17885a 0xaac3b148b9869a 0x386e0d182689c33 0xe2e2b3838b0ac9) (w 0x2c125f6c4bf17d9 0x25a42a64b058bce 0x340a4b4c5ed0976 0x130c3194d03823e)) (q (w 0x12442c386088987 0x12245ae83b08c13 0x381670289a096bb 0x2d2a70ec5a90c5d) (w 0x135445c4e1f84fa 0x22e6640893c89ab 0xa72710c48d08dd 0x2172711c27d13f6))) (q (q (w 0x25ac0f4849118f6 0x29b46af877b085a 0x18042838d850c26 0x4ac13e87e70a52) (w 0x1d4c32283470692 0xf2c1df83c5023e 0x1d8c08f8d789c4b 0x1b5c1c54e279c4a)) (q (w 0x1f9a715c6ed1c53 0x197c4d04e2d8256 0x1c52717cd510b06 0x168c1968c1305d2) (w 0x17741318195033e 0xf2c2168d150a7a 0x1d0438b83bf078a 0x2d246b6882e9c63)))) (q (q (q (w 0x184c154865f0d92 0x358c53681e30e2a 0x15d471888dd0f72 0x1abc71786f50de6) (w 0xbd41a183490de2 0x1d1c2df811f0ea6 0xf2c1df83c51c4e 0x2d242838e2c9693)) (q (w 0x1c5c46e89329693 0x1bd46b6c42d0a7a 0x141c0cd8d850922 0x4ac3a987e70a52) (w 0x19141e283cb023e 0x268458b45299692 0x340a37ac56b0af2 0x217471287630556))) (q (q (w 0xefc1e283cb0a52 0x340e26585348a53 0x1d8c6c2c2991715 0x1bc2712c2ab0de2) (w 0xd2471287471c5e 0xefc1e583c50686 0x14fa712c11f0ea6 0x1b8438c8b150272)) (q (w 0x10b42658aaf1c4f 0x18fa716c3510af6 0x1f9c0cd881b0976 0x187c32d8b4305d2) (w 0x38b440487151826 0xefc1e583c506a2 0x47c3a985290e7e 0x3894379857b085a)))))) (q (q (q (q (q (w 0x2afc34482d89037 0x1bc43b1827d0532 0xd24647885d0556 0x17a452842d9868e) (w 0x246446580c908ba 0x181426587571526 0x15e43b18e1f0e2a 0x387e1a383490556)) (q (w 0x1d1c716c65d19b5 0x1bcc40d81e91c3e 0x1d4c16c870f1c4a 0xf14294873f023e) (w 0xcc216cc3bf0796 0x14a632a833515e2 0x1bf240dc5811341 0x2bc622e89f3160a))) (q (q (w 0x99413384fd1279 0x77c2f2853d097e 0x9960d1843312da 0x125c24c8d7910b9) (w 0xefc1e283cb03d2 0xd1c1a1846b160b 0xed403f843a9c3f 0x3d46bc4e25875e)) (q (w 0x161c42e8b4709e2 0x2ee41a283431c4a 0xf141e581e905b2 0x11bc70f86f1077e) (w 0x2c1658283470686 0x206c42e8573048d 0xd0c3778349162e 0x2ee438786f103d2)))) (q (q (q (w 0xf2c16c8b0516ce 0x91a6bcc3c5077e 0x1bbc1a4885d0dea 0x2d9c3878bb90686) (w 0xf141df83cb05b2 0x1854629873e9c3f 0x1d4c26580db13e6 0x35e42d18e1f093a)) (q (w 0x2ee422186f103d2 0x2c145b387150e1e 0xf141df83cb05b2 0x15ac2c382469af3) (w 0xb645dc86ef1af2 0xefc1e283cb03d2 0x91e582870f0de2 0xf2c16c89751771))) (q (q (w 0x2c1438783bf078a 0x1d1c2c38e24960b 0xd0c3788247160a 0xf141e581e9068a) (w 0xd0c7124247877e 0xf2c0f48587068a 0x1bca582c3bf078a 0x2d9c0f8881b0ada)) (q (w 0xd2458284970e1e 0xb645dc83430dde 0xefc1e283cb03d2 0x2f9c238481b848e) (w 0x18da582c4bb09a6 0x17be2d18b110bde 0x232c4d08b678de6 0x1c3c1a38b050eae))))) (q (q (q (q (w 0x1bd430286ef03e2 0xd241a182470ec6 0xb645dc8b470e2a 0xf141e5881b10ba) (w 0x16145b34d79877e 0x1d5c4658b051af2 0x1c540f483470c0a 0x2d1c37a81f10e1e)) (q (w 0xd241a1881b10ba 0xefc1e282d91772 0x91c3b186ef0796 0x91e46585ee83d3) (w 0x11aa2f7c19f190d 0x7a437846f5892e 0x348a40dc57503d3 0x26825b3c8c70e62))) (q (q (w 0x1a0c58b4d238b06 0x266438c8055048e 0x304a123c42d139a 0x2c14123819f177e) (w 0x2ca439f8b4b0e2a 0x34943a9837f0692 0xa2437781f10e1e 0x7a41a183471036)) (q (w 0xefc1e282d91772 0x91e378827d0796 0x8e42b08231152d 0xd0c1a48e048473) (w 0xf1416c8bb901aa 0x3442341c3cb077e 0x1a0c37983510a86 0x7a41bf8575085a)))) (q (q (q (w 0xb645dc80d50e2a 0x1a0e1e583bf078a 0x206e2168aaf1419 0x354c16582650d6d) (w 0x232c4ff87170fe6 0x31043828709118e 0x1bcc3a9856b085a 0x1974717884f0c16)) (q (w 0xd0c19c86ef0692 0xefc1e282d91772 0x1a0c38781e90796 0x1cfa123c2470ec6) (w 0xb645dc82471652 0x7a41e583bf078a 0x18a469186f30b46 0x91e1a48343077e))) (q (q (w 0x13d441784bb1099 0x187c32c864f1aa2 0x2ee42ba83270e7e 0xf2c1df83c505b2) (w 0x91e123871503d2 0xf1416c8cf51771 0x7a42bd83cb077e 0xe0402d8b6684cb)) (q (w 0x1db42e08753132a 0x18bc47380f50ece 0x11ac23784bb09e2 0xd1c1a183390dde) (w 0x112c2f486830e1e 0xf341aa834f0892 0xb645dc837f085a 0x168c1e583bf078a))))))) (q (q (q (q (q (q (w 0x7a42f6857b0e2a 0x1b842978670864f 0x199c02d8381151e 0x112c2f484fd1a6a) (w 0xf341aa834f0892 0xc3456f43818bda 0x68c3f3876504ea 0x3192338c1950336)) (q (w 0xdfc2d1857b0702 0x12ec4cc4381885a 0x324336847100b6 0x19c46c983810776) (w 0xd54193849b0ea6 0xce437783cd069e 0x15ec224844b0bda 0xb645dc837f0b46))) (q (q (w 0x1bcc132873f085a 0x91c38a83491a46 0xd0c1a386830e1e 0x7a41e583bf078a) (w 0x13d43388c64848f 0x1964427864f0ea6 0x91c594873f0c3e 0xb645dc86830e1e)) (q (w 0x7a41e583bf078a 0x40470c42478de2 0x128c235846f09e2 0x1c3c1cb83470686) (w 0x2ee45a3857f00b2 0xf2c1df83c505b2 0x1d4c0f4824710ba 0xb3c6bd893c84cb)))) (q (q (q (w 0xc9e26c84c7058e 0xd2621684f70a69 0x34d4369837f06bd 0x18bc29a83818b52) (w 0x16419c86ef14a2 0x1b9c3ab88cb0afe 0x1c5461d875f0e3e 0xf1416c8bb9168e)) (q (w 0x91c42e83cb077e 0x11c2263c1e9085a 0x12ec2698c131616 0x1c3c1a38343098e) (w 0x2d1c38a857f00b2 0xefc1e282d91772 0x7a4123885d0796 0x168c1c044c784ca))) (q (q (w 0x16419c86ef0c6e 0x1b9c3ab88cb0afe 0x1d7c38f842d0a6a 0x21745a387151876) (w 0xf1416c8bb9048e 0xce60f483cb077e 0x1794131830d0659 0x1f9c19c82c10c56)) (q (w 0x14fc29a81950a02 0x1d7c38f857f085a 0x7a461d875d13fe 0x1c5426386150e7e) (w 0x2ee4123885d168e 0xf2c1df83c505b2 0x16438789a70673 0x91c42e81e90afe))))) (q (q (q (q (w 0xefc1e282d91772 0xe061a183470796 0xe0407a84d30031 0x16438782650672) (w 0x21745a3857f0e2a 0xb645dc81e9048e 0x661e583c5077e 0x2812123c5e908f5)) (q (w 0x996221845b1366 0x2a8219cc4370765 0x11ba1c0c5e90bce 0x14455f43bf81f2) (w 0xc9c552405184fa 0x168c30a89c51a66 0x1d5446e87571196 0x18ba193c75d13fe))) (q (q (w 0x46c3a843c58702 0x19c6ef43cb8222 0x17ac2f889f0898f 0x327226cc6c1052e) (w 0x1fe46758a4f0bd2 0x17c60d584d308ea 0x354315c4cb1155 0x22fc368845a8ce3)) (q (w 0x33ac63246839232 0x51c194860c8d6f 0x291c2c381fb1496 0x24ec24d882b03a6) (w 0x2162360c8411106 0x1cc437386d1873e 0x150c392872d118e 0x1b9450246ef86fe)))) (q (q (q (w 0x18e4239842d0696 0x1bbc2a785a31156 0x113414e888f06fe 0x150c43185ff0882) (w 0x1cfc01e8bc50c1a 0x15ac2c38875087e 0x1b4221fc60f1132 0x218c096888f06fe)) (q (w 0x1cc4373803d0a86 0x153c392872d118e 0x161c43a88ff0b46 0x32f42a181c10c1e) (w 0x10fc077873f0c1a 0x74c44c81d10382 0x794353809c887f 0x2a04ec05b00c2))) (q (q (w 0x4ec1cf81e5017e 0x2743498a190086 0x92434d8185080a 0x2b6c386870905ea) (w 0x66c4618df51226 0x9f406687f919d6 0x218c2a1857106fe 0x21d444c88410f7e)) (q (w 0x220c246888f092e 0x220c0e981d1087e 0x22a436087bf1082 0x10e267853e8017) (w 0x155c237409d884a 0x2e005882a817f 0x2ca0c2c0391b7d 0x6cc1cfc0bd081e)))))) (q (q (q (q (q (w 0x10fe1368a86880b 0x223a2abc3e50875 0x2912307c11f18fa 0x32ec4bc860f01f2) (w 0x20ac3fc849b0262 0x7ec523460f9152 0x18e607c810e83f7 0x12ec62089050a7d)) (q (w 0x654087888f030a 0x2fc0a38441089a 0x161c43a842d0c72 0x183c0fd849b148e) (w 0xaa2087c82b1152 0x2a3a0c2c0cd1b66 0xdfc10a81ad1bee 0x34c39087dc83f7))) (q (q (w 0x21d4447842d03f6 0x245458e856b03f2 0x1e7a0fcc7bf0c16 0x67c0d187dd03ae) (w 0xcd411888ea83af 0x7ee0d68aa904ea 0x75e3df81d703f1 0x63e0eb81ef031d)) (q (w 0x19920f7cbb710e9 0x17fc23741f98352 0xe401a818513a2 0x2a1c06681e70056) (w 0x6a40c781f9063a 0x263c0f7418583ae 0xaa40ea81f31132 0xa0c0c7c1c1019a)))) (q (q (q (w 0x7fc303846e83df 0xe40ea80350bfe 0x24c4066818f042e 0x734066418f83de) (w 0x1f742698b37031e 0x75c0bf8289030a 0x33405187c4830b 0x9d40bf833f150e)) (q (w 0x67c0d187dd0f3e 0x1efc4888185032a 0x22a4415810f03ae 0x6162f58aa4819b) (w 0x113401c80351c41 0x220c066800a831f 0x354467881e0819b 0x328c3118621046a))) (q (q (w 0x139c4888ca505d2 0x20ac14488a90c52 0x7be0cd8c7c83af 0x243c39641f98f7e) (w 0x32fc4a884f503ff 0x3b444c873f0b46 0x63c52180bf0b06 0x7e4447848d089a)) (q (w 0x66c5fa8875085a 0x22ac3fc87bf0382 0x43c41588a903ae 0x223c2c18a42817f) (w 0x134c5db81f91132 0x63e3df819711fe 0x15ac2a1842d1461 0x182c4478ceb1132))))) (q (q (q (q (w 0x21d40c78b1d1aa2 0x2fc3ee819717ea 0x43c3df80cd0ff2 0x218c454800b1056) (w 0x2d8a005c1c11106 0x101400840bf824a 0x42066c4e509be 0x2fa087c4e509be)) (q (w 0x1efc155884103a2 0x2fe005882b023e 0xaa449f81eb0e7d 0x744631827d0532) (w 0xaac41588410396 0x65e25a815e831f 0x63e005818f1105 0x18da0ebc45117e1))) (q (q (w 0x21d20fcc2cf0b56 0x8562808499079e 0xd40dc85f11a0d 0x104455821512f2) (w 0x220c5c981431082 0x1efc05f888f0016 0xa5a005c82b031e 0x1cac33c876f030a)) (q (w 0x2fe2d189510e5e 0x22320a1c369077d 0xf1c2784185823e 0x160466c418f877a) (w 0x13fc5e64215906e 0x2ed41c680108463 0x102c1f280d8846b 0x33bc41b433f8966)))) (q (q (q (w 0x97e12f80aa877f 0x10163b68729169d 0x224a25ac0750131 0x161c40a43818702) (w 0x47408987628b03 0x10d467185d08227 0x126c62345eb80ee 0x342c0da878a8be3)) (q (w 0x355440a84331062 0x13fc30a85bf15ee 0x20d42d185f11082 0x196458e45ff8ada) (w 0x33b441f460f907e 0x150c2b88ada8c73 0x18e447784971092 0x32cc51984f50b7a))) (q (q (w 0x116441f86590c06 0x18e641b860f106a 0x1f8a332c8190601 0x13d429085391be2) (w 0x29ec4ee87388d4f 0x67c35381f70b7a 0x12ec2738ddb0f8e 0x126c3d488490cca)) (q (w 0x196430188ef092e 0x20fc307883508b2 0x20fc6768639106e 0x7de41f86591bde) (w 0x183e41f86591bdd 0x1e2a31cc1190fc5 0x1b842768acd0366 0x193c2bd8727078e)))))))) (q (q (q (q (q (q (q (w 0x18240df883113c6 0x183c41b8833102a 0x2f4425d8c270f52 0x149c6f3861f0616) (w 0x24ac2d081f714fa 0x20fc32c830105ce 0xc2e2418cec837f 0x7dc53e81bf1966)) (q (w 0x7fc5a741bf907e 0x20520fbc56d085a 0x29f441881ff8d5e 0x29b2293c83f08b2) (w 0x1b5c3568bd50c36 0xff471546098db6 0x23bc6e943fd8d9a 0x149e30188310a4e))) (q (q (w 0x149c0df8b291081 0x199609587e28c1f 0x141c31c46a78a0e 0x20d4364883e8d5f) (w 0x4ac41a46c18c1e 0x18e631c87a88da3 0x66c6af8ae703ed 0x367433987e30a0e)) (q (w 0x278c21688090f8e 0x309c6a887a9106e 0x20fc36088330cbe 0x149c1cb81bf1082) (w 0x1f8a0dfc60f106a 0x6fc40a41f78a0e 0x149e0928762837f 0x169c50a821b12a1)))) (q (q (q (w 0x1f8c27f86d08c1f 0xfb46f146738a0e 0x1b060ea855d0abe 0x290c29a84cb1065) (w 0x2ca43bf88350e3e 0x10b40df861514da 0x6fc30a8b128dcb 0x20dc2d18af68ddf)) (q (w 0x19cc372856b0b06 0x20f421681bf0c2a 0x1ae470d899a8ce7 0x98c0fe869f00aa) (w 0xd540e0821b038e 0x153c2f28b8703c6 0x1cb439c8569079a 0x21243b585430e96))) (q (q (w 0x323c2f888350f52 0x15d42d18e171066 0x354441b8397085a 0x14da10dc1bf0cba) (w 0x1b8438c83a30272 0x6fc557883686ab 0x15c4713865d1aa2 0x278c0df84cb106e)) (q (w 0x14de1cb865d1aa2 0x20d429b8c270f51 0x20dc2b8883903e2 0x259229bc65d1aa2) (w 0xcbc3e381950582 0x24c4186821d066a 0x366c28086270fc6 0x20dc0df8c8f106a))))) (q (q (q (q (w 0x15a627a865d1aa2 0x86c2b485371065 0x20f43398841085a 0x2c4c29d421b902a) (w 0x1f1c3c584d30866 0x18540ca81b1036a 0x2a446ac4537837e 0x6740d087e30f8e)) (q (w 0x1f8a2b4c4330a76 0x24bc07c81991ab2 0xd845a245f19066 0x12c1d880bb016a) (w 0x14ec0f4841f00a6 0x20cc2f880f501f2 0x355c0a380c91202 0x1bbc2b4878b1a8e))) (q (q (w 0x47c41a84ff0a6e 0x20da0f4c831093a 0x20cc4978a630bfe 0x7a425d84cb09a6) (w 0x7a60df8831023e 0x14d420f8a510429 0x8560df86150dde 0x14de2d1856d171d)) (q (w 0x1bd41a58367106e 0xde422082150976 0x232c383847d08f2 0x29b43bc877b117e) (w 0x6fc30a883311de 0x85641e821b1062 0x110c48081351895 0x1ea40df82150996)))) (q (q (q (w 0x85641e821b03d2 0x15a626584431235 0x358a2f8cbf51029 0x168c09a89f711ba) (w 0x132c4f388370b2a 0x20d42f88833037e 0x20c40f487a9042a 0x26209ac83d0436)) (q (w 0x7fc41a41e997ea 0x86c418813509fe 0x34841974135907a 0x160430541ff8ca2) (w 0x4d442088310cba 0x365209ac83d0436 0x14d210ac4430996 0x3734319421b934a))) (q (q (w 0xb04543823f0c6e 0x6c45838dba8b03 0x2abc38c89cc8b2b 0x13d427f8a5a8be3) (w 0x19ce0cc87c68bff 0x2374304c6090715 0x10141e2469f8e62 0x2a7421f8aba878b)) (q (w 0x305466b8390880b 0x97e20d825e8723 0x1e2c3f18d9d1551 0x106e0d1819b033e) (w 0x10fe0d1819d0c71 0xf8a1acc1d506b1 0x10d42b9878b087e 0x37e235ccdf9083e)))))) (q (q (q (q (q (w 0xc1450746e5823e 0x1bc60958df88ddf 0x12ec20f8507158d 0x267235cc6b90592) (w 0x103435c88410cb6 0x1bc43f146b9867e 0x17ba35cc6b90de3 0x1f1c37287a90ae6)) (q (w 0x107c35c80d909c2 0x199235cc3e50976 0x12ec20f8c870336 0x1b962b9811f0f52) (w 0x1bce1c1837d1849 0x1e2a37ac44d0911 0x45c3d481a30f12 0x1604186819302a2))) (q (q (w 0xfdc20781950fc6 0x137c06c8c870d8e 0xcfc25d841f105a 0x20d402c883307ca) (w 0x18143ab88cb0dca 0xcfe35c883f0ae6 0x1b1c0cf89db0fc5 0x107c3e384bb190e)) (q (w 0xcfc2b986e5106a 0x1d7c38f8318867f 0x20d419f88410c0a 0x12ec20f85730dca) (w 0x103e24686f4867f 0x13aa19fc33f0269 0xf941e38409081e 0x16842d183be89d7)))) (q (q (q (w 0x160622b8e14877f 0x20f235cce110131 0x18a40df86c78ae6 0x145c28e80d88dcb) (w 0x1c3e09187628deb 0x18e2396c0231355 0x321c31cc199033e 0x19046ce84cd0e5f)) (q (w 0x6fc41e8df90c42 0x1cfe19f841f0c52 0x21943a5c5bf1081 0x1f1c4ff8b4d0ecb) (w 0x132425e84cd0eba 0x1e2c21f8c870c0a 0x20b406c83f7086a 0x20cc20f85470dca))) (q (q (w 0x20f46fc833f0f4a 0x36723b5c629037e 0x17d43c586411aba 0x1cfc3b58163086e) (w 0x1e94419841f0dca 0x6fc41e8df9067e 0x2a6c3b2473f8c52 0x13343ae87c713fe)) (q (w 0x321c30284c9097a 0xfdc21a878b087e 0x151c372882d01b2 0xcfc3d28833083e) (w 0x18a40df883d1bf2 0x27fc2df8ae8897b 0x18143aa875d11ba 0x26dc42087e30a0e))))) (q (q (q (q (w 0x1b943e38d9d1536 0x18a40df883d1bf2 0x17745a1874a8ecb 0x1d740cc89ff0fc6) (w 0x1b946fc8605190e 0x133431481bf107a 0x37e43d288330eca 0x1d2e31481bf107a)) (q (w 0x1cfc2d083e7097a 0x105a25ec41f067e 0x371c511441791fa 0x14d2107cc63041e) (w 0x36742fb85ff099a 0x17fe5ab86430c76 0x1f1c6ce81b31b81 0x1e2c6a387a918fe))) (q (q (w 0xd2c10785ff0866 0x12f41cb83af076e 0x1d7c38f87571232 0x20cc302875d13fe) (w 0x37e42df87a50dca 0x83e31481bf107a 0xbd419981ad0fc5 0x191c3248b210a0e)) (q (w 0x17fe31f86130c46 0x67c0d681f70a71 0x17fc6ce8b51099a 0x2ccc133873a83ef) (w 0x68c2f185dd0d9a 0x1ea40fb878b0866 0x21042df820f0926 0x12f42a3882d082e)))) (q (q (q (w 0x1d7c38f875511ba 0x20cc302875d13fe 0x20f46fc87a50dca 0x7de1fb8629037e) (w 0x10fc3668b3310c9 0x151c372882d0866 0x6fc41e8df90b7e 0x4a45d1420f8c52)) (q (w 0x17d42ad855d0246 0x23ac655455d8c82 0x15742d085b50bbe 0x27fc6fc81ad16a2) (w 0x6fc41e86050eba 0x179c1fe45ff8c52 0x17fc3f185070c8e 0x11d441c882d1666))) (q (q (w 0x1d5446e8731072e 0x2104107878b0b7e 0x27fc1fb81f70cb6 0x18143af871f0eba) (w 0x37e43d288330dca 0x12f431481bf107a 0x48c0948b488bff 0x14c4131864d181e)) (q (w 0x15742d085dd0bbe 0x66c5a887e3014a 0x1bec3d485ff032a 0x21042df820f0f16) (w 0x8d41fb81f70cb6 0x1d5446e84bd01b2 0x1d744ff875f0e3e 0x1e9437288330c0a))))))) (w 0x18a40df883d1bf2 0x3ef 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,197370861011038),(5,139649050722388),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,9798992004),(19,515044718053547161499015979150),(23,9482387620504831451221),(31,161631296610313),(32,139102516093015),(33,1585335793680490528),(38,113260906135695),(39,113263121064079),(40,17114243207),(44,66527433515093),(76,168),(78,1585335793479131168),(84,131401304367238),(95,4612140914978658222100),(98,1148555359906676908),(102,547233879157993619320214716549),(103,140200551743647),(106,16979255381),(108,981897982156111924),(110,7969880736940317278341),(113,235851552653329),(114,5030582332148317028609694952005752),(121,136903425990740),(132,954862087519273109),(134,139652943757470),(135,995412629462950021),(137,968372886199894068),(153,7010546467264196223131),(154,12080578612),(155,1585317652208017433),(158,1860047126223577158),(161,7969952822025367265413),(169,66499000473372251483439244),(171,9224371956933029240979),(172,9334908288042517389459),(177,9335097462319832735945),(182,122603667267616),(194,138548733771862),(195,8043730788922128744582),(199,138553297854620),(203,995397782834733202),(210,15089733919008555704326),(220,7969754636150751002757),(221,1153060608666992733),(222,17114833134),(223,136901278269492),(227,1315079681447600132),(228,1315106069726666756),(235,972894630655205523),(236,8707908163811694452869),(238,851279296895164548),(239,1585335793478795281),(242,161631296610310),(244,16711852233),(246,7464194160627692442395349006893100),(247,47833655009305),(248,6235476935654773530676),(251,5132024103121221755933042666799156),(252,1711436584051908637),(253,1153014424413659281),(255,9445881521097049358524),(259,548888),(260,876630),(261,16913375373),(262,3910970979345934680080),(263,61151627840753493064539581247151046673),(266,562997787881627673),(267,12483674284),(269,4612235509265148280892),(270,1153061707238858909),(276,4686022485559986339872),(278,572025878461775904),(280,4686035995259021262880),(282,981902929958609095),(283,515044718533180521813973803150),(284,567044850418962585529831628948),(291,188024743452742),(295,9335083936124767641736),(296,105015844151468),(299,140749233774752),(300,17047609550),(302,16040476847),(303,131402243891334),(306,3394592769464752218180),(315,572025877991956500),(319,99517480640660),(326,17181909221),(332,12685058217),(342,572023678028734493),(344,7896161313540579459221),(345,9335097462319832473769),(348,544759509646406076895413289100),(353,14905446626656480772125),(356,900818889641631796),(360,140754200109225),(361,69825297309769),(364,118207298977924),(365,139100905971886),(366,9445872502353861918877),(373,15385147558010427047996),(377,1135011022027219100),(379,1720444882952609823),(384,17114325164),(388,88520953937948),(389,1148557009912324311),(391,62569327476838052316414088),(392,1139540462795194525),(395,5172628533689108663350128387793016),(396,1585336893997506640),(403,933445177628112948919508942877),(412,70125261608051102956265608),(415,121510062096436),(416,900803496478842904),(417,108311694327940),(418,109411205955716),(419,116008275722372),(420,1585317652476911689),(426,1029997548225148630083092119577),(428,8449626716386238996613),(429,11953868503918762827780),(430,11953940561512800755716),(431,6653432566578965862614287772098630),(438,42041642864817066882996140408101372056),(441,140204712960173),(442,1026932878649892996),(443,1026937276964839556),(445,227057674985559),(448,309517654655852345189689081929),(453,886463599641382993564701147208),(456,77077212341208417008468168),(457,119310435016838),(458,117661570228358),(460,999917878962176135),(461,15906668685),(463,7637744768020833730696),(466,66498779337646440900370566),(468,32039855025575894636969988),(477,15053020595190753755202),(479,527423211899596697263863078964),(481,2150158270771006118244577354039340),(482,37782916828106975731163209),(484,8560194570494699405457),(485,117658012909654),(486,267426484283635819374929559620),(487,66526762426441),(489,107598382910851810973065293),(493,140754468282528),(496,9887945740058032709636),(497,995362045082337312),(501,1153060606586691772),(508,1657384043480211527),(510,3992312526388641358673180506484551290251132960),(512,1116980129031028856),(514,140748227059857),(515,124825649582289029129879566),(519,1121518367436087494),(521,131405062922374),(523,1153061709319807183),(525,9445872475404551594009),(531,940933566386332923277360046150),(533,1612345847780466735),(536,896324638145159302),(542,14027391120),(543,968372879421087761),(555,22885113960),(559,1153061709319487662),(560,309516445619338751469943169053),(575,1148538315798208669),(578,14430019716),(596,1531345375045763140),(598,1531276106215890964),(600,126035018123768025208995866),(602,10268778629),(606,76473118411314723655417908),(609,14020088513048997437500),(611,62871558931741709610090631),(618,14021056788617746817097),(620,37782326446705681499455508),(621,2515281262251981731506388558430236),(629,76171514114190973104431311),(631,138553297895580),(633,995362045082452000),(645,188022595969055),(649,2555846082063747991168796903096350),(659,968372884924825652),(660,9445881521647878914208),(661,6641539518845151330325),(665,96767761965117),(667,195721459179588),(674,1868003),(681,13134644787616005259300),(682,586837986777181534616590286980),(683,121510062309520),(684,139102516584605),(692,4612109404626821054484),(704,37783396443447943907213332),(710,102765336197755125747040308),(711,69824827432992),(714,1153061704151834777),(715,4612235509262530641949),(716,881516070503235683983752314957),(717,7969898772232433369169),(718,13134550210374361653293),(719,1612356293946572838),(726,107599010100150317097787465),(728,307042076882518952194490089516),(732,5132068668660404439587100711616657),(733,138554371571884),(740,38387490355314592152240172),(741,8117414157133615939717),(743,16040706222),(744,7674552683927042113669),(745,12544200348022960726041),(749,54504919637411090817504127237329829937),(752,1657454962382864432),(757,534852666298923245296348700805),(759,4464580490781861847065),(760,4612140932572992053280),(761,1878068121400131634),(772,4259929638372505564529666924368040157550018626),(775,13578406989544683249709),(789,1144052852273684565),(790,8449599694789079015572),(794,563016480653590596),(796,968372879421087773),(807,1153061709118423246),(817,64381978300462753186365464),(818,118209580007454),(819,1787965337157812228),(820,140204712829085),(821,1751958533056086060),(822,1842008532686258180),(823,9924825742699498405954),(824,1143983580826493013),(825,810733698323587103),(826,28253823049),(827,12581242467603137863709),(828,3547445),(829,414379000178745364),(830,3910970977696532979718),(831,3252489),(832,3350793),(833,1032473428561973810413603160100),(834,3350797),(835,14942214005765513011206),(836,846776247694762153),(839,2892057),(841,3547417),(842,3350811),(843,2892061),(844,3547421),(845,3547423),(846,69218419579299602711494788),(847,562167573879150958306676705838098914279490),(849,3350821),(850,3252519),(851,968372884454760500),(852,3350823),(853,14352044320389790793794),(854,14499618272979467206722),(855,7932910683749197013044),(856,1819512527466643500),(857,1842030525603495980),(859,9371909846631967170592),(860,1031441426616492185),(861,136904768676041),(862,210562785665094),(863,3416373),(864,9298203974172413337733),(865,1153025970829410479),(866,188022797295623),(867,136351522299956),(868,139104932782293),(870,193519751372832),(872,98966717513780),(873,3252549),(875,3252551),(878,193520355352605),(881,1481744757793030224),(882,139100301369396),(883,3514697),(884,14942340130748496445506),(885,140204712370329),(886,14610298737421724516418),(887,103365435711633),(888,1139509669891833886),(889,32039855016567046115205138),(890,8228216242956611608628),(892,6494033129601170997381),(893,70125630574459423940616337),(895,11990861078954968186946),(897,9445854479708478316696),(899,3449175),(901,3514711),(903,7932910687048201961524),(904,20605184100368234344513846969725632540),(905,1612344197774909478),(906,1134987379439861884),(911,3514721),(912,140749300818077),(915,126034501659974905484714052),(916,3449189),(917,3481957),(918,262473514794756239832910438421),(919,532368623019176667301347229725),(920,3383655),(922,3449191),(923,3481959),(926,1657385142992019533),(930,7674638256168252801037),(931,1117012568181407864),(932,954846692007116853),(933,5132016672760865979455936163086388),(935,140750239539249),(936,963850593599782998),(937,684627416702812184),(940,13135149190774271000644),(941,900803498022150168),(944,188022797295635),(945,810728206269186100),(946,76472675644405007312650268),(948,1148555359906676895),(954,1724939137671037008),(955,37782953658532082641051652),(964,855787295776956561),(966,7969952794534355206277),(972,9408956492908697215096),(978,1031445275377049801),(981,1031441426146336915),(982,13221699716),(988,1860056472072470566),(993,1531292598487629844),(997,520010609877134895316269239687404719472671),(1003,1711436586065633365),(1007,1612355194434920486),(1008,12544240884268099248148),(1021,8120721461),(1022,196821105025094),(1023,1117003217701371920),(1024,76774759444280291689177214),(1025,810733705034899477),(1026,1657381842846081063),(1027,37783433336941040001228877),(1028,382849953355243545),(1029,114861087508177387602190381),(1030,8412399899736201928725),(1031,9150490364358582894712),(1032,70125667494969168989585542),(1033,71637267518359673010102420),(1035,633901773084911518938060529812),(1037,563005484463366214),(1038,1121512861286957129),(1040,30225949719762040749342724),(1041,552186547153396171486105084037),(1042,32946955232168386186657838),(1047,9445872513899271258316),(1053,684616420914790424),(1058,1031423831812767891),(1060,900818887359651892),(1062,423388948346847305),(1063,140754200207513),(1064,9371972920119111884869),(1065,4612235509262530617369),(1066,7221112276277194897570290918531170),(1067,8560262138231931338884),(1070,1116972980930379896),(1072,99517144924293),(1074,61147003097275227364555517762478899266),(1079,1720444882952626235),(1086,1153061709319880876),(1092,119688268305299409180672066),(1096,12986922203043009396767),(1102,14020088496555383365692),(1104,1585335794619621401),(1106,54406975089944276903559200),(1110,102762421323924269040902169),(1111,1153060607593250976),(1112,188022327492687),(1113,544996035299967056),(1114,837764099362398351),(1115,188022797295701),(1116,59485102989456423724620065657267273772),(1117,1148555356684542047),(1118,1720444882952806462),(1119,3416421),(1120,33249445004552116728627268),(1121,188022327394335),(1122,9408812373322977894601),(1123,3383639),(1124,109957471723587),(1125,3416445),(1126,3121505),(1127,4612235516961863991376),(1128,4612235516961863991328),(1129,4612235513113573171232),(1130,210015244730430),(1131,1130524467246309524),(1132,1153061709319864540),(1133,1531292598621872148),(1134,3383679),(1135,3137917),(1136,84121498599454),(1137,7969952822025367224453),(1138,968391031363379333),(1139,37783433363966486458892368),(1140,1148557009912430812),(1141,12819202207),(1142,1612349146718314566),(1144,940942028867007175288410308644),(1145,977347095474798616),(1146,8006697660041149349940),(1147,3137913),(1148,140204712886460),(1149,1860047126223577095),(1150,140204712960191),(1151,141303955308668),(1153,137451571470490),(1155,3137889),(1156,4685968442363652587552),(1157,226505704210464),(1158,1657391190708453424),(1160,141295700902008),(1162,1153058408100339881),(1163,17114833118),(1164,3416405),(1165,3468402263757861158932),(1166,8707894651363880632489),(1167,3210116318777810616349),(1168,3468402264857373098016),(1169,1720444885033402462),(1170,3449173),(1171,14094852773213029253207),(1172,1139528917520589001),(1174,53199193144132843315757192),(1176,12483698857),(1177,210015244501054),(1178,140754603163870),(1179,3023207),(1180,136903694819497),(1182,262470492037476332793191841836),(1183,117110606307475),(1184,968384434159108228),(1185,11363748325148156264468),(1186,1153060609606779061),(1187,1153061704151851161),(1188,9187509969790390550692),(1189,9445872497403912134830),(1190,9335025395928627650708),(1191,12617949332),(1192,195720318328868),(1193,2924885),(1194,4686022485559650959430),(1195,7969952819276588228755),(1196,1026904286045216792),(1197,210015244730447),(1198,572025878931538000),(1199,3394583759515912765460),(1200,990909029164671124),(1201,3514709),(1203,1134990675222896664),(1204,7221171720671603320452872726536260),(1205,3449209),(1206,193520220708881),(1207,4612140932572186640416),(1208,65287897906419077906595868),(1209,9335052421375286984858),(1210,8120885333),(1211,85838345148890670566637580),(1213,9335097440326915530888),(1214,4612231011163079073852),(1215,1711471770639048796),(1216,1711437685778194461),(1217,53198639728292136364343429),(1218,13208364209916231737417),(1219,1157562007659987028),(1220,7969714102104837128325),(1221,13134568226422340083780),(1222,8560320698775009566884),(1224,69827377684565),(1225,227057674731607),(1226,3449161),(1227,31435539658194322865782792),(1228,31435465871218028161794056),(1230,1153061709319880926),(1231,32039670540121858879045636),(1232,9298203974172413624516),(1233,9298226493818341236872),(1236,4612235508164831182880),(1237,262473514794756239832910438404),(1238,65289853509024612403519621),(1239,12148048020),(1240,140750106108049),(1241,2793801),(1242,9445872513899271258321),(1243,1139531116677685405),(1244,9445872513899338244253),(1245,10330415389651731947528),(1246,8707894634869595381927),(1247,210562785706064),(1248,139100368904339),(1249,139100368904325),(1250,1711437685778645084),(1251,1531270608053510173),(1252,4612172457770047995936),(1253,1153061703682072729),(1254,193520221102112),(1255,12544200349122673680409),(1256,616559730800388944996412424328),(1257,188572553150496),(1258,140204578291884),(1259,193520354983953),(1260,12544240884268099321929),(1261,98966717235224),(1263,114860497212360430753120276),(1264,1026930674592751688),(1266,12617949348),(1267,136904567349449),(1268,66497856896837421320347788),(1269,125906699329709),(1270,1148555360644874430),(1271,1477237857281687620),(1273,37783433354950489835978772),(1274,1711436585126035539),(1276,940942028867007175288410570820),(1277,12685058222),(1278,1116971880478416921),(1279,3481969),(1280,4058770142156770902048),(1281,3984965144865413660704),(1282,1477228511902638148),(1283,13023869734385554604100),(1284,31435465871218028162088992),(1285,3726656680789191213088),(1287,855787294636105873),(1288,12544240880419607224340),(1289,103366241173637),(1290,1657394489981763632),(1291,16980582632),(1292,3481929),(1293,1481701871268823048),(1294,13422952529),(1295,66497856775238581711151237),(1296,1878051627853185044),(1298,1531270608053313556),(1299,1585318751585435677),(1300,9445881522749269909726),(1301,138548733837436),(1302,1148548759614873695),(1303,874017103422742146188581216265),(1304,2109613263440440513365112223170585),(1305,1153061709319880894),(1306,1540300897388240966),(1307,8560320698775009263749),(1308,8117414155483744444556),(1309,66498779238544706425299091),(1310,62870636653085369849487502),(1311,423386199097917472),(1312,423388948615323680),(1313,136904768676053),(1315,136904768659609),(1316,62267059200504391397392520),(1318,1130524467044843668),(1319,4612235509262530633757),(1320,1711436586065633372),(1321,1711436586065240109),(1322,4686036004056255414320),(1323,972895731307806868),(1324,1603340847750225941),(1326,1612349146718167110),(1327,68725584355360),(1328,140749636362385),(1330,954848893111279748),(1331,1153061704957165713),(1332,12101532526851584565256),(1333,636364051308962899783836639368),(1334,210015244730462),(1335,614081130122143145027645145104),(1336,4095582550115855319084),(1337,1612358493842243654),(1338,117658348617861),(1339,66497856833787026402869393),(1340,12581147876616525348872),(1341,1612349146516873289),(1343,881516070503235676836121051156),(1344,136353871331448),(1345,423388948346871828),(1346,1139532763596046388),(1347,12685000861),(1348,1950076232515354632),(1349,136904567234713),(1350,1148515773192667270),(1351,257515709381291294091886362632),(1352,7969898751339095335045),(1353,6678387956155306254428),(1354,1116996073828696184),(1356,1711437685778645052),(1357,140204712886429),(1358,140749300826269),(1359,1117010365533306933),(1361,703177750965524787600768081940),(1362,1711436586065633340),(1363,1585335794620080160),(1364,140750106124433),(1365,841876607301413200737071677508),(1366,4686036011203080978492),(1368,139104932765849),(1369,5192923331761314540496532849467602),(1370,4686036011203483730014),(1371,544992735825420370),(1372,1116980127755960440),(1373,140750106132625),(1374,136352260620318),(1375,17114218662),(1376,4686036011203080994878),(1377,103366240837765),(1378,103366240018453),(1380,9335083938325132976273),(1381,77380587552798586611278025),(1382,12101532526851450413073),(1383,9445881522749269852380),(1384,1067447680156934276),(1385,140749435166880),(1386,5030552625516973389041000359534712),(1387,14020088513048594579485),(1388,1139547060065779832),(1389,4058752124459726594118),(1390,1153061709319389359),(1392,1612349146718314534),(1393,1148555358832672879),(1394,896311993962717318),(1397,1153061709319479477),(1398,12752167047),(1399,572012684321996838),(1400,2535568626940742411793932958859284),(1401,16980091054),(1402,9445759841431925784592),(1403,4686022493257373302864),(1404,7969952822021810364549),(1405,98966315237428),(1406,1130533264211607716),(1407,9298185943824139460677),(1408,14093884498192089202719),(1409,1153061706769105055),(1412,227057674960990),(1414,3657466509564589094519542482551973420594675778),(1415,14315051745353585434628),(1416,126035128867289459990429732),(1418,1477237857281671176),(1420,1032498818955718821412696924228),(1421,7822320286348798533641),(1422,140754200223957),(1423,1153061709319749822),(1424,12483698833),(1425,210015244476478),(1426,1837526928123895874),(1427,64079746868077093224218708),(1428,8523538505),(1429,1585317102317994015),(1430,124831036756731552491823174),(1431,3023129),(1432,136353871233054),(1433,1585336893930381344),(1434,1153060605445120093),(1435,12818825246),(1436,130307430523052),(1437,38386863143490389027299348),(1438,77078171589914098054824056),(1439,633902378470284645574051872888),(1440,140754468200593),(1441,140204712845471),(1447,13134568226422340100169),(1449,62871559003799854209179781),(1450,140204712902846),(1452,1121515609998917656),(1453,202317321011280),(1454,7139943035569870615637854933549088),(1455,562992289518420000),(1456,88521222373392),(1458,4464580494630958309396),(1460,1711437685778587708),(1461,114857251049340193007632444),(1462,1135043458157117600),(1463,15385147564608570695716),(1464,564567156877952006079993413780),(1465,208915598762076),(1466,990910129817329812),(1467,1711436584052031547),(1468,1711436584052023325),(1469,1720444884831576111),(1470,88521356574736),(1471,572023680109625431),(1472,1603340298196131876),(1473,138552894587004),(1474,487301963811348719686286759906399127740460),(1475,1612345847981678639),(1476,109959686258755),(1477,125906699329705),(1478,16980025492),(1480,16980025508),(1481,139648245415966),(1482,210015244607582),(1483,193519214133277),(1484,17114833056),(1485,990910129817288852),(1486,1153060607592718445),(1487,138553766912067),(1488,940942028867007175288410374204),(1490,22951977047),(1491,102762421292397422382063641),(1492,4686036011203080732703),(1493,76170185763930494244798588),(1494,4462669911486872354917104068214924),(1495,1720444884026376251),(1496,1135024764311281750),(1497,3088743),(1499,4612140932572186443808),(1501,1153024871183392913),(1502,1148548762098712766),(1503,14295670941),(1504,1144032513120829566),(1505,7674638255618497020040),(1506,68916741670855888258367620),(1507,13134550210374361784388),(1508,7708157486397782161131526119137362),(1509,1144052854421422175),(1511,4686035995257209094175),(1513,14942434715137905098818),(1515,8228216247351033626654),(1516,1121517267924459668),(1517,1860056473481756734),(1518,15638241481),(1519,12752216230),(1520,13577366645385034596400),(1521,139652339277919),(1522,202323562160232),(1523,959366236432547868),(1524,99516809453716),(1525,959376134184804486),(1526,208915598770267),(1527,7969961829225025052831),(1529,1711471770639106140),(1530,136903493492905),(1531,1153061709319749838),(1532,572024229194235936),(1533,7969930299079227113607),(1534,7969916788280344584325),(1535,990910679573217413),(1536,4686022494356213825568),(1537,572024229194334240),(1538,66498484090639526938181777),(1539,53198639737299335484866695),(1540,12544348966810663755801),(1541,1067478469435760787),(1542,7933050321730756821124),(1543,7674638256168252850309),(1544,1585311054601388063),(1546,1148538315999994054),(1547,12544240884268098854917),(1548,855787295105851537),(1549,5172564151737207329654653166518310),(1550,28253823080),(1551,23690420328),(1552,544992735825461280),(1553,119859250970779),(1554,262470492295739760873408970758),(1556,193520355475529),(1557,4612235516961863475225),(1558,96768164659336),(1559,4686036004056255397968),(1560,7969808679346279424133),(1561,122609909424262),(1562,1603336998251765833),(1563,972865490711117959),(1564,7969754636151019479173),(1565,25233924169),(1566,14362984647),(1567,7674638247921714299015),(1568,188022327492681),(1569,116558500888606),(1570,1585317651738239001),(1571,17114800344),(1572,104465551442088),(1573,423388948346847264),(1574,188022797295689),(1575,544992735825362976),(1576,1715923141249335328),(1577,17114800360),(1578,4464580491882178797593),(1579,66526762311712),(1580,188024743510103),(1581,4612231011163212865565),(1582,553994437387804704),(1583,136350113235064),(1584,4612109403525161943069),(1585,1564844),(1586,51682885574688),(1587,140204713033918),(1588,193520355475535),(1589,1878069770868981820),(1590,16980582616),(1591,1211526579919396930),(1592,9187478466036428816584),(1593,15089778950056423038980),(1594,7785431306752970793092),(1595,3791296842547965798876687812898302277837701124),(1596,4612109407375734571040),(1597,3080313),(1598,47833655017503),(1599,1531270607113789465),(1600,196819158687817),(1601,4058752121160251867168),(1602,4464580491881709043741),(1603,544992735691145248),(1604,210015244476503),(1605,4612172462718655627300),(1606,17614096554156082120614521895129235460),(1607,140204444410069),(1608,2891897),(1609,4612231011161803563025),(1610,1144000075715551317),(1611,23690420325),(1612,193520354975761),(1613,14094852773213029195807),(1615,8117540287063193264261),(1616,1117018059967373385),(1617,1153060608667197597),(1618,1153060609606721693),(1619,13490004103),(1620,1031442526463664276),(1622,1022438075987951764),(1623,1787984030600568836),(1624,24093073512),(1626,972894631594926228),(1627,1585318752055189529),(1628,1612420065218281542),(1631,1121518367436087431),(1632,1135032455792238659),(1633,136902687924377),(1634,193520355352608),(1635,193520354926609),(1636,1139528917520195737),(1637,1130525566757953671),(1638,25233924197),(1639,990910679572709523),(1640,1004424227301474462),(1641,8449581680389965119635),(1642,2150158271677700514482395692777516),(1645,140754200223945),(1646,67405584369311056089612424),(1647,210015244378174),(1648,193522569568273),(1650,206716307021897),(1651,136904567357609),(1652,1612380482799681606),(1653,139652339318879),(1654,140204713124056),(1655,8707894644217054830756),(1657,37782953658532082238308398),(1659,1044937379474096264),(1660,4686036004055584251936),(1661,4686036001857030815817),(1662,409875400551038996),(1663,1044931881915711623),(1664,1878069769795043388),(1665,1585335794620080208),(1666,228704727564368),(1668,792726454291046533),(1670,1585318750780121105),(1671,1958031),(1673,210015244755031),(1674,1657385142991790128),(1675,7379508363184359145493),(1676,188023132897367),(1677,3837337138634177118216),(1678,11946811561),(1679,1720444884026581054),(1683,11946786982),(1684,4464580491882178797597),(1685,107598235323386772274618404),(1686,107598382910851810972835861),(1687,1153060608667254963),(1688,954848886466486293),(1689,13909417055807135875151),(1690,14610298740171107565634),(1691,810736453343936540),(1692,1153058407294771353),(1693,1720444885033402455),(1694,1585335793680121885),(1695,999898081779482676),(1696,37782769240641936630005828),(1697,13872928881728964591640),(1698,990909029500002437),(1699,6641516992599805034512),(1700,227055460081734),(1701,66498890031625530464845957),(1702,1022421581635739802),(1703,123323420671528301190725664),(1704,140754200338601),(1705,1711436585125765173),(1707,972865490711109768),(1709,210015244755006),(1710,4464580486933571149841),(1711,572024228254310425),(1712,626473226154834526316784754836),(1713,210015244755038),(1714,841870561897736514734740119572),(1715,1148555360645005502),(1716,196825937076325),(1717,1657385142991847469),(1718,572008834622013472),(1719,9445872501804106473676),(1720,1603338648727093284),(1721,623991905946860888497117528197),(1722,4058752122259763494944),(1723,69218862422772157221511304),(1726,10884056434532395089986),(1727,262470492037476332792386478086),(1728,12101532537847171063878),(1729,108209708036477792544997382),(1730,15369412777),(1731,1139529467276009619),(1732,1116976828281249879),(1733,13577299093589848334373),(1734,15237911423771919179828),(1735,12483657775),(1736,1116979577059811357),(1737,5839118368),(1738,414378999977074713),(1739,193528878145568),(1740,1148555360644874399),(1742,139100904914972),(1743,4381498180692119082354278908608564),(1744,136349106503761),(1745,140754603188431),(1746,1004424227167240348),(1747,1612358492365709385),(1748,31435539626667473790705672),(1749,1062975419631083653),(1750,195724143591525),(1751,13355860100),(1752,14020088505352482889765),(1754,1711437685778587740),(1755,1711471770639220837),(1756,17614319690372888063741565640496234533),(1758,1153060603028578328),(1761,66498779238544706290983045),(1762,9335169515514951745656),(1764,64381941429492603098791988),(1765,74961259836229473207877752),(1766,4612240021110173220910),(1767,14315123807345938309124),(1768,810734797835214873),(1770,8117526774615312507028),(1771,122609909473438),(1772,1148555358832418927),(1773,9335047913926496256052),(1774,7674732831760427630725),(1776,77380587633862830081089740),(1778,1139531116745236676),(1779,9408843898519966613556),(1780,14161526950),(1781,1153060607391768729),(1782,9150485859658302169097),(1785,140204713123999),(1786,7010564444274947711049),(1788,1139528365549494324),(1789,810733705035423876),(1790,14093884489946221633567),(1791,106391228194837191335796767),(1792,1612345847981989967),(1793,7674638255618497036428),(1795,702645114417455128),(1796,70125667467947571225501841),(1797,1144001177240715297),(1798,123323420585953309321592861),(1799,1148557009912053934),(1801,2150170653798176453410861072367660),(1803,563005485067444297),(1806,1711436586065559629),(1809,12148129940),(1812,983032594112199572040230486088),(1814,140204444410057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722615 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2540f1807f19ed 0xba416b85bf0ace 0x19040ee81cf1082 0x15042b1865b0062) (w 0xd8c56583f50bea 0x1d5439885b302c6 0x6fc41e86e50c0a 0x141c69440958c52)) (q (w 0x8dc05187e307eb 0x1b9432d83291082 0xba431481bf107a 0x8da2aecaf304da) (w 0x8de13681ad0146 0x141c2ffcbf71081 0x664513873b89ea 0x13342ae82370fc6))) (q (q (w 0x1c7c1748af31b3a 0x1b9441986050ebe 0x6fc41e8df90f4a 0x179c1c542378c52) (w 0xe5c23a85070c8e 0x20b441c86ad0db6 0x9c0ad88b48abb 0x1bd44db81ad12e6)) (q (w 0x108c131855d0fc6 0x16fc3a585df0852 0x190442085a10b6a 0x2374398823711f2) (w 0x18143ae89ff0eaa 0x114c25383c70dca 0x18a40df883d1bf2 0x35743b240278c42)))) (q (q (q (w 0x7dc013878b0866 0x37e43d28833012a 0x1b9431481bf107a 0x1b943974027897a) (w 0x13843e38df90976 0x18a40df883d004e 0x1f1c31c8df8812b 0x6fc41e802709c2)) (q (w 0x1cb422d415b8c52 0x16fc1c541f7944a 0x37e423a817f0a26 0xe5c31481bf107a) (w 0x129c35686db0dca 0x28a211bc82d1072 0x8dc513455d8cb6 0x1c7c0fb815b0bda))) (q (q (w 0x10a421189190e62 0x1f8c3ab87550ebe 0x21041fa8605012a 0x12cc3e388330aba) (w 0x129c31084e109ba 0x151c37283971072 0x6fc41e80270976 0x150434f40958c52)) (q (w 0x13b430281630eaa 0x11d441c882d08b2 0x37e42df86e5072e 0x10a431481bf107a) (w 0x8d41d7415b8846 0x58e245892906ce 0x1ea43c584931c11 0xd8c64385ef0342))))) (q (q (q (q (w 0x1b940b084ed02b6 0x37e40b188330976 0x56e31481bf107a 0x620fbc07f0131) (w 0x8de03980670246 0x5ac04788eb0325 0x6cc0528237016a 0x1f8c2838c5482d7)) (q (w 0x1e2c37d87a902d6 0x36411a83f7041e 0x12ec0ad87c709d2 0x1d744ff875f0e3e) (w 0x58c37288330c0a 0x18a40df883d1bf2 0x116c396845c82b7 0x10a421185e90c36))) (q (q (w 0x56c27a85350c8e 0x1d7c48c88dd0e3e 0x16fc30287570eaa 0x151c37283971072) (w 0x37e40b188330976 0x56e31481bf107a 0x1f1c0b5c1991909 0x1f8c27a8de709d2)) (q (w 0x210430f8b430aba 0x2540b1883302b6 0x18a40df883d1bf2 0x9e01384bd0dca) (w 0x9e01385851029 0x14f204ac65b082d 0x19f20adc5070336 0x1dc63a4163808a)))) (q (q (q (w 0x42c5908b5280ef 0x10dc0bc85b902a2 0xc3a107c09109d2 0x6406c80730112) (w 0x36743f18129041e 0x1ea40cf819b0f8e 0x114c22a85f7004e 0x10fc3c58195089a)) (q (w 0x18a40df883d1bf2 0xd2c48c84a8841f 0x36742f58757143e 0x66406c86050f8e) (w 0x46408987e317fa 0x121c21f878b041e 0x110437281950902 0x37e4226883308a6))) (q (q (w 0x83e31481bf107a 0x10d41d88a9106ed 0xf8c6b042378362 0x20f42fb80270dca) (w 0x44a187c629037e 0x10cc18783e381e2 0x36411a82370f16 0x83c2268453004e)) (q (w 0x37e422a80770926 0xba431481bf107a 0x30341d842378362 0x204c1f683e701e2) (w 0x6c411b84e90c82 0x124c2fb802705d2 0x20f46fc845500ee 0xec211bc629037e)))))) (q (q (q (q (q (w 0x121c643841f01ba 0x124c10786e50226 0x1f1c266845500ee 0x37e42268833046e) (w 0x37631481bf107a 0x133406e81b51149 0x20cc37282370f8e 0x6fc41e8df9089a)) (q (w 0x163206ec20f0c52 0x20cc22086e508ae 0x6fc41e8df9089a 0x1a9c54242378c52) (w 0x18a40df883d1bf2 0x1d7c38f853909ea 0x20f4372820f0c0a 0x2102187c629037e))) (q (q (w 0xc3c25d8a9b0d4e 0x20f46fc80dd046e 0xec21f6c629037e 0x42c01b80730902) (w 0x1e2c20f81b30b72 0x35a41f689d70a7a 0xc3c25d8a9b1082 0x1d543af87310e3e)) (q (w 0x37411b82e90c0a 0x9c41b86e5041e 0x37e422684550bee 0x37631481bf107a) (w 0x3772085cb3307f9 0x20cc1d88a271a6e 0x12ec3c58d4b00e6 0x1d7c38f853913ae)))) (q (q (q (w 0x6420584190c0a 0x4b409286a70912 0x231442082350dca 0x20f406e8df901b2) (w 0x106c107c629037e 0x174420c8488846f 0x10d41d88cc906ee 0x6643c58d470f8e)) (q (w 0x1ea408c87e3033a 0x36411a820f046e 0x18a40df883d1bf2 0x83e06e8027072e) (w 0x36742708a1f0225 0x10fc0cc878b0f8e 0x6fc41e8df9032a 0x205a089c7e30c52))) (q (q (w 0x367427081b107c6 0x6fc41e8df90f8e 0x378441942378c52 0x1abc420430f8c42) (w 0x35a42ff4377982a 0x20f46fc84f506ee 0x9c41b8629037e 0x4646fc4377878e)) (q (w 0xf8e31481bf107a 0x35a44208de70c9d 0x8dc0898c8487db 0x1d54398837707c6) (w 0x83c18786e50c0a 0x18a40df883d004e 0x1f1c6ce89b08227 0x141c6708c850f16))))) (q (q (q (q (w 0x1c7c08987a90336 0x305442086050ebe 0x83c18786e51bf2 0x18a40df883d004e) (w 0x6fc41e8df90cca 0x32c41f641138c52 0x83c1e386210226 0x18a40df883d1bf2)) (q (w 0x44e01388370dca 0x12ec27486730a71 0x13d417385b70c86 0x28cc5fb87e30602) (w 0x23b442085bd1686 0x1d7c398871f1ad2 0x1b941bc86050eaa 0x37e41de8027106e))) (q (q (w 0x83e31481bf107a 0x1ea43c5819b13ad 0xec42c5808100fe 0xfac32183e7075e) (w 0x5ac3e38d9d09d2 0x1c7c10783bd0e76 0x9c37286050ebe 0x37e408989291066)) (q (w 0x83e31481bf107a 0x12ec2668d9d0c85 0x140c1fc85350b42 0x1ff42df86090846) (w 0x83c3f18b431082 0x11d441c882d0a86 0x237439883d1072e 0x27fc3af871f0eaa)))) (q (q (q (w 0x20dc37286050eba 0x44c4948833004e 0x18a40df883d1bf2 0x1f1c6ce8a388227) (w 0xcc01b883302d6 0x14e45ae84bb06d2 0x47c03987a90336 0x1e2c09681250032)) (q (w 0x1cc438f8d6919c2 0x37e430287550ebe 0x37401388370dca 0x141c31481bf107a) (w 0x376089865b1082 0x1bc2089c3690761 0x18a40df883d01ba 0x201430e820c81bb))) (q (q (w 0x108c4ad81a30bc6 0x159c39e86090216 0x2d0c42085bf0c1e 0xe5c23a8839105a) (w 0x124c3d4848b1066 0x1d5c45f85431bf2 0x1c7c3aa88dd0e62 0x18143ae89ff0ebe)) (q (w 0x20f401388370dca 0x5ae06e8629037e 0xb9c2db81bb0a71 0x267418084f51bce) (w 0x16fc420865b18ce 0x66c59583fd0b7a 0x1cc438f816b0fc6 0x150c30287550ebe))))))) (q (q (q (q (q (q (w 0xe5c23a8839105a 0x20cc01388370dca 0x37424987a90916 0x18a40df883d1bf2) (w 0x376094870e804f 0x5ae28184210a69 0x6ee6fc8c93107d 0x6fe0cd81290fc5)) (q (w 0xd9c22880ed08e1 0x1814071875e841f 0x34fa071c8350a02 0x2be211bc4f50a0e) (w 0x1ec04c430f81f2 0xdde27d893c80f7 0x4d21d7c9370bb9 0x3fc6e443e38c06))) (q (q (w 0x32fc060834487d7 0x67c6104345881e 0xfb625d84e50f8e 0x12141b48c571061) (w 0x141c1f1883d08e6 0x103e08f87a90336 0x139c3e3842d0bdd 0x47c3d48573107e)) (q (w 0x105e1b388310976 0x16a427c82430785 0x16fc6b18d151ab6 0x105c55689c5044a) (w 0x20b41b3883102d6 0xf8c41e85731072 0xda429342258976 0x20da1e1c831025a)))) (q (q (q (w 0x6b46ee44179b6a 0x14e428387e3014a 0x139c6ed87c7033e 0xdd43c58417107e) (w 0x8941e18397159a 0x232c2b984bb067e 0x1b9c3aa88dd0eae 0x1d744ff875f0e3e)) (q (w 0x20f408f87a918f6 0x1992112c34b07c6 0x89611283c3881e 0x1994207c507196d) (w 0x1c7c11284730976 0x47c3d48c7b0ebe 0xfb2112c3e3107a 0x1ea411283c30d4e))) (q (q (w 0xf8c41e8573023e 0x93443782fa844b 0x1b3c30a864b1246 0x4b41f543c38dd2) (w 0xc9e193860487db 0x37ec01b84f308d5 0x67c0b08225089a 0xf8c41e85730d4e)) (q (w 0x1f1a01bc11f0f52 0xde112803707da 0x89623584310971 0x56a0a9c4df02a5) (w 0x122c4188c1f085a 0x1ea4246883d0ae6 0xde3f18037023e 0xda1f6ca890e45))))) (q (q (q (q (w 0x2a1c19640378256 0x10660448762882f 0x9b45908a8713d1 0x2cc03888148837) (w 0x2a1c0a780a30ec6 0x106c1f5817d02ea 0x6540cd87e3037e 0x3720bac11f0f52)) (q (w 0x66c3f181750112 0x67c3e3811f0f52 0x47c3d481a30f16 0xc040b68b1e82eb) (w 0x23e432d883105ce 0x2104269883f004e 0x12ec0ba8135006e 0x189432741bf8f8e))) (q (q (w 0x4b41f5846c8863 0x22ca21fc44d0916 0x168c18386570b7a 0x2e6a229c135085a) (w 0x114c41b445586e2 0x15cc092876308aa 0xdc4208669107e 0xfac21f8831026a)) (q (w 0x1db46db817a887f 0x15cc0958c1d1846 0xfac3b18455106e 0x20fc09a87630066) (w 0x189431386130cd2 0x10fc5cd80371082 0x10fe096812507d6 0x13d40ba8c570269)))) (q (q (q (w 0xd841f5847288a7 0x114c418812d0916 0x21040df843f1bce 0x11aa0dfc4bb006e) (w 0x2b3a21fcbff090a 0xd145ec44538c3e 0x115e226848d17fe 0x165a240c4211821)) (q (w 0x232c5d044878c2a 0x262c50844a9917e 0x22fc48c83510b46 0x195c2fc82a88973) (w 0x13866668878897b 0x8ae15b822b04a1 0x1f42128c437098d 0x20d415bc7b301a6))) (q (q (w 0xdfc27f86bc898f 0x25ac45b8d4289d3 0x2f22279c77b0e0e 0x15bc47984430996) (w 0x246427f861509e6 0x13a627487791196 0xd0a279c01f06b5 0x621a1c55f146e)) (q (w 0x27aa1a1c34303b6 0x62293cc6313f6 0x1eca075c0eb01fa 0x2f7a2c5c7b101aa) (w 0x16441a45978602 0x222a2dbc833107a 0x198a2dcc87f01aa 0xf0429145d181de)))))) (q (q (q (q (q (w 0x12fc66a4523877a 0x177e66285390a7a 0xb66092812d05b1 0x184c2f38cb90cad) (w 0x17be0a881928bd7 0xf822ffc65b1b45 0x14c1c94227844e 0xf2e08f83ca8727)) (q (w 0x17421f0c10107d5 0xb7c34443eb81f6 0x56617f815885bf 0x16c217fc3030a4d) (w 0x102c27545278b22 0x16c61a8868289d7 0x37fa20dc1b30835 0xf5438845d18a02))) (q (q (w 0x17662ec85da8c1f 0x1f2a1e1cb950785 0x94c05545db9702 0x21ca055c0bd016a) (w 0x36c41f42538aee 0x4400c46398f7a 0x84c2e780c48c8f 0x175429a46638422)) (q (w 0x24412846739246 0x1a0e0768cce84a3 0x157a344c3d91c39 0x9d41e4455f995a) (w 0x6742808c4e8793 0x286c56646a78866 0x47c3de46ad80c2 0x1af62218a108d5f)))) (q (q (q (w 0x2a32367c0610f39 0x29fa36dc11b15a6 0x1e72372c919117e 0x9d460c46f18346) (w 0x24cc543879d05ea 0x1c5c3bf87db198e 0x2a0c463870b099a 0x1bd627f8d1d116e)) (q (w 0x1c540f5806d19ed 0x17f414282830d82 0x1ef431c888d0dea 0x2a2c4f38d851102) (w 0x15b4439889717ea 0x15ac62988ab0aea 0x1b064ba88a68c73 0xce237ac13f1021))) (q (q (w 0x2ca4439433986c6 0x2bfc266826486c7 0x22ac4e58d510fb6 0x34e4439842d1652) (w 0x1b043de889f005e 0x15d443942659052 0x1c3e31c86c08df7 0x1ef466186fb04c9)) (q (w 0x2812132c6c11052 0x1b042c18aff085a 0xba37dc8731052 0x246435e46398c72) (w 0x1bec44b88730dc2 0x20a436085830b0e 0x227c01786108d7b 0x12842ba88290d82))))) (q (q (q (q (w 0x4c422c8475072e 0xbe13280db0d7a 0x2a1a37dc65d1aa1 0x9d4101833704ae) (w 0x331c3ce807f0366 0x133446387db0e2e 0x36c35e8a83116e 0x20a4017887304ca)) (q (w 0x20a444f863909fe 0x314c455402f8d82 0x36c35e86c1005e 0x1c3c0f8402f84ca) (w 0xbe44f8829005e 0x5ca0f8c8611455 0x5560588b2102aa 0x7c607d81f11051))) (q (q (w 0x7c4440802f0309 0x11142238c24830b 0x322a0f8c46308ba 0xa7414f82c10382) (w 0x7d436d42578b46 0x311c3058141066a 0x50655f865d060e 0xbf463189310df1)) (q (w 0xeec592804284cb 0x10e6a784fd09ee 0x51a19bca5106b9 0x167454c435d81ea) (w 0x167646588bf0b5e 0x20c409683e11951 0x17bc5908c0e8c73 0xc3406c80a501ba)))) (q (q (q (w 0x139426f878b0a3e 0x5d40d187e3067e 0x47c3d481950336 0x14e206ec0371082) (w 0x5d627a851f1ba2 0x1ea40cf80dd0f8d 0x6b419a40dd823e 0x6fc06e89cc867f)) (q (w 0x37ec01a85608d7b 0x18e465483670a82 0x29442ea88370716 0x16841eb86ed0dae) (w 0x11d441688390c5e 0xe2e4188573023e 0x13ec1c583070bd5 0x232c398812b0fc6))) (q (q (w 0xde430287570eaa 0x1af4418848b0912 0x5d429c853f07f6 0x1ea42b9844d037e) (w 0x37401b8841023e 0x4d42b98c1f026a 0x5d62168c86806f 0x37409a8573037e)) (q (w 0xdc41f80271062 0x37342828c68806f 0x232c38f86330c6e 0x14fa06ec7570ebe) (w 0x6fe2198135833a 0x1c7c29a88bb0bc5 0xe2e3ae89ff0ebe 0x351c249811d1b3d)))))))) (q (q (q (q (q (q (q (w 0x29c44c2411d9062 0x18dc2f386170b52 0x1aac58744938c66 0x150430c87d68a83) (w 0x18e62d18bed127a 0x282235ec36f08e5 0x2482210c42106fa 0x195a360c4f70892)) (q (w 0x346236bc5cf13aa 0x134c62246db8a22 0x20f2387c42d0df3 0x1d8a388c3e318f6) (w 0x23dc63d4715813e 0x16fc1f1883d1a76 0x1cbe6a28afa8e5b 0x133c29a83d70c5d))) (q (q (w 0x23d46a3897087af 0x1ea40ca819d0332 0x1cee28081370a72 0x20cc39783cf1061) (w 0x37e441f84bb0996 0x1cbe1f1883d08ea 0x14d421689750e75 0x14041f1883d0e5e)) (q (w 0x1cee228862c8e5f 0x35dc1608aa5106d 0x9d403f837916da 0x1e2c2f488cb1a92) (w 0x1a9c55b87570eaa 0x20cc04c857318f6 0x66c29e841f042a 0x1ea428083cf1062)))) (q (q (q (w 0x11d46fc883f0e5e 0x38a39fc3e3107a 0x1cfc0d9878b0ae6 0x66c09b84d30f8e) (w 0x37e441f872f0f52 0x38e1f1883d08ea 0x38a363c3e30d8d 0x38e1f1883d1922)) (q (w 0x8dc0138d0d1061 0x132c0df472f907e 0x1d7c38f872f0e7f 0x20cc36386050e5f) (w 0x20f40718835006e 0x34543bb46c787c6 0x170c12080230c6e 0x3742c088cb13fe))) (q (q (w 0x1d5c3ae82eb1836 0x2db42b98c7b0582 0xf8c41e882d04ea 0x132c31486c70f16) (w 0x38c41a80371066 0xc1c27d850509ea 0x8e40a85071082 0x1ea43e3842d0239)) (q (w 0x14e429a819b0332 0xdc41984cb0d8e 0x8e01180e3106a 0x47c3d4819b18ad) (w 0x20fc11b80271062 0x1c443af871f0046 0xf8c41e80e3106a 0x20c433a871a8047))))) (q (q (q (q (w 0x20fc11b80270a72 0x8c0ca83e3107a 0x20f4648853881bb 0x1f1c266819507c6) (w 0xdc41980230366 0xff208ec0e3106a 0x17b431785730baa 0x1c7c2c6853f0bd2)) (q (w 0x1d7c48c88cb0e62 0x20e438887570eaa 0x6541f1883d105a 0x1f1c26680dd036a) (w 0x20cc011878b0366 0x13ec0718835006e 0x3742bb817481bb 0x13340ca83e3107a))) (q (q (w 0x8c3c581b30f8e 0x38c41a80371066 0x1c42011c78b023a 0xdc41980230e5e) (w 0x1994011c0e3106a 0x20fc269896c81bb 0x1ea43af871f004e 0x1f1c0d6878b0356)) (q (w 0x38e01187e30352 0x14fc01b84cd1065 0x20c4164842f0376 0x6a43c587c701c6) (w 0xf8c41e8195035a 0x1d7c38f80230fc6 0x1c4c124803e806f 0x1a94369835f14f6)))) (q (q (q (w 0x20e42968d350742 0x1643aa8731105a 0x1b9c1cb88491b02 0xf8c41e85770ebe) (w 0xf8c41e883518ae 0x1d7c38f89cd01ba 0x3741e7883481c7 0x2c3208ec3e3107a)) (q (w 0x21042f58a510d12 0x13d429884ff073a 0x164424883f023a 0x20e406e88351bf2) (w 0x8c3f18305105a 0x1d5439887571196 0x15dc1cb875f0dce 0x47607183e3107a))) (q (q (w 0x14bc1cb8d8d0ea9 0x1f8c36880e3023a 0xefc4a840e38046 0xd640e681c7106e) (w 0x20fc4ea8219102a 0x47600d85f5004e 0x1d8c08e8d1d1029 0x1da409081270bf2)) (q (w 0x48438a411d9a1e 0x19b4219801b0f16 0x13d436287610a7a 0x10c42086a3023a) (w 0x37441a85b70e5a 0x8c3f1882d1072 0x1d544638757117e 0x9c41f875f0e3e)))))) (q (q (q (q (q (w 0x20f42b980e31062 0x106c05c404387c6 0x14843c580d90122 0x107c21987c70a32) (w 0x14f425d84d31082 0x1f8c27a85391ac6 0x1c7c3aa88dd0046 0x9c41f80370ebe)) (q (w 0x1f1a06cc0e31062 0x2ec044841f1a7a 0xa0c62440dd8166 0x3741368b2104ea) (w 0x1d8c3af871f00e6 0xdc1828121024e 0x9c41f80230fc6 0x347206ec0e31062))) (q (q (w 0xf8440a813312c2 0x25b425d84d30f8e 0x1d8c1b480dd0f16 0x4ac09081270b6e) (w 0xc1402180d90326 0x1d7c38f80230fc6 0x20c4013883f006e 0xf8c41e857301c6)) (q (w 0x48420c80b2804f 0x1fc5078a870146 0x2054182812704ea 0x67c3e381a30f16) (w 0xdc0718831004e 0x1f8c4ed80230fc6 0x149a011c7110046 0x8ec5684027843e)))) (q (q (q (w 0x10e02f83a2806f 0x83203fc3c70861 0x3662ee85e3043e 0x2ea027c415009d) (w 0x37653083210322 0x1f406e8a0f103d 0x654171842d10d2 0x67c3d98535083e)) (q (w 0x1c7c29c81a10f26 0x9d440f40dd899a 0x3dc3a8809f0176 0x27e03e841f01ce) (w 0x2212071ca6b13f5 0x38c15081db1526 0x107c03e809f11c2 0x238203ec7ed14c2))) (q (q (w 0x1f424f409f9862 0x1fb406e8185013e 0x6840cc87b30f26 0x14e429a8195033e) (w 0x133422c86030e3e 0x27ec011407d8fa2 0x3761718022813f 0x27ec13f893f1755)) (q (w 0x9f416f8d2681c7 0x79c0f580e2823b 0x2eaa071c041023a 0x1334440411d81de) (w 0x2a1c20d892c8267 0x33c290819282eb 0x24642ea8d04819f 0x646265845d13e6))))) (q (q (q (q (w 0x2c8413988eb0bdd 0x6ee04480b68327 0x29b20e3c51b1679 0x17a44d441db94e6) (w 0x1c6448c82cd138e 0x2202106c4cb0a7e 0x1fa10cc88d005e 0x3b400c407f8a2a)) (q (w 0x3fc471421f81fe 0x8ee16084d8846f 0x6464f8bef021d 0x122c22681290246) (w 0x14540ab89408253 0x275415f41578c4a 0x3212124c217060e 0x2240ba427f89ea))) (q (q (w 0x49400c42bf80e6 0xb7e4ba88828593 0x1602171c2ab0f5d 0x141c33942eb859a) (w 0x1d7c38f875511ba 0x18143ab88cb138a 0x112c1d443598996 0xf866a9893c877f)) (q (w 0x2eb21f1cbbf0045 0x12dc15e84711816 0x38a20bdc17b0bee 0x38c41442bd8e62) (w 0x1ef2071c88d0432 0x4ac3d14185830a 0x1c7c33989c487fb 0x1d543af88cb11ba)))) (q (q (q (w 0x105626986050eae 0x106626584d30f9d 0x118a20dc0d71919 0x3cc3d844319366) (w 0x13ee6738098896f 0x10e2293c1d50131 0x36c46d440d881a 0x163646e8d3a8a63)) (q (w 0x11f22dbc81d10cd 0x28ec00c466593a6 0x15ec1c0466d9b86 0x110424443818b46) (w 0x385c1c0837909ea 0x10321c0c4cb1036 0x1a0c00c43e987d2 0x3543e84673993e))) (q (q (w 0x139c5ec46758f9e 0x17c626585f08d47 0x328c40b839b02f5 0x197c17484e7194a) (w 0x32443b888d098e 0x444037801882f7 0x6bc037c147186e 0x16321cdc0f50936)) (q (w 0x14c406d86f70322 0x64630a84ff0886 0x168c45f88cb11e1 0x65e0cb8172898f) (w 0x2c9a2c6c5b710ed 0xba07ec7cf01fa 0x27e22dbc0d511b6 0x1b1e2d188bf1196))))))) (q (q (q (q (q (q (w 0x1b46011810117d1 0x46008810f0d79 0x86e25f86170435 0x12a21f0ca5307c1) (w 0x14ea254c5a306a2 0x1af60ca81b5143a 0x8a388cbad02f9 0x1964229429d853a)) (q (w 0x5c00a864688a7 0x154c1608ac4802f 0xd4445f84a90972 0x185c46744a98af6) (w 0x61a25cc4f7097e 0x13045204015802a 0x1244439418789ee 0x123443444f78432))) (q (q (w 0x124443b4553892e 0x21ca248c55310ce 0x267a27bc4f7092e 0x138c00b4553986a) (w 0x134c3e8464789ba 0x1cb63558dce8e2b 0x1cbe6b188df16d1 0x1d2e02282410cf9)) (q (w 0x29523b1c9390f5d 0x10a434f474b8e96 0x15b452888e70ece 0x18542a185bf0b46) (w 0x14b41d786088d3f 0x358c4ad869f099e 0x168c30a856d0a86 0x132c22d43af8b7e)))) (q (q (q (w 0xda4408445b8886 0x76611781d88a5b 0x188426e822508d9 0x8be1708022844b) (w 0x358a170c3c11add 0x16a41af446d937e 0x237c6da435f8b46 0x12cc63843af875e)) (q (w 0x13741704609831e 0x1a7e2f48c008c43 0x101a09ac42f0269 0x97c059440786fa) (w 0x1d96509802284bf 0x1da665a8dd50945 0xb432b85f708dd 0x362c2a7402d881a))) (q (q (w 0x54c5b8440d8b4e 0x2245cd845506de 0x8a0a9c1a7021e 0x95c01141018202) (w 0x95e25f86c0834f 0xdbe1e385150721 0x8a1c8c42d140d 0x237c4c042818502)) (q (w 0x2dec2f146c19ac6 0x1dcc4ef476b8b8e 0x1614413476f8e02 0x1dbc34c81688f17) (w 0x72c01147a989ae 0xa6e14d80228397 0x8a14fc29f0045 0xa8401140fb81f6))))) (q (q (q (q (w 0x41614481048543 0x8a073c0e70045 0x3dc01140ef81de 0x40e081802281ef) (w 0x8a0e8c1d10045 0x74c011427d84fa 0x78614481e083a7 0x8a177c2ef0045)) (q (w 0x279401142ed85da 0x1f1e4e180228f8b 0x8a3e5c9af0045 0x2aac01147d79586) (w 0xb6e16d80228fc7 0x8a3f3caeb0045 0xa2417947f3952a 0x204658c802285e7))) (q (q (w 0x8a409c8450045 0x2e440114815971a 0x20664a78022902f 0x8a40dcbe70045) (w 0x2514011481d95da 0x20ae47280229053 0x8a1d2c3a50045 0xa24084482d97d6)) (q (w 0x14ae144852a8213 0x200a14cc2990045 0x2e2c01148038512 0x1a7634e80229063) (w 0x8a2acc5590045 0xa2468b48339382 0xdb6144836c906b 0x1552127c24f0045)))) (q (q (q (w 0xa246fd45558512 0x77614481dc906f 0x8a41cce230045 0x24fc01141d783ae) (w 0x1460288022907b 0x8a17fc2ff0045 0xfac01143438686 0x3ae075802287d7)) (q (w 0x8a0bdc28902f5 0x614011407d80fa 0x38e0718022830b 0x8a08ec11d0045) (w 0x12a401140fd81fa 0x9b454381548047 0x176c2cc8db882ab 0x1d5c45f89190af2))) (q (q (w 0x171432585e7117a 0x1d5446e864d0b8e 0xc9e2b783268513 0x1d42175c4d705d5) (w 0x5a254c1270242 0x159a2b7c4df09ca 0x26b442e45998bda 0x1e2c4d045c580ce)) (q (w 0x193605687fe8b8f 0x20fe20f843314dd 0x12ce25983e50e8d 0x1d1e2698c511301) (w 0x2312420cc9f1b95 0x1ef2422c44d0916 0x30400c48498556 0xbe06a802e8183)))))) (q (q (q (q (q (w 0x1b1a42cc2cd15ad 0x2cea31cc8cb0c72 0x65c0be46c78332 0x25a0cbc21105ca) (w 0x74c2b140318062 0x10bc3c940978b0a 0x8460ca81b50a7e 0x10be07a8c391789)) (q (w 0x2d642d184cb0789 0x15d46a8860d110a 0x15d42d183c490c3 0x154a449c4cb078b) (w 0x282c4ec84210706 0x10e4055442186a2 0x22415c83c70782 0x3c00680f1022e))) (q (q (w 0x3c61e580ab835e 0xa6440c80f70795 0x1af432f8bb0835f 0x98c196832f0362) (w 0x1ee438b87411a2a 0x5044478ceb0b7e 0x15d40f182a5054e 0x21da1e0c88b10d2)) (q (w 0x2214237888d1126 0x160c303865f0072 0x24c467b832f03fa 0x9941548de90506) (w 0x21a41e580750782 0xe608b888b1986 0xf06636865f1bd5 0xbcc0d889d10371)))) (q (q (q (w 0x7f40e682170782 0xa0c15182a51262 0x6643a3407580ea 0x223c675888d0fa2) (w 0x34740a08af3150e 0xf2c08b87ed00ea 0x330c434842d0072 0x35c201cc88b035e)) (q (w 0x5141ed40758e56 0xe20a0cc6d0cbe 0x3d438a413f827e 0x224c2d18877185e) (w 0x223c09f8ce7110a 0x50444688610cba 0x330c434842d0aea 0xe644581310072))) (q (q (w 0x4fe2658893075d 0x1f1201cc039103d 0x267c5d3414185b6 0x6be1f284f0828b) (w 0xed41f384090029 0x12641b38585123a 0x1eac03b844f0bf6 0xed203bc0990d72)) (q (w 0x1ac04c858500a6 0x12640a187ab0032 0x2cc2029c36700ee 0x1bc43de406b8a0e) (w 0x1144227801480ef 0x6e61408600802b 0x262151c9bd0551 0x3bc14f42a59062))))) (q (q (q (q (w 0x102618086508783 0x33fa2a9c0c71a99 0x83c2fdc85d101e 0x181e0768cd28c03) (w 0x64c20885c50761 0x171621a80a515aa 0x11ac33982510029 0xd9c30385c50ade)) (q (w 0x1fd40d1879b032a 0x1eec0cf87d90336 0x35dc413425180a6 0x231c46e89268b8b) (w 0x66c09387f48c0f 0x19b2339c0530f76 0x6543398019057e 0x66c3fa81a30f36))) (q (q (w 0x14c3dd819f0fb2 0x5cc05885c4857f 0x64c16a81510822 0x10d40528ad51642) (w 0x65415f856f08ce 0x66c3fa81a30f36 0x14c3dd819f0fb2 0x10442e240b184a2)) (q (w 0x10d40ca80bb0326 0x2c4107856f014a 0x68c3cd819f0fb2 0x14c3dd819b0fea) (w 0x33c330833284a3 0x2e451e817111d6 0x10d4052825102aa 0x53c107856f09ce)))) (q (q (q (w 0x1fd43ec80b101da 0x68c0cd819f0f36 0x2c602987bb032a 0x4ec34e829118f1) (w 0x6fc28087230d26 0x3b40418ca91116 0x14c3dd800f0026 0x12ec3cd80550162)) (q (w 0xa72041c4e7114e 0x17f463c82c10522 0x1a4c09d85c70a02 0x32a444581370e46) (w 0x2c402987bb06ce 0x33e27388a70976 0x33c09bc0ff101d 0x20e1de80550106))) (q (q (w 0x1934041820f026d 0x8e4018898c829f 0x11cc65682b9075a 0xd9c041820f029e) (w 0x1fd41e383bd0c9a 0x20e07681368063 0x3b6009800d101d 0x3b455c8079104d)) (q (w 0x77411740318062 0xfcc42e817d00da 0x544c6855b0056 0x11cc3168cad075a) (w 0xc42b7820f06ce 0xc42b7820f026e 0x83c27280ce8063 0x264036807910ba))))))))) (q (q (q (q (q (q (q (q (w 0xc40d487f500aa 0x12ec39d40318106 0x1b403c896d0032 0x14c3dd80990ffe) (w 0x20e03c809880db 0x20dc09d868f00d9 0x34c04180550162 0x14c3dd80310fb2)) (q (w 0x3bc40988268063 0xc6041880f0062 0x32a441580ef0031 0x4c0068dae80db) (w 0x11441d38342819f 0x20b41d28473195a 0x268a067c367019e 0xd9c04b824f07ce))) (q (q (w 0xd9c3c583b3104e 0xed2067c0cf0062 0xfbc4d140ed8f16 0x209c2c28097049e) (w 0x25e0188367019e 0xf22067c4ff0459 0xf9421d883703aa 0xd9c654848b0772)) (q (w 0x63c04b803100a6 0x34742e741378b0a 0x12cc4d085fd177a 0x35da0a7c30707ca) (w 0x161409b814f187a 0xd9c0b0818f0132 0x154c10b41378062 0x34740e785fb150e)))) (q (q (q (w 0x17f46778dab0546 0x16144d089a3060e 0x53e01883670132 0x4de09b87d909ca) (w 0x222c245838d0769 0xc40588367019e 0x4dc45484bb114e 0x222a0aac78b0ade)) (q (w 0x23740678d6300d6 0x5543ec89810ece 0x2c425d81371152 0x26209bc8a7012e) (w 0x297423b415584ea 0x17041c288c70e62 0xe546bb417189fa 0x16144d183bd07ce))) (q (q (w 0x7746d58c5e83bb 0x4dc3d28031024e 0x27d46ca422d904e 0x18a11cc4cf0b52) (w 0x1bb409d8c990cfe 0x231c26786930e2e 0x32c3b08c4b0e1a 0x140400180070896)) (q (w 0x233411c400794be 0x1f62065c501198a 0x1e6c4298339029e 0x1741bc85e91152) (w 0x4ec46184791ac6 0x1c5c34988c711ba 0x229c01880b10e46 0x8b43fa85010f76))))) (q (q (q (q (w 0x161409b87a51116 0x53e04b80530132 0x1e6c3ec82750c01 0x6c0a78c991142) (w 0x8b43fa8501114e 0x161409b87a51116 0x53e02987bb0132 0x1f646d5820f0031)) (q (w 0x199401e84d303ba 0x140401883a90cce 0x1bb41cb80070132 0x226c42d80970196) (w 0x8b43fa8a5f1b26 0x222c02987bb114e 0x1e05881370f4a 0x1eec00380d7029d))) (q (q (w 0x17ea003c09700a6 0x28fc219879b04ea 0x2fe4454403d8036 0x231c23c85e91536) (w 0x35dc20f853d0e2e 0xc4058803d06f2 0x161400384e7041e 0xb04377403d904e)) (q (w 0x53e16b897a826f 0x8140f381cf042d 0x59a0eec93119ee 0x250a107c5390d2e) (w 0x23740b28a6d0042 0x1c8c38b86790d32 0x2dc0f58ae482cb 0x283c6bb822d8406)))) (q (q (q (w 0x14f43cd841f04ea 0x22a401b8165198e 0x83c25d88f90c82 0xbf410980d70036) (w 0x77431189030292 0x1f644138585029e 0xc400380b1007a 0x59602987bb012e)) (q (w 0x9d46bb80370459 0x1e6c20f8641026e 0x14e4663853d0976 0x53c02987bb0162) (w 0x16140ee86230426 0x6209bc0070062 0x83e141812702b2 0x92c02e86870585))) (q (q (w 0x6040c18d930276 0x1a4c34d820f0fea 0x5240b281370e46 0x53c0ee86231206) (w 0xf43ec88270b0a 0x6c01880b11136 0x1c04b80d70002 0x2b62000c0530f76)) (q (w 0x1c00084ff09ea 0x1e9427388368003 0x6c000888b1952 0x6003809700a6) (w 0x122c6e2838d01d9 0x1c01883670f4a 0x9d40ea85fa807b 0x1c5c663879b0792)))))) (q (q (q (q (q (w 0x31c27f85bf0c0e 0x245c31189031152 0x2642c2814f03ba 0x1c01e888b0062) (w 0x249a02ec0530f76 0x31e46e88c709fe 0x1464323836d11b1 0x35e334865b0bfe)) (q (w 0x209c2058a0f0875 0x10ac579856b0766 0x11dc17d8379047e 0x179c2f4861d05ea) (w 0x16fc64d8a6d1a3e 0x222c4548523021a 0x237439888c709ea 0x264684855481db))) (q (q (w 0x2364316825b04aa 0x375c323801508be 0x23f406b85ff10fa 0x1b2c076865b06e6) (w 0x231c36287610cce 0x4018885b06ce 0x222c0298007012e 0x602e84f5007a)) (q (w 0xb5c04c858503b9 0x12ec003803111f2 0x13d400087170a72 0x5a06bc0b100ba) (w 0x58456484db094e 0x18b2076c62908b2 0x340768015020a 0x14c61984110026)))) (q (q (q (w 0x35c29185c50976 0x14f43cd841f0846 0x1c5c29c8cc5198e 0xf402e84f50002) (w 0x2c40188097000e 0x14c42d87bb1136 0x4e27f84148003 0x3012018c50705ed)) (q (w 0x6cc6e1403d89ca 0x340a02ec4e705d2 0x20142cf4097885a 0x1cc42df876b0163) (w 0x1d744ff875511ba 0x2dec120859e81af 0x41621588b881db 0x1d7c398871f0215))) (q (q (w 0x1902085c5bf0eaa 0x43630985e70eb2 0x222a09bc26b0131 0x1ec20a4c871189a) (w 0x5a0a7cd311006 0x25a43f141618b66 0x22fc48c83511022 0x2600487fc82cb)) (q (w 0x1bf20c0c1d10131 0x1f841a8857100ea 0x18f459c863e80eb 0x54e07f81528307) (w 0x2b020e8c9590c09 0x141c57741d592b2 0x1ecc65487ae83bb 0x23ca107c041055a))))) (q (q (q (q (w 0x1eec6368b5905a6 0x83e22c8507041e 0xb740af832302ed 0x83c3d084e70622) (w 0x1e8c18387bf05fa 0x16d41818af3060a 0x308c0bb421398c6 0x16d418886430646)) (q (w 0x57e092815e82ef 0x6742198573190d 0x57c0b9808f0f06 0x1e8c32f83230f76) (w 0x5dc25d85b50622 0x318c1818af30b16 0x2bf20afc30505fa 0x24e1198093090a))) (q (q (w 0x8f40b9c1cf0131 0x24c0cb831f02ef 0x18f4182858b024a 0x2bcc63185b502be) (w 0x200c36340938606 0xbd43d880930f42 0x1e8c18387bf0a0e 0x1e0a049c2ff060a)) (q (w 0x5f40478c57033a 0x197c19187af0f76 0x11442738ca30c5a 0x24c10782130f42) (w 0x1efc283830315e6 0x16d418287a3060e 0xacc3d3409398c6 0x1dec4b586050ad6)))) (q (q (q (w 0x57e2fa86130c96 0x5bc11e81cf0f4d 0xc843dd815f0c82 0xc0c57982f50cbe) (w 0x1e8c18387bf0a0e 0x24c63185b5060a 0x184c6de822882bf 0x57c16e863d0976)) (q (w 0x141c1818af305ea 0xc143d183070f7e 0x20da0afcc630b6a 0x17d42348561006a) (w 0x4242da863d0c86 0x12244118836806b 0x1e946f28647046a 0x1134245892906ce))) (q (q (w 0x10415687b30f5e 0x42401a865f0f76 0xbfc049815f0f42 0x1e8c18387bf18c6) (w 0xd61818af3060a 0xda41d8802914ad 0x8d424482d90816 0x1e8415687af0916)) (q (w 0x139c27184dd0c8e 0x24e02087b3089a 0x10fa0afc1e315dd 0x4320b7c44d0916) (w 0x192c29a84db069e 0x237438f8b2319be 0x1d5c3aa875f117e 0x1ebc21682ad19ca))))))) (q (q (q (q (q (q (w 0x1043d9809302de 0x18a43db820708b2 0x70440b40938a0e 0xc459185db0512) (w 0x1d5c3aa88bf11ba 0x24c3d8810d999a 0x81c32f87bb12b2 0xc0c57982f50f6e)) (q (w 0x1e8c18387bf0a0e 0x5be01a87b5060a 0x1edc10389590219 0x1ec43df87b50a0e) (w 0x36f46b687ae821b 0x162c08687bb19b6 0x2d62086c7bf0a0e 0x65e22c8c6d0b1e))) (q (q (w 0x65c3dd857d0125 0x15e404941978f6a 0x23cc63640938f7e 0x36f40cb80930f76) (w 0x43422c87b50f7e 0xbd4579803502de 0xc143d18303060e 0x1d4c03c8264806b)) (q (w 0x141c0ea4079824a 0x1ef417a83050f46 0x1eec18387bf006a 0x1ecc2748b008127) (w 0xbd40498b1d0c1a 0xc143d183070f7e 0x24e3da80350f7a 0x4363018b2911e5)))) (q (q (q (w 0x4340b7c1d10f75 0x1d8c04c419788b2 0x1cd40cb816f1b4e 0x1efc580877b12d6) (w 0x1d8a0b7c7b50f7a 0x168c57b8099085a 0x2d64521856b0a0e 0x65e3d984590c2a)) (q (w 0x4b404c82a700f1 0xbd40b787b30f5e 0xc1c18287a3006a 0x22fc42a809880f3) (w 0x168c0ee877903c6 0x1e41cb85891ab6 0x65c3dd89590a86 0x24c17a832102de))) (q (q (w 0x1e8c01a87bd0f6a 0x1e618387bf060a 0x1efc3de85731751 0x339c0868b588127) (w 0x11643df80930f76 0xc1c17a80790132 0x1e601a83050f46 0x1e43d8857306b1)) (q (w 0xc143d180350f7a 0x1eba049c3070f7e 0x2082086c7b1012e 0x116c06880e10712) (w 0x279c3d985b7146a 0x18bc2d4810d072e 0x246446587070e3e 0x24cc3bc877b0efe))))) (q (q (q (q (w 0x141c26580930f76 0x185418287a305ea 0x1e43d883070f7e 0xbfc2a380350f7a) (w 0x29445ed87668127 0x25641ac410d8c2a 0x141c265810c82df 0x1e43d880930f6a)) (q (w 0x1efc3d180350f7a 0xd617a8307060a 0xdda03cc6170985 0x2d3a049c5df0902) (w 0x27541c5410d8ae2 0x98c1368273032f 0x73e0d98307065a 0x14fc0e8c4cd0f41))) (q (q (w 0x1f6a0eac1950366 0x1ac2099c4190266 0x68429f41dd9aa6 0xf1c27641a18866) (w 0x2c8419f420f877a 0x8a634f891a8427 0x1964116c2d10131 0x149431084a08473)) (q (w 0x180c01c8c470df6 0x37cc11c86590132 0x196430f85ff0c9e 0x23a42d08a008473) (w 0x22140e98948847f 0x17742cf882503c6 0x27fc3248baf01da 0x1c74131873111ba)))) (q (q (q (w 0x273464184f90e2e 0x10b40cf85751212 0x191c3e8886907ee 0x1ecc4258559122a) (w 0x223c2df86030072 0x74e25d80990472 0x26430180390e05 0x74e41482f503a6)) (q (w 0x1cf41c188051afd 0x1cd44ff87fd15c2 0x1dec3be84f90a06 0x10b40cf86491212) (w 0x212c44385590fa2 0x16fc30180390f66 0x184c17a8239111e 0x21a46a888850ad6))) (q (q (w 0x2640e9860b0b0e 0x23ac15887ca8483 0x34ac17682ef0382 0x23543bc88bf02ca) (w 0x21a42a1824110ee 0x35442b58587110a 0xbd40e986130c16 0x8e444786030072)) (q (w 0x7cc0a041658132 0x182c13e82a903ce 0x74e3ba86488283 0x197c04c81650281) (w 0x7840fd8a748283 0x15403081fd0f26 0x152c2ee41658f66 0x28644ff82970746)))))) (q (q (q (q (q (w 0x4ec34686910d7e 0x354413c888502ca 0x15d42168d1d03ce 0xb0411c888f0b7e) (w 0x24c457982e70cbe 0x50415b809905ae 0x1ecc17487d1033e 0x21a20b2c6030072)) (q (w 0x197c0b281f385a2 0xbd448441658132 0x2cd44e641fb99d6 0x1a4c4ff87230bba) (w 0xcba0fec42d0d22 0x1e4c13a8aa903f6 0x5ec0fe813b00c2 0x3544381819508b2))) (q (q (w 0x16fc04c862907b6 0x5940a08239111e 0x1ecc2ba83970cbe 0x7cc21686030072) (w 0x2620a0c0990cbe 0x72c04c4165840a 0x1a6034809882f7 0x9220e5c5830131)) (q (w 0x13343e6415d82ba 0x125467341f390ce 0x7f64ba887883f7 0x2252102c5010fd5) (w 0xa6404c42398002 0x27c68e80988483 0x6204fc27d1032 0x3dc07382498236)))) (q (q (q (w 0x19dc22e409f813e 0x272c41a87cd13c2 0x197404f8d511a72 0x39e22184cb0132) (w 0x3de32e852913d9 0x19ec06f8309166e 0x27c42684f50a02 0x132c07386450886)) (q (w 0x1f3459487dc81cf 0x4cc06787dc8497 0x18a422c81950362 0x10cc0378784849f) (w 0x92c23680c9093a 0x1f7426584ff04ee 0x116a037c0e7049e 0x246446586d9066e))) (q (q (w 0xe243bc8429000a 0x2ca44aa8a6d08da 0x13fc30a84cb0886 0x4c4103827701c2) (w 0x94624e8800800b 0x94443a8be31099 0x110c23a809f000a 0x132c03780e7049e)) (q (w 0x1be49c8098800b 0x2a2c43a85750925 0x18dc5bc85a31132 0x1cc43b8898103f2) (w 0x135c4e386f712c6 0x4c41038005059a 0x160738443013e 0x14073c11f0071))))) (q (q (q (q (w 0x4643f740058c06 0xbc073411983f6 0x21ca002c0050c06 0x22ac594806f80de) (w 0xe410c849b188e 0x18ea127c603023e 0x2ac412742519566 0x3ca127c00501e6)) (q (w 0x339c4354005800a 0x330c002849b1652 0x10ba132c24f0b46 0x232c4c087d30362) (w 0x11342838d630ef2 0x99401c81fb0232 0x1424d8603013e 0x7ee12785a31986))) (q (q (w 0x21ac132c42d0bb9 0x14dc5238ce70ad6 0x126c12784730696 0x15d4132426b800a) (w 0x12ec13580f50f9a 0x1d04318862f059a 0x27c12787670e4a 0x35a42444265800a)) (q (w 0x13fc01c8119089a 0x1cc4002849b0c06 0x99446e8d6309ea 0x18542df8cc303f6) (w 0x14440734119849e 0x99446e8d630232 0x18543018cc303f6 0x39e04c85bf049e)))) (q (q (q (w 0x2e4a08cc5870131 0x39c002849b188e 0x1e7c1cd8e0a83f7 0x5fc2808c990a7a) (w 0x126c623842d03f6 0x18da0fdc0e7000a 0x21d2132c2cd09a6 0x126c62381fb1272)) (q (w 0x26438e80e7000a 0x20146be803e83f7 0xd3c1bf83a10972 0x168c29b87131c02) (w 0x15ac44c8875085a 0x81c5238ce71272 0x39c451824f0262 0x2864002849b188e))) (q (q (w 0x7ec4ff87370e56 0xc3c5e0403f8132 0x39c5e041fb889a 0xfc01c849b188e) (w 0x13c2135c0050c06 0x51c65a81b10c12 0x18a407c814317fe 0xe40fd844d049e)) (q (w 0x311c0738603007e 0x1613580050936 0xdd201fc2010131 0x89411a403d807a) (w 0x39e1c7844d1252 0x50e269819f1351 0x354c52981051ab5 0x1d04465873111ba)))))))) (q (q (q (q (q (q (w 0x177426784bf0e86 0x18542d18543185e 0x4162ba85bf085a 0x7ee2d484cf185d) (w 0x1f120f5c1eb0131 0x146c00b420182f6 0xe0c1d042258a2a 0x32042238c250272)) (q (w 0x2d9422e8463095a 0x1cc43ab89190afe 0x30ec3af86e70eaa 0x93e57e86408273) (w 0x562135c09f1075 0x206c07e4159850e 0x9d609584a881fb 0xba13cc40b0965))) (q (q (w 0x3fc00842838a62 0xa1e0d984048023 0x1572144c569005d 0x85401742998c3e) (w 0xa7613e8d26842b 0x15020c8c191005d 0x22406642a38676 0x64e0d48192819b)) (q (w 0x3502076c24501d9 0x6b40ba42a78af6 0x32e0cd80ca82eb 0x1762158c57316fd) (w 0x9bc04c42b38b52 0x9c6138809884df 0x2620e6c1cd0131 0x20404c41f583ea)))) (q (q (q (w 0x1c603880988103 0x262032c0650131 0x80c04c41e783ce 0x80e63184168133) (w 0x1f8215fcbb30e25 0x24642d88d01052a 0x2a1a161c3510996 0x1ce40ed42d183ce)) (q (w 0x108c44842d38efe 0x149c1b58d7285ab 0x3424c852c85af 0x2534096884085bb) (w 0xbbe22684e70916 0x21c43cd8ded14d1 0xac014855e85ef 0x8ac0248c2c8057))) (q (q (w 0x2f402380b88457 0x2e66ab8248808f 0x2f40f3808f0405 0x1ec2101c155185a) (w 0x327a124c7bd0082 0x137c0ab410f821e 0x55e422810f182a 0x215a17dc0ff0689)) (q (w 0x17ac52842dd85ba 0x1d5c3aa88cb0e62 0x2ffc41b42fd8ae6 0x2e63c680b885ff) (w 0x62184ccdd0911 0xc3e3518d8701fe 0x301a115c1eb0455 0x10ac709431180ca))))) (q (q (q (q (w 0x172432488ed1246 0x153a18fc6150a86 0x1b120e1c5af0386 0x704616432189fe) (w 0x14540b088d88647 0x58604a82990c8e 0x245c323848304a1 0x584226861f0bfe)) (q (w 0x34038825e82c3 0x1b8445f810c801b 0x84337822684a3 0x5a60b381690296) (w 0x98c05d83e90165 0x89e2de8d0f121a 0x5cc04782710479 0x1a425a801884bf))) (q (q (w 0x806176820080d3 0x1f9c10082a50305 0x170420341838c3e 0x332c20984888533) (w 0xbb632986550bee 0x5a199c3870ac9 0x11c05d80910142 0x28608a80a8808f)) (q (w 0x3092054c0fd0541 0x37c17540bb9902 0x9bc09b8196822b 0x7fa0cbc32d04c6) (w 0x196c30f85ff05d2 0x7540db41ff860e 0xaac3de8b9903fe 0x5fc3af871f085a)))) (q (q (q (w 0x1ef45a187a283ab 0xcde09587f685d7 0x67c13f433b83fe 0xcfe3fb87c1122e) (w 0x1f6a0eac1d51875 0xa8457f80eb18fe 0xb641528181102e 0x4b4322826b0482)) (q (w 0xbac19d833e84d7 0x1d5c48c826b03aa 0x60a0eac5731876 0x21cc3d7865b0556) (w 0x60e08f812b03aa 0x149c03881e71859 0x5540e78019150e 0x10b40df8783024a))) (q (q (w 0xaac16187a10f6a 0x1c7c3ab812d0996 0xb8c30281150ebe 0x3ac137815c839f) (w 0x79c2c482a102ca 0xa9409281810fae 0x9f412082d9157e 0x27320aec12d0c06)) (q (w 0x132c21680970272 0x73c3d187e90a56 0x824302875f0e3e 0x15cc095815d08ea) (w 0x180c08f84a506de 0x147c17640978306 0x4ac0ae4139861a 0x34544ea8ae282bb)))))) (q (q (q (q (w 0xcb4131826f026e 0x73e08f87488307 0xdbc0ae4097812e 0x180c04b809f094a) (w 0x5760d88988812f 0x1f4426681990a7d 0x6408b87ed02ba 0x2a7c088811b00d2)) (q (w 0x18143af871f0c06 0x15cc02c8869085a 0x25c301849f012e 0x315c0cc87ce83ab) (w 0x643f5820502ba 0x154088811b022e 0x1b9c1bf842d0742 0x1d242bb86050ebe))) (q (q (w 0x127c0ea886710ee 0x38a0eac0970c06 0x2b8401185bd037a 0x2afc15281e3110a) (w 0x1d5c02c827d0482 0x21a430287550e62 0x75404b857300b2 0x21e415f84e08047)) (q (w 0x90455f82a503c6 0x8c433887704fa 0x3042011c1d5012e 0x16d412f40978846) (w 0x1d940f382da83ab 0x80418082d90552 0xd5c5e3420584fa 0x1bb42d4863684bf)))) (q (q (q (w 0x277a135c88900f2 0xafe26589191196 0x194409b825b0131 0x196c30f88fd08be) (w 0x1fdc0cd87bc8587 0xb8e0cd878685b7 0x1ef43d1873f0f05 0xb8e0d182e285db)) (q (w 0x25403f89b9002d 0x5a03fc65b0c3e 0x25631289d5014e 0x58c0b985971b1d) (w 0x159c2b2856303c6 0x1a243178a710b42 0xd2c2f485ed088a 0x118c3e182c50596))) (q (w 0x232c48c84cb057e 0x18143aa87310eae 0x20842e08332814f 0x18cc2d487770bce) (w 0x132c68080790c6e 0x799196 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117018615965098104),(2,2039961),(3,9298276031765579112568),(4,572024229664112710),(5,139649050722388),(6,72239811696550850480668805),(8,8043753310768690602117),(9,4686036011203080937501),(10,117112150016204),(11,14631420108),(12,9798992004),(17,140201961259129),(19,37480722248663321169764398),(21,70126147137343280271925381),(22,347124904717768164167512811066876547375237),(23,8322211925),(24,210015244214303),(26,12819038232),(27,130302598029444),(28,117658012811350),(30,37887318528351242431023366405784477828),(31,127554490237064),(32,139102516093015),(33,99135754491495030840303621),(35,539804727765020336780639010951),(38,113260906135695),(39,13423403151),(40,17113866292),(41,125908377215129),(44,66527433515093),(46,1139527814250373253),(50,9731907719),(52,10268852361),(53,1117010913611677791),(54,8449577176790337634356),(55,1135044009791553608),(56,9731907717),(58,3726656680789190934548),(59,1134990678645768225),(60,69293270692443292755509425513078865924),(61,10268844169),(62,1062217236994134796759405862964),(63,1148557008570081437),(64,13490135177),(65,13490004101),(73,479138343962239102805325451408222032494623),(74,9408969993260071264399),(75,193519348351007),(76,127555161342088),(78,1585335793479131168),(79,1253428),(80,1076447732384792719),(83,347126566516216316112927403645050911367188),(84,6936714435726596800540),(85,66498299483583352298078341),(88,111234383827305894398001199),(92,972894628239057032),(93,7261365111017629889729182205886470),(95,4612140914978658222100),(96,10000318596),(98,1148555359906676908),(99,227057674862679),(101,562997787344756761),(102,66801010639403517983391877),(103,572025878327517216),(106,16979255381),(107,1697926885487018031),(108,911157118285257446600089124880),(110,16980090932),(113,1135024762164027444),(114,5030582332148317028609694952005752),(115,76472749417889753648931015),(117,86321663098932),(118,14094924830806664159279),(119,117107988783156),(120,66498299483583352298078294),(121,136903425990740),(123,1148554809076859040),(125,117108257234996),(126,671110017394835484),(128,117108525670452),(129,117107988668468),(130,38388006936219994422788149),(132,954848893111279669),(133,62642445429858548288495542402883797024),(134,1603340847750488137),(135,7969952819826344042629),(137,65289853509024612403445893),(138,4612231011162609066013),(140,16712016073),(142,9298118361792853803060),(148,968391031363199133),(153,138552693456989),(154,1585317651268493329),(155,1450159),(156,9445881502405955747999),(158,1860047126223577158),(159,38388006936219995295359042),(160,139104932773974),(161,4612235501566418984985),(162,462801633332154303797860385392543005720580),(164,12618689956786088116318),(167,954848893110493205),(169,532378599793567362925697572997),(170,1450129),(171,77077101647232625978974365),(172,139100771573907),(173,1585336893191741465),(174,972863841443577989),(175,752170963538001982),(176,1153061709319692501),(177,3911029531088892821543),(178,127555161325704),(180,212523987742980980700956184073507477238047535863595024),(181,1585336893997441097),(182,122603667267616),(183,564546601781314772464444891160),(184,227056131170383),(185,15369347237),(186,66497893664223128965972104),(187,8707894630471481794700),(189,11611185204),(192,11074052148),(193,911200946126250470956715540553),(194,138546787024920),(195,50033617797149),(199,138553297854620),(200,572004987136548889),(201,8191151593282797183118),(203,933483865652786672591312748624),(208,193520220741649),(210,15089733919008555704326),(211,6567707491711706693684),(215,1135028616763678876),(220,1126024165750628404),(221,62870636581019528467644549),(222,17114833134),(223,193520220758033),(225,107599010100150317097590829),(227,9408956492909435781240),(228,1315106069726666756),(229,16712016101),(230,11611185285),(231,968390476238061621),(232,702645110995329048),(233,38387896273773801046147134),(234,9335083928977405091985),(235,972894630654926900),(236,8560320682279919001733),(237,14094924830806664527942),(238,1000370404307623117354906796076),(239,1585335793478795281),(240,1026915284114505781),(242,161631296610310),(243,1433767),(244,16711852233),(245,1368199),(246,7464194160627692442395349006893100),(247,47833655009305),(248,841831266642862133021270769670),(249,954873082635067464),(250,15637815463),(251,13490069641),(252,1711436584051908637),(253,572025879132766285),(254,1026937271394009175),(255,17114833053),(256,16979959860),(257,7674584212973529735304),(258,140204712845364),(259,548888),(260,876630),(261,16913375373),(262,4612068868379736539165),(263,121510263644316),(264,106393368057714573883129929),(265,1153025970695037073),(266,47834460315673),(267,12483674284),(268,138552828133500),(269,563001636575379516),(270,1153061707238858909),(271,117108525670534),(274,140202699579596),(275,911196109611180141566864859216),(276,38387453479849640610496532),(277,105016045371527),(278,17181909193),(279,12684861492),(280,4686035995259021262880),(282,981902929958609095),(283,7969952822025367298181),(284,1117009819066105956),(285,57126357077187554412101652),(287,5172640921854803694381886287249440),(288,1548340),(291,188024743452742),(292,5608368711287790272536),(293,1144024266984579100),(295,76473265985273360310304932),(296,1481743657811484745),(297,1135017065582633065),(299,562999987039420448),(300,17047609550),(302,16040476847),(303,13134550210374361849933),(306,1711436585125715997),(309,980563363679048014214071861308),(311,1450157),(312,11879686289),(314,10671390806),(315,572025877991956500),(316,1117015317967151224),(318,1466420),(319,8227792849609681010717),(320,12013690932),(321,1531271707766464537),(323,17181155473),(324,423386199433150484),(326,17181909221),(332,15237433987234829770766),(333,103366039732276),(334,11544084532),(335,97867541938228),(336,103365100077108),(337,262470492258846274375459053572),(338,15369470004),(339,4612140935870721605700),(342,572023678028734493),(344,69827109306455),(345,812186593374775202268135866417),(347,7895909108658213396501),(348,544759509646406076895413289100),(350,1022658462396072983471455846472),(351,1878069769794977812),(353,1148557008771522696),(356,14429503620),(360,12684943517),(361,1927610466483028038),(362,1585317651671154719),(363,76170886956406664758100101),(364,1761412),(365,1134993977717522465),(366,70125667494975766395035784),(367,1144030862041358423),(368,1153060608130384091),(369,86871082541081),(373,9408807835082961436696),(374,106394769996752830660780056),(375,76473708644076886600949880),(377,1135011021691519029),(379,812163626551371781150496833561),(381,9187478466036428415125),(382,7647099837099108608144721767530566),(383,544758907139085328025174319157),(384,17114325164),(388,534855084482653431669647245448),(389,1148557009912324311),(391,76473745542069733964357766),(392,6493974577307047788679),(395,5172628533689108663350128387793016),(396,1585336893997506640),(399,4259929638372809800673721810122877106903269420),(400,188025011888135),(401,96768164429861),(403,38388007003776739491463197),(411,138552894521374),(412,70126147069782688925884552),(416,900803496478842904),(419,116008275722372),(420,1585317652476911689),(426,1029997548225148630083092119577),(429,11953868503918762827780),(430,7969952794534623781000),(431,6653432572926158547058609550336070),(433,1135017065783984215),(445,227057674985559),(448,7969961782488666382409),(456,1589827847965950020),(457,14564262087),(458,117661570228358),(460,999917878962176135),(463,7637744768020833730696),(471,314474552821514204758183313474),(477,15053020595190753755202),(479,32039855025579743263645700),(480,959364588171845684),(481,63473212974262819592171896764212158494),(482,563005484933226569),(485,10268737622),(486,267426484283635819374929559620),(487,66526762426441),(489,107598382910851810973065293),(491,14021110831815758430285),(496,517249969381982002508687944186045084901422),(497,14295474228),(501,959348643239198744),(502,1589788262325714952),(506,4686017987457916854301),(508,1657384043480211527),(510,118207700779032),(512,1116980129031028856),(516,1153061709118554284),(518,111234309981779505667915821),(519,1585336893997047833),(524,116558702551133),(525,2150158270771006118239077379776518),(528,59157542094168722038630835674260176900),(531,940933566386332923277360046150),(536,1481734860644581396),(542,14027391120),(553,1148557009912316124),(554,8449599695888791535749),(555,1121518367771648213),(559,1153061709319487662),(560,309516445619338751469943169053),(566,572025878461775952),(575,1148538315798208669),(579,4686035996356250959901),(584,1121515609998917704),(600,126035018123768025208995866),(603,136903425425432),(606,1148548761762906278),(611,15385147564608570490916),(618,14021056788617746817097),(620,37782326446705681499455508),(621,2515281262251981731506388558430236),(624,1693478818444943444),(629,9298280530967294255311),(631,138553297895580),(633,11953868503918762827785),(635,1135044009858662472),(637,16711983320),(645,188022595969055),(649,2555846082063747991168796903096350),(659,15369281669),(665,96767761965117),(667,195721459179588),(674,1868003),(683,121510062309520),(695,121510330744989),(704,37783396443447943907213332),(710,1121513969188143188),(714,1153061704151834777),(716,1612349146718167078),(717,7969898772232433369169),(718,126035202730826948493983789),(719,1612356293946572838),(726,107599010100150317097787465),(731,186922815889428),(732,1139547059529613432),(733,138554371571884),(741,8117414157133615939717),(743,16040706222),(744,12987210473002452574239),(745,12544200348022960726041),(752,1657454962382864432),(759,67102393593621030745907342),(760,563005484463366176),(761,1878068121400131634),(767,17114833103),(775,2515281262251981731508037960089628),(789,1144052852273684565),(794,563016480653590596),(796,38091780363808571056804168862783684434416950935556),(803,139103053717710),(817,1148555358832804027),(820,140204712829085),(821,1751958533056086060),(824,1143983580826493013),(826,1139528367697264668),(828,3547445),(829,414379000178745364),(830,3910970977696532979718),(831,3252489),(832,3350793),(833,990910679572783251),(834,3350797),(836,1711436586065436741),(841,3547417),(842,3350811),(844,3547421),(850,3252519),(851,544992735355199505),(852,3350823),(853,14352044320389790793794),(854,31434764840877488662020113),(855,138552894521368),(857,1842030525603495980),(859,9371909846631967170592),(861,136904768676041),(864,572025878461456413),(865,1153025970829410479),(868,139104932782293),(870,193519751372832),(871,9297807599670575439881),(872,117108995498036),(873,3252549),(875,9408839389971597344940),(877,1540300898193563679),(878,193520355352605),(881,1481744757793030224),(882,126034354072502719557697556),(883,3514697),(884,14942340130748496445506),(885,140204712370329),(886,14610298737421724516418),(889,32039855016567046115205138),(890,574468863176239737494884647046),(892,1585335793680097305),(895,11990861078954968186946),(899,3449175),(901,3514711),(903,1585335793210335257),(904,544759510679549845812714553484),(911,3514721),(912,140749300818077),(915,126034501659974905484714052),(916,3449189),(917,3481957),(918,2150183033198864486649485104529412),(919,572025878931554364),(920,3383655),(922,3449191),(926,1657385142992019533),(930,7674638256168252801037),(932,954846692007116853),(933,21104030001713084798359002272816791591),(935,140750239539249),(936,963850593599782998),(941,900803498022150168),(946,103366039478324),(948,614084758301793266685371941012),(951,15938549880221713530900),(955,37782953658532082641051652),(964,855787295776956561),(972,9408956492908697215096),(978,1031445275377049801),(980,37782068079683264107937804),(982,13221699716),(988,1860056472072470566),(994,12617809972),(995,139098758094900),(997,11007066164),(1007,1612355194434920486),(1008,12544240884268099248148),(1017,1116996070674464820),(1021,8120721461),(1023,1117003217701371920),(1026,1657381842846081063),(1027,37783433336941040001228877),(1028,382849953355243545),(1029,114861087508177387602190381),(1030,8412399899736201928725),(1034,16979755060),(1035,16979886132),(1038,12751790132),(1040,30225949719762040749342724),(1045,968391031362986036),(1047,9445872513899271258316),(1049,139098758209588),(1052,11678154804),(1054,117110606028852),(1055,74959894790674969426591825),(1058,1148536116775346377),(1060,1134990677303566389),(1062,423388948346847305),(1063,140754200207513),(1064,9371972920119111884869),(1068,14020088513048594522141),(1074,61147003097275227364555517762478899266),(1079,1720444882952626235),(1097,68726255427657),(1102,14020088496555383365692),(1110,102762421323924269040902169),(1111,1153060607593250976),(1112,188022327492687),(1115,188022797295701),(1119,3416421),(1120,33249445004552116728627268),(1121,188022327394335),(1123,3383639),(1124,109957471723587),(1125,3416445),(1126,3121505),(1127,4612235516961863991376),(1128,4612235516961863991328),(1129,4612235513113573171232),(1131,1130524467246309524),(1132,1153061709319864540),(1134,3383679),(1140,1148557009912430812),(1141,12819202207),(1145,977347095474798616),(1148,140204712886460),(1149,1860047126223577095),(1151,141303955308668),(1153,137451571470490),(1155,3137889),(1156,4685968442363652587552),(1157,226505704210464),(1160,141295700902008),(1163,17114833118),(1164,3416405),(1165,3468402263757861158932),(1167,3210116318777810616349),(1170,3449173),(1172,1139528917520589001),(1178,140754603163870),(1182,262470492037476332793191841836),(1184,968384434159108228),(1187,1153061704151851161),(1189,9445872497403912134830),(1192,195720318328868),(1193,2924885),(1194,4686022485559650959430),(1195,7969952819276588228755),(1197,210015244730447),(1198,572025878931538000),(1199,3394583759515912765460),(1201,3514709),(1203,1134990675222896664),(1206,193520220708881),(1207,4612140932572186640416),(1210,8120885333),(1211,85838345148890670566637580),(1214,4612231011163079073852),(1215,1711471770639048796),(1216,1711437685778194461),(1217,53198639728292136364343429),(1219,1157562007659987028),(1224,69827377684565),(1225,227057674731607),(1226,3449161),(1227,31435539658194322865782792),(1228,31435465871218028161794056),(1236,4612235508164831182880),(1237,262473514794756239832910438404),(1240,140750106108049),(1242,9445872513899271258321),(1245,10330415389651731947528),(1251,1531270608053510173),(1252,4612172457770047995936),(1254,193520221102112),(1255,12544200349122673680409),(1258,140204578291884),(1264,1026930674592751688),(1270,1148555360644874430),(1271,1477237857281687620),(1278,1116971880478416921),(1279,3481969),(1280,4058770142156770902048),(1281,3984965144865413660704),(1282,1477228511902638148),(1288,12544240880419607224340),(1290,1657394489981763632),(1291,16980582632),(1292,3481929),(1294,13422952529),(1296,1878051627853185044),(1299,1585318751585435677),(1302,1148548759614873695),(1303,874017103422742146188581216265),(1304,2109613263440440513365112223170585),(1311,423386199097917472),(1316,62267059200504391397392520),(1318,1130524467044843668),(1319,4612235509262530633757),(1320,1711436586065633372),(1321,1711436586065240109),(1322,4686036004056255414320),(1324,1603340847750225941),(1327,68725584355360),(1330,954848893111279748),(1331,1153061704957165713),(1334,210015244730462),(1336,4095582550115855319084),(1338,117658348617861),(1339,66497856833787026402869393),(1340,12581147876616525348872),(1344,136353871331448),(1347,12685000861),(1351,257515709381291294091886362632),(1357,140204712886429),(1358,140749300826269),(1359,1117010365533306933),(1361,703177750965524787600768081940),(1362,1711436586065633340),(1363,1585335794620080160),(1364,140750106124433),(1370,4686036011203483730014),(1373,140750106132625),(1374,136352260620318),(1375,17114218662),(1376,4686036011203080994878),(1382,12101532526851450413073),(1389,4058752124459726594118),(1390,1153061709319389359),(1392,1612349146718314534),(1400,2535568626940742411793932958859284),(1401,16980091054),(1402,9445759841431925784592),(1403,4686022493257373302864),(1406,1130533264211607716),(1407,9298185943824139460677),(1409,1153061706769105055),(1412,227057674960990),(1416,126035128867289459990429732),(1418,1477237857281671176),(1421,7822320286348798533641),(1422,140754200223957),(1424,12483698833),(1426,1837526928123895874),(1428,8523538505),(1429,1585317102317994015),(1430,124831036756731552491823174),(1431,3023129),(1432,136353871233054),(1435,12818825246),(1439,633902378470284645574051872888),(1440,140754468200593),(1441,140204712845471),(1449,62871559003799854209179781),(1450,140204712902846),(1452,1121515609998917656),(1453,202317321011280),(1455,562992289518420000),(1456,88521222373392),(1460,1711437685778587708),(1461,114857251049340193007632444),(1463,15385147564608570695716),(1465,208915598762076),(1466,990910129817329812),(1467,1711436584052031547),(1470,88521356574736),(1473,138552894587004),(1474,487301963811348719686286759906399127740460),(1475,1612345847981678639),(1476,109959686258755),(1483,193519214133277),(1484,17114833056),(1485,990910129817288852),(1486,1153060607592718445),(1487,138553766912067),(1490,22951977047),(1499,4612140932572186443808),(1501,1153024871183392913),(1505,7674638255618497020040),(1506,68916741670855888258367620),(1509,1144052854421422175),(1511,4686035995257209094175),(1513,14942434715137905098818),(1515,8228216247351033626654),(1516,1121517267924459668),(1518,15638241481),(1520,13577366645385034596400),(1522,202323562160232),(1526,208915598770267),(1529,1711471770639106140),(1532,572024229194235936),(1533,7969930299079227113607),(1535,990910679573217413),(1536,4686022494356213825568),(1537,572024229194334240),(1540,12544348966810663755801),(1543,7674638256168252850309),(1547,12544240884268098854917),(1548,855787295105851537),(1549,5172564151737207329654653166518310),(1556,193520355475529),(1557,4612235516961863475225),(1558,96768164659336),(1559,4686036004056255397968),(1567,7674638247921714299015),(1568,188022327492681),(1569,116558500888606),(1571,17114800344),(1573,423388948346847264),(1576,1715923141249335328),(1577,17114800360),(1579,66526762311712),(1580,188024743510103),(1581,4612231011163212865565),(1582,553994437387804704),(1583,136350113235064),(1584,4612109403525161943069),(1585,1564844),(1586,51682885574688),(1589,1878069770868981820),(1590,16980582616),(1591,1211526579919396930),(1592,9187478466036428816584),(1593,15089778950056423038980),(1595,3791296842547965798876687812898302277837701124),(1596,4612109407375734571040),(1597,3080313),(1598,47833655017503),(1599,1531270607113789465),(1600,196819158687817),(1601,4058752121160251867168),(1602,4464580491881709043741),(1604,210015244476503),(1607,140204444410069),(1609,4612231011161803563025),(1610,1144000075715551317),(1611,23690420325),(1612,193520354975761),(1615,8117540287063193264261),(1616,1117018059967373385),(1619,13490004103),(1622,1022438075987951764),(1623,1787984030600568836),(1626,972894631594926228),(1632,1135032455792238659),(1634,193520355352608),(1635,193520354926609),(1638,25233924197),(1640,1004424227301474462),(1645,140754200223945),(1648,193522569568273),(1652,1612380482799681606),(1653,139652339318879),(1654,140204713124056),(1657,37782953658532082238308398),(1660,4686036004055584251936),(1661,4686036001857030815817),(1662,409875400551038996),(1670,1585318750780121105),(1671,1958031),(1673,210015244755031),(1677,3837337138634177118216),(1683,11946786982),(1686,107598382910851810972835861),(1687,1153060608667254963),(1688,954848886466486293),(1689,13909417055807135875151),(1693,1720444885033402455),(1698,990909029500002437),(1705,1711436585125765173),(1709,210015244755006),(1711,572024228254310425),(1713,210015244755038),(1714,841870561897736514734740119572),(1715,1148555360645005502),(1717,1657385142991847469),(1720,1603338648727093284),(1721,623991905946860888497117528197),(1722,4058752122259763494944),(1729,108209708036477792544997382),(1731,1139529467276009619),(1732,1116976828281249879),(1736,1116979577059811357),(1737,5839118368),(1739,193528878145568),(1740,1148555360644874399),(1744,136349106503761),(1746,1004424227167240348),(1748,31435539626667473790705672),(1750,195724143591525),(1752,14020088505352482889765),(1754,1711437685778587740),(1758,1153060603028578328),(1761,66498779238544706290983045),(1762,9335169515514951745656),(1771,122609909473438),(1772,1148555358832418927),(1778,1139531116745236676),(1780,14161526950),(1782,9150485859658302169097),(1786,7010564444274947711049),(1790,14093884489946221633567),(1793,7674638255618497036428),(1795,702645114417455128),(1797,1144001177240715297),(1798,123323420585953309321592861),(1799,1148557009912053934),(1814,140204444410057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722615 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65a199c1551831 0x1e0c17684330352 0x38403c82c10666 0x1cc438f80a701a2) (w 0x18143ab87550ebe 0xc1c10387bd0996 0x11d410482ab0a8e 0xb4404c407980fe)) (q (w 0x1fe0aa81f70666 0x2f7408f839700f1 0xb0c0fb81b680f3 0x2f7408f8b431732) (w 0x1e8408a87bc832f 0x1e40cb82ab022b 0x1e62b98023023e 0x1d5c58888cb1b61))) (q (q (w 0x1ef466684cb0b46 0x7fc2b982ab0f6a 0x245c6de827e832f 0xaac3d081150cb6) (w 0x47c0cb81158ae6 0x324053407980f2 0xb0c00c821905ae 0x1fec04081110236)) (q (w 0x2f7403c8059110e 0x1643018a9f0046 0x65451340a780f2 0x245c33a8b9909ea) (w 0xa5422e41978dd6 0x168c5b786370bd2 0x232c48c84cb14a2 0x7fc0cb811484ff)))) (q (q (q (w 0x29c442827f0432 0x18143ab875f0e3e 0xb5a03cc07900b2 0x1e2053c36b0dea) (w 0x7dc0b240798ae6 0x1d9416c411582aa 0x1e40cbc27d0482 0xa9612082a484ff)) (q (w 0x88431b42d180f2 0x168c5b78c170c72 0x17040de80e30996 0x78c3ef85bd0b86) (w 0x97c183827d0552 0x246445f88cb0e62 0x22143ab87550a86 0x181442588870f66))) (q (q (w 0x9fc168857300b2 0x8c1cb8079013e 0x1d220e7c1cf00f3 0x21dc35387eb022e) (w 0x15cc03f8791039e 0x73e18380790046 0x47c16180a70031 0x2f7404081110236)) (q (w 0x8c03c8749014f 0x1e440aa8b528443 0x21dc3f583ab0d4e 0x47c0d8811702ba) (w 0x8c0408573039e 0x1e4088811b0032 0x11e45d283be82bb 0x245c27a86dd08fa))))) (q (q (q (q (w 0x9fe2d18264839f 0x47c43b81cf1102 0x1d7c46588c70e3e 0x21ec30287570eaa) (w 0x6c0ae87cf0ae6 0x21e4088811b0032 0x1e43a480790442 0x3f40cf8b9682bb)) (q (w 0x70401282a10546 0x168c31a895117da 0x16f42e081bd1102 0x232c398871f0fbe) (w 0x1d5c3aa875f117e 0x27c3d8887b09c2 0x9f455f81e300a2 0x90415288790a86))) (q (q (w 0x8c1cb807902ba 0x8f41f384388047 0x1e604780bd073e 0x3f63d783810f69) (w 0x1404221819d1895 0x73e2808c9882bb 0x343c16c80731305 0x189433186571642)) (q (w 0x12f2110c1b3060e 0xc1c05a8d0f009a 0x1cc03382c8809b 0x24421b804c80cf) (w 0x1360d98221002e 0x9cc68780950189 0xb640448b53016a 0x19c02683bd086a)))) (q (q (q (w 0x189c481404d8366 0x9b4590818d150e 0x19e0d48bc3016a 0x2dda04ac09f0f69) (w 0x1c400c40b5858a 0x39c244406580ca 0x122c2268929044a 0x25045fd801881cf)) (q (w 0x11ac0eb856f035e 0xd84245844d1056 0x244188418d802e 0x54e0a980170032) (w 0x70c6408d531709 0x1ed42a185a317c2 0x134c3d080ff08aa 0x81c25d84cf097e))) (q (q (w 0x79c25e4221885a 0x89c11eca87044b 0x1e0c0c187a100e2 0x14fc0df81950332) (w 0x6409587a30442 0x8240968307024a 0x22fc48b87bd08ea 0x1d5439887571196)) (q (w 0x1d744ff875f0e3e 0x1ebc21685730c0a 0x1b5a0dfc023023e 0x8861378137060e) (w 0x6fe15581bf032d 0x12602580491491 0x262025c1bf032d 0xbf40f187b517ba)))))) (q (q (q (q (q (w 0xb3426986051836 0x39c42482ab0f42 0x113424483790442 0x43c08f8083060e) (w 0x12c245884505b2 0x6e20dfc5730046 0x1b44a086250a8a 0x12240df882b031a)) (q (w 0x122c42280e70732 0x12e011844d0096 0x20c5ee852702c9 0x98c02a8c2c80db) (w 0x25044ab823481cf 0x2114245810f02ae 0x63607f8454821f 0x47414f81811705))) (q (q (w 0x6208ec12d04fa 0x196c0b041b981f2 0x6fe357802302c3 0x81408e42218556) (w 0xae208ec0230442 0x6743c18091024a 0x87c62b87a3032a 0x5c28f84f50ade)) (q (w 0x4b4025851b0a2a 0x1e82092c023023e 0x1e8c1a0812518b6 0x12c28f84f5023e) (w 0x11ca08ec11d072e 0x4962b7821f0906 0x32d208ec2ab0239 0x3ee226848f01f6)))) (q (q (q (w 0x1eba08ec11d032d 0xee2102c7bd1252 0x122c3d28bdd035e 0xa4c55182a28443) (w 0x1c7c29b854f05aa 0x1db43b886990e52 0x168c2a182650ee6 0xb3426982210f6a)) (q (w 0xb643d0801b0106 0xf4422c812d024a 0x147c3d187b70c52 0x6fc08f87af06c2) (w 0x146c28a8017023a 0x4962b980230096 0x7dc21b810f0761 0x122c1b087830f42))) (q (q (w 0x1e8c3d7819d0332 0x8c0928017023e 0x12c28d85150a3e 0x6bc5fd410f823a) (w 0x11ac08083eb1282 0x24a41b08cb503ae 0x3ec3d7848b1056 0x5c011844d021e)) (q (w 0x474025851b0a2a 0x318a00bc1970556 0x80c19980bd0466 0x3254441404b82aa) (w 0x3ee28383fc817b 0x1faa080c1d10f61 0x4ac3f4410f8256 0x49609587f8823b))))) (q (q (q (q (w 0xccc3c1819d07f9 0x5cc0b24197806a 0x6fe0d8832c835f 0x1aea0e8c5270ac5) (w 0x20140b141d78232 0x10b41c8853c8443 0xae62ba87ae8467 0x15d42b6823910e1)) (q (w 0x123417f8bd88473 0xbc40ea42c3889a 0xb0c096830e83ab 0x512168c4bb091a) (w 0xe0c02f87191232 0x8cc4cb853d06fa 0x9a02fc575085a 0x28046ba861d05f2))) (q (q (w 0x16fc0cd8d5f1212 0xc0c36140278a0e 0x8ce32f828c828b 0x184c0d48d5f0fd5) (w 0xb5e174863f115e 0x141c6af8b9d1401 0x1f3c0cf810f05db 0x16fc248842d05ae)) (q (w 0x15ac63684bb08ea 0x74a16bc65f0c16 0x1844cb41d38b7e 0xbd40e942f186a2) (w 0x16840a2894b065e 0x190c50e85f90c26 0x15ac17482870c7e 0xbb20a2c65f0c16)))) (q (q (q (w 0x1f0421685bf0336 0x12ec095814503e6 0x197c305856b19b6 0x51616882d7099a) (w 0x1d6c3d783511181 0x150c2b68cdb1776 0x188c2d082330f6a 0x1e84174863f0c86)) (q (w 0x5143d885bf099a 0x516168865f0976 0x87a0e9c1050f69 0x7ce5ec82c3025a) (w 0x132c3f542338976 0xb4632285071796 0xcda16bc9670f61 0x13dc2168575004e))) (q (q (w 0xb6a176c54709f6 0x2bfc02f42fd8256 0x57a02fc89710e6 0x55403f809905ea) (w 0x58c169415f83ee 0xbe42d383038f72 0x280438b871f0c3a 0x10cc6708bf91212)) (q (w 0x4ac3fb815f0f3a 0x15b417e805f0232 0x220426482ed112e 0x82416b85bf0266) (w 0x357c087405f88ea 0x11d4248842d05db 0x2b84162874a85f3 0x2dac2b685a30012))))))) (q (q (q (q (q (q (w 0x294c17c84fb10f2 0x1de43bd88cb0e6a 0x17c30a84cb1ac6 0x11d410482d70b7e) (w 0x17c09582d080bf 0x5e4061817c80bf 0x5cc03c808f00ca 0x6cc0aa833318c6)) (q (w 0x514119805e80f3 0x31b4241845280bf 0x16841288acc8187 0xba414386430f3e) (w 0x2f443a88511132 0x2c7425d80c31106 0x182c0e5856b19b6 0x40205ec6291222))) (q (q (w 0x2f43df8a9b0586 0x18ac44140bd8976 0xdf41c1841a8187 0x13d41f6853c8203) (w 0x4ec59785dc828b 0x5160a286550b7a 0xa4c1d084c70dc1 0x2c6c0a282910202)) (q (w 0x211c23a820910ce 0x15b42d187910866 0x21e426784bf0336 0x40606188810fd6) (w 0x21cc3ce856d0d59 0x132c57f82fd112e 0xc1c716810101b6 0xa3409982870256)))) (q (q (q (w 0x12ec0f980c30cba 0x4040f982d68203 0x17e02f84bb017a 0x113424582ff16e9) (w 0xb6410f8454817b 0xf2080c4bb025a 0x265c6f6805d0366 0x4b410f8b9b0696)) (q (w 0x10b465085070336 0xbbc09588710fea 0xf625d82e90202 0x4ac3fa8239004d) (w 0x151c0008871085a 0xf43ec84d10c52 0x4060f187b880bb 0xb4c018840d0441))) (q (q (w 0x141c2df85430f72 0x22fc4ff814591ba 0x1c6438b871d0e3e 0x10b409587f502b6) (w 0x12ec05e88711942 0x17444a803d1136 0x22a201ec05f0f76 0xf602f803d02c2)) (q (w 0x98c12789ff0bc1 0x1b41b585270e3a 0x1e6c16c843319c2 0x4ac3fa82e900fe) (w 0x368202ecbdd0b7e 0xbd4631890903aa 0x9a02ec87100ba 0x16fc02e842d0aea))))) (q (q (q (q (w 0x4ac3fa85070336 0x1eec31484bb0a8e 0x21fc26687d90992 0x12a013c05f007a) (w 0x10cc3cd87ff0366 0x404191404b883e 0x1c5c02a81550dca 0x14f44cb879b0e32)) (q (w 0x3284216835105e2 0x15b40a2405d912a 0x169c12183028203 0x242438b871f0c3a) (w 0x14f45fc8a011aea 0x12c0a2c56d0b7e 0x36c44d805d10e2 0x4ac3fa819b112a))) (q (q (w 0xba43dd802700d6 0xf443f84cd0fb2 0x7fc3ec402780be 0x21fc01388a9099a) (w 0x2fe2013c05f007a 0x1e6c283819b0866 0x1f6409582870fea 0x1984453861509a6)) (q (w 0x191402f80270f76 0x2240388174807b 0x36a2025c1a91b86 0x176438879b1bda) (w 0xbda038c48b193d 0x100c1ff8ca10dc6 0x4a4025851310e2 0x216c44d847502fe)))) (q (q (q (w 0x341124129831a 0x5546e18089150e 0x34b409d400d8366 0x1d343a18693117e) (w 0xca4019871082e7 0x19541578625149a 0x99c2de8a710cae 0x150c0b98be10bba)) (q (w 0x216c2d180ff001e 0xce183818d112a 0x17740c185bd0479 0xa445524179860e) (w 0x1a4c46585e70276 0x5e43a6874302e6 0x168c3cd8ded0066 0x341cb818d112a))) (q (q (w 0x6343dd8ca1060e 0xd2c5268656801b 0x68c50089970b7a 0x12c094879b1bda) (w 0x3fc454851f061a 0x1c44388ca1085a 0x13d40064033831a 0x66c0388871085a)) (q (w 0x172006c7bb0fea 0x1ad41fc8269015a 0x914405866b127a 0x232c4ff8d5317c2) (w 0x14f438c871d117e 0x1fd40cd800d1402 0x1eec42d889b0066 0xf445484bf099e)))))) (q (q (q (q (q (w 0x328421688950b46 0x1f640c6807110e2 0x229c265887f09a6 0xb6425d805f004e) (w 0x9e1a98042801b 0xce54e826f18c5 0x512006c11f0019 0x58c0ed403d8a0e)) (q (w 0x357c28380310b3e 0x3b46b5812b0fea 0x1c7439888dd13fe 0x16fc021cc830e2e) (w 0x21c4454842d139a 0x3405e823902c2 0x1eec3ec819f1136 0x16fc035822880bb))) (q (q (w 0x1eec069819f001a 0xf9c05b405f90fe 0x6dc0468d2f00ca 0x343c12d82550552) (w 0x2e6459f845f001e 0x2d0c16c81bd060e 0x17402f88a91222 0x24f202ec7d90c52)) (q (w 0x27fc6408a710162 0x185c30c85ab0e62 0x272438b871d0bce 0x10b44e68b5f1352) (w 0x1ae42d889b10e2 0xb64035848b17fd 0x3443f844d0472 0x31ba038c2cd033e)))) (q (q (q (w 0x840b38087095e 0x1a6421484330446 0x8343d48c6109b2 0x229c16680710ede) (w 0x216c44d800d00ba 0x1eec3ec80d3033e 0x10b402189cc80bb 0x1f640cf889b10e2)) (q (w 0x20c08940438b7e 0x8d42448a8104f2 0x58445480430916 0x113411c84dd09c6) (w 0x19405b4043801a 0x173c12a81b707e2 0x9e46d2800f1a1e 0x245c16c81bd1732))) (q (q (w 0x83c02f88a91686 0x1743ec87bb0086 0xb540a586aa8087 0xd6c09586d50fea) (w 0x25dc0b3853707ba 0x1dc434c87290e3e 0x9940e287730eda 0x444a85a3017e)) (q (w 0x3411c806b072e 0x34c0cf885b1136 0x13bc45382cd08b2 0x1eec3ec805d0086) (w 0xe0c402867c8087 0xb4c3dc80311ad6 0x10b444d82390b7e 0x1c7c4ff88dd0a0e))))) (q (q (q (q (w 0x1fd420787170e3a 0x22a417788710256 0x2c2202ec00d0cd2 0x103c48d87170bd2) (w 0x66c06d800d0a0e 0x22a202fc12b0fea 0x17443f805f03fe 0x7b202ec0430f76)) (q (w 0x184c528405f97da 0x18542838c0280e3 0x37b4148813a811b 0xb0439183330d26) (w 0x8e4438806b139a 0x66c04688a9060e 0x2de006812b0fea 0x122c42281570021))) (q (q (w 0x23445482d9016e 0x4ac3fa819b001a 0x111c22286f2816f 0x2654199845d05ee) (w 0x1c6438d82c11232 0x15d44e6895f00d6 0x2fe44d8871085a 0x111c52886891041)) (q (w 0x4ec22e80570bd2 0x1c6434989191196 0x10cc4b6895f0e46 0x22a406d804d0f36) (w 0x343fa819b011a 0x2f740e8404d872e 0x294431788950b42 0xd9438c85e91196)))) (q (q (q (w 0x13d40e38aa71236 0xc1c00d80bf009a 0x36c04688a905b2 0x66c00680b710fe) (w 0x2eda026c12b0fea 0x229a02bc96f051e 0x1eec021805d009a 0xd4c21880268087)) (q (w 0x318c0478176804f 0x16ea026c1550666 0x2f74036856303b2 0x23e2938d7280bb) (w 0x6ba021c11f0085 0x23ac19840b797ba 0x141404d8298817f 0x241c0b5409b885a))) (q (q (w 0x135449e411392b6 0x2d648c88cb016a 0x178c0e081e301cd 0x16fc03a8ae1162a) (w 0x1bf43988a1913fe 0x10b41a887e10dee 0x66c216803c81cf 0x1ec443388790fd6)) (q (w 0x16fc28382288253 0x1ed43f781578336 0x1ebc0ab87e882c3 0x53c094816101ce) (w 0x182c2b5828d091a 0x58e23a82090cbe 0x97c1be828f02d1 0x1cac4f78acd0a9a)))))))) (q (q (q (q (q (q (q (w 0x1c0437e86991432 0x22b42a1807506a2 0x220c3ee87f91c16 0x1efc44c886310ea) (w 0x15ac095820902c6 0x11d432f828d0c16 0x2fa0b1c48d029e 0x2fe39081a904de)) (q (w 0x582094c87b0251 0xa1c1714161901a 0x10b41a880db12be 0x1e8c0cb803c82d7) (w 0x82405f842d02d6 0x66c114416b88ea 0x36c0ab41738a0e 0x2fc0b587af0fd2))) (q (q (w 0xa3405f812902c2 0x58c24682e90cbe 0x2b344d8879e8253 0x21443f086fd1432) (w 0xba42ba828d1132 0x23fc43a888301b6 0x12340b181290f7e 0x4a6021800d0c52)) (q (w 0xbb20abc2cd0285 0x219c440842d0c2a 0x2d443241638f62 0x27fc0768b5b1ad6) (w 0xd441a6873111ba 0x1c5c38e850309f2 0x8a44af8c830e32 0x15d42df842d139a)))) (q (q (q (w 0x72429984d8816b 0x5545e985ab0d42 0x39c23681fb185e 0x1f543ed87c10f0a) (w 0x2d40ca819f0346 0x15d42df8173004e 0x24946b2416b885a 0x16843b681cb0382)) (q (w 0x30bc4c087b509b2 0x1e843de80e7059a 0x10b45c4857502d6 0x31fa073c043001a) (w 0x10a449280211356 0x13643d483fb09f2 0xb3460081570eda 0xebc30a8981033e))) (q (q (w 0x21b443987cd0b7e 0x11d407387af1086 0x12340b1814f001a 0x1343c340e78086) (w 0x1364160812b02c2 0x16ac5e986a10392 0x7ec61785910b42 0x68c17e83c508da)) (q (w 0x15d405a8173004e 0x9e21680db0b7e 0x9c3de80fb08d9 0x12340b1842d1712) (w 0x16fc0b9811c804f 0x58c01387af01b6 0x10c00680e7091a 0x13614687b4804f))))) (q (q (q (q (w 0x2a3a013c129004d 0x83202dc38300b6 0x16c05d40e7833e 0x11742f68445088e) (w 0x1c6438b89190e62 0x36c45189cd12be 0x49205dc42d0aea 0x21d444180bb0336)) (q (w 0x123400680270f7e 0x29e423140278086 0x187c185893481f7 0x66c02b411d8cb2) (w 0x4ac14687eb10f2 0x191408e8881130e 0x9c08e8042824b 0x2bd444982da8253))) (q (q (w 0x65432e8b03051a 0x1e5404d81f0829f 0x1fbc143891900b6 0x4ac3e987190e2e) (w 0x225c2ba80e7139a 0x16e23a8209085a 0xa3c14381690fb5 0x1e74086825f0a0a)) (q (w 0x1cac1aa854300ea 0x246419b80610d32 0x17c407d87010dfa 0x16c2bd83510fc2) (w 0x10b432e828d1982 0x10c00684750412 0x67c0d1814e80b7 0x9c092805b0336)))) (q (q (q (w 0x4a40068043091a 0x2edc14a896e80b7 0x26e32e828c80eb 0x1d606d807510f2) (w 0x1fac5eb89870439 0x47444080750336 0x3402d8d3101b6 0x9c3228043091a)) (q (w 0x257c1a8804c80b7 0x10b4021800d0cb2 0x224c04d87b480eb 0x10c03a80fb8f7a) (w 0x1e841748a6680eb 0xbac0ce81990f06 0x3ec32c8629032a 0x1d60218075023b))) (q (q (w 0x108402186590099 0x14fc38c8919117e 0x10b42ba87b7001a 0x38408e804301f6) (w 0x11d402d8b5900ea 0xea026c0270086 0x287404281c100ca 0x39c3d484d90696)) (q (w 0x4243e682cd08c2 0x3c3d7886701b6 0x27243a78a02801f 0xb640078287143a) (w 0x150c2b68873060e 0x66c58187e8801f 0x21ac4f0800f032a 0x4a4439865d0136)))))) (q (q (q (q (q (w 0x1234006804d0f5e 0x6ea013c0270086 0x13ac0278bc500ca 0x122417d8c710246) (w 0x113427d8c6d08ae 0x4143e9404d82aa 0x412027c7dd0faa 0x16e3ca879f0f2e)) (q (w 0x13428e856f03e5 0x13e27d804f00b6 0x145c2b7868302a5 0x1f6c0aa804d0a3a) (w 0x1360ca8c6d00ee 0x31b40268cc1009d 0x412026c42d09f6 0x1fe43f787f10fca))) (q (q (w 0x67c0d1804d05b6 0x13627d8c6d0336 0x22ac44b803d0fed 0x226404687ee809f) (w 0x824095804f00ae 0x31b423a842d009a 0x58c441404d89f6 0x2ea026cc6d009a)) (q (w 0x1fba027c0db016a 0x66c09582db0702 0x1342168cc1009e 0x9c27d8c6d001a) (w 0x74c3de404d8086 0x13410387b70f7e 0x9c0218c6d09f6 0x9c6238042809b)))) (q (q (q (w 0x16b402f404d809a 0xb2c45f88cb13fe 0x25bc38c871d058a 0x168c2a1842d139a) (w 0x15e32e8138809f 0x16e021802718d9 0x21cc1d784fb10d5 0x3423a887500b6)) (q (w 0x10c4368843004e 0x66c007405b809a 0x15c43589e10fd2 0x21cc647809b0cba) (w 0x9c006805b19da 0x47c02680430f5e 0x340eb8042801b 0x3e59488a8801b))) (q (q (w 0x9e00688711116 0x10e0068b291115 0x183c1ef83d91181 0x1c2c458404d89b6) (w 0xe1400482d30bd2 0x28c579405789fe 0xc140d6883f065a 0x18c0e2855080b7)) (q (w 0x2b6c09d838909e6 0x67c069867f0da6 0x226c42d804d0dda 0x1a2c02b8543005e) (w 0x16fc3a0873d0e4a 0x13fc4c98717198e 0x2af2026c00d1116 0xba438383330a16))))) (q (q (q (q (w 0x130464487d90ef6 0x1c5c663879b009a 0x444a83971326 0x222c45384ff0b72) (w 0x16e411c88a9001a 0x13600687bb114e 0x1d9c39888fb1b05 0x15e37686a507c2)) (q (w 0x85c62f81510b95 0xc14543832d04de 0xe14287895480bf 0xf641ea88c080eb) (w 0xe14287800880ef 0x64443f40858c2a 0x3444580a3800e 0x1cd45c340b58c52))) (q (q (w 0x34ec02b8a550ef6 0x168c2df861509fe 0x15e04285430ada 0x34445889b10b6) (w 0x168c2b6854300ee 0x17ca03bc8a90b7e 0x322439787790516 0x150c03b85090956)) (q (w 0x3444580b5112a 0x1343dd88a90c2a 0x55402d404d804e 0xc643cd87ff0fea) (w 0x264c38b896d081e 0x1eec021887109fe 0x3444588a7009a 0x273c43f40439152)))) (q (q (q (w 0x222c594887080b7 0x941514077801a 0x257429b8951100e 0x8e444a85a30a86) (w 0x18a444d8459000e 0x143c02d83970c2a 0x237449287291ac6 0x3444587670eda)) (q (w 0x36d40518894804b 0x1dc31487bb004a 0x34445804d0086 0x174c43f40259152) (w 0x232c6da8895000e 0x112464487791232 0x222c3dd8077004a 0x10c314804d001a))) (q (q (w 0x16f450040259152 0x168448b81bd09ea 0x1f640cf84bb11b2 0x10b400685b90cd2) (w 0x2d043fa404390e2 0x1c5c6f688c71186 0x10b402189cd1332 0x8e43ec837f033e)) (q (w 0x229c48885b90cd2 0x21c401286451116 0x1aa021c7bb001a 0x21c42ba84d3033e) (w 0x16e0258c5e809b 0x235c6ec406b9bda 0x2a3c36f80c9027a 0x12ec297806b0742))))))) (q (q (q (q (q (q (w 0x21c4216857506fe 0x1ae28087f509ea 0x64c059802d181d 0x3fc04483bd014a) (w 0x6a41838c5f0022 0x1ac4cc401188fe 0x443cd8ded0346 0x21c4216857506fe)) (q (w 0x222c28087f509ea 0xb34026402d801a 0xccc0488174809b 0x4403284bb0f32) (w 0x68c38b879b1852 0x21c40a48c65118e 0x94090888b060e 0x463dd800d0946))) (q (q (w 0xb400881ef0fe9 0x222c251804d0fb2 0x21c401287bb001a 0x132c33d40118086) (w 0x10c008887f01b6 0x1eec006888b10e2 0x5540fb87448023 0x1a643cd8977035a)) (q (w 0x27243b9841f0866 0x34c166819f04ca 0x68c62e88ce805b 0x317446840438866) (w 0x10cc701879a809b 0xfcc292819f1402 0x16f468782550b42 0x20bc4da87d909ea)))) (q (q (q (w 0x2364000823905c2 0x245c0de85ff08be 0x24442dc861f0cd2 0x1ae1838645114e) (w 0x49c18b821f0ed1 0x17c0f38abf1bd2 0x134c3ec81a9060e 0x9400884bb00d6)) (q (w 0x14da042c00d0f76 0x1a4c45f813b09e6 0x782048c7230e32 0xccc5a9820305ca) (w 0x1ffc20f81b302aa 0x28e663853d0f36 0x1c6404888bf14b1 0x364c37686d30146))) (q (q (w 0x2143fa819b0a02 0x12fc26784d30fb2 0xe5c445889b10b6 0x22542d18459060e) (w 0x12ec0358629000e 0x343dd80250022 0x1c265887e800f 0x443dd84bb00d6)) (q (w 0x3712003c025001a 0x1ae453806b0bfe 0x10d4039808900cd 0xb044e4406798be) (w 0x4dc21981a3065a 0xc1c02d805f0f36 0xa3c588405f8352 0x68c4b689c90e32))))) (q (q (q (q (w 0x15bc033879b0866 0x1fd401687d900be 0x168c11c80070a02 0x444a802500d6) (w 0x3444587bb0022 0x5540668c5e805b 0x1f643fa87ff00b6 0x1343cd819f0336)) (q (w 0x444a85a30086 0x34035800d1116 0x1eec0128007005a 0x168c657402d8022) (w 0x7e426c826b0042 0xb340cf897704ca 0x1dc43808699005e 0x110c06d845d12c6))) (q (q (w 0xccc4bf88948087 0x10c3ec807f17ba 0x216c458896d0f36 0x9418380111136) (w 0x1c6437b88c7005e 0x11744b187711232 0x110c00387bb01b6 0x34445802d10fe)) (q (w 0x5c4211890a800f 0x961c480628023 0xc3409b8af30661 0xb632d89470356) (w 0x9c0168c7d0fe9 0x3444588a7000e 0xb43fa404390e2 0x13627f85011152)))) (q (q (q (w 0x19a40168d910fb1 0x229c2dc8043001e 0x21c4006888b000e 0x51c07c8400801f) (w 0xc944a5402d8356 0x2d52021c32b026e 0x23e4417831b1bae 0xda43d6405b8c3e)) (q (w 0x2b6c20f83790762 0x20424c889b028a 0x16fc00088950a86 0x20405c8195009a) (w 0x334402d404d8932 0x22a448889170bfe 0xb411c80b9009a 0x1c24c888b0102))) (q (q (w 0x229c2dc800f0002 0x2334614404d801a 0x2a1a02dc4d31302 0x17e39080bf026e) (w 0x1c0068d891115 0xd7c2e086fe80c7 0x1002033c5e50bc6 0x1734024406b8096)) (q (w 0x11c422883470cae 0x102c0234049949a 0x113c2288347002a 0x2a1c0248dd708e2) (w 0x3d4035800d037e 0x29dc1804015800e 0x2ac00a4047863a 0x2bc2ca879b008e)))))) (q (q (q (q (q (w 0x1f6407a806704c6 0x15425d84cf09a6 0x28141d085350696 0x231c50c89ff0e2e) (w 0xdfc0a481950e12 0x226c42d823918ca 0x86c03b88a9000e 0x344458871085a)) (q (w 0x3164319401588b2 0x1c6438b88cb118e 0x21fc26580479852 0x1344388063002a) (w 0x314200ac00d1116 0x1e6c26982650866 0x6540d881b50fb2 0x168c28080b9000e))) (q (q (w 0x401688950fea 0x3444580070932 0x4545ee88948003 0x684132879b0b46) (w 0x258c38c81c10ee2 0x37c4e382bf09b2 0x132c006888b0886 0x1c040800110fe)) (q (w 0x12608b8006805b 0x19840ae82870f35 0x18e3fa888b10fe 0x22dc44a8c6b0e09) (w 0x1fd42808063014e 0x132c01687d90092 0x54040800110fe 0x134314800d1116)))) (q (q (q (w 0x12641ae4001800e 0xcd409b8af2802b 0xcc198402d8662 0x392031c6610067) (w 0x1f640d882c10976 0x1ae0038001059a 0x1ce32b80a10bdd 0x1c5c463800d0291)) (q (w 0x1ac03984f51852 0x9bc4ea821702a2 0xc341968333026e 0x6c401388710582) (w 0x400782cd0fb2 0x674632406b800e 0x140418383330f36 0x21c4160806b0fea))) (q (q (w 0x3c16687d9004e 0x3e006888b0002 0xca013c66100bd 0x18a416086610362) (w 0x402682cd0fb2 0x5743cd4033800e 0x21fc26583070666 0x3c1608081002a)) (q (w 0x1243fa800d1116 0x13416687d90362 0x601980070002 0x1622003c0e90371) (w 0x22c0b2803b06e2 0x9c403d80f9039a 0xce1058560801f 0x12605c811100d1))))) (q (q (q (q (w 0x223427b8b291155 0xb3426989a8809b 0x1f4427f8bf880d7 0x2874026861500d6) (w 0x1e3a039c001001a 0x1de3c9879f1652 0x9642fc83bd105d 0x6240f382610552)) (q (w 0xc14021832f15e6 0x21d403089ba8087 0x10742de80c70f7e 0x1c5c34983930312) (w 0x12ec323853f0e46 0x197c0ca828d0086 0x400681410496 0x134c68d4043943a))) (q (q (w 0x1f74030837f0aea 0x1cc3df8875111e 0x40068043009a 0x10f40db84a1032a) (w 0x6dc0c5800d00ee 0x1ce59487ae8087 0x223c3e8805b10d1 0x2b6c00e802480b7)) (q (w 0x21ac27985431ae2 0x1aac340828d0daa 0x1c9409d8cc51c1a 0x440c3868b0e2e) (w 0x210c43685bf1326 0x4603980d31652 0x15ac0088c6510e9 0x6b432f8ceb0c16)))) (q (q (q (w 0x340a080ad032a 0x128422c824b0002 0x400681410086 0x121c0238874803b) (w 0x16c12582cd09a6 0x10b40354025801a 0x13fc30a87d110d2 0x940d68cea80e7)) (q (w 0x10c0ca800d009a 0x31b400ec01d0002 0x1cc02d40438002 0xd8a02dc88f111a) (w 0x3402d84ff004a 0x1ce27d8898804b 0x22ac2ba84d3009e 0x92c012886310ea))) (q (q (w 0x216000800d00b6 0x140ca801d0086 0xc14016401d8002 0x3459481408087) (w 0x331c00840898002 0x182c2b589930e2e 0x67c27f80d50cbe 0x50412580890f5e)) (q (w 0x10a008c001001a 0x21d40cf86b70cbe 0x7412580110f7e 0x46000800d0282) (w 0xb455482e711d5 0x1ecc0cf805a803b 0x179c517402d8fa2 0x50c4e680439a36))))))))) (q (q (q (q (q (q (q (q (w 0x134c1bf842d0aea 0x1efc4318875059a 0x92c0428025009a 0x40068011005a) (w 0x1ebc59487be804b 0xb41258025033e 0x40028011001a 0x16f42b5823e8023)) (q (w 0x128427a860b0c8e 0x311c49a85ff037a 0x10b4012c61f0cb2 0xb6008800d0002) (w 0x664703801d0f45 0x19640168195033e 0x114a016c0110002 0x2cb427a87171b2e))) (q (q (w 0xdfc30f865918ca 0x400681410aea 0x1f0400e878480b7 0x16c0ca819b0346) (w 0x432c802d0f42 0xdc61f401d8022 0xa144748a75025e 0x191c68782551682)) (q (w 0x107c50e8e0f15ba 0x9418385ff037a 0x1f34433819f0cb2 0x354008801d0f5e) (w 0x76000800d0282 0x35400e884f01e5 0x340a080110cb2 0x13d407b401d8002)))) (q (q (q (w 0x10c0ab4025808e 0xdfc216819f0df2 0x2c2016c4d30aea 0x27fc6408cf314e2) (w 0x185c30c85ab0e62 0x2d7c38b871d0bce 0x134c29f806b1392 0x10b42ba819f059a)) (q (w 0xe442587b3111a 0x1b3c5474037801a 0x140407b87f7035a 0x225c2a18a3109ea) (w 0x26c183837f10be 0x10c660802c8087 0x34c2ba842d0136 0x359c2de8ada805b))) (q (q (w 0x159a021cdf50bf2 0x29c439889ff100a 0x1c5c38e84fd19e6 0x179c30c85ab0b52) (w 0x95c4e4853f008e 0x1ef416684d300d6 0xdfc2ba802d040e 0xc1c012402d885a)) (q (w 0x67c3de82cd09a6 0x4008802d032a 0x4002801d006e 0x1840648a8e804b) (w 0x24d43e08b7d149a 0xd2c27a850101ee 0x1f3c25d83cd1462 0x17c402785a30a86))))) (q (q (q (q (w 0x10b43e4809b0fa6 0xc1c32e857506fe 0xb6000800d0fa2 0x9cc15d85cf0811) (w 0xcd410982f30a42 0x1f043c28abb01ee 0x66c0d1865d060e 0x1f6c000802d032a)) (q (w 0xde00287a0805b 0x440008025005a 0x28740354025803a 0x366407b8613035a) (w 0x13d428087e9062a 0x1ebc0cf8c79033e 0xb3400688690002 0x14000402d89a6))) (q (q (w 0x9443987cd005a 0x10a008c01d0022 0x76183837f0a86 0x9ec0438223052d) (w 0x1a54342814d0006 0x1be40d08b97164a 0x141c26982cd033e 0x358c6ad82b5095e)) (q (w 0x237438f897702ce 0x1d9c3b886790d32 0x212c44789810ee6 0xe43d9819f110e) (w 0x50444684d3059a 0x8b2001c001001a 0xc00080258cba 0x440068039056e)))) (q (q (q (w 0xb600287b68007 0x1ed2021c0050f7d 0x285c4404047800a 0xbc02dc11903d2) (w 0x1ae00180110002 0x1842042c4ff0d81 0x31ca043c8f3130e 0x10a459280210446)) (q (w 0x33f43d484d90866 0x134c16680df123e 0x4640f480868043 0x182a043c021072e) (w 0xcf42b24089930e 0x842f385d70baa 0x1dc45b9885904ca 0x247c15f89630e66))) (q (q (w 0x34c26982cd0506 0x4640f480888043 0x134c11880210113 0x2140434021859a) (w 0x40108207005a 0x8603580030022 0x9b42e789d51acd 0x1e8c19a852104e6)) (q (w 0x197418380f71c0e 0x6640428043000a 0x1ac0108195033e 0x31b2001c0010006) (w 0xbc3ed87cf092e 0x27b403887d28043 0x13d459b809b0ee2 0xa2410a87dd12c6)))))) (q (q (q (q (q (w 0x1f3c69880cf0506 0xdc01081e90832 0x343e880110002 0x70411d40378006) (w 0x10643e78d31065a 0x4640f48155022a 0x8418280050f42 0x66c0d187c10f0a)) (q (w 0xdc0ca80050f42 0x400680030fa2 0xe43d940038022 0x860a0888c8023) (w 0x28745fc40379652 0x18fc0ca81b30c26 0xba4273865f115e 0x8401b887309fe))) (q (q (w 0x17c0ca86b6806f 0x21d417484e7115e 0x8401b88ab11fe 0x1fdc16d8c7c806f) (w 0x14334805f10e6 0x8400180370cba 0xbc02d800d0002 0xde00680010042)) (q (w 0x66c63e805b10cd 0x12dc32f805f0fd6 0xbc00180371102 0xde00680010042) (w 0x16842b1852704e9 0xe625d8465185e 0x149c1b8802b1ae5 0xe413a802b81fe)))) (q (q (q (w 0x22143f684fb0396 0xc08286151abe 0x221c42580370c52 0x10b400680010aea) (w 0x2a1c0fa832e8073 0x19542fc825d157e 0xf8202dc307126a 0x170c4658d670c26)) (q (w 0x280438c85bd0b82 0x12fc02d84f51a1a 0x168c0cd804f099e 0x182c44287ed0f26) (w 0x26c183805f050e 0x10b401c888f0cba 0x212c00188690aea 0x40068037110e))) (q (q (w 0x6201cc00103d2 0x332027c121024e 0x12e0aa804b00ca 0x4ec0e580550131) (w 0x159c0d2886b03c6 0x25c2f683bb00ae 0x1fa423c8ba50336 0xf5c19087351192)) (q (w 0x13fc30a87791196 0x1dec383877f0e3e 0x16fc69d87810d26 0x13a02acb2910da) (w 0x1e2025c1210096 0x175c43586310582 0x2340ad856d0976 0x12c3f480550336))))) (q (q (q (q (w 0x1c7c663878f02aa 0x34ec3bc877f1196 0x16fc30a84ff1652 0xdc01c80030002) (w 0x17a02ac00103d2 0x15e43a87e90cba 0x131c44c81cb0055 0x12ec37082910526)) (q (w 0x1844cc83a1151e 0x12c02780770346 0xc00681a901ee 0xae00080370c52) (w 0x33ac32e805b0c15 0x2cdc1bf85750056 0xc02a800d00ae 0xe428084f50002))) (q (q (w 0xac21680568057 0xe400180010a02 0x12c03b402b80aa 0xa1a025c05f0cba) (w 0x1fe43c3805b8cba 0x31940cd81a30096 0xe402a802b001a 0x242025c0010006)) (q (w 0x1bb41c481a50da6 0x28fc6c98a5f0776 0x66c065886b0a7a 0x21d443680570136) (w 0xac46484590096 0xc01b803900aa 0x16c43a402b8002 0x4015842d143a)))) (q (q (q (w 0x40f480550006 0x1e8c32e821c8057 0x40218039800a 0x34008850109fe) (w 0x12e001802b09ea 0x1efc04d801d008d 0x23cc15c801d9652 0x4422c80010936)) (q (w 0x156025800d0056 0x11bc25d84411099 0x150c153834b08e6 0x7407a84fb008e) (w 0x1eba00ec37f0aea 0x400e8005800a 0xac01b80110006 0x7a402a804b001a))) (q (q (w 0x13ec442401d8002 0x443b88691126 0x3409884a1006e 0x2644433402b803a) (w 0x1fba025cb29008f 0x1cc32e821500be 0x4025858d09f6 0x4c425080370006)) (q (w 0x156015801d001a 0x36c08689531421 0x168c006858d0886 0xdc00e802b00aa) (w 0x85402b40558002 0xac025805510ce 0x7401b80030002 0x13d428080388057))))))) (q (q (q (q (q (q (w 0x2ca4221884d0086 0x4400284b70996 0xc000800d0056 0x1dda002c01d006e) (w 0x232c31782750036 0x257c38c850309f2 0x68c219896d0452 0x1fb4182807f0f26)) (q (w 0xe5c30a85bf02e6 0x314c447401b8996 0xdc00181190036 0x3400e887701b6) (w 0x21e200dc0050002 0x1fc0af8c63016e 0x331c3c8815503ee 0x13fc536877f0e3e))) (q (q (w 0x464044802b8c2a 0x12e03f879e8073 0x17c19a81550f0d 0x2cdc5b0804b0cba) (w 0xce402e404b8232 0x641bc836b0a4e 0x7dc093812108f6 0x1c644b6804a80ab)) (q (w 0xa0c26582151232 0xc00080390322 0x6c01b8005003a 0x232c6da8c768007) (w 0x1de421483891232 0x344070846d12aa 0x9dc27f80751a76 0x132c22186150b7e)))) (q (q (q (w 0x6c01280428037 0x4400e84b7005a 0xdc1cb8207001a 0x600280030002) (w 0xc406c40038556 0x1edc09587a319c2 0x35c3d985bf11ba 0x1d7438f89ff1652)) (q (w 0x181421687550ebe 0xe5c00183410f7e 0x12fc1a440058002 0xacc40581dc801b) (w 0x19c39686d3170e 0xe8400f86ed0dd2 0x4412384268023 0x340b8837f140a))) (q (q (w 0x1cc4373871f13fe 0x1d7445f88cb118e 0x18143ab87550ebe 0x1edc3d9842d0492) (w 0x116400182070682 0x40028023002e 0x79c1544005872e 0x133c44e839c8037)) (q (w 0x141c6fe401d884a 0x16941e985dc803f 0x1d744ff8757117e 0x226400b8884804b) (w 0x4b46c38018805b 0xde226848b046e 0xe6434802f10cd 0x10e434801710e9))))) (q (q (q (q (w 0x1eca025c0231105 0xc2202bc0030256 0x2f46f28647046a 0xda436087bd040a) (w 0x20c283848b089a 0x15c3d187a105b2 0x43d980170f7e 0x16e00280030f5e)) (q (w 0x16c3d885731909 0x15c3d185070332 0x1ecc00b87bf0f42 0x2ad202dc0010006) (w 0x42c666405d8b7e 0xba401b81970f62 0x81c2a1805d0f7a 0x5c3df87af0f6e))) (q (q (w 0x1ee43a040378f66 0x98c2d081e3142a 0x149c0368563007e 0xdc3da8bdd06d6) (w 0xb6404185070ae6 0x1efc02d80570f46 0x1ebc00087b3002e 0x28b200bc0050006)) (q (w 0x9434485350b7a 0x71415184cf0852 0x168c29b854f17da 0x22fc3db80050a86) (w 0x1d7c38f87571196 0x23a012c003006a 0x1e8c027808301fe 0xde03f87830d4e)))) (q (q (q (w 0x201fc02f0491 0x1543d1404f8ae6 0x6844be85d10f06 0x231c31487a109a6) (w 0x1ebc5ee875f0e3e 0x1efc01287b5000a 0x1d540b888dd1a26 0x13c02c8605007e)) (q (w 0x15600180170002 0x2f7401a8629006d 0x1efc01287b506ce 0x1d540b888dd1a26) (w 0x1643d88605007e 0x1ebc00b8001009e 0x152002c0050006 0xfc00287a1059a))) (q (q (w 0xe0018001002e 0x6c400a4005823e 0x5e0248002802b 0x96040849905b9) (w 0x17b42de8ce90979 0xf3c620813d09ea 0x1d5439888c706fe 0x2aa01ac0010c0a)) (q (w 0x293c3e64037819a 0x1e3c2f48155006e 0x1fa428081cf08f2 0x1d544638117006a) (w 0x4302875f0e3e 0x44400c8069060e 0x1f7201fc0030236 0x65413282c100c6)))))) (q (q (q (q (q (w 0x4404e85a9003a 0x34216817113de 0x2f9401f887506fe 0x1cc4373871f13fe) (w 0x1d7c3ae88bf1196 0x180c30287570eaa 0x10422c8131040e 0x42b980010006)) (q (w 0x21cc1838034801b 0x10400682531156 0xe542cd400d8002 0x351425d818f0a7e) (w 0x46c088801906d2 0x5c0ca8081002a 0x1d7c38f80030932 0x400680410c0a))) (q (q (w 0x442b580248023 0x3c2006c003001a 0x55401b401189ce 0xec6568032803b) (w 0x24a012c52706e2 0x168c5c38d530386 0x94016854317c2 0x67409a81df0976)) (q (w 0x45c3f6801d0f26 0x1c4438131040e 0x444034811b0ea2 0x232c45f8043085a) (w 0x1c7c3aa87310eae 0x18143ae89ff0ebe 0x400685730006 0x13d406240078c52)))) (q (q (q (w 0x89c293837115fa 0x16841088c29001e 0x9942698793005a 0x1c3e88c9304fe) (w 0x1a408d87510c06 0x10c216888f0222 0x1d7c38f87571196 0xc302875d13fe)) (q (w 0x1e000800d0ae6 0x2e6448b819502d9 0x40218007111a 0xec2003c00d111e) (w 0x63a007c3950aae 0x5c0da800f0bfe 0x126400a83691a8a 0x4443a88069000e))) (q (q (w 0xc006888f0236 0x3608b8002800f 0x4007c4ff0561 0x33ac6b1401d800e) (w 0x18143aa88dd022e 0x191400088690aee 0x9600e8003000e 0x45c3e88ceb0d81)) (q (w 0xc0128081002a 0x5600e80070c8a 0x1ec00882ad0fa1 0x1fb46758d0d0f26) (w 0x18143af871f001a 0x1c32288690aee 0x400a801d111a 0x27fc08040118006))))) (q (q (q (q (w 0x1c5c38e871f117e 0x351425d853b0e32 0x33ac3c984330796 0x65408b81b50fda) (w 0x12640298017110a 0x191400e88870022 0xb7a003c003000e 0x4600080070046)) (q (w 0x1c15885111885 0x400189750022 0x7943548b248023 0x7c06c861b008a) (w 0x326453681db0f72 0x1fb467580310b7e 0x237438f89ff001a 0x1d543af875d0e62))) (q (q (w 0xc09882070c0a 0x444438023111e 0x42b98001000e 0xe1528001800a) (w 0x1b42002c2810781 0x400240078002 0x404f87b2800b 0x134c11780a8801b)) (q (w 0x82008c0010832 0x414d4015805e 0x76000829e802f 0x3ba00fc0010541) (w 0x408140258002 0xc6000827c805b 0x1f12019c00101b9 0x43e340358002)))) (q (q (q (w 0xee00087ca806f 0x205201fc0010fe5 0x440b40418002 0x116000881c8087) (w 0x20ca024c0010ec9 0x441c404f8002 0x156000883c80a7 0xa72028c00100a1)) (q (w 0x40d340578002 0x176000807c80b7 0x38a02fc0010309 0x41f140618002) (w 0x196000822e80c7 0x27a033c00101d5 0x40c040698002 0x1b6000817a80d7))) (q (q (w 0x902038c0010401 0x404a40738002 0x1d665383b68003 0x246439885991811) (w 0x12c203bc7570eaa 0x143426284450296 0x12c43f40798c36 0x222c011888e8097)) (q (w 0x154024801880f7 0x94016801880fb 0xb4035801c804b 0x13c01b8018803b) (w 0xde01b8274809f 0x1b6137806d1859 0x1f203fc06b003d 0x1f6018812d00e6)))))))) (q (q (q (q (w 0x1fa040c0690f62 0x2992016c019005a 0x4b40208049009e 0x13e01980690062) (w 0xb2203fc07d1102 0x103a035c12d00d6 0x4b40358011192e 0x1f4087800310f2)) (q (w 0xb2008c08100fe 0x1524510402d80aa 0x15629c88d10e32 0x1e8c021816f00bd) (w 0xc034812b00d6 0x1ac033801e80ff 0x1fda032c065025a 0x1c7c20787ef1b6a))) (q (q (w 0xc3ab875f1196 0x1940998c7b0103 0x1164027807f08b2 0x1c9a008c0110256) (w 0xc9a03fc3570b4a 0xc44388851096 0x130415e86ec8107 0xfd421184290eaa)) (q (w 0x16fc01e8605055a 0x49c2b987ed0a86 0x20c4468033005a 0x212c03187d1033e) (w 0xc0068885110e 0x33340138080807b 0x86426580830fa2 0xf443b88850c8a)))) (w 0x9e0018011001a 0xccc3f68ce10f25 0x1c46318033006e 0x6f))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15301640216),(1,229),(2,14295531667),(3,14295531677),(4,572024229664112710),(5,139649050722388),(6,14362001432),(7,8523817047),(8,14429446265),(9,4686036011203080937501),(10,136903559970901),(11,12617924772),(12,9798992004),(13,12752142511),(14,14295646341),(15,12617810068),(16,136903559970902),(17,17114497145),(18,14295408774),(19,1135043454063026262),(21,4706043975378159824892458347167769),(22,14295728262),(23,8322211925),(24,179),(25,2072765),(26,1540260),(27,12987647356255530377302),(28,963886881912619080),(29,1343636),(30,963887426769461334),(31,136352059408504),(32,2072724),(33,2072740),(34,1556615),(35,7822320277005701668936),(36,12617924741),(37,136353669955668),(38,9372081033454311620732),(39,16980304084),(40,2089095),(41,1425556),(42,2535603289564073866356335174746132),(43,1409190),(44,66527433515093),(45,801722105921839196),(46,129665190062760595307544661),(47,16912449560),(48,138552827412601),(49,1745053),(50,1761437),(51,10537312390),(52,153),(53,1761445),(54,11611193480),(55,1135044009791553608),(56,2072749),(57,189),(58,8560262142083443769479),(59,933444572611791801744791674905),(60,15385156564659925671965),(61,1117010369560166486),(62,1761493),(63,15385052987366524493901),(68,136902687572052),(96,10000318596),(97,1144052858045317213),(118,14094924830806664159279),(126,564565947841393350521289089048),(137,572024229060010057),(140,16712016073),(153,138552693456989),(159,38388006936219995295359042),(161,4612235501566418984985),(172,139100771573907),(235,16711868617),(243,1433767),(244,16711852233),(245,1368199),(253,572025879132766285),(254,1026937271394009175),(268,138552828133500),(277,105016045371527),(293,1144024266984579100),(323,17181155473),(363,1135023664531218456),(364,1761412),(399,4259929638372809800673721810122877106903269420),(445,227057674985559),(471,314474552821514204758183313474),(477,15053020595190753755202),(481,63473212974262819592171896764212158494),(491,14021110831815758430285),(566,572025878461775952),(603,136903425425432),(704,37783396443447943907213332),(718,126035202730826948493983789),(731,186922815889428),(824,1143983580826493013),(857,1842030525603495980),(868,139104932782293),(870,193519751372832),(877,1540300898193563679),(903,1585335793210335257),(911,3514721),(919,572025878931554364),(920,3383655),(964,855787295776956561),(1028,382849953355243545),(1079,1720444882952626235),(1097,68726255427657),(1119,3416421),(1123,3383639),(1125,3416445),(1129,4612235513113573171232),(1134,3383679),(1145,977347095474798616),(1182,262470492037476332793191841836),(1201,3514709),(1206,193520220708881),(1224,69827377684565),(1278,1116971880478416921),(1291,16980582632),(1336,4095582550115855319084),(1363,1585335794620080160),(1370,4686036011203483730014),(1376,4686036011203080994878),(1400,2535568626940742411793932958859284),(1401,16980091054),(1403,4686022493257373302864),(1407,9298185943824139460677),(1428,8523538505),(1429,1585317102317994015),(1432,136353871233054),(1452,1121515609998917656),(1460,1711437685778587708),(1476,109959686258755),(1487,138553766912067),(1511,4686035995257209094175),(1526,208915598770267),(1529,1711471770639106140),(1557,4612235516961863475225),(1559,4686036004056255397968),(1577,17114800360),(1585,1564844),(1601,4058752121160251867168),(1611,23690420325),(1638,25233924197),(1653,139652339318879),(1660,4686036004055584251936),(1661,4686036001857030815817),(1683,11946786982),(1689,13909417055807135875151),(1750,195724143591525),(1754,1711437685778587740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722615 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x5644b687890f25 0x17408384cd19d6 0x1d7c38f80370fa2 0x1c40248c63199a) (w 0x21dc01380330082 0x344428031007a 0xc03486450022 0xb3c16386b2801b)) (q (w 0x2374163831e8023 0x1543ec80790e62 0x1c6438b8bcf0b5e 0x132c67c80c900ce) (w 0x21fc00f88d3154e 0x1ac0cd850700e6 0x216c598812d00fa 0x185403487bb1136))) (q (q (w 0x222c00188a7112a 0x1f40274027801a 0x3600680271116 0x2d643db813f0f69) (w 0xebc43940278006 0xc421886b10da 0x9c07e84b68067 0x9e001806900be)) (q (w 0x220457f88090fb5 0x237407640378006 0x1c5c64180110e62 0x1f4c387819f0286) (w 0x7ec27c85910776 0x11b4617811319f6 0xc30a842d0b7e 0x10b45c48027006e)))) (q (q (q (w 0x1f409980330aea 0x4600681d700ca 0x3400886c9009d 0x21dc0f488688023) (w 0x22144258021027e 0x1a013c003110e 0x1d0c3e888bf1b5a 0x10b467d85dd09a6)) (q (w 0x168c09f8877004e 0x2214443856d0b7e 0x34008884b0042 0x2bcc01640078006) (w 0x229a006c1e703d6 0x1b6c2ce401180c2 0x21bc1eb893d0786 0x9342c98b6917da))) (q (q (w 0x232c46388dd0e3e 0x1d7c6998ac1156a 0x33342bc87570eaa 0x185431484ff173e) (w 0x2252010c0030b46 0x21aa013c00303fa 0xce00181e91652 0x349a012c0450049)) (q (w 0x36018800d00e2 0x4600384750022 0x2ca4006804d00dd 0x1c23a86450022) (w 0x4c03187a0801b 0x1a43dd80010af2 0x4c3e940118006 0xc44a857300c6))))) (q (q (q (q (w 0x18c61587d88027 0x4400985a30042 0x3430a800709fe 0x46403a802c8023) (w 0x1ebc1608379083e 0x15b40048af711e6 0x42d18b290e5e 0x180c30a845909fe)) (q (w 0x7a412540098006 0xcc2d18c2b00c6 0x2430a84ff0c8a 0x1c006801100d2) (w 0xe408c8a168013 0x864007887f1652 0x240038475005e 0x36d41bd8766801b))) (q (q (w 0x18a4034800105ae 0xa1c4fe40018006 0x30ac43f87d919f2 0x198401385a30042) (w 0x185431484ff0c8a 0x1c004800d0002 0xc4c88878801f 0x1f3c08c802a8023)) (q (w 0x30ac5948991008e 0x13fc30a80110b46 0x240068001001e 0x15e402c4001800e) (w 0x1b401482d8800f 0x1cc016400980ae 0xc4189801a801b 0x1b3403f8718801f)))) (q (q (q (w 0x8ac00c40118992 0x160188005002e 0x7043b88bf30069 0x3242db8af112c6) (w 0x110c018856d00b6 0x1401240138b46 0x16005801d0076 0x2e00080311106)) (q (w 0x401880050095 0x33345388076800b 0x1f7459582cf058e 0x4464b858103c6) (w 0x30c064800900ce 0x10c00f819b1156 0x4b403580730ff2 0x15e4003807b0256))) (q (q (w 0x1422c889910c6 0x403487bf1152 0x14400640058006 0x1e00080050096) (w 0x8c0288073007d 0x16002800708b2 0x4a003c0010112 0x223c00380150ce2)) (q (w 0x75c08c8c531132 0x1e0018001000a 0x224c00a804f1155 0x226443a800b08b2) (w 0xc0008007000a 0x12406080528003 0xc4007805100e6 0x2)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h48 h51 h56 h58 h59 h64 h75 h81 h91 h96 h115 h120 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1039 u92 92),(R u37 Z1970 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z187,Z4122,Z187,Z187⟩,(R u121 Z1271 121),(R u75 Z2200 75),Z3359⟩,⟨Z504,(R u96 Z1583 96),(R u48 Z2389 48),Z3715⟩,⟨(R Z746 u11 11),Z1774,Z2687,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4026 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1081 21),(R u48 Z2016 48),(R u121 Z3137 121)⟩,⟨⟨Z333,Z4159,Z333,Z333⟩,(R (R Z1340 u92 92) u122 122),(R Z2271 u112 112),Z3495⟩,⟨(R u91 (R u75 Z550 75) 91),(R u96 Z1641 96),Z2428,Z3763⟩,⟨(R u48 Z792 48),(R Z1843 u44 44),Z2753,Z3918⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),Z2064,(R Z3209 u122 122)⟩,⟨(R u75 (R u65 Z434 65) 75),Z1500,(R u48 Z2333 48),Z3566⟩,⟨(R u75 Z598 75),(R u37 (R u1 Z1678 1) 37),Z2488,Z3826⟩,⟨Z883,(R u101 Z1891 101),(R u56 (R u51 Z2812 51) 56),Z3940⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,Z1180,(R Z2142 u58 58),(R (R Z3311 u112 112) u120 120)⟩,⟨Z479,(R u96 Z1538 96),Z2365,Z3653⟩,⟨Z671,Z1749,(R Z2592 u122 122),Z3864⟩,⟨(R Z934 u81 81),(R u37 Z1915 37),(R (R u56 Z2883 56) u64 64),(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1052 21),(R u101 Z1985 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z284,Z4128,Z284,Z284⟩,Z1288,(R Z2217 u123 123),Z3412⟩,⟨Z508,(R u96 Z1587 96),Z2394,Z3721⟩,⟨(R u75 Z755 75),(R u51 Z1785 51),(R (R Z2694 u115 115) u120 120),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4032 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u56 (R u48 Z2025 48) 56),Z3158⟩,⟨⟨(R Z349 u69 69),Z4166,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u37 Z2278 37),Z3506⟩,⟨(R u75 Z556 75),(R u96 Z1648 96),(R Z2432 u112 112),Z3778⟩,⟨(R u96 Z806 96),Z1859,(R u56 Z2767 56),Z3923⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4082,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1142 21),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64)⟩,⟨Z459,Z1517,(R u48 Z2340 48),Z3598⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),Z2553,Z3830⟩,⟨(R Z906 u20 20),(R u101 Z1896 101),(R u51 Z2823 51),Z3947⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,(R (R Z1203 u20 20) u32 32),Z2161,Z3322⟩,⟨Z489,(R u96 Z1542 96),Z2375,Z3661⟩,⟨Z697,Z1753,(R (R u51 Z2618 51) u59 59),Z3874⟩,⟨Z968,(R u101 Z1935 101),(R u57 Z2924 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z288,Z4142,Z288,Z288⟩,(R u28 Z1300 28),Z2257,Z3436⟩,⟨(R u91 (R u75 Z541 75) 91),(R u91 Z1596 91),Z2401,Z3746⟩,⟨(R u75 Z767 75),(R Z1814 u115 115),(R u37 (R u21 Z2710 21) 37),Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u56 Z2030 56),(R (R Z3180 u58 58) u64 64)⟩,⟨Z391,(R u21 Z1449 21),Z2299,Z3524⟩,⟨Z565,(R u96 (R Z1655 u92 92) 96),(R u48 Z2444 48),Z3784⟩,⟨(R u96 Z815 96),Z1866,Z2778,Z3929⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4088,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1157 85),(R u121 Z2100 121),(R Z3259 u123 123)⟩,⟨Z469,(R Z1521 u32 32),(R u48 Z2344 48),Z3613⟩,⟨Z647,Z1726,(R Z2565 u58 58),Z3835⟩,⟨Z923,Z1905,(R (R Z2855 u115 115) u120 120),Z3951⟩⟩,⟨⟨⟨Z179,Z4111,Z179,Z179⟩,Z1220,(R Z2168 u122 122),Z3331⟩,⟨Z496,Z1546,(R Z2379 u112 112),Z3668⟩,⟨Z717,Z1758,(R u51 Z2650 51),Z3878⟩,⟨Z1018,(R u101 Z1940 101),(R u57 Z2928 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4021 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1076,(R u101 Z1999 101),(R u57 Z3112 57)⟩,⟨⟨(R Z298 u69 69),Z4147,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1331,Z2264,Z3458⟩,⟨(R u75 Z545 75),(R u96 Z1634 96),Z2424,Z3759⟩,⟨(R u48 Z781 48),Z1821,(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R (R Z2058 u112 112) u120 120),Z3200⟩,⟨Z403,(R u85 Z1481 85),Z2325,Z3547⟩,⟨(R u28 Z582 28),Z1659,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),Z1870,(R Z2802 u120 120),Z3935⟩⟩,⟨⟨⟨Z148,Z4094,Z148,Z148⟩,(R u85 Z1167 85),Z2117,Z3291⟩,⟨Z474,Z1532,Z2349,Z3641⟩,⟨Z656,Z1732,Z2586,Z3860⟩,⟨Z928,(R u37 Z1910 37),(R u56 Z2872 56),Z3958⟩⟩,⟨⟨⟨Z183,Z4116,Z183,Z183⟩,Z1235,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3339⟩,⟨Z500,Z1573,(R u48 Z2385 48),Z3708⟩,⟨Z721,Z1765,(R u56 Z2658 56),Z3882⟩,⟨Z1028,(R u37 Z1959 37),(R u121 Z2941 121),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3993,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1040 u92 92),(R u37 Z1972 37),Z3052⟩,⟨⟨Z188,Z4123,Z188,Z188⟩,(R u121 (R u91 Z1274 91) 121),(R u75 Z2203 75),Z3372⟩,⟨Z505,(R u96 (R u91 Z1584 91) 96),(R u48 Z2390 48),Z3716⟩,⟨(R Z747 u11 11),(R u51 Z1775 51),Z2688,Z3895⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4028 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1082 21),(R u56 (R u48 Z2019 48) 56),(R u121 Z3138 121)⟩,⟨⟨Z334,Z4160,Z334,Z334⟩,(R u91 (R u75 Z1379 75) 91),(R Z2274 u112 112),Z3496⟩,⟨(R u75 Z551 75),(R u96 Z1642 96),(R Z2429 u112 112),Z3764⟩,⟨(R u48 Z795 48),(R Z1844 u44 44),(R u56 Z2764 56),Z3919⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R Z3210 u122 122)⟩,⟨(R u65 Z437 65),Z1506,Z2335,Z3569⟩,⟨(R u75 Z600 75),(R u101 (R u65 Z1692 65) 101),(R u57 (R u51 Z2490 51) 57),Z3827⟩,⟨Z901,(R u101 Z1892 101),(R u56 (R u51 Z2813 51) 56),Z3941⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4101,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1182,(R (R Z2143 u44 44) u58 58),Z3317⟩,⟨Z481,(R u96 Z1539 96),Z2372,Z3654⟩,⟨Z683,Z1750,(R Z2593 u122 122),Z3866⟩,⟨Z936,(R u101 Z1932 101),(R (R u56 Z2884 56) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1053 21),(R u101 Z1986 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z285,Z4130,Z285,Z285⟩,(R u28 Z1289 28),Z2251,Z3432⟩,⟨Z509,(R u96 Z1588 96),Z2395,Z3722⟩,⟨(R u75 Z757 75),Z1787,(R (R Z2695 u115 115) u120 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4033 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u48 Z2026 48),Z3167⟩,⟨⟨(R Z352 u69 69),Z4167,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1410 28),(R u37 Z2281 37),Z3517⟩,⟨(R u91 (R u75 Z557 75) 91),(R u96 Z1652 96),(R Z2433 u112 112),Z3780⟩,⟨(R u96 Z809 96),Z1861,(R u56 Z2768 56),Z3926⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4083,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1143 21),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64)⟩,⟨Z462,Z1518,(R u48 Z2341 48),Z3609⟩,⟨Z622,Z1712,Z2560,Z3831⟩,⟨Z920,(R u101 Z1898 101),(R u51 Z2824 51),Z3948⟩⟩,⟨⟨⟨Z176,Z4106,Z176,Z176⟩,(R u96 Z1213 96),(R Z2164 u122 122),Z3325⟩,⟨Z491,Z1543,(R Z2376 u112 112),Z3663⟩,⟨Z706,Z1754,Z2647,Z3875⟩,⟨(R u91 Z970 91),(R u101 Z1936 101),(R u57 Z2925 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3105⟩,⟨⟨Z290,Z4143,Z290,Z290⟩,(R u28 Z1302 28),Z2258,Z3439⟩,⟨(R u75 Z542 75),(R u91 Z1597 91),Z2408,Z3752⟩,⟨Z774,(R Z1815 u115 115),(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u56 (R u48 Z2031 48) 56),(R (R Z3181 u58 58) u64 64)⟩,⟨Z400,(R u21 Z1456 21),(R u101 Z2304 101),Z3525⟩,⟨Z576,(R u96 Z1656 96),(R u48 Z2450 48),Z3786⟩,⟨(R u96 Z817 96),Z1867,Z2796,Z3930⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4091,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R Z3260 u123 123)⟩,⟨Z471,(R u96 Z1527 96),(R u48 Z2345 48),Z3620⟩,⟨Z648,Z1727,(R Z2567 u58 58),Z3854⟩,⟨Z924,(R u37 Z1906 37),(R u56 Z2860 56),Z3953⟩⟩,⟨⟨⟨Z180,Z4112,Z180,Z180⟩,(R u96 Z1222 96),(R Z2169 u122 122),Z3333⟩,⟨Z497,Z1551,(R Z2381 u112 112),Z3670⟩,⟨Z718,Z1760,(R u56 (R u51 Z2652 51) 56),Z3879⟩,⟨Z1019,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3976⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4022 u20 20),Z35,Z35⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R u57 Z3117 57)⟩,⟨⟨Z309,Z4156,Z309,Z309⟩,(R (R Z1336 u92 92) u122 122),Z2265,Z3467⟩,⟨(R u91 (R u75 Z546 75) 91),(R u96 Z1635 96),Z2425,Z3760⟩,⟨(R u48 Z784 48),Z1830,(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩,⟨⟨⟨Z87,Z4045,Z87,Z87⟩,(R u85 Z1112 85),(R (R Z2061 u112 112) u120 120),(R Z3205 u122 122)⟩,⟨Z404,(R u85 Z1482 85),Z2329,Z3551⟩,⟨(R (R Z587 u11 11) u44 44),(R u37 (R u1 Z1666 1) 37),(R (R u48 Z2459 48) u64 64),Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120),Z3937⟩⟩,⟨⟨⟨Z150,Z4097,Z150,Z150⟩,(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),(R u96 Z3294 96)⟩,⟨Z475,Z1533,Z2354,Z3644⟩,⟨Z660,Z1734,(R Z2588 u122 122),Z3861⟩,⟨Z929,(R u37 Z1911 37),(R u56 Z2875 56),Z3959⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,(R u57 Z1245 57),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3341⟩,⟨Z501,(R (R Z1574 u27 27) u32 32),(R u48 Z2386 48),Z3710⟩,⟨Z722,Z1770,(R u56 Z2659 56),Z3883⟩,⟨Z1031,(R u37 Z1960 37),(R u121 Z2942 121),(R Z3981 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3995,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1041 u92 92),(R u37 Z1974 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z247,Z4125,Z247,Z247⟩,(R u121 (R u91 Z1277 91) 121),(R u75 Z2205 75),Z3380⟩,⟨Z506,(R u96 (R u91 Z1585 91) 96),(R u48 Z2391 48),Z3718⟩,⟨(R Z749 u11 11),(R u51 Z1782 51),Z2689,Z3896⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4029 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R u48 Z2022 48),(R u121 Z3143 121)⟩,⟨⟨Z335,Z4161,Z335,Z335⟩,(R u91 (R u75 Z1381 75) 91),(R Z2275 u112 112),Z3501⟩,⟨(R u91 (R u75 Z554 75) 91),(R u96 Z1646 96),(R Z2430 u112 112),Z3775⟩,⟨(R Z798 u32 32),Z1846,(R u56 Z2765 56),Z3920⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u57 Z2070 57),Z3211⟩,⟨(R u65 Z441 65),Z1507,Z2336,Z3570⟩,⟨Z604,(R u101 (R u65 Z1698 65) 101),(R (R Z2537 u81 81) u115 115),Z3828⟩,⟨Z903,(R u101 Z1894 101),(R u56 Z2814 56),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z173,Z4102,Z173,Z173⟩,(R u56 Z1192 56),Z2154,Z3318⟩,⟨Z486,(R u96 Z1540 96),Z2373,Z3656⟩,⟨Z692,Z1751,(R (R u51 Z2615 51) u59 59),Z3868⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1933 101),(R (R u56 Z2885 56) u64 64),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z286,Z4131,Z286,Z286⟩,Z1296,Z2252,Z3433⟩,⟨Z511,(R u96 Z1589 96),Z2398,Z3724⟩,⟨(R u75 Z761 75),Z1796,(R (R Z2696 u115 115) u120 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),(R u56 (R u48 Z2028 48) 56),Z3178⟩,⟨Z353,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R u37 Z2287 37),Z3519⟩,⟨(R u91 (R u75 Z558 75) 91),(R u96 (R Z1653 u92 92) 96),(R u48 Z2437 48),Z3782⟩,⟨(R u96 Z811 96),Z1864,Z2770,Z3927⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u121 Z2093 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z463,Z1519,(R u48 Z2342 48),Z3610⟩,⟨(R Z644 u5 5),Z1723,(R Z2562 u58 58),Z3832⟩,⟨Z921,(R u101 Z1901 101),Z2852,Z3949⟩⟩,⟨⟨⟨Z177,Z4108,Z177,Z177⟩,(R u96 Z1216 96),(R Z2166 u122 122),Z3327⟩,⟨Z492,Z1544,(R Z2377 u112 112),Z3665⟩,⟨Z710,Z1755,(R u56 (R u51 Z2648 51) 56),Z3876⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z1937 101),(R u57 Z2926 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4017 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),(R u101 Z1997 101),(R u57 Z3106 57)⟩,⟨⟨(R Z294 u69 69),Z4145,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1305,Z2259,Z3449⟩,⟨(R u75 Z543 75),(R u91 Z1598 91),Z2420,Z3756⟩,⟨Z777,(R Z1817 u115 115),(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),Z2044,(R Z3183 u58 58)⟩,⟨Z401,(R u21 Z1461 21),(R u101 Z2311 101),Z3545⟩,⟨(R u28 Z577 28),(R u96 (R Z1657 u92 92) 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3787⟩,⟨(R u96 Z820 96),Z1868,Z2797,Z3932⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R Z3262 u123 123)⟩,⟨Z472,(R u96 Z1529 96),Z2346,Z3632⟩,⟨Z650,Z1728,Z2580,Z3858⟩,⟨Z925,(R u37 Z1907 37),(R u56 Z2862 56),Z3955⟩⟩,⟨⟨⟨Z181,Z4113,Z181,Z181⟩,(R u96 Z1225 96),Z2170,Z3335⟩,⟨Z498,Z1553,Z2382,Z3680⟩,⟨Z719,Z1761,(R u56 (R u51 Z2653 51) 56),Z3880⟩,⟨Z1022,Z1957,(R u121 Z2939 121),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4023 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),Z2009,(R u57 Z3118 57)⟩,⟨⟨(R Z323 u5 5),Z4157,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1337 u92 92) u122 122),Z2269,Z3475⟩,⟨(R u75 Z547 75),(R u96 Z1636 96),Z2426,Z3761⟩,⟨(R u48 Z786 48),(R Z1839 u44 44),(R u101 (R u85 Z2745 85) 101),Z3916⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,Z1128,(R (R Z2062 u112 112) u120 120),(R Z3206 u122 122)⟩,⟨Z405,(R u85 Z1493 85),(R u48 Z2330 48),Z3563⟩,⟨(R u75 Z592 75),(R u37 (R u1 Z1672 1) 37),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z2806,Z3938⟩⟩,⟨⟨⟨Z152,Z4098,Z152,Z152⟩,(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),(R u96 Z3297 96)⟩,⟨Z477,Z1536,Z2361,Z3645⟩,⟨(R Z666 u69 69),Z1735,(R Z2589 u122 122),Z3862⟩,⟨(R Z930 u81 81),(R u37 Z1912 37),(R (R u56 Z2880 56) u64 64),Z3960⟩⟩,⟨⟨⟨Z185,Z4119,Z185,Z185⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3351⟩,⟨Z502,(R u96 (R u91 Z1580 91) 96),(R u48 Z2387 48),Z3712⟩,⟨Z723,(R u51 Z1771 51),Z2661,Z3884⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),(R u121 Z2943 121),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3997,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),Z1983,Z3095⟩,⟨⟨(R Z270 u5 5),Z4127,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R u75 Z2211 75),Z3388⟩,⟨Z507,(R u96 (R u91 Z1586 91) 96),(R u48 Z2392 48),Z3719⟩,⟨(R u75 Z751 75),(R u51 Z1784 51),Z2693,Z3897⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4031 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1086 21),(R u56 Z2023 56),(R u121 Z3144 121)⟩,⟨⟨Z336,Z4165,Z336,Z336⟩,(R u91 (R u75 Z1384 75) 91),Z2276,Z3505⟩,⟨(R u91 (R u75 Z555 75) 91),(R u96 Z1647 96),(R Z2431 u112 112),Z3776⟩,⟨Z805,Z1852,(R u56 Z2766 56),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4081,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u57 Z2074 57),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u75 (R u65 Z443 65) 75),Z1510,Z2339,Z3582⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1703 65) 101),Z2541,Z3829⟩,⟨(R Z904 u20 20),(R u101 Z1895 101),(R u56 Z2815 56),Z3944⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,(R u56 Z1198 56),Z2156,Z3321⟩,⟨Z488,(R u96 Z1541 96),Z2374,Z3658⟩,⟨Z694,Z1752,(R (R u51 Z2616 51) u59 59),Z3873⟩,⟨(R u91 Z967 91),(R u101 Z1934 101),(R u57 Z2923 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z287,Z4132,Z287,Z287⟩,(R u28 Z1299 28),Z2253,Z3434⟩,⟨(R u75 Z539 75),Z1595,Z2399,Z3735⟩,⟨(R u75 Z762 75),Z1800,Z2700,Z3906⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),(R u48 Z2029 48),(R (R Z3179 u58 58) u64 64)⟩,⟨Z370,Z1447,(R u37 Z2291 37),Z3521⟩,⟨(R u75 Z560 75),(R u96 (R Z1654 u92 92) 96),(R u48 Z2439 48),Z3783⟩,⟨Z814,Z1865,Z2771,Z3928⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1156 85),(R u121 Z2096 121),(R Z3258 u123 123)⟩,⟨Z466,Z1520,(R u48 Z2343 48),Z3611⟩,⟨Z645,Z1724,(R Z2563 u58 58),Z3833⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R (R Z2853 u115 115) u120 120),Z3950⟩⟩,⟨⟨⟨Z178,Z4109,Z178,Z178⟩,(R u96 Z1219 96),(R Z2167 u122 122),Z3328⟩,⟨Z495,Z1545,(R Z2378 u112 112),Z3666⟩,⟨Z715,Z1756,(R u51 Z2649 51),Z3877⟩,⟨Z1016,(R u101 Z1939 101),(R u57 Z2927 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4020 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1998 101),(R u57 Z3111 57)⟩,⟨⟨(R Z296 u69 69),Z4146,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1313 u58 58),Z2263,Z3452⟩,⟨(R u91 (R u75 Z544 75) 91),Z1599,Z2421,Z3758⟩,⟨Z778,Z1818,(R u37 (R u21 Z2720 21) 37),Z3912⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),Z2050,(R (R Z3184 u58 58) u64 64)⟩,⟨Z402,(R u85 Z1475 85),(R u101 Z2322 101),Z3546⟩,⟨(R u28 Z579 28),(R u96 (R Z1658 u92 92) 96),(R u48 (R Z2457 u44 44) 48),Z3789⟩,⟨(R Z825 u112 112),Z1869,Z2799,Z3934⟩⟩,⟨⟨⟨Z146,Z4093,Z146,Z146⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R Z3263 u123 123)⟩,⟨Z473,(R u96 Z1530 96),Z2348,Z3635⟩,⟨Z651,Z1729,Z2583,Z3859⟩,⟨Z927,(R u37 Z1908 37),(R u56 Z2871 56),Z3956⟩⟩,⟨⟨⟨Z182,Z4114,Z182,Z182⟩,(R Z1231 u120 120),(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨Z499,Z1569,(R u48 Z2383 48),Z3707⟩,⟨Z720,Z1763,(R u51 Z2655 51),Z3881⟩,⟨Z1027,Z1958,(R u121 Z2940 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4024 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),Z2011,(R u121 Z3132 121)⟩,⟨⟨Z331,Z4158,Z331,Z331⟩,(R (R Z1338 u92 92) u122 122),(R Z2270 u112 112),Z3491⟩,⟨(R u91 (R u75 Z548 75) 91),(R u96 Z1640 96),Z2427,Z3762⟩,⟨(R u48 Z790 48),(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,(R (R Z2063 u112 112) u120 120),(R Z3207 u122 122)⟩,⟨(R u1 Z411 1),Z1496,(R u48 Z2332 48),Z3564⟩,⟨(R u75 Z595 75),(R u37 (R u1 Z1677 1) 37),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3823⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u56 (R u51 Z2811 51) 56),Z3939⟩⟩,⟨⟨⟨Z156,Z4099,Z156,Z156⟩,(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),(R u96 Z3303 96)⟩,⟨Z478,(R u96 Z1537 96),Z2362,Z3652⟩,⟨(R Z670 u69 69),Z1737,(R Z2591 u122 122),Z3863⟩,⟨(R Z932 u81 81),(R u37 Z1913 37),(R (R u56 Z2881 56) u64 64),Z3961⟩⟩,⟨⟨⟨Z186,Z4121,Z186,Z186⟩,(R u121 Z1268 121),(R (R Z2196 u11 11) u59 59),Z3353⟩,⟨Z503,(R u96 Z1582 96),(R u48 Z2388 48),Z3713⟩,⟨Z724,(R u51 Z1773 51),(R u56 Z2664 56),Z3885⟩,⟨(R Z1037 u92 92),(R u37 Z1969 37),(R u121 Z2944 121),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
