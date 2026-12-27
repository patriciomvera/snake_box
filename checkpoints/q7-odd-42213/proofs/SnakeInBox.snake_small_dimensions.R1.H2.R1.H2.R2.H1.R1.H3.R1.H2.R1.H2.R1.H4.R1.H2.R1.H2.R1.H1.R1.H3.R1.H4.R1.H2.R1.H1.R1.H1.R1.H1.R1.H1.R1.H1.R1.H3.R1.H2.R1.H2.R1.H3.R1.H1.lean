import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2569962 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879702695) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 113810124955783) (lf 104466222637210) (lf 1080995317913796782) (lf 13087719478)) (node (lf 84122774184073) (lf 1794255) (lf 3416479) (lf 84122774184073)) (node (lf 88255274378863047984037892) (lf 119311441649815) (lf 3408201) (lf 88255274378863047984037892))) (node (node (lf 11074117765) (lf 3288670225) (lf 131407143297191) (lf 16912613392)) (node (lf 29138736029715) (lf 105015844192430) (lf 1007715) (lf 2031811)) (node (lf 12550660251) (lf 6375989319) (lf 3424537) (lf 12550660251)) (node (lf 88859811120685952352403462) (lf 1117012018962530456) (lf 3539285) (lf 88859811120685952352403462))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 909419) (lf 1597598)) (node (lf 30238247673875) (lf 5704884293) (lf 17249018073) (lf 15772418144)) (node (lf 7010483411371519295630) (lf 62128917192783) (lf 3457321) (lf 7010483411371519295630)) (node (lf 101716705222823) (lf 1826911) (lf 3514795) (lf 101716705222823))) (node (node (lf 92918464454789) (lf 855785096552431766) (lf 139104127393965) (lf 1335403)) (node (lf 100615582834823) (lf 118211393151111) (lf 141304224751857) (lf 2064619)) (node (lf 15100813465) (lf 5839167571) (lf 3408183) (lf 15100813465)) (node (lf 4094009381) (lf 53332690051153) (lf 3309933) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 1603340847750594628) (lf 3383707)) (node (lf 82209907429036952849072136) (lf 16980091067) (lf 1657386792662171728) (lf 131953610063926)) (node (lf 119307280507017) (lf 6241787981) (lf 3383707) (lf 119307280507017)) (node (lf 1368103) (lf 118761685827734) (lf 3539273) (lf 1368103))) (node (node (lf 1543577607) (lf 91882494582086001678942224) (lf 127558852591782) (lf 100065759117336)) (node (lf 46730922074117) (lf 175926021685296) (lf 811059) (lf 125358553464916)) (node (lf 14698373275) (lf 7449731087) (lf 3178785) (lf 14698373275)) (node (lf 127005875364007) (lf 1810525) (lf 3473751) (lf 127005875364007))) (node (node (lf 2751537159) (lf 29140480991253) (lf 1958123) (lf 15436333158)) (node (lf 47832447000599) (lf 55531042021381) (lf 141303956054201) (lf 126459138850916)) (node (lf 1318945) (lf 7584096337) (lf 3244331) (lf 1318945)) (node (lf 8560118005452542083208) (lf 6510338135) (lf 3391845) (lf 8560118005452542083208))) (node (node (lf 95117487743109) (lf 104465886920854) (lf 7584211047) (lf 2064419)) (node (lf 118209782145171) (lf 1035941177349128326) (lf 141304157634784) (lf 118209782145171)) (node (lf 319523) (lf 51132995510293) (lf 3522871) (lf 319523)) (node (lf 15906218149) (lf 1585320401457348640) (lf 3342703) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 8781505959783715618958) (lf 1062977070777794724) (lf 3506559)) (node (lf 7674638256168252850312) (lf 516155) (lf 132507192107241) (lf 14362894422)) (node (lf 119309428007049) (lf 15906513101) (lf 3457297) (lf 119309428007049)) (node (lf 56628540153895) (lf 136904298930391) (lf 3260747) (lf 56628540153895))) (node (node (lf 4764917767) (lf 97318390276241) (lf 136905372803303) (lf 125354526933016)) (node (lf 10268876947) (lf 1597507) (lf 2040037) (lf 16913170516)) (node (lf 990895282853200020) (lf 14027448463) (lf 3309861) (lf 990895282853200020)) (node (lf 8486322024707295297670) (lf 15101305051) (lf 3293533) (lf 8486322024707295297670))) (node (node (lf 1677860873) (lf 1387137825643986964) (lf 13429734148749316948012) (lf 11275624488)) (node (lf 10256777027746147745798) (lf 5839118407) (lf 1153060608667254972) (lf 15435915366)) (node (lf 1297089471455625232) (lf 132506252353743) (lf 3522863) (lf 1297089471455625232)) (node (lf 483373) (lf 123710025195735) (lf 3359079) (lf 483373))) (node (node (lf 11610988677) (lf 136901614297241) (lf 7584210991) (lf 116559507521576)) (node (lf 118209782145159) (lf 180324605132808) (lf 3187075) (lf 118209782145159)) (node (lf 1351717) (lf 1531274456545656852) (lf 3440961) (lf 1351717)) (node (lf 1433647) (lf 141302345474265) (lf 3457393) (lf 1433647)))) (node (node (node (lf 4630683653) (lf 3288719377) (lf 1612349146651181094) (lf 117657408552976)) (node (lf 5570224147) (lf 4228341815) (lf 9445818464107210014928) (lf 15436636262)) (node (lf 7969822186296669536392) (lf 1695823) (lf 3277079) (lf 7969822186296669536392)) (node (lf 56628540137479) (lf 136903762026649) (lf 3375445) (lf 56628540137479))) (node (node (lf 13355835527) (lf 3691421747) (lf 132506789388457) (lf 16644243480)) (node (lf 99516071190661) (lf 811075) (lf 2072789) (lf 16913186902)) (node (lf 122606352326811) (lf 8781650092566125265038) (lf 3309863) (lf 122606352326811)) (node (lf 1333091880732508196) (lf 16980386013) (lf 3408225) (lf 1333091880732508196))) (node (node (lf 84122371432583) (lf 1396149973036711974) (lf 139104396091597) (lf 14228414548)) (node (lf 118207768879251) (lf 6912794631) (lf 210014909087806) (lf 16107044971)) (node (lf 88521357598865) (lf 123709085556881) (lf 3473717) (lf 88521357598865)) (node (lf 1417261) (lf 123710025097375) (lf 3506535) (lf 1417261))) (node (node (lf 87420906365063) (lf 1531963) (lf 110620845065368920025317422) (lf 16912810024)) (node (lf 1261025489527685140) (lf 745551) (lf 3260675) (lf 1261025489527685140)) (node (lf 55528894308389) (lf 1540282755446358086) (lf 3547567) (lf 55528894308389)) (node (lf 4228243495) (lf 9445746397716005126304) (lf 3359091) (lf 4228243495))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 1876069) (lf 3219847)) (node (lf 927837191354310790) (lf 1548349) (lf 1080995317913600174) (lf 123157516910646)) (node (lf 101715094462613) (lf 1794243) (lf 3449251) (lf 101715094462613)) (node (lf 95119098552453) (lf 122060287959238) (lf 3424585) (lf 95119098552453))) (node (node (lf 13221601413) (lf 7583703081) (lf 130857454854342) (lf 10604445720)) (node (lf 46730922074131) (lf 4228358193) (lf 1007699) (lf 2064451)) (node (lf 14698143899) (lf 7449731143) (lf 3473689) (lf 14698143899)) (node (lf 100616656707719) (lf 1117015867454554264) (lf 3359063) (lf 100616656707719))) (node (node (lf 1122313) (lf 1482805) (lf 876643) (lf 14362591318)) (node (lf 47830433718291) (lf 6778691653) (lf 17249018041) (lf 131956428636256)) (node (lf 8191075032088930599054) (lf 6510223437) (lf 3506473) (lf 8191075032088930599054)) (node (lf 101716168335497) (lf 53332690034775) (lf 3539297) (lf 101716168335497))) (node (node (lf 92919001325701) (lf 104465954168998) (lf 8855504637150434525356) (lf 16107462768)) (node (lf 118207768879239) (lf 127007486173319) (lf 141304224751841) (lf 16644964464)) (node (lf 15100813457) (lf 6107603027) (lf 3424567) (lf 15100813457)) (node (lf 7315234853) (lf 53332690051105) (lf 3342701) (lf 7315234853)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 1603340847750594596) (lf 3408255)) (node (lf 6493974569610265067656) (lf 16980091053) (lf 1657386792662171696) (lf 16644489270)) (node (lf 119309428007063) (lf 6241755205) (lf 3178761) (lf 119309428007063)) (node (lf 30239724216359) (lf 122060220711062) (lf 3162443) (lf 30239724216359))) (node (node (lf 2617319431) (lf 97318524493969) (lf 130857387475110) (lf 13087473688)) (node (lf 46732801155093) (lf 175926021685280) (lf 679987) (lf 126458065109076)) (node (lf 12684845197) (lf 100949364644900102929432590) (lf 3244321) (lf 12684845197)) (node (lf 127005338427527) (lf 53332555817045) (lf 3490135) (lf 127005338427527))) (node (node (lf 22541666164741) (lf 33538661720085) (lf 1941613) (lf 16107421808)) (node (lf 47832446984211) (lf 117111747289221) (lf 1153058409375531192) (lf 131956697071716)) (node (lf 2214797329) (lf 6510223377) (lf 3309867) (lf 2214797329)) (node (lf 8560118009301034123400) (lf 6510338127) (lf 3457381) (lf 8560118009301034123400))) (node (node (lf 112709673787525) (lf 136901614297269) (lf 62129856897103) (lf 2064547)) (node (lf 100615985488007) (lf 4765294601) (lf 141304157569248) (lf 100615985488007)) (node (lf 811043) (lf 1531274456545771588) (lf 3350935) (lf 811043)) (node (lf 12684992653) (lf 1585320401457250336) (lf 3375473) (lf 12684992653)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 1892455) (lf 3539327)) (node (lf 7674638256168252833928) (lf 4228309039) (lf 141303419363561) (lf 15033983072)) (node (lf 6789122479188201341064) (lf 13758931085) (lf 3178773) (lf 6789122479188201341064)) (node (lf 56627600613383) (lf 123709622509721) (lf 3293515) (lf 56627600613383))) (node (node (lf 4765048839) (lf 132503030833321) (lf 132506789404841) (lf 126454038577176)) (node (lf 99516071190675) (lf 565315) (lf 2040021) (lf 125358687682646)) (node (lf 990895282853200012) (lf 14966972615) (lf 3326245) (lf 990895282853200012)) (node (lf 1384489) (lf 14832853205) (lf 3342685) (lf 1384489))) (node (node (lf 2751602697) (lf 1387141674136010772) (lf 13429720636300764741676) (lf 12080930868)) (node (lf 10256777044238822162438) (lf 6912860231) (lf 8255299679) (lf 131956831289446)) (node (lf 10805829785) (lf 123709085573265) (lf 3211569) (lf 10805829785)) (node (lf 10994736881380318609442) (lf 123710025195679) (lf 3408231) (lf 10994736881380318609442))) (node (node (lf 13758734477) (lf 136901614280857) (lf 7449927759) (lf 117659019165736)) (node (lf 6715326495144419672198) (lf 180325276237832) (lf 3195139) (lf 6715326495144419672198)) (node (lf 29140078370853) (lf 990910679573102740) (lf 3473729) (lf 29140078370853)) (node (lf 3288719399) (lf 141302345441489) (lf 3482023) (lf 3288719399)))) (node (node (node (lf 4630814725) (lf 7583703087) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 10134659219) (lf 4228309039) (lf 9445818464107210014896) (lf 1597547)) (node (lf 7969822190145161576584) (lf 5436465223) (lf 3326231) (lf 7969822190145161576584)) (node (lf 88858040197222780681601030) (lf 136904298930329) (lf 3391829) (lf 88858040197222780681601030))) (node (node (lf 11208417415) (lf 3959857203) (lf 136905372803241) (lf 16912678936)) (node (lf 14295408773) (lf 1614019) (lf 2072757) (lf 125359358771296)) (node (lf 122608365609119) (lf 1712209) (lf 3375401) (lf 122608365609119)) (node (lf 1333088032240467976) (lf 14832804045) (lf 3440993) (lf 1333088032240467976))) (node (node (lf 92918464454791) (lf 1396149973036711958) (lf 139104396091565) (lf 14362632278)) (node (lf 87421443301511) (lf 56630687948871) (lf 210014908956734) (lf 2031723)) (node (lf 123705863954585) (lf 132505178579089) (lf 3506485) (lf 123705863954585)) (node (lf 3288703013) (lf 122610245099679) (lf 3539303) (lf 3288703013))) (node (node (lf 96217938927759) (lf 4228358203) (lf 132507192058063) (lf 13087703092)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 3293443) (lf 1261021641035644936)) (node (lf 55528088969221) (lf 1540282755446358038) (lf 3211591) (lf 55528088969221)) (node (lf 7449468967) (lf 9445746397715736690848) (lf 3391859) (lf 7449468967))))) (node (node (node (node (lf 1106053) (lf 11879702671) (lf 59930162520101) (lf 3416479)) (node (lf 18143082831881) (lf 4094124085) (lf 1974385) (lf 125356540198966)) (node (lf 119307280507029) (lf 1053962173398220994) (lf 3514795) (lf 119307280507029)) (node (lf 125905692598437) (lf 999917878962077846) (lf 3457353) (lf 125905692598437))) (node (node (lf 11074183301) (lf 62125695639569) (lf 130857454854310) (lf 10939990040)) (node (lf 46732801122323) (lf 4228358177) (lf 1007667) (lf 2064579)) (node (lf 12550627475) (lf 5302181903) (lf 3490073) (lf 12550627475)) (node (lf 127005875314855) (lf 6376104027) (lf 3408215) (lf 127005875314855))) (node (node (lf 22541666164743) (lf 33538661834789) (lf 1007723) (lf 15033679968)) (node (lf 30238247673863) (lf 5704818693) (lf 16712016089) (lf 16644833376)) (node (lf 8191210140627843104918) (lf 7583965261) (lf 3522857) (lf 8191210140627843104918)) (node (lf 128105521160329) (lf 6510338139) (lf 3342691) (lf 128105521160329))) (node (node (lf 92919001391241) (lf 104465954168982) (lf 9298226494919463764140) (lf 2031651)) (node (lf 118209782161559) (lf 127008023044231) (lf 141304224686305) (lf 16913399920)) (node (lf 123705863905425) (lf 5704933395) (lf 3473719) (lf 123705863905425)) (node (lf 7315365933) (lf 53332689952801) (lf 3244399) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 12819226767) (lf 1603336999258325028) (lf 3441023)) (node (lf 7674566190327676371080) (lf 1564735) (lf 1657386792661942320) (lf 16912924726)) (node (lf 101715094446217) (lf 7315628109) (lf 3211529) (lf 101715094446217)) (node (lf 56628003282983) (lf 136903762043093) (lf 3195211) (lf 56628003282983))) (node (node (lf 4764803079) (lf 132503030849705) (lf 136904835916005) (lf 116558433779736)) (node (lf 46732801122309) (lf 175926021586976) (lf 1666398938913718322) (lf 131955623329876)) (node (lf 846764701211852940) (lf 14027448519) (lf 3178789) (lf 846764701211852940)) (node (lf 127005875298439) (lf 53332555767885) (lf 3539287) (lf 127005875298439))) (node (node (lf 1677795333) (lf 1387141674136125476) (lf 62129722662989) (lf 2031774)) (node (lf 47832446984199) (lf 954875284410613892) (lf 1007707) (lf 16644866148)) (node (lf 6509830169) (lf 7583965201) (lf 3326251) (lf 6509830169)) (node (lf 8560118009301034107016) (lf 6376087639) (lf 3506533) (lf 8560118009301034107016))) (node (node (lf 11611021453) (lf 101717107875993) (lf 62129856897071) (lf 11274838056)) (node (lf 118208171532423) (lf 5436399625) (lf 141303889133792) (lf 118208171532423)) (node (lf 1351843) (lf 1531274456545771540) (lf 3375425) (lf 1351843)) (node (lf 15906218125) (lf 1585320401323032608) (lf 3408241) (lf 15906218125)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 61029808136231) (lf 83572547584016)) (node (lf 1204243) (lf 516151) (lf 141303419363505) (lf 15301640259)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 3211543) (lf 7969714099905612644488)) (node (lf 30239724199943) (lf 136903762043033) (lf 3342667) (lf 30239724199943))) (node (node (lf 11208302727) (lf 132503030833297) (lf 136904835915945) (lf 15771828248)) (node (lf 10268876933) (lf 581699) (lf 2039989) (lf 15772336214)) (node (lf 990895282450497676) (lf 16040714439) (lf 3211559) (lf 990895282450497676)) (node (lf 22542605918217) (lf 16980353243) (lf 3318163) (lf 22542605918217))) (node (node (lf 2751668233) (lf 1499191) (lf 139104396091621) (lf 12215148598)) (node (lf 87421443301523) (lf 6912925767) (lf 7449862207) (lf 16644882534)) (node (lf 10805829777) (lf 132505178595473) (lf 3375413) (lf 10805829777)) (node (lf 1433773) (lf 123710025162959) (lf 3424615) (lf 1433773))) (node (node (lf 1171471) (lf 136901614182553) (lf 7449927727) (lf 125355600674856)) (node (lf 1253401) (lf 180325276221448) (lf 3227907) (lf 1253401)) (node (lf 55528357437477) (lf 1761367) (lf 3506497) (lf 55528357437477)) (node (lf 4228259887) (lf 8302034753247350751392) (lf 3506545) (lf 4228259887)))) (node (node (node (lf 10000343173) (lf 3288703017) (lf 1612349146650951718) (lf 131951059927056)) (node (lf 84672462880915) (lf 105015911309471) (lf 8892402629997261095088) (lf 16107724912)) (node (lf 7969822190145161560200) (lf 6376005711) (lf 3375385) (lf 7969822190145161560200)) (node (lf 88859811084653856798556166) (lf 1117015867454570708) (lf 3473749) (lf 88859811084653856798556166))) (node (node (lf 13355901063) (lf 3557187603) (lf 1117024664621449384) (lf 1335454)) (node (lf 7822230218758660702340) (lf 1630403) (lf 1876181) (lf 126458870415456)) (node (lf 87421577519247) (lf 6510223439) (lf 3408169) (lf 87421577519247)) (node (lf 1333091880732508168) (lf 16980353237) (lf 3473761) (lf 1333091880732508168))) (node (node (lf 92919001325703) (lf 1396146124410372118) (lf 139104127590605) (lf 15033720928)) (node (lf 100615985504407) (lf 98531217821735768159698950) (lf 210014103650366) (lf 2031851)) (node (lf 123705863954577) (lf 132506252353681) (lf 3522869) (lf 123705863954577)) (node (lf 4094042157) (lf 122609976598687) (lf 3178861) (lf 4094042157))) (node (node (lf 113810124972175) (lf 12819341499) (lf 132507192058031) (lf 16644472884)) (node (lf 1261025489527685128) (lf 1679555) (lf 3326211) (lf 1261025489527685128)) (node (lf 55528894341157) (lf 1540278906820018198) (lf 3342663) (lf 55528894341157)) (node (lf 7449600047) (lf 9445746396616225063072) (lf 3252619) (lf 7449600047))))) (node (node (node (node (lf 1597573) (lf 12819226791) (lf 59930162274341) (lf 3359103)) (node (lf 44533509398537) (lf 4094074925) (lf 62129856946257) (lf 126456051843126)) (node (lf 101715094462601) (lf 1679437) (lf 3547567) (lf 101715094462601)) (node (lf 8412526040113556504708) (lf 122060287959190) (lf 3490121) (lf 8412526040113556504708))) (node (node (lf 1105927) (lf 7583703057) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 29138736029701) (lf 4094042145) (lf 811091) (lf 123159530176596)) (node (lf 14698111123) (lf 7449862223) (lf 3522841) (lf 14698111123)) (node (lf 127004935774343) (lf 122060556427418) (lf 3424599) (lf 127004935774343))) (node (node (lf 1677795335) (lf 33538661834773) (lf 1941739) (lf 15302115428)) (node (lf 47830433718279) (lf 55531042086981) (lf 16712016057) (lf 16913268832)) (node (lf 8191210140627843072142) (lf 62128917192781) (lf 3195179) (lf 8191210140627843072142)) (node (lf 8560118009301034123428) (lf 53332690001999) (lf 3375461) (lf 8560118009301034123428))) (node (node (lf 9731940485) (lf 101167352037526) (lf 1957999) (lf 2031779)) (node (lf 118208171532435) (lf 963883583311200390) (lf 141303956250849) (lf 2064632)) (node (lf 303139) (lf 1744981) (lf 3506487) (lf 303139)) (node (lf 11879686309) (lf 1585320401457348688) (lf 3285391) (lf 11879686309)))) (node (node (node (lf 873787397950718084) (lf 16040583343) (lf 1603340847750348836) (lf 3473791)) (node (lf 7674638256168252850316) (lf 4228341815) (lf 1657386792527724592) (lf 14228676692)) (node (lf 119307280490633) (lf 14832771277) (lf 3244303) (lf 119307280490633)) (node (lf 30239321546759) (lf 119311441764505) (lf 3244363) (lf 30239321546759))) (node (node (lf 2617434119) (lf 132503030849681) (lf 128108608659625) (lf 117657945423896)) (node (lf 10182981044251920580612) (lf 175925887369248) (lf 2072825) (lf 16644735060)) (node (lf 990879889287708812) (lf 14966989007) (lf 3227941) (lf 990879889287708812)) (node (lf 6715398561535624495238) (lf 1567305453124927564) (lf 3277149) (lf 6715398561535624495238))) (node (node (lf 2751537157) (lf 1387141674136125460) (lf 62129722662957) (lf 2064542)) (node (lf 10256632912558071889926) (lf 1630279) (lf 1007675) (lf 16913301604)) (node (lf 6509830161) (lf 62128917192721) (lf 3457327) (lf 6509830161)) (node (lf 385069) (lf 6376054863) (lf 3539301) (lf 385069))) (node (node (lf 13758505101) (lf 136901614297257) (lf 7584211023) (lf 13087604776)) (node (lf 118209782210711) (lf 180325276237892) (lf 3162371) (lf 118209782210711)) (node (lf 1368227) (lf 1531270608053633044) (lf 3408193) (lf 1368227)) (node (lf 8707709976289488437388) (lf 141302345490649) (lf 3441009) (lf 8707709976289488437388)))) (node (node (node (lf 2483200005) (lf 62125695688745) (lf 1612349146651181126) (lf 10604380176)) (node (lf 1543675923) (lf 516143) (lf 132507057856721) (lf 15435874371)) (node (lf 7969822190145161576596) (lf 8707854109071898083468) (lf 3227927) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 136904298930389) (lf 3359055) (lf 56628540203047))) (node (node (lf 13355786375) (lf 132503030800529) (lf 136905372803301) (lf 131951596797976)) (node (lf 14295441557) (lf 680003) (lf 2072805) (lf 16644751446)) (node (lf 990895282853150860) (lf 13893165199) (lf 3227943) (lf 990895282853150860)) (node (lf 10920688686960707141640) (lf 15101305037) (lf 3375457) (lf 10920688686960707141640))) (node (node (lf 79790579942186610048679940) (lf 34638307581975) (lf 132507057823917) (lf 1335363)) (node (lf 100615582834835) (lf 5839052807) (lf 210014909087838) (lf 16913317990)) (node (lf 15100813471) (lf 132506252353741) (lf 3391797) (lf 15100813471)) (node (lf 1053944579064430754) (lf 123710025162911) (lf 3457383) (lf 1053944579064430754))) (node (node (lf 1216014781417381894) (lf 1116994424628740264) (lf 7449731119) (lf 16644374568)) (node (lf 10330320810210796666888) (lf 647245) (lf 3252619) (lf 10330320810210796666888)) (node (lf 29139809902597) (lf 52232641372183) (lf 3522881) (lf 29139809902597)) (node (lf 7449485359) (lf 9445746397716005191840) (lf 3539313) (lf 7449485359)))) (node (node (node (lf 11074084997) (lf 7583703085) (lf 128108608413863) (lf 16644177936)) (node (lf 1220629) (lf 105015642808479) (lf 9445818464106941382832) (lf 2031683)) (node (lf 10671579283) (lf 7449747535) (lf 3408153) (lf 10671579283)) (node (lf 88859811120682653817520134) (lf 1008925627905638552) (lf 3490133) (lf 88859811120682653817520134))) (node (node (lf 13356032135) (lf 3959873587) (lf 893035) (lf 12215107638)) (node (lf 1237015) (lf 1613893) (lf 17249018089) (lf 15033262176)) (node (lf 122606218076303) (lf 7583965263) (lf 3424553) (lf 122606218076303)) (node (lf 1333091880732491784) (lf 16980353229) (lf 3490145) (lf 1333091880732491784))) (node (node (lf 84122371432581) (lf 1396149973036613654) (lf 139104127590573) (lf 15436374118)) (node (lf 118208171548823) (lf 127008023109831) (lf 1720442135247568958) (lf 2064491)) (node (lf 10805780625) (lf 1080987069898670284) (lf 3359031) (lf 10805780625)) (node (lf 7315267629) (lf 1843297) (lf 3244397) (lf 7315267629))) (node (node (lf 96217938911367) (lf 12819325083) (lf 131407143362735) (lf 16912908340)) (node (lf 1261025489527668744) (lf 1695939) (lf 3350935) (lf 1261025489527668744)) (node (lf 55528894275589) (lf 1540282755446259734) (lf 3375433) (lf 55528894275589)) (node (lf 91277957943850287122137102) (lf 6913040483) (lf 3449251) (lf 91277957943850287122137102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a374c2d506f1 0x16ea375c05900be 0xfa4376c5210bfe 0x1bc61b0837a8ddf) (w 0x1722379c4a309b5 0x1bde2f686f58c0a 0x8e437cc0ab049d 0x1bf630485a28df7)) (q (w 0x18242af46ff8afe 0x96c381c51d0e03 0x1c16055823901f2 0x74c14d818b04b1) (w 0x13dc29685490302 0xc27784f509e2 0x1c1e06480f88a5b 0x1472384c46909b1))) (q (q (w 0x129412d470b8dfa 0x18342b3870d89b6 0x169c2d585030a0a 0x1c46255837a8e1f) (w 0xdb2389c23904b5 0x1824303471586c2 0x35406d800e8e2f 0x1c6e25084de8e33)) (q (w 0x1c7625a84bb0dcd 0x168c38fc6090b31 0x1c6e38d84168e43 0x16da391c6050add) (w 0x1c9e30387258c12 0x1c841b7472987d6 0x14242fc84ac8e57 0x175c2f985a88bf3)))) (q (q (q (w 0x1cbe38085548e5b 0x166a398c4a70819 0x1cd62dc87338c0a 0x16fa392c7250b45) (w 0x1cde2ba85bf8b82 0x1c8c2ab473987d6 0x1cee00882508e47 0x167c282855b04a1)) (q (w 0x1cfe1eb83868e7b 0x1d061bc84a309ad 0x166c28085b907d9 0x1d162b782ae8e87) (w 0x15b23a3c29509b5 0x15b415647498c12 0x33a3a5c6070a12 0x1c042b640cf8a2a))) (q (q (w 0x1d3614a82ac8a2b 0x9623a7c1530285 0x8e412847518abe 0x1d5625284d68ea7) (w 0x19fa3abc6090bd5 0x1aba3acc4b5095e 0x1d76257875b8972 0xbec2a585b50b25)) (q (w 0x68c133475f83a6 0xc9419487408ec3 0x1d0614682648653 0x15360e984ff0a99) (w 0x10323b1c6f306f1 0x17f428b47658952 0x1d9e23484dc8a2f 0x146a3b4c1530c99))))) (q (q (q (q (w 0x18142ab451b89fe 0x199c350800e8ed7 0x9b413a868a8d43 0xefc22c84d08edb) (w 0x167c2e0855a8edf 0x1cf639e836e8ee3 0x17cc2ce47738472 0x10341b787758b96)) (q (w 0x1d263a486068eef 0xdc23a5c74b09b9 0x17042cf47438e86 0x5840a986448ef3) (w 0x1dee22584d08c8b 0xe123bec1610235 0x18242e8477f87ae 0x1e0e26684da8f03))) (q (q (w 0x3a3c2c4a509b5 0x12ac1b747878162 0x152e2a581d28f13 0x12343abc7570c0d) (w 0x1904007478b89ba 0x38c06c863d8c7a 0x1c64321464181be 0x1c66320865b0d22)) (q (w 0x14042b782950555 0x1e3611c824f0aae 0x1e1a3c7c723049d 0x10c08e4787816a) (w 0x47c37547918292 0x1e4e14a82588dd7 0x14f23cac787022d 0x6e43cbc5570c0a)))) (q (q (q (w 0x1e660bc8223049a 0x4723cdc09f0231 0xf241bc479d816a 0x1e8628485a30f3f) (w 0x1d8a3d1c4ab049d 0x140c282860d0b56 0xf2412c85630ace 0x17fc2d34763852a)) (q (w 0x1e9e1bc860d0f4b 0x1d8c25284ab0e8e 0x17fc2c147638792 0xbcc3d5c5bb0f53) (w 0x158a3d7c3eb0f5b 0x1ece30687b18bfe 0x13d23dac4db04b2 0xc2a487b78bfa))) (q (q (w 0x14fe2ff853e8f73 0xbec00187b70b1d 0x166c30285808f6f 0xe9a3dec2ef0f77) (w 0x14243a847bf876a 0x48c1d347518afe 0x1efe09187be874f 0x9623e0c4a904b1)) (q (w 0xa2c0eb47c38472 0x5e420642898512 0x50c13f82a08f8b 0x13fc27e427f828e) (w 0x13f607786228543 0x159c27fc5c10b55 0x6e23e4c3790f8f 0xa543e147cb82f2)))))) (q (q (q (q (q (w 0x1f3e0bc840e8f9b 0x18ea3e8c34907d5 0x1cdc15547d3895e 0xd841bc47d587d2) (w 0x93c39182aa8faf 0x5341a483ec8fb3 0x8040e081ae8fb7 0x150c11181bc8383)) (q (w 0xd2417985870a0a 0x1f1c12e450580aa 0x1f762e085868f8f 0x141c29347df8a86) (w 0xe1a3f0c0ff0a4f 0xb0c1b847e387b6 0x1f9e161836a8fcb 0x13d627b84f50005))) (q (q (w 0x126227bc6ef01fd 0xc4423246ef8676 0x512232c49b093e 0x15342f447e98242) (w 0x140c2c182ee8fd7 0xdc23f6c3ed0b76 0x141c2a247ef813e 0x15a628385688a8b)) (q (w 0xbca3a8c2950ea1 0x1fce02a87f18692 0x1d4a3fac1210265 0x141c2ae47538156) (w 0x1ee63dc81d28abb 0xbea2a4c54903a5 0x17cc2f8458f8b1e 0xbba3fbc5bd0be3)))) (q (q (q (w 0x181428f47f98586 0x88c3e547fb8aae 0x166c3c482508ffb 0x147c28087ff8aae) (w 0x141c2fb450181fe 0x942283c577091e 0x17cc2c248018156 0x1d42401c5230b0b)) (q (w 0x3fa3a8c7f90472 0x12943a348059006 0x14242af86070f26 0x5341f585b7100f) (w 0x202e03381369013 0x201602a88050fe1 0x203607f86ed07d9 0x2ac3e1870301fd))) (q (q (w 0x2046399851e901f 0x1d62409c3ad06d5 0x62440ac55f0f86 0xa40bc68d052a) (w 0x19fa277c4f109de 0x1b3a278c239096a 0x206e16188198962 0xf040e684c9070d)) (q (w 0x2fc0b886f30cf2 0x20041b7804300aa 0x19fc055880f0e0a 0x140c306881b096a) (w 0x5340c487930ac6 0x84c278868d052a 0x15542b68599055a 0x53420f88170a12))))) (q (q (q (q (w 0x193a264c68d052a 0xc141e083a9074e 0xcec188880907da 0xab4109849b093e) (w 0x1b8415e856d0b6e 0x20521d3c295029a 0xa5426483a70a12 0x108420f81890d1a)) (q (w 0x14021d3c6e505be 0x1b3c05582c302f2 0x19e402a84b10eb2 0xe9e0a683a7034a) (w 0x12c43ac87510d9d 0xd240c482cf0d1a 0x5e4367449f874e 0x19e2264c4b10eb2))) (q (q (w 0xe9c24f81a50a0a 0x1f4c0c482cf095e 0xdf437e8554874f 0x127e1b080c90ea6) (w 0x148c278c5f30a81 0x1416167879e8a03 0x14742a0c05501fd 0x53428285a30a12)) (q (w 0x127c34681a50cf2 0x127e0558361059e 0x324383870b06f9 0xd843cf450586c2) (w 0x1d463d085b68ac7 0x8e43a9c7c706f9 0x132424f48098192 0x202434681a50cf2)))) (q (q (q (w 0xb3c35c83610eb2 0xe9e1d387d30312 0x3e224fc55d1001 0x3f2404c36d1022) (w 0x17fc290480f818a 0x7060b781c08a43 0xb9a1d3c4af074d 0xa443f54815857a)) (q (w 0x135c26d81fd08f2 0x140c30687468fd7 0x15407e45038b4e 0x205e26182648b4f) (w 0x6ea40ec0a701fd 0x157c12e481f82f2 0xe9c35845098a12 0xfaa1d3c4b3095e))) (q (q (w 0x3f2392c37f0e4a 0x8d404748219006 0x208e02a881e846b 0x93a412c7df103d) (w 0x1cdc1f64827894a 0x112c24c86e48e6f 0x171c177840f0692 0x158c2d186090afe)) (q (w 0x19e436784c90586 0x12bc25886b10d72 0x27c3c844998982 0x150c3ff83eb103e) (w 0x17fc2e086050b76 0xbbc2c185870b02 0x57c08b45438586 0x17342074791813e))))))) (q (q (q (q (q (q (w 0x12742cf844b0b82 0x6e4379821306de 0x1ffc302853d0c16 0xcec1a586210f22) (w 0x132416184eb0a86 0x1ac433c86cf0782 0x12bc258828d070e 0x6241ca80e5102e)) (q (w 0xf7c210841f059e 0xe9c13881a50eb2 0x1bce2d285628b3f 0x11441a483c90a85) (w 0x162c0f286010bba 0xeb425482fb049a 0xdac3e2840f0756 0x18142ab859b0b92))) (q (q (w 0xd8426482c30de6 0x1b7c35c86790d9e 0x12bc25886b10d46 0x1f7c3fe41e58982) (w 0xc640f244c98ff2 0xb3c0c4859f05ce 0x694138803f057a 0x12620f2c3a70eb2)) (q (w 0x132c1ca82e7065a 0xfc15e82cf03ca 0x9c40d28421083e 0x54c32741e5874e) (w 0x126625786e085cf 0x13220f2c4b303c9 0x182429d44c98692 0x4522abc55f0a87)))) (q (q (q (w 0x188406f81410dd6 0x167e0a7859b8c9e 0x167c15682210b35 0xfc15e816f0f0e) (w 0xb3c3b186b9052a 0x1f342af86090ada 0x159c3e6459b8312 0x167e2b185ab0b82)) (q (w 0x1a343ac82cf0312 0x12cc35886b903ca 0x132437245ab895e 0x6bc33c81d508ca) (w 0xe5426582750382 0xb3c0b781890b56 0xe9c210841f007e 0x1b3c37081e50eb2))) (q (q (w 0x12bc25986b10962 0xbbc04386208383 0x5240af82ad103e 0x166c2b6853b0afe) (w 0xa543e6855f0c12 0x82416182cf0312 0xfc0b781af040e 0x193a043c6790d1a)) (q (w 0xf041c381d581be 0x1b3c0d980868413 0x130425986b10962 0x57c0494087895e) (w 0x7340f481870042 0x188411b849d00ca 0xcec1a4834b0dca 0x1e52010c24302de))))) (q (q (q (q (w 0xfac12e8149017e 0x17fc2e085bb0ace 0x843fc85830b0e 0x5bc0c480870cf2) (w 0x8e401f82bd059e 0x12cc35884c10986 0x12bc34684b10d9e 0x107c25784c10412)) (q (w 0x1d640f283a70842 0x167c35c40218382 0x12cc34686b10042 0x6243ac81e5095e) (w 0x54c0a34021859e 0xab428a825e810f 0x79630485c68383 0x7a613880dd04c9))) (q (q (w 0x135a104c0550379 0x79430343a788d2 0x11962ff860c883f 0xbd224ec42d0851) (w 0xf541c144c18f76 0x157e1e883828993 0xdb22c3c0e90711 0x3da2cdc6f10e42)) (q (w 0xfc13340f79006 0xcd4241459f807a 0x11cc23a875e8b57 0x1b8637f82f08b93) (w 0x1232375c5ff0bdd 0x1bdc24546f38bd6 0x1e4623484168f0f 0x12323cac4a1082d)))) (q (q (q (w 0x1dd420447bb85da 0x119623285d48eeb 0x175a303c71f0c0d 0xf5c1fd45d78be6) (w 0xf441d883f68e3f 0x150e2a185d08fff 0x62423382cf0855 0x200e25084da8ba3)) (q (w 0x45a2e5c5f30b95 0x132a40bc11b003a 0x160a414c4e70862 0xbd424785838dd6) (w 0x842375c053069a 0xb3c214421180f6 0x484140482b8312 0x150e2a1841c8503))) (q (q (w 0xdf420681e50b45 0x7961ff82d50586 0xbd22d1c0370851 0xa84001482d869a) (w 0x20be02982f48543 0x193a418c03504cd 0x1ec0a3483381ba 0x12342c182f2906b)) (q (w 0x106241bc34d08d2 0xa34130483987fe 0x15e42bb483b8312 0xb541ff841a8aef) (w 0x20fe06e864c907b 0x1752420c2eb06dd 0xd842cd45d58bfe 0x17fe16186ce8b37)))))) (q (q (q (q (q (w 0xba2240c4490901 0xaec16642e9857a 0x6be0b781ae8577 0x120a0d8c16f0361) (w 0x111c23142cd8892 0x5b60b68186888f 0x114a0c3c4490b55 0x10fc2284449887e)) (q (w 0x67e0b4819e88a3 0x6820cdc1690335 0x5a40ce41a182d2 0x67615a82dc82d3) (w 0x100216ec44108f1 0x59c0c044018886 0xca61e783288303 0x1722112c2250dd5))) (q (q (w 0x59c29644538882 0x118e27d800282cf 0xa23cc4f30005 0x151c0e9400389f2) (w 0x120e2a781fe83a7 0xbea0ffc55103fd 0x163417d44f38b16 0x13ee2c882fa89f3)) (q (w 0xbea296c59305f5 0x165c19542fb8b2a 0x10062e284008657 0xcaa256c5fb0959) (w 0x1814256432b8c12 0x14462f98510895b 0x1492241c5f30905 0x15e40ff45258b82)))) (q (q (q (w 0x13ce30084f283ff 0x74a23cc60308f1 0x180c27c41d38c06 0x14be2fe852e89f3) (w 0xa29bc5fd0a6d 0x179c27d40038bce 0x151e2da85b089f7 0x14b2231c5b508c5)) (q (w 0x15ac299452d8b6a 0xbfe17f800e8a67 0x3a2a7c69b001d 0xaf400742b18562) (w 0xbf617e800e857b 0x3a181c303001d 0x1a3c00745518cde 0x15e6352800e8ad7))) (q (q (w 0x3a2c5c69d001d 0x1a04007458d8d22 0x164e34c800e8b23 0x3a2cac62b001d) (w 0x19ec00745978d26 0x360068304801f 0xc12003c0070609 0x19842a7400b8016)) (q (w 0xac632b82b0860b 0x15420b5c16b0801 0x19642b544018ca2 0x154633585788a9f) (w 0x16322b5c6630b15 0x19542c845798cb6 0x163632f85928b17 0x165a2c8c6250b29))))) (q (q (q (q (w 0x194c00745938cba 0x5e43b2824c801f 0x8f411d87b88b2b 0x1dac37a85948b2f) (w 0x2c00686a08b2b 0x1a822d5c6dd000e 0x10a206bc0e101ae 0x15a412d40e1834a)) (q (w 0x16d638786f08b63 0x1706101820d0115 0x17161b283630f6d 0xdc22e4c34905e9) (w 0x17ce07f85e79022 0x1dac3998789049d 0x6340c987b88bf7 0x64e06084f4831b))) (q (q (w 0xbea2fec3c50f05 0x20e21a3c341068e 0x13541f546018322 0x88c15744d5891a) (w 0x10fc220848a8c07 0x18261ed87be8c0b 0x272312c5270bed 0x1352315c11f01ce)) (q (w 0x146226ac5c30bee 0x1122328c0d30006 0xfa2329c52d0bc2 0xeac1e285fd0e4e) (w 0x906120825a8cab 0xeac1b546578182 0xeac1e283e88cb3 0x19760c8841a8cb7)))) (q (q (q (w 0x197e1ee83db0b55 0x123a330c3ff0f21 0x962331c1bf080e 0xb0c17a466f894a) (w 0x3140c9467b80aa 0x15a438b870c8327 0x1a82340c5c30b6e 0x1362347c0e701da)) (q (w 0x1372348c1f503ee 0x1142349c1f503ee 0x13ce21f84f30bba 0x7d40f9866f0d21) (w 0x84614f82108bbb 0x102a337c51b05f5 0x12a420d46998886 0x1a76018841a8d37))) (q (q (w 0x1a960fb81f31071 0x1bae02580a901fd 0xc9e1908327082d 0x102234ec02f0d39) (w 0xc34207470d87fe 0x110426b47278616 0x133c26d4445888a 0x10223c1c2910ecb)) (q (w 0xc7c26b4789861a 0x1a623c8c3cb07d6 0x1144074699887e 0x1efe05f85a6808b) (w 0x266051809906d9 0x6fa407c52501f1 0x1e42421c0ff0a02 0xcf41f548458942)))))))) (q (q (q (q (q (q (q (w 0x21260778268908f 0x212e16783c10709 0x110e21f84430811 0x9a2426c4cf09b1) (w 0x116c0f7484f8312 0x8742a5485180da 0x6a42124853842a 0x2c2bc485588fa)) (q (w 0x15e635a800d000e 0x1ad61f587ab05e9 0x1d7a3d5c7ad07d9 0xd8c1b547838f06) (w 0x14842b882aa8f5b 0xefc1da85aa90af 0x216e167838490b3 0x176a398c73106d5))) (q (q (w 0xf14296485d8ad2 0xf142c7485f8796 0xd8c32c48618796 0x218e16782f08cb3) (w 0x1ad2280c50101f9 0xb3c1c548658696 0x3fc37683ea90cf 0x21ae172838890d3)) (q (w 0x21b62b6870104b5 0x10a4211820b035d 0xfa439a836c835f 0x21be03781368417) (w 0x8bc438c07b011d 0x1a9635282ac90e7 0xfaa43ac2cf0705 0x65c12c4327864e)))) (q (q (q (w 0x66412e41978526 0x152c2a484630326 0xc7c18d841690ef 0xbba193c327063f) (w 0xfaa43cc2b50566 0x184426e487b8696 0x21fe2f8848c90fb 0xba241bc2d5106d)) (q (w 0x37c39f4881806e 0xd42d148838726 0x168e02f811c806b 0x14b2442c0e50711) (w 0xccc174488788d6 0x46a444c389070e 0x222e02c815901b6 0x223623582d3082d))) (q (q (w 0x223e24687f707d9 0x1092448c2c30e85 0x21f2449c4230042 0x21f6374846909fe) (w 0x1c8637487210fcd 0x225605a805f0225 0x135a44bc42d1125 0xca4195489988de)) (q (w 0x1c5c37e846f05a2 0x132c259839e8653 0xe7e39684168657 0x1dda44dc72d0835) (w 0x20b244ec3ff0586 0x1dd41b7482d80a2 0x102e1ff840a8eeb 0x96a44fc0c906f9))))) (q (q (q (q (w 0x203c2ad48a1852a 0x1614178480f849e 0x15942eb841a9147 0x229e2f380f8914b) (w 0x1c3a3cec0630f39 0x225a387c3c9052a 0x1dc412748a988ce 0x13941ae83f88ee3)) (q (w 0x22b619d83f49157 0xbba457c04305e1 0x16b2458c3f90676 0x157412745b18b62) (w 0x22d6257869e9167 0xe2245bc55d0b9d 0x1cfa45cc3870666 0x194089473f8722))) (q (q (w 0x21b415548bb82b2 0x22fe11082ac917b 0x105c2ec87dd10f1 0x22d645a86a290f3) (w 0x23061c1803d070d 0x230e07682e10709 0x1222462c03b0711 0x227a37bc4090dee)) (q (w 0xfda463c2f10dfe 0x8e445048c982ae 0x1d8e0c887629143 0x1d61468075028d) (w 0x12323b8c77106dd 0x21e2465c227069a 0x1a5c23482b9056a 0x21e6111848c8d2f)))) (q (q (q (w 0xe1a394c72909b9 0x1bc04948cd81be 0xba41c148cf86b6 0xf0419d83f891a3) (w 0x92612484ac91a7 0x221246ac1a504cd 0x84c1544885806e 0x23660a4811a91af)) (q (w 0x1c1a46dc5370341 0x1c4412e48dd8156 0x2386037812e91bf 0x8b424d48e3876e) (w 0x8b6268828908fa 0x20f416a81b505e1 0x126e0a68622836b 0x188e05280ad0541))) (q (q (w 0x1c005800d0b21 0x1c4412d45918c6a 0x18d637e87010192 0x93a13ec27d03ad) (w 0xe7408b45978b2e 0x239621780e08e23 0x3e20f2c36103c9 0xb0c206485790ae)) (q (w 0x1d86078876091cf 0xe9a3e3c7c706f5 0xd2c1f648e98782 0x109419a881491d7) (w 0x23b61cd84ca866b 0x7b618a81ed088d 0xf9a18ac39d0229 0xcbc1fe44478792)))))) (q (q (q (q (q (w 0x23be26684ac865f 0x1e4418d84a30f3d 0xc34184848e8f23 0x1994257866891e3) (w 0x19a6021879a8ccb 0x5aa3cdc465074d 0x58c471416b8572 0x2600488888573)) (q (w 0xca2329c43f0ca5 0x10cc1164329879e 0xca619f8328845b 0x22261d583ad05f5) (w 0xdba471c3ff0f89 0x7b409b42498492 0x1a743dc41ed89a2 0x9340fa827b012e))) (q (q (w 0x1f0c12e81b904a2 0x8e42b485450aba 0x9320fac6650322 0x15740fa81b903ba) (w 0x1cec0c882390a8a 0x77645a82390aba 0x7742e782eb0819 0x106c0dd86010882)) (q (w 0x9420eec3ff0322 0x13041b541f582fe 0x103220dc3610586 0x1e042c285cb036a) (w 0xd843f385990b3a 0x1bf446f41b587fe 0x188c44444c18e02 0x180633287e706de)))) (q (q (q (w 0x1a7612888b70819 0x1c2e07c870b0de1 0x105a39dc7c10831 0x1f061ff87b985aa) (w 0x1eda45bc0c901f5 0x1bc41bc80c305b6 0xb541be47b78cca 0x2e605c85a291bf)) (q (w 0x103420481e308a1 0xcbc1fb41e3894e 0xd5c1db83f8865f 0x7cc0fd848c8b47) (w 0x2266251889891e7 0x122424681df0ca5 0x8e443682a891eb 0x7ac13e486d852a))) (q (q (w 0x1d3c0978131041a 0xbc0684145828a 0x135a0f5c25b04b2 0x50a106c4cd079a) (w 0x8ec37c415d82ba 0xd641a9800684fb 0x1fae33287ea8df3 0x632229c66508a5)) (q (w 0x1994277418d8cca 0xe332800289df 0x171223cc66508f1 0x199415045c58cca) (w 0x13d633284f48543 0x152a231c66508c5 0x19942a6454b8cca 0x152633285488a9b))))) (q (q (q (q (w 0x19420e9c66503a5 0x19943c146518cca 0x1d7e332875e8f07 0x64a429c66510a5) (w 0x199443b41938cca 0x165e332859690ef 0x1ada311c6650c45 0x18ba332c639071e)) (q (w 0x1996332838d0732 0x23de05880b50d41 0x23e6231853902d1 0x179247dc4630a95) (w 0xc8c16b82dd09ea 0x1f622f2c6e90f3e 0x10bc212479f8156 0xd2c310442f834a))) (q (q (w 0x23fe31182fa91fb 0x14c60c084630a61 0x24060af80650235 0x66e2a485370335) (w 0x240631c89010c3d 0x1e2a481c3cf09b9 0xd2424649058692 0xf0c1d5820a920f)) (q (w 0x24261e484dc8417 0x35c350805d0235 0x32438540d78f3a 0x1c00585929217) (w 0xbea2c9c6c1001a 0xc418d86c18542 0xf9c00c82c7012e 0xdb41b583790de2)))) (q (q (q (w 0x184439987a50b7e 0xf241b0860b0c1a 0xcf416882ee8033 0x4d409c8136812f) (w 0x72c00f81c6826b 0x93c00b8530803f 0x92c2074017849a 0xb5c311816a8273)) (q (w 0x11e4067490d85aa 0x69c1728428819f 0x24460fb82dc921f 0x96a489c2c10d81) (w 0x1f1248ac2390192 0xdc40a49178952 0x24660bc81be806f 0x1f0a48dc0e504cd))) (q (q (w 0x11a4483491d8322 0x216e42d841c923f 0x6d2490c4a90f71 0x1d5412741b58586) (w 0x6fc3cb824c8eab 0x13023cbc1790472 0x2d408944c18192 0x2cc06a81169247)) (q (w 0x2496072811a8167 0x153224cc4990db9 0xaa236ec285050e 0x230446847238e46) (w 0x249e16188e291a3 0x962494c14d0559 0x3bc1c5469b8d36 0xe2444081149257))))))) (q (q (q (q (q (q (w 0x6e60c681b8925b 0x2312067c0a5019d 0x11b43af403f807e 0x231612582ae88db) (w 0x111a497c2d50cc1 0x2ac2fd44478692 0x113c226875e9263 0x1e9e3d383a69267)) (q (w 0x183425385d50f71 0xb5423483a70f4e 0x24d60bc824c8f73 0xdba01cc03905d1) (w 0x64c2a449378586 0x24ee06080f89273 0x24f605582c30bf5 0x6fa49fc46310a5))) (q (q (w 0x21324a0c175043a 0x22641bc49438522 0x11bc24649458636 0x63c27a4947863a) (w 0x88c24749498a92 0x30c06382a09297 0x253e46a82e8929b 0x77e24681df0911)) (q (w 0x13ee27d85af075d 0xeb41f645af8616 0x254e0e9853492a3 0xc7618e832105dd) (w 0x152a4a9c95302d1 0x1c224aac2970522 0x196c27949578f2a 0x256e250841892b3)))) (q (q (q (w 0x248a4aec469074e 0x33427a492380c6 0x7e40fe841892bf 0x7ac001851892c3) (w 0x7ae0c784628007 0x13d228cc14f117d 0x118c4aa48bf815a 0x25964aa890292c7)) (q (w 0x1e26163878906d5 0xeba4b3c5b3075d 0xd8449b496985f2 0x1ccc49b496b8e66) (w 0x25be26685f892db 0x6ec0df81f30341 0x25ce4a6888892e3 0x23d24bac0330375))) (q (q (w 0xa5426c48f588d2 0xdf417580fa92ef 0x94a175c36106de 0x24da4bcc28702fa) (w 0x25f61b0897b8156 0x25fe16282d10d81 0x1d9a46dc8db0a91 0x10a24c0c95d1076)) (q (w 0xa1c1294983835a 0x2b4067498582e6 0x133417d40cf916a 0x137426d8323130f) (w 0x25fc486896e9313 0x2941b082c30582 0xa6614c876492df 0x136a3b2c0790081))))) (q (q (q (q (w 0xfaa13dc4cf04f6 0xc34224498b8636 0xa1c14281b8931b 0x25a617b89688373) (w 0x25fa12bc2570551 0x25d24bfc2c105ae 0xa40dd4975805a 0x25d64ba837d005e)) (q (w 0x251c1d288f109f5 0x91612285f891e3 0x1c9c2fcc3a5075d 0xb5c02482f0928f) (w 0x9060658240931f 0xa220ebc49903ad 0x126400342898932 0x2e24c800a800f))) (q (q (w 0x8b2006c4990019 0x126437c422d8932 0x51624c81448df3 0x126606682d706f9) (w 0x152a4c8c0d50aa1 0xb0c22149938526 0x8bc23e82108887 0x342a842118352)) (q (w 0x2656016837c845f 0x8be003800b045d 0x93400b81db0551 0xa14143854a802f) (w 0x115622a8410932f 0x15a4ccc3ff0819 0x57c30b499b844e 0xa24268461782a6)))) (q (q (q (w 0xa24115808a933b 0x19c0978137027a 0x268603d808a933f 0x4c4036812103ad) (w 0x75a4d1c289026e 0xdba4d2c29f053a 0x47c0a247bd8f7a 0xa1c0be824c934f)) (q (w 0x26ae1ac822e9353 0x14c24d6c8cb02a1 0x1b0200dc01b050e 0x7e40b445318592) (w 0x26be0d282628d83 0x26c602e80db0225 0x46a4d3c0d5134d 0x5a24d9c05d073a))) (q (q (w 0xee44d3416983f6 0xb1448949b582b6 0x28c05482a09227 0x26e623884d8936f) (w 0x1e224ddc16b11dd 0x26f637a873307fe 0x26fe4728187085d 0x270604f86450225)) (q (w 0x244626c89110551 0x270e272835107f1 0x1fa64d287e903ad 0x122a348c6910551) (w 0x1b841bc49c588e2 0x2c42a846e185aa 0x7860f08180938f 0x27263e1816909b9)))))) (q (q (q (q (q (w 0xb0c48982a11375 0x5a426f49bb858a 0x269413241698f86 0x237c396883c9397) (w 0x10d419a8428939b 0x273e3ac867c866b 0x27460b0839b022d 0x273a3fbc7f70919)) (q (w 0x83c0c349d38e3a 0x2756028861e830f 0x275e06a80db0d41 0xd441d8c3b10b55) (w 0x27661fd83f70b46 0xd4e1a983590b55 0xd841b788110e0d 0x23ae0a788ea8e0f))) (q (q (w 0xff244dc89b113d 0xb1c27d435d86ba 0x27761ec89c293b7 0x1c3e1e4870f0de1) (w 0xbaa4efc2270c3d 0x159c399852509fe 0x18c35049e18ac2 0x1e524d8c9b10226)) (q (w 0x80c0a3479588d2 0x10ec27384ca8407 0x18c02e855093c7 0x121e24382ee93cb) (w 0x1f9a4f3c5770bed 0x1cd422349e98e6a 0x1d4422347358fce 0x27ae0c481c88ea3)))) (q (q (q (w 0x1bba396c72d0f81 0xb543e082ef08ce 0x27b62b0825a8ddf 0x79c19a800502d9) (w 0x27340b889ea82db 0x72a0f3c36103ca 0x19fa0b6c1c902da 0x279c15641cb8e3a)) (q (w 0x279e47988f8939b 0x23c24f5c1230b55 0xb0427d49ef854e 0x23261dc88c893e3) (w 0x13fc2eb86110e35 0xf3c23983790b52 0xe6c4f1471b85b6 0x27d63bc87e693e7))) (q (q (w 0x79a1d8c3b70761 0xb5436785ff115e 0xd8446f85a90b0a 0x175c490825a83cf) (w 0x237c2d685a90ad2 0x16943998248915f 0xb0c1b088df03ca 0x37446a41e587fe)) (q (w 0x165c14b86908493 0x1574129897902fe 0x17ec2b7860b0b42 0x86c4e2459786de) (w 0x31c02380fa8d23 0xb0c49e85970a3e 0x1cbc48a492186c2 0x2792397c2950df6))))) (q (q (q (q (w 0xe6c08d89d10162 0x36c4c849c582c2 0x5843ce89c50c9e 0x1a8c49049918736) (w 0xdba4e2c9d30156 0x93c2ad87790bfe 0x2ac1b089c5094a 0x1b9c4c8863b13a6)) (q (w 0x27462338426938b 0xa9436b84d9034a 0xdf407c81e7059e 0x149c37e871706c2) (w 0x1b5c2d08599086a 0xd842ff81e506de 0x9142cc41e58156 0x1522122c36f0eee))) (q (q (w 0x7d420284f50d22 0x12a42ae85f104a2 0x30c06385a10b3a 0x17fc0f2836f048a) (w 0x18ec05586a306c2 0x1b9c27386e51322 0x274c4e28285050e 0x86c23887ba83cb)) (q (w 0x17c43af80fb06fa 0x113429386fd0652 0x1dd42d085990b3a 0x1a8c1b085ff06de) (w 0x264431d89d30156 0x101626684a10dca 0x1134194894d05f5 0x1a743ba859902fe)))) (q (q (q (w 0x1a8c1b085ff06de 0x128426684050156 0xa1c14281e5094a 0x1b944c8863b138a) (w 0x7964e986e709ce 0x17c437d89ef06d9 0x15842b2876b0e66 0x101648a87050b6a)) (q (w 0x79434682950192 0xd844c8863b0156 0x1b9435183df13a6 0x10120f2c6e709ce) (w 0x18ec14a80c90156 0x79413782750d1a 0x274c1b086a30dca 0x79637384e707be))) (q (q (w 0x69446a80eb0669 0x3244f08914880b 0x79436747bb852a 0x199c4d389b083cb) (w 0xfc41f789a6938b 0x55c33381171362 0xfc604f80ab0c72 0x1bf4292877905d5)) (q (w 0xcd24d3c5550ab6 0x12c40f24335834a 0x2ac4f041e58dce 0x27be14b819a9363) (w 0x13a23ddc7bb0d19 0x33c2fd44e983ca 0x79c37085a50052 0x1b3c1b082c30dd2))))))))) (q (q (q (q (q (q (q (q (w 0x79e1e4827501ea 0xa14229872d0dd1 0xeb41d581e7050e 0x95436786a306c2) (w 0xd8439041e78792 0x235436b81e70e43 0x13ac21d83c91066 0x1b3c0f286c713a6)) (q (w 0x1eba396c4e904ea 0x188402182d1029e 0x22ec089888911fa 0x1a8c4e9809f0c46) (w 0xa844c485629177 0x16640bf86110dfa 0x22ec1b787730ef2 0xf243518361075a))) (q (q (w 0x33406580bf052a 0xb0c4e981530e1e 0x7ec1a187829177 0x13742fe809707ce) (w 0x16142dc87931352 0x1ccc2b4855d0e2e 0x1f9c2d085990b3a 0x1a8c1b082c31176)) (q (w 0xa541e489d30472 0x794363864f1177 0x1a3427482750d9e 0xf24385472d8e5a) (w 0x5344e980ab017e 0x794363872d0c76 0xb0c39586e891fb 0xf2436b89f786c2)))) (q (q (q (w 0x274c05586cf11aa 0x794363872d0c76 0x23f647e84e904de 0xb0c1a482d50f79) (w 0x25e43af47bd86c2 0xc8414782930ed6 0x1c14404851f0616 0x237438385051216)) (q (w 0x1a8c47e868d0192 0xd84055820b0d9e 0x1cb431d814d13a6 0x13a425881e50d8e) (w 0x72410081b083cb 0x62412e41b1839a 0x8060b0879c839b 0x2452105c46f0ebd))) (q (q (w 0x12841cf43218ad2 0xf243dc82d50dd2 0xd442d5439f88d2 0x199c0a283f90246) (w 0x9a21a8c1610b46 0x6944df84e9853e 0xec41ab83fc8a0b 0x27641e983d90b56)) (q (w 0xec613a89f286af 0x1dd2202c26f0809 0x1b5c1ff86ef0896 0x16743c08585080a) (w 0x12c42ff836f0b32 0x10ec1b083751032 0x2ac0f2864f0f76 0x274c37383b10c76))))) (q (q (q (q (w 0x18ec13a8990880b 0xd40b645a38dce 0x10d413781a5066a 0x1dc42528920806b) (w 0xd20b6c0ab06c2 0x121c3ba40358962 0x1b5c1ff82d50f82 0x16743c08585006a)) (q (w 0x1b3c2ff836f0b32 0x121e1b083750962 0x1c1c2d082a50641 0xd84161872f06de) (w 0xc2c2fc43218156 0x2024383890b0b66 0x245414982a50a9a 0x1cbc143828513c2))) (q (q (w 0x1b94243868d0192 0xf7c20285a30156 0x1b9c4e9824306c2 0x1b9421d81e6880b) (w 0xd841e4839f0e42 0x12c436784050d8e 0x90c37380350dae 0x79e31d837513a6)) (q (w 0x1a3432782751175 0x18ec20286c703ce 0x79e37388190dce 0x1b5c21d87bd0dc9) (w 0x1a3413780350656 0x79412183750642 0x3d420286c70dce 0x20644e981e70156)))) (q (q (q (w 0x235436a40358dce 0x16643c0892f03cb 0xd8406e83f106de 0x1d9a0f3c6e30586) (w 0x1932190c92f08ca 0x274c36284e503ce 0x19a437041e7806a 0xf24161836113ee)) (q (w 0xcac12486d48657 0xf7c1ce864d01ba 0x18e40f3836706ea 0x23c44cf89de83cf) (w 0x1ccc2f887e70657 0x16d412d85610aca 0x2fc4eb81050212 0x199c34f803506c2))) (q (q (w 0x19340ad82950472 0xab2082c6c513a6 0x11c42948109935a 0x126447c84ef0436) (w 0x1bf42f887cd0482 0x16642ce85770ad2 0x1dcc1b7817f0b42 0xe7e14a82c306c2)) (q (w 0x275c1dc81050f39 0x56c27286e307e2 0x1b1401a89d30c9a 0x16643c0892e820b) (w 0x1b8c082836f073e 0x6cc1b086c509ca 0x18e434f803513a6 0x53c43241058586)))))) (q (q (q (q (q (w 0x46c480804307e3 0x1c3c32680bf02a6 0xe7416183c90c72 0x79c345810507be) (w 0xbc2082c37506ce 0x15a42c281670026 0x16842ce8287050a 0x8e43b9836f0ee2)) (q (w 0x79e29a89c882cf 0xd4202c4b70d99 0xac1794105820a 0x53c11382ac88cb) (w 0x1f9c1d4832a890f 0x15842b287330be2 0x41c4eb825b0b6a 0xd41b080bf0206))) (q (q (w 0x274c11c86670d3e 0x1db4326815b052a 0x141c15441038d8a 0x187c03e8090820f) (w 0x16ac0838213044e 0x51412583f30246 0xc341848727022a 0xdbc27d809f060e)) (q (w 0x1a7c39986f50fce 0xb0c362815b0cce 0x188c1a282fa820f 0xddc1cf87f9028b) (w 0x174c12d8499125e 0x41c2b085810b4a 0xd841e083cf079a 0xa544e982390d3e)))) (q (q (q (w 0x1b8c081876d0c9a 0x18e408281b309ca 0xcae36280350772 0x17c410d84710211) (w 0x184c30788f90aee 0x14ac14a87470f6a 0x25a43f3410989ea 0x2722083c733020e)) (q (w 0x41c1f9c5610c16 0xfbc29a8109099a 0x188c08a84790b66 0x32c1cf809f015a) (w 0xcac2da8321019a 0x274c11c869f06c2 0x1db4326815b052a 0x6cc27286e30206))) (q (q (w 0xd41dc8639020a 0x274436a41038d8a 0xf6441b878b006e 0x26d4113834d0782) (w 0x1940e186a10c3e 0x714031810d00ba 0x199c1ba81030086 0x193414a84e50dc6)) (q (w 0x18e43b680350d8a 0x134c2444037820a 0xa1c256898d0612 0x24342f182fb06d6) (w 0xdf4311897f002e 0x17c427f856d0932 0x96c2b285670e02 0xa5411c81b306c2))))) (q (q (q (q (w 0x1ccc3b583cd079e 0x122200bc9d3014a 0x134c081c2ef0b06 0xdac256830d0612) (w 0x188c489816b05f6 0xd8400b80cd06ee 0x1ccc1e683cf0472 0x40a00bc9d3014a)) (q (w 0xbec1b5830d0612 0x22bc06686231226 0x29400b82d508d2 0xf3c14a89d306c2) (w 0xdb200bc733079a 0x5c081c36f13e2 0xf341e783610e66 0xbbc0a28166802f))) (q (q (w 0x90424c83771226 0x15842c085a504b6 0xd841e783cd002e 0x5e14a89d30472) (w 0x23e430785f111e5 0x14d414a87cd1392 0x266c247410788f2 0x15942c285f105ea)) (q (w 0xdac1868309020e 0x1ccc11c89bb05f6 0x2b4277850b0c46 0xb443e48106821b) (w 0x6cc1b0810d067e 0xa542da80cb019a 0x13341f989d3015a 0x2b423c81090a6a)))) (q (q (q (w 0x3344e982390366 0xa5443e85b50196 0xdc202410786c2 0xfc430f4037806a) (w 0x79a084c04300ca 0x5fc2b4871708f2 0xdbc3b985a10b32 0x42408a809f13ee)) (q (w 0x54c34f81b30586 0xf2414a83610c9a 0x1c3c06580cd017e 0xf7c1ce8035080a) (w 0x1db401b837506ce 0xde4e981050c72 0x16a43a9858508c9 0x602082c49905ae))) (q (q (w 0x4261278251050e 0x1ccc1b789db06d9 0x5161638530821b 0x27242cc84150f41) (w 0xd8400c836b09ba 0x114409c82a88033 0x73c0f985770dea 0x272447c86130c16)) (q (w 0x641d688890e36 0xa540d983610f9a 0x11e429a86230bc6 0x294056870f019a) (w 0xeb44c4401993a6 0x13fc309836b0ac6 0x15842b385690e66 0x181c32c413986c2))))))) (q (q (q (q (q (q (w 0xa5409c80190bfa 0x274c38780cd0c46 0x4e62d886f08033 0xd3c0a78739090d) (w 0x137420a89c882cf 0x14d437e87170ac6 0x5fc2b484790f9a 0xdbc3b985a10b32)) (q (w 0x32c066829506c2 0x11c4499416b8e1e 0x3e4153848f091a 0xfd419d87f906ee) (w 0x16142f883b902ae 0xa142d0859d0a4e 0xe84161816d06de 0x1a7c1b0837506ce))) (q (q (w 0xdc1e080ab01ea 0xf3c27286e313a6 0x5b601a864d079a 0x12a425282450b2d) (w 0x70e11e81450303 0xbec2a4844d0d21 0x15740fa82a109ea 0x1dc42d08287050a)) (q (w 0x3ea0a2c14506de 0x31c28f85a5132a 0x5b60b686c4838b 0x237c16788e50da9) (w 0x1ccc08141e786fa 0x1a2c0f385a50207 0x2ac34f8361002e 0x139437189d3006e)))) (q (q (q (w 0xd436283cd079e 0x22b200bc16d0d9a 0x161417783b902ae 0x244c1d0836f0b3a) (w 0xd41b0837506ce 0x274c05580f50d3e 0x93c00d880082db 0xf040b6401b8156)) (q (w 0x1b1432683cd079e 0xdc00b83770186 0x5c08181c4802f 0x1a7c1b083cf079a) (w 0x5e4e980370156 0xdbc1b682c912e5 0xf2400b416d86c2 0x11bc2a38964802f))) (q (q (w 0x16920e2c5af075e 0x79e1b086f112da 0x512122c9d30156 0x5160e1810d0bda) (w 0xdb4164894d12cd 0x70e055836106de 0x251448182a30919 0x1bf438b85f1049e)) (q (w 0x16842cc859d0aba 0x51423782f70386 0x2ac12280c3018e 0x7fa0e1c36113a6) (w 0x2554192819f0436 0x25e41bc87b70a96 0x118c2ae87a50a6a 0xb24309860d08f2))))) (q (q (q (q (w 0x129411d818109ae 0x51417b846f0386 0x274c05581b306c2 0x91406380c30192) (w 0x7d44b184da828b 0x16642ae871712f2 0x30c055897d0b42 0x6020cfc4cd018e)) (q (w 0x5140cf81c38586 0x2ac1b08245018e 0xa1c3aa414593a6 0xc2c2d781c508de) (w 0x13fc399861106de 0x1bc42cd89a70b4a 0x25720cfc0ab06c2 0x239436a876713de))) (q (q (w 0x1e0438b8379059e 0xa1c14285990dfa 0xd8400d824f06de 0x1b344e980ab0366) (w 0x1b1427286e3028a 0x30c34f8017006a 0xdc064868b018e 0x16bc16d86d4838b)) (q (w 0xdbc1b682cf11ca 0x156c37e877906f2 0x2ac34f83610aaa 0x40c30541ff8d9a) (w 0x1b543d383a705b6 0x7fc0e284a50a0a 0x67c05f80c90d16 0x274c055864d06c2)))) (q (q (q (w 0x139437181450d9a 0xdc00b80350d8a 0x10bc34541038d3e 0xe9c3a384670daa) (w 0x1b520cfc4cd041a 0xb3c34588e50f72 0x1e9417583790192 0x182c30685270e66)) (q (w 0x40c266819f0c26 0x139437181450d9a 0x1a7c01a83610d8a 0x5c4e980370156) (w 0x7d44b983e88207 0x1684399855d0b72 0x5b60a680ab02da 0x67e4e9897d006d))) (q (q (w 0x1bf42dc898b0ac5 0x5b40cf85990e66 0x53400b870b0d3e 0x274c01b80ab0206) (w 0xd8438580c70386 0x5c081814d0d3e 0x10144e980370156 0x3744e24017806a)) (q (w 0xee41e0826d0c9a 0x89c436403782c2 0x128412580571222 0x1f9c3c4894705ea) (w 0x26f42c2856d0c26 0x1c042b487330dea 0xbec12d85610aca 0x142c1e783cd052a)))))) (q (q (q (q (q (w 0x188c27785b30bd2 0xdc3458239020a 0x5841fc833b0586 0x27c05280ad0772) (w 0xd44e981b306c2 0xf0431c80170d3e 0x92432641038d8a 0x166437e88df0daa)) (q (w 0x9b41b082c306de 0x27b2082c1030c72 0xf3c1e68295021a 0x414345823906c2) (w 0x40e34f89d30206 0x1b8c3e6892f13cd 0xd442b487810bea 0x19342c4857f0fba))) (q (q (w 0x1a2c19d80cd05de 0x58401b82c307f2 0x27c05280ad0772 0x2fc1e0869f0366) (w 0xee4458403786ee 0x1b141b7859d0b0a 0xddc01b81610586 0x274c1b086c50206)) (q (w 0xf0431c8017006a 0x3744e040378792 0x1b8436a410384da 0x374082c04311aa) (w 0xb0c32683610206 0x15a4450868b0eda 0x18e44e986f10b5a 0x40e01b81e7006e)))) (q (q (q (w 0x41613681050225 0x1f5c17d88ef0b49 0x1b541ff82d50e36 0x16ac1838459045a) (w 0x1b8c4ee835107a6 0x3343268623020e 0x4143458239052a 0x5c333869f06c2)) (q (w 0xd41dc809f006e 0x40c05f82c302c2 0x4164e986390d8a 0x1bf41bc82d503c9) (w 0xd84161836f0b32 0x5a2083c0bf04da 0x112c0cb87750942 0x118c268854b0a6a))) (q (q (w 0xa142b4871708f2 0x16640be817f0506 0xdbc3b987710b42 0xee416182950472) (w 0x33406586c50d3e 0x6cc1b081070d16 0x18e400b803513a6 0x40e0828103006e)) (q (w 0xdd41b3883f0e21 0xe7406b410587be 0x1db43b481050162 0x16b42b488a10d16) (w 0x274c1ba83670de2 0x40c01b863907be 0x66161801881af 0x59c30f80650629))))) (q (q (q (q (w 0x1c443b682950032 0xdd41b3809f0ed2 0x6605f83df0d3e 0x248c05889b30d41) (w 0xf7c1ba83670e22 0x1db4161816a820b 0x6434f89d30366 0x643b481048033)) (q (w 0xa3c4c94019817e 0x40c00c80d6820b 0xd42028639006e 0x8e414a81388033) (w 0x35e1418136806f 0xd9c1e083a11191 0x6407a801706ea 0xd5a081c6c5006a))) (q (q (w 0x1b8a083c1570742 0xd9c0818107028a 0x3d400b869f06ea 0x5e32686c50032) (w 0x16740b68585012d 0xd84161836f0302 0x5341e4870b018e 0x269413441038156)) (q (w 0x274c34f8102820f 0xd42028019002e 0x5c2578034802f 0xd60b888008033) (w 0x40e0bc82c30e79 0x4360c782d70ea5 0x20ba09cc9e907cd 0xd8439a41458696)))) (q (q (q (w 0x5a6254877682cf 0x40e0bc82c30206 0x75a0b5c2b31225 0x27744f5416d8502) (w 0x1f1a0c0c1310c9a 0x1d7a0cfc0cd031e 0xec21441c388e2 0x13c42eb81dc8077)) (q (w 0x25720e2c1790aca 0x5b20f2c7810e2e 0x5b64d282690352 0x109c08380eb1029) (w 0xa240ab81a913ba 0xa540e2891c81d7 0x79e3a48784838b 0xa24145847d01d5))) (q (q (w 0x7fe4d2814681d7 0x1de404b898f0c01 0x83616183610fba 0x11dc2f286ff012d) (w 0x26a41e484d70fd6 0x1f1449384a90942 0x834308855b0b9a 0xb0c34f86db090a)) (q (w 0xd8408180a5015a 0xdd4075864c841b 0x108a075c3b90cce 0x16ac23d89c30666) (w 0x116c42a81d70252 0x3ac3b784d10262 0x3ae1dc84e50cce 0x137c1bc82d105b9)))))))) (q (q (q (q (q (q (q (w 0x22ac4aa84cf0782 0x1f2c30f821d10a6 0x14e44b881a100a6 0x263c31184630bd2) (w 0x14f42c085a50c16 0xa0c144859503e2 0x199c34f86db090a 0x29405682c302f2)) (q (w 0x83436281610772 0xd8408180ab0c72 0x9e4429412984aa 0x6240d487cb03ae) (w 0x25d416784630856 0xf042a286fd06f2 0x1f3c1fc85cf0b8e 0x112c22d84970922))) (q (q (w 0x1b6c075812909a2 0xb0c0bc86670d3e 0x139405280ad013e 0x83436281610772) (w 0xd8408180ab0c72 0xa5426f40eb8826 0x12844a3896905ba 0x1f143f385b30bd2)) (q (w 0x263c2e587790c46 0x160430585590ab6 0xa242ca824d03e2 0x5e4333869f0506) (w 0x104c1b081030586 0x1dbc0c041298472 0x1214075868b0252 0x5841dc84e5013e)))) (q (q (q (w 0x2ac31c820d0d8a 0xbba075c3610206 0x1bf43ee837911a6 0xb5449385c70b9a) (w 0xee40b080eb0daa 0x18e410686c509ca 0xd8416181030156 0x12bc33e8677080a)) (q (w 0x151437e897481d7 0x1e1c20541298c46 0x111420f86988303 0x1ff42ab87c2841b) (w 0x1bc2116c2930316 0x1dac37e856f04ae 0x265c12687990aaa 0x88c1b0819f08c6))) (q (q (w 0x916116823902f2 0xdec237887f0b51 0x188c0678889068e 0xf2405588b506c2) (w 0x16944ba42498756 0x1e944ba42578a7a 0x9a6309860d0a8a 0x135c105c4710415)) (q (w 0xa1c14284a104d2 0x95c37a8595081a 0xda41d683ab0492 0x834122822306c2) (w 0x29445a83c902f2 0x7c43af420d815a 0x1dc04282ac848b 0x13c4241856d036e))))) (q (q (q (q (w 0x62c3e685650e02 0x13d44cb850f08e2 0x1de14a822308c6 0x2160a6805510d1) (w 0x13420dbc14d1009 0x92614481d708c2 0x20520d4c1a909d1 0xb342128423035a)) (q (w 0x59e106816684af 0x1bc44b78239019d 0xb5c39986fd06d6 0x111c3a885b90b6e) (w 0xf2405588b506c2 0x263c04b88fe841b 0x9a61b483ad0756 0x25fc13cc0490fe1))) (q (q (w 0xf9c1e383c31226 0x1ea42df826906d6 0x17b42f785f50e66 0xa06052834906c2) (w 0x16242bf81730251 0x9a4237865305f6 0x21e424783ad0756 0x88c1b08281041a)) (q (w 0x4a60b38349116a 0x4a422287570c09 0x1bca094c2230792 0x59e19f832908de) (w 0x17220b9c21b132d 0x11ac236420d8fbe 0x6e612581b884d3 0x1f62140c0b51015)))) (q (q (q (w 0x40c20241e783ce 0x12bc1b0867d0cee 0x1dac3c2824e8207 0xaa42b6856f0e2e) (w 0xa54391824e858f 0xb8c214424f8472 0x95c03886a1035a 0x37408f81a902da)) (q (w 0x1c621e864d0cce 0x584098813706ea 0xee414180ab0c72 0x19dc37181290d8a) (w 0x4320b6c4b7013e 0xd8403b810d819a 0x150a03bc22302ce 0xb5423481b9031a))) (q (q (w 0x1dc345816d0daa 0x91c1258287050a 0x19dc111869f0db6 0x29405680eb0dc6) (w 0x1de257867d0206 0xee40988071026d 0x6a2038c4b702c2 0x1934055863901ba)) (q (w 0x199c1ba80710512 0x18e409486c5013e 0x1c633b86e30156 0xbd447883451311) (w 0x17c4021836b05e2 0x26ec38b87330f52 0x15c42b981130c46 0x2fc066856d0ade)))))) (q (q (q (q (q (w 0x8e414a886d0552 0x104c038868b04ee 0x27c34f86db06c2 0x88c0b38077014a) (w 0x1b8c09486c502c2 0x2ac31c867701d6 0x1c6257867d0206 0x33a081c2b70b89)) (q (w 0x110413440cf8156 0x4de0bc81dc8253 0x23c20b6c2b51311 0x11140b641ad8c0a) (w 0x6e602a88b682db 0x13ea0dac3a90369 0x13c15041dd874a 0x22a448242479112))) (q (q (w 0x14407f42578792 0x9d447642698296 0x269441a87e8856b 0xb5e284851c856f) (w 0x1d7a0f3c1e70555 0x12a43a942db899a 0x265a171c0c91136 0x7ae11687fd03d6)) (q (w 0x121a106c20d037d 0x8b60a7834f0e6e 0x24ba175c05f0229 0x1b8c36a85950ba6) (w 0x1dc07580710586 0x1c6257867d0cee 0x1bd438b88030819 0x1b3203bc53d0a76)))) (q (q (q (w 0x1c625d84af00e2 0x1c2075c20304fd 0x175c34d4071896e 0x80e2d685a90ad2) (w 0x1532185c5f10ac9 0x1c2186c21f0436 0x5e25786db002e 0x2282038c2a5104d)) (q (w 0xac0d04315817e 0xa1c0fc81d30a6a 0x5c3ae402b850a 0xc963fb83ea8643) (w 0xca602a834910d1 0xfaa0b7c16f04cd 0x5cc156432b8f22 0x272a0b9c9550556))) (q (q (w 0x1be4046416f82de 0x51a091c123027a 0xf4070413d80fa 0xa2201ec435066a) (w 0x87c4aa41a98352 0xcd615e80e08667 0x48e03381570245 0xcce1558333055d)) (q (w 0x5cc19981cf132d 0x94c0ed82ae82e7 0x87c12741cf850e 0x58c45541db850e) (w 0xd1e11081be8667 0x6fa1a7c2cd0855 0x13c42ba8351918a 0x88c07e85230a4a))))) (q (q (q (q (w 0xaac148885286af 0x1541ab437b855e 0x15dc2a2835086af 0x1fcc1bb83ea86a3) (w 0xd5c1a885890b86 0x1541a4814d0446 0x13bc28980ae86af 0x5544d140af916a)) (q (w 0xe76255824c86fb 0xe7e14d818b0f85 0x24d21d0c0790119 0x8e449a43a58e46) (w 0xf0e41082f2875f 0x1d4c12e84a71149 0x7360e68428879f 0xb8e17184ab079d))) (q (q (w 0x23ea1e7c1911079 0x32417143ef847e 0xab2171c19105aa 0x14c1a34215842a) (w 0x85614b8214868f 0xabc155821f0209 0xfc602c8112820b 0xcaa025c04b1039)) (q (w 0xaba195c7170dfa 0x7f416e43f3843a 0x32c4af41fd89ae 0xb3c1bb81cc85bb) (w 0xfd625083a6839b 0xdf20dbc357036d 0x1722108c64d0422 0x13c41a482230cc6)))) (q (q (q (w 0x241a1abc5f10b0a 0x17b43e582ef0ba2 0xfe61a4853d0b02 0xe22205c5950e89) (w 0x12ac3bb4415872a 0x107e0bc82c30d3a 0xe1c14683c109b9 0x12bc36f426184c2)) (q (w 0x1e8c1b6442f8db6 0x111605580f88883 0x1b920c5c18b1291 0x2052223c6c709ce) (w 0x99c23d83810b3e 0x1cf21c0c4250852 0x3fa0bbc177058a 0xc8435b42c58052))) (q (q (w 0x118637a870c88b7 0x1932232c2c30e19 0x2c174446b87ae 0x11bc26e446d865a) (w 0x4407c44838796 0x13b4268448781fa 0xa400a8102891f 0x3e407f837106da)) (q (w 0x125e15e83828923 0x11262a685e30891 0x99a24cc4af0d61 0x20a220ac4150042) (w 0x129c49b44ad8736 0x12bc33544bb883e 0x247442e83ce899b 0x134e2668666879f))))))) (q (q (q (q (q (q (w 0xc7e18f82d305dd 0x8e405280ad0005 0x137e05288be8007 0xba2274c3c110e9) (w 0xcc32844ef865a 0x14164e6890689f7 0x210a283c0ab0975 0xfda284c14d0446)) (q (w 0x86c49c430f861e 0x10263bd84088a17 0xada266c4cd0d41 0xe441c142b781de) (w 0x624215858c8a1f 0xf5c28786a08a27 0x14a626982bd0c7a 0x14c61c980df0efd))) (q (q (w 0xe242a1c3950d41 0x164438c84d3057a 0xc0c2948593029a 0xdd426982fd05fe) (w 0x13460d484d08a53 0xcd22a1c5430b21 0x20ec0f24335886a 0x9bc19a858d0ece)) (q (w 0x13ea0f2c71709a6 0x1fcc10480fd0146 0x88c37580550652 0x15143d481e50802) (w 0x170c2db85bb0a4e 0x164c2a7834907d6 0xe2439f83c1071a 0x95431e80ef0716)))) (q (q (q (w 0xbfc15e83030562 0x14a41ba84d305fa 0x1d9c233851283cb 0x134c15e874b100e) (w 0xa54156856d0e2e 0xf043df838a8413 0xab42b885210412 0x14a426982bd0446)) (q (w 0xca60f2858b052a 0x195c12d804707dd 0x14843d880fd090e 0x1c1425a800e866b) (w 0x125c05f838d0a9e 0x134c15e83c10716 0x7942c582950a52 0x163421a8422801f))) (q (q (w 0xaf426e876708ce 0x2fc19a43ef89a6 0xe443e88592866b 0x18442df83350712) (w 0x87c10d83ef0c1a 0xca4200800f0412 0xc140f2858b052a 0xbfc15e83030562)) (q (w 0x1a8429484d305fa 0xbfc17e8543001f 0x1c641c484d30606 0xaf4181800f0b22) (w 0xdd426982fd05fe 0x796259854e801f 0xd840dc8811126d 0x15e400b85508413))))) (q (q (q (q (w 0xc0c17e82ff001e 0x79635081e509a6 0x1a92158c3d51181 0x1cc2182c3ff12c2) (w 0x6fa194c7330dea 0x88c48343358a02 0x24c198808a87df 0xf1c19e87248117)) (q (w 0x66416b80fc8663 0xbc07e42d7808e 0xec0d743c7808e 0xeec1d980068077) (w 0xeee16f84c88767 0x100627384370995 0xdbc14184a70811 0x102639986f51262))) (q (q (w 0xfe0e4803f0361 0x152a0e4c4af0809 0xe22211c21510be 0x1bb42d3443781b2) (w 0x20ac1bf448787d6 0xdfe06486fd0982 0x21ca20cc84f0831 0x39c24b44c186b6)) (q (w 0x1cea073c38701da 0x24da24bc5690baa 0x78e39986f503c6 0xac428784ef07f5) (w 0xe2158c39107aa 0xb641784039866e 0x184c24b860c866f 0x48409643d589b2)))) (q (q (q (w 0x13402384f4825b 0xe060d2838087f7 0x255a24bc3951199 0x132623487810e2e) (w 0x129c1c182cf082d 0x13be1608812882f 0xe820fec1fd09b5 0xb40ce43a180b2)) (q (w 0xada26dc2ef05ea 0xcf41f342b782aa 0x3a413344fb8796 0xb3c1e087ae84cf) (w 0x17b2280c389070e 0xa5428c446188c2 0xb3610782cc8a1f 0x118623484610915))) (q (q (w 0x8e01183130575 0xaee33c82750c75 0xe22189c3c90655 0x1a72195c8b91102) (w 0xb34212448b894e 0x7960f2856a859b 0x18ba289c2e51305 0x1f5a28cc62d002e)) (q (w 0x36c1f845038a06 0x96c360825c81b7 0x3a44a7858684bb 0xba41c443f18ec2) (w 0x116a294c76111aa 0xf6c24b445b895e 0xa060af828087b7 0x922199c3b90665)))))) (q (q (q (q (q (w 0x10fc2244249877e 0xcc61688330887f 0x24b2194c2c30651 0x2b40bb44499172) (w 0xb5e06282d682ef 0xa00dc2b30035 0x2ac2044003916a 0x23410280828567)) (q (w 0x2ac33f40838126 0x1c0f242058c76 0xbec1e681fc8813 0xd720fec9870bd2) (w 0x3144db435d89ce 0x25421e6c0ff01fa 0x26dc49d44978686 0xf3402680470542))) (q (q (w 0xf5c187871e879b 0x139e21f8488861f 0x51c19c820f0901 0x572107c0ed05c2) (w 0xacc28f415d823e 0x35e1d480d68673 0x193a240c0190d71 0x12ac34e454387ae)) (q (w 0x151e05583ff113a 0x3de02880f71059 0x52407b81630c41 0xf444d5454b8156) (w 0x1ae41fb832f07fa 0x24dc1b883610752 0x40c1fd8336865f 0xd8c1b2831f0b1e)))) (q (q (q (w 0x8bc0358082863f 0xba4077855f0df2 0x237c35c82b10a52 0x172c232844d063e) (w 0x167437e87810b0a 0x1b7c030832f0b32 0x131c25f84c50d46 0x1b3c21a86d707fe)) (q (w 0x10ec372854b0156 0x12cc35884b10bfe 0x3da035c0050eb2 0x1ac31080838296) (w 0x10ec37284b10bfe 0x12cc35887590156 0x3e415286fa80d7 0x15a4293855d0e26))) (q (q (w 0x20c310832f0b42 0x3a07bc54b0156 0x1314158876107e2 0x1b942638435097e) (w 0x1cac46f40f98876 0x3e435c42e986c2 0x3dc34682e900d6 0x5fc05584c50a96)) (q (w 0x1b5c21d86e50a8e 0x1ac425f85ff086a 0x1d6425886cf0966 0x3de39f864e80d7) (w 0x120403580f9817e 0x1ae25986b10dbe 0x12cc35886df0901 0xc7c195877c863f))))) (q (q (q (w 0x18ec2638435098a 0x804007431f80d6 0x131c26280d901c6 0x1ac31d843b0dca) (w 0x1ac436f8481063e 0x354327406b8966 0x58406ac11d13ca 0x2ac10282bb0736)) (q (w 0x1ac43ac871d013e 0x35218fc6790966 0x1a3206ac39b04ea 0x147407487011142) (w 0x16c03080fb0aa2 0x5c434e432b8086 0x104c12a8239007e 0x3bc327432f87fe))) (q (q (w 0xcac197868d066f 0x132c22380830c42 0xe44367806b07be 0x12c42ff82e90d72) (w 0x35431d84b30d62 0x150c46840838eb2 0x104c04184c30562 0x17fc17486b90722)) (w 0x20e25986b10962 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759928510736227634058669236230),(3,119860593524869),(4,1035946675980648595),(5,119860593524871),(6,119860593524883),(7,968354193227153521),(11,16979255381),(12,92915846799445),(13,51177306289150288878322039418528088070),(15,8560118009301034123397),(16,1121523314164293729),(17,14228693133),(21,262474118261465293877613486089),(26,11363937490076401287193),(27,3468379745757912539158),(28,15436669071),(29,8560329690579020873879),(30,9187518997881305768087),(31,4706088545755186001186284773867656),(34,10330424401798990340103),(37,10330415394599735599109),(53,1135044010933231785),(56,11363748326797423681556),(58,8191075032088661450767),(59,10957820895027448496164),(65,41875732744340259960343555553200619540),(66,3579091732647842619412),(67,8191210140077684605070),(69,7637744768020833730696),(75,1477234009930588228),(76,12544200348019135275027),(87,3099161102320341663748),(89,65288783476248604704972947),(92,65288783476248604302254213),(103,3136189716049103593478),(107,720657313635737661),(109,55616491376532992417734791),(112,1044962120432017577),(115,8191327264454925869188),(117,67102098400679855119319182),(123,1135044010396278934),(124,1135044010396278807),(129,32039670540121858879045636),(130,122113314206249756794478624),(131,6752283041383941660822),(132,762659319474213650280250245124),(134,3210102794234831904775),(145,68007944116079295816859781),(148,279808000370424893023302664236),(150,6936818032816711434380),(154,8228238752157246062732),(155,108209781791927237838544937),(156,30528956037008634526974032),(158,67103020796430335752716433),(162,1477234008655208465),(174,68010268423846432108322958),(179,62128246087728),(180,30528513261094473547677716),(181,32039855016569794759639046),(182,15054263590886797008958),(183,828762948294140054),(185,14906410425567597207584),(187,3136315816840482070533),(192,34156213174254881670037540),(195,131957435982015),(197,2150098843603716459575852614696964),(198,2150190453584585897409895756611588),(201,14647012062339038109700),(203,1396172513025081391),(205,262460819745340580137078677510),(206,12027736550504854511622),(207,28412966863738020437499911),(208,10847144912193109417990),(212,76473081337668294872916118),(214,111225344801104339703185456),(215,8560329690579020873862),(216,574473698252265855907775185030),(218,8153924806872417345577),(219,34155733464315227883773977),(220,10330568524684251570196),(224,2287643989510319243286),(225,2292187139941215097370564656316460),(226,463926290647785513),(228,2072676),(229,2064436),(230,767592950577297070781524009010),(231,11807303344999421444116),(233,1769972931565568044),(234,138552894759063),(235,102266259734690),(237,508936998019768340),(238,32040076422542922489626690),(239,1657386792661942317),(240,10773348932546904498180),(241,1032552009146117663328416858132),(242,131951194325124),(243,3468267142023198539796),(244,1121500773102117017),(245,402913099930017104501879787373371544715268),(246,633901773527669423098173849748),(250,11363649242107861958661),(254,8276168938333729681868740755030082),(255,549700692145365843807275499662),(256,8302007711855222661253),(257,12654930343813439741990),(258,1135006072345108501),(260,30528587061574419771236372),(261,279808000481105357465559973932),(262,34155733378734739530481672),(263,39881505377466680951602715807198593159),(264,5132063720829662184311000338170001),(266,175925014896672),(274,508966136084504593),(278,508960090381336593),(279,138553096519884),(282,72845455256526777146785932),(288,1396163717401862163),(290,433311053604868139712348897324),(291,17614238568164229386743444048581828614),(292,9445872489157440684194),(295,270246217769156628),(299,616563963479319867583623577648),(302,767611684168060962188527058950),(304,945851479941218434641363648622),(307,968375087236694163),(308,153933305774097),(316,12101573072442370629639),(317,210013029638203),(318,11363577188362718978073),(319,67102098387169056237207694),(320,990895282383364229),(324,139100905914530),(332,210013029621815),(336,1842008532686258180),(344,77380439969836598321340576),(345,8458398706495535794414775813185561),(346,9445854489604955381913),(347,67103315912816914985115793),(348,1013422626436186257),(349,1135044007710490648),(350,896305396087570564),(354,10330320810210863775751),(355,3468267142023198670868),(358,8855482117501553729702),(363,3800277004653611393031),(365,304565289076457720656460890156),(366,14647106643980540108804),(369,463918594066292761),(371,16912752793),(372,3800421139085556629524),(373,65287897906426778783719557),(381,15053020595190753755202),(382,923326993851793540),(383,932334193106534532),(385,986377388634980484),(386,13209309965288424726560),(389,3023159),(390,1842034377115516977),(391,77379554463065167250063519),(393,15238595925285077114912),(394,170434436194357),(398,180326282944580),(399,9298280533162021158933),(400,2072663),(402,34156213124710336557350944),(403,108211847827261846859669536),(404,1878056576125411364),(408,436896997912608790),(409,1139543211977195665),(410,14508622630536774728990728),(411,138552895004823),(412,5699991000398908616757949638287385),(419,162730472669201),(423,8855477600157494001830),(424,130868175544350745624223752),(425,1117016417277452433),(427,15680241424942858838024),(430,75264524615085071063580817),(445,14906410421716219404320),(446,76472675441733133778714769),(447,124830151204843860328374297),(448,72846340961482432291725481),(462,1387154318989631524),(463,1396146124611772457),(464,62870046294220767264604295),(466,30527664611779644701933609),(467,1720442135448969310),(471,11363649245956488470569),(472,1121528813467279513),(473,121510330744965),(477,1040455223477985487),(481,2951794321361308139528),(483,1261029338288168967),(486,123622995615119366364069913),(487,31133566489226846711226409),(490,4501501006573151379494),(493,1121516718168203417),(503,1657386792662081577),(505,1441184869127626784),(506,1720437186975522910),(508,8438054357573125825351774252695593),(509,1787965337627672585),(512,9187564042126735638712),(514,16980574308),(516,8855419053362740609158),(517,30527885972708529082277920),(522,616563962963130836376729337953),(523,108207052182773762571952211),(524,108205871442498523329519714),(525,3726656681889508229128),(527,3726683702385613021204),(529,53171270007003704406999210261228101664),(535,107),(539,972895730300821651),(543,4021840609816753848364),(544,102770058275970783923052564),(545,195720251220053),(546,10330559516384881221654),(547,1157563659410341984),(548,69521204589642911155667092),(552,1639371844329504812),(553,33551491928950896100589612),(554,9335137996365947764900),(557,2072790),(560,4169450606049742061616),(561,1823994134176776196),(562,1603340847884836949),(565,136354543165655),(566,1035947775090065607),(572,1769950938648330244),(576,1135024765183803477),(577,1720437186572705854),(579,29319919473851127208026134),(581,30528439411059537521967124),(583,76473708756679523212951740),(584,56497869158019043824780075127055523860),(587,1585320400853245984),(588,16711843924),(589,86871619936289),(590,1121523316177813670),(591,15975263202941212065817),(598,9187564043226247004313),(605,12544240880417660805140),(608,72845344585069535083765900),(612,1860048775423770686),(614,89619996655748),(616,5192923327529852774867304614977686),(617,163),(618,130568157919433757775233056),(621,99143944944950097314693188),(623,14647097636781151133702),(627,7464206541841842960501515414257708),(628,118761684983879),(631,1531277205324841037),(632,3481897),(633,33853944744784538091667500),(634,1787965337157812228),(635,29319919527889374464344072),(636,14499618272979467206722),(637,193520556802127),(638,968374535400382488),(639,3514711),(640,65289927034734946329821192),(641,4501428940184564056119),(642,4169459609947844509728),(643,12544240880417660805145),(644,34155733257130951447838728),(645,18777495539305540421248370225539375108),(647,1441205210763829265),(648,3481873),(649,1044962121572868231),(650,2629943),(651,3252503),(652,1139528367697231896),(653,3350807),(656,3449113),(658,3514649),(659,3547417),(662,14942340130748496445506),(663,3252517),(664,1013428126947205273),(665,3350821),(667,3252519),(671,3449129),(672,1261030437799796756),(673,138553566421207),(674,3547433),(676,1783483730447679532),(677,5111724341801332954451249849376790),(678,1842030525603495980),(680,138548264091780),(686,3547445),(689,1540284404713824326),(692,3547447),(699,3547457),(706,3481929),(711,14610298737421724516418),(714,15385039458423552778281),(723,1261030437799796758),(725,136354073264332),(735,3514721),(736,7047444454062500708488),(740,1477242806694608904),(741,3481957),(746,3449191),(747,3481959),(750,1720545485649223727),(755,1265562078530797588),(760,3481969),(761,27808430103891370167140360),(765,15384967400829514850324),(766,210013231210558),(767,138553766617157),(769,1441214007192395808),(772,139102919516319),(779,10805780496),(785,15089819494550180372486),(786,3023129),(789,118208171507859),(794,15237433991081979469849),(800,118207768879236),(802,10805780576),(808,25994340335139282386731012),(810,436899197338763296),(812,1531277205727518788),(813,1585320401255964704),(814,13208332681418425950249),(815,1117015317564457119),(816,1612350795918647366),(818,119311306506264),(823,10293760624173689438274),(829,12101519022650443505689),(832,1589822349669490710),(839,1117010915759415428),(841,210013029539887),(843,126451421151299),(846,30528992813381748808515604),(848,136349240836228),(858,3579091732649654616072),(878,1842030525804879918),(884,1540287703718486098),(888,1540282755446382614),(890,3416421),(891,34156213174253781957345348),(893,11363577188362450542617),(894,3383639),(896,3383607),(897,2547993),(898,25691961310803128658108438),(900,1720442135448969278),(901,28412966877236173258014740),(902,1603340847884836932),(903,436896998315450390),(906,1531274456680013844),(907,3383679),(909,463918595878543422),(910,181),(911,77379554463065167451390111),(915,1603336998922854436),(916,4058720597062372016160),(921,3416405),(926,25692699239112873404039188),(927,1121520016703086742),(928,101167351906367),(929,29319845709414273399390228),(933,495447640218402848),(934,175925551824928),(935,8191070525740457050254),(940,2039860),(941,16980574292),(942,2072660),(943,262470492037476332793191841836),(945,3800466176181476450345),(946,59847953106111429574983815),(947,1720437186975481918),(948,16644317337),(949,3416373),(960,3383655),(961,7748142940296344128765738736795692),(962,210013029646387),(966,270246217769025556),(967,1445688469291941908),(969,170427993702438),(970,1612356294147891270),(971,30527590802285351592599560),(972,34155880916661281571020838),(973,1616859344019447902),(975,25691961333321128002977817),(980,3449161),(981,3579082725450534092808),(982,1531274456948449348),(983,3579091732649788833800),(985,3137847),(986,4501428926438655279142),(993,1396149973036736550),(997,10920927384338698674214),(998,170427993727014),(999,13134568224770857803817),(1001,16711352344),(1002,3579091739246321958944),(1004,2287666510258040471572),(1005,1585329197751697433),(1006,3514697),(1008,1950076232515354632),(1009,986407080079646870),(1010,1531279404817883156),(1011,1531279404817883218),(1014,3579082725450534387744),(1015,1531305793096949828),(1018,8117414171977224282252),(1021,2531609),(1022,10920981453922841731110),(1023,9445746396066469306528),(1024,11363577184513824161817),(1030,29319845686869884097691656),(1031,18135842874288826065534996),(1035,7969822190145161576581),(1036,16913473636),(1037,138555175903301),(1038,10330415389651463372805),(1039,10920927384338228887560),(1041,10920927384338228887577),(1042,12138412493203059294216),(1048,828762946817564807),(1049,138550747275415),(1052,1612349146651205670),(1056,12544168821175563223049),(1058,14094897793815267631136),(1059,1585320401457242144),(1060,968378385771577503),(1061,972895727079120967),(1062,210014103388219),(1064,76473450268042321884119185),(1065,1819512527466668073),(1067,2287666498711490576404),(1068,139104865722574),(1069,886432171481282684980134993958),(1070,2941239),(1071,14942340134597927993410),(1072,14610298741271156064322),(1073,180333262176264),(1075,122060220317767),(1076,29319919473846178935898120),(1077,1040450275608019079),(1079,8117490733720645304465),(1080,62870636662092569238446220),(1083,3456759802610970293228846808983953707041439748),(1084,1657386792661942313),(1085,1585320401456857105),(1089,123709487833241),(1090,7969961814377993674887),(1091,1002765588071216758497387053122),(1092,123314344747336099095494722),(1093,7969822189595405721735),(1094,1612350795918622799),(1095,34156213124709237045723168),(1096,30528956027997586645581844),(1097,1121527164670107745),(1098,6789122479188201316485),(1099,1121527164602982497),(1100,1720437186371412047),(1103,12617964804669589348377),(1104,170427993726998),(1105,233650919079944),(1107,27808430103891370167156756),(1113,1950091627557437460),(1114,67),(1116,118761685901462),(1118,2287666511357552099350),(1121,8191327264457945768071),(1123,26297162157935633918795784),(1125,202317723713553),(1127,8892253978219376681096),(1128,1035949974583173326),(1131,175933739221052),(1132,7969822186296669437985),(1133,262474118076966323544475885574),(1136,8117490718327079862417),(1137,13134545706772720951337),(1139,1603336999258464292),(1140,1720497661390233703),(1141,193520556802065),(1146,7464206539726222821214110997905474),(1147,136349710721158),(1154,4169459609949992108080),(1155,1657386792662081584),(1156,1720435537305329726),(1159,1044962121572753543),(1162,11437373172956055117849),(1163,13134536681430517702697),(1164,10920927384338698674184),(1165,968375087236694169),(1166,11437445230550093045801),(1167,1657386792192319536),(1170,65289927187904618030112904),(1171,13134545706773861802025),(1172,1441205211233648665),(1173,999917328065290399),(1176,15384967400829514850329),(1179,1531279404348096532),(1182,15385039467769401614361),(1183,262463237744567271133242507268),(1184,1333121018059104264),(1185,25636487227),(1189,1657386792527724585),(1193,262474118076930293647676858374),(1194,222108462866476),(1196,58488303714312155546491362517404975136),(1197,1612356293946564646),(1205,1878056575789867028),(1206,1878056575655624724),(1211,210014909087799),(1212,1387164214124453908),(1213,12544240880419607060505),(1216,945894395664112099661947134046),(1218,1387137825308483604),(1223,1477228511097069575),(1227,1819512527668027438),(1228,1603338098971279396),(1230,9445872506202152616098),(1232,53199193144132843315757192),(1236,1387164214124494893),(1239,1040435979876753577),(1240,11474266673747723493398),(1244,1720442135448633391),(1251,1134991228737208452),(1253,6789226072425796722838),(1255,1474612),(1257,52),(1258,136349105725449),(1265,9187564039927108141225),(1274,1932099771653857362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569962,get4 s2569962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4406ac2e90d71 0x12cc35884b10bfe 0x35606a86b085d3 0x111c2a581610c75) (w 0x12cc358875907be 0x1a3414a87048657 0xad4265863b04de 0x20c0a482e90656)) (q (w 0x1ac425887590bfe 0xc7c33c806b0966 0x3c012803e8107 0x17fc06a80e501c6) (w 0xe6c1d881010dca 0x1ac4258863b0576 0xc7c33c806b0966 0x3e041809b0826))) (q (q (w 0xfe20983370361 0xc3c15887ff045d 0x130c13780f302ae 0x17fc17480d5007e) (w 0x1ac25986b10962 0x7401280f50826 0x3c07a80bd000a 0x12cc38e80830136)) (q (w 0x4ca002c31f0cf2 0xea402180670246 0xdc414180fb0c42 0x14940a4814b01ce) (w 0x1c143278733127a 0xa542a185610ace 0x12c4367866b1142 0x1d641c884b30d62)))) (q (q (q (w 0x26bc4f182cc801f 0x3c346826f034a 0x17fc03583910776 0x3e25986b10962) (w 0x1bf41bf81cd113d 0x8e42d085990ad2 0xf41b0868d126e 0x1b3c3ac800f0d72)) (q (w 0x1ac25986b10962 0xc544b58560801f 0x1ac425886cf0eb2 0xf4346401d8966) (w 0x154200ec6b9003a 0x7407180d90402 0x3c31d82bb0736 0x19e418f80050dae))) (q (q (w 0x1b7c00c400581ee 0x12cc3588679001f 0x1202002c0050d72 0x12cc358800501f2) (w 0x1d32002c6790dbe 0x1b3a00cc14b044e 0x624167849d0f2e 0xe7c3e68379132e)) (q (w 0x14c36f87010dfa 0x246440c401d8442 0x14c110801d0a76 0x1d641b083c1000a) (w 0x5cc1ae86e4803b 0x1b7c2b68151076e 0xde2012c62107be 0x9437e871702da))))) (q (q (q (q (w 0x3d414a86d7003a 0x8bc183815b0736 0x118c32783d307b2 0xf040cf80cb0542) (w 0x5dc35182dd0a56 0x141b087590472 0xb5410186e8803b 0xda012c3610322)) (q (w 0x143ac8025003a 0x1ac200ec2950782 0x7600e80258966 0x4fc14188d7011d) (w 0x1bc15c83b7026a 0x52c117862106b2 0xf4c1ec809f0292 0x147432781b901fa))) (q (q (w 0x32402a86350ada 0xf0414a801d0c76 0x7743f3401d800a 0xd8435186df0d9e) (w 0x9ec0bd818a806f 0x9040df81bd035a 0x151438b85f50552 0x1f7422785770ad2)) (q (w 0xbd411285890afe 0x12c436785ff0836 0xa5435186df069a 0x1b3a01ec22100a6) (w 0x10041fb86d7036a 0xf43728447095a 0x141ef864f02b6 0x12cc358839b003a)))) (q (q (q (w 0x222c0598550807b 0x18840b280b90c9e 0xf61cd8273007a 0x3243ac89b11229) (w 0x1c9c228403f852a 0x13c44d487cf03d6 0x1dac37a85950652 0x1a8c36f85610aca)) (q (w 0x1ae16181790472 0x160402188630851 0x165408b8115098e 0x1f344cb80bf0312) (w 0x178c035839f1142 0x27c052862308c6 0xf3c16186d70e7a 0x5dc0ad881902f2))) (q (q (w 0x19fc11c810d0c9e 0xd8401f863b007a 0xa5400286a30dbe 0x6ac13f403d804a) (w 0x6bc01d849d00f2 0x5240a582cf0c42 0x149427f80fd113e 0xee21680c904aa)) (q (w 0x624212846712ed 0x184412d825f094a 0xa54216803b0ace 0x239a01dc64f0192) (w 0x5d429e803f8dea 0x12a411f818b1282 0xda035c25b04be 0x1f9c33d86f10612)))))) (q (q (q (q (q (w 0x159c399858509fe 0xb4403585610aca 0x82446380a90146 0x1b5c01d86cf0bfe) (w 0x324171805506c2 0xe6c1cb863b0d62 0x1a8c36f8295007a 0x7400281b307be)) (q (w 0x193c06f873e803b 0x7600e86b8806f 0xee0ea88330d1a 0x46a00ec0370039) (w 0x205c4e382711062 0x1a340b08271022e 0x7601d839b003a 0x107c2d084a9093d))) (q (q (w 0xde05581790a0e 0x7431d80050eb2 0x7625880250d9e 0xaa201dc1690e79) (w 0x14b43c18997043a 0x242438d85fd08ea 0x7a4327403d8792 0x170c189406b851a)) (q (w 0x211a03cc51d0a4e 0x21042b140838792 0x16e42db87330dfa 0x1b9a041c3610106) (w 0x20c07f408f803a 0x1e604786c700f2 0x1b1a041c4b10dcd 0x1e4a04dc08f0792)))) (q (q (q (w 0x129426785690316 0x32c2b185030b5a 0x1c5c0b640a38e1e 0x1f9c09c85990686) (w 0xa8405182d11112 0xa541b0817b02ea 0x28e38780cb019a 0x4e4305834303f9)) (q (w 0x2ce1b088890652 0x13c0dd81890851 0xb3c16880b30542 0x28c38780cb019a) (w 0x1694250803e809f 0x1dc02785630a06 0xa5436785ff0146 0x1b1c35186df0106))) (q (q (w 0x10c42428679011e 0xfe36b809b0dce 0x4e403b8247037d 0x59c36785ff0146) (w 0x334065834904ae 0x88c1e4870f052a 0x1b1c1b086a30dbe 0x1b5c3738679011e)) (q (w 0x1b1a01fc03f0dca 0xfc16a808f0ec6 0x26c385403f8cf2 0x1b1c31d8205029a) (w 0x13e0e58243011e 0x196c3c1828707e5 0x16b42bb8331042a 0x13fc30886fd0b6e))))) (q (q (q (q (w 0x1bc42d2873309de 0xaa203bc3610792 0x225c367406b80d6 0x7ec36b84670f96) (w 0xa944cb803d1212 0xd8435186df00d6 0x72c01f868d0dce 0xf604786c70cf2)) (q (w 0xf4349821d0f05 0x19e435186df0a5a 0xf604786c70792 0x25a035c81b0cb1) (w 0x1dc035803d1036 0x1ccc2c2861109de 0x16a427f85770a8a 0xf2437885ad0b4a))) (q (q (w 0x1b1c1b086a30dbe 0x1b9c33c81cb011e 0xa4412898e807b 0x5e401d80cf005e) (w 0xd8425886cf0bfe 0x19e40e5803f0dce 0xeac0b5403d807a 0x1ccc1b7871500f2)) (q (w 0x3fc06180c70a3e 0x814027814d00aa 0xd8436f803d0c76 0x72c121808f0d8e) (w 0x1ccc1fc403d8cf2 0x3c01e403f8586 0xf60ac80da801f 0xdb41b1836502d5)))) (q (q (q (w 0xd94277404f86e2 0x1de02a84f680d7 0x1fb203cc2cb06e5 0x8d2041c33d05a6) (w 0x8c0f7408f80da 0x25e05a82ea8047 0x107204dc14f10f5 0xc5a051c1f303ee)) (q (w 0x792059c35b08b2 0x1e541d340b990d6 0x31e071886a8187 0x32635c800f0d61) (w 0x32e0ca829b0f85 0x33607880e903c9 0x108c3af833d0109 0x9f2042c14d042a))) (q (q (w 0x125c32d8085050a 0x1dac2ba85c3130a 0x3fc28f85250a4e 0x21602a814d0156) (w 0x33e10a899706f5 0x109206ac01d0d8d 0x10d413180e1030e 0x36e34681a504de)) (q (w 0x26e2073c85f02e5 0x24dc4cb89550946 0x1dac399893112f2 0x217c2b6856f0e2e) (w 0xd243a183ad01ce 0x118a078c14d0586 0x1ccc0b9893706ca 0x16e4023804d0aee))))))) (q (q (q (q (q (q (w 0x3c41f586b50b86 0x3c6161814d0692 0x1a3206dc4af01b5 0xd442c440f3895e) (w 0x3de029814f028a 0x72007c017001d 0x27d42ad40f9895e 0x2e606680b881fb)) (q (w 0xfaa066c4af0dc9 0xd5c19a83770b7a 0x5e41a48055036e 0x53411186cf0d72) (w 0x19e2080c9cf095e 0x6fa086c6730642 0x180c15687fd0056 0x88c0bc856f0a7a))) (q (q (w 0x48e25984988057 0x2b40914135814a 0x88c161840a8273 0x11c4430874a827f) (w 0x51645a844d12aa 0x265c0a282c3081d 0x13d4057813f050e 0x88c0bc88b508c6)) (q (w 0x126209fc139026a 0x8320a2c4b30586 0x18c411181790092 0x1bd409f814502a3) (w 0x273c21784130056 0x334258863104d6 0x36c07982710c4e 0xe940fc81a08057)))) (q (q (q (w 0x182a09fc2230f32 0xdf44dc83a90652 0x4fc152899703e2 0x104c23180af0a72) (w 0x5e445a842f09a6 0x18ec09c8135013e 0x189c06684b10c62 0x126c13589cf01b6)) (q (w 0x9c4015814f0c2a 0xae25084a901e6 0x241a057c1450c61 0x17b43fe81a103f6) (w 0x10342e786f50a8a 0x544231802b0a72 0x5e445a8413015e 0x18c409c81350446))) (q (q (w 0x36c31380cd0962 0x3cc138826b139e 0x126401f84ba8057 0x88c01584b30c62) (w 0x33406d84b10c4e 0x3cc13589cf04e2 0x5e402a85088057 0x334079826b139e)) (q (w 0x1a5404240af8056 0x273c25880af0d52 0xac21780f304d6 0x19d40788670815f) (w 0x36c25880af0cda 0x3cc13589cf019a 0x24a2057c02b085e 0xd441ab84d50ae6))))) (q (q (q (q (w 0x88c0a6834900aa 0x19c405586a901e3 0x36c25880af0156 0x334079826b139e) (w 0xf0a015c4b30056 0x140405f848709d2 0x19e2057c34900aa 0x4e606d8135895e)) (q (w 0x8621b802104cd 0xb0c10680530c2d 0x4fe323822302f2 0x5160728395070d) (w 0x4fc0a2813b03d1 0x8424c80b9102e 0x4e41ca80e50966 0x33401584b5139e))) (q (q (w 0x863e984b101e6 0x273c29180f101fd 0x15438e814d06ae 0x3340a680ae8173) (w 0x274a057c1390042 0x3c609c8021006e 0x1a5438e8085139d 0x4e421784b101e2)) (q (w 0x2e435440858042 0x12c4057838d010a 0x860108139019a 0x12c406682430202) (w 0x1acc00b86ce810b 0x44c06e8642815f 0x12ec30c809f02be 0x83401f804300a6)))) (q (q (q (w 0x32400b85190446 0xd9c05781790586 0xac01080850246 0x5e25880f3019a) (w 0xae20f84a70075 0x8406d80170219 0x12bc36340178eb2 0x5e00b802181f2)) (q (w 0x3cc13783810995 0x32201dc0170862 0x216257803f8966 0x18ec13883950995) (w 0x1b3c33c86b1006e 0x12c425984af010a 0x10c407984b5139e 0xaa01dc03b002e))) (q (q (w 0x109a015c2c302f2 0xaf2057c47b05be 0x3842898495003e 0x8400b84311126) (w 0x3cc13782670076 0x8407284148173 0x92066c0f304e2 0x1b3c38e89cf006e)) (q (w 0x1ae4066863b0962 0x33600b803b09c2 0x33433c81a50171 0x1384079866b0d72) (w 0xfa05cc0170076 0xdd400b803b09c2 0xecc03c40178172 0x12bc064403b800e)))))) (q (q (q (q (q (w 0xe017800280f3 0x157445087cd04a2 0x2e611c82950ad2 0x82a064c9370211) (w 0x1ecc45040cd850e 0xe241e080bf09ba 0x184a05fc2950706 0xc12c40db8172)) (q (w 0x13aa001c23904b6 0x132c25781b3000a 0x224c06a4005886a 0x137206ec435095e) (w 0x3641c383c101b6 0x71c00f8171057a 0x119c24a80bf0842 0x243c14a800501ba))) (q (q (w 0x1f4c13a83950996 0x10d400b84b5139e 0x134c04283750246 0x7e14a8016800b) (w 0xe82042c18f009d 0xa5411640bf82b2 0x12c425786ce81bb 0x239c05c85ce81c3)) (q (w 0x1362078c1790d62 0x1ac407884a101b6 0x224c23384b302f2 0x38400b801f0862) (w 0xdd401080050cf2 0x2dc01586b0803f 0x7c4e740db813e 0x45200fc03f0e3a)))) (q (q (q (w 0x10c310815f03aa 0xb0c015820d01ee 0x36c01f84b30d62 0x5e400f86e50446) (w 0x8433c871d139e 0x1625780e1000a 0x1e200fc5ed1295 0x1f4c00283950732)) (q (w 0x340058408800b 0x1e62378728807f 0xfa206dc8610b1e 0x16e41fd844310c2) (w 0x1ccc06083430b96 0x229c2f987430b3a 0x38616188b50fca 0x13a078c5771251))) (q (q (w 0xefc01f40f38e66 0x1fec0fa4101876a 0x1582026c04d103a 0x13d412e836512da) (w 0x42645a85370326 0x1ca2086c48b0e79 0x152409cc33d08ee 0x3ea09dc8610b1e)) (q (w 0x228402385670a4a 0x8e445a81930212 0x13207dc0370156 0xa143ec404d814e) (w 0x4fe4a987cc8213 0xeb414282870275 0x3ec070879f0caa 0x13405588b5052a))))) (q (q (q (q (w 0x5c2098239029a 0x1d6400284af0dbe 0x12bc35884af0d9e 0x1601084b10966) (w 0x60200bc4af0d71 0x38610f844f02fa 0x1a7207dc5690f85 0x2f209dc2c902fe)) (q (w 0x90c13b40bd8486 0x5461218204828b 0x4c1b784ab1001 0x3042314161802a) (w 0x59e2bb80e682cb 0x1d604480750559 0x1102044c1790651 0xbf20b4c76b0e66))) (q (q (w 0x247a0b6c0b50162 0x116c35c41758446 0x1c2442682da82ef 0x87c19f83450e2e) (w 0x118437b85c70436 0x11a41ff82c308ca 0xf542eb895a82f7 0x1f34234817f8aca)) (q (w 0x53c2824181852a 0x223447a4187844e 0x67e2e58998831f 0x5fe0c8817f1239) (w 0x23420d5c10312f5 0xb415041ad87a2 0x6c643b8952835f 0x66a0dac3490e51)))) (q (q (q (w 0x5340da419b8066 0x6de0558268836b 0x6a600281a9091d 0xa0dcc2070855) (w 0xe440d640038156 0xb041a182ee835b 0x71e31288ca837f 0x6b600283010359)) (q (w 0xe2a013c027009d 0x137c02740e981d2 0x128c47484168397 0x26c02b41cd88d2) (w 0x11e42c7850d063a 0xbbc01680a509be 0xd2432c85c9075a 0x15e09a8676805b))) (q (q (w 0x198204dc1cd06d9 0x42c1c541358f36 0x67c2ce410b8706 0x33a0cfc7e50586) (w 0x6ba067c04b08c6 0x4617a82ef0022 0x21e419281670bed 0x2ac40741af8446)) (q (w 0x77601982f083ab 0x56409e41e98092 0x56642e865c827b 0x38e06c80e30d41) (w 0x2202ec05d00ad 0x261ca800501b2 0xabc148821d0a99 0x36610a86dd0556)))))))) (q (q (q (q (q (q (q (w 0x7ae2bb87810609 0x16aa0fac2c30565 0xbf42a88303095e 0x230a0fbc4cd05fe) (w 0x57c04b41fd87ba 0x8060af8894812f 0x214201dc0bb0075 0x2b409d40bb8516)) (q (w 0x80e040820e8277 0x3da054c0a902c1 0x9d402b40f78442 0x15a102c4cb02c3) (w 0x8c402b42078876 0x82e11980568413 0x15a0c1c18300ad 0x10cc02b420f8872))) (q (q (w 0x8961378056842b 0x15a117c23700ad 0x19402b422b8456 0x18e031805680cb) (w 0x15a030c06100ad 0x9b402b405b80b6 0x69e0d380568463 0x15a0d2c1a500ad)) (q (w 0x68c02b4185830a 0x68e0d9843c80af 0x24fa0a2c1b30289 0x99c0fb41b38092) (w 0x246a119c23100c6 0x18404942358462 0x2222034c0690412 0x8de1f683eb0796)))) (q (q (q (w 0x1652106c2230419 0x5e4161832901ae 0x15f409b819c81af 0xc6c13386230d16) (w 0xbd417881890066 0x14f42c085d30376 0x35a019c1790586 0xc64093800d00de)) (q (w 0xa0c14384f30262 0x19643e783a9075a 0x1ccc37a83290b2a 0x16410681f70066) (w 0x22d4021811100be 0xb0c0bb83930d8a 0xac0af809f02f2 0xce07a86650d5e))) (q (q (w 0x35e33382110dc5 0x121424741118dce 0x38c08981450222 0x3dc30f815f0502) (w 0xa0c37386d50896 0x165449387cf0752 0xb0c36286f50652 0x38e015809f02f2)) (q (w 0x4a402481fb11b5 0x88c10687fd120e 0xa142f6853d02f2 0x199c1084111850e) (w 0x207c0d987ca824f 0xeac08880d6826f 0x187c04f82c30752 0x1a2c3738179068e))))) (q (q (q (q (w 0x4dc0c686d50316 0x29414282870a7a 0x35e01580ad0db6 0x1b8c18c8859024d) (w 0x27c16181110b1e 0x1b9c0bc83470c3e 0x63436a818b0d16 0xa14143853d026e)) (q (w 0xac05686db014a 0x172c22887ce8223 0x1eb426d859d0692 0xb0c06b811105f2) (w 0x14f409b818d0b02 0x1b6c0528285050e 0x15f426f85df015a 0x136a06bc02b0c46))) (q (q (w 0x15f406b82f70686 0x6342c082c30c46 0xa14143853d026e 0xac05686db014a) (w 0x1b6c142813703d2 0xac05680a50586 0x6ea06bc5810a7a 0x160429e804903ba)) (q (w 0x222407e824c8223 0xd0c18d823b0206 0x246417a82f110a6 0x118c31181790586) (w 0x3f601580a5015a 0xbdc19183ef08a1 0x172c49387cf033a 0x74411d824d0ab2)))) (q (q (q (w 0x2672093c1790586 0x10a40d1849308fa 0x1f3c42c844b0856 0x199c2ac85cb0dce) (w 0xaa20c5c2c30806 0x62c1d781a103f2 0x15bc18c82d30daa 0x214c16784790a6a)) (q (w 0x49c09b818908c6 0x137c2ef86230afa 0x35c16181790222 0x294056853d0bda) (w 0x49e45a86db0056 0x16742ac839d0fcd 0x222426d88e30b96 0x188c2be82ed024e))) (q (q (w 0x5e408880fd0056 0x14f42c080d70586 0x93207ec8b50db6 0x16742ae85cb122e) (w 0x40c444836b0b42 0x3f417781bf067a 0x160406b81110c46 0x5e416186db116a)) (q (w 0x187a06bc02b015a 0x35c071803301ee 0x199435782c30056 0x5dc1c986c501ea) (w 0x18442ec80c28067 0x3f63c781048187 0x34005800703ed 0x361158870800f)))))) (q (q (q (q (q (w 0x45c44280b103ed 0x205c058c0e50236 0x28411e8250820b 0x276092809c8223) (w 0x216a092c1a50469 0x260413083c10312 0x49e23487810e2e 0x132209bc1591239)) (q (w 0x56638b87671096 0x5de27082070409 0x6020c5c1a50465 0x664027418d8322) (w 0x17403181f6809f 0x68618682fa80c7 0xb20d1c6dd05f5 0xda4008402d86d2))) (q (q (w 0x1840464011814a 0x8c4492408d80ce 0x6ce03e8006814b 0x22c0f7831106bd) (w 0x24a045c06d0126 0x1b60aa806d0412 0x69c02d80ed0ec9 0xb6413c409385ca)) (q (w 0x6fe09484e681db 0x5aa0e8c15f10dd 0x1840f240498092 0xb841c5405b80b6) (w 0xbcc16780e880c3 0x442074c04300c6 0x6ac29783fb03c2 0x11c05483cb10c2)))) (q (q (q (w 0x8c40728112808f 0x233c0d980908223 0x19411781ab82aa 0x6ac1aa80068367) (w 0x8d20d5c22f119e 0x8c413241dd80ae 0x4c408f806283c3 0x3a607481108263)) (q (w 0x1c626b807109b9 0x79626981d91395 0xada038c3e300e1 0x117c304803f07ba) (w 0x134201fc4d308ba 0x130400341e989a6 0xadc0a083dd0256 0xa24145829f00f6))) (q (q (w 0x134c304815501de 0x23c1ee81fe8257 0x554077835500fa 0x364444408f89a6) (w 0xf9406c82fa8283 0xbca06cc3c50686 0x5b2024c2ef0092 0x1bc1ad81d1017e)) (q (w 0x3644338048817f 0x12607283c1078a 0x23c09580bf000d 0x1a05fc4d30c12) (w 0x182404780bf077e 0x11c410b8906817f 0x89411886388257 0x42611d810882db))))) (q (q (q (q (w 0x6d61e5846f0369 0x5bc28281d90385 0x53408481b50342 0x1a7c32680ef0e82) (w 0x70e21780ab095e 0x10fa03cc3cb00f1 0x12242fd8253080e 0x17c4153821f0436)) (q (w 0x182c30789050aba 0xd24241846f0c26 0xb1c23886dc83a3 0x74444481a1120a) (w 0x7661f183ad0756 0x23da0fcc0e509f9 0x7b432f85ab00c2 0xa7414484b70492))) (q (q (w 0x18240a981e1053e 0x18e432684ed03db 0xea40e181f9095e 0x134c1d683ab07be) (w 0x7a401f861e8387 0x148436a86cd04d2 0x15bc2b8846903ea 0x14b40d081730a0a)) (q (w 0x1a7c21781b50212 0x53405583df09da 0x16fc061403f81de 0x15341e582d3046e) (w 0x30e1a4821f0342 0x30c26a81670649 0xa5c148834908d2 0x1b540d288488187)))) (q (q (q (w 0x53401f828d0186 0x8940b6869f0c9a 0xeb41d583a90386 0xbb4051403f885e) (w 0x1d7c29385d501fe 0x137419e86130c1a 0xa1c22987290e96 0x28e0a6810903ce)) (q (w 0xfe01f84af0dc5 0x59e26980e503d9 0x1ca43a583410341 0x33608481e7019a) (w 0xb20e1c0df0235 0x1ccc3d4802d8b7e 0x2b42b785710aea 0x684234850483d3))) (q (q (w 0x7b645a842f0d0e 0x6843af84710a09 0x1a2c00281ec8343 0x6d408481a103b6) (w 0x1a1a0dac14d116a 0xa54061868b000a 0x22d4055814d036a 0x70e0a981c2836b)) (q (w 0x58400480630c7e 0x6820f6c629072a 0x5cc0f4810903b6 0xeb41d580790a5a) (w 0x22cc30941738692 0x8e40ec8299050a 0x161401641a187c6 0x15842b285670e66))))))) (q (q (q (q (q (q (w 0x5cc0d08003015a 0x2b60f6868a805b 0xeb40da88b5005a 0x70a016c3750756) (w 0x2b20b9c00900c6 0x10bc0da802d052a 0xb601f83ad0756 0x2b61e68703032d)) (q (w 0xf2c42f8889132e 0x2ac0a680a30f1a 0xa5411c83ad0756 0x18c0e1864a832f) (w 0x18dc1ca81610012 0x1b8c00286d3032e 0x22d401686d90d12 0x2a40c9402d807e))) (q (q (w 0x157439980ff088a 0x12342fb85ed0a4e 0x2ac14382a30a92 0xfe1478293029a) (w 0x54009810d087d 0x118c0ef848901fe 0x30406285f10a4a 0x75407e85590ab6)) (q (w 0x2ac11c803f0df6 0x4e1478293029a 0x5602181550355 0xa5415585150005) (w 0xcf41fd8868807f 0x265c3af854910be 0x228a054c287029a 0x15ec1fd8523033a)))) (q (q (q (w 0x13e42c7816b079a 0x5ae1d683ab1112 0x2a40b583cb0271 0x1e7c1d683ab032e) (w 0x30405581090472 0x53414a8705018a 0x184c0f980fa8153 0xf2c23b84dd0e96)) (q (w 0xdd405440fb852a 0x2a6257869f0db6 0x1ebc2b48029027d 0x114c19185c30d02) (w 0x217c19e8729046e 0x42436e89970ebe 0x4e63c68287052a 0x15bc3b587330191))) (q (q (w 0x6ac30f8219055a 0x254000836500c6 0x18e411c815301a2 0x228c2b240018c9a) (w 0xc606580290062 0x404ac6090c99 0xb0c14a83750062 0x96c0f185608003)) (q (w 0x8e424282c30002 0x146c2f081c9052a 0x3ec444852d0a66 0x12bc34f86db0272) (w 0x2a41d583ad005a 0xcf42e182368003 0xa1c36e875f0172 0xf8434940b9850a))))) (q (q (q (q (w 0x7042c286130022 0x65401885650ad2 0x3ec44486230196 0xda401f824b0172) (w 0x1a7c36d83750002 0xa541d583ad095e 0x18240d540018152 0x53c30f864d00ca)) (q (w 0x18e400080318292 0x1a2c01684af0152 0x5430f4001895e 0x115200ac26901fe) (w 0x1b3415f8171041e 0x2ac49e85fb04a6 0xcf411b40a98ed6 0x170c0e7875f0a9a))) (q (q (w 0x1494293876b0aea 0x193430480150a3e 0x2ac34f86db0522 0xaac054856e8173) (w 0x170c11480f08153 0x154c43483eb00a2 0x1d7c0e9885f067a 0x4240548287132e)) (q (w 0x1a7c36d84850172 0x11c17940518156 0xb3c3b587330b0a 0x541c2851f0a46) (w 0xf041f0864d01de 0x2ac34f86db075a 0x7bc3c280348173 0x82c039876b0e2e)))) (q (q (q (w 0x54083851f0a3a 0x2bc2d580ab01de 0x19342698215034a 0x69405785ab08b2) (w 0x2e405186d5042a 0x2a40f882890156 0x1a7c0008051052e 0xeb401684af0db6)) (q (w 0x12bc04a84d30756 0xd9c1ef80f50746 0xa340f04035895e 0x7943af405181ca) (w 0x1b6c0f3864d0796 0x1b52039c1090d3e 0xcf43948453024a 0xa1c4cb875f10be))) (q (q (w 0x39434f86db00e6 0x77447b40738212 0x16fc1f583c101d2 0xab42b885750f52) (w 0x54c30f834b0432 0x2563268051017e 0x12bc000805100e6 0x1ce1d583ad005a)) (q (w 0x1ea430f834b0021 0xaac3268571017e 0x4634f86db0dba 0xf2c19e84730e51) (w 0x1cc04a80108147 0x49436a80a31112 0x1a7c36d800100a2 0x442008c02d095e)))))) (q (q (q (q (q (w 0x8d402b88f70262 0x54c0f0829f0512 0x18e2028c4d301ca 0x401a816d0022) (w 0xc431c4001895e 0x21141934011829a 0xc62e185db0c26 0x15c406985210589)) (q (w 0x1f641558857047a 0x12bc0088000806b 0x6cc30f4001805a 0x1e32016c33b0696) (w 0x19bc01a403f807e 0x3fa02bc42f0146 0x1dac3998521008e 0x39c01a856f0ae2))) (q (q (w 0xeac06d80cd0a2e 0x2ac1a4842f075a 0x6000875c806b 0x112201ac0c30069) (w 0x2dc023c0df02a6 0x1ce1ba86390cca 0x1f8c01d862b03ed 0x2dc06f80c71172)) (q (w 0xee1ba86390cca 0x1b3204ac0df0c99 0x437340a9897a 0x7540b280fc815f) (w 0x1c1205cc0ab0472 0x4a400985050a16 0x4340be80b9050a 0x1a8c36785ff009a)))) (q (q (q (w 0xb5c05583490dbe 0x221c009404d8472 0x8e41a4879f01fa 0xfec3f040b98156) (w 0x3040df85490bee 0x4c28287050436 0x2e414382850252 0x1a8c055804d0806)) (q (w 0x5ca009c3490dbe 0x13615d863b072a 0x1340a680130069 0x1b7c35183750c9e) (w 0xeac37280050dae 0x2bc25986b1075a 0x8c20840138002 0x8e1058457030a))) (q (q (w 0x171a01ac2250e81 0x1b3c23285cf03d6 0x13cc3af816f0046 0x28c0848283050e) (w 0x894077803500ae 0x81c24283750d1a 0x1436b86df0d46 0x8e35880ab029a)) (q (w 0xa1c44480ad0ebd 0xa5401f80a30212 0x2ac32780230472 0x12cc35883ab075a) (w 0x1b7c3518375029a 0x193a011c0050dae 0x2bc0098023009a 0x208c05440018002))))) (q (q (q (q (w 0x3fc0508651078e 0x14fc290804b0b4e 0x4e02a869f06ea 0x8e326803b00e5) (w 0x72201ac4b90dcd 0x1b9c01a86af006e 0xd4357403b8002 0x83402180e28097)) (q (w 0xf7c1ba817901ae 0xf410081f6809b 0x6a40978145023e 0x37c0af845d00de) (w 0x11fc0dc403d89a6 0x197c2d5808705be 0x37c1be807b007a 0x1b3432684d30c12))) (q (q (w 0xda407b861f009a 0x1b9c1ef83a9013e 0x4025803b0c72 0xac202403d8dc6) (w 0x12c3738001007a 0x2fc0a2403d8daa 0xcc07b81170c3e 0x37c0a9809f06ea)) (q (w 0xda4373864d0392 0x12c01d86390002 0x401581c88067 0xce019804b0dce) (w 0x1340e4403d807a 0xec31c86e706d2 0xee371804b0002 0x6bc2ae871700e1)))) (q (q (q (w 0x5d423485f70bd6 0x1a7c36d83490076 0x4371804b075a 0x412019c033007a) (w 0x1b5a01dc39504e2 0xcc01ec005095e 0xee072803a8097 0xc40a0404d82a6)) (q (w 0x53429285270aea 0xca018c14d0a82 0x1a8c01840578246 0x12bc31d81510dbe) (w 0x1a34173803a8063 0x12bc25886cf038a 0xcc02580570062 0xc601080018002))) (q (q (w 0x562019c1c7036d 0x12e14a8701062a 0x63434186450075 0x1b9c018875a80af) (w 0xdc20240718062 0x11ac19940378c72 0x1ce31c81b70c3e 0x12dc36682c30672)) (q (w 0x1c2043c63909ca 0x1a2a054c031006e 0x15d400c807501de 0x6629185250a22) (w 0x234347815d03ed 0x58c03e820300eb 0x2f403481d6811b 0xdf4099811f0242))))))))) (q (q (q (q (q (q (q (w 0x1c037800d0512 0x58c3048353011a 0x11ac326800d89a6 0x1b5423480330c3e) (w 0x21c371863906ce 0x1b1405483a900e2 0x1d2034c0310002 0x75a03ac15707ae)) (q (w 0x47c090805b00da 0xa24003806f0266 0xd4c03a807b00fa 0x134c30481570126) (w 0x6dc1a68018800f 0x187c4ea814b044e 0x1b8c1eb8157000e 0x2a4034864d000f))) (q (q (w 0x436283a9010e 0x1b9c018863900e2 0x220c32640198062 0xc400086c50032) (w 0x3d40b680b08003 0x3d40b680e5102e 0xc611589a08033 0x203202dc0c711ed)) (q (w 0x1a630f89d50696 0xa404c84ab0035 0x11141b687e501fe 0xd435780ab0e86) (w 0x16e4293855d0e66 0x41a487db0b86 0x18e436286e3029a 0x7cc1a181a28037)))) (q (q (q (w 0xaac3a683ed09f6 0x15d42e187cd0bfa 0x149429387010e2e 0xa614a814d0a3a) (w 0x21842df834307d9 0xaac3ea81930aea 0x1b614a814d117a 0xf141a1824506f9)) (q (w 0xfa41f684fb0c3e 0x134c34f86db11d6 0x177406281b080e3 0x1c5c3a688a10f9a) (w 0x170c2db85770ad2 0x1b4143828500e2 0x5404f80a70142 0xa437383bd0c12))) (q (q (w 0x1a7c36d80010c9a 0x1d63628239029a 0xa432686090029 0x53434f86db0002) (w 0x1d435786e70156 0xafc05940158d8a 0x16ac021806f0be6 0x55404781ab10b2)) (q (w 0x1b9c32680ef0fc6 0x1abc1d180ab00d2 0x1b140a68001006a 0x18e400d80150d16) (w 0xfb419e80d8802b 0x149c2ba85c30037 0x15403b80ff0a4a 0x1a7c36d8001006b))))) (q (q (q (q (w 0x543628639029a 0x15d42df807080ab 0x1140678287050a 0x1b6c11c802900da) (w 0xfa2014c14d0d3e 0x4c2b885bb0036 0x1b6c00083bd0052 0x1934373814d0d3e)) (q (w 0x15404f80a70142 0x4e00a86c50c72 0x2ac34f86db0069 0x4c3578001029a) (w 0x4e00a86c50c72 0x75a00ac0391255 0x134c144401b89a6 0xd626982488053))) (q (q (w 0x3423480330c3d 0x18e41eb80070daa 0x1b8c1b380130772 0x1e373875b0c9a) (w 0x1ca006c4b70dcd 0x1abc05582c30bce 0x4c31c80010972 0x1c00686cd0dce)) (q (w 0x1c01b875a800f 0xc2c09540078dce 0x540a3400d873e 0xd0c4ac870c8027) (w 0x1d0c04185cb0b72 0xb0c0be859d0e66 0x1b3400ac19f0fca 0x1b54242869f096e)))) (q (q (q (w 0xfc3ae40338d5e 0xe43a7403786ea 0xe606f811f0716 0x19c19687650d41) (w 0x3ac08f85c10122 0x1f409e814304fe 0xfe06f815307ba 0xc401487f50069)) (q (w 0xfc42c85ab00de 0x62430f860900ca 0xa540c0822d0dce 0x1c0a980010d16) (w 0x23dc0318110807f 0x216432f80610072 0xa7c14e8167006a 0x1c0a980df03c2))) (q (q (w 0x1b54371803f0dce 0x12201ac4ed0d8a 0x72c1e2858f00d6 0x13ec1f380ed0d5e) (w 0x1b6c34f8001071e 0x6343458349000e 0x17b439985f70aee 0x17d42df85ef0f52)) (q (w 0xf041fa403982ea 0x56414680130832 0x17ac3c087170072 0xd40c681750d16) (w 0x11a4326815301be 0x1b1437186d5000e 0x27c01388f68027 0xc02740358db6)))))) (q (q (q (q (q (w 0xe614a87cd0146 0x216404f83dd01d1 0xe434580510066 0x16ec2b487330f52) (w 0xb41f685c30b72 0x41ba80110c12 0xe3c35786d50db6 0xce373800702a6)) (q (w 0xf0432f83070f05 0x2ec00d807b0286 0x8740b8809d023e 0x6f40dd86a10426) (w 0x187c021805900be 0xd447585fd0226 0x1ccc27885bf0c26 0x159c2b4847308ea))) (q (q (w 0x1e4c0bf85610aca 0x64411c8295028a 0x193406f815304aa 0x1c000869f0db6) (w 0xb4c1a880f2806b 0x1eac2e185b905b2 0xd2c110814f11d6 0x2fc345403f80a6)) (q (w 0x187c3268007006a 0x1b9c00086db007e 0x1abc3268033006b 0xce36a8007071e) (w 0x8e00380f50045 0x16e42b487330071 0x182401683ed0b86 0x6434586e70022)))) (q (q (q (w 0x8c357864d02a6 0x1c36d800106ea 0x2dc023864c8033 0xd43574023800e) (w 0x1b5401980190046 0x1a009c6c50026 0x193400980199106 0x20403f834e8027)) (q (w 0x23dc17281a70082 0x4b400d4023821e 0x22a00dc0310052 0x6c01482090306) (w 0x16aa00dc0670062 0x42a014c10111c2 0x47c01482df07ba 0x187c049801b0d42))) (q (q (w 0x44c3458295045a 0x182437186c50222 0x187c06e868a8037 0x402e80650316) (w 0x1932014c013000e 0x6c32640238046 0x1c3b480130046 0x1b1437180290002)) (q (w 0x16c08a401b8dce 0x1c00d87690052 0x25436286e30026 0xbc4a9401b800e) (w 0xab445087930bba 0x16dc2bb85690e2e 0xa1401683ed0b86 0x4401b8609050e))))) (q (q (q (q (w 0x1b6c00082950dce 0x49434582390826 0x6c36280070026 0x2143e140078c9a) (w 0x16e42b487330006 0xd2403c83ed0b86 0x1d7c42f81d08007 0xa144cb83630582)) (q (w 0x26140b4836d06e2 0x35a008c7330ed6 0x1c00083750112 0x12e435781c90d8a) (w 0x6432640078dce 0x39c44c4007800e 0x18ca009c36d0922 0x129c1b18013031e))) (q (q (w 0x1c5c2f8836d085e 0x15dc29387330f02 0x170c2dc85b70b7a 0x1a5c3a183ed0582) (w 0x2ac0a688910692 0x12bc00340138692 0x1400980248033 0x1c00080190dca)) (q (w 0x19844a1819a8027 0x1e0438b804b1072 0xfb444785b70436 0x18ea00dc46901c2) (w 0x352009c0130032 0x4e00380130032 0xe5400281c30c91 0x2d4320401982c2)))) (q (q (q (w 0x61c30b811d0236 0x2362011c469052a 0x1a1431f801b01be 0xe5400c842f0046) (w 0x2403181610962 0x26c36440198692 0xb0c39987810e2e 0xfb43a185b90b6e)) (q (w 0x29408c8149013e 0x1400c80e50932 0x18c0b084b1072a 0x400cc3490012) (w 0x5200dc0070026 0x46c08c8149013e 0x1ab4365864b01be 0x425c801b0da6))) (q (q (w 0x12c445a8395000a 0x4c004806302c2 0x64372401b800e 0x4c000801b0966) (w 0xb4c09a4019800e 0x1f9c08184a3063a 0x15fc2cc8199089a 0x12c0c0813b02f6)) (q (w 0xb0c1ff8239052a 0x4642cc87ee8037 0x6c34180e5024e 0x1b1c25c86a70586) (w 0x1afc35e86c30d76 0xe5400280010032 0x18c0b084b1116a 0x3e400380130012))))))) (q (q (q (q (w 0x10fc00f4019800e 0x76c0088307050a 0x7f4005802b049e 0x25c22481f7013e) (w 0x185c30d80df07b6 0xa5411686490006 0xdd436886ab001a 0x22d40048395000a)) (q (w 0x12cc0c682230692 0x1a1c02686488007 0x72c430400b800a 0x3b41f384fb09de) (w 0x1c5c3d485bf039a 0x17bc2fa87330f02 0xd240ba85ed0bd6 0x460af803a801b))) (q (q (w 0x10bc24c800d0015 0x22d41ca84b30006 0xc02b86bc8007 0xc3c2364003800a) (w 0x2e0ad85310e3e 0x4c00c80f90005 0x7da001c001000e 0x112404b809f004e)) (q (w 0x57c356864b01be 0x15b4287861d0972 0x158438084730e66 0xa54372879302fe) (w 0x241ca82390322 0x3636c80050da6 0x1b4c01f86170075 0x1a2409186d9000a)))) (q (q (q (w 0x192a006c6c3001a 0x6b41ca84e30016 0x1c009801d000a 0x4c0008003001a) (w 0x1882001c019000e 0x52005c68d0022 0x1ac405586cf0d46 0x12bc0a68485007a)) (q (w 0x1f4c01084b10966 0x3600180070002 0x5dc03181c30c9d 0x26004839502c2) (w 0xb3c09b84a10f69 0x8e41c383890782 0x1a3414a86d70322 0x241ca8005095e))) (q (q (w 0xfc005401181be 0x95400286d7085e 0x12cc00884af0932 0x84257864f0012) (w 0x40038003001a 0x1adc19086e68003 0x400b40038002 0x48c00140018006)) (w 0xc00780008007 0x13a6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h62 h63 h64 h78 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569962 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1156 85),Z2511,Z3866⟩,⟨Z344,(R (R Z1496 u89 89) u125 125),(R Z2854 u127 127),Z4052⟩,⟨Z593,(R u101 Z1895 101),Z3331,Z593⟩,⟨Z906,Z2205,Z3653,Z906⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1199 32),Z2639,(R Z3916 u62 62)⟩,⟨Z462,(R (R Z1601 u96 96) u127 127),(R u57 Z2923 57),(R Z4098 u60 60)⟩,⟨(R u78 Z647 78),(R u37 Z1969 37),Z3434,(R u78 Z647 78)⟩,⟨Z962,(R Z2273 u100 100),Z3715,Z962⟩⟩,⟨⟨Z139,(R u57 Z1251 57),(R u37 (R u21 Z2716 21) 37),(R Z3968 u15 15)⟩,⟨Z515,(R u36 Z1723 36),(R u122 Z3090 122),Z4136⟩,⟨Z771,Z2019,Z3512,Z771⟩,⟨Z1020,Z2382,Z3763,Z1020⟩⟩,⟨⟨Z179,(R Z1388 u89 89),Z2799,Z4007⟩,⟨Z546,Z1809,Z3301,(R Z4159 u62 62)⟩,⟨(R u78 Z816 78),(R u57 Z2067 57),Z3574,(R u78 Z816 78)⟩,⟨(R u21 Z1081 21),Z2437,Z3816,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R (R Z2562 u52 52) u58 58),Z3881⟩,⟨Z378,(R u78 Z1536 78),(R (R Z2880 u52 52) u64 64),Z4061⟩,⟨Z600,(R u37 Z1907 37),Z3341,Z600⟩,⟨Z936,(R (R Z2220 u105 105) u123 123),Z3660,Z936⟩⟩,⟨⟨(R u1 Z90 1),Z1205,(R (R Z2644 u113 113) u123 123),Z3924⟩,⟨Z474,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2927 57),Z4116⟩,⟨(R u78 Z654 78),(R u37 Z1974 37),Z3469,(R u78 Z654 78)⟩,⟨Z980,Z2329,Z3721,Z980⟩⟩,⟨⟨(R u36 Z151 36),Z1296,(R u101 (R u85 Z2742 85) 101),(R Z3974 u15 15)⟩,⟨Z522,Z1732,Z3097,Z4141⟩,⟨Z777,(R u36 Z2028 36),Z3521,Z777⟩,⟨Z1039,(R u63 Z2388 63),Z3776,Z1039⟩⟩,⟨⟨Z285,(R (R Z1393 u89 89) u123 123),(R u63 Z2811 63),(R Z4013 u62 62)⟩,⟨Z554,(R Z1814 u100 100),(R (R Z3313 u96 96) u127 127),Z554⟩,⟨(R u21 (R u1 Z842 1) 21),Z2135,Z3579,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1109 85),(R (R Z2458 u44 44) u64 64),Z3825,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1180,(R Z2590 u113 113),Z3885⟩,⟨Z404,(R u63 (R u32 Z1557 32) 63),Z2886,Z4084⟩,⟨Z611,(R u101 Z1934 101),Z3395,Z611⟩,⟨Z945,Z2255,Z3666,Z945⟩⟩,⟨⟨(R u1 Z103 1),Z1220,Z2678,Z3932⟩,⟨(R u78 Z486 78),Z1659,(R u122 (R u121 Z2974 121) 122),(R Z4122 u62 62)⟩,⟨(R u78 Z720 78),(R u101 Z1988 101),Z3495,(R u78 Z720 78)⟩,⟨Z988,(R u78 Z2359 78),Z3747,Z988⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1312 u28 28) u58 58),(R Z2777 u62 62),Z3982⟩,⟨(R Z534 u15 15),(R u36 Z1770 36),(R Z3208 u125 125),Z4148⟩,⟨(R (R Z799 u14 14) u15 15),Z2045,Z3543,(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1046 21),Z2409,Z3784,(R u21 Z1046 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1430,(R u63 Z2815 63),Z4023⟩,⟨Z558,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3318,Z558⟩,⟨Z883,(R (R Z2143 u44 44) u58 58),Z3616,Z883⟩,⟨Z1129,Z2473,Z3829,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1190 32),(R (R Z2616 u52 52) u59 59),Z3908⟩,⟨(R u1 Z421 1),(R u63 Z1566 63),Z2906,Z4090⟩,⟨Z615,Z1958,Z3427,Z615⟩,⟨Z956,Z2265,Z3707,Z956⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),Z2686,(R Z3937 u60 60)⟩,⟨Z499,(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2978 121) 122),(R Z4131 u62 62)⟩,⟨Z754,Z2009,Z3505,Z754⟩,⟨(R (R Z1011 u28 28) u52 52),(R u78 Z2371 78),Z3759,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z172,(R (R Z1363 u28 28) u59 59),Z2793,Z3996⟩,⟨Z542,(R u36 Z1775 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4154⟩,⟨Z808,Z2052,Z3568,Z808⟩,⟨Z1076,Z2417,Z3791,Z1076⟩⟩,⟨⟨Z331,Z1447,Z2829,(R Z4032 u62 62)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1879 37),Z3323,(R (R Z588 u28 28) u44 44)⟩,⟨Z898,(R (R Z2191 u44 44) u59 59),Z3620,Z898⟩,⟨(R u21 Z1140 21),Z2485,Z3833,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),Z2541,Z3868⟩,⟨(R Z352 u69 69),Z1500,(R Z2856 u127 127),Z4056⟩,⟨Z594,(R u101 Z1898 101),Z3333,Z594⟩,⟨Z921,(R (R Z2217 u105 105) u123 123),Z3654,Z921⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1200 32),(R (R Z2641 u113 113) u123 123),(R Z3919 u15 15)⟩,⟨Z463,(R u32 Z1608 32),(R u57 Z2924 57),(R Z4099 u62 62)⟩,⟨(R u78 Z648 78),(R u37 Z1970 37),Z3436,(R u78 Z648 78)⟩,⟨Z970,(R Z2275 u100 100),Z3716,Z970⟩⟩,⟨⟨Z141,Z1288,(R u37 (R u21 Z2719 21) 37),(R Z3971 u15 15)⟩,⟨Z516,(R u36 Z1726 36),(R u122 Z3091 122),Z4137⟩,⟨Z772,(R u36 Z2022 36),Z3514,Z772⟩,⟨Z1023,Z2383,Z3764,Z1023⟩⟩,⟨⟨Z181,(R (R Z1389 u89 89) u123 123),Z2802,Z4010⟩,⟨Z547,Z1810,Z3302,(R Z4162 u60 60)⟩,⟨(R u78 Z818 78),(R u57 Z2070 57),Z3575,(R u78 Z818 78)⟩,⟨(R u21 Z1083 21),Z2439,Z3817,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),(R (R Z2563 u52 52) u58 58),Z3882⟩,⟨Z400,(R u78 Z1546 78),(R (R Z2881 u52 52) u64 64),(R Z4062 u60 60)⟩,⟨Z601,(R u37 Z1910 37),Z3351,Z601⟩,⟨Z941,(R (R Z2222 u105 105) u123 123),Z3661,Z941⟩⟩,⟨⟨(R u1 Z91 1),Z1214,(R (R Z2646 u113 113) u123 123),Z3927⟩,⟨Z475,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u57 Z2928 57),Z4117⟩,⟨(R u78 Z705 78),Z1983,Z3471,(R u78 Z705 78)⟩,⟨Z981,Z2330,Z3722,Z981⟩⟩,⟨⟨Z155,Z1305,Z2753,(R Z3977 u15 15)⟩,⟨Z528,Z1756,(R Z3103 u123 123),Z4144⟩,⟨(R u32 Z794 32),(R u36 Z2029 36),Z3524,(R u32 Z794 32)⟩,⟨Z1040,(R u63 Z2390 63),Z3780,Z1040⟩⟩,⟨⟨Z286,Z1424,Z2812,(R Z4014 u62 62)⟩,⟨Z555,(R u36 Z1822 36),(R (R Z3314 u96 96) u127 127),Z555⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2138 u44 44) u58 58),Z3613,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1110 85),(R (R Z2460 u44 44) u64 64),Z3826,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,Z2594,Z3886⟩,⟨Z405,(R u32 Z1558 32),Z2890,Z4086⟩,⟨Z612,(R u101 Z1938 101),Z3412,Z612⟩,⟨Z946,Z2256,Z3668,Z946⟩⟩,⟨⟨(R u1 Z104 1),Z1221,Z2680,Z3933⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2975 121) 122),Z4125⟩,⟨(R u78 Z721 78),(R u101 Z1995 101),Z3496,(R u78 Z721 78)⟩,⟨Z989,(R u78 Z2362 78),Z3749,Z989⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1314 u28 28) u58 58),(R Z2778 u62 62),Z3984⟩,⟨(R Z538 u15 15),(R u36 Z1771 36),(R u63 Z3225 63),Z4150⟩,⟨(R u78 Z804 78),Z2046,Z3546,(R u78 Z804 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2412,Z3786,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u78 Z293 78),Z1436,(R u63 Z2823 63),Z4024⟩,⟨Z559,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3319,Z559⟩,⟨Z894,(R Z2165 u105 105),Z3617,Z894⟩,⟨(R u21 Z1130 21),Z2478,Z3830,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1191 32),(R (R Z2618 u52 52) u59 59),Z3911⟩,⟨(R u65 Z434 65),(R u63 Z1571 63),Z2907,Z4093⟩,⟨Z616,(R u37 Z1959 37),Z3430,Z616⟩,⟨Z957,Z2268,Z3708,Z957⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),Z2691,(R Z3938 u62 62)⟩,⟨(R u78 Z503 78),(R u101 (R u65 Z1692 65) 101),(R u122 (R u121 Z2979 121) 122),Z4133⟩,⟨Z760,Z2011,Z3508,Z760⟩,⟨(R (R Z1013 u28 28) u52 52),(R u78 Z2373 78),Z3760,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z173,(R (R Z1364 u28 28) u59 59),Z2794,Z3998⟩,⟨Z543,Z1782,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4156 u60 60)⟩,⟨Z810,Z2053,Z3569,Z810⟩,⟨(R u21 Z1077 21),Z2421,Z3792,(R u21 Z1077 21)⟩⟩,⟨⟨Z334,(R u21 Z1449 21),Z2838,Z4037⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z3325,(R (R Z589 u28 28) u44 44)⟩,⟨Z899,(R (R Z2193 u44 44) u59 59),Z3644,Z899⟩,⟨(R u21 Z1142 21),Z2486,Z3835,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),Z2548,Z3875⟩,⟨Z358,(R u32 Z1501 32),Z2859,Z4057⟩,⟨Z595,(R u101 (R Z1904 u69 69) 101),Z3337,Z595⟩,⟨Z922,(R Z2218 u105 105),Z3656,Z922⟩⟩,⟨⟨(R u65 Z69 65),Z1201,(R (R Z2642 u113 113) u123 123),Z3921⟩,⟨Z469,(R u32 Z1609 32),(R u57 Z2925 57),(R Z4100 u62 62)⟩,⟨(R u78 Z650 78),(R u37 Z1971 37),Z3437,(R u78 Z650 78)⟩,⟨Z971,(R u37 Z2278 37),Z3718,Z971⟩⟩,⟨⟨Z149,Z1293,(R u37 (R u21 Z2720 21) 37),(R Z3972 u15 15)⟩,⟨Z520,(R u36 Z1727 36),(R u122 Z3092 122),(R Z4138 u60 60)⟩,⟨Z773,(R u36 Z2023 36),Z3515,Z773⟩,⟨Z1035,(R u63 Z2385 63),Z3774,Z1035⟩⟩,⟨⟨Z184,(R (R Z1390 u89 89) u123 123),Z2804,(R Z4011 u60 60)⟩,⟨Z548,Z1811,Z3304,(R Z4163 u62 62)⟩,⟨Z821,(R u57 Z2074 57),Z3577,Z821⟩,⟨(R u21 Z1085 21),Z2444,Z3821,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1169 85),(R (R Z2565 u52 52) u58 58),Z3883⟩,⟨Z401,Z1553,(R (R Z2884 u52 52) u64 64),(R Z4063 u62 62)⟩,⟨Z605,(R u37 Z1913 37),Z3352,Z605⟩,⟨Z943,Z2252,Z3663,Z943⟩⟩,⟨⟨(R u1 Z92 1),Z1215,Z2675,Z3929⟩,⟨Z479,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4120⟩,⟨(R u78 Z718 78),(R u101 Z1985 101),Z3488,(R u78 Z718 78)⟩,⟨Z982,Z2340,Z3724,Z982⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1310 u28 28) u58 58),Z2765,(R (R Z3978 u15 15) u60 60)⟩,⟨Z532,(R Z1760 u100 100),(R u63 (R u57 Z3117 57) 63),(R Z4145 u60 60)⟩,⟨(R u32 Z796 32),(R u36 Z2030 36),Z3525,(R u32 Z796 32)⟩,⟨Z1041,(R u63 Z2394 63),Z3782,Z1041⟩⟩,⟨⟨(R u78 Z287 78),Z1428,Z2813,Z4020⟩,⟨Z556,(R u36 Z1825 36),(R (R Z3315 u96 96) u127 127),Z556⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2140 u44 44) u58 58),Z3614,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),(R (R Z2461 u44 44) u64 64),Z3827,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1187 32),Z2613,Z3895⟩,⟨Z406,(R u63 (R u32 Z1560 32) 63),Z2894,Z4087⟩,⟨Z613,(R u101 Z1941 101),Z3424,Z613⟩,⟨Z953,Z2259,Z3670,Z953⟩⟩,⟨⟨(R u65 Z117 65),Z1224,Z2682,Z3935⟩,⟨(R u78 Z496 78),(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2976 121) 122),Z4128⟩,⟨(R u78 Z722 78),(R u101 Z1996 101),Z3500,(R u78 Z722 78)⟩,⟨Z992,(R u78 Z2365 78),Z3756,Z992⟩⟩,⟨⟨(R u36 Z161 36),Z1341,Z2790,Z3986⟩,⟨Z539,(R u36 Z1773 36),(R u63 Z3231 63),(R Z4151 u60 60)⟩,⟨(R u78 Z805 78),Z2047,Z3563,(R u78 Z805 78)⟩,⟨(R u85 Z1060 85),Z2413,Z3787,(R u85 Z1060 85)⟩⟩,⟨⟨Z300,Z1440,(R u63 Z2824 63),Z4026⟩,⟨Z565,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3321,Z565⟩,⟨Z896,Z2170,Z3618,Z896⟩,⟨(R u21 Z1131 21),Z2483,Z3831,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1193 32),(R (R Z2619 u52 52) u59 59),Z3914⟩,⟨(R (R Z455 u89 89) u105 105),Z1591,Z2908,Z4096⟩,⟨Z617,(R u37 Z1960 37),Z3432,Z617⟩,⟨Z959,(R Z2270 u100 100),Z3712,Z959⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),(R Z2699 u100 100),(R Z3962 u15 15)⟩,⟨Z509,(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2980 121) 122),Z4134⟩,⟨Z761,(R u36 Z2016 36),Z3509,Z761⟩,⟨(R (R Z1014 u28 28) u52 52),(R u78 Z2374 78),Z3761,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z175,(R (R Z1365 u28 28) u59 59),Z2796,Z4000⟩,⟨Z544,Z1791,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4157 u60 60)⟩,⟨Z812,Z2057,Z3570,Z812⟩,⟨(R u21 Z1078 21),Z2426,Z3810,(R u21 Z1078 21)⟩⟩,⟨⟨Z335,(R u85 Z1475 85),Z2839,(R Z4047 u60 60)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1890 101),Z3327,(R (R Z590 u28 28) u44 44)⟩,⟨Z901,(R (R Z2194 u44 44) u59 59),Z3651,Z901⟩,⟨(R u21 Z1144 21),Z2487,Z3854,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),Z2560,Z3880⟩,⟨Z372,(R u32 Z1511 32),Z2862,Z4058⟩,⟨Z599,Z1905,Z3339,Z599⟩,⟨Z934,(R (R Z2219 u105 105) u123 123),Z3658,Z934⟩⟩,⟨⟨Z88,(R u32 Z1202 32),(R Z2643 u113 113),Z3922⟩,⟨Z473,(R u32 Z1620 32),(R u57 Z2926 57),Z4115⟩,⟨(R u78 Z651 78),(R u37 Z1972 37),Z3439,(R u78 Z651 78)⟩,⟨Z972,(R (R Z2325 u105 105) u125 125),Z3719,Z972⟩⟩,⟨⟨(R u36 Z150 36),Z1294,(R u101 (R u85 Z2736 85) 101),(R Z3973 u15 15)⟩,⟨Z521,Z1729,(R u122 Z3093 122),(R Z4139 u62 62)⟩,⟨Z775,Z2025,Z3519,Z775⟩,⟨Z1037,Z2387,Z3775,Z1037⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1391 u89 89) u123 123),Z2806,(R Z4012 u60 60)⟩,⟨Z551,(R Z1813 u100 100),Z3307,(R (R Z4165 u60 60) u62 62)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2117,Z3578,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1103 85),(R (R Z2456 u44 44) u64 64),Z3823,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1170 85),(R (R Z2567 u52 52) u58 58),Z3884⟩,⟨Z403,(R u32 Z1554 32),(R (R Z2885 u52 52) u64 64),Z4082⟩,⟨Z606,(R u101 Z1933 101),Z3385,Z606⟩,⟨Z944,Z2253,Z3665,Z944⟩⟩,⟨⟨(R u1 Z102 1),Z1218,Z2677,Z3930⟩,⟨(R Z481 u14 14),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u122 (R u121 Z2973 121) 122),(R Z4121 u60 60)⟩,⟨(R u78 Z719 78),(R u101 Z1986 101),Z3491,(R u78 Z719 78)⟩,⟨Z983,(R (R Z2353 u14 14) u62 62),Z3746,Z983⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1311 u28 28) u58 58),Z2766,(R (R Z3979 u15 15) u62 62)⟩,⟨(R Z533 u15 15),Z1765,(R u63 (R u57 Z3118 57) 63),(R Z4146 u62 62)⟩,⟨(R u32 Z797 32),Z2031,Z3540,(R u32 Z797 32)⟩,⟨(R u21 Z1044 21),(R u63 Z2399 63),Z3783,(R u21 Z1044 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1429,(R u63 Z2814 63),Z4021⟩,⟨Z557,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3317,Z557⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2141 u44 44) u58 58),Z3615,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1128,Z2467,Z3828,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1189,(R (R Z2615 u52 52) u59 59),(R Z3897 u15 15)⟩,⟨(R u1 Z408 1),(R u63 (R u32 Z1562 32) 63),Z2897,Z4089⟩,⟨Z614,Z1957,Z3425,Z614⟩,⟨Z954,Z2261,Z3680,Z954⟩⟩,⟨⟨(R u65 Z118 65),Z1227,Z2684,Z3936⟩,⟨(R u78 Z498 78),(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2977 121) 122),(R Z4130 u60 60)⟩,⟨(R u78 Z723 78),(R u101 Z1997 101),Z3501,(R u78 Z723 78)⟩,⟨(R Z1010 u28 28),(R u78 Z2370 78),Z3758,(R Z1010 u28 28)⟩⟩,⟨⟨Z162,Z1358,Z2792,Z3991⟩,⟨Z541,(R u36 Z1774 36),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4152 u62 62)⟩,⟨(R u78 Z807 78),Z2051,Z3564,(R u78 Z807 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2415,Z3789,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z1442 u96 96),(R u63 Z2826 63),(R Z4031 u60 60)⟩,⟨(R Z587 u44 44),(R u37 Z1873 37),Z3322,(R Z587 u44 44)⟩,⟨Z897,Z2188,Z3619,Z897⟩,⟨(R u21 Z1133 21),Z2484,Z3832,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1197 32),Z2630,(R Z3915 u60 60)⟩,⟨Z459,Z1596,Z2910,(R Z4097 u60 60)⟩,⟨(R u78 Z645 78),(R u37 Z1961 37),Z3433,(R u78 Z645 78)⟩,⟨Z960,(R Z2271 u100 100),Z3713,Z960⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),(R u37 (R u21 Z2710 21) 37),(R Z3965 u15 15)⟩,⟨Z512,Z1712,(R u122 Z3089 122),Z4135⟩,⟨Z765,(R u36 Z2017 36),Z3510,Z765⟩,⟨(R (R Z1015 u28 28) u52 52),(R u78 Z2375 78),Z3762,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z178,(R (R Z1366 u28 28) u59 59),Z2797,Z4004⟩,⟨Z545,Z1808,(R u63 (R Z3237 u59 59) 63),(R Z4158 u62 62)⟩,⟨(R u78 Z814 78),(R Z2058 u100 100),Z3572,(R u78 Z814 78)⟩,⟨(R u21 Z1080 21),Z2435,Z3813,(R u21 Z1080 21)⟩⟩,⟨⟨Z343,(R u85 Z1487 85),Z2851,(R Z4048 u62 62)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1894 101),Z3328,(R (R Z591 u28 28) u44 44)⟩,⟨Z903,(R (R Z2195 u44 44) u59 59),Z3652,Z903⟩,⟨Z1154,(R u57 Z2490 57),Z3861,Z1154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
