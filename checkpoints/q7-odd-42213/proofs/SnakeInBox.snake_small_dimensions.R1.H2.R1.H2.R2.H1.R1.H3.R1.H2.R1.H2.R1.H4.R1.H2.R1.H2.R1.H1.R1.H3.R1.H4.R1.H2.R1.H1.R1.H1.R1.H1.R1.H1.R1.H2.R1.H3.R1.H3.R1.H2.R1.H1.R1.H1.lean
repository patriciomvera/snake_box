import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (lf 57349) (lf 1378133375302656018) (lf 139103053717709) (lf 3227941)) (node (lf 927837191354310790) (lf 4228341791) (lf 130307766132933) (lf 3490135)) (node (lf 119859250970779) (lf 15906611405) (lf 7584211023) (lf 3473791)) (node (lf 128105521160359) (lf 990910679573217428) (lf 16980598971) (lf 136355548954736))) (node (node (lf 13221568645) (lf 103916265447573) (lf 6376054815) (lf 3178801)) (node (lf 14161207443) (lf 117111747289221) (lf 128108608413863) (lf 3506533)) (node (lf 15033704592) (lf 16040714439) (lf 13577312605488510795824) (lf 138549069316126)) (node (lf 7315267629) (lf 999917878962176198) (lf 141304224653501) (lf 7315267629))) (node (node (lf 4765048839) (lf 101167016493206) (lf 1585320401457348688) (lf 3227973)) (node (lf 117110136283269) (lf 118211393151111) (lf 136904835899561) (lf 3309935)) (node (lf 125906229502117) (lf 101553901350691461298487312) (lf 1007667) (lf 1753174)) (node (lf 4228259887) (lf 6376087635) (lf 141304157634784) (lf 4228259887))) (node (node (lf 2751602697) (lf 9224227824150620029082) (lf 9445746397716005191840) (lf 3260747)) (node (lf 118208171532423) (lf 1794253) (lf 139104396091621) (lf 3473785)) (node (lf 127004935774343) (lf 14698602707) (lf 3080313) (lf 126458199326806)) (node (lf 62125695688745) (lf 53332555767885) (lf 3383707) (lf 62125695688745)))) (node (node (node (lf 1204359) (lf 1532083) (lf 1826911) (lf 3309863)) (node (lf 7674638256168252850316) (lf 12819226783) (lf 1062977070778040516) (lf 3375457)) (node (lf 1302559) (lf 6376005711) (lf 13503521126143398363182) (lf 1179664)) (node (lf 8560118005452542083208) (lf 1761367) (lf 68727732019293) (lf 8560118005452542083208))) (node (node (lf 11074183301) (lf 846777897163571348) (lf 123710025195679) (lf 3375413)) (node (lf 172051) (lf 116561924366468) (lf 1071984270166999206) (lf 3424615)) (node (lf 29139809902597) (lf 16040714383) (lf 132507192107217) (lf 117659019165736)) (node (lf 7315365933) (lf 999917328870719638) (lf 1139548160517701820) (lf 7315365933))) (node (node (lf 13355786375) (lf 16711622837) (lf 123710025212065) (lf 3211591)) (node (lf 116560313360516) (lf 126457663250566) (lf 1117024664621449384) (lf 3441009)) (node (lf 1026919682631073957) (lf 1080987069898670284) (lf 1666398938913718322) (lf 1966192)) (node (lf 7449600047) (lf 14967070931) (lf 3187075) (lf 7449600047))) (node (node (lf 92918464454791) (lf 8389107771) (lf 1859683) (lf 3178833)) (node (lf 1543675913) (lf 5436448837) (lf 139104396091565) (lf 3219847)) (node (lf 1384489) (lf 51132995624981) (lf 140754200363224) (lf 125359358771296)) (node (lf 11216124826914795126800) (lf 6510321741) (lf 3227927) (lf 11216124826914795126800)))) (node (node (node (lf 4630585349) (lf 29140480991253) (lf 53332690001951) (lf 3457321)) (node (lf 1543675923) (lf 6778626117) (lf 1062977070777794724) (lf 3490145)) (node (lf 7010483411371519295630) (lf 5302181903) (lf 131407143362735) (lf 138548129792016)) (node (lf 163831125229612) (lf 1540278906820018198) (lf 1711436586065559612) (lf 163831125229612))) (node (node (lf 1105927) (lf 12416606375) (lf 122610245099679) (lf 3506485)) (node (lf 434197) (lf 6912860231) (lf 132506789404901) (lf 3195245)) (node (lf 55528894275589) (lf 7583965263) (lf 9445818464107210014928) (lf 136350717116456)) (node (lf 12684992677) (lf 136904298930389) (lf 210014908956734) (lf 12684992677))) (node (node (lf 13355901063) (lf 4228358203) (lf 123709890961617) (lf 3408201)) (node (lf 2080563207) (lf 5436383241) (lf 62129722662957) (lf 3359091)) (node (lf 56628003282983) (lf 6107603027) (lf 1859795) (lf 123159530176596)) (node (lf 16040468655) (lf 9224371956933029675162) (lf 3260675) (lf 16040468655))) (node (node (lf 9887797121270329483268) (lf 8389107757) (lf 15436906723) (lf 3424597)) (node (lf 153933104447496) (lf 7315497029) (lf 130307497500845) (lf 3441021)) (node (lf 1333088032240467976) (lf 1531274456545656852) (lf 1153058409375531192) (lf 138553498501216)) (node (lf 132503030833297) (lf 8389369941) (lf 3408153) (lf 132503030833297)))) (node (node (node (lf 4630814725) (lf 1387137825643986964) (lf 6376087639) (lf 3195179)) (node (lf 12013707411) (lf 55531042086981) (lf 1612349146651181094) (lf 3375461)) (node (lf 8191210140077751713934) (lf 14027448519) (lf 62129856946257) (lf 117658348077086)) (node (lf 12483674284) (lf 119311441649815) (lf 141304224768221) (lf 12483674284))) (node (node (lf 1543626759) (lf 12416508055) (lf 53332690051153) (lf 3309887)) (node (lf 5704687637) (lf 56630687948871) (lf 132506789404841) (lf 3162479)) (node (lf 125905692598437) (lf 62128917192781) (lf 9445818464106941382832) (lf 126455917625396)) (node (lf 15906349229) (lf 136354476007636) (lf 141304224751841) (lf 15906349229))) (node (node (lf 73735) (lf 16845873339) (lf 123709622460577) (lf 3539273)) (node (lf 10671546515) (lf 180325276237832) (lf 68726792429613) (lf 3375481)) (node (lf 11745435815) (lf 12470404365078758055954) (lf 2039929) (lf 136353669906516)) (node (lf 16040583343) (lf 6510321755) (lf 3416479) (lf 16040583343))) (node (node (lf 96217938927759) (lf 138551150198964) (lf 1603340847750594628) (lf 3359063)) (node (lf 120407194820755) (lf 15906513101) (lf 1957999) (lf 3359103)) (node (lf 101716168335525) (lf 121510599237829) (lf 8389615675) (lf 138553766936676)) (node (lf 1466419) (lf 139103053766869) (lf 3522841) (lf 1466419))))) (node (node (node (node (lf 141838207991812) (lf 1482931) (lf 1008927827197329612) (lf 3309861)) (node (lf 10035389073414974177288) (lf 4228243487) (lf 130307766132901) (lf 3539287)) (node (lf 119859250946194) (lf 15906480269) (lf 7584210991) (lf 3506559)) (node (lf 6789194545579406164104) (lf 972894631594852500) (lf 16846119099) (lf 138554572243056))) (node (node (lf 10000375941) (lf 101716973625493) (lf 6375989279) (lf 3211569)) (node (lf 14161240211) (lf 125907840311429) (lf 127008828350631) (lf 3539301)) (node (lf 1351717) (lf 13893165199) (lf 1657386792661942320) (lf 98967321215016)) (node (lf 4094009381) (lf 999917878962176150) (lf 1153060609606910172) (lf 4094009381))) (node (node (lf 9597689991) (lf 104465954029718) (lf 193520556818512) (lf 3293509)) (node (lf 98966046916740) (lf 127007486173319) (lf 136905372803241) (lf 3342703)) (node (lf 125905692565637) (lf 132506252353743) (lf 811091) (lf 1835104)) (node (lf 7449485359) (lf 14967087323) (lf 141304157569248) (lf 7449485359))) (node (node (lf 139273) (lf 1548349) (lf 9445746397716005126304) (lf 3293515)) (node (lf 14429708439) (lf 1794255) (lf 132507057823949) (lf 3506553)) (node (lf 15503581351) (lf 14430134419) (lf 3080313) (lf 131955757547606)) (node (lf 62125695672361) (lf 68725987057749) (lf 3178765) (lf 62125695672361)))) (node (node (node (lf 9798992004) (lf 1466515) (lf 53332690034775) (lf 3326247)) (node (lf 7674638256168252850312) (lf 105015844126878) (lf 1062977070778040484) (lf 3408225)) (node (lf 10551960982613777367054) (lf 7449747535) (lf 132507192058063) (lf 116557896908816)) (node (lf 8560118009301034123400) (lf 52232641372183) (lf 68726792364093) (lf 8560118009301034123400))) (node (node (lf 13221666949) (lf 828761849185206420) (lf 123710025162959) (lf 3391797)) (node (lf 3556941843) (lf 125358017388676) (lf 1044962122311188646) (lf 3457383)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 141303419363505) (lf 123156577386536)) (node (lf 11879686309) (lf 123709622509781) (lf 1153060608667254972) (lf 11879686309))) (node (node (lf 11208351879) (lf 16711622825) (lf 141302345490649) (lf 3227975)) (node (lf 1237015) (lf 5436399685) (lf 1941613) (lf 3457393)) (node (lf 1026915284316102788) (lf 1080978823360118928) (lf 2056419) (lf 2031736)) (node (lf 11879702695) (lf 16846151899) (lf 3195139) (lf 11879702695))) (node (node (lf 92918464454789) (lf 4094074925) (lf 6913040483) (lf 3162451)) (node (lf 153933104447496) (lf 6241787981) (lf 132507057627309) (lf 3375485)) (node (lf 26940786663461) (lf 1531274456545771588) (lf 140754200363192) (lf 126458870415456)) (node (lf 132503030849705) (lf 8389402717) (lf 3277079) (lf 132503030849705)))) (node (node (node (lf 2483134469) (lf 33538661720085) (lf 6510338127) (lf 3506473)) (node (lf 5570207763) (lf 6778691653) (lf 1892455) (lf 3514795)) (node (lf 8191210140627843104918) (lf 7449862223) (lf 131957436039342) (lf 98966650126366)) (node (lf 1433773) (lf 1540282755446259734) (lf 14020088513050138345532) (lf 1433773))) (node (node (lf 1543577607) (lf 12416606359) (lf 122609976598687) (lf 3522869)) (node (lf 696341) (lf 6912925767) (lf 136904835916005) (lf 3244397)) (node (lf 10773348923201055662084) (lf 62128917192783) (lf 9445818464107210014896) (lf 138549740404776)) (node (lf 11611185293) (lf 123159866687700) (lf 210014103650366) (lf 11611185293))) (node (node (lf 13356032135) (lf 4228341811) (lf 141302345474265) (lf 3424585)) (node (lf 5838725143) (lf 180325276237892) (lf 68727060930637) (lf 3391859)) (node (lf 56627600613383) (lf 5704933395) (lf 1859763) (lf 125358553464916)) (node (lf 12819226791) (lf 1810525) (lf 3293443) (lf 12819226791))) (node (node (lf 112161729937549) (lf 139100906021045) (lf 1876069) (lf 3473749)) (node (lf 18790662152) (lf 7315628109) (lf 139104127393965) (lf 3473789)) (node (lf 1333091880732508168) (lf 121510599237843) (lf 2056315) (lf 126459138850916)) (node (lf 132503030800529) (lf 8389369933) (lf 3424537) (lf 132503030800529)))) (node (node (node (lf 9463472261) (lf 11363464594523139899412) (lf 52232909938719) (lf 3244331)) (node (lf 14161191059) (lf 55531042021381) (lf 1612345298024710182) (lf 3391845)) (node (lf 123705863954577) (lf 14966989007) (lf 62129722499121) (lf 123155906297886)) (node (lf 1417261) (lf 122609976631495) (lf 141304224768189) (lf 1417261))) (node (node (lf 2617368583) (lf 12819161239) (lf 1585320401457348688) (lf 3350935)) (node (lf 3556941829) (lf 56630687883271) (lf 136904835915945) (lf 3211631)) (node (lf 99517145063557) (lf 7584096337) (lf 9445818463007429755056) (lf 131953475846196)) (node (lf 15906218125) (lf 1794139) (lf 141304224686305) (lf 15906218125))) (node (node (lf 2751537157) (lf 16845889723) (lf 141302345441441) (lf 3162443)) (node (lf 118208171532435) (lf 180325276221448) (lf 13429734148748914294828) (lf 3408249)) (node (lf 127005338443943) (lf 14430150867) (lf 3080313) (lf 138552693194836)) (node (lf 16040452239) (lf 68725718605909) (lf 3449251) (lf 16040452239))) (node (node (lf 113810124972175) (lf 138551150198956) (lf 1603340847750594596) (lf 3408215)) (node (lf 120409073901723) (lf 14832738501) (lf 7584211047) (lf 3383707)) (node (lf 101716705222823) (lf 121510599237781) (lf 1007707) (lf 131956831289446)) (node (lf 3959857203) (lf 123709890928845) (lf 3522845) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 12550840499) (lf 1135030266232520908) (lf 3211559)) (node (lf 7674566190327676371080) (lf 1432179320012783646) (lf 128108474179749) (lf 3211615)) (node (lf 6241296397) (lf 1695823) (lf 7449927759) (lf 3539327)) (node (lf 8560118009301034123428) (lf 990909030104334484) (lf 138555311210682) (lf 138555109113976))) (node (node (lf 11074117765) (lf 103915996881045) (lf 105784551419033653416149022) (lf 3326257)) (node (lf 7748434236364146507923) (lf 125908377182341) (lf 131407143297191) (lf 3359079)) (node (lf 29140078370853) (lf 16040845519) (lf 1657386792527724592) (lf 1376296)) (node (lf 3020201997) (lf 972895731106496662) (lf 1153060609606910140) (lf 3020201997))) (node (node (lf 10134560903) (lf 104465551376534) (lf 193520556802128) (lf 3342661)) (node (lf 116558232961156) (lf 127008023044231) (lf 1080992019110461608) (lf 3375473)) (node (lf 125906229436549) (lf 123709085573265) (lf 811059) (lf 1867876)) (node (lf 4228243495) (lf 14832853203) (lf 141303889133792) (lf 4228243495))) (node (node (lf 2751602697) (lf 4094124085) (lf 9445746397715736690848) (lf 3342667)) (node (lf 14429642887) (lf 14631420108) (lf 132507057823917) (lf 3539321)) (node (lf 15503515783) (lf 981902380739747986) (lf 3080313) (lf 136353804124246)) (node (lf 62125695639569) (lf 6510321749) (lf 3326223) (lf 62125695639569)))) (node (node (node (lf 1089541) (lf 1482805) (lf 6510338139) (lf 3375401)) (node (lf 7674638256168252833928) (lf 1613893) (lf 1044961022799544484) (lf 3440993)) (node (lf 88521357615255) (lf 6375989319) (lf 132507192058031) (lf 117657408552976)) (node (lf 8560118009301034107016) (lf 1540282755446358086) (lf 1711436586065690716) (lf 8560118009301034107016))) (node (node (lf 13221798021) (lf 846776247694688404) (lf 123710025162911) (lf 3424565)) (node (lf 5704425491) (lf 1630279) (lf 1071984270166769830) (lf 3506535)) (node (lf 55528088969221) (lf 1712209) (lf 132507057856721) (lf 125355600674856)) (node (lf 12685025453) (lf 136903762043093) (lf 210014909087838) (lf 12685025453))) (node (node (lf 13355835527) (lf 136901614280873) (lf 123710025179297) (lf 3342663)) (node (lf 2080563219) (lf 4765294601) (lf 68727060930661) (lf 3482023)) (node (lf 1026919682631049348) (lf 1728595) (lf 2056403) (lf 2064508)) (node (lf 12819243183) (lf 14698569883) (lf 3227907) (lf 12819243183))) (node (node (lf 79174032212100) (lf 68723570810925) (lf 194620404039779) (lf 3375445)) (node (lf 153933104447496) (lf 7315529805) (lf 139104127590605) (lf 3391869)) (node (lf 22542605918217) (lf 1531274456545771540) (lf 140754200232120) (lf 131956428636256)) (node (lf 132503030849681) (lf 68725718556749) (lf 3326231) (lf 132503030849681)))) (node (node (node (lf 2483200005) (lf 1387141674136125476) (lf 53332689936415) (lf 3522857)) (node (lf 10134659219) (lf 5704818693) (lf 61029808365639) (lf 3539297)) (node (lf 8191210140627843104910) (lf 7449731087) (lf 131407076245678) (lf 1294366)) (node (lf 1532077) (lf 119311441748167) (lf 1711436585126035516) (lf 1532077))) (node (node (lf 2617319431) (lf 12819308711) (lf 1008928926708908190) (lf 3211583)) (node (lf 3556941829) (lf 5839052807) (lf 128108608659625) (lf 3309933)) (node (lf 99517413531813) (lf 6510223437) (lf 8892402629997261095088) (lf 1474612)) (node (lf 15906218149) (lf 136354006221012) (lf 1720442135247568958) (lf 15906218149))) (node (node (lf 1122313) (lf 12819341499) (lf 123709890961569) (lf 3457353)) (node (lf 5838659591) (lf 1477224662940811272) (lf 68727060930605) (lf 3506547)) (node (lf 1324083581899038726) (lf 6107619411) (lf 1728691) (lf 126458065109076)) (node (lf 11745419407) (lf 53332555817045) (lf 3326211) (lf 11745419407))) (node (node (lf 112161729912964) (lf 139100905971885) (lf 55531981545509) (lf 3490133)) (node (lf 18790645768) (lf 14027432133) (lf 1080994217999302828) (lf 3506557)) (node (lf 1333091880732491784) (lf 119311307530437) (lf 1024123) (lf 131956697071716)) (node (lf 797232803100295312) (lf 123709890978005) (lf 3473689) (lf 797232803100295312)))) (node (node (node (lf 10000343173) (lf 1387141674136010772) (lf 6376087583) (lf 3309867)) (node (lf 10403111059) (lf 11953940565911115702276) (lf 1612349146650951718) (lf 3424613)) (node (lf 10805821584) (lf 16040730831) (lf 1657386792662171728) (lf 126454441230366)) (node (lf 3288703013) (lf 118211661586583) (lf 139105067180253) (lf 3288703013))) (node (node (lf 2617434119) (lf 104465954128038) (lf 1585320401457348688) (lf 3547567)) (node (lf 5704687637) (lf 12027736550504854511622) (lf 136905372803301) (lf 3244399)) (node (lf 125906229469349) (lf 6510223377) (lf 1007715) (lf 136351522422836)) (node (lf 1433647) (lf 6376104027) (lf 141303956250849) (lf 1433647))) (node (node (lf 73733) (lf 12550824091) (lf 9445746397716005191888) (lf 3195211)) (node (lf 14429642899) (lf 181425459019852) (lf 13429788193594314162220) (lf 3424633)) (node (lf 11342766215) (lf 14698586323) (lf 3080313) (lf 123159664394326)) (node (lf 8781505959783715618958) (lf 6241869909) (lf 3514795) (lf 8781505959783715618958))) (node (node (lf 96217938911367) (lf 138551150149804) (lf 1603336999258325028) (lf 3424599)) (node (lf 102265185853586) (lf 15906480325) (lf 62129856897103) (lf 3408255)) (node (lf 97318121824393) (lf 119311307415701) (lf 1007675) (lf 136354877866086)) (node (lf 3557187603) (lf 139103322218709) (lf 3522847) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 1135028616763703500) (lf 3227943)) (node (lf 7674638247921714299016) (lf 12819325087) (lf 130307497435301) (lf 3318163)) (node (lf 1279072875734794252) (lf 5436465223) (lf 7449927727) (lf 92368640737296)) (node (lf 8560081976655523119240) (lf 990910679573102740) (lf 2072701) (lf 8560081976655523119240))) (node (node (lf 13221601413) (lf 846777897163571364) (lf 123710025195735) (lf 3227955)) (node (lf 1220629) (lf 125358554316997) (lf 1071984270166999238) (lf 3408231)) (node (lf 55528357437477) (lf 14966972559) (lf 141303419363565) (lf 116559507521576)) (node (lf 7315234853) (lf 999917878962077846) (lf 1153060609606779068) (lf 7315234853))) (node (node (lf 11208302727) (lf 12416622761) (lf 141302345490653) (lf 3162439)) (node (lf 116560313360530) (lf 117661570228358) (lf 1117024664621465768) (lf 3408241)) (node (lf 810742502202318980) (lf 132506252353741) (lf 679987) (lf 1884262)) (node (lf 7449468967) (lf 16846135515) (lf 3162371) (lf 7449468967))) (node (node (lf 335881) (lf 68723570860085) (lf 9445746396616225063072) (lf 3359055)) (node (lf 963857191810515078) (lf 1679437) (lf 139104396091597) (lf 3187075)) (node (lf 1035923583082487942) (lf 1744981) (lf 141303956054201) (lf 138552827412566)) (node (lf 11215841098488869093392) (lf 68725987057741) (lf 3522833) (lf 11215841098488869093392)))) (node (node (node (lf 2483101701) (lf 33538661834789) (lf 6510338135) (lf 3408169)) (node (lf 1204243) (lf 5704884293) (lf 1062975421309026468) (lf 3473761)) (node (lf 122606352326799) (lf 7449731143) (lf 132507191861423) (lf 123154966773776)) (node (lf 483373) (lf 1540282755446358038) (lf 1711436586065690684) (lf 483373))) (node (node (lf 7231862348606289805445) (lf 846777897163456660) (lf 123710025097375) (lf 3473717)) (node (lf 172037) (lf 5839118407) (lf 1071983720075411622) (lf 3178861)) (node (lf 55528894341157) (lf 6510223439) (lf 132507057856689) (lf 131952670539816)) (node (lf 15906250925) (lf 136904298930391) (lf 210014909087806) (lf 15906250925))) (node (node (lf 11208417415) (lf 1531963) (lf 141302345490593) (lf 3375433)) (node (lf 5838659603) (lf 5436399625) (lf 62129722662989) (lf 3539313)) (node (lf 1368103) (lf 5839167571) (lf 2056371) (lf 117661971955796)) (node (lf 11879702671) (lf 16846119067) (lf 3252619) (lf 11879702671))) (node (node (lf 92368171745412) (lf 8389107765) (lf 15504023779) (lf 3391829)) (node (lf 18790662164) (lf 6241755205) (lf 139104127590573) (lf 3416479)) (node (lf 26940786647049) (lf 1531270608053633044) (lf 136904768684216) (lf 136354475212896)) (node (lf 132503030833321) (lf 6241820749) (lf 3375385) (lf 132503030833321)))) (node (node (node (lf 4630683653) (lf 1387141674136125460) (lf 6510338079) (lf 3162411)) (node (lf 10403094675) (lf 6778560517) (lf 1612349146651181126) (lf 3162467)) (node (lf 8191210140627843072142) (lf 100949364644900102929432590) (lf 1974385) (lf 116558836432926)) (node (lf 1532079) (lf 122610110881991) (lf 141304224768237) (lf 1532079))) (node (node (lf 4764803079) (lf 12819308695) (lf 1843297) (lf 3277119)) (node (lf 5704425477) (lf 6912794631) (lf 136905372803303) (lf 3342701)) (node (lf 95119098552453) (lf 7583965261) (lf 9445818464107209818288) (lf 123157382692916)) (node (lf 12684992653) (lf 136354476007638) (lf 141304224751857) (lf 12684992653))) (node (node (lf 2751537159) (lf 12685107355) (lf 141302345441489) (lf 3490121)) (node (lf 10256777031044682629126) (lf 180324605132808) (lf 68726792429645) (lf 3252619)) (node (lf 1324114368627269638) (lf 5839151123) (lf 137454121795762) (lf 131955623329876)) (node (lf 16040452263) (lf 68725987057755) (lf 3350935) (lf 16040452263))) (node (node (lf 9961593105863934074886) (lf 103916332548268) (lf 59930162274341) (lf 3539285)) (node (lf 102815008776339) (lf 14832771277) (lf 1135039063399170220) (lf 3539325)) (node (lf 97318121824421) (lf 117112149942421) (lf 8389615707) (lf 136354743648356)) (node (lf 1080961229026328744) (lf 139103322218715) (lf 3490073) (lf 1080961229026328744)))) (node (node (node (lf 11074084997) (lf 103916265447589) (lf 6376054863) (lf 3326251)) (node (lf 12013723795) (lf 125908377247941) (lf 131407277777063) (lf 3457381)) (node (lf 15033704606) (lf 14966972615) (lf 1657386792662171696) (lf 131951999451166)) (node (lf 4094042157) (lf 122609976533143) (lf 139105067180221) (lf 4094042157))) (node (node (lf 4764917767) (lf 104465954128022) (lf 193520556818524) (lf 3178821)) (node (lf 117110136283283) (lf 127008023109831) (lf 132506789388457) (lf 3285391)) (node (lf 125905424130181) (lf 7583965201) (lf 1007699) (lf 1736788)) (node (lf 3288719399) (lf 6241869907) (lf 141304157634800) (lf 3288719399))) (node (node (lf 2751537157) (lf 16845856923) (lf 8302034753247350751392) (lf 3244363)) (node (lf 10671546503) (lf 1695949) (lf 13429788191944442740780) (lf 3449251)) (node (lf 15503532199) (lf 14295916691) (lf 3080313) (lf 125358687682646)) (node (lf 1450033) (lf 8389369947) (lf 3547567) (lf 1450033))) (node (node (lf 113811198828687) (lf 1564735) (lf 1603340847750348836) (lf 3473751)) (node (lf 119857371898002) (lf 13758931085) (lf 62129856897071) (lf 3441023)) (node (lf 101716168335497) (lf 990910679573217476) (lf 16980599003) (lf 138553901154406)) (node (lf 3959840787) (lf 139103322218701) (lf 3178789) (lf 3959840787))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a323c3c2b30719 0x10fc2f9c5f30dbe 0x1e2e101823e8f13 0xe3a3c6c5750b61) (w 0x14fc1b5478f869e 0x14fc2d847918b1a 0x1e56377869a8f27 0x17bc2f086790725)) (q (w 0x1e66208879781e6 0x19e23cdc0b9042d 0x1e7e327879d8df6 0x1a2c3d0c6ef0dd9) (w 0x10fc3d2c58d0f47 0x1ea626b83e70f4f 0x16ba3d5c5530951 0xac15547ad89f6))) (q (q (w 0x168c1bf838109c2 0x3f23d7c35d0afe 0x1e742f747b1812e 0xe3a3dac38f0f67) (w 0x15341c047b78a8e 0xd3c1b647b98b46 0x1ef637d86f88f77 0x1b1a075c0b301d5)) (q (w 0x1b1e28e858d0f42 0x40a3dfc0b1042d 0x16d23e0c20b0412 0x16e43a145b58a7a) (w 0x125a3e2c74d0f87 0x1bec36c47c788d6 0x15823e4c55f0df2 0x1f2e34685db0dba)))) (q (q (q (w 0x1f3633c86fb0cd9 0x19722dac5b5092d 0x1bec34447cf8dd2 0x1f4e22187d18df2) (w 0x15223eac7cd06dd 0x18b2368c5e10da2 0x1b3433f47d78dbe 0x1bbc33747d98d56)) (q (w 0x1d123eec68b0fb7 0x1f7e392874b0982 0x16b2348c6930d21 0x1b7c33847e18aea) (w 0x177431882188fc7 0x14fc2d647e58cea 0x11123f4c38d0fcf 0x1fae33785d90d16))) (q (q (w 0x6623f6c5750b5d 0x103c22047ef826a 0x1fc627085aa8883 0x198a3f9c7cb0885) (w 0x64416e861d0d0e 0x1fde0ae82408feb 0x1fe605f82070451 0x1fa23fdc0bf0015)) (q (w 0x8fa188c311062a 0x175c30f431584fe 0x1bbc36d461f8322 0x151423e47e98c56) (w 0x1ffe20784428ffb 0x16ca2f4c6d70bd1 0x175c2f6480189f6 0x200e377862a8bdb))))) (q (q (q (q (w 0x18c2402c4e70b55 0xdba403c6750d26 0x1b3433947e58fca 0x11f41b788098d3e) (w 0x20360af84ac9017 0xdc2407c1590485 0x1a4c33a47eb8fd6 0x204e26585aa9023)) (q (w 0x16c240ac6fb0d49 0x155412048178af6 0x206e2a085b09033 0xdba40ec57f07a1) (w 0x18740c8481f8a8e 0xf0c17d82e48c3b 0x20862328467063e 0x208e27481ef0a75))) (q (q (w 0x85c3ebc7d70de1 0x2c41f5826f0b22 0x209e36f86f0904b 0x1f5e10e87d70b21) (w 0x16423fdc0c10ff5 0x15d42c7482987d6 0x20b6377860e9057 0xe32417c5830aad)) (q (w 0x178433c8831881e 0x20d62a382169067 0xac41bc0950015 0xf2c1bf83810746) (w 0x1aea41cc35b078e 0x1aee28482dd0f9e 0x1bfc33ec6df0cf9 0x194a41ec38d1077)))) (q (q (q (w 0x2106346883f8dbe 0x1732421c44305b2 0xc30d88458dae 0x12340da84f6908f) (w 0x9d40cc48498912 0x21361e983849097 0x197a425c2731095 0x211616e8003108a)) (q (w 0x8fc427c25b0b09 0x10ea428c20b0aae 0x1bb42c847a58f4a 0x1e8c2c848538bb2) (w 0x8aa42bc44510ab 0xa9442448598fde 0x2176101822a90b7 0x1942419c8330cd9))) (q (q (w 0x66242fc66f0dde 0x13b42454861840a 0x2196095847c90c7 0x1752433c7d10b61) (w 0x81c05245d58bae 0x155c12c82268baf 0x6340f78199040a 0x21ae2a1847890d3)) (q (w 0x1764337869b06d6 0xa1c0d881988d37 0x80c3c5822b0452 0x21be104855690db) (w 0x1a4c34048718b06 0x21ce207843e8d03 0x10fa43ac2090331 0x21de33c85e10d12)))))) (q (q (q (q (q (w 0x15d42c64879871a 0x21f62bf855690f7 0x21fe1f280bd06d9 0x11fa440c1230431) (w 0x1e8c22248838256 0x221614987448f47 0x1112443c7dd087d 0x13ac17248898676)) (q (w 0x222e29c85330632 0x14c2446c855087d 0x15a2447c539035e 0x1a342214891875a) (w 0x210a449c6530bb6 0x225e19d889580ce 0x34c3cc48998e4a 0x226e1f5843e8f33))) (q (q (w 0x17e244ec6930cad 0x227e07a85f98bbe 0x3ca450c06705b1 0xa4c1b848a38196) (w 0x229e149836a914b 0x1bc2454c0b31149 0x16341b888ab8fc6 0x122c24684cb051a)) (q (w 0x164429f836c915b 0x17743788675115f 0x177631686310bb6 0x17362e785cd0005) (w 0x151c2ed867106d9 0x17742c882170de2 0x18b62f880f48b9f 0x19d61a7883306d9)))) (q (q (q (w 0xdc40b8882d0cdd 0xdb2416c7450526 0x5c2419c2190a8e 0x9bc2e748b1829e) (w 0x1e2407a48b38aea 0x22ce05c88b28f13 0xb5a45ac2490e69 0x103c43c48b78526)) (q (w 0x22e6131859090f3 0xb94417c361105d 0x22f603382d69177 0x163419684cb0a69) (w 0x176c34586f1088a 0xf8c33786710bb2 0x230606580ee917f 0x8fa461c2f10b19))) (q (q (w 0x23160b1887590ea 0x2142463c2930e59 0xb400582a905c2 0x89a428c4890916) (w 0x96c2ab48c98406 0x66446282091197 0x177c30a48cd82c6 0x5dc0be88688c2b)) (q (w 0x5f6103800a82ef 0x2142434c15b0331 0x21462b78399072a 0x16ba467c8bd0e49) (w 0x1a3422248d184fe 0xb64469c6530bb6 0x19c46bc33b11ab 0xa4c3ba48d987c6))))) (q (q (q (q (w 0xb6246cc8d911b7 0x237e03388dd8676 0x6422efc5df0c65 0x22cc39a4633908e) (w 0x2cc07a484787c6 0x14c12488509167 0x2386124885c90a3 0xd8c12480dd1199)) (q (w 0x12340a081450016 0xdc405388e091c7 0x19c4471828d090e 0x132c2c686f10bb6) (w 0xf8c25184a100a6 0x211c42888470aea 0x161c1b384a30942 0x19c6146848c8bb7))) (q (q (w 0x163230dc61b0321 0x11e2428c36d0a7e 0x5dc45f48e38a7a 0x56c126856f072a) (w 0x15d425184a50942 0x19bc2ec8651119e 0xf8c156888506e2 0x22f446e88da82ef)) (q (w 0x1764328872500ce 0x197c16e466f8cde 0x19bc46c83708cbf 0x19bc1b888c707c6) (w 0x211c0bb815f07c6 0x5de05985db055a 0x8bc114813b02f9 0x153c12c885882fb)))) (q (q (q (w 0x19be29f85908bb7 0x1a3c365c6cd0d95 0x21662228525108f 0x21ba45fc29305a5) (w 0x223c0e581990b02 0x15407a488f8a72 0x233e1f287ea918f 0x236631586ef0be1)) (q (w 0x16ac10f81b1028d 0x122401682a905f6 0x11fc3ca865091b7 0x6c40a44651917a) (w 0x19c4164149843e 0x16ac1e987250166 0xd9c0a788db0292 0x1c920a4c1790246))) (q (q (w 0x48c3a288850ca2 0x8c42ab465182f2 0x194427682e50afe 0x15ac15681490996) (w 0x128c2508569072a 0x18540b84149857e 0x196645e86518cb2 0x1d24033865111b9)) (q (w 0x207c10c46518e4a 0x236e44e82d2905b 0x1ba472c0290451 0xab432848e7803e) (w 0x5242db8123029e 0x23a60d882288293 0x19c3a282930cb1 0x5260af81488cb3))))))) (q (q (q (q (q (q (w 0x155a475c0b90431 0x1d12476c2270b36 0xcec45f82d50ce2 0x1956366865485ab) (w 0x3d416a86718bea 0x23be42f836e85ab 0x1c9403380b305a9 0x23c612488c885ab)) (q (w 0x128c25082ad05a9 0x1c1a16ac15f0292 0x1e2a479c06700c6 0x13bc24548f58492) (w 0x23e61f2843e91ef 0xbdc44581ad0b55 0x196217bc4f3111e 0x1cec279c7450256))) (q (q (w 0x66443182f70e5e 0x155c2bf858105ca 0xab42b382490462 0x80c47642f7829e) (w 0x1d1432c812b0e76 0x16dc39788cd11ee 0xab41d182f70ad6 0x128c25284a1029e)) (q (w 0x13ca17bc163057e 0x1cbc39d82e510c6 0x15a42b785b70492 0x159e1568361072a) (w 0x155c2cb848b09e5 0x924118872f0e76 0x53c2b4856f0b6e 0xe5c1cc82f689e7)))) (q (q (q (w 0x53c156856709e6 0xb5415f84a30942 0x17c20a4c14902be 0x171c00142d58fb6) (w 0x19c0b842f78b92 0x13ce1f28370872f 0x1d322b3c0b901e9 0xdb20a4c1770292)) (q (w 0x1b34308417787ca 0xe422e3c5f50b2f 0x32c1c945c98f66 0x19662ef88ea8c23) (w 0x222e065827f11e9 0x48c095848d0e89 0x178434488f8919b 0xd3c20788310cf2))) (q (q (w 0x5260a482ad0e82 0x168c12b81b904ed 0xdce2ab83730b4e 0x862476c0b101e9) (w 0x3d247dc0f511b2 0x224c46e48fd80ba 0xc6429c87490676 0x1c94033840f058e)) (q (w 0x12840298389055a 0x4ac3284893894a 0x23dc39287350e8a 0xab428b81f70356) (w 0x58c12484a3029e 0x194644984a10ad6 0x153438a83730231 0xc6418f888f0f32))))) (q (q (q (q (w 0x1d2403382c70646 0x8c4328873f0e4a 0xab41248239046a 0x52425184a500a6) (w 0xe24250856b0ad2 0xeb43a0437382be 0x5241b9873f0ca3 0x1e4a1b9c4a10ad2)) (q (w 0x1be441883931116 0x1cfa37cc40f0cf2 0xd6c1d1488f8292 0x15bc11c87411127) (w 0x102420786510942 0xab444c874891bb 0xdcc44788dd0b6e 0x9242b7437382be))) (q (q (w 0xe14010800a9133 0x8ac0c68555040e 0x1fec0be8135035a 0x4ec1af800a91bb) (w 0x21843fd822b0aae 0xb7c171840511ba 0x15bc2ed83ad058e 0x12840ad824d02fa)) (q (w 0x5f602987fb0946 0x9642ab834d10f1 0x8a40d883eb0332 0x128c156820311c2) (w 0x15bc1d6872902c6 0x1ccc02987fb0942 0x9241b9843702fa 0x1016152848c82fb)))) (q (q (q (w 0x17bc2edc06701e5 0x32c3a086f90bc2 0xeb40cc825511ea 0x23842b782290362) (w 0x5f40b182490406 0x128402982ad0ff6 0x6e412c827a82fb 0x1be61c483b28bc3)) (q (w 0x5260a4817d0e7d 0x16420bec12b02e1 0x18ac37682170a82 0x19c407945d98bb2) (w 0x20942a388788c57 0x1d04156857507d6 0x17c42b988528ddb 0xfac13780f50aae))) (q (q (w 0x15bc03382310162 0x1c9437683ad06b6 0x57c44784a30942 0x1bb620788968947) (w 0xdce1b984a30e99 0x2c4251c06701e9 0x214e033817c904b 0x155a430c40f0e51)) (q (w 0x21e2447c35f0416 0x1cd243cc3d706aa 0x1c920a4c14906e6 0x2244163437382be) (w 0x225e44f86949123 0x21ca46ec43f014e 0x183247fc3eb0d12 0x9bc44649018df6)))))) (q (q (q (q (q (w 0x24162ba890387d6 0x155a483c4cd0b19 0x163a12ec25f04ba 0x1a1212fc4d504da) (w 0x9ea342c2dd0f9e 0x65c13d47cf8362 0x65413e49098326 0xfac3d2427984f2)) (q (w 0x9242b5427d8aea 0x242e1ad83828f4b 0x173a486c6fb0d31 0x11ea2e7c26f07e2) (w 0x244610c890f8a8a 0x1eec489c8ab0b21 0x245613780bd07e2 0x5ca48bc3ad0add))) (q (q (w 0x10841c9491980ce 0x150c24b491b8566 0x1eea48fc391123b 0x312490c0b307e2) (w 0xebc2b64923812a 0x249e3d980ec924b 0x244c1b649299236 0x24ae2ba83f11227)) (q (w 0xdb2496c4fb0b59 0xb54076492f87e2 0x24ce1d8856c9263 0x24d625b85bd0ad5) (w 0x24de0c981950515 0x24e6259846f0955 0x24ee003800501cd 0x9ea49ec85f05b5)))) (q (q (q (w 0x10ac1d0493f84aa 0x80c47288f09283 0xd8421383a091cb 0x3741b183a49287) (w 0x251e06580ec928b 0x252623c853d0b19 0xdb24a5c0b31255 0xdba4a6c78f0f9a)) (q (w 0x52c113494f910a 0x3b24a8c195040a 0x902076c2d90ce2 0x8ba338c05100a6) (w 0xc8428949538246 0x141428387f492ab 0x25662a1849a92af 0x12a23cfc79f05ad))) (q (q (w 0x1b7c364495b88de 0x1eec3e683908d93 0x125a4aec34f0566 0x13ec28f495f89f6) (w 0x258e29e849692c3 0x1a722c9c8ab0b25 0x1a4c350469d8dbe 0x202640484788d43)) (q (w 0x1192355c6cd0d55 0x1a92232c3430856 0x13342c746a59202 0x259615684ae9203) (w 0x15ba34fc6cd0d3d 0x9543e746cd8966 0x194a3e7c22b0452 0xb6c29286538d92))))) (q (q (q (q (w 0x8f2364c065067e 0x209c36e496782c6 0x15d436ec55b0b22 0x25a63ce86d8904f) (w 0xe3a4b5c3f1104d 0x25a61a7855b12d2 0x224a4b6c7c90f19 0x29c4a948938756)) (q (w 0x25be27085a492a7 0x19e24b8c2b30ec5 0xa4c1c8847d121a 0x12aa33cc46b0566) (w 0x1b8c2ad490d8092 0x195e16c86570d26 0xa4b9c33f05b5 0x12c425545d58baa))) (q (q (w 0x594120497588de 0x25e612a828a92ef 0x8aa4bdc3f10b21 0x75c11e497d828a) (w 0x1e2c0e9824092ff 0x16040cc89818406 0x261623584989307 0x25e24c3c6d90ab5)) (q (w 0x8aa4bcc78b1302 0x23bc16b48e991d2 0x53c13f824291df 0x262e12c85569313) (w 0x2636159846b0935 0x25e24c7c1ab03ed 0x80c114898110da 0x264e0da85aa9323)))) (q (q (q (w 0x24aa350c6a10bed 0x3124cac0b3069e 0x26660048997800a 0x1aa2027c04f0479) (w 0xff41c046a98dbe 0x266e05e892e8dbf 0x25324cec46f094d 0x15d448a494d869e)) (q (w 0x1c240f28748922b 0x17f631e85fc933f 0x26862d1854b091d 0x1e324d1c2930ef1) (w 0x6cc0a549a58842 0x167c2f049a7804a 0x239612488e48bc3 0x173a48dc0d31235))) (q (q (w 0x107c18845cf817a 0x1b260f286c88623 0xa436c98110d9 0x172c00145d38ba6) (w 0xe2e880028b97 0x6422e8c6170321 0x189c10041918c32 0x185e32d82dc8403)) (q (w 0xb7230cc65d05b9 0x198c16e46278cc2 0xb7633282dc8cb7 0xd6218bc667062d) (w 0x1a5c23643598cd6 0x1976369854888db 0xc5a2a4c6d50a91 0x1bbc32e43178df6)))))))) (q (q (q (q (q (q (q (w 0x17de34985f68cbb 0x179a2fdc63d0bf5 0x1b9c32345e78c7a 0x191e37386b88c7b) (w 0x185a2e8c6e70ba1 0x1b9c1ac46178dce 0x11b6373846c86b3 0x172a330c6e90d61)) (q (w 0x1ba40c845cb8dd2 0x186637486188323 0x181a300c6d70c01 0x1b5c32046078dae) (w 0x192e36b864a8c83 0xa100c6d70401 0x1afc31340038d7e 0x190e34386428c4f))) (q (q (w 0x196a2e9c6870ba5 0x18ec2f2465b8d0e 0x182e31d860a8bcb 0x90a312c63b0c49) (w 0xb843d7463b918a 0x199609589108cc7 0x199e09587fd0429 0x19ae0fe81fb0c65)) (q (w 0x1a1e10e82170252 0x8ac474801f0295 0x200c3ca86668d27 0x1a7448782148ccf) (w 0x163c37b86f10bbe 0x12aa34bc12b099a 0x6e42d346b182be 0xe1c17e854d09ea)))) (q (q (q (w 0x1ae61fe87b90702 0x1afe2ae87e9042d 0x1732369c2b30e71 0xe3c1c98357056a) (w 0x1b5e09d822a8dab 0x1a7c23d46e78406 0x1a5c10a853d0c5e 0x10fa374c4cd0256)) (q (w 0xa341c246ef87a6 0x1a5c2a086e88df7 0x12bc27c85ae8d2f 0x89a374c54b0ae6) (w 0x254410287af8052 0xd4c1a888448fd3 0x243e19d82da918b 0x24461f280b30fd5))) (q (q (w 0xb5607a82d506e1 0xb6a4a8c3e50166 0x15c46248d391a6 0x1f6c40f82169353) (w 0xeb42b649ab9006 0x5440a98632935b 0xa40da814a8c67 0x169c2a782270452)) (q (w 0x1fa411449af8b56 0x103440b47e9840a 0x26c6267851c902f 0x3d24d9c54d0749) (w 0xc2f549b5815e 0x17ae01e800381ae 0x137a4d4c05b1351 0x1b824dbc65b0d6a))))) (q (q (q (q (w 0x10fa2b2c5650b2e 0xf561ea89b9881a 0x1f6c3de879306d9 0x26ee21f868b0d12) (w 0x26e24dec5810b4d 0xbfc03a49b987b2 0x2a405785ea937f 0x17e407a80f302e6)) (q (w 0x26122f5c0670c2a 0x2a42e949c189f6 0x257e235895e9387 0x2716033829305b5) (w 0xdb419983391351 0xf94059844501ea 0x1b8c34886e50bf2 0xcce2b186db0fb6))) (q (q (w 0x1cfa4d4c2810b61 0x38c38a43338666 0xa34053884c938f 0xcec16d80f5088a) (w 0x2274348835b00ce 0x158c37285f90dc6 0xcce3a583330e82 0x2402426c3e30889)) (q (w 0x15e42c849c98aea 0x21ea4e6c2691397 0x70c2d749cf899a 0x70c2d949d18382) (w 0x80c11649d38382 0x3cc01e817093ab 0x275e30a85f900ae 0x7a426e86610c45)))) (q (q (q (w 0x1372330c1a105da 0x6844ecc6170d5e 0x27762e8862093b7 0x185c33449df83d2) (w 0x35c2f682dc8cd3 0x7a22f6c6e513ae 0x185c0cc8621037a 0x6744ea827504e6)) (q (w 0x29c04885ed0246 0x19c19a80f501e6 0x158c37285f90666 0x278620684170612) (w 0x80612982010c35 0x111421f833d13c1 0x1d342b186e30d22 0x278631282dc84a7))) (q (q (w 0x27440cf84d703d2 0x209c20684130b1a 0xccc19e87a10aea 0x111436d86d90f7a) (w 0x278e2b186e30d22 0x279626b82990d35 0x252626b82e91291 0x1a4421f89e304a5)) (q (w 0x126a129c5630dc6 0x1a7c37049e3807e 0x11ac2b0847b13cf 0xdc414c88c493d3) (w 0xc4c24b429986da 0xf44f149eb861a 0x27b62fc86e493c7 0x11e24f7c56101e6)))))) (q (q (q (q (q (w 0x55c1cb49f188d6 0x1d34425822c93e7 0x197a4fbc20313eb 0x29c4fb49f9865e) (w 0xfa430c49f781ea 0x27dc0de81e90c46 0x27de091819d02de 0x11fa4fdc2f313b1)) (q (w 0x17324fec2ef05e6 0x16ba4ffc65f0152 0x7a4284818f050a 0x18dc31286c113a2) (w 0x189c16e865b0a7a 0x27f44ed89e908f6 0x1e5437285f913ee 0x158c36c87bd0db6))) (q (q (w 0x20a0c7c413077a 0x4b40018039020a 0x27f42f640398122 0x3cc07a80910072) (w 0x105c209818f00c2 0x179c2fc8439077a 0x158c36d87950dca 0xefc04983588073)) (q (w 0x11ac284408386d2 0x16b4100830b0da2 0x24432380830b62 0x3cc07a86210afa) (w 0x6740b781e913be 0x20e3de89d3041a 0x1424361860b13e5 0x11ec29e85ad0616)))) (q (q (q (w 0x198404189d713d2 0x1e5437286150bf2 0x1b643de89d30db6 0x158c37186910886) (w 0x94c01c8443067a 0xccc2b186e30d22 0x8b42a785a68073 0x24e4f685628107)) (q (w 0xe12082c46b13c5 0x132c2d1416f86b6 0x110c18585ac831f 0x238c2c741e98826) (w 0xcce016800a8403 0x1d1412983eb0071 0x94e20b843e8073 0x10e6096805b02e9))) (q (q (w 0x29c2f3c09301dd 0x18862b281728bdb 0x171e07a85c702e9 0xb6c312c89d0dc5) (w 0xcbc14686478ac6 0xf405389ff02de 0x24c1e980f301ea 0x1594033843902e6)) (q (w 0xe41ec83e90e7e 0x24e204896c807b 0x91201ec3e50079 0xbb434d443981c6) (w 0x1af4284456585d2 0x1a6e2be85ae8cc3 0x105c2b185eb0dc9 0x158c3718691087e))))) (q (q (q (q (w 0x1b8201cc03d0072 0x234201ec5610d56 0xe43a245eb89f2 0x196c35a84da8073) (w 0x142636185088d6b 0x12a201cc0390e81 0xb6a35ec50d02c6 0x1d2a360c4431082)) (q (w 0x54c24d40398072 0x21061a8836a8d87 0x26ea459c5f91165 0x17e407949bb8166) (w 0x276e14b82d693af 0x23924efc2ad074d 0x20e4005858504b2 0xe8c2ab80e501ba))) (q (q (w 0x26b41ad83ad0b6e 0x1fa241cc2490406 0x155c1e5858504b2 0x245c2db84b708e2) (w 0xaaa3f4c9ad06b6 0x2fc1c0838305f6 0x11c441c49e9800e 0x92448b87e9096e)) (q (w 0x1a8407a47e98406 0x2324472814a8d43 0xa3416b48398492 0x17d406086550706) (w 0x38415680f30016 0x27a41d183a10196 0x22324f9c35b075a 0x25424fbc4170aea)))) (q (q (q (w 0x1fa44a8c73f110a 0x1fa601c806702d2 0x23d44bc89371071 0x104c206865a9073) (w 0x104c206865e92f3 0x26ee1f289ba93fb 0xdfc1c183d311b9 0xe0246ec35b075a)) (q (w 0x1c7a500c35b075a 0x17d432a88df13e6 0xe8c15680cb01e6 0x27ce1ad83ad0742) (w 0xe8415684171085 0x25441ad83ad13e6 0xe403387490676 0xa3436049518fd2))) (q (q (w 0x1d2439f833b11ba 0xcec36048dd80ce 0x19c46e8749110a 0x1fa401c89510812) (w 0x1fa645882408073 0x22c606582ad0751 0xdb246ec0bf0705 0x254621f87dd8fba)) (q (w 0x16123d7c7af0451 0x5ac28f49f3878e 0x5ae365847b130a 0x16b24c2c3630015) (w 0x259a501c43f0fa2 0xe43a049678512 0x281618e85128073 0xe82497c0b3125d))))))) (q (q (q (q (q (q (w 0xbf41554a07855a 0xb4c02c82bc9413 0x27ac2214a0b85b6 0xc2c183849693d7) (w 0x2a4f5c9eb141b 0x110a507c06900d6 0x2dc1b84415882a 0x14fc36e4a118536)) (q (w 0x28563e5843e9427 0x110a50bc6910dc5 0x6c03a4a19867a 0x90a00dc0890116) (w 0x15d43634a1b8196 0x16e42b646c789f6 0x287e2dd85a2943b 0x168a510c3fd070d))) (q (q (w 0x11c4864a2389c2 0x28961598842921b 0x10fc344879d071d 0x28a62658478944f) (w 0x1fca515c3eb1429 0xc7c16447f38676 0xac424b4a2d8746 0x211c22244fd89fa)) (q (w 0x1f2c47c4a2f8a46 0x16563d185948f97 0x52e11588e90295 0x122a3d1c9590f0d) (w 0x12a24acc4e50282 0x122a0a4c4a70292 0x12f42b54a3188de 0x12cc23784889467)))) (q (q (q (w 0x25fa51bc4cb146b 0xd6c1d2497f83b2 0x28ee0b289389473 0x13e101804f11e9) (w 0x10fa51ec5b71465 0x11bc0a4486790ce 0x12cc2b54a3f8966 0x290e28085ac9483)) (q (w 0x1752522c1a713b1 0x1b54523c0cf01aa 0xc5a524c65f05ba 0x140415783118622) (w 0x125a18bc7bd0f3a 0x29361c98a4b8fb2 0xdfa527c6010cbd 0xa4c4054a51851a))) (q (q (w 0x18c4b94a5388d6 0x1e7440a891e92e7 0x295632782d8923f 0xdba52bc3fd0b55) (w 0xfc44544a599012 0x29760728a3894b7 0x297e0a780df0481 0x11ea435c86b06dd)) (q (w 0xd545134a6188d6 0x15d43e485ae944f 0xef41e0836c94c7 0x299e237855694cb) (w 0x29a61bf802b0701 0x3ba535c7db06d5 0x2cc2794a6d8162 0x29be20788f889e7))))) (q (q (q (q (w 0x11e2403c807042d 0x1c24f3c55d13ce 0x189416b40718bc6 0x121c1c245e38abe) (w 0x189601e8496890f 0x1a8a017c073005d 0xc7c1d240738bbe 0xeb41d146a38746)) (q (w 0x29ce1d886de94e3 0x29d61c082fb0705 0x15a253bc4b70ad1 0x1441d14a798966) (w 0xd6c1d68a7b8742 0xebc2de856894fb 0x2a06270848a94ff 0x1172541c21f0915))) (q (q (w 0x240614a858812 0x12042b44a87800a 0x3ca544c7b91442 0xb041d44a8b80c6) (w 0x2a362a68a7a8583 0x13da547c4fb14c5 0x11bc24641bb8376 0x2076213881c9523)) (q (w 0x173a549c1b909ed 0x1f4c2d945cf8aea 0x2a5e2048442952b 0xe8254cc50f0a65) (w 0x9fc1224a9b8592 0x2a7e1b083a2953b 0x1fc2550c15f0311 0xf4c0c74aa38b76)))) (q (q (q (w 0x84432e418f88f2 0x2a9e2db856a954b 0x902554c3fd06fd 0x6cc0a34aab82be) (w 0x2ab612382288367 0x2abe123813d10b9 0xe9c1d182c51309 0x2ac60e88512930b)) (q (w 0x221e1f2888710fd 0x2634159816d05ad 0x2ace1d8856882db 0x2ad61f185750f4d) (w 0x6c455bc02d028d 0x152c24581b18912 0x16dc27087f10b46 0x126c0e381549573))) (q (q (w 0x11bc3584abb892e 0xf8c2ba8a02957b 0xd7c05f85d6957f 0xfdc1b0881c9583) (w 0xa400e8182903b 0x19ae33582169587 0x20a62ba826f1051 0x2af2562c4f1091d)) (q (w 0xd3c33c4abd896a 0x26343ec83928cf3 0x1a2453747d98566 0x2b1e207878f0f3a) (w 0x26ee47a827f1375 0x2b0a564c3b11439 0x30436b4ac3835a 0x1fde07287f68daf)))))) (q (q (q (q (q (w 0x179a565c0cb0bd9 0x27b407a4acd8166 0x58c4ad49ed8abe 0x2b3e265847a92b7) (w 0x23da3f3c7e7071d 0x98c2d44ad18282 0x2b5617882d295a7 0x16b256bc2fd0551)) (q (w 0x1eea56cc575081e 0xc841634adb87c6 0x1ac456fc4a915bb 0x2b8e125856e95c3) (w 0x2b8a572c2631025 0x16e45594ae78766 0x2bae1bc8a3495d3 0x20c2576c31b08cd))) (q (q (w 0x7a60f483070a7e 0xaa2577c24b0ad5 0xd1c29d4af1805a 0xeac36f4af389ce) (w 0xc0c0dd4af586b6 0x13e124804e8377 0x1b9a181c35b14e1 0xfe433146e7848e)) (q (w 0x27961f689e48cc7 0x20e218bc41f062d 0x1c06448398492 0xd7c4f440c7818e) (w 0x159617585648193 0x25224f4c4bd1571 0xcc418b494985d6 0x21962358864862f)))) (q (q (q (w 0x121a4e1c0af1385 0x169c2d580830a9a 0x121e552836e8107 0x29c62b089ab0db5) (w 0xdaa55cc1310431 0x7c429d4af7927a 0x11c42ab4af989d2 0x2cc03382d495f7)) (q (w 0x1cfc44284c30e4a 0x152257ec3d3097a 0xbdc0de85d103fe 0x16ac35785731096) (w 0x132c26e88c50b46 0xc1c15b812d024e 0x22f423e847905da 0x204432a869f138a))) (q (q (w 0x11ac2c388a90ce6 0xac4282849683ff 0x11f423c812713b2 0x11ac2c3869f0d56) (w 0x1d041248924824f 0x49c339894f069e 0xf941f787430166 0x221457e81ff07ba)) (q (w 0x1c942db85170e7e 0x1d1425b87470986 0xbf42d54127897a 0x30411082ab03ff) (w 0x1d0c5398aa907fa 0xd6c4d683ad0072 0x9242b642f78e82 0x26ba2a4c3b107df))))) (q (q (q (q (w 0x26042b6884b06f6 0x1c54065824910da 0x1d0c20787990f2e 0x49c17b82b30a92) (w 0x12dc3a385b7097a 0x1e94261872500ce 0xbec57841278b6e 0x33c1c842f78916)) (q (w 0x2bba2a4c2b306ae 0x1cc23e456d8986 0x1ecc3c740738432 0x151c489479981de) (w 0x121415547b38a82 0xacc24b4913805a 0x16aa57ec46b135f 0x111257fc4e904ea))) (q (q (w 0xe4250bc55b142e 0x133c23c4b018566 0x1372581c5430522 0x150c23e8479034e) (w 0x2bb6576846089bb 0xefe1df83c10875 0xf060df81c70a45 0x2aa2521c53f1485)) (q (w 0x1e543324b058756 0x148c0d089b6960f 0x1f4c4964b098a3a 0x2ab61018aac9617) (w 0x2c362bd84190b59 0x2c3e06984210fcd 0x106e069841b071d 0x2c4620c841f0fe9)))) (q (q (q (w 0x236e2af88db0dc5 0x3ca3cdc1fb0f35 0xbac21f4b1381a6 0x16dc2b44b158886) (w 0x2c662608ae2962f 0x2c6e3fa829108f1 0x2c763ad85b70ead 0x203258fc5b70ad9)) (q (w 0xadc24d4b218972 0x2c963d582409647 0x11bc0af84b50951 0x1c4619e8710964f) (w 0x66229ac5150a69 0x153c2c0824102b2 0x4cc2e986029653 0x186c30381549657))) (q (q (w 0x2cbe1d78a1c965b 0x6120ffc2fb03fd 0x168a598c18b003e 0xf340814b338a9e) (w 0x545954b358146 0x1472595c215042e 0x1ef428085ad0612 0x2cde37086cb0db2)) (q (w 0x2ce620f82af0719 0x9da59dc0d30f31 0x232259ec193032e 0xb142554b3f848e) (w 0xa3c4224b4182c2 0x1b5e12386d69687 0x2d1621080d3071d 0x1b6c2ef87db1065))))))))) (q (q (q (q (q (q (q (q (w 0x12416348338dca 0x2d2603180f4968f 0x1ef43d6c5750f59 0x2d3605c80f09697) (w 0x12725a7c2cf0939 0x103c55f49df93be 0x2d4e26a87f496a3 0x12b25aac0b10439)) (q (w 0x19c3104b57855a 0x914156861096b3 0x122c55b84888c23 0x2d6e20185a8956f) (w 0x2c125aec3af058d 0xd6c5344b0586b6 0x20641d14b5f87fa 0x2d8e101823c96c3))) (q (q (w 0x2d960d181a908f5 0x1e743de87930f0d 0x7ec0fe863296cf 0x2dae2e689fc96d3) (w 0x16323d1c2b30f45 0x1e5a5b6c57707b6 0x20641d44b6f81a6 0x9fc50d481981c6)) (q (w 0x1e7440a87a29437 0x2dc614989108f47 0x2dce55d85d30c11 0x1a5a5bac1230439) (w 0x1a740b54b7784de 0x1bac37886f3102a 0xacc4af416b88d6 0x29845a586988de7)))) (q (q (q (w 0x1e1c2a189ae92bf 0x2b6437f867d0d52 0x105c5854a61881e 0x110619d84409697) (w 0x2de626884cf0fe9 0x26ba41ec83d1259 0x20f437f85430d52 0x1aa615984fb125a)) (q (w 0x222241ec12b0429 0x1341644897912e 0x2dee149836e809b 0x20a232bc2ad0cad) (w 0x2df62ad86db0f42 0x2dfe20985050b59 0x26ae05c82931355 0xf6e14983db1081))) (q (q (w 0xacc1aa84190719 0x17462e886ae9703 0x126a357c1fd0005 0x19a41a04b838c66) (w 0x4b414d847c8683 0x2e1620f865e8cd3 0x19c2b188b30dc9 0xb6c17784449167)) (q (w 0x2e45384b87866a 0x2e261f8858c94e3 0xb6a31ac6350509 0xef42c64b8b80ce) (w 0x99c2c74b8d8aee 0x2e3e3fa85798af2 0x1fd25c8c2470f15 0x1441634b93833e))))) (q (q (q (q (w 0x2e5e2ba892c972b 0x2e6629181a10a39 0x2e121f0c3e10889 0x33c06a80110b9a) (w 0x1634175851c970b 0x1b2c36d87a109a6 0xfac4444b9b8dc2 0x8740928686973b)) (q (w 0x2e8629e8498973f 0xaa25d1c4fb125a 0x6a42924ba58042 0x15c06a80f0974f) (w 0x2eae06985e69753 0x1f82420c3bd1081 0x55a186c30d061e 0x2eb60b88175037e))) (q (q (w 0x3d25d7c06102e9 0x1b942fc838d059a 0xd3c1b786d90f3a 0x2ec62b086db0fb6) (w 0x2ece1c882cd01e1 0x29945d98b8501e9 0x1e7437285f91762 0xdb41b782ef0db2)) (q (w 0x158436d87db069e 0xd3c5d9836e970b 0x2e160598b849763 0x158437285f90945) (w 0x2ece05c8b7a8947 0x2ed614a82af1089 0x2ede5d189891001 0x2eb25dcc1650955)))) (q (q (q (w 0x15f44d44bbb8c0a 0x15f412885b09353 0xd0c1a382e4977b 0x78430d4bbf88c6) (w 0x182c0ab41e383c6 0x55e15782b305ba 0x2682305c9f50e69 0x13843f8826316ea)) (q (w 0xa3c15a8bb493eb 0x2ed62dd874296eb 0x26da012c0250365 0x9ac10e41b385e2) (w 0x152c2444bc1824a 0x2f1625884889787 0x2f125e3c4ef028d 0x37c1214bc588de))) (q (q (w 0x71c0e28a629793 0x1f363e68b009797 0x12fc09c84e50915 0x2aee4f18aba979b) (w 0x11f2548c4b51521 0x133423f4bcf88d6 0x2a4609e8a9097a3 0x2f4e0f581ef0331)) (q (w 0x2cfa5eacabd0e8d 0xa1c0cc4bd7827a 0x212c2d34bd98512 0x2f761018aaa97b7) (w 0x2f7e55585530d61 0x2c54523830705b9 0x103c05b844307aa 0x1b8c348840f12d2)))))) (q (q (q (q (q (w 0x156c36c879d1062 0x1b6c3ed8177069e 0x2a0bbc34f0ab6 0x25a606f83d581b2) (w 0x212c0ac82890486 0x2f225f0c6e7155a 0x9840cc4be382ba 0x90c0058159012e)) (q (w 0x4d45ec8b2917c6 0x2f841018b3f0f5e 0x212c5ec880e812f 0x175204bc09704ea) (w 0xa545a1480f801a 0x2cfe06f800a9653 0x2b605680b70ba9 0x60a5a1c5030b5d))) (q (q (w 0x2c9a5f2c84b039a 0x118a5f3cabd12aa 0x1d325f4c5bb0686 0x140c28f4beb8b76) (w 0xacc3cf838c97db 0x2f7e25c8bde8f3f 0x288c25f84e11785 0x2fbe06982849787)) (q (w 0x2f7e3a48bdf0e8d 0xb4a5f8c1a30265 0x9bc2c942eb85d6 0x12aa2c9c99b07e2) (w 0x12a256fc4bb15be 0x211c2914bf392aa 0x29bc1f287dc97eb 0x8945f247dd869e)))) (q (q (q (w 0x8ec5618bd894df 0x265e04a89969587 0x2f96114884b0f9d 0x253a5fbcb850e95) (w 0x10843c7867b0fb6 0x238409d89690e2a 0x2fe6065834f155e 0x1d1c3a683f112b9)) (q (w 0x8f40ac815f1096 0x39c06288e51586 0xd9c5fc8095132e 0x32c5fb82030712) (w 0x212c495874c92bb 0x662495c34f04c6 0x4d4238809b1196 0x23944788bd70016))) (q (q (w 0x23d45ee8be51256 0x2fdc120815d1302 0x232e059895d0406 0x6640f78b470315) (w 0x1ac40ec89550642 0x154c12184bb0f56 0x1cd2495c2410412 0x12ec2b548cb9196)) (q (w 0x265e09c88f692bb 0x232c12582470e79 0x143425448cb970a 0xd3c3e688a69587) (w 0xc5c1578a548f9b 0x29562dd8a22914f 0x6624b1c4fb12c5 0xbec1544b4789de))))) (q (q (q (q (w 0x238e471890685f7 0x122a3cfc4090f3d 0xb4a483c48d15ae 0x27445f64be58a32) (w 0x122c0158ad697db 0x8143f74ad7891a 0x2d4a3f7c229045e 0x20241b54b5389a6)) (q (w 0x63e0c7836a9013 0xb621b5c2a91091 0xa4c4044bf98caa 0xfdc1ff82e49013) (w 0x19ec3ed848697f7 0xa4c1a78b010cf2 0x84423e448788d6 0x1f6c3ca865d06de))) (q (q (w 0x19e648a88ca8423 0x24aa48acb850f0a 0x291c16e4bfd82be 0x300615a884497ff) (w 0x1e742fb88111761 0x2b7a5d8c6290c62 0x19c40054adf82be 0x301605e87dc9807)) (q (w 0x1bf2603c38b0935 0x13042b746fd94d6 0x302623a836e94d7 0x2e1433c87c50f09) (w 0x136e2e884da9817 0x174640886f51051 0x28de28e828d146d 0xacc3c3853d1495)))) (q (q (q (w 0x30146054a4b8d52 0xd1c1544c0b9196 0x303e1448244981b 0x119a608c15f17ce) (w 0x15d42c94467868e 0x19da609c34f0b27 0x302c2b64c15913e 0x1304577456d922a)) (q (w 0x3066125895c982f 0xacc57e8be514b1 0x195460c877f08d6 0xdbc3368673102a) (w 0xd3c60b87791346 0x15b405c86790f06 0x15b648a8c0b1196 0x145233cc40f1299))) (q (q (w 0xd3c44349158686 0x253616384ae910f 0x66252cc4211675 0x9142a982091586) (w 0x1f0c2b64b3b97b2 0x2f96207856d97ee 0x221a5fec24b17f9 0x15b6465856d17ca)) (q (w 0x63a443c4fb1495 0x19ec2b987db0f2a 0xa4c1a78b01090e 0x15cc0c7448788d6) (w 0x63e3ed87950422 0x174c35386091575 0x4c40c780cf01aa 0x294c149846b090e))))))) (q (q (q (q (q (q (w 0x63e15980b9069e 0x84628e88470885 0x1564577818f0fbd 0x63e2b688cb02d2) (w 0x15b40c7895d0e8d 0xa4c3f2418f8496 0x29043b444878256 0xc6423146098ed6)) (q (w 0x12f43b947e5863e 0x15144054773896e 0x249c3c74487890e 0xab40a789388f1f) (w 0x1e742cb838d02e2 0x78a317c6290c5e 0x181e5d681750c0e 0x132c0f184f90a41))) (q (q (w 0xb2c2d585cd094e 0xe341e98295055a 0x1e7436787bb06de 0x183c30686150fb6) (w 0x8740fd82630c0e 0x124c1a7862f11d6 0x1e3c06780d508de 0x121a290c0b900ce)) (q (w 0x78a243c12b0526 0x177c0ba88eb03f6 0x249c58041e38c2a 0x87457286648c1f) (w 0x1c941a784868c5f 0x23aa243c18f0172 0xa345ba88cd03fa 0x12cc237836f0722)))) (q (q (q (w 0x17bc3a387db0f3a 0x1064078860f0be2 0x2e41a78bb10f32 0xdb2332c0670e8a) (w 0x1e3e1a783d3182a 0x12cc23788cd0a41 0x30541b7828d0e92 0x19c106878f13d2)) (q (w 0x1f0c24387450e4a 0xd3c05c818f180a 0x18cc12882168a43 0x125c24e85b50a8a) (w 0x78c3558703024a 0x1a0c33f86810bbe 0x1d1c27d82b3071a 0xdbc14a85cd0a42))) (q (q (w 0x1e3c4f48749182a 0x33c06a820d069e 0x121c3a280670cca 0x78e05c818f0e4a) (w 0x10641c58b2911dd 0x35406781e3083e 0xd3c24380670cca 0x78e0c780b90e4a)) (q (w 0xd3c4a780671261 0x1d1c25987a4890f 0xd3c24380670c1e 0x1cd40c787250166) (w 0x18541cb448783c6 0x16ac1e9836d0cee 0x212c4648123036a 0x26045ec80a7029e))))) (q (q (q (q (w 0x80c47a886d0482 0x32c06987150492 0x63c392834f090e 0x1f0a0c7c1e30e6a) (w 0x26ea1cbc18f158e 0x78c39a83970196 0x63e0c787c3081e 0x12320f1c1270e69)) (q (w 0x2e8a1cbc489178e 0x256a243c8150f7a 0x10a43e0452183a2 0x16a2088c1170222) (w 0x236410e45b589ea 0x63e0c78bf68c1f 0x1af42d584e90331 0x19962d3854b0b02))) (q (q (w 0x1a0627481ad0a65 0x28d23c7c1ab0a75 0xbde25e846f05ee 0x1e3e55b878f0915) (w 0x1e6655b81ab0915 0x1eee0fe81fb1705 0x152c2c086bd0331 0x122c0ff8af08f83)) (q (w 0x16dc4b7854b0912 0x28c2423c4bd09c2 0x10bc22e48cd8962 0x2140e781f691df) (w 0x15c0794927811a 0x17c44018b9e80af 0x257612a82769263 0xe5a4ddc163181d)))) (q (q (q (w 0x50c47b4a318552 0x28c1e6836491ef 0x82443782610147 0x1f40ed894c879b) (w 0x9c4df407d80fe 0x1b5e10186d6929b 0x2f724dfc3ab16bd 0x16ec5794a41848e)) (q (w 0x106e1aa841a9497 0x2eaa03ec1d500f9 0x8845374a538162 0x229e19888a694df) (w 0x2f820abc2b502ad 0x2cc52c4abb848e 0x2b1e2a7824494b3 0x11e2572c1a90a3d))) (q (q (w 0x16dc53b4af396f2 0x2dd642587ee96bf 0x23325c1c2f50551 0x16ca0d8c46f0362) (w 0x154c27c824504fe 0xab406584ab095a 0x1e743de8831071e 0x26f40cc4ba3881e)) (q (w 0x7645f349bd9096 0x19c09588fa9757 0x200c3ca862e91f7 0x1ed4077462f8256) (w 0x2c1a1abc357019e 0x2ba439547b59006 0x18b2583c7310e4e 0x2bac1d94bb18c5e)))))) (q (q (q (q (q (w 0x2bae5af84e113d2 0x27a45758ab305ed 0xbde25985b709c2 0x2bae1fc840105c9) (w 0x1bba5e3cbf50885 0x17e4207862f0d2a 0x19c2db80f50be2 0x55a377c7490e8a)) (q (w 0x5f446f84430816 0x165c32a8695099e 0x17d42fc81e10f6a 0x4ac07a85c70be2) (w 0x1bbc3a280670676 0x1a543ff41578e6a 0x1bbe19d80f50bf2 0x1f1439f8ab30e85))) (q (q (w 0x19c5d847b58b0e 0x1cfc3a1874507fa 0x1cd42c387c5031e 0x17cc077415782ae) (w 0x34c5d8c4430fff 0x1bbc3a44bdd8822 0x19c0c784b30f6a 0x1c940ab82f70e4a)) (q (w 0xe1a0abc74b0712 0xa9420282f78052 0x29241aa8830870f 0x1bbe02e832f059e) (w 0x6623dac1e90885 0x128c392483182c6 0x45a0abc15717c3 0x22a5f2c42f00f6)))) (q (q (q (w 0x22e03d81170636 0xc6e276829f091d 0x2fd60d3819d0a49 0x21ca5fbcbfd0e95) (w 0x32c5fb48738d2a 0x17e44394bf78712 0x21ce1e98bf701de 0x12ec56f80510d61)) (q (w 0x2cc40da814c95bf 0xcec5ee4bf7830a 0x6bc5ec87490e2a 0x11bc2d4823d17ee) (w 0x2ff456f854b0aa6 0xe2425d8b1f0496 0x55c439874b02be 0x2f76558818690e7))) (q (q (w 0x9540e6c1cd0331 0x2b7c0d68553047a 0x12ec1258bfd030a 0x874091874b02be) (w 0x55c1c4887304c6 0x103c3c98ba290e7 0x2b7c2a9823d04fe 0xe2425d824b17fa)) (q (w 0x18a43a587bd02be 0x18a63a1815710e6 0x32c19d840f1761 0x2c7c125873b1256) (w 0xe24314873d0e6e 0x3062314c15702be 0x57c57047378b72 0x21ce19b851c8e77))))) (q (q (q (q (w 0xcfc495cbf90be9 0x1d2a570cb4900c6 0x18a60ab86290e6e 0x101239bc46f0e75) (w 0x18425d8c46f027e 0x9fc27c84ad0f56 0x2e8c29f87930b5a 0x18463de879d081e)) (q (w 0x18a43a1855f0db2 0x2f725d1c15702be 0x86435881230642 0x57c0fc85530f56) (w 0x11ec1788b1097bb 0x83c40d8b4308fa 0x1cea107c5410a8a 0x11ee2a98bdd121a))) (q (q (w 0x8dc5ec81371541 0x4de06f80d90016 0x1a02550cbab164d 0x230459d82450bd6) (w 0x98c10b81f90a82 0x17ae0af85bb0cca 0x83a332cbf30dd1 0x83e10e821903f6)) (q (w 0x61a332c54b0cc9 0x57c2d481af118e 0x1a060c7873f07fa 0x2d0c07880d50cd5) (w 0x85c0c3854100aa 0x19943408263035a 0x66c10781230262 0x26ec3a2827f17b2)))) (q (q (q (w 0x1e540af8c11048a 0x17ac23d87490db6 0xff42fc86d90f7a 0x1b942ef818f0e7e) (w 0x17e446083890abe 0xe4a107c55f0dca 0x2c3c21084f916ae 0x1ef4107871501a6)) (q (w 0x1cd42af86d90f3a 0x2e8c0ab815f0c52 0xb742678872841f 0x9ac30e447b961a) (w 0x4bc33544cf84ca 0x11ec28184cf043a 0x3540678a470ba6 0x2ae414b87fc819f))) (q (q (w 0x33c077412f8262 0x1d243de85f9062e 0x12d43a2812f0972 0x2c0c32f40cf8bbe) (w 0xc5c1c786d506aa 0xaaa098c79d081e 0x33c39a447b85ea 0x1b6437087950d96)) (q (w 0x83c2ad86e50db6 0x85a067c62902ae 0x154c11e415783f6 0xab427c827f095e) (w 0xe3c1c987e70f26 0xe32107c79d0f7a 0x16cc3c984f912ca 0x18a65f989388bd7)))))))) (q (q (q (q (q (q (q (w 0x1842332c29f05c9 0x3002340c4b902be 0x1ba616d82d90522 0x1f9c36a830f0cc1) (w 0xad43cb46618726 0x108410742b580b2 0x1e5e2e58bba8dab 0x33a3fec63f0539)) (q (w 0x32c4c440cf8162 0x15e06a805690e7 0x1cd215ac0d50569 0x7243c940cf819e) (w 0x198633087e7071e 0x16e41d88a790d71 0x1e743de86608f27 0xec45af87928cc3))) (q (q (w 0x1f9e12b82768f27 0x230601380210109 0x2c5422189b913f1 0x199c05386fa918f) (w 0x187c28446678c5e 0x1bee1558aa88a13 0x4442d4807d168d 0x11bc1228ac70412)) (q (w 0x1e743db821680fb 0x29b42f885ef1006 0x3d2088c0d30162 0x1ede05880671262) (w 0x6c627084b10361 0x14da498c5550479 0xb924b2c4e9035a 0x32c3ec498989da)))) (q (q (q (w 0x27e611e823f029e 0x5f2495c92b01e9 0x4ba352c98d0d4a 0x17c42e988030f2a) (w 0x1edc1ab80f5099e 0x1a940a881530162 0x183c07a435780ce 0x1222352c0b10c1f)) (q (w 0x18ac16c47b786f2 0x2f0c2bf86648c57 0x15fc5114ac79446 0x28d428583790cca) (w 0xde65af84e1147e 0x132c1c2828d1105 0x2b3c50f48838a9a 0x199c41e854d0a8a))) (q (q (w 0x199e095879507fa 0x98c52b88830b4d 0xff431780a70cce 0x17e441246678f2a) (w 0x442412c5610dca 0x177c33341118842 0x27d241ec6e50db6 0x14da441c385014e)) (q (w 0x200c3334a3f864a 0x1fc21781188ccf 0x11a45148a1e959f 0x58c28684af0a96) (w 0x22f415982ad0e8e 0x14361fe8385051a 0xab4195807f0e29 0xe3c1c884090842))))) (q (q (q (q (w 0x1c545ec8ace8657 0x143c19580cb01a6 0x287c27382e50686 0x15341a6835d166a) (w 0x11f2195c19707fa 0x662096c12d052e 0x16044cb8bd31532 0xe3e25f84e10a96)) (q (w 0x198c3dc84e705c9 0x10a408887148723 0x4462bf85a704c6 0x13a408887e707a1) (w 0x15fc1ae8a1f0b4e 0x1d1a088c73507fa 0x14dc25c84f915fa 0x287c2c08bd31496))) (q (q (w 0x44417284e7068e 0xff42b086d9102a 0x24a45ef41118e8a 0x60c0248055008a) (w 0x29c05f82250016 0x91c0ac82ab070a 0x2a024c0d30dae 0x1b5c1238bd917c6)) (q (w 0x1c5421483d101f2 0x15fc1ae85a70092 0x26f40f5851705c2 0x2bf2024c3fd15fe) (w 0x12e427c8747007a 0x139c1a38a4b0a6e 0x7ac3a2804905ca 0xff40888aff137a)))) (q (q (q (w 0xff453486fa807b 0x246c59087468093 0x10bc192831f0e2a 0x3e62b086d90f3a) (w 0x46c0588b490e11 0x3e45f48a530e2a 0x1cd42b086e50bf2 0xe3c56340f987fa)) (q (w 0xe3e058862e8557 0x2a0a214c0950185 0x28f43f889e90a96 0x10be25e84e11446) (w 0x282423ec54d1551 0x8840608a570b4e 0xa343cf845c8a1f 0xe44510834d0686))) (q (q (w 0x18be1d883fd14e6 0x21a36bc34311dd 0x117408e8021064e 0x1b5c2978a09129a) (w 0x1ee4510834315da 0x143a193c3fd0722 0x2bfc193439187fa 0x10241a68786864f)) (q (w 0xcb4146845d1552 0x1e7432a88a105ae 0x29c07a85ef0bea 0x1dcc15980670c5e) (w 0x1cb41d883fd0ad2 0xec41fe8a888a1f 0x169c240847c8a5f 0x2ba423ec3fd14ae)))))) (q (q (q (q (q (w 0x151c58044818762 0x1dce57f89bc8df7 0x33a3cfc42116dd 0x29c25147b9841a) (w 0xcd41f484448fcf 0x2684112838487d3 0x7b60f68198844b 0xa34477c2b31179)) (q (w 0x221a441c8831253 0x2922354c6a90a7e 0x110c0f486ef136a 0x1a4420789b9162a) (w 0x1b8c2fc879d0f7a 0x7a62af86e50db2 0x26d2377c05b148d 0x1e743da405b80b6))) (q (q (w 0x294416b47b58f7a 0x1e1c159834d110f 0x2ee05d812e9343 0xa724dac2830b65) (w 0x27a616c82d30022 0x1c524ffc0b513fd 0x91c06580d3012e 0xbe417a8488812f)) (q (w 0x20f439a43498692 0x16c422483d8e8a 0x1e1c580841901aa 0x1f9c1c1834d1672) (w 0x228416b82e9051a 0x22741db80670a92 0x1b6437185f90f3a 0xe242b182b30dca)))) (q (q (q (w 0x1dac0f4872b0ab2 0x16ec41e472b83d2 0x1e1e39585630e4a 0x29542a688830e69) (w 0x177c44e87250f0e 0xff42b186e50dc6 0x14323c3c72b0b76 0x1d14392832b0fce)) (q (w 0xff42dd8aff0ee6 0x1b643ce86db0f2a 0x1e1c2b186e3113a 0x24a4112483d8e56) (w 0x2a8c52a87250a9a 0x1b8c44e883d09c2 0x16ec1fe87870ac6 0x1d12112c7470e56))) (q (q (w 0x1b6440a87490de6 0x203c1cb472b8aba 0x1274234815305ba 0xa341748317135e) (w 0xacc47785491142 0x1b8c44e88150f3a 0x1b643de84fb161a 0x205437987450ac6)) (q (w 0x1d1c3a485630db2 0x156411284c70e4a 0x53c54e85ae872f 0x26bc24e80cb0a7a) (w 0x80c40a87bd123e 0x13ec15985630db2 0x8941cb87470e92 0xe5e5238644844b))))) (q (q (q (q (w 0x131e02d80f3053a 0x4423c3c0df0489 0x3e60f48bb501f2 0x772088c1e90e85) (w 0xf438a807f0512 0x3e43b981eb1236 0x2bf44c684f9029e 0xff40f48bb5044a)) (q (w 0x1b6440a879d0222 0x29b201ec7450ab6 0x1fe2ad86e50bf2 0x276a01ec03d0e55) (w 0x15245b940f980ba 0xaec48f41dd8566 0xaac52a41e981aa 0xb62144c5bb07fa))) (q (q (w 0x18642e5833700ba 0x16bc0e281550c0a 0x2c344d7849d0a7a 0x1d2427d831703d2) (w 0xa240b482b30a92 0x1ef440a879d0222 0x1584371889d0db2 0xf63a38225007a)) (q (w 0xf20aac1e5175d 0xcac28641e5819e 0x1e543b987250e8a 0x227436c879d0db6) (w 0x16ec57f85630dc6 0x7a60f2811107fa 0x7a4112c0a717c1 0x182c4c989bc83d3)))) (q (q (q (w 0x176c06589bb1096 0xf42c38b130e2a 0x1b942fc820d07fa 0xa262b1820300ce) (w 0x230408a8b350709 0x2a2c005870900f2 0x26ec06580df01b2 0x9d4139884b17b2)) (q (w 0x10c47340798406 0x1c240ef808d0112 0x48c4d3815502ea 0x2c4c38a807913aa) (w 0xa2422b844b08b6 0xf4392874900ce 0x18542fc81e507fa 0x7a408885630dca))) (q (q (w 0x23f42e94043844a 0xccc30540799386 0xab4255816302ca 0x1c940f488bd0992) (w 0x28842aa8551051a 0xf42ac85870dbe 0x158c371889d041a 0x79402180c90222)) (q (w 0x5943c34043844a 0x45636a87148113 0xdcc1238abb012e 0xf42ad86d902d2) (w 0x3b20f4c04303ca 0x37c08a40ed867e 0x1b641238a41012e 0x30400581610ab6))))))) (q (q (q (q (q (q (w 0x79401e81e9017e 0x91c5b140438086 0x228c4dd409782be 0x1b942fc8b130e2a) (w 0x1c9403382030ac6 0x10c1fe80831096 0x20e08881e5007a 0x2c08ac2a5091d)) (q (w 0x26ec4b380df043e 0x212c4478b130e2a 0x10c23785a10b36 0x1f20b0c203007a) (w 0x1c545ec811b12d2 0x1c240a783891626 0x5040a2815502e2 0x18540b0822d0246))) (q (q (w 0x80c2b186e50bf2 0x16ec392874900ce 0x4440f283fd0106 0x1f6112803d0086) (w 0x61a041c1450229 0x66448687ab03a2 0x81c102800b10d2 0x1f455781e48223)) (q (w 0x167c2ab41158086 0x265c09e81110916 0xddc5eb846f096a 0x12d45488bb1022a) (w 0xf4021807d03ca 0x10e2db874a807b 0x1d1c03ec6a90e91 0x1d2c3e18111881e)))) (q (q (q (w 0xf43a540438086 0x1d142078356822b 0x1cd43a387430e4a 0x1e7440a81dc82ab) (w 0x16402e868902c3 0x74615988430886 0x18bc33380a70c59 0x45403385bb0a1e)) (q (w 0x2c1a0eec1550e4a 0xe3c35341e5886e 0x1ddc3c083fd0de6 0x63c0f28ab3007a) (w 0x7742628043007a 0x7763a38155007a 0x19541a38a851341 0x17bc2fa82e50f3a))) (q (q (w 0x29c38980f50dae 0x198c033862f0f3e 0x16e41d88ae9098a 0x1cf439c87230da6) (w 0xf40aa83fd03ba 0x554093811482ab 0x1cc4376878083bb 0x1e94159803d0ede)) (q (w 0x10c0aa81dd098a 0x49c3be41dd807a 0x13143d241e5807a 0xf43be815503ca) (w 0x10e01e804303ba 0xe4435c832715d1 0x55408a83b11592 0x1d2a0aac04307fa))))) (q (q (q (q (w 0xf402181550b72 0x4c444588168087 0x1e543ce87bd1492 0x1a2c3448291052e) (w 0x19c22188a70d82 0x1d24207833b019e 0x45402187250e8a 0x49e09380ce8263)) (q (w 0x45409381310e85 0xe4406741278086 0x16e41d88ac90f26 0x10e08a81270086) (w 0xa4c03985471015 0x3044be40738256 0x9fc20485b2822b 0x2672093c24316c2))) (q (q (w 0x1f243f041318a16 0x7761a683a882ab 0x2c220f2c83506d9 0x16dc1bc41e98d96) (w 0x8962078904840b 0x142c1cc8671058d 0xa2625484ab0482 0x2f605e88071335)) (q (w 0x43404e825701f9 0xb8c331834a813b 0xaae3ac80fd85c2 0x1d9440e810d153d) (w 0x46c22e82ab031e 0x2c5a155c3f708c2 0xb84171834b0a5a 0x11742bf82ab0b46)))) (q (q (q (w 0xaae1fb84610236 0x227416c82af0dd1 0x27b437180a9015e 0x295403187530abe) (w 0x63c01e870b0696 0x15fc17083bb05c6 0xe9a057c32d07ee 0x18c40e810d0cae)) (q (w 0xcb407e870b0e9e 0x118408d82ab015e 0x27b207ec3f708ba 0x1c34059832780c6) (w 0x2bc0868a9f0657 0x118408d80fd0556 0xcaa086c3f708ba 0xaac057810d103a))) (q (q (w 0x1174230811b01fa 0x133c33540af87ee 0x43611c84a881fb 0x169a155c18f0e81) (w 0xaac40e8a9f013a 0x2761fb84610afe 0x1cfc195c03d0e81 0xf4412b87b08697)) (q (w 0xfdc2bf835d0dbe 0xfdc2bf85a70e7e 0xb6204ec09d015e 0x17e444e80f31162) (w 0x1aba057c6e50dc6 0x27b435f803300ba 0x32c03f43578bce 0xde60658acc86ef)))))) (q (q (q (q (q (w 0x912030c06113d9 0x23cc4f6438f80a6 0x26fc06186de8723 0x5d2061c35b0756) (w 0x4ac033817d037e 0x2cc4036818a82eb 0x5f614989f080db 0x12ba1ddc3210a6d)) (q (w 0x2d0a1e8c46f1062 0xc6417243f78506 0x276213809c88af 0x133e20985010b65) (w 0x143607280dd0015 0x38c122817b047d 0xcc14c417b97b2 0xa6650880ef01ea))) (q (q (w 0x4fc2468021030d 0x11bc25984a68a1f 0x151e1fd837e8a5b 0x3cc01a80370935) (w 0x3740524035820a 0x1d02052c3630416 0x15261a58105970a 0x137e30f86b709bd)) (q (w 0x123219cc3391361 0x764592459b8966 0x16860c981630c76 0x275a305c09501cd) (w 0x18b64d2870501a6 0x3d406580a710d9 0xbd429a462f81e6 0x150c5bd453585be)))) (q (q (q (w 0x16f453b463b80e6 0x198e03389ee8caf 0x2332314c4b30c51 0xbbc175466789c2) (w 0x1096342842485d7 0x156c36d87a11055 0x283415882d28cd7 0x1abe276848e8d0b)) (q (w 0xb2235bc409140d 0x286c48f46d38632 0x1b563de84fb0f5a 0x1fca36bca1306d9) (w 0x27740f346ed882e 0x18ee05c863a8e0b 0x1c3614784d30f21 0x1b6c3ed87a110a1))) (q (q (w 0xb7c28947138abe 0x109c1fa84608e47 0x1cae3f282c688c3 0x1cc61e9881308f1) (w 0xea239cc3af0741 0xb2c23c473d81c6 0xfb61f6870c8ea7 0x12ac25381d70a25)) (q (w 0x1c361d6838283af 0x296a3bbc0671699 0x84c100477d8fb6 0x1e543d08b7b08fe) (w 0x26ba109c2930fb6 0x2fb43fa478789f6 0xfcc1ef826904e2 0x2e341c647919202))))) (q (q (q (q (w 0x109c53d435586aa 0x155c1e782e4871b 0x2a4a3c9c46f057e 0x20c4ea848d0962) (w 0x1ec623782a5028a 0x178610f85e1091d 0x1f0e560835f04b9 0x187c5a982710b1d)) (q (w 0x14fc29e88088b1f 0x21ec59b87908c3f 0x1b6c3d084cd0aea 0x1b8436586d90f7a) (w 0x187e30f858c8f23 0x1f2653a89130705 0x86e2ee87b30435 0x1ae205ec26f0179))) (q (q (w 0x5822eec3b10a5e 0x11120b0c05d00b2 0xbda35cc33507ce 0x138c24442f7805a) (w 0x1f961ad870c8f67 0xd6c01680290e19 0xf0c18f86648053 0xc7e1ad8985074a)) (q (w 0xf0e25383250741 0x1c361908325074d 0xb92403c2bf1281 0xbdc1fac3fb07ea) (w 0x21c087808c85ef 0x119e1fd8466821f 0xb341658a97015d 0x872404c6e30d22)))) (q (q (q (w 0x2372405c0b104de 0xba414e480f86be 0x9140bf806e9027 0x24dc0048081010e) (w 0x30c59e811d035a 0x2ccc410858104ee 0x28241fe85a30b56 0xbfc17a82df137e)) (q (w 0x10b41d28b050092 0x2a7a024c35b0746 0x16f422e411d884e 0x11bc2cd42778686) (w 0xd0e218866485eb 0x10c61af80bf0701 0x6760cf819d0439 0x166e22185f30bb5))) (q (q (w 0x66240ec1db0101 0x2554592482183b2 0x17722d0c3990b42 0x16e44df80490852) (w 0x2082024cb2f075e 0x95429d85390372 0x14ee27c81548a73 0x177624e814f0da9)) (q (w 0x109414182810b1d 0x224a140c57505ba 0xc8c026458f81c6 0x1860598060809b) (w 0x205434e87530f8d 0x1a7623586eb0de2 0x10ea36ac05d05b5 0x28c12e475390aa)))))))))) (q (q (q (q (q (w 0x208619d851c8147 0x14b425480530e55 0x1612029c4b308de 0x14b612e8557079e) (w 0x2641d183cb0aad 0x27c2ab4099812a 0xe041c183c7063e 0x266237835b0132)) (q (w 0x27e33284e31789 0x243a18fc7ff0889 0x1b8c44e88df1012 0x20721c1c0670ab6) (w 0x1642e647ff8652 0xac4594480980ba 0x104c14c481d856e 0x169a14cc3e511f2))) (q (q (w 0x27ba418c5a90a4e 0xcbc21d4835807e 0x12d45a0483d8826 0xb141d2484588de) (w 0x21562e688c690a3 0x21a610580dd0481 0xe8c15684091085 0x20dc1814843874a)) (q (w 0x68c23f483794fa 0x7245de82848347 0x18e42ba85b10fc2 0x1e442ae42858cb6) (w 0x18e6152816e88ff 0x197a20ac32f0829 0x1e8410048839012 0x76428942018f2a)))) (q (q (q (w 0x11bc25a89969117 0x9c17f82a89147 0xa4c266886a804f 0x1ed2435c7950fb6) (w 0x6b40e647b5881e 0x3442e641cd84aa 0x8e42eb48b1819a 0x241a460c2030452)) (q (w 0x91246ec46f0282 0x58c4ad88e783b2 0x11bc56e84aa91f3 0x8a247ec3630012) (w 0x24361018255046a 0xf343c5821f120d 0xd7c2a6800708de 0x12a2050c0a106c6))) (q (q (w 0x26c050890d11fa 0x374163409b88de 0x12a412283210143 0x155c12d80090956) (w 0x23f623782030136 0x2543c5822315ad 0x96c47e88c1017e 0x26c2ab825d04b2)) (q (w 0x237204dc20308de 0x122c0dc822d017e 0x11bc0b181990282 0x97604d80070406) (w 0x88c24584e51115 0x23e412282410332 0xc8404d8203012a 0x11bc12e84a90956))))) (q (q (w 0x122c0dc822c8f17 0x28447c48c18282 0xc843c588c10332 0x26c12e84ab0952) (w 0x26e101846f0012 0x2860a28ad712f9 0x8b40cc83651315 0xb1c56b84e505c6)) (w 0x97600281450916 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3172975101312455720964),(13,62871669684270893737582734),(18,98967322140813),(19,14228693133),(20,1121514519010779269),(23,505138779740014902056903049349),(26,13209129821303330324487),(28,1026920227353051177),(30,139102516093015),(33,1139536064345866327),(36,626472924366137529570195841204),(38,15436669071),(39,136901949825159),(41,5192913424614001442187910292619424),(43,153937466695687),(45,18790817797),(48,66526158069777),(54,70124486732194071538958470),(56,14315015698960621871108),(57,3726683702385613021204),(60,222669895254022),(62,131948308316247),(63,8120606742),(65,8707894651364685815941),(68,1040435979473903751),(69,512564606734553706001419346056),(73,122603936096318),(75,127006345175209),(76,571997517233665424539738333316),(77,1044962122512375955),(78,9445872500154771898583),(79,72846304058987637320040653),(80,574473397570472570678383362181),(81,1017931177758515355),(82,118207835963539),(86,224855832305670),(87,13909844948905871671304),(93,1603450798913003525),(94,562996688168853554),(97,9335065929424987127954),(99,14228553877),(100,1026939476591943827),(103,139103724535895),(117,153937332322312),(118,4169279424728244822024),(124,180326685523973),(126,1000348640986259650151614300164),(130,14362288213),(134,8781695141208057651351),(135,67405289081771194986889352),(136,131956831166551),(138,8449568153646822473861),(142,1013430327178879126),(147,115460385735012014806450286),(150,1603336999258103813),(151,13135468944695324999685),(152,8892375605650516467910),(155,70126220793690994177663112),(164,9187550532977523703905),(165,68915560935102388437680260),(170,68727597809758),(171,1387141674538803220),(176,15237474529527617355785),(181,115154353777909426801123369),(182,886464203846024866999950450725),(183,990910129817288852),(186,1333121018596024361),(187,66526963753045),(189,7932901689747102310559),(190,1603340847884836949),(199,16979255381),(200,216057927548972),(206,1387137825576951828),(209,13134568224770857869357),(216,76473450461726243993059496),(217,37480722248671019093499948),(221,138554573168781),(230,12819341489),(232,31133455853815995061370920),(235,8855482117502896029894),(238,999917328065019987),(241,139104932995124),(242,102770058275970783923052564),(244,8620331124837915842704693195817036),(246,1085469776657350801),(255,1153060606586691772),(256,15385147566807593812028),(258,76473745654668521815842913),(263,124830114099726113311481878),(264,4169459615997507649616),(265,126035128867287809649164341),(269,37782326446705681499455508),(274,68725987008565),(297,193520556802079),(302,2687555616513178453265207428078837161939583109),(303,14020088513050473570349),(315,75264524615086170844102863),(316,16912982196),(318,563009333559541840),(320,63140865380787427025187267252635402303),(322,945823972414286739894553780254),(324,596757225156504635872470515878),(332,106398017173120917380440084),(341,16980295765),(346,6308945927),(352,8191322758109539254407),(362,414377899525832712),(366,224306412503116),(373,180326148710470),(378,1121523316177797284),(379,8302007727800624390277),(381,121510263562372),(385,1121518367436087446),(390,210015110160455),(392,8377581055865370199753447348756550),(394,101167016362047),(395,227056735150159),(397,9335083949870810767524),(399,436899746758705172),(403,8120336401),(405,139102583955577),(409,108312969494662),(412,13577312605488041173069),(416,33853465129440271045066768),(417,69219231389185426411004063),(420,72544109497576526230200526),(421,139102583201876),(426,114860570999345522087223366),(427,4464499408394571202580),(428,14351972260597132320786),(437,623994323909329235074583462020),(441,15503515688),(443,10134429749),(444,10134429781),(449,7933045774144892575785),(451,70126147164368727669645445),(454,8302021240249378291847),(455,896320791397974151),(456,92368641400852),(459,178676478173188),(477,77380144848943670346965168),(479,1585320401255948368),(480,1657386790648406055),(481,574474002033400409435856822470),(486,75566202618122521378521275),(488,8781690636507039613100),(490,87421308944516),(493,1531292599561445461),(496,1585320400853270605),(500,23623114829),(502,14021056788619625930829),(503,140754200232117),(506,123709890928846),(507,1720442135448510495),(514,8560320698775009263749),(522,193520556695583),(525,188022595969055),(530,29017724957496355706208286),(532,98966181159044),(535,77380587629366377950445736),(536,990910679572979859),(540,968378385436033183),(544,1585329197751697495),(555,119860794851527),(560,77379554476576516559511712),(562,77380144799408473029337248),(563,77380144799408472895103136),(566,213861857525859),(573,125358352932996),(574,633901773269419512416526049468),(575,68727597834341),(576,77380587629359780612186300),(579,1860048775423967270),(593,8120508436),(611,693276648355415132653111025672),(615,1720437186572705854),(621,33853944789819433645621292),(622,901327947572999531092253442116),(623,37480722248663321169739820),(633,186923486978116),(638,1612350795918622799),(644,33854018585804027250196524),(646,14429642884),(647,70126147164344535259332741),(656,1044962122512343215),(662,1135031365005623451),(663,77380587629359780612186260),(666,596758434119235746451376439470),(668,77380144830929270763659440),(669,131400029118558),(675,8302007727800893153476),(676,16980295801),(690,1878056575655616589),(691,153937332576264),(694,141298586280021),(700,1711436585125765173),(711,1013431976379195551),(713,563009332754137141),(714,4612172460519632535612),(715,3481897),(717,436900846270488598),(720,594281345077893341827520987302),(730,626473226597592430477972045996),(739,216195324518236168),(740,1265559329550417942),(741,216055242866692),(742,218254266122244),(743,8389304373),(744,187475121938485),(745,222652312633348),(746,224851335888900),(747,7748447747163028619411),(748,15385147558008749203476),(749,18790817814),(750,8377521586991468114625649923776582),(751,3547445),(752,75868544807525020297797813),(753,66525151657992),(754,3350799),(755,8120352788),(756,3252503),(757,945889561695021247652740915262),(758,10000211990),(761,2892057),(763,3514649),(764,3547417),(765,3547421),(766,3547423),(768,3252517),(771,732894659174746258372007362566),(772,77380439942792452984569952),(773,963857191810539654),(775,270245117116448776),(776,15238055567002373464151),(778,3547433),(779,213861052039244),(780,216060075294796),(781,217707194990636),(782,222105241501740),(783,14020088505353087189077),(784,544961945942671368),(786,544996034964373574),(787,220458121805900),(788,75264487748623469882228902),(789,43985162911752),(790,562997786338123784),(791,1261109062881501192),(793,31131979875570177766735876),(794,1765445692438200350),(796,8449599695888791535749),(797,1531279404347858985),(798,3187015),(800,3252549),(801,3318085),(803,66525822746632),(805,3252551),(808,136903762026582),(809,3023177),(810,3481929),(811,1121528813870391512),(812,1950105371452784676),(813,222657145061452),(814,1878068121400131634),(815,217709342736460),(816,124825723405301818104922116),(817,8120508438),(818,1031444175731146949),(819,1139543212379906212),(820,13134536697925339521029),(821,68727597793340),(823,1711436584052219964),(824,109413756452999),(826,3579082729299831734292),(828,3579082729299831341076),(830,3449175),(832,15238096099399221125207),(834,13209345994085242626116),(835,762589200042650530363560067078),(840,3514721),(841,68915560935102388437680265),(843,4612194980714644938793),(845,210014103388219),(846,14056914439506230026321),(847,3481957),(848,23958028296),(849,972895731106570390),(850,32988905897992),(852,62129319952471),(853,3481959),(855,9335083949870273822884),(856,1044962122311188649),(858,33853944789827131569438764),(859,972895731105652807),(860,193522435891277),(861,33854018585810625662386222),(862,1085495069049110703),(863,544968543817842708),(864,436900846270709768),(865,13208332681418425835527),(867,4612194984565821636688),(868,508966136084504593),(869,3481969),(870,1121523316177961144),(872,1860053722890649650),(873,126457864577158),(874,180325276221445),(875,102763306898248045389381652),(878,563017031751532604),(879,9335065929974743187604),(883,99517144924293),(884,6652880441089724580999062288924676),(886,66528037576735),(887,1842020079101992969),(889,1612350795918647383),(892,123159866671191),(893,1540287703248429078),(894,1724929240522702916),(898,2140043014223769698320),(902,1076479072627450006),(904,1134986279256858705),(905,4612231013362102345748),(913,131957436031150),(917,77379554481079015601078406),(920,881490688558545325554251046980),(923,8560329707623598596230),(924,9187491980683735875782),(925,8560329705974331154566),(926,999917328870719647),(937,37783433305411993916276796),(953,9445872508950931742894),(955,1261054628465025046),(958,229256563826773),(963,1612350795918622807),(964,436900847075622920),(966,210015110283326),(967,5192893616968946859784893688610984),(968,207266331369573),(969,571997517086064444304044474523),(970,3416421),(971,732891332378140449311146688516),(972,71335183677961894102442152),(973,1387155418501308469),(974,3383639),(975,47833453682696),(976,3416445),(977,1860043277261791270),(978,140754200363189),(979,4612235516962065334364),(980,4612235513113774637133),(981,1071984270166614182),(982,1720443784716410942),(983,846777897163571333),(984,623991603715482568025936396421),(985,8892375604550803497156),(986,1860180166660776015),(987,71335183677961896854233301),(988,139103723774005),(989,7261357683376656163557300047781892),(990,3383679),(991,169328817643570),(992,9335183037310225408172),(993,8338887690853832376467),(994,141303955292256),(995,1612349146651205702),(996,8597155632980245651604),(997,66526963810389),(998,3800484193329906098198),(999,9298019301845659697300),(1000,3137889),(1001,210562987049040),(1002,1544781406935744532),(1003,37783433282875301464145940),(1004,3800484194429417340950),(1005,3416405),(1006,53332153114644),(1007,128101158518824),(1008,210015110414430),(1009,3449173),(1010,1121514519011033236),(1011,10000212009),(1012,89467299855024883839041544),(1013,3579082728199984545812),(1014,210015110414398),(1015,6936804533563708219540),(1016,9445872508951536042172),(1017,66528037576798),(1018,3320765255823988736044),(1019,968375086901174407),(1020,959370087072440467),(1021,117110136283270),(1022,14315123807345938309124),(1023,131402243891334),(1024,1720437186975481918),(1025,3416373),(1026,9445872508950931939516),(1027,8523409190731657134287),(1028,26642366473),(1029,169333179719716),(1030,1071984270166769833),(1031,972894630655205523),(1032,3514709),(1033,11953940565911451246596),(1034,3383655),(1035,210013231210558),(1036,8191322751510926114975),(1037,210013029646387),(1038,3800434649884640452626),(1039,1531270607113969684),(1040,1657386792662171745),(1041,77380587593332631719485609),(1042,8120606761),(1043,68727597662268),(1044,208915598680117),(1045,208915598770236),(1046,102770058244436240212721684),(1047,1017933926738911410),(1048,9335178533711067709628),(1049,13909259409475521249300),(1050,66525218275335),(1051,9187478466036428349572),(1052,9187505468939475075222),(1053,3137879),(1054,193520556802127),(1055,3449161),(1056,1531276106215891012),(1057,65289927304980062171430920),(1058,1040457422433755271),(1059,9335174030110769184956),(1060,76171182117838041390874820),(1061,139100905971886),(1062,1585335794821406800),(1063,138555311210687),(1064,8523368657784918950023),(1065,1333121018595975206),(1066,12986944728733633789956),(1067,4612235510914415722556),(1068,4169450602750603296816),(1069,623994323909329235074650570885),(1070,101167217803412),(1071,2793801),(1072,963862685744357416),(1073,9335097462319832735908),(1074,13134545706772720951337),(1075,549492487162134590),(1076,118209849376915),(1077,15385147569556373020692),(1078,828761847910023316),(1079,137454121795771),(1080,124259512500411),(1081,101159297933335),(1082,855785095948501142),(1083,188572754493532),(1084,563003285842878534),(1085,208915598770268),(1086,1139534965237235890),(1087,1531277205324841013),(1088,1387199398496583700),(1089,405366852517249033),(1090,15301517381),(1091,99140034748686656122437640),(1092,193521630584924),(1093,131957436039359),(1094,4612235510914550038588),(1095,137454121820307),(1096,77380439978837199902269574),(1097,1013431976379195542),(1098,436900846270726185),(1099,508960090380992520),(1100,136904768684213),(1101,193522435891294),(1102,3514697),(1103,29058301960),(1104,180325276237865),(1105,1139537714687090857),(1106,1531279404817883156),(1107,62128246087688),(1108,186923755470933),(1109,3121493),(1110,4706086072895540145821421006397460),(1111,114860497212360430753120276),(1112,218255138676740),(1113,8120868905),(1114,16711622708),(1115,1477236208819552264),(1116,1711471770639220828),(1117,8338896708499991388338),(1118,180324605132841),(1119,1477236208819634246),(1120,70126147164347284642439316),(1121,14020088513049064480837),(1122,3136320334185749331972),(1123,217726925414494),(1124,103366442524836),(1125,92914571714612),(1126,1085497268072390820),(1127,436895898468384788),(1128,210019539697774),(1129,436899746759081992),(1130,436899746759098376),(1131,508960090381402120),(1132,2531609),(1133,66525822763076),(1135,1477242806694625321),(1136,136901345706132),(1137,940942028867029695485570678852),(1138,136901815607429),(1139,1076458179221831830),(1140,828761849185280148),(1141,1387155418031472676),(1142,18790916104),(1143,1477237308465381417),(1144,136901815607460),(1145,11275468809),(1146,136901949825174),(1147,9335097462319832473733),(1148,8560329707621182726294),(1149,454892702778335252),(1151,226507784724567),(1152,14020088513050473963580),(1153,563017030140936245),(1154,68725987065909),(1156,16912982191),(1157,972895731307806868),(1159,1477242806694608904),(1160,53332018856004),(1162,8892407130297883828398),(1163,1121523864994226360),(1164,162730942472230),(1165,188023401275423),(1166,1612349146651058246),(1168,186925366042709),(1169,116558367203460),(1170,1153058408905760952),(1171,594274089346039146732810502280),(1173,43985162895368),(1174,1720442135448969310),(1175,186925366026322),(1176,116011228922022),(1177,1153058408905744568),(1178,1121528813870391480),(1179,12819210398),(1180,1121523316177813670),(1181,117658348609669),(1182,187472101801992),(1183,138551284441260),(1185,1013430327178879174),(1186,118761685827731),(1187,153941761490952),(1188,14021128846212858519629),(1189,68725181661244),(1190,13221855373),(1191,1531349223336460308),(1192,3579091739247865643028),(1193,846777897162416149),(1194,131957435981998),(1195,4095641104608263618604),(1196,8892375604550803300525),(1197,1071984270167023791),(1198,105016045502636),(1199,37783101313563211451580452),(1200,1657386792527913008),(1201,1612356294147891270),(1202,77380587593335930254500013),(1203,1040432680939151519),(1204,10671546500),(1205,68727597604924),(1206,68727597678654),(1207,9445872513900143747260),(1208,1080981565830127687),(1209,180327490813969),(1210,1085494519158849702),(1211,1040432680938946695),(1212,222657614962764),(1213,1711436586065502268),(1214,8449437547608159715461),(1215,131403989008559),(1216,101167217893526),(1217,9335183005970720981142),(1218,8523395679932774531204),(1219,3375225),(1220,1139541013222342862),(1223,1080961229026295973),(1224,101167217688724),(1226,68725315903548),(1228,14228299911),(1231,131951059410985),(1233,1135032458745126981),(1235,125355601207437),(1236,210013029621791),(1237,1878056575655444533),(1238,1153058408234655928),(1241,1130522268155822230),(1242,1720435537103675423),(1243,37480722248671019093557292),(1244,23623114843),(1247,1139534415213011077),(1248,1612350795918647334),(1249,27179261958),(1250,1477236208819634217),(1251,14429642782),(1252,1711436585461653564),(1253,1711436584052031547),(1254,208915598639163),(1255,1711436585461653596),(1256,210014908588079),(1257,210013029539887),(1260,37480832969667857997201452),(1263,886432171481282684980134993958),(1264,167681563672652),(1265,1612345298024325127),(1266,1878069770868924493),(1267,544994935318528068),(1268,99143871148965503710101574),(1269,13209454080476299665487),(1270,8120336392),(1271,8120352776),(1272,1603340847884836932),(1273,138555311235258),(1274,6247616059698279057990599152410644),(1275,563003285909766175),(1276,57430765635211376213082199),(1277,37480832969669508069965868),(1278,217709812637772),(1279,3320765255823652986886),(1280,1121517267924459668),(1281,549499634189058140),(1282,131957436063918),(1284,130307430326404),(1285,99143944944950097314693188),(1287,92918531629193),(1290,66526963810396),(1291,66526963794000),(1292,193520556818449),(1294,1139547610023657656),(1295,9335178533710866424028),(1297,9445872513900143747292),(1298,3800466180030908203016),(1299,3579091739248268337174),(1301,68727597703262),(1302,69521204589670402033369222),(1303,4169459609949858037808),(1304,5132024103121443089840328007811204),(1305,1153058409979617464),(1306,1121526065091354820),(1307,911199133069738041490151178309),(1308,972895731307823254),(1309,1121523316177813639),(1310,1139547611097505976),(1311,77380144848951916751347888),(1312,127005741097110),(1313,1720437186371412047),(1314,37480832969667857997201445),(1315,224855966539780),(1316,103366625970308452287348740),(1317,9335137996365679403184),(1318,33249260510085932839911446),(1319,161084493905996),(1323,9445872506202488479932),(1324,5839167519),(1326,972895731307823239),(1327,828760198642458663),(1328,563010433473847383),(1329,68727597809726),(1330,1531276106215890964),(1331,1126026915805282482),(1332,990910679573217413),(1333,1121522215793655977),(1334,18790916118),(1335,626455393059973521956687487112),(1336,544982288719904821),(1339,1153058409979633880),(1340,1153058409308528856),(1341,999917878962176135),(1343,1121528813937500375),(1344,9335137996365948010660),(1347,12080816263),(1349,18790662161),(1350,1130525566757953671),(1351,563016481458937918),(1353,1135039063399170237),(1354,495449291633590334),(1357,69521425955105635693084806),(1358,97867676172351),(1360,1080990919531421865),(1362,126035018141776923609833493),(1363,1139547611097530552),(1365,1040432680939102358),(1366,103366241099924),(1368,131957436039345),(1369,1153058409375604949),(1370,563009333559541845),(1371,71335183677961894102401192),(1372,11363649242107861958661),(1374,127008962560169),(1375,563010433071169621),(1376,959366236768223379),(1377,8892375605650314879142),(1378,8449626711987856973988),(1380,1139547610023633080),(1381,10134659193),(1382,8120868886),(1384,9335097462319832539309),(1385,1139548160517701693),(1386,1477240606530576454),(1387,8560320698774942154901),(1388,1720443784515035223),(1389,12544348973408069525524),(1391,9187519004480455909527),(1392,62127104753681),(1393,136904768684201),(1394,13577312605485356417069),(1395,9187523506980572004521),(1397,139103053717710),(1399,140754200363177),(1400,116561924366501),(1401,7220817623877866079342034374049838),(1402,1139534415213011092),(1403,3394583760616229994504),(1404,77380587593332631719485585),(1405,1126026365982359730),(1408,1540287703248683030),(1410,1139534415213011140),(1412,7464233777429770628539699872514124),(1413,4501514517374382620752),(1415,1720563081526566943),(1418,193520556818509),(1419,1139547611097530584),(1420,136904567357609),(1421,7220805244477473225539284711620652),(1422,9482747966750479745108),(1423,139104932995241),(1425,1612345298024448007),(1426,8781695141205238923414),(1427,130857387729065),(1428,3320796782121629925382),(1429,6247229764068414440926157362839558),(1430,2140029502325107515398),(1431,1139547610023649464),(1432,8560118009301034123397),(1433,1153060608667254963),(1435,1697924137312157775),(1437,72846340961457692071944342),(1438,12685050031),(1439,87421309042820),(1441,1720442135448633391),(1442,188022327492639),(1444,18790645777),(1445,4501514517374382506015),(1447,13208364209365334671369),(1448,563010433071112277),(1450,169328817643556),(1452,66523675041830),(1453,626473226450000462390811525308),(1454,9187491977934352736390),(1455,1139547611097522392),(1458,1603336999258267693),(1459,1860043277261791294),(1460,31131795439656287464644612),(1461,3579096234046903074820),(1462,1711436585126027349),(1464,55531847458896),(1466,9334881263145949929620),(1467,563012082606710825),(1468,34156176249234388490338350),(1469,1531279404348096532),(1470,68727597703221),(1471,1720442134777831503),(1472,188023401308247),(1473,116562259910788),(1474,8120885333),(1475,1585447395251560456),(1476,1711436586065690709),(1477,180325276221481),(1478,1711436585126060123),(1479,7707625167041774001019491640000556),(1480,104465752727702),(1481,27203708975711765798461486),(1482,117661570228375),(1483,1720443784716410974),(1484,1657386792661942317),(1485,13909408048608216727629),(1486,193522436022369),(1487,93089501958331363368271878),(1488,1612356293946564646),(1490,116561924366473),(1491,13577312588992682000429),(1492,1261055727171174407),(1494,89471357796387604540751878),(1496,8560329707623531487365),(1497,1531279404348096565),(1499,115465624470698664615796830),(1500,1044962122311188615),(1502,210013029638203),(1503,77380144799411771899855008),(1504,1387137825308483604),(1506,1085497268072390852),(1507,4169459609949992255536),(1508,855785095411523719),(1509,68727597293607),(1510,1085493419445690537),(1511,1603338098971279396),(1512,13134644792563807584292),(1513,132503634845865),(1514,125907370319974),(1515,125906699329705),(1516,12819202207),(1517,9445872513898734067886),(1520,11275280404),(1522,68009715161141307633746065),(1523,1080990919531282601),(1525,141303419248764),(1526,14094969864054763257903),(1527,11732521078685365026839),(1528,10773348932546904498180),(1530,1657386790648389669),(1533,139103322218702),(1534,1121523315170943126),(1535,3320805789321354469380),(1537,896317492863058052),(1539,108202661326193491427246103),(1540,102762421355449467036540948),(1542,8892344070006422151300),(1545,563009332888379445),(1548,140754200354985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0441882fb0911 0x23e4289884b09c2 0x12ac25480510586 0x11bc568820302ca) (w 0x1d42161c09b0016 0x1b643de8ad9170a 0x2d443b742fb8abe 0xbee3a082fb0eb2)) (q (w 0x256c28882c70955 0x2b5c116884b02c6 0x11bc1618005028a 0x5dc3b842c38406) (w 0xb0c3c2875b0ece 0x9cc0cc417785f6 0xa8c460822d09ee 0x974246848b15ae))) (q (q (w 0x256c0b2800b028a 0x80c23784a9094e 0x2b5c460425d8136 0xbee101846f0282) (w 0x1224293852908b9 0xf241e282e10552 0x5dc12d855706ca 0x25541248245076a)) (q (w 0x594255867100a2 0x13e404d820308de 0x66404d800b04ba 0xf1422e467185f6) (w 0x14a42ab82e50792 0x13dc12c850b0a4e 0xa8c1168177076a 0x12342458ad70492)))) (q (q (q (w 0x66433881450142 0x97427c820308de 0x12aa050c2fb0586 0x58c28888f9172a) (w 0x974101846f0142 0x19943d982e48143 0x91412d855706ba 0x80c25282c700a2)) (q (w 0x11bc35e89590332 0x2a0bbc50b0142 0xb0e0b2825d828a 0xb0c1dac4050015) (w 0x5dc25582c382ca 0x5de050846f0136 0xed600581450769 0x26c23782c30951))) (q (q (w 0x23e44aa42c38142 0xed40b284ab00a2 0x28404d820308de 0x28616181770586) (w 0x5de237809b0769 0x2ee2161c0670bc5 0x142c27b43b5858a 0x8b424582e504e6)) (q (w 0x2c01583330546 0x97424643c988de 0xbec0cc882f0792 0x80c25584a702c6) (w 0x2841da81770136 0x167c27b43c988de 0x6642ab81631586 0x8b4172882f06c2))))) (q (q (q (q (w 0x12342458ad70546 0x80c17d800b028a 0x11bc1da81770136 0x26e05083c9057e) (w 0x132c3c183f10e25 0x294247857f014e 0xafc3c982a905ca 0x155c3ab84b30f02)) (q (w 0x12c4162800b06c6 0x28623782030136 0xb8412d84ed0b09 0x2f6408085d682ef) (w 0xbee24781410446 0x3742bf82e502ee 0x2921e4c36304b6 0xf3c05084058446))) (q (q (w 0x155c250886905c2 0x26c162800b06c6 0xf242c2846f0406 0x155c12d82c3051a) (w 0x21a406e8363048a 0xab4101846f0016 0x1cbc15f82c50942 0x12c42598781096a)) (q (w 0xfc443d40a18136 0xa343d0848f0996 0x1e0c2af82c30db6 0x1e040a282ad08de) (w 0x12d4258872f0966 0xd8443e43c98136 0xb9415186ae891b 0x5141e4848d094b)))) (q (q (q (w 0x80c23787570142 0x28615f809b0962 0x197a1e4c1450949 0xcc440485b11082) (w 0x1b6c3ed82d705a6 0x1b8c44e86d90f7a 0x23c146874b0ac6 0x9fc2b9825b05f6)) (q (w 0x9142ab82e709da 0x21a406e836305ca 0x11bc24683c90016 0x128415684b30406) (w 0x28415f82c50136 0x8b42f6874a85a7 0x155c0a282a30bc2 0x32c06e839d0016))) (q (q (w 0x80c237823d048a 0xb1404d84a10966 0x74493839085f7 0x24fc116439d814e) (w 0xe6c22e811f073a 0x16fc1b183950016 0x5dc3a58bd90aae 0x6ec278830105f2)) (q (w 0x12cc101846f0906 0xb1404d84b1096a 0x123a0ddc2fb05a6 0x155a17cc1450546) (w 0xbe40058363109e 0xb14101846f0376 0x6ee17d82d305c2 0x1ebc0158a93091d)))))) (q (q (q (q (q (w 0x21a4601814512fa 0x1284258820308de 0x22744b942f98136 0x1d2c2b186e30e12) (w 0x236c3a542fb8236 0x24dc17d8463065a 0xe8c1dc827b0b7e 0x23cc0794237846e)) (q (w 0xcb42fc808705f7 0x1d2c2b188db0dca 0x9ec0c981ad0102 0x8dc12284390196) (w 0x155c11683c70796 0xa3401380210056 0xb94247882f06c2 0x12c4101846f028a))) (q (q (w 0x128415684b50966 0x28415f82c50136 0xae16981bb05f2 0xd8c3c98405091d) (w 0x11bc015800b0552 0x6ec17c82c50406 0x2e24399402b85a6 0x15cc36d87a10946)) (q (w 0xd843a585570ac6 0x2a4c11680a705ca 0x6ec01584cb0906 0x12d4259820308de) (w 0xb4c15f809b0962 0x12cc3a5402b8e7e 0xac04d81050143 0x1441ea402b8e7e)))) (q (q (q (w 0x5140a08bd9048a 0x11cc26341bb8406 0xba437285f906ce 0x1b8c44e82d71142) (w 0x19c156802b0ac2 0x12cc3c084b50e5e 0x12c43b1809b0962 0x1d449342378136)) (q (w 0x400c8bac80eb 0x185c302863f053a 0x6ec24740018c32 0xd5420d84cb0e2a) (w 0x228419b83310002 0x18543d0879d113a 0x1b6c36c86e3051a 0x19c2ad82c30dca))) (q (q (w 0x1c941a587410e9a 0x124c23982370e96 0xab425a84b308de 0xac1b3809b0942) (w 0xf1c18082e48003 0x40211bc6390106 0xa7c0bb848f0376 0x1f0c1228793079e)) (q (w 0x8dc00580dd1582 0xafc1ad87fb0aae 0x12840158001058a 0x604d820308de) (w 0xa7c1c284010b09 0x402015c3cf06b6 0xf3c01582e50866 0x37456087c30752))))) (q (q (q (q (w 0x80c1ad85570002 0xc04549402b88de 0x514041822d0b3a 0xc9444541018c72) (w 0x5941d484af048a 0x304080417781ca 0x2c05f802a8203 0xd6c2ab81770202)) (q (w 0x26c258820308de 0x9d4116402b8002 0x58c47341018282 0x4101819907a2) (w 0x5dc080858482ef 0x80c56087c3079e 0x6ee237888f017e 0x1d2a11bc5f905f5))) (q (q (w 0xb1611b86e50ac6 0x9640cc897f07a1 0x410187f911d2 0xb4e237888f017e) (w 0x15fc17cc31b05c9 0x12bc0cc851104f6 0x9640dd80010472 0xb4c10f846f111e)) (q (w 0x6dc502808685f7 0x1bc17d8193035a 0x8e425787ff000e 0x24000846f05a6) (w 0x6ec06580d9058a 0x26c25884b3096a 0xfec2288074835b 0x1f241c283b708aa)))) (q (q (q (w 0x6b411684850282 0x12cc2588203058a 0x1bc065835f0056 0x26c00484b50376) (w 0x144a03ac0bf000e 0x12bc0d6c58505c6 0x6e4041800b02ca 0x64c0ca8141045a)) (q (w 0x26c258820308de 0x8b20dbc0750002 0x27cc1c2848504f6 0x26c23782030aae) (w 0x6c11b86e48373 0xe141db84550ac6 0xca424287c90196 0x2814116824505be))) (q (q (w 0x96412d81f70a26 0x12cc25781b9032e 0x404d84b1096a 0x11bc10185570056) (w 0x96412e822c8373 0x6e424f816507a2 0x1d4000809b036e 0x6de23782030aae)) (q (w 0x199417284010709 0x4041e881990a22 0x40db857f0b02 0x1d2c23782030aae) (w 0x9ea0dbc09b0966 0x6e61ae821f05f2 0x1ef43ce8b0f0e81 0x6ee38a85630db2))))))) (q (q (q (q (q (q (w 0x51400580df0142 0x25fc28881b9045a 0xf440bb819909f2 0x404d820308de) (w 0x6e60db80750056 0x1d0439280d30cc5 0xac04d84b50e2a 0x87e04d84b30e96)) (q (w 0x1d32050c0a10135 0xd7416f83c91056 0x51411682630996 0x20c2b186db0f42) (w 0x1d410180890016 0x144a0dbc46f036e 0x5045624237832e 0x2845ec81b684bb))) (q (q (w 0x11bc14f825d043e 0x32c2f3874a836f 0x594257823702ee 0x6dc05380c10016) (w 0x404d84b10966 0xa7c12e82df00ea 0x298c3a641b788de 0x9fc27c874b0a92)) (q (w 0x42378165095e 0x87e04d84b30056 0x12bc27c81bb0e95 0x12cc015800108de) (w 0x80c10f80890136 0x9cc0dc402b82ca 0x20c3d8822d09de 0xac00580c1028a)))) (q (q (q (w 0x1d4101846f036e 0x26c25887488057 0xd8c29680a480eb 0x12bc44582448107) (w 0x80c2378082814b 0x2cc1f886d68107 0x17e407541b784c6 0x32c2ad80670dca)) (q (w 0xac39f84b50e4a 0x93c30341b98136 0x50400581770062 0xc62498123028a) (w 0x6de01581b70e7d 0x80c04180310459 0xac39f8b850e82 0x6dc372861500ce))) (q (q (w 0x1c942ad86db0fb6 0x1d40dc809b096a 0x88c3f440318e9a 0xc203ac2030246) (w 0x26c25a87250fce 0xc604d84b30e96 0x20e393818f0e51 0x9720dbc1b90141)) (q (w 0x5dc172827503fe 0xee42c0844b0856 0xd8c4a285570752 0x2840db8549091a) (w 0x26c25980010056 0x6e623782030062 0xf2400581650149 0x2840db8549091a))))) (q (q (q (q (w 0xc404d84b10002 0x2960dc846f0406 0x6ee2d284530b51 0x741c88023010d) (w 0x8b40fb80a7018a 0x212c0dd848309de 0x80c2888329063a 0xe9c1d4854d0372)) (q (w 0x6dc2a480a50856 0x4258802b0062 0x7fe050809b096a 0x87e033899f02e5) (w 0x1ee03d8345010d 0x1ec10f8b490e0d 0x8c00e826101fe 0x8d40bb81f7014e))) (q (q (w 0x5143d784ef045a 0x594425800b0376 0x7fc257814f02c6 0x158c37285f90c2a) (w 0x10ac1d483a70a9a 0x2840db8549091a 0x26c25884b50002 0x6e423782030062)) (q (w 0x100c5ed4023814a 0x26cc38684af02c6 0xb7c01185c50772 0x6dc2a4848d014a) (w 0x12cc000802b0142 0x80c018809b0962 0x15c2e6400188de 0xd441b7402380b6)))) (q (q (q (w 0x19243268619015a 0x21ec1768ad48057 0x227436d87a105d6 0x1f82018c55b0dc6) (w 0x2ec202bc78d0392 0x10b42c7409b896a 0x29608d8be48143 0x1202056c5b90a5d)) (q (w 0x12c409840ff8b72 0x5161b0838c8263 0x14e20b1c2bf0785 0x11bc3144177839a) (w 0x6e617e8534836f 0x2020b0c06702c1 0x2060468085039e 0x2162bb83bd0b21))) (q (q (w 0x1cfa046c33507c1 0x1efa082c74b020a 0x12f453f41bb84de 0x63c01e8754839f) (w 0xb7c5468a9a83ef 0xc243f041ff8a9a 0x2f340cc42238616 0x1272116c5530412)) (q (w 0xb5a11bc1c50392 0x2c0212ec2d91026 0xaf2139c34f0faa 0x151432c402b8056) (w 0x4ac31d80730cee 0xb1c0eb40738172 0xa7e0e4861c84f7 0xe4a144c15f0511)))))) (q (q (q (q (q (w 0x1e745b387a310e6 0x2ca2162c2b3081e 0xdc41b6835106a6 0xbae101824085a7) (w 0x279a17cc3e50eb5 0xbcc46242fb88d6 0xbce149837116f6 0x3d2184c0670f11)) (q (w 0x20aa185c0ef0dde 0x1e843ca84d916ca 0xd1620780568637 0xd5627f81510931) (w 0xd7e14889490c8d 0xaf20f6c1f103d9 0xc1c32f864b106a 0x19c4e283db117a))) (q (q (w 0x1b8c44e87db0526 0x7c62b086db13ca 0xf9c21d82ed0b19 0xe161478b8a857b) (w 0xe121c6c0d30725 0x68426f4385866a 0xe561eb86ba8723 0x22fc5bd82ad03b9)) (q (w 0x1b8c44e86db0fb6 0x148c0d0870483bb 0x23141b741a18a3a 0xbbe17788c286df) (w 0x166a1cdc3ab08c1 0xfac17c439d8822 0x9143e0888a85f3 0x2c10580dd111e)))) (q (q (q (w 0x11bc451834b108a 0x1cfc04d8b27096a 0x82c06e82448747 0x1cda1d3c8450016) (w 0x7e40dd43b7896a 0x108438a83b70112 0x16bc13f83a70e82 0x1b942ef85750b5a)) (q (w 0x26c27c86d90f7a 0xc841d1874d0e7e 0x439a855f164e 0x64c5e68be68113) (w 0x27c17243a388de 0x27c1ae8870813f 0xe8c2378be70332 0x2ff4044874a86bb))) (q (q (w 0x7641d3836700a2 0x26c593832106ba 0xd740ec83a70e76 0xc8425a846f0136) (w 0x258c4964089964e 0x10c4534800a8137 0x21fc29f88568643 0x111434587db04de)) (q (w 0xf8c1b6435d87c6 0x6ec46c88ec8747 0xee648a8532876f 0x1b8c348840f1135) (w 0x10cc39e43c38abe 0xf2605c8832878f 0x11e02380450485 0x9b441581a70439))))) (q (q (q (q (w 0x7de0fb87608797 0x170a0c8c1910c69 0x1ef456c43cf8762 0xf56207890287a3) (w 0x19b21edc02d1819 0xdc21e8cadb07a2 0x28dc48743e190be 0x11bc0a484f90676)) (q (w 0x8b414444018966 0x11bc25986bd0496 0xa941808a348513 0x12cc237838710b6) (w 0x85c0558b2a870f 0x223c1c3800a8807 0x2b7c5fe438788de 0x104627b8ab6880b))) (q (q (w 0x2c6455e85a10809 0x12cc237824b02be 0x10ee11c870c8863 0x458f81b1108d) (w 0x138c10488ba8363 0x1e3a225cab70332 0x13940a184891706 0xecc05c88ad0896)) (q (w 0x1af4000873514f2 0x1d342ba873f0966 0x299a225c46f0362 0xed4199820b06c6) (w 0x2b62229c4b308de 0x114c3a0834f0dfa 0xaa40ca82e10b0a 0x122c55b828d005a)))) (q (q (q (w 0x10dc22585270912 0x12cc0a4850b09f2 0x1d341f1800108de 0x2c62170c73f0362) (w 0xf543a042898512 0x1d342ba8735075a 0x26419943d5840a 0xa941128741076a)) (q (w 0x29e429384890916 0x81404f874d07aa 0x4285873505c2 0x12cc23781490512) (w 0x20fc36584008133 0x19c56c86ff0e02 0x52427c84310e4a 0x1d343a484b308de))) (q (q (w 0x52204fc001019e 0x816259846f0e46 0x50c57b853f1159 0x21241b583e3051a) (w 0x1d2419d873f0e9a 0x50c47b8a308287 0x147444f86ce8287 0x8140a18ab70996)) (q (w 0x2e4237814909f2 0x439a833b0e7e 0x10c439280670e92 0x194c46f41438966) (w 0x132c15682058a3a 0x64c2888ab703ae 0x10c419d87250286 0x11bc0a484f90002)))))))) (q (q (q (q (q (q (q (w 0x8120a1c4b30e92 0x75c26582ad0676 0x11bc0c98511156e 0x816392874909f2) (w 0x144a0a1c0990285 0xd6c58c8163040a 0x27c3a08143075a 0x12cc23781490002)) (q (w 0x1b2438540998132 0x9ea04fc7270eae 0x6d40a382df000a 0x11bc51a82f51092) (w 0x173c3a841438966 0x8161d7874282c7 0x1cd413dc5cf0e7d 0x51c01482e18e9a))) (q (q (w 0x451a82f5036a 0x16e41d7809c8667 0xf56570870e813b 0x1d441a480b9010e) (w 0x256c0ed809d0eda 0xd8443781990a42 0x11bc27682e50afe 0x7c01480250e6a)) (q (w 0x451a81b5028e 0xafc15684b305ea 0x10ec366401f8666 0x12ac25381d7040a) (w 0x7e259846f003e 0x12344aa81930821 0x8e449c82bf05ca 0x12cc23786cd0466)))) (q (q (q (w 0x814366810d0002 0x12cc237850d0546 0x4742e14025803e 0xa8c172410d891a) (w 0x2e408783d4836b 0x16e43b68751086a 0x1e6455b81950b0a 0x26141b182fd0aae)) (q (w 0x2c154806f1706 0x4343328027036a 0xed453c86cd0462 0x9400f80010e6a) (w 0x129c15f82ad0952 0x436102846f0966 0x114c0c989551365 0x12cc237848b156e))) (q (q (w 0x64c4aa410f8002 0x1d0c2dc841103ae 0x29e4386810f05fa 0x7c012810d040a) (w 0x26400084b308de 0x1cd42c9873e803f 0x8c41c38557069a 0x25540db81ad1476)) (q (w 0x1d342088193032a 0x12cc366846f0b72 0x962658a790002 0x4363ae80cf0b85) (w 0xdaa012c2fd0049 0x6b451d82df070e 0x64c0ca89550a26 0x942458ab7005a))))) (q (q (q (q (w 0x29e4237810d0b72 0x50a012c0010966 0x16e43ae410d8002 0x1c1b5410f819e) (w 0x16142ab838706ca 0xb7c1718411032a 0x129c0b28231058e 0x43c08680250952)) (q (w 0x12cc2378a790d9a 0x173c04f40258002 0x122c26581af010e 0x1044010c02d0042) (w 0xc8c14682a9004e 0x2d740a182df0632 0x129c00087350762 0x11bc25984a902ca))) (q (q (w 0x299c0ca8584813f 0xb7c17183750822 0x12cc23788910286 0x170c304823102c6) (w 0x942398493013e 0x59425380010e6a 0x27e23784b30952 0xca4208802106d5)) (q (w 0x11bc0eb82df063a 0x9c14687350966 0x861d880010286 0x64c55b82fd0821) (w 0x11bc0a1802112aa 0x27c3a180010966 0x26400f874d004a 0x9606787408043)))) (q (q (q (w 0x7e000801f0042 0x2d7c21787b70361 0x12cc23785b709c2 0x9e1d887428043) (w 0x1cd439f8c130e81 0x4362c183cc813f 0x132c3a183af013d 0x843a68001146a)) (q (w 0xf6c3c7409f804e 0x14a4029410f8916 0x16f41d7845108b2 0xb9411a810c8287) (w 0x1cac13c83250956 0x12cc237846300a6 0x1d02029c0050002 0x46439f871514b2))) (q (q (w 0x142c19184a90472 0x160c12d81b50262 0x43623780a30966 0x8d41718b5d1271) (w 0x434533826106ca 0x84029844d04f2 0x140038209126a 0x28c0a184e30552)) (q (w 0x16f408784e50332 0xebc25986bd0002 0xf14533405388de 0x82402984070b06) (w 0x43c27284e30332 0x12cc35e80010b7a 0x27c0b1802108de 0x1d340008735004e)))))) (q (q (q (q (q (w 0x195c3a140218042 0x7e04c801f0042 0x7e00f82890861 0x154c35883990809) (w 0x57c125823d0486 0x2d6a010c4bb15c6 0x73449b85c309ea 0x1ce440c850d1662)) (q (w 0x2bbc571815f075a 0x222c19282e305be 0x154c55585510a96 0x840ec89550d62) (w 0x9e12584bb003e 0x16d2029c0250b85 0x2dd4113837b0356 0x14e1d985c300a6))) (q (q (w 0x1cfc04cc56d0e81 0x9c0e680530762 0x2554358854b0aa6 0x840ec888b05be) (w 0x7c577824b15c6 0x9543f740278976 0x25449b8199029a 0x62c022800b01b2)) (q (w 0x57c0138b31030a 0x255435885531556 0x12ec00f802103b2 0x33c1e740278496) (w 0x2ab404c87410e7e 0x2bbc57180e7012a 0x11601081cd0976 0x1d2438480b101d9)))) (q (q (q (w 0x7403588e90e6a 0x4dc5ec8c0300aa 0x32c156804501b2 0x2b8c01080510732) (w 0x47a022c4bb0496 0x36449b801b08b6 0x114598806d0016 0x84577815f0496)) (q (w 0xb1c191831905be 0x14425d8ae30732 0x9c4068b250f56 0x6e25d824b02be) (w 0x187a010c8770725 0x102c3d340279156 0x7843fa40458aee 0xa44157827104d2))) (q (q (w 0x235c2ca804510b2 0x19c19d83eb11a6 0x9c4544045899a 0x1cfc013c4cd07e2) (w 0x87a029c01f0e8a 0x1ec0a786f70c2a 0x24c407389c9131e 0x2424002802905ee)) (q (w 0x26443e789a704c6 0x8a40a587c90d26 0x324101858711c2 0x161d882490ade) (w 0x9fc3a0862d0e29 0x13c4bb80e501be 0x19c00280c10016 0x14c1d880c90e8a))))) (q (q (q (q (w 0x924101801b003e 0x1d12002c01b0e4a 0x7c392826f0d2e 0x1600287350036) (w 0x1d430985f70c5d 0x31404a883900ce 0x80c46488e50452 0x14e1248b2f0106)) (q (w 0x259c49d89230295 0x2cbc029884b1302 0x1d3a029c2490406 0x1ae041875f00e6) (w 0x1cfc036c0730e89 0x1cd403ac72500e7 0x1d3400d801f00a6 0xfbc0244053800a))) (q (q (w 0x10c3a085b90762 0x7c002874d00a6 0x18aa002c7490036 0x210c065859b0d6e) (w 0xd6c19d804980ce 0x1ee00d872480a7 0x122041c0390e69 0xcec39f83ad06b6)) (q (w 0x20a024c07b0e92 0x7c1c4804900da 0x34c1ce404980f6 0x33c112877880db) (w 0x7c10680490ebe 0x2565bb874880f7 0x1d0410680cf0e99 0x1ee024807b012a)))) (q (q (q (w 0x9f204ac0cf0e51 0x1ccc19d84cd10c2 0x1d24024820d012a 0x6c00f807b0e5a) (w 0x1d14022874c80f7 0x1c9401c87250086 0x170c0c7873e8087 0x10c01c83b307de)) (q (w 0x12403d87350e4a 0x1d24002801b003e 0x1aa002c0050e86 0x1d0a00dc735019e) (w 0xb82021c005126a 0x1e94021824b0036 0x1425b85bd1566 0x1d0c53f8743003e))) (q (q (w 0xdc200dc005096e 0x10e14980b90ba2 0x1ed421f87a90729 0x15d42078ad9068a) (w 0x1bd434886eb0f7a 0x2e41e88740808b 0x1ae1d680748093 0x1e9439a8c1914ee)) (q (w 0x1ee00f8005096e 0x1425b87a50049 0x1d02012c07b0e9a 0x29dc60c801f00d6) (w 0x1425b87a50e6a 0x1e9439a8025044a 0x9600284b70036 0x1ae28582bf0959))))))) (q (q (q (q (q (q (w 0x1cd4095826f0d49 0x1d3400f87450492 0x19c00280250b6e 0x9c44e1829e80f7) (w 0xad41848867139a 0xfac022888d1406 0x245c3a0840f0aea 0x1d3425b85170926)) (q (w 0x943a2801b0b6e 0x11603d801f000a 0x1cd401c86f90add 0x7c03d804500ea) (w 0x1400d8437096e 0x1a0447f401f82d2 0x1d3425b89170e82 0x1c94125801b0b6e))) (q (q (w 0xe60028025003e 0x6c21b84b715cd 0x2cc40054045800a 0x12dc0a483b50a56) (w 0x21a4012801b000a 0x14ac598401b8496 0x1fdc1cc800b101a 0x6c2a98ae31556)) (q (w 0x92c01c804510d2 0x12dc00f872506e6 0x1422002c005004a 0x56c561401b861e) (w 0x1e543d088e2803f 0x15dc3a94025899a 0x97c5c7403987ae 0x21ac1b48212808b)))) (q (q (q (w 0x802012c4cd004a 0x2c6a03ac4cd0526 0x15ec212407b96ca 0x266155873e812b) (w 0x21ac5e8826312a5 0x1d6149879500ea 0x27e3a183af0e81 0x28e20583d9144d)) (q (w 0x1cd2062c6170ff9 0x16e42b440cf849a 0x36c070800a81cf 0x3b6134895681b7) (w 0x1aa2086c66506fd 0x14fc501410f8842 0x4c63d78734823f 0x4de02e80b501e1))) (q (q (w 0x15142a18c0911d5 0x1b6c3ed86e50bbe 0x274c29141438172 0x10ac13b41498a06) (w 0x53647a87348297 0x1cd20adc2070e69 0x2744291416391ca 0x69c4b041658a06)) (q (w 0x19dc37b88ae832b 0x69c2fd8106834f 0x4d439a41a787e2 0x6ae1158734826b) (w 0x1cd20d6c2290e69 0x2fc39a41af845e 0x6c61108734817f 0x1cd2060c0c10e69))))) (q (q (q (q (w 0x91c39a413b8276 0x6de1018734836b 0x1cd209ec13d0e69 0x8340a341418282) (w 0x76613a8734828f 0x1cd20edc8c90e69 0x21b439a41e191e2 0x80e47087348403)) (q (w 0x1cd2102c7cf0e69 0x264439a42079096 0x87e4c087348427 0x1cd2110c97d0e69) (w 0x32439a42278dce 0x8a63fd87348193 0x1cd2027c04f0e69 0x834063422b90ba))) (q (q (w 0x8be1068b3c818f 0x1cd2118cb910e69 0x290439a42339306 0x8e65378734846b) (w 0x2572123cbd70e69 0x25c39a4249841a 0x9363b98734812f 0x10a2130c62f0e69)) (q (w 0x8340614269841a 0x9c640787348187 0x1cd213ac7f90e69 0x83454341018202) (w 0x45608a8734841b 0x1cd2000c0010e69 0x226439a427785d6 0x9f6190873484f3)))) (q (q (q (w 0x2ae203ac0750e69 0x20b2144c29b103e 0x1d52007c011001e 0x112008c759000a) (w 0x133459b8b6d17da 0x1ef436d87a10aea 0x11637086cb0db2 0xa6e111830d05b1)) (q (w 0x87214fca650849 0x5d43fa42a3824a 0x18c47641758d6a 0xaae03388968553) (w 0x2e4a157c5430931 0x147c5c6825113a2 0x1b6c3d0866b166e 0x1f8453186e10d96))) (q (q (w 0x15745cd86d90f7a 0x108c14042b58aea 0x63c3b04281883a 0xd6c08640118022) (w 0xe241a5410d8756 0x1c840508766858f 0xd2a16fc75b0ee2 0x1d0c39f87150142)) (q (w 0xb1c3a642e185be 0x1d32170c2e1058f 0x2945fd42eb831e 0xcb419f84630e12) (w 0x156c37086cb0a46 0x8240bd42f58e92 0xba0bdc1ef17a6 0x2fec00582a70116)))))) (q (q (q (q (q (w 0x12c0bc817f07fe 0x25bc122823f177e 0x95c07d80f7018e 0x8c40cc85810412) (w 0x10b40718113022e 0x208a017c09902f6 0x8fc1b981810772 0x22e2748169048a)) (q (w 0x2ccc1d4832317f5 0xbc274808b0aaa 0x10b408b82f502f6 0x1afa017c09901c6) (w 0x22e0fc854f15a6 0xdcc3a3829f090d 0x2fec05c808b048a 0xbb419f8709014a))) (q (q (w 0x147c29184cb0662 0x1b6437087db0d96 0x2fac3a485610db6 0x5a43a182eb005e) (w 0x1d3404c80e30462 0x1c22017c71506ce 0xbc08d80b3064e 0x1c92017c7150e86)) (q (w 0x724170802f16b2 0x6f414181c1038a 0x474332402f84fe 0xd6c1d58b050d46) (w 0x1d2c1bb88928133 0x227444340a5800a 0x1c9403385610dc6 0x201c21382e507f6)))) (q (q (q (w 0xe9415680050e96 0x31e1ad83ab0196 0x201c213854705c9 0x1d3207bc35b0756) (w 0x113c4b6824914ae 0x914040827f126e 0x154031820b0e12 0x11ec17f82d70016)) (q (w 0x3dc14682a11412 0x2242b086e3113a 0x214415680c702be 0x10b420480cb074a) (w 0xeac403842705ca 0x206002874b06b6 0x204002807f0e95 0x214456583808103))) (q (q (w 0xb941fd808104fa 0xd6c1d58807084e 0x9f2040c0050e96 0x20453d83f5014a) (w 0x2061ad83ab100e 0x96c3a68beb1445 0x91413f828b14c6 0x7c1cf84f9045a)) (q (w 0x1d2c2378975164e 0xdcc25c842d000a 0x162c26e401f82d2 0x253c4d5847906e2) (w 0xa2445886b3110a 0x50c2ef87db0f2a 0x157c2f386e50db6 0xb94173842d0e2a))))) (q (q (q (q (w 0x143a5842b084e 0x1d14040873f0172 0x1d3200fc517003e 0x1cfc00f83ff0b9e) (w 0x10ac21382e50102 0x1d3429d8530803f 0x1d2c1ff84470602 0xd1c25c8409000a)) (q (w 0x226215842705ca 0x1d2a052c27f012d 0x932049c0050126 0x1d345f58a4b03d6) (w 0x7c04480a50126 0x10ac21382e50972 0x1145938744803f 0x5544b684f9014a))) (q (q (w 0x116002874b0ab6 0x11e41a88a4316f1 0x50c3a28885129e 0x1b6c3ca87db0e8a) (w 0x22605c86d90f7a 0x12d41d3813f10c5 0x2941b9808908de 0x5a421b827f005e)) (q (w 0x156c36c87bd1352 0x7c3a480450e9a 0x10ac21382e505ce 0x1d2c204842d0e2a) (w 0x116040873f000a 0x2c9c3a2888515e5 0x15ec27c85030a02 0x1142d885b30a7a)))) (q (q (q (w 0x1b643ca87bd1352 0x7c3a4855b0db6 0x1c5420480810e7e 0x7e002874b085a) (w 0x5540ef8a4b0e99 0x129c0a784f90c42 0x116002874b0956 0x1ddc09180d10f2d)) (q (w 0xa5400084e30922 0x22dc16b8745051a 0x2c0478045055a 0x18542fc8493076a) (w 0x1584371889d0dca 0x1c5421382e500ce 0x1cfc204842b085a 0x1c94002874b0102))) (q (q (w 0x2fec2d14089803e 0x11e43a68beb0996 0x11bc3a2888503e2 0x1e54249854b08d2) (w 0x143a585610db6 0x34406687968127 0x138c24887770246 0xb5c3a2828d0002)) (q (w 0x224156800d116e 0x18542fc8493008a 0x1584371889d0dca 0x109c172809300ce) (w 0x1d2c204842d0e2a 0x10ac00f8725000a 0x361c480810e7e 0xc1c01580d101d5))))))))) (q (q (q (q (q (q (q (q (w 0x1d1444289c5116e 0xe24033800d0962 0xb9439282e70926 0x17e42168715084e) (w 0x227436d87db0dca 0x7c21585610dc6 0x143a580810e7e 0x1162b38000801b)) (q (w 0x22600280670992 0x24e45b80450e89 0x1b8c44e86e50bf2 0x19c002874b0ac2) (w 0xac0208918814b 0x271423c83310a36 0x11a42378745110a 0x22405282ad03ae))) (q (q (w 0x1e5444e800d0e92 0x1b8c2fc86150fb6 0x1c942b086e50db6 0x10ac17282e7003e) (w 0x1cfc2498389084e 0x36002874b0102 0x11e4020851b1231 0x159419884690056)) (q (w 0x13244e288b703ae 0x142498745110a 0x19c3ca87db0e92 0x17e41c480450e4a) (w 0x227436d86e50c2a 0x20439f85610dc6 0x1c9403380050e96 0x7c1568092803f)))) (q (q (q (w 0x1b942fc872500ce 0x1cfc2b086e3113a 0x7e002874b0102 0x2a84558850f074d) (w 0x57c23784b5164e 0x91428c88d0808b 0x132c045837903ba 0x11e43a6853f07a6)) (q (w 0x50c012894f06e2 0x1b6c3ca87db0172 0x1d2c2b086d90f7a 0x964428745000a) (w 0x4ec0c181cd0261 0x6d406e850d141e 0x940db8097046a 0x11444289730e12))) (q (q (w 0x2274006801f02be 0x20439f85610dc6 0x7e002874b0e92 0x283c11382390261) (w 0x6dc0af8097036a 0x14566874a808b 0x1d243c8874c8113 0xac01f80888117)) (q (w 0x1c944e288bd0aca 0x124c1c48007008a 0x1b8c44e86db0fb6 0x1d14002874b0ac2) (w 0x20439f8001110a 0xd8c1da800a800f 0x8d41d484c90aa2 0x1c2404580070a1a))))) (q (q (q (q (w 0x43a2888512e6 0x1584371889d001a 0x1d2c3a480810e7e 0x7c15f8305000a) (w 0x253c55e8be0800f 0x1b6c3ed83a9069a 0x2e4002874b0ac2 0xdcc5ea80248057)) (q (w 0xac06587770e4a 0x17e400f82bf000e 0x1cfc24985610dca 0x143a5800d0102) (w 0x9bc4bd40078e92 0x200c3ed81e4801b 0x9634f8bce803f 0xd52015c8c51765))) (q (q (w 0x2f0410b86870a8a 0x146028838e808b 0x22627281410921 0x8e01180a90615) (w 0x26a2045c151173d 0x10240574093882e 0x10459640979432 0x6640a081e08083)) (q (w 0x29645a821f040e 0xb22057c6491415 0x31e1d78943028a 0x13ec0b283c11741) (w 0x1b2c36c87bd102a 0x7fc22b40eb8dc2 0x3de2a683a108ba 0x3ee4e881bf1741)))) (q (q (q (w 0x31e00282e3018d 0x4cc1a8828f149d 0xf241b683710032 0x44e36d87db0172) (w 0x2ba09fc8b51479 0x6a40d140af8c32 0xb6c18388b68283 0x5561ff8804828b)) (q (w 0x1534215880701ed 0xa4c012867281ef 0x107c1884025914a 0x1ef43ce82230a0a) (w 0x5e6123872482bf 0x4a402286331645 0x8742a281fb03fa 0x2c7c3924045842e))) (q (q (w 0x5fe05882aa82f7 0x182a08fc11f12a1 0x13c0a6800b01b2 0x60600f86da809f) (w 0x1c920c6c18d0e49 0x29ac392413d827a 0x362ba800c8347 0x1a6a0c4c1890e49)) (q (w 0xc4c28441bd84a2 0x7160178b42837f 0x5520ebc3eb10ad 0x8c16e41558b76) (w 0x776179817c8047 0x420efc92105d5 0x2654175401183ee 0x3ee0e180fa83cb)))))) (q (q (q (q (q (w 0x3a0afc2b902bd 0x11ac01a400f816e 0x5f42c48aa4806b 0x1c94465846b0f9a) (w 0x19fc355865502da 0x19ec3ca8bcf04e6 0xa4c175834f1602 0x5b62618724816f)) (q (w 0x1c920e1c1ef0e49 0x13043924135826a 0x7c625f872483df 0x1c920ffc4b90e49) (w 0x7cc39242098496 0x7ae0f5872483e7 0x1c92034c0690e49 0x6d4392413b8276))) (q (q (w 0x5660ac8724836b 0x1c9209cc1390e49 0x33c392415d82ba 0x6160c28724819f) (w 0x1c920c1c1830e49 0x61c392418b8316 0x59e0b48166830f 0x7d20a3c169028d)) (q (w 0x5a426241f582d2 0x1be0b4806e844f 0x20220b4c0b30531 0x16f4499422d819a) (w 0x8d62de89248463 0x61e1b981ff030d 0xac40ee423983e6 0x70c0f5819883bb)))) (q (q (q (w 0x1c0c356809a83d7 0xee01d80768137 0x27a203bc3af0295 0x175432f86450662) (w 0x52e02e80591012 0x42123c3f310f5 0x461c487b9007a 0x90413f85530bd5)) (q (w 0xdcc10780cb0486 0x83e4c387bd0f3a 0x2a3c5cb8b9b0501 0x1ef436d87a109f6) (w 0x9262ba855d0db2 0x862125c0810e8d 0x3c2126c0ab03fa 0x28e201bc037007e))) (q (q (w 0xa944854251945a 0x10240a789de84af 0x20543de8bb7024e 0x2974005412789f6) (w 0xa4101425b9806 0xd6c12840298182 0x8fc0e981668407 0x74e10580dd10d2)) (q (w 0x55a105c13d0455 0x5b4553415784ce 0x8f40e681848457 0xaec2e48ba884a3) (w 0xc641dd427381aa 0xa0651f83a884fb 0x29120c0c1810ab9 0x11ac0be8bcf0d0a))))) (q (q (q (q (w 0x9f613e82808513 0x12245408a4b15e1 0x288c12c854b03d6 0x7ae0f884e10fe2) (w 0x14544b281f50a6d 0x1ddc2a189e283eb 0x44e089836d05a6 0x27d4131828d14e1)) (q (w 0x27ea12cc0b90fe2 0xdc41a886850282 0x253c23589ab02fa 0x227412c8745110a) (w 0x177c3ed8795102a 0x1b9436d86d90dc6 0x145c2c380b90ac2 0x205445481128283))) (q (q (w 0x1b6413585f90fb6 0x15840c086e50db6 0xb40a341138166 0xd1c2758536805b) (w 0xe6c23382e4828f 0x23320bec3ab08ca 0x76a0c0c13909ca 0x39413b4135826a)) (q (w 0x4d2072c1b502ba 0x2e9a09ac1b503b2 0x19bc1d141d9833e 0x76e1f187db0f42) (w 0x60e11d81cd0305 0x12e02581d502cd 0x75636e81a90b19 0xb0211dc2671395)))) (q (q (q (w 0x202416b40e181c2 0xa064bc87f284b3 0x18044048bf10499 0x3c20989fd0056) (w 0xb441b7400f80b2 0xd5a015c443065e 0x177c1c48417001e 0x1a4404686db0fb6)) (q (w 0x27b42b186e50dc6 0x1a44046802b0172 0x1b8c02e80590fb6 0x2c42b189ed0db6) (w 0x1ef40a4400f8e7e 0xae37086cb0db2 0x206a046c1230499 0x1fd20a4c1f9153a))) (q (q (w 0x2a52145c957136a 0xa66209832f0a0a 0x80a14fc16d162d 0x29a4101c269041a) (w 0x8361ad83ad1402 0x15c2134c1ef0ad5 0x2f6443a42a18412 0xae62198342854f)) (q (w 0xf4c106c0050419 0x2a0401684888577 0x12f42708a230a96 0x3dc4c4402d8b6e) (w 0x1400481d281ef 0x74e2de82a08013 0x66428a81ed028d 0x287c11781f50b02))))))) (q (q (q (q (q (q (w 0xb94273834702aa 0x2742dc800500ee 0x1d341048b2e80ef 0x1d0c1f1874c828f) (w 0x1d0c1f2873e82ab 0x7d60aa873e83db 0x2f6415381590485 0x8be38a8209138e)) (q (w 0x2f1c2be82830721 0x13ec5a58a950422 0x20540224243882e 0x4942f885ef1006) (w 0xa86131860f01ea 0x26a0f6c2bb03d9 0xa8a020c4870082 0x19c350409b84da))) (q (q (w 0xadc4ff42a390ca 0x6414e42a78562 0x7b60f6874a853b 0x15f426881c10081) (w 0x2f1c54a86890d22 0x13ec2218b0b0422 0xcbc3e98b7e8083 0x109c215810c8383)) (q (w 0xac614a86d4821b 0x83439f83f1028d 0xaee0f6874b07a6 0x98c2d580f70b4d) (w 0x200c40a8bc1008a 0x19c07a85f10bde 0xebc10680b100e6 0x1f143a480050e8e)))) (q (q (q (w 0x27621b874d013a 0xf4c10683f10e7d 0x1d2c15d809d01ef 0xa7a04ec3d303da) (w 0x1d3203bc3af00ee 0x1d2c04e807701ee 0x10204ec3d303da 0xd4440e4041882e)) (q (w 0x1c408340f786a6 0x17ec19a833d0c2e 0x1bdc42b840d0826 0x9bc4148575120a) (w 0x99c136861a80e3 0x7b605c82aa820f 0x55c2c686b902e9 0x1e842cb86950136))) (q (q (w 0x17c42fa85f91006 0xc2407a840d0826 0x1e3204dc57500ce 0x176c45881070506) (w 0x1a5434485f90f7a 0x2d420b825313ee 0xd4414786b4820f 0x1e841b683710b1a)) (q (w 0xadc16941758fb6 0x20543f1849709fa 0xa541f082b0853f 0x15540258244852b) (w 0x45c025c04d0e7a 0x7e418a881a822f 0x694009807083f3 0x20f2009c1a70436))))) (q (q (q (q (w 0x1fd2038cb7f0fa2 0x1f6c3d0823b07da 0x69e20b811e834b 0x1a3c209840d03d1) (w 0x111408f8293051e 0x1d2419d84fb1222 0x2c404f873f0e8e 0x161c1d680050712)) (q (w 0x75a0f4c74b013a 0x1d6c19d857504de 0xd743bf41d78eae 0x2e640d28b088437) (w 0x20543de86cb01f6 0x104c2068293051e 0x28bc34586890d1e 0xcec444811f0fd6))) (q (q (w 0x1419d821b09f6 0x4a08fc74b013a 0x2c408f878304de 0x2743a583ad03ae) (w 0xa4c13681748027 0x21343f588570d16 0x4e0f48012823f 0x1bac3788543053d)) (q (w 0x2e4137800d1296 0x1dac3b6877109f6 0x1404e80130ea2 0x7a43a583af075a) (w 0x7b40bf8756801b 0x45e07181168027 0x3ee0a880fb02e5 0x10f41a982b716d5)))) (q (q (q (w 0x195434a836d1142 0x17c42fa85f90fb6 0x19c16a80f5051e 0x150c3614151852a) (w 0x1f6c40a836d05a6 0xb2c2f885ef065e 0x19c16a80f502a2 0x5ce49e837082a3)) (q (w 0x1f6c40a891d06d9 0x3d416585f10bde 0x3dc450417585aa 0x17d43ed865506da) (w 0x3de03381730be2 0x49a0b9c0050e8d 0x1a2418f82090196 0xcec3a5809d1112))) (q (q (w 0x1d2c00681730162 0x14c00941278e92 0x2e40a840138e92 0x274009812680a7) (w 0x8240d14013801a 0x82450e8742824f 0x5463a5800d0026 0x13344e7869d0d8d)) (q (w 0x1d143a3817f89f6 0x1d340028127034b 0x343a5809d0e92 0x43441b415182a2) (w 0x1d0c36f89bf07fa 0xfec17241d786b6 0x112086c42b021a 0x1a9c37b81250bbe)))))) (q (q (q (q (q (w 0x15d42ec85910fae 0x1d241378747008b 0xc0c2868257014e 0x1d343a180c7021a) (w 0x4c006809d03ae 0x31e0a8874b000a 0x1db43b4817f0f89 0x1d220bfc0050ed6)) (q (w 0x39c0ebc74d034a 0x31c113856902fe 0x544009800d013a 0x3d2006c74b000a) (w 0x2e4009c17501ee 0x5cc27d80670e7e 0x343a4874b013a 0x19c009400d82a2))) (q (q (w 0x31e0ed868a8027 0x1f9406d82b90605 0x2e9206dc3ad04ae 0x4e40c684910372) (w 0x39e0c981c309ca 0x9b4283833509b5 0x69c08f8ab504ce 0x39c11789f7082e)) (q (w 0x1cfc2ba80b900e2 0x82411589170e9a 0x1d1c239816d0a2e 0x1c60e78743000a) (w 0x1cfa07bc17b0e99 0x1d1410489170086 0x34038816d01ee 0x1d0a021c09d0e96)))) (q (q (q (w 0xe24021809f03a6 0x10e3a5800d02da 0x17d45b4859710a5 0x3d447d8297033e) (w 0x4ac151860f0b8e 0x1c63a280b100ce 0x1d2c02180050e8e 0x41c06d8714823f)) (q (w 0x2c5c3a6809b014e 0x2741d6811f097a 0x10c00685170e96 0x26c029873e8137) (w 0x143a38043013a 0xff403b40538e96 0xc0c2fb894680ef 0x83440584490c62))) (q (q (w 0x5f403b874d0162 0x16f43a280730256 0x19c0298743039e 0x36021800d0e96) (w 0xacc27d88150bb9 0x7f414e82588087 0x197c32081bb1016 0x2fb403d405387e6)) (q (w 0x1b1438089010af2 0x107c35586eb0d32 0x1bcc2358043077a 0x1ce26685750d52) (w 0x10845a2883b172d 0x55c5f74077869e 0x1e3452480b5026e 0x1ee313863700ae))))) (q (q (q (q (w 0x64204dc38b01e1 0x1ef420d878d00ae 0x1eea04ec4190f3a 0x15140948125102a) (w 0xaa41db860f0bde 0x36e13780b100ce 0x1a9c2ef808b0935 0x2f400f86770a8a)) (q (w 0x2e413783f103be 0x85a00fc2eb069e 0x17bc401879d0df6 0x2cea045c0f10be2) (w 0xcf451240bd86e6 0x14088406580ca 0x1d2c0068741020f 0x19c495411f8e86))) (q (q (w 0x4a60068740824b 0x89c23e80670541 0x2acc3a387490412 0x1f1439f8ac90762) (w 0x10dc00282eb0e9a 0x1f7c03981a48257 0x8241d8856f0346 0x1ce3a580050e8e)) (q (w 0x9bc03981e50e7d 0x1d2c05881290256 0x117c196812480e7 0x1aa4022840907a6) (w 0xec413780b10566 0x7c38a873f0236 0x36c06a80d30e12 0x1d1c03382b30116)))) (q (q (q (w 0x4ac137800500e6 0x1d243a580b10252 0x2b2439f4045823e 0x22e088874280e7) (w 0x3561f3833511a9 0x15aa06dc4130381 0x3dc02241118412 0x5b408840f78e96)) (q (w 0x46e3a580450223 0x1d0c08fc2250251 0x2acc39f40f781ee 0x1140b680f70b7a) (w 0x8240fc40f78e96 0x32c24a87bd0da2 0x19d420780490cda 0x1d1c2ba836d0cf2))) (q (q (w 0x46c2de81550e86 0x63c175834f0172 0x1d2c002800d01ee 0x1d2a006c129008a) (w 0x2be4016404982e6 0xc24196870907a6 0x12f4058889500ca 0x16dc09482b3001a)) (q (w 0x103c038874b008a 0xb60248129001a 0xb6016811f0e99 0x16f455984bd00e1) (w 0x34022802d0e86 0x7a016c0490e96 0x2e41a782730566 0x4a400680490e7e)))))))) (q (q (q (q (q (q (w 0xfa4140400d805a 0xb60cf8ae4803f 0x3c416c803701ad 0x7f440d8809081e) (w 0x1b942ef85f9042e 0x1b8c44e86d90f7a 0x34376833b0abe 0x20245c340378bd2)) (q (w 0x133c32d80370156 0x186c30e8191102e 0x1a4444e86d90f7a 0x34376855f0dc6) (w 0x2a2c0f38524806f 0x17e4505800308ee 0x1b2c371889d0dca 0x1924311833b0dc2))) (q (q (w 0x443a640458b96 0x100a024c00d0023 0x2ac10a8015008a 0x11637285df042e) (w 0x11b432e83bf06b1 0x2782032c1330bfe 0x149432e81e7077e 0x2a2c148847708ea)) (q (w 0x16448782d9007e 0x1b2c44e85f9008a 0x2ac03286ed0dc2 0x1e6c10a8217002a) (w 0x15f40fd86e50bbe 0x1b8c348833b006e 0xfe006855f0db6 0x11628084130b59)))) (q (q (q (w 0x12401c83e700f5 0x11401f840f0882 0x177c2fc80370afa 0x1b643de879d0dca) (w 0x342af86e30d22 0xce416e40398676 0x1b8436585d50806 0x85c0558215002a)) (q (w 0x6ca00ac6e50bbe 0x5402c890f08ee 0x104c2a08575042a 0xac0b28821081a) (w 0x1b942ef80390a06 0x1b8c44e86d90f7a 0x342af86e10d96 0x2fd45aa40398676))) (q (q (w 0x1b2c37285df0072 0x3419d855f0dc2 0x7e00f861c8073 0xfe02e8019121d) (w 0x1b8c3488265003d 0x1b84365803903b2 0x140c006855f0676 0x17fc31e8a0a808b)) (q (w 0x1964db813305e2 0x19419c8477015d 0x104c2a08219007e 0x7c0158165081a) (w 0x227437285df0092 0xcec0ec86e30d22 0x6f437086cb1042 0x342af86d90f7a))))) (q (q (q (q (w 0x1fb40b281908057 0x1140de802b0aea 0x76437686d90f7a 0x1b84365833b0072) (w 0xae058800d0abe 0x1d2201ccb7d0019 0x16416c402b8056 0x103400a403f856e)) (q (w 0x15f40fd892d16fe 0x3ac36c87bd006e 0x1b8436584fb1732 0x1b8c44e833b007e) (w 0x7a00ac00d0ab6 0x3ac5cc8015037a 0x1b643de833b09f6 0x1b8436586e30d22))) (q (q (w 0x220a00ac00d0ab6 0x26e407a8357019a 0x7e00680b100fe 0x1d0c01580150e91) (w 0xae412800c802b 0x7dc3bf4015802a 0x1e0038746806f 0x186a01fc741002a)) (q (w 0x55c07a80ef045a 0x30a022c5df0bf2 0x17416f8003011e 0x2c403f80f500b2) (w 0x156c37285f9086e 0x2002024c367001a 0x7141988337012a 0x1b643de80eb005e)))) (q (q (q (w 0x6845968b4e805f 0x1b2c36c881504ca 0xd5c19384fb0dc2 0x1b942fc80f500b2) (w 0xd5c016800d0ab6 0xbc024873f0172 0x156c37086cb086e 0x3f2017c4fb001a)) (q (w 0x334068805d00f2 0x17e40588a6d01ea 0x342ad86e50bbe 0x6740ca821c8093) (w 0x177c01680b100cb 0x156c37086cb0dca 0x3d2038c4fb001a 0x15ec24b82cf054e))) (q (q (w 0x3ac1fb83370a7a 0x1ef440a86e50bf2 0x13ec006855b0db2 0x1d0401780710092) (w 0x192017c03f002a 0xb3c11b402d805a 0x55c07a819101d6 0x205437285df0bf2)) (q (w 0x15d412f8a8f0db2 0x342ad86db0f42 0x88c0a582d88093 0x1b8c44e8425054e) (w 0x2e6c36c87bd172e 0xad4266855b0aea 0x2ac05c800d09f6 0xb3c00180f280cb)))))) (q (q (q (w 0x6440758237056e 0x2ac032808504ce 0x1b942fc8049016a 0x1ef45cb8a8f102a) (w 0x1e842ba825f0db2 0x126006855b0db6 0xbc02482490019 0xbe01f8015086e)) (q (w 0x1cfa016c4fb0059 0xba01fc74115ea 0x34008802f8056 0x16bc0de81908093) (w 0x151429e86bf038a 0x13ec48d8787005a 0x177c00a84370092 0x1ef440a879d0dca))) (w 0x156c37086cb0db2 0xac00d005e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15504023604),(1,3172975101312455720964),(2,2040039),(3,131956496588902),(4,1121514517064474665),(6,983093),(7,7933054781343073214504),(8,558512881093238837),(9,4058747617560959983636),(10,1080932087873576980),(13,33854018585800178959499308),(15,871594416043336440324874010677),(16,3579091739247999762454),(17,119996218178805023392759849),(18,3800484193329771479060),(19,68727060865109),(20,1121514519010517044),(21,434217),(23,131948979339317),(24,68727597539398),(26,1612442605139566599),(27,1035945570361876582),(28,8389402677),(29,9961593105865477586959),(30,139102516093015),(31,1139534410715676756),(32,34155954888309352400486431),(33,15237839335942586687575),(34,130870831898018107520966676),(35,104465953792135),(37,569519521387219261418342834217),(38,15436669071),(39,9187442423491218931764),(40,109414159106183),(41,54504595118854711901881867540202307637),(43,210015110283311),(45,18790817797),(48,66526158069777),(52,79723788034088),(53,8892375605649576943782),(54,436896997979791391),(55,75325540171817),(57,1139547610023395412),(58,126037305659656299185086516),(59,4612194981815968768031),(61,520008287399689219454717597652085277032501),(62,131948308316247),(63,8120606742),(64,127008694264021),(65,1026874047126208553),(68,8892375604548789968948),(69,131956832206935),(70,169335864074259),(73,210013230948383),(75,933513183026348575589851602952),(76,9335083949321189236886),(77,10330604571075469803528),(78,15237573604871128956972),(79,136903761068118),(80,123709488275615),(81,53332421566486),(82,9335174023510813229108),(86,9335174023513430990996),(91,463926292795531286),(93,1603450798913003525),(94,72846340961457691602108456),(95,117107988783156),(96,117107988668468),(98,30226466282644251840389124),(99,13023964319324383445012),(100,1026939476591665204),(103,136901613223976),(106,563003284903215112),(109,67077122302031),(112,8191322758109539328135),(114,118206560108584),(115,596757225119624655775154413608),(118,37783027504061769973211180),(124,180326685523973),(125,115465624975075979928346632),(127,9335174023513430991036),(128,9335083923479846879284),(130,16644751572),(131,136905304580183),(134,8449622218285310992597),(135,62129319895071),(136,140754200436776),(137,4464575987182570422325),(138,8449568153646620778548),(139,69521425950588288814538793),(142,1013430327178879126),(147,136904567357480),(150,1603336999258103813),(151,13135468944695324999685),(152,846777896961876020),(154,139099831173160),(155,153935184838661),(157,90718635196456),(158,125905154768936),(159,1139547611097505844),(160,633901773564526828017043546165),(161,1697912591500353589),(162,12101519022650376617992),(163,1121520016702799912),(164,1720466327187734579),(166,136901949571124),(171,1387177408666705940),(172,11745419304),(173,12013690932),(174,11208286248),(175,1860055372493676623),(176,1860043277530226697),(177,136901815214132),(179,1035923583015108649),(180,12988039205703236984917),(181,115154353777909426801123369),(182,136905372803112),(183,990910129817288852),(185,2039910),(187,9445818460806795747517),(188,125906698272808),(192,1085494519158644776),(193,57733181584610906826932264),(194,8560118009300832780328),(195,8892371071809956675624),(196,8560118003803140194344),(197,8560118009300832550952),(200,283758665448914974),(213,828760198978109492),(214,846777896961998900),(215,846777896022474804),(216,103916265185332),(218,12415565864),(219,1466420),(221,169333179719730),(223,33854018585813373099032620),(230,12819341489),(231,1121528813736173783),(232,31133455853815995061370920),(234,14020088513051010760749),(235,1135039062929604700),(238,7221379649260275209736745771909124),(240,136901815468084),(241,139104932995124),(242,5839167548),(245,633901773564567417596147302440),(247,136904835899432),(248,132506789388328),(249,132503030603816),(250,138553499222109),(255,132506789404712),(256,828749752678121524),(257,69521204589672047945220149),(258,9298019301845458124852),(259,139100905914420),(260,16711622696),(261,1031425479670136872),(263,8523224490912011444264),(264,4169459615997507649616),(265,101165137297460),(271,101166815035444),(272,8449437545956878884916),(275,1080992019110461481),(276,117107988676660),(277,1139547611097137192),(280,1121528813467639992),(281,9335183005970116821044),(282,1121528813467656376),(283,1612345296145604655),(284,8892371065211611840552),(289,307043285697658113927756218399),(291,208915598770253),(292,37783396483986388605911071),(293,123709488275558),(294,169328347742227),(296,70124671235668553455927336),(297,193520556802079),(299,8449581681490282053765),(301,65289927318509558187573380),(302,99143871148965503038455812),(304,1261109061404229640),(308,1153058409173942312),(312,972894630654926900),(314,959370087072161844),(315,101166211055668),(316,136904768684084),(317,14228103221),(318,5192893616968319584908098972024982),(322,945823972414286739894553780254),(324,487343506729533701417110764021195110711364),(325,7748135512656108416484088805163039),(332,56631359037502),(333,1720555385951739912),(340,18790916113),(343,1612349146651058214),(346,563016481458995308),(348,8449613206687674048671),(350,114860939934234693262360653),(353,66525151658025),(354,1860087808086777943),(355,68177841807444),(366,224306412503116),(373,8322211925),(375,1711436586065436741),(380,138552692973661),(381,544994935452770372),(395,227056735150159),(397,1878069770869030957),(405,139102583955577),(416,33853465129440271045066768),(421,139102583201876),(427,4464499408394571202580),(431,114861087508186733451255816),(441,15503515688),(444,10134429781),(449,7933045774144892575785),(450,1477234009796354089),(454,1540282755446259743),(459,178676478173188),(481,68727597703255),(483,968389382498730143),(485,14020912673427523215380),(500,23623114829),(522,193520556695583),(530,29017724957496355706208286),(540,968378385436033183),(575,68727597834341),(593,8120508436),(621,33853944789819433645621292),(633,186923486978116),(646,14429642884),(690,1878056575655616589),(745,222652312633348),(749,18790817814),(751,3547445),(754,3350799),(755,8120352788),(761,2892057),(764,3547417),(766,3547423),(768,3252517),(776,15238055567002373464151),(778,3547433),(781,217707194990636),(782,222105241501740),(784,544961945942671368),(786,544996034964373574),(801,3318085),(808,136903762026582),(810,3481929),(815,217709342736460),(816,124825723405301818104922116),(819,1139543212379906212),(820,13134536697925339521029),(821,68727597793340),(830,3449175),(840,3514721),(847,3481957),(852,62129319952471),(858,33853944789827131569438764),(864,436900846270709768),(873,126457864577158),(884,6652880441089724580999062288924676),(889,1612350795918647383),(904,1134986279256858705),(920,881490688558545325554251046980),(926,999917328870719647),(958,229256563826773),(966,210015110283326),(970,3416421),(974,3383639),(975,47833453682696),(976,3416445),(982,1720443784716410942),(990,3383679),(995,1612349146651205702),(997,66526963810389),(1004,3800484194429417340950),(1005,3416405),(1006,53332153114644),(1018,3320765255823988736044),(1028,26642366473),(1029,169333179719716),(1032,3514709),(1034,3383655),(1043,68727597662268),(1045,208915598770236),(1055,3449161),(1066,12986944728733633789956),(1067,4612235510914415722556),(1075,549492487162134590),(1076,118209849376915),(1084,563003285842878534),(1085,208915598770268),(1088,1387199398496583700),(1090,15301517381),(1092,193521630584924),(1094,4612235510914550038588),(1095,137454121820307),(1097,1013431976379195542),(1101,193522435891294),(1102,3514697),(1104,180325276237865),(1107,62128246087688),(1108,186923755470933),(1113,8120868905),(1114,16711622708),(1116,1711471770639220828),(1123,217726925414494),(1127,436895898468384788),(1143,1477237308465381417),(1156,16912982191),(1163,1121523864994226360),(1174,1720442135448969310),(1175,186925366026322),(1190,13221855373),(1195,4095641104608263618604),(1199,37783101313563211451580452),(1204,10671546500),(1205,68727597604924),(1206,68727597678654),(1208,1080981565830127687),(1210,1085494519158849702),(1212,222657614962764),(1228,14228299911),(1233,1135032458745126981),(1236,210013029621791),(1238,1153058408234655928),(1244,23623114843),(1247,1139534415213011077),(1248,1612350795918647334),(1250,1477236208819634217),(1251,14429642782),(1252,1711436585461653564),(1254,208915598639163),(1256,210014908588079),(1260,37480832969667857997201452),(1269,13209454080476299665487),(1270,8120336392),(1271,8120352776),(1272,1603340847884836932),(1273,138555311235258),(1275,563003285909766175),(1276,57430765635211376213082199),(1290,66526963810396),(1291,66526963794000),(1301,68727597703262),(1305,1153058409979617464),(1315,224855966539780),(1318,33249260510085932839911446),(1326,972895731307823239),(1327,828760198642458663),(1328,563010433473847383),(1329,68727597809726),(1336,544982288719904821),(1370,563009333559541845),(1375,563010433071169621),(1380,1139547610023633080),(1397,139103053717710),(1402,1139534415213011092),(1405,1126026365982359730),(1415,1720563081526566943),(1418,193520556818509),(1422,9482747966750479745108),(1431,1139547610023649464),(1439,87421309042820),(1442,188022327492639),(1459,1860043277261791294),(1464,55531847458896),(1472,188023401308247),(1474,8120885333),(1477,180325276221481),(1486,193522436022369),(1502,210013029638203),(1506,1085497268072390852),(1508,855785095411523719),(1509,68727597293607),(1516,12819202207),(1525,141303419248764),(1533,139103322218702),(1535,3320805789321354469380),(1539,108202661326193491427246103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ec02988090135 0x85c26981fd0cbe 0x17e4413866b1392 0x1b6c3d086e50bbe) (w 0x1b8c44e87bd0f3a 0x156c36c8317170a 0xf2c04e826f001a 0x55c36d87a10db2)) (q (w 0x342ad86e50bbe 0x56058802f002a 0xb6074839704b9 0x3200ac0150e91) (w 0x8dc531402f8946 0xc41e589570fea 0x20543ce815f1702 0x2c400681570566))) (q (q (w 0x1b6c3d086e50bbe 0xc6006855b0db2 0x1264df850d0131 0x1d041ad833d012d) (w 0x18c37186910e86 0xdc40a1873080a7 0x1f6c39f88850e8a 0x342b186db0f2a)) (q (w 0xc046823880c7 0x2ec07a803300aa 0x6043a280b100fe 0x1c544e38709017a) (w 0x1b942ef85f900a6 0x342b186db0f2a 0x524440403383fe 0x179c02a80cb030e)))) (q (q (q (w 0x1b942ef85f901ea 0x342b186d90f7a 0x1c240f980b106e6 0x158c3a18053082e) (w 0x543a38033001a 0xcc00787428067 0x18a007c741001a 0x221405c8a7104c6)) (q (w 0x2fec0f5800d0e7e 0x7fc1b9806b0b76 0x1d1c125874d002a 0x340088741001e) (w 0xab44ba400f8056 0xa340b882c3029e 0x13843338bc50246 0x1584372861500ce))) (q (q (w 0xae09b86608023 0xce00780390e85 0x15d44e88bcb0c41 0x342af86d90f7a) (w 0x1d04125827a80a7 0xaa019c033001e 0x17e436c80d30842 0xae006855f0dca)) (q (w 0x64453181bf0f19 0x1b942ef83cb02ae 0x1b643de86db0f42 0x1842031c00d0abe) (w 0x1d1c3a1837303fe 0x1ae058806280cb 0x342af80650db1 0x1ba2032c0150066))))) (q (q (q (q (w 0x1ad41a08055025e 0x48c1f981f3030e 0x209c415870903fa 0x9bc15481bb1016) (w 0x22743ca85f90a2e 0xf2c0ab809d0dc6 0x1b6c3d086e50bbe 0x107c006855f0db2)) (q (w 0x1b643de806300ae 0x342af8747086e 0x19405885170056 0x15600a8033001e) (w 0x19c029802b00d5 0x145c019800f00aa 0x276417d400f802a 0x11ac3e389eb059a))) (q (q (w 0x18044bc88c68057 0x93401581330c06 0x9ac132800312ae 0x27b41ab805900ba) (w 0x2c403f83e91372 0x1b942ef80150a2e 0x1b8c34886d9102a 0x1d0c006800f0ab6)) (q (w 0x7c135828a8007 0x24c37285f91372 0x2c5420a86d90f7a 0x156c3718691082e) (w 0xc3a1800f001a 0x2fec18281128007 0x7e006814107a6 0xfc1d589bf0405)))) (q (q (q (w 0x2fac3a6801f0e7e 0x124c00a80030e82 0xa0c5314003801e 0x28413d40158a0e) (w 0xe43a187410e2a 0x7c00a8044803f 0x1e8437285df0796 0x2c4006855b0db6)) (q (w 0x972001c003001e 0x174c40482b7006a 0x17e430e861b0c86 0x227436c88150dca) (w 0x1d3200ac55b0dc6 0xb1c006401f807a 0xc0068b850062 0xe058802f001e))) (q (q (w 0x27c2006cbd90871 0xa6a007c2ef09ae 0x1b8c44e86d90f7a 0x3cc00b802c8057) (w 0x19c47784a30566 0x1b8c44e86e50bf2 0x2fc00540178ac6 0x6d4072820b022a)) (q (w 0xd2c016c003036e 0x482017c74d06ce 0x59c0e5894d010e 0x12c02886d300de) (w 0xa9415c873d022e 0x345ec80e306b6 0x223a018c003036e 0x11a4081827d0b32)))))) (q (q (q (q (q (w 0x126c08c81970396 0xcb4156804d02ce 0x285c1e3843301c2 0x5bc1e983f915d6) (w 0x2f64006814f0062 0x20540db835b0202 0x38c27085630db2 0x16c42a400d8006)) (q (w 0x128c2ed809101a2 0x1a4437285f9082e 0x32018c5630dc6 0xc438a84a3014e) (w 0xbc00884370e8e 0xe0c3a4400d8e9a 0x36017800d06b6 0x1d3400680490e85))) (q (q (w 0x34195874c801b 0x26004825a801b 0x460db88b50052 0x1d2a014c0c104ad) (w 0xeb4008400d801a 0x46001802d001a 0x82c128815d0451 0x33c09e81b702f2)) (q (w 0xc600181ef005f 0xdf40444033801a 0x2b240d880fe806b 0x4fa01cc003015a) (w 0x103c03e403d8006 0x110c2f98260808b 0xcec036871d116a 0x1420780450ef6)))) (q (q (q (w 0x292022c00300ce 0x4544b4814d050e 0x108438d81b7116a 0x1143b6876b0d52) (w 0x1d040028033007a 0x1d3400680390022 0x33c134400d8006 0x2fc0d540118006)) (q (w 0xc014403382b6 0xe612587408053 0x1d0a019c0030065 0x474086403d8102) (w 0x2e2a022c3ab1126 0x75435a82ed05de 0x91a024c57510f6 0x1034024404b89a6))) (q (q (w 0x227436d87a1142a 0x157c033802b0dc6 0xf7c4e681908093 0x92415a842509aa) (w 0x15d43d684fb125a 0x7540c8404b8096 0x734023404d939a 0x5740da81850312)) (q (w 0x9fc5e440478006 0x2e7412487ad0e32 0x1b643de87610ec6 0x42af86e30d22) (w 0x5740bc804703e2 0x45409e80330016 0x340da802d036e 0x10c3a3402d8006))))) (q (q (q (q (w 0x157c36c802d0e92 0x11c0f8800d0002 0x6d408a80330016 0xc09e8179036e) (w 0x11cc1f58048805b 0x114014850c8067 0x1d04014c7430756 0x11600685170066)) (q (w 0x1b8c3488b9d0065 0x3ec02540338ac2 0xa43b087630056 0x20543de80450066) (w 0x1b6c36c86150f42 0x3403385610dca 0xa6001802d0002 0x1d1a011c0230cbd))) (q (q (w 0x11cc1b38001002e 0x1d2c01680290006 0x22343de8284802f 0x226c010868901a6) (w 0x103c06d887901aa 0x861f582b30aea 0x17c0b8801905ad 0x5a00cc64f0c1a)) (q (w 0x82014c003005e 0x1d04010c74700ce 0x3425e89170052 0xc00b88b5000a) (w 0xb601880168053 0xc45a81b70011 0x6dc08a802d0e82 0x19440018017116a)))) (q (q (q (w 0xa40838009802e 0xd45ec4029802e 0x1c6c4b4814d0426 0x1dac03382b30f3e) (w 0x8c413c89170eba 0x6dc08a8005097a 0xa40168017116a 0x297c00c402f8006)) (q (w 0xba413880c50016 0x1c5447788a1051a 0x10c21084190c9e 0x19c1d886a9114e) (w 0xd9c23987430566 0x1d240048173001a 0x6dc08a802d005e 0xc00b8029116a))) (q (q (w 0x3617587408013 0xf8c44480b3018d 0x6600181aa802f 0x6ba014c0030359) (w 0xc05f402d8006 0xc600180c0805f 0x782019c003036d 0xc0a640358006)) (q (w 0x11e0018200808b 0x812024c00302c5 0xc103404b8006 0x14e001821e80a3) (w 0x32202ac0030441 0xc04140598006 0x176001813080b7 0x8ca02fc00303c5))))))) (q (q (q (q (q (q (w 0xc10940638006 0x1ae001827480cb 0x9da000c0030001 0xc45a406d8006) (w 0x1c6001807480df 0x13a03ac0030279 0xc09d404f8006 0x1ee00181b480f3)) (q (w 0x82a03ec00302f1 0xc09a407f8006 0xe00180e48103 0x412008c5bd0021) (w 0x49a041c747000a 0xabc4974085875e 0x1b6c36c87db102a 0x4e1f88012810f))) (q (q (w 0x7c4028815904a1 0x236004873e8113 0xcc3a480890e99 0x22603e807b00ea) (w 0x271c1968177047d 0x15d44fb85c110ae 0x161c131807b0066 0x2241f8874903e2)) (q (w 0x23e03e8743011a 0x27dc12a89c70089 0x1d0c04780e70332 0x98c03d80010012) (w 0x1d240f885871212 0x234044807d07e2 0x2464b5874a811f 0x1f4131808f010a)))) (q (q (q (w 0x1d0a044c089011a 0x1fc05387410fba 0x23e044808d00f6 0x22400480110209) (w 0x60a008c749011e 0x14c11e850d003a 0x7603d803302b2 0x1d0a044c0910e99)) (q (w 0x1d340448085002e 0x2439f801d00a2 0x98c03d807f00ea 0x1d02008c01100fa) (w 0x98c008808d03ca 0x1434032401180fa 0x4200bc03300aa 0x26640b3401d9166))) (q (q (w 0x11c036807580a6 0x44000800901c6 0x98c014407d80de 0x1d4023407f814e) (w 0x401980090482 0x2232023c06f0022 0x103c3ee83e300fe 0x1d617585750066)) (q (w 0x3c400580a700a9 0x23400e874a80ab 0x7241c284da803b 0x1ef441f8bbd0352) (w 0x27dc55f8ab510ce 0x94c20b86890d1a 0x1d340fa87430aea 0x11cc3a4805f039e))))) (q (q (q (q (w 0x4400e80090e7e 0x844178824280ff 0xcec03386c1157e 0x2439f8473082e) (w 0x1d1c03f84fb0022 0x4c3a640858002 0x29c0428743165e 0x1cfc03f84fb002e)) (q (w 0x7403787410012 0x4e00087470022 0x74009807d0e29 0x1d43a140138e82) (w 0x740378a330b7a 0x5e004873f0026 0x1c5400b80770e91 0x4c17580010e8e))) (q (q (w 0x15203ac0090e7e 0x32c06f80d90bde 0x1d24023804300ce 0x440198075002e) (w 0x1cfc175801d00de 0x43a380130012 0xbc018800a8003 0xc403c80188013)) (q (w 0xbc06e80648023 0x1ec00180110016 0x1d0402d80138066 0x5e000873f0e86) (w 0x21a00cc69102d1 0x1b6c2b2896b01da 0x2042ad8a170e9a 0xdcc5ec87470336)))) (q (q (q (w 0x271c036823f029e 0x1f2c20b840d0e2a 0x1d0c02d807b07ca 0x401980170e8a) (w 0x1f6c00c401d8e96 0x1b9436d86e30bf2 0x1d943af875d0abe 0x5e0008017003a)) (q (w 0x2c01880790059 0x2f64022401980d6 0x1a2c4dc8288803b 0xcd440a86550d3e) (w 0x233c33686730fb6 0x1dfc016c0b309e6 0x1458e89a30ef2 0xd2017c0010a2e))) (q (q (w 0x204409186f51172 0x1cfc05988a9004a 0xbc2ba87450e8e 0x1448b856b05f2) (w 0x400b816d0412 0x9040ae8008804b 0x960128740805f 0x144d682f903ad)) (q (w 0x170c3a080010412 0x963a18017004a 0x1d12018c0130e81 0xa4c01640438002) (w 0x72016c77b0eae 0x2dc438b808101c6 0x10c016833b0082 0x1d042c382090456)))))) (q (q (q (q (q (w 0x2dc43aa401d800a 0x14016833b003a 0x10c104822b0b0e 0x1d0c00b80250062) (w 0x257a00bc00100b6 0x5c3a1401d84fe 0x156c16286d8802f 0x83c01b402580f6)) (q (w 0x103c1c4807b004a 0x5740288018804b 0x1d2a00cc07b02b2 0x5a012c017004a) (w 0x963a580250786 0x240ae80690315 0x74438881f30096 0x1dfc019846b13f2))) (q (q (w 0x824002840f0ef2 0x824115800102da 0xec085402d802e 0x1a0c16e85fd0bca) (w 0x28c19e8335038e 0x1c7c3ec8a4d0726 0x2f6406581d10532 0x25c411e824104fe)) (q (w 0x11ac01980190102 0xb43ba877b0f06 0xe241048005081e 0x660008017004a) (w 0x643a6822b0ead 0x82400b8389001a 0x2e045ff400d804a 0x19f415e80f90726)))) (q (q (q (w 0x1bfc375864f0d12 0x9fc282878d16ce 0xcc15989f914c2 0x5c20787450e8e) (w 0x42ba8209000a 0x1d2a006c00d004a 0x1cfc00b8019803e 0x1d2a00fc01705d6)) (q (w 0x7c00b840f1456 0x1d2402f874c803f 0x3400b8021003e 0x5a006c01f000a) (w 0x7c28b80050116 0x192006c743001a 0x1e3200bc033005e 0x90413f814f180e))) (q (q (w 0x1bc01980cb008a 0x8d200fc7bd102a 0xdcc57d402180de 0xd8c06e886900c6) (w 0xc040805d0016 0xe000803300f6 0x128c0538af50e99 0x2e006873f0026)) (q (w 0x27ca009c0130e7d 0x2a41c08015049e 0xc6c09680f5014e 0x11ac07d80330aae) (w 0xe41ad83ab08e2 0x3421b873f007a 0x1e5437286150bf2 0x1b643de88150db6))))) (q (q (q (q (w 0x403385870aba 0x2e021800b0026 0xc028837900a5 0xd02001c74d00f6) (w 0x159403088a907ba 0xa4c03389c5028a 0x1f6c00684370006 0x1574371889d0db6)) (q (w 0x1b6c3be800b0086 0x1d0400580430aba 0x1d0400680210e96 0x6439f400b8e92) (w 0x291c4f74015970a 0xacc5c080f905ba 0x227436c879d02c2 0x11ac005855f0dc6))) (q (q (w 0x1e54007815f0086 0x1b642ba86db0f42 0x3e00580430abe 0xe344d480570035) (w 0x660058421161e 0x2d1400c85430635 0x1e7436d800f0e2a 0x2c2af86d90f7a)) (q (w 0x37c00440198086 0xdcc11e82410096 0x161c019800f0e8e 0x1ec00a873f0032) (w 0x3e3a5800b170a 0x8a00dc0150015 0xd7c01586e50bf2 0x1b6c3ca87a100ce)))) (q (q (q (w 0x8600580430aba 0xf7c4b680570099 0x6408480210832 0x1b643de86db0f42) (w 0x6c00585750aba 0x442007c74b001e 0x66006800f0b7a 0x2dc477801f0c9d)) (q (w 0xa4c00582eb08d6 0x8c439f87470086 0x3c002801900de 0x1cfa005c749001a) (w 0x1b428680110006 0x2a001c07b0066 0x53c003800f9382 0x157436c88150006))) (q (q (w 0x10c00585170e96 0x1d040a3800d0e82 0x29740044003801a 0x1d0439f803f0756) (w 0x19a405981dc8013 0xab4235874d0012 0x34021800f02a6 0x1f6c27d846b0c4a)) (q (w 0x1b6440a86db0f2a 0x10c00580030aba 0x1d040058517000e 0x1bc5974003801a) (w 0x1d04001874d0e96 0x11fc0214003801a 0x260058003000f 0x10c00580270025)))))))) (q (q (q (w 0x1bc113856e801f 0x10dc3a58005013e 0x3c005800d0a2e 0x1d0400180090002) (w 0xc2ac80148007 0x24003800a8013 0x1cc3a640078e96 0x1bc001800d05d6)) (q (w 0x43c38a4009800e 0x1c001800b02e6 0x5c02c8b3e801f 0xcc00683b10022) (w 0x4007800700de 0x1a9c3798082801b 0x3439f874500e2 0x1c03780030712))) (q (q (w 0x36000800b0012 0xa4091801d009d 0x272413180350092 0xc1c484fb02d6) (w 0x34003806f0066 0x240058745099a 0x1c00287470002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h91 h96 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1256 u17 17) u27 27),Z2372,Z3491⟩,⟨(R Z352 u69 69),(R u63 Z1569 63),Z2579,Z3722⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1939 101),(R u63 Z2814 63),Z3884⟩,⟨Z1024,(R Z2166 u122 122),(R u121 Z3138 121),Z4162⟩⟩,⟨⟨(R u65 Z65 65),Z1326,(R u63 Z2401 63),Z3545⟩,⟨(R u65 Z447 65),Z1756,Z2630,Z3782⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u101 Z1996 101),(R Z2882 u52 52),Z3979⟩,⟨(R u21 Z1080 21),(R Z2217 u123 123),Z3199,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u91 Z1391 91) u123 123),(R (R Z2459 u16 16) u64 64),Z3635⟩,⟨Z505,Z1809,Z2688,Z3824⟩,⟨Z927,Z2035,(R u57 Z2925 57),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),(R (R Z3313 u96 96) u127 127),(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1496,Z2484,Z3666⟩,⟨Z556,(R u101 Z1891 101),Z2790,Z3862⟩,⟨Z972,(R u121 Z2102 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4126⟩,⟨Z1189,Z2340,Z3341,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z1274 91) 121),Z2382,Z3505⟩,⟨Z403,(R u91 Z1596 91),(R Z2588 u122 122),Z3758⟩,⟨Z724,(R u37 Z1960 37),(R Z2829 u53 53),(R (R Z3903 u32 32) u96 96)⟩,⟨Z1039,Z2170,Z3166,Z1039⟩⟩,⟨⟨(R u65 Z69 65),(R Z1337 u122 122),Z2412,Z3563⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R Z1760 u97 97) u100 100),(R Z2642 u123 123),Z3787⟩,⟨Z897,(R u101 Z2000 101),Z2888,Z4024⟩,⟨(R u21 Z1085 21),(R Z2222 u123 123),(R Z3209 u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1424 91),Z2465,Z3644⟩,⟨(R (R Z511 u76 76) u78 78),(R (R Z1814 u97 97) u100 100),(R Z2699 u100 100),Z3828⟩,⟨(R Z931 u81 81),(R Z2058 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u21 Z1144 21),(R u101 Z2313 101),Z3318,(R u21 Z1144 21)⟩⟩,⟨⟨Z173,(R u14 Z1510 14),Z2488,Z3689⟩,⟨(R u12 Z567 12),(R u37 Z1906 37),Z2794,Z3868⟩,⟨Z989,Z2124,(R (R Z3099 u122 122) u123 123),Z4133⟩,⟨(R Z1206 u32 32),(R u14 Z2344 14),Z3425,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1296,Z2389,Z3512⟩,⟨(R u1 Z408 1),(R u36 Z1724 36),(R Z2593 u122 122),Z3762⟩,⟨Z771,(R u37 Z1971 37),Z2851,Z3916⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z88,(R u91 Z1369 91),Z2421,Z3569⟩,⟨(R u14 (R u12 Z471 12) 14),(R u36 Z1771 36),Z2674,Z3811⟩,⟨Z903,(R u36 Z2017 36),Z2906,Z4031⟩,⟨(R u85 Z1107 85),Z2261,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2472,Z3653⟩,⟨(R u12 Z517 12),(R u36 Z1831 36),Z2766,Z3833⟩,⟨Z943,(R u57 Z2070 57),(R u121 Z2942 121),Z4115⟩,⟨(R u85 Z1159 85),Z2325,Z3323,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u14 Z1520 14),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3710⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1911 37),Z2798,Z3876⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),(R Z3104 u122 122),Z4139⟩,⟨Z1224,(R u14 Z2348 14),Z3433,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),(R u63 Z2394 63),Z3519⟩,⟨(R u65 Z440 65),Z1729,(R (R Z2616 u52 52) u59 59),Z3775⟩,⟨Z776,(R u101 Z1985 101),Z2862,Z3971⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2205,Z3187,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1375 91),Z2437,Z3611⟩,⟨(R u12 Z475 12),Z1782,Z2680,Z3818⟩,⟨Z922,Z2025,Z2910,Z4043⟩,⟨(R u85 Z1111 85),(R (R Z2275 u76 76) u100 100),Z3302,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1482 85),Z2479,Z3660⟩,⟨(R u91 Z550 91),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2771,Z3858⟩,⟨(R u91 Z967 91),(R Z2086 u33 33),Z3052,Z4121⟩,⟨(R u85 Z1170 85),(R u14 Z2333 14),Z3331,(R u85 Z1170 85)⟩⟩,⟨⟨Z334,(R (R Z1549 u78 78) u96 96),(R (R Z2562 u52 52) u58 58),Z3716⟩,⟨Z657,(R u101 Z1934 101),Z2806,Z3880⟩,⟨Z1017,Z2154,(R u57 Z3112 57),Z4146⟩,⟨Z1235,Z2361,Z3439,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 (R u91 Z1265 91) 121),(R Z2377 u78 78),Z3495⟩,⟨(R Z375 u16 16),(R u63 Z1573 63),Z2580,Z3724⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1941 101),(R u63 Z2815 63),Z3885⟩,⟨Z1036,(R Z2167 u122 122),(R u121 Z3150 121),Z4163⟩⟩,⟨⟨(R u65 Z66 65),Z1328,(R u63 Z2402 63),Z3546⟩,⟨(R u65 Z450 65),Z1757,Z2636,Z3783⟩,⟨Z883,(R u101 Z1997 101),(R (R Z2884 u52 52) u64 64),Z4017⟩,⟨(R u21 Z1081 21),(R Z2219 u123 123),(R Z3205 u122 122),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z115 65),(R (R u91 Z1392 91) u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3639⟩,⟨(R (R Z506 u76 76) u78 78),Z1810,Z2691,Z3825⟩,⟨Z928,Z2045,(R u57 Z2926 57),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u21 Z1133 21),(R u101 Z2304 101),(R (R Z3314 u96 96) u127 127),(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1500,Z2485,Z3668⟩,⟨(R u91 Z557 91),(R u101 Z1895 101),Z2791,Z3863⟩,⟨(R u91 Z980 91),(R u121 Z2106 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4129⟩,⟨Z1195,Z2341,Z3372,Z1195⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 (R u91 Z1277 91) 121),Z2383,Z3506⟩,⟨Z404,(R (R Z1603 u96 96) u127 127),(R Z2589 u122 122),Z3759⟩,⟨(R Z749 u16 16),(R u37 Z1961 37),Z2838,Z3907⟩,⟨Z1040,Z2188,Z3178,Z1040⟩⟩,⟨⟨(R u65 Z70 65),(R Z1338 u122 122),Z2413,Z3564⟩,⟨(R u12 Z462 12),(R (R Z1761 u97 97) u100 100),(R Z2644 u123 123),Z3789⟩,⟨Z898,Z2009,Z2894,Z4025⟩,⟨(R u85 Z1103 85),Z2250,(R Z3210 u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1429 91),Z2467,Z3645⟩,⟨Z512,(R u36 Z1819 36),Z2753,Z3829⟩,⟨(R Z932 u81 81),(R Z2060 u100 100),(R u121 Z2939 121),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u85 Z1156 85),(R u101 Z2316 101),Z3319,(R u85 Z1156 85)⟩⟩,⟨⟨Z179,(R u14 Z1517 14),(R u57 Z2490 57),Z3697⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u37 Z1907 37),Z2795,Z3873⟩,⟨Z990,(R (R Z2138 u44 44) u58 58),(R (R Z3100 u122 122) u123 123),Z4134⟩,⟨Z1215,(R u14 Z2345 14),Z3427,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1305,(R u63 Z2390 63),Z3514⟩,⟨(R u1 Z415 1),(R u36 Z1726 36),Z2594,Z3763⟩,⟨Z773,(R u37 Z1972 37),(R (R Z2856 u117 117) u127 127),Z3964⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),(R Z3183 u58 58),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1370 91),Z2426,Z3570⟩,⟨(R u14 (R u12 Z472 12) 14),(R u36 Z1773 36),Z2675,Z3813⟩,⟨(R Z906 u17 17),Z2019,Z2907,Z4032⟩,⟨(R u85 Z1108 85),(R (R Z2271 u76 76) u100 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),Z2473,Z3654⟩,⟨(R u12 Z519 12),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2767,Z3835⟩,⟨Z946,(R u57 Z2074 57),(R u121 Z2943 121),Z4116⟩,⟨(R u85 Z1166 85),Z2329,Z3325,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1533,Z2541,Z3712⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 Z1913 37),Z2799,Z3877⟩,⟨(R (R Z1014 u28 28) u52 52),Z2144,Z3105,Z4141⟩,⟨Z1227,(R u14 Z2349 14),Z3434,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1313 u58 58),Z2395,Z3521⟩,⟨(R u65 Z441 65),Z1732,(R (R Z2618 u52 52) u59 59),Z3776⟩,⟨Z812,(R u101 Z1986 101),Z2875,Z3972⟩,⟨Z1076,Z2207,Z3188,Z1076⟩⟩,⟨⟨(R u1 Z100 1),(R u91 Z1384 91),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R u14 Z476 14),Z1785,Z2682,Z3820⟩,⟨Z923,(R u36 Z2028 36),Z2911,Z4046⟩,⟨(R u85 Z1112 85),Z2276,Z3304,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1488 85),Z2480,Z3661⟩,⟨Z551,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2776 u53 53),Z3859⟩,⟨Z969,(R u121 Z2093 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4122⟩,⟨(R u85 Z1171 85),Z2335,Z3333,(R u85 Z1171 85)⟩⟩,⟨⟨Z335,(R (R Z1550 u78 78) u96 96),(R (R Z2563 u52 52) u58 58),Z3718⟩,⟨Z660,(R u101 Z1936 101),(R u63 Z2811 63),Z3881⟩,⟨Z1020,Z2156,(R u63 (R u57 Z3117 57) 63),Z4150⟩,⟨(R u57 Z1242 57),Z2366,Z3458,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),(R Z2379 u78 78),Z3500⟩,⟨Z401,(R (R Z1574 u27 27) u32 32),Z2583,Z3752⟩,⟨(R u14 Z689 14),Z1958,(R u63 Z2823 63),Z3886⟩,⟨Z1037,(R Z2168 u122 122),(R (R Z3155 u117 117) u127 127),Z4165⟩⟩,⟨⟨(R u65 Z67 65),Z1331,Z2404,Z3551⟩,⟨Z455,Z1758,Z2639,Z3784⟩,⟨Z894,(R u101 Z1998 101),(R (R Z2885 u52 52) u64 64),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u21 Z1082 21),(R Z2220 u123 123),(R Z3206 u122 122),(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u91 Z1393 91) u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3641⟩,⟨(R (R Z507 u76 76) u78 78),Z1811,(R Z2696 u100 100),Z3826⟩,⟨Z929,Z2046,(R u57 Z2927 57),(R (R Z4071 u32 32) u96 96)⟩,⟨(R u21 Z1140 21),(R u101 Z2307 101),(R (R Z3315 u96 96) u127 127),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u14 Z1506 14),Z2486,Z3670⟩,⟨(R u91 Z558 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2792,Z3864⟩,⟨(R u91 Z982 91),(R Z2112 u97 97),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4130⟩,⟨Z1201,(R u14 Z2342 14),Z3390,Z1201⟩⟩⟩,⟨⟨⟨Z35,Z1288,(R u63 Z2385 63),Z3508⟩,⟨Z405,Z1712,(R Z2591 u122 122),Z3760⟩,⟨Z751,(R u37 Z1969 37),Z2839,Z3908⟩,⟨Z1041,(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64),Z1041⟩⟩,⟨⟨(R u65 Z71 65),(R Z1339 u122 122),Z2415,Z3566⟩,⟨(R u12 Z463 12),Z1765,(R Z2645 u123 123),Z3791⟩,⟨Z899,Z2011,Z2897,Z4026⟩,⟨(R u85 Z1104 85),Z2252,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1435,Z2468,Z3651⟩,⟨(R u12 Z513 12),(R u36 Z1822 36),Z2764,Z3830⟩,⟨(R Z934 u81 81),Z2064,(R u121 Z2940 121),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u85 Z1157 85),(R u101 Z2320 101),Z3321,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1518,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3707⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u37 Z1908 37),Z2796,Z3874⟩,⟨Z992,(R (R Z2140 u44 44) u58 58),(R (R Z3101 u122 122) u123 123),Z4137⟩,⟨Z1218,Z2346,Z3430,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1310 u28 28) u58 58),Z2391,Z3515⟩,⟨(R u65 Z434 65),(R u36 Z1727 36),Z2606,Z3764⟩,⟨Z774,(R u37 Z1974 37),(R (R Z2858 u117 117) u127 127),(R (R Z3966 u32 32) u96 96)⟩,⟨(R u85 Z1062 85),Z2198,(R (R Z3184 u58 58) u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1372 91),(R Z2432 u127 127),Z3608⟩,⟨(R u12 Z473 12),(R u36 Z1774 36),Z2677,Z3816⟩,⟨Z920,(R u36 Z2022 36),Z2908,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u85 Z1109 85),(R (R Z2273 u76 76) u100 100),(R u63 (R Z3237 u59 59) 63),(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R u85 Z1475 85),Z2474,Z3656⟩,⟨(R u12 Z521 12),(R (R u36 Z1840 36) u44 44),Z2768,Z3840⟩,⟨(R (R Z957 u17 17) u27 27),(R u57 Z2076 57),(R u121 Z2944 121),Z4117⟩,⟨(R u85 Z1167 85),Z2330,Z3327,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1544,Z2551,Z3713⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1932 101),(R Z2802 u117 117),Z3878⟩,⟨(R (R Z1015 u28 28) u52 52),Z2145,(R u63 (R u57 Z3106 57) 63),Z4144⟩,⟨(R Z1229 u96 96),Z2356,Z3436,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1314 u28 28) u58 58),(R u63 Z2398 63),Z3524⟩,⟨(R u65 Z443 65),(R Z1737 u33 33),(R (R Z2619 u52 52) u59 59),Z3778⟩,⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R u101 Z1987 101),(R (R Z2880 u52 52) u64 64),Z3974⟩,⟨(R u21 Z1077 21),Z2211,Z3192,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u91 Z1389 91) u123 123),(R (R Z2457 u16 16) u44 44),Z3620⟩,⟨(R u14 Z478 14),(R Z1791 u33 33),Z2684,Z3821⟩,⟨Z924,(R u36 Z2029 36),(R u57 Z2923 57),Z4047⟩,⟨Z1129,(R u37 Z2278 37),Z3307,Z1129⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1490 85),Z2482,Z3663⟩,⟨(R u91 Z554 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2777 u53 53),Z3860⟩,⟨(R u91 Z970 91),(R u121 Z2096 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4124⟩,⟨Z1180,(R u14 Z2336 14),Z3337,Z1180⟩⟩,⟨⟨Z343,(R (R Z1552 u78 78) u96 96),(R (R Z2565 u52 52) u58 58),Z3719⟩,⟨(R (R Z665 u69 69) u78 78),(R u101 Z1937 101),Z2812,Z3882⟩,⟨Z1021,Z2158,(R u63 (R u57 Z3118 57) 63),Z4151⟩,⟨(R u57 Z1245 57),Z2367,Z3467,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),(R Z2380 u78 78),Z3501⟩,⟨Z402,(R u91 Z1591 91),Z2586,Z3756⟩,⟨(R (R u14 Z697 14) u16 16),(R u37 Z1959 37),(R u63 Z2824 63),Z3900⟩,⟨Z1038,(R Z2169 u122 122),Z3158,Z1038⟩⟩,⟨⟨(R u65 Z68 65),(R Z1336 u122 122),Z2409,Z3557⟩,⟨Z459,(R (R Z1759 u97 97) u100 100),(R Z2641 u123 123),Z3786⟩,⟨Z896,(R u101 Z1999 101),Z2887,Z4023⟩,⟨(R u21 Z1083 21),(R Z2221 u123 123),(R Z3207 u122 122),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1422 91),Z2464,Z3642⟩,⟨(R (R Z508 u76 76) u78 78),(R (R Z1813 u97 97) u100 100),(R Z2698 u100 100),Z3827⟩,⟨(R Z930 u81 81),Z2051,(R u57 Z2928 57),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u21 Z1142 21),(R u101 Z2310 101),Z3317,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1507,Z2487,Z3680⟩,⟨(R Z560 u76 76),Z1905,Z2793,Z3866⟩,⟨(R Z985 u81 81),Z2117,Z3097,Z4131⟩,⟨(R Z1203 u32 32),Z2343,Z3399,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1293,(R u63 Z2388 63),Z3509⟩,⟨Z406,(R u36 Z1723 36),(R Z2592 u122 122),Z3761⟩,⟨Z759,(R u37 Z1970 37),Z2842,Z3909⟩,⟨(R u21 Z1046 21),(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),(R u21 Z1046 21)⟩⟩,⟨⟨Z87,(R Z1340 u122 122),Z2417,Z3568⟩,⟨(R u14 (R u12 Z470 12) 14),(R u36 Z1770 36),(R Z2646 u123 123),Z3810⟩,⟨Z901,(R u36 Z2016 36),Z2898,Z4030⟩,⟨(R u85 Z1106 85),Z2255,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1447,Z2471,Z3652⟩,⟨(R u12 Z516 12),(R u36 Z1825 36),Z2765,Z3832⟩,⟨Z936,(R u57 Z2067 57),(R u121 Z2941 121),Z4114⟩,⟨(R u85 Z1158 85),(R u101 Z2322 101),Z3322,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u14 Z1519 14),(R u121 Z2516 121),Z3708⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u37 Z1910 37),Z2797,Z3875⟩,⟨Z1001,(R (R Z2141 u44 44) u58 58),(R (R Z3102 u122 122) u123 123),Z4138⟩,⟨Z1221,(R u14 Z2347 14),Z3432,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1311 u28 28) u58 58),(R u63 Z2392 63),Z3517⟩,⟨(R u65 Z437 65),(R u36 Z1728 36),(R (R Z2615 u52 52) u59 59),Z3765⟩,⟨Z775,Z1983,Z2859,Z3970⟩,⟨(R u85 Z1066 85),Z2201,Z3186,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1373 91),Z2435,Z3610⟩,⟨(R u12 Z474 12),(R u36 Z1775 36),Z2678,Z3817⟩,⟨Z921,(R u36 Z2023 36),Z2909,Z4041⟩,⟨(R u85 Z1110 85),(R (R Z2274 u76 76) u100 100),Z3301,(R u85 Z1110 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1481 85),Z2478,Z3658⟩,⟨(R Z538 u27 27),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2770,Z3854⟩,⟨(R (R Z962 u17 17) u27 27),(R u57 Z2080 57),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4120⟩,⟨(R u85 Z1168 85),Z2332,Z3328,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1547 u78 78) u96 96),Z2560,Z3715⟩,⟨Z656,(R u101 Z1933 101),(R Z2803 u117 117),Z3879⟩,⟨Z1016,Z2152,(R u57 Z3111 57),Z4145⟩,⟨(R Z1230 u96 96),Z2358,Z3437,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1325,(R u63 Z2399 63),Z3525⟩,⟨(R u65 Z446 65),Z1755,Z2627,Z3780⟩,⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R u101 Z1995 101),(R (R Z2881 u52 52) u64 64),Z3977⟩,⟨(R u21 Z1078 21),Z2214,Z3193,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u91 Z1390 91) u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3632⟩,⟨Z495,Z1808,Z2686,Z3823⟩,⟨Z925,(R u36 Z2030 36),(R u57 Z2924 57),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u21 Z1130 21),(R u37 Z2281 37),(R (R Z3312 u96 96) u127 127),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1493 85),Z2483,Z3665⟩,⟨(R u91 Z555 91),(R u101 Z1889 101),(R Z2778 u53 53),Z3861⟩,⟨(R u91 Z971 91),(R u121 Z2100 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4125⟩,⟨Z1182,(R u14 Z2339 14),Z3339,Z1182⟩⟩,⟨⟨Z346,Z1553,(R (R Z2567 u52 52) u58 58),Z3721⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 Z1938 101),Z2813,Z3883⟩,⟨Z1023,(R Z2164 u122 122),(R u121 Z3137 121),Z4152⟩,⟨(R u57 Z1254 57),Z2369,Z3488,(R u57 Z1254 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
