import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2617527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354475212896) (lf 57349) (lf 57349)) (lf 11879686313) (lf 16846151899) (lf 3522841)) (node (lf 7674638256168252833928) (lf 68723570810909) (lf 1008928926708973774) (lf 3375457)) (node (lf 1261021641035644936) (lf 663621) (lf 68726792429645) (lf 136349643374616)) (node (lf 10847144907794593103878) (lf 14430150867) (lf 17114816699) (lf 11274838056))) (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 1387141674136125476) (lf 68725718556749) (lf 3244331)) (node (lf 29139004465171) (lf 4228243487) (lf 9445746397716005191888) (lf 3342703)) (node (lf 10478164998020038557708) (lf 5436448837) (lf 69826438094895) (lf 136349911810076)) (node (lf 368675) (lf 117112149942421) (lf 1720444884832075870) (lf 123157382692916))) (node (node (lf 13355835527) (lf 2039989) (lf 139103322218653) (lf 3326271)) (node (lf 117108525670547) (lf 680003) (lf 129757741858980) (lf 3441021)) (node (lf 123705863938201) (lf 6376005711) (lf 17248919729) (lf 16643981342)) (node (lf 3288702989) (lf 122610110881991) (lf 17249067233) (lf 15435874371))) (node (node (lf 84122371432581) (lf 16845889723) (lf 53332689936415) (lf 3375445)) (node (lf 47830836387863) (lf 1630279) (lf 991335) (lf 136349106503696)) (node (lf 29139809902597) (lf 5436465169) (lf 1728691) (lf 15033720928)) (node (lf 4228243471) (lf 123709622493337) (lf 3416479) (lf 15772319828)))) (node (node (node (node (lf 1335429) (lf 15301697636) (lf 1335429) (lf 1335429)) (lf 1466419) (lf 1810525) (lf 3440925)) (node (lf 3422740499) (lf 139100906021021) (lf 1585320401457348688) (lf 3514795)) (node (lf 14563877001) (lf 647245) (lf 15906676941) (lf 10469269532)) (node (lf 15503532199) (lf 14430134419) (lf 1711436586065690716) (lf 123156577386536))) (node (node (node (lf 13221601413) (lf 138555109113976) (lf 13221601413) (lf 13221601413)) (lf 103915996995749) (lf 105181121517887267174711324) (lf 3178801)) (node (lf 46731190542357) (lf 11732696719070832476190) (lf 9445746397715736690848) (lf 3252619)) (node (lf 6936696433977169445004) (lf 7315497029) (lf 16040911023) (lf 1335326)) (node (lf 1417379) (lf 990910679573217476) (lf 141304358756543) (lf 15772057652))) (node (node (lf 7305658333200028598407) (lf 12148088985) (lf 139103053652125) (lf 3440961)) (node (lf 117108525703317) (lf 1728707) (lf 1892455) (lf 3383707)) (node (lf 123156108116112) (lf 7449862223) (lf 1153052362329948336) (lf 11275624488)) (node (lf 11879686309) (lf 999917878962176198) (lf 17249018081) (lf 1597547))) (node (node (lf 95118293082253) (lf 1548349) (lf 69825364451359) (lf 3539285)) (node (lf 10256777031044682629126) (lf 56630687948871) (lf 8120999977) (lf 10200834072)) (node (lf 88255274378863047984037892) (lf 6510223377) (lf 17249018073) (lf 15436374118)) (node (lf 12819243183) (lf 1117012018962530456) (lf 3383707) (lf 123159664394326)))) (node (node (node (node (lf 1597575) (lf 139653278580836) (lf 1597575) (lf 1597575)) (lf 1482931) (lf 68725718605909) (lf 3195173)) (node (lf 10403111059) (lf 139100905906333) (lf 193520556802128) (lf 3391845)) (node (lf 10404369013426366930962) (lf 1794253) (lf 15906480301) (lf 13087506460)) (node (lf 8486285992611741450374) (lf 51132995624981) (lf 139105067049149) (lf 15771959336))) (node (node (lf 1105927) (lf 846776247694688404) (lf 139103053766869) (lf 3375413)) (node (lf 29139004465157) (lf 175926021685296) (lf 15504023779) (lf 3449251)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 140203773452495) (lf 1597470)) (node (lf 1532079) (lf 990910679573102740) (lf 1153061709118423230) (lf 14227767363))) (node (node (lf 1677795335) (lf 4228358203) (lf 1826911) (lf 3408201)) (node (lf 117108525670533) (lf 6778691653) (lf 130857387704518) (lf 3539327)) (node (lf 417827) (lf 16040730831) (lf 1007667) (lf 1597475)) (node (lf 11611185293) (lf 999917328870719638) (lf 3195139) (lf 16913031292))) (node (node (lf 9961593105863934074886) (lf 68723570860061) (lf 69825364353055) (lf 3490135)) (node (lf 14429659287) (lf 127007486173319) (lf 909419) (lf 10201096216)) (node (lf 125905424130181) (lf 14027432081) (lf 8389615707) (lf 1925283)) (node (lf 1450033) (lf 6376104027) (lf 3178773) (lf 15772336214)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 12550824083) (lf 53332555767837) (lf 3424553)) (node (lf 1220629) (lf 1135011022027194524) (lf 123710025113761) (lf 3342701)) (node (lf 119859250946194) (lf 1925327) (lf 9298226494919463764140) (lf 125354795368476)) (node (lf 10920688686960707141640) (lf 1531270608053633044) (lf 1153060609606779068) (lf 12080144436))) (node (node (lf 1543626759) (lf 1368215) (lf 139103322218709) (lf 3522869)) (node (lf 83418980840616371454885892) (lf 21475328048) (lf 13134568224772871192612) (lf 3219847)) (node (lf 10551960982613777399830) (lf 13758931085) (lf 17248936173) (lf 15301640222)) (node (lf 1053944579064430754) (lf 1540282755446358038) (lf 17249067261) (lf 15033172035))) (node (node (lf 1677860873) (lf 12819341499) (lf 53332690001999) (lf 3244363)) (node (lf 1237015) (lf 125907840311429) (lf 1071983720075411622) (lf 98965710602256)) (node (lf 1466531) (lf 16040845519) (lf 2056403) (lf 14228414548)) (node (lf 1433647) (lf 136904298930391) (lf 3260675) (lf 123159530176596))) (node (node (lf 97317584773261) (lf 4094009373) (lf 140202833862871) (lf 3277149)) (node (lf 1253401) (lf 581701) (lf 1958123) (lf 125354526933016)) (node (lf 8412526040113757855906) (lf 6107603027) (lf 17114833147) (lf 16912769148)) (node (lf 3288670225) (lf 14967087323) (lf 3408153) (lf 125359358771296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686289) (lf 14698569883) (lf 3244315)) (node (lf 1204243) (lf 95509714816837451367415836) (lf 1144037465621479630) (lf 3408225)) (node (lf 153933305790472) (lf 565257) (lf 68726792429613) (lf 138548666662936)) (node (lf 11745435815) (lf 14698586323) (lf 16846119099) (lf 13087604776))) (node (node (node (lf 2483200005) (lf 16913358972) (lf 2483200005) (lf 2483200005)) (lf 1387141674136125460) (lf 68725718556701) (lf 3260715)) (node (lf 46732801122323) (lf 8523341871) (lf 8302034753247350751392) (lf 3482023)) (node (lf 88521223397525) (lf 6241787981) (lf 13503516619794991923246) (lf 138548935098396)) (node (lf 385059) (lf 121510599237829) (lf 1720444884832075838) (lf 125356405981236))) (node (node (lf 11208417415) (lf 1384601) (lf 139103053717709) (lf 3350935)) (node (lf 117110136283283) (lf 811075) (lf 125909249589412) (lf 3506557)) (node (lf 123705863938193) (lf 7449747535) (lf 140753462198480) (lf 16912449566)) (node (lf 7315267629) (lf 122610110881943) (lf 17249050873) (lf 15436636262))) (node (node (lf 92919001391241) (lf 12550824091) (lf 69825498701855) (lf 3391829)) (node (lf 47830433718279) (lf 5839118407) (lf 8121016361) (lf 139647641436176)) (node (lf 55528894308389) (lf 53331750412305) (lf 137454121795762) (lf 15301640227)) (node (lf 7449600047) (lf 136903762026649) (lf 3449251) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 15772450916) (lf 1597573) (lf 1597573)) (lf 3959857203) (lf 53332555817045) (lf 3490077)) (node (lf 10134659219) (lf 103915996946589) (lf 193520556818524) (lf 3539297)) (node (lf 7969714099905612644488) (lf 12175328519692063703106) (lf 15906676909) (lf 10940022812)) (node (lf 127004935774343) (lf 14698569875) (lf 1711436586065690684) (lf 125355600674856))) (node (node (node (lf 11074183301) (lf 139654620758136) (lf 11074183301) (lf 11074183301)) (lf 12685058213) (lf 123709890978005) (lf 3211569)) (node (lf 29138736029701) (lf 17114325179) (lf 9445746396616225063072) (lf 3375481)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 17114718415) (lf 11274616862)) (node (lf 1532077) (lf 990910679573217428) (lf 140203773386943) (lf 136351522422836))) (node (node (lf 1122313) (lf 16711590041) (lf 8265136760400524181660) (lf 3506497)) (node (lf 99516071190661) (lf 1859779) (lf 7449927751) (lf 3408255)) (node (lf 1335331) (lf 7449731087) (lf 140753461969072) (lf 12080021539)) (node (lf 12685025453) (lf 999917878962176150) (lf 1157564759124410592) (lf 16643981379))) (node (node (lf 112710479126669) (lf 4094124085) (lf 69825364418639) (lf 3359063)) (node (lf 10268893331) (lf 56630687883271) (lf 827433) (lf 10939990040)) (node (lf 99517413531813) (lf 15101206735) (lf 17181909208) (lf 876579)) (node (lf 11745419407) (lf 1117015867454570648) (lf 3211535) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 15435915366) (lf 1335443) (lf 1335443)) (lf 12148170899) (lf 68725718605853) (lf 3227941)) (node (lf 12013723795) (lf 851282596235411612) (lf 123710025212121) (lf 3178861)) (node (lf 102814874558611) (lf 1925325) (lf 139104127590605) (lf 116558702215196)) (node (lf 1384489) (lf 51132995510293) (lf 141304224653501) (lf 136350717116456))) (node (node (lf 1006706695) (lf 1466535) (lf 121510733455517) (lf 3391797)) (node (lf 46732801187861) (lf 175926021685296) (lf 8634112179769926238370) (lf 3506553)) (node (lf 52231030431767) (lf 14027432077) (lf 140203773452463) (lf 14227767326)) (node (lf 1925295) (lf 1761367) (lf 1153061708313116862) (lf 14228676692))) (node (node (lf 1140924421) (lf 4094124059) (lf 53332690034775) (lf 3457353)) (node (lf 117110136348821) (lf 5704818693) (lf 130857387704486) (lf 83572547584016)) (node (lf 811043) (lf 14966972615) (lf 679987) (lf 1335363)) (node (lf 15906218149) (lf 123709622509781) (lf 3219847) (lf 17046683715))) (node (node (lf 113261375774854) (lf 4094074925) (lf 123710025195735) (lf 3539287)) (node (lf 14429642899) (lf 127008023044231) (lf 876643) (lf 116558433779736)) (node (lf 125906229502117) (lf 15101206673) (lf 8389615675) (lf 16643981347)) (node (lf 3288719401) (lf 6241869907) (lf 3277077) (lf 136353804124246)))) (node (node (node (node (lf 872488965) (lf 139653412798566) (lf 872488965) (lf 872488965)) (lf 1482805) (lf 68725987057741) (lf 3522857)) (node (lf 15944596496403) (lf 1564735) (lf 123709890961617) (lf 3211631)) (node (lf 1286173) (lf 1794243) (lf 1957999) (lf 126454307012636)) (node (lf 97318121824421) (lf 1531274456545656852) (lf 1139548160517701820) (lf 13087703092))) (node (node (lf 4764917767) (lf 104465551376534) (lf 123709890928797) (lf 3277117)) (node (lf 86321931657363) (lf 1597507) (lf 125909316706469) (lf 3375485)) (node (lf 10551960982613777399822) (lf 8707854109071898083468) (lf 16040960209) (lf 15435874334)) (node (lf 1417261) (lf 1540278906820018198) (lf 141304359002337) (lf 15033983072))) (node (node (lf 2751602697) (lf 12685107355) (lf 69825498701911) (lf 3260747)) (node (lf 17044108140563) (lf 125908377182341) (lf 8121016421) (lf 116557896908816)) (node (lf 1859747) (lf 16040714383) (lf 2056371) (lf 14362001443)) (node (lf 4228259887) (lf 123709622509721) (lf 3293443) (lf 125358553464916))) (node (node (lf 6493974569610265067656) (lf 8389107757) (lf 140202833862863) (lf 3293533)) (node (lf 13745439023113) (lf 663623) (lf 1925347) (lf 126454038577176)) (node (lf 8412490009117514285188) (lf 5704933395) (lf 16980599003) (lf 17046683683)) (node (lf 11215841098488869093392) (lf 14832853203) (lf 3424537) (lf 126458870415456))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 11879653521) (lf 16846119067) (lf 3277083)) (node (lf 1543675923) (lf 103916399665309) (lf 1144036915530088654) (lf 3440993)) (node (lf 153933305774088) (lf 663561) (lf 13429720636300764741676) (lf 139648178307096)) (node (lf 127005338443943) (lf 14295916691) (lf 9372081034554964132026) (lf 116559507521576))) (node (node (node (lf 13221568645) (lf 17046683755) (lf 13221568645) (lf 13221568645)) (lf 1387137825643986964) (lf 68725718491165) (lf 3309867)) (node (lf 15944596496389) (lf 8523341855) (lf 9445746397716005191840) (lf 3359091)) (node (lf 103914654638235) (lf 7315529805) (lf 17114718439) (lf 139648446742556)) (node (lf 10994736881380318609442) (lf 121510599237781) (lf 1720444884831944766) (lf 126455917625396))) (node (node (lf 13355901063) (lf 2039977) (lf 121510330736797) (lf 3375425)) (node (lf 86321931657349) (lf 1614019) (lf 1062975421309026468) (lf 3539325)) (node (lf 123705863905425) (lf 5436465167) (lf 140753462198448) (lf 17046683678)) (node (lf 7315234853) (lf 119311441649815) (lf 141304224751841) (lf 876611))) (node (node (lf 15944059559941) (lf 16845856923) (lf 69825364451415) (lf 3424597)) (node (lf 47830836371475) (lf 6912925767) (lf 843817) (lf 85772107743256)) (node (lf 55528894341157) (lf 6510223437) (lf 2039929) (lf 15302156388)) (node (lf 7449468943) (lf 136904298930329) (lf 3514795) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 136354743648356) (lf 1204359) (lf 1204359)) (lf 3557187603) (lf 68725987057755) (lf 3359007)) (node (lf 10403094675) (lf 139100905971885) (lf 1585320401457348688) (lf 3309923)) (node (lf 32437673631771) (lf 1695949) (lf 16980484301) (lf 92369446043676)) (node (lf 15503581351) (lf 8043744303020015894674) (lf 1711436586065559612) (lf 126455112319016))) (node (node (node (lf 13221666949) (lf 139654889193596) (lf 13221666949) (lf 13221666949)) (lf 12148056213) (lf 139103322218715) (lf 3244337)) (node (lf 46730922074117) (lf 17114325167) (lf 6913040483) (lf 3408249)) (node (lf 8117414157133615939732) (lf 14027432133) (lf 17114718383) (lf 12080021534)) (node (lf 1925293) (lf 972894631594852500) (lf 1153061709118554334) (lf 138550545711156))) (node (node (lf 13745036271623) (lf 16711491737) (lf 9298167940976811278492) (lf 3522881)) (node (lf 117108257235077) (lf 1613893) (lf 127008828350631) (lf 3441023)) (node (lf 303139) (lf 14027448519) (lf 140753327751344) (lf 12080930868)) (node (lf 15906250925) (lf 972895731106496662) (lf 3162371) (lf 16644595832))) (node (node (lf 112711552966797) (lf 8389107771) (lf 52232641437727) (lf 3408215)) (node (lf 10268893319) (lf 127008023109831) (lf 991273) (lf 92369177608216)) (node (lf 125905692598437) (lf 14027448465) (lf 2056315) (lf 1925155)) (node (lf 16040452263) (lf 1117015867454554264) (lf 3408145) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 15772467302) (lf 1597587) (lf 1597587)) (lf 1532083) (lf 53332555767885) (lf 3326247)) (node (lf 14161240211) (lf 1135011022429913260) (lf 123710025212065) (lf 3244397)) (node (lf 120407060603027) (lf 1695939) (lf 139104127590573) (lf 117658213859356)) (node (lf 26940786647049) (lf 1531274456545771588) (lf 1153060609606910172) (lf 138549740404776))) (node (node (lf 1543577607) (lf 1564839) (lf 139103053766813) (lf 3424565)) (node (lf 46732801122309) (lf 21475344444) (lf 1876069) (lf 3539321)) (node (lf 52231030431759) (lf 14832738501) (lf 131407143362735) (lf 14362001438)) (node (lf 1532067) (lf 52232641372183) (lf 1148555359906676926) (lf 14362001475))) (node (node (lf 22541666164741) (lf 4228341811) (lf 69825498701915) (lf 3162443)) (node (lf 117110136283269) (lf 125908377247941) (lf 127008761233574) (lf 9663922192)) (node (lf 1351843) (lf 16040714439) (lf 1666398938913718322) (lf 1597603)) (node (lf 12684992653) (lf 136903762043093) (lf 3227907) (lf 17047249022))) (node (node (lf 10035389073414974177288) (lf 4094074909) (lf 140202833862875) (lf 3490139)) (node (lf 14429642887) (lf 963883583311200390) (lf 1007723) (lf 117657945423896)) (node (lf 125906229436549) (lf 1728595) (lf 8523833435) (lf 16644333688)) (node (lf 3288703017) (lf 6241869851) (lf 3277079) (lf 138552827412566)))) (node (node (node (node (lf 1409359877) (lf 16643981419) (lf 1409359877) (lf 1409359877)) (lf 33538661834773) (lf 53332555702301) (lf 3162411)) (node (lf 29138736029715) (lf 4228341791) (lf 123709890961569) (lf 3244399)) (node (lf 51129237069845) (lf 1053962173398220994) (lf 69826438291535) (lf 10469859356)) (node (lf 11879653543) (lf 121510599237843) (lf 1153060608667254972) (lf 116560312827956))) (node (node (lf 13355786375) (lf 1482921) (lf 139103322218701) (lf 3211583)) (node (lf 99516071190675) (lf 565315) (lf 130307497435301) (lf 3391869)) (node (lf 10551960982613777367054) (lf 1695823) (lf 16040960177) (lf 876574)) (node (lf 3288703013) (lf 1540282755446259734) (lf 17249067257) (lf 15301640259))) (node (node (lf 2751668233) (lf 16845873339) (lf 53332690001951) (lf 3293515)) (node (lf 47830433718291) (lf 954875284410613892) (lf 843877) (lf 123154966773776)) (node (lf 1351717) (lf 1712209) (lf 1859795) (lf 14362632278)) (node (lf 3288719375) (lf 136903762043033) (lf 3326211) (lf 126458065109076))) (node (node (lf 7674566190327676371080) (lf 8389107741) (lf 140202699612375) (lf 3342685)) (node (lf 1261021641035644936) (lf 5436399625) (lf 2056427) (lf 10201423896)) (node (lf 8412526037914533249156) (lf 6107619411) (lf 16980598971) (lf 17046986878)) (node (lf 11879702697) (lf 16846135515) (lf 3473689) (lf 15033262176))))) (node (node (node (node (node (lf 1204357) (lf 126459138850916) (lf 1204357) (lf 1204357)) (lf 797232803100295312) (lf 9224371956933029675162) (lf 3326235)) (node (lf 1812127763) (lf 139100906021045) (lf 1843297) (lf 3490145)) (node (lf 14563942553) (lf 1477224662940811272) (lf 16980484325) (lf 10469228572)) (node (lf 11342766215) (lf 14698602707) (lf 2072701) (lf 117659019165736))) (node (node (node (lf 11074117765) (lf 17047576702) (lf 11074117765) (lf 11074117765)) (lf 1387141674136010772) (lf 105180088500219139439820828) (lf 3326251)) (node (lf 29139004497941) (lf 69823216705567) (lf 9445746397716005126304) (lf 3391859)) (node (lf 103914654638229) (lf 5436448781) (lf 16040911055) (lf 286750)) (node (lf 1433773) (lf 119311307415701) (lf 1720444884026638398) (lf 12080472116))) (node (node (lf 13356032135) (lf 2039961) (lf 139103053717661) (lf 3408193)) (node (lf 99516339658901) (lf 1630403) (lf 129757741613220) (lf 3359103)) (node (lf 88521156264080) (lf 7449731143) (lf 130857723101360) (lf 11274616867)) (node (lf 7315365933) (lf 122609976533143) (lf 17249050849) (lf 1925187))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 52232909938719) (lf 3490133)) (node (lf 47830836371463) (lf 5839052807) (lf 991333) (lf 10200793112)) (node (lf 55528894275589) (lf 53331750395921) (lf 3080313) (lf 15435874339)) (node (lf 11879702695) (lf 1008925627905638552) (lf 3547567) (lf 139652204838996)))) (node (node (node (node (lf 1335431) (lf 138553766936676) (lf 1335431) (lf 1335431)) (lf 11289668610479358230546) (lf 53332555816989) (lf 3522847)) (node (lf 12013707411) (lf 139100905971869) (lf 193520556818512) (lf 3342691)) (node (lf 50029859676187) (lf 1679555) (lf 16980484269) (lf 98966515908636)) (node (lf 15503515783) (lf 1744981) (lf 1711436585126035516) (lf 11275165736))) (node (node (lf 13221798021) (lf 103915996881045) (lf 123709890977949) (lf 3227955)) (node (lf 46732801155093) (lf 139650796044462) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 16040714415) (lf 548894)) (node (lf 1433763) (lf 990909030104334484) (lf 1153061709118554302) (lf 139650057355316))) (node (node (lf 22541666164743) (lf 136351522816152) (lf 9298154428528259072156) (lf 3547567)) (node (lf 117110136316053) (lf 5704884293) (lf 131407143297191) (lf 3506559)) (node (lf 319523) (lf 14966989007) (lf 1007699) (lf 548899)) (node (lf 12684992677) (lf 999917878962077846) (lf 3187075) (lf 16912449603))) (node (node (lf 43432789811215) (lf 68723570860085) (lf 69825364418591) (lf 3424599)) (node (lf 118207768879239) (lf 118211393151111) (lf 893035) (lf 98966247473176)) (node (lf 125906229469349) (lf 15101206733) (lf 8523849851) (lf 1335403)) (node (lf 16040583343) (lf 1794139) (lf 3522833) (lf 14362173526)))) (node (node (node (node (lf 873787397950718084) (lf 136354877866086) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466515) (lf 68725987057749) (lf 3408169)) (node (lf 7748434236364146507923) (lf 1135011022429913244) (lf 123710025179345) (lf 3309933)) (node (lf 102265051635858) (lf 1794255) (lf 139104127393965) (lf 123155772080156)) (node (lf 3288670245) (lf 1531274456545771540) (lf 1153060609606910140) (lf 139649252048936))) (node (node (lf 4764803079) (lf 1564823) (lf 123709890928845) (lf 3506485)) (node (lf 83418980732527781374738436) (lf 21475344432) (lf 6778560549) (lf 3187075)) (node (lf 10551960965571011592206) (lf 15906480325) (lf 9372022478413690945710) (lf 15033171998)) (node (lf 1925307) (lf 1540282755446358086) (lf 141304359002361) (lf 14362894422))) (node (node (lf 1677795333) (lf 4228341787) (lf 53332690034719) (lf 3195211)) (node (lf 6641530511650192507012) (lf 117111747289221) (lf 130857387475110) (lf 92368640737296)) (node (lf 1368227) (lf 13893165199) (lf 2056419) (lf 14227767331)) (node (lf 15906349229) (lf 119311441764505) (lf 3252619) (lf 117661971955796))) (node (node (lf 10035389090457605750792) (lf 8389107765) (lf 123710025162959) (lf 3178845)) (node (lf 963853893275631750) (lf 1035941177349128326) (lf 1941739) (lf 123155503644696)) (node (lf 6641602578041397330052) (lf 5839167571) (lf 8523833403) (lf 16912449571)) (node (lf 3288702993) (lf 104576584825608357357961242) (lf 3375385) (lf 139652339056726)))) (node (node (node (node (lf 2483101701) (lf 16644923512) (lf 2483101701) (lf 2483101701)) (lf 29140480991253) (lf 68725987057693) (lf 3195179)) (node (lf 46730922074131) (lf 8523341883) (lf 123709622460577) (lf 3285391)) (node (lf 10478164998020038606868) (lf 1679437) (lf 69826438291503) (lf 15771861020)) (node (lf 792726454291169416) (lf 119311307530437) (lf 2089087) (lf 117659824472116))) (node (node (lf 11208351879) (lf 1482905) (lf 123709890863261) (lf 3277119)) (node (lf 117108257235091) (lf 581699) (lf 129757741859012) (lf 3416479)) (node (lf 88521223381137) (lf 5436465223) (lf 17248936145) (lf 1925150)) (node (lf 4094042157) (lf 119311441748167) (lf 141304358969569) (lf 15302418532))) (node (node (lf 84122371432583) (lf 12819325083) (lf 69825498701903) (lf 3342667)) (node (lf 17044108140551) (lf 1026932878448541828) (lf 6913040425) (lf 125353990062096)) (node (lf 29140078370853) (lf 6510223439) (lf 1859763) (lf 15033172003)) (node (lf 7449485359) (lf 136904298930389) (lf 3350935) (lf 14227955796))) (node (node (lf 7674638247921714299016) (lf 68723570810925) (lf 140202699579599) (lf 3318163)) (node (lf 153933305790484) (lf 581641) (lf 1941613) (lf 15771828248)) (node (lf 1368103) (lf 5839151123) (lf 17114816731) (lf 98967321215016)) (node (lf 11879702673) (lf 14967070931) (lf 3490073) (lf 15772418144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeda417c2e5076d 0x1c82418c2e908b2 0x9a413a859b088e 0x17ec35886849067) (w 0x169241bc48b106b 0xddc1dc48398ade 0x20f62a785a49077 0xef2348c6bf0d21)) (q (w 0x20fe2fb85e90cd6 0x210e22e88418206 0x88a422c45d0779 0x11fc1e44847815e) (w 0x212e364866a9093 0x1a0c426c6bf0d79 0x21462458589109f 0xa429c5010836))) (q (q (w 0x134a42ac04f00aa 0x15642d648578abe 0x141c01682de90b3 0x15ec2ca83a90756) (w 0x23408b485b8706 0x96c08c408d8246 0x17da091c12b0262 0x217e1dc885d9096)) (q (w 0x5a430c5530771 0xea41d5802d0182 0x21962bc859490c7 0x1b1a433c377072d) (w 0x21ae35d88698d92 0x15bc237858d0b4a 0x21be053822290db 0x2112438c55304ea)))) (q (q (q (w 0x16dc432484581c2 0x1eb428387a290e7 0x1f9428387da90eb 0x1b1c36486aa90ef) (w 0x33c1d548798ace 0x19ac364866090f7 0x18d4358860890fb 0x21fe35f86468c13)) (q (w 0x1e22440c6b90cad 0x1662441c78507c2 0x1b2434048858af2 0x123c444c6c7110f) (w 0x17a435285549117 0x92412587928d4b 0x223635886348497 0x1a0c447c6bf0cc5))) (q (q (w 0x224e28384be9123 0x22562f186af0acd 0x1a1a443c8870cd5 0x226632588978d12) (w 0x199244dc87f0c65 0x153c2d0489d8d62 0x1dfc12687aa913f 0x15e42cb424b8496)) (q (w 0x5bc40581b8849b 0x19120b5c15502d6 0x16ec44248a18d92 0x192444682269147) (w 0x168415448a58562 0x1dfa453c5510416 0x1672067c785019e 0x179430548a98a0e))))) (q (q (q (q (w 0x159c2f286b28c17 0x19fc32e48ab8d0e 0x22b60d2830b0c4a 0x22be27c852d0371) (w 0x189e0d285df0c4d 0x22c631986bf0d59 0xa3c2cc48b38ace 0x22de14d82b6916b)) (q (w 0xc7245cc4470755 0x1dfa45dc433088a 0x22fe11f88bd8486 0x5a460c6bf0c65) (w 0x1e3a3e6c7750f9a 0x14342ce48c38486 0x18da463c449118b 0x232e33388c98d12))) (q (q (w 0x1b1a155c2ab0371 0x233615b88a19142 0x1cda467c6890ccd 0x1ac435748d18282) (w 0x1ab246ac64911a7 0x159c1cc88d7911e 0x169246dc37711b3 0x15ec20348dd8aea)) (q (w 0x238621e84a091bf 0xe62471c4350639 0x18940d248e58aa6 0xfe419a831c8c4b) (w 0xe2c08a840691cf 0x1ca4398801691d3 0x23ae20f81208e63 0x88c446c88d0d81)))) (q (q (q (w 0x29c20f82810b1a 0x22ee45d886291db 0x1632477c6b10d81 0x7c415c48f1911a) (w 0x1b560fc86d491e7 0x239e1d688e70755 0x1c1247ac4c10fb5 0x90437748f78b7a)) (q (w 0x142437c48f9848e 0x7c41ae81630a8e 0x18d415c848d044e 0x17842f186470d06) (w 0x26418e86bd0d82 0x239c200856d0b1a 0xf2c2b1841f08a2 0x9dc11c82330dca))) (q (q (w 0x91c37f87031176 0x23ee47c81570702 0x1af247ec1890dd9 0x23fe15a887f90fe) (w 0x185e31986bf0c2d 0x882480c5830ac5 0x23c6140841f11e2 0x158a481c5530445)) (q (w 0x170c38149058466 0x17a4340848b083e 0x1c1422d83b70cd6 0x24141ba82350b6a) (w 0x15aa483c56b05c2 0x117437349098b86 0x18d41118553076e 0x1b042f485e30cd6)))))) (q (q (q (q (q (w 0xeac2c680990d76 0x2424381844d083e 0xd4c48385590ada 0xb1c1d982f5062e) (w 0x46c023848705c2 0x22c00b490784ea 0xea41d583cb005a 0x242e1c083fd0802)) (q (w 0xbb41c0831d120a 0x55c16389070dea 0x1bfc26684cf008e 0x170c47d49078dde) (w 0xbd447e830d0ad6 0x11c1638907061a 0x122a47dc4cd099e 0x16f438288fd88b6))) (q (q (w 0x163435e85e10d06 0x111c37a870304ee 0x22ec43182ed0812 0x55c16385590ada) (w 0x1bbc2b586ff008e 0x1a6a47dc8fb0dca 0x2206291830b1102 0x106c20689078546)) (q (w 0x1b342c688390b42 0x19bc2f485e30d76 0x116c2b783b70cd6 0xcf41a985b50e0a) (w 0xdd41c086f505ea 0x9dc11a82330ac6 0x1bf402382e1058e 0x243637787030de2)))) (q (q (q (w 0xb1c17a83811175 0x243245dc04702ae 0x133426784c90b86 0xae247dc8fb0ad6) (w 0x16f42b5490d84fa 0x19be358866e921f 0x86c47c49118d9a 0xa9415b48fb91f6)) (q (w 0x1b9a48ac6e71227 0x1b1c1db883d054a 0x245432285e90cd6 0x245622d854b03e2) (w 0x1c1448bc2350b65 0x15e42d64915922a 0x24562b489149233 0x175248dc05b0da5))) (q (q (w 0x247600186210d52 0x6e248fc4bf0df1 0x148a143c287051a 0x15bc41c85a10546) (w 0x178435e858c9243 0x2496427858c9247 0xd4c48a49278922 0xf5437a82f5069a)) (q (w 0x11c17082c711f6 0x116c1db48fb899e 0xb4427f891e922b 0x1aec1ca8589059a) (w 0xedc33585e90cc2 0x105c1bb845b0ade 0xb84379870311ee 0x23de47d84cd0b86))))) (q (q (q (q (w 0x6e248fc4630dcd 0x238a494c2890522 0x7ac03948e38892 0x7ae44485a480e7) (w 0x24ae1528463091e 0x25a2eec5df0bb9 0x247c49042138426 0xc2c32b85d30d36)) (q (w 0x1bf4264839506f2 0x16f438284170de2 0x9dc47c45d38d96 0x247e10a85628bbf) (w 0x24be1c3892d8b06 0x1424285831d0372 0xb3416886f9097e 0xd7c2e949318dfe))) (q (q (w 0x199435e85e106ca 0x177c2c686c10bc6 0x105c2de87050ade 0x178434189310922) (w 0xb1c2ef858d0d7a 0x1bd417684cd02ae 0x23dc47d86f3082e 0x1c0c2de87050ade)) (q (w 0x12fa2e9c18d0b86 0x19c22efc395059a 0x1a0424546718d12 0xeda498c41711ef) (w 0xddc49885e90cd6 0x19ac2f488f69263 0x1622499c3b711ef 0x15ec2b149358ade)))) (q (q (q (w 0x10640598396926f 0xc7428b81b89273 0x16742cc857b0afa 0x634471c8e31252) (w 0x15aa49dc6ff02ae 0x174c243893d87ce 0x1b9249fc8fb0766 0x9dc13a870311c6)) (q (w 0x213c24848e38dfe 0x15ec38184170b12 0xd7419884ff063a 0x15b437f854b0a8a) (w 0x1b9449d8702909f 0xb1c2488419082e 0x6e42be87029277 0x150c27f81cd0b16))) (q (q (w 0x1af4343893b06ba 0x191c32585e10bca 0x133c42781f10572 0x238c47d86f30dfe) (w 0x55c17688f9031a 0x8cc2b1856d058e 0x1bd42e9856b077e 0xad22e9c4cd127e)) (q (w 0x15aa343c48b1132 0x23fc2c646ff8782 0x88c44d82b4909f 0xd34288831c9137) (w 0x238e163854b0a8a 0x122a47dc5110a85 0x7342a14925924a 0xd4c48b41cd8a96))))))) (q (q (q (q (q (q (w 0x245e02382c705ea 0x245c11a86ff0b65 0x245e1ea856a8dff 0x146237fc4cf0dfd) (w 0x6e249dc543039a 0x21fc2c5493f8b02 0x250e13b82b91283 0x7c427f82410f3e)) (q (w 0xd342b7854b0a86 0x11c16387f705ea 0xd342a54945899e 0x252616382f5128f) (w 0x152a421c0e11085 0x174421494b91e6 0x253e3bf872d129b 0x25464a184ff0a85))) (q (q (w 0x253c4a881f10a95 0x15bc12082f5069a 0x251402382e1058e 0x210c3a24951899e) (w 0xb844a8879700ba 0x6744a44945928a 0x25162678047128a 0x152c1ae892b0e65)) (q (w 0x5740b188f492a3 0x191c2f086330442 0x9dc4a182b909fe 0x41404c812e92a7) (w 0x6e42fc806903ae 0x160c20283fd0bc2 0xcc42c5831d0d7a 0x152c2a286db09fe)))) (q (q (q (w 0x1c4c4a981f103f2 0x1b6e13b87e111da 0x414300c5e70c01 0x25462b7895091db) (w 0x1864082821f0331 0xae432485e30bf6 0x9dc36d895103e2 0x8cc12085630f3a)) (q (w 0x5fc0ab82c7031a 0x1742b784cd099e 0xefc3f381890f0a 0x15ac4a282ed122e) (w 0x1c3a10fc6ff0ba6 0x227436046db8152 0xb342c4839b113b 0x251626084c309fe))) (q (q (w 0x199c2c6854f072d 0x18dc2f185e50d82 0x175400145e58c6a 0x20424a8c5d70ccf) (w 0x15440ae8163128a 0x9dc2f28223044e 0x19941cb4945882e 0x88c36085530bc6)) (q (w 0x412332c5e50b1a 0x255e2f089558bf2 0x62426689450f2d 0x87c2e980af0dfe) (w 0xe5c43e8914928b 0x20dc082487d86ee 0x256613b8664906f 0x87c2e980af082e))))) (q (q (q (q (w 0x25a4a2c9450ade 0x13ac3d1495b880a 0x4124afc77f12bb 0x1744aa496180ba) (w 0x259612087a292c7 0x13ac4b3c2410efd 0x6ac2c2496592ca 0x158c3d481770622)) (q (w 0xbc119824105ba 0x162427f84c1097e 0x25a62c381570ade 0x25a44b5c2410f5d) (w 0x25a620b838f0d7a 0x122c4b6c4630e59 0x1a0c20b896b0482 0xf9c1df89690bc2))) (q (q (w 0x2594243838f0ad6 0x1bfc10f8189128a 0x24c210fc2c7099a 0xcb416e493188b6) (w 0x25162608547005e 0xc744b2c3871201 0x13dc28585090372 0x25164a284be92d3)) (q (w 0x55c0c6823312d2 0xbc0bb496f871e 0x130425f82410392 0x15060ab896f0a82) (w 0x257c4acc0af12b1 0x189c350496f882e 0xd7427f854692e3 0x1504120896e92e7)))) (q (q (q (w 0x15bc26684cf058e 0x62410f85d305da 0x25be19485888a83 0x1c324bac35d0a8d) (w 0x9842b1497780ba 0x186e2f3861a92f3 0x18e24bdc1850371 0x24740d245e78bce)) (q (w 0x17962f28222923b 0x9dc057897d8aa2 0x25fe3bf895992b2 0x8662c082190ac5) (w 0x1eba4c0c41712b1 0x150412089810b7a 0x174a2a0c21f0ba6 0x6924c1c41712b2))) (q (q (w 0x196418549858c42 0xa2c14281b8930f 0x262643f858e850b 0x1af41ca854f0b19) (w 0x1e5a4c5c5e10cc6 0x263e408898d89d6 0x26462de85c31059 0x79c0dc857d123d)) (q (w 0x264e0ab854b039a 0x13024cac04b0209 0x1afc2fc49978a0e 0x239411249998c66) (w 0x17844cdc6330cc6 0x267e231872a933b 0x152a4d0c0af0449 0x1a8c32949a38b86)))))) (q (q (q (q (q (w 0x1a8e05786da8ca7 0x1b5a033c0670261 0x124236dc05d00b2 0x13024d2c105106a) (w 0x72c2ce49a78a2a 0x145c4c9832f11c6 0x15ec2be831d0372 0x8cc2b184fd0a2f)) (q (w 0xf2c0ab82c70ad2 0x63417684cd099e 0x26ae1df89089353 0x24241e083c51351) (w 0x15442d249a99356 0x26b644785f89357 0x26c608289af8732 0xa4d9c4150729))) (q (q (w 0x13022e6c5cf0b9a 0x266c407815d12d2 0x173e05782c709d6 0xb444078969097d) (w 0x17e42f085cf059a 0x8cc3d680af020a 0x1740ab82c70482 0x266e275880e8b9f)) (q (w 0x6240c685cf0f29 0x15044d482ed099a 0x17dc08145418ba6 0x20b44c885b28b9f) (w 0xb841db891508a2 0x3843a149a9899e 0x17a42fb80ff136b 0xddc11a89a90cd6)))) (q (q (q (w 0x21741dd49a9815e 0x9044d487ac936f 0x26a62e985410fea 0x5740b184c3101d) (w 0x26ee20c848a9373 0x24fa4dec0d90779 0x16f44b5493f89fa 0xe5c4d680fe937f)) (q (w 0xb8449889be9383 0x5340a889a0937f 0x26fe4c089be9387 0x26fc4c182410f3d) (w 0x174c2a089a9043e 0x26a616683949307 0x17ea4dfc8450e89 0x271632486b18d62))) (q (q (w 0x260a4e3c2a50e59 0x15e42d749838b86 0x272e1bb89149393 0x24f24dfc9bf0fed) (w 0x121c1c785411306 0x24f616382f48a83 0x78c291829f12e1 0x25224b8c5a10b4a)) (q (w 0x133c02389498766 0x273602b81049307 0x210c4e7c4eb0e71 0x29c45249d180ba) (w 0x150c28389d093a7 0x17a432282b893a3 0x24542cc866b04d2 0x264c1ba8559073a))))) (q (q (q (q (w 0xc641a689d10f2e 0xb8416383e705ea 0x8d44e483b3090e 0x174c26681f1008e) (w 0x260e4c184cf0ad6 0x11c4c1819d1291 0x145c2b1419d899e 0x1f841f382ed077e)) (q (w 0x13342678487058e 0x274a1dfc1570466 0x58c39a8715054a 0x16643f582691252) (w 0x150c2ac839d0a0e 0xd344a381f11326 0x24f43f8879f0fee 0x27241df83d50f0e))) (q (q (w 0x6740c48241046a 0x133c0238157031a 0x15ac2a085d3099a 0xe761668306833b) (w 0x130a0cec5c30339 0x271408143bf85b6 0x23d228bc05d0572 0x9dc2c548f582ba)) (q (w 0x25260558104928f 0x178c00188550bf6 0x123c2eb86850baa 0x25c40d283430c42) (w 0xa7c151895303ea 0x1d5c26488390b42 0x1f9c2b787df0f62 0x7c44b945d58b7a)))) (q (q (q (w 0x1aec15c848f0b16 0x17522ebc6450d02 0xef42a9837f01c6 0x17a433586c7076e) (w 0x9dc2b7845b0bae 0x6243c285bd0fce 0x174c26684cf05c2 0x1f9410f82410f3a)) (q (w 0x1f6a2eac19d0a82 0x1886163894509d6 0x13ac3ed823312d1 0x662342c18d02ae) (w 0x178c30c84eb11ea 0x18840f882b90c92 0xb1c02e82770d0a 0x174c26684cf02fe))) (q (q (w 0x6743f282410f3a 0x15042ea87d705da 0x17540c487848bab 0x11c49e45418a82) (w 0x88c2a8858c8bab 0x178431986bd0c33 0x17541ea88ba8c43 0x17fc46482228d0b)) (q (w 0x11743a1485581fe 0x2326443848e9177 0x210c3a148f5877a 0x174c170894580ba) (w 0x6743fa81890f2a 0x26e416a880e92a7 0x1784319822709d6 0x41448585f9063a)))))))) (q (q (q (q (q (q (q (w 0x8cc13a80a70ac6 0xe04342805d0e46 0x1e544a982ed07aa 0x11c0ab82c71046) (w 0x6242a0819d099a 0x13ac38c49538ba6 0xea438682d512d3 0xc744928409083e)) (q (w 0x13f42b6890b0d0a 0x8cc1e5856308a2 0xbb41ea83810472 0x13340238157058e) (w 0x254c13b81890a82 0x17442187069217 0xb1c43187150e1a 0x218e023815705c2))) (q (q (w 0x89c09981950e55 0x3fc08282b50572 0x178c2fc86470c6a 0x249435e86c10bc2) (w 0x218c13b84090b1a 0x18d60f88546832b 0x15b42ac85690329 0x15040c489531216)) (q (w 0x4bc38341958ba6 0x192431a82b890c7 0x4b22f1c5fb0bc6 0x81c4bb812f00f2) (w 0x16140d5826504ba 0x178c08185bd0a8e 0x16342c5840909fe 0x1e606c856d09fa)))) (q (q (q (w 0x26fa2f1c05d0e55 0x178e2f182a50b7a 0x151c2c281ab0a31 0xad228cc4fd0b7a) (w 0x17e432381030bc6 0x1af42f485e10cd6 0xb8406c80790d76 0x25c00b407984ee)) (q (w 0x14642c282db04ca 0x156c2ac84fd0b7a 0x191c15c81f10a33 0x10242c686bd0bc2) (w 0x1e42b483ab075a 0xc5c1a681950132 0x15642b685d5061a 0x133c0238157058e))) (q (q (w 0x6340c48541033a 0x242c4a982770ba6 0xa94231883880f3 0xdd448241958e6a) (w 0x1b1c4df8195122a 0x65626682e10cd6 0x1d143cb894d0fed 0x151c27f858b0ade)) (q (w 0x191435d82b903e2 0x133c17081950bd2 0x6561a682770312 0x5740b184c31021) (w 0x15442b782210f2e 0x7c42a384ff0b16 0x18c432286bb0572 0x19ac4df45d584ee))))) (q (q (q (q (w 0x25822f0c5d50d92 0x2641d745e3814e 0xdd420485e98446 0x116c48a848b0aa6) (w 0x18e435e86bf0d06 0x6522fdc6c50c9e 0x174c17685e300f2 0x162c35e86bf0bf2)) (q (w 0xd340f8854709fe 0x254c2b78277099e 0x13fc2c585fb0f0e 0x9dc15c81f10a8e) (w 0x15bc2ea86c90cd6 0x15041a682ed0bc2 0xb8426684cf0ba6 0x140c4b8419592a6))) (q (q (w 0x1d1c3c3878b08b6 0x17a22f1c4ef0ade 0x1faa2f4c55306ea 0x17a448a85fb89d6) (w 0x13fc20484bf0bc6 0x18cc35e858b0b1a 0x15bc0ca86470d7e 0x1b2433586c70bc2)) (q (w 0x133417084c90baa 0xd3419e8541099e 0x254c13b85d305da 0x116c3cb41958b7a) (w 0x1fc36f45d58f0e 0x5c16d80250052 0x8841048563070a 0x36404c81970a32)))) (q (q (q (w 0x1742758103020a 0x193c31c85d503f2 0x151c27f858f0d8a 0xae424581f10b7a) (w 0x55c32385f90d06 0x133c2668047058e 0xc5c1868541033a 0x174c1768357069a)) (q (w 0x65e0ca895304ee 0x263a28cc4eb1021 0x8840ae85bd0982 0x163c2a8856f09fe) (w 0x1afc31986bd0b1a 0x254c13b84cd032e 0xe1410b8562832f 0x37407186668bc3))) (q (q (w 0x116c32c88410d52 0x1ef440487eb0616 0x17427588110ec6 0x1a6c36389208bc7) (w 0x195c2eb86b90d92 0x1e5c2ea830b0ade 0x642f187810f1e 0x16f42f0801705b6)) (q (w 0x107c20d840d00f2 0x254c13b8195032e 0xb1c17084c902ae 0x150426784cd008e) (w 0x1e62e982ed067a 0xb8403c894f0f3d 0x62417682410ba6 0x9144a2879480f3)))))) (q (q (q (q (q (w 0xbb403c821f0fea 0x1e60ce85d305c2 0x122c04c88ed0d15 0xf2c02e845111ce) (w 0xe0412282390efe 0x11c16382f507aa 0x1a14387841f0f52 0xbd448587ad0f52)) (q (w 0x9040ce85d3058e 0x1e6023854100f2 0x65636186370c31 0x1e20cbc99b0f29) (w 0x2cc2f24079848e 0x23dc1de419d8502 0xa942d2421f88ba 0x174e1c083ca8a83))) (q (q (w 0x98e13282630ac5 0xa62132c25b0529 0x1e1214ac2970356 0xa663ed829789d6) (w 0x15aa2ebc3e30ad5 0xf642b545e387ba 0x17a64ab86628bcb 0x66230cc2cd1361)) (q (w 0x130c0ae82270c2e 0x141c41682770c32 0x2bc2a5854303e2 0x20443cb805d0fce) (w 0x1f9c1bb834d09d6 0xf641ef87f705ea 0x1e5c12087af0ad6 0x1bfc38288050312)))) (q (q (q (w 0x11c163817f048e 0x5fe03c84cf099a 0xbd626183370981 0x5fc03c85c91009) (w 0xeb20bfc17f0b7a 0x108c0ce44cd8702 0x15062378540833b 0x108c433889d0b19)) (q (w 0x151230bc2810166 0xef230cc54b0662 0xe5a319c2e508de 0x43c45646358846) (w 0x6ac157410d821a 0x135231cc1a7021f 0x1407b46598962 0x11dc1e440f7800e))) (q (q (w 0x3cc1c483cc8cc7 0x19ae07987cc8ccf 0x1a1628e851f1159 0x12a235ec4b109a5) (w 0x1d0a363c36b08ee 0x1bfe3fa882d08de 0x1634357c8ef0d5d 0x23be42586aa91cf)) (q (w 0x134247bc3d30ba5 0x141c2cb49058a36 0x24862ab85ae9217 0xf3a2eec5dd0005) (w 0xa94436494588f2 0xaae15682aa90db 0x158a4a6c8a10b4d 0x108c436494f84ba))))) (q (q (q (q (w 0x193c326495384fa 0x150448883b88c9b 0x25ce2b7895788de 0xeaa4c1c56f0b19) (w 0xb8448249938872 0x26c625884d0920b 0x1502307c64f0c1d 0x235415b49b98ade)) (q (w 0x274615289bf8ace 0x16cc2d8852d127d 0x275632682b693a7 0x23364dc82a51199) (w 0x275e2ca85570989 0x5ee01381d102f5 0x5ea01fc03f00e5 0x13f42c2407382aa))) (q (q (w 0x14de27c853682f7 0x12ca17bc2c705ed 0xb241c644b38596 0xb7616282dc871b) (w 0x64216fc2c505bd 0x5540bb419182ae 0x5f60aa817c82ef 0x14120bcc15502f1)) (q (w 0x53c0c0450589de 0x6060a8820e829f 0x12ba107c4f10a45 0x5340b444af89e6) (w 0x148e070863282d3 0x216a2c2c1ad11c5 0x13c434246338636 0x176e2ed80028d0b)))) (q (q (q (w 0xa2e8c5d10005 0x18740d240038bb2 0x187630f81a48bb3 0x6020d2c6230349) (w 0x195418541818c5e 0x188e32b830a8c3f 0xc2a317c65b0615 0x197c18546558cba)) (q (w 0xfde33a83f68617 0x12ba32bc68f095d 0x1a9c2aa44af8d1a 0x1836364860c8aab) (w 0x17fa2aac6bf0aa9 0x1a241fb45ff8d12 0x17be32785ee87ef 0x187a2ecc6b70bb1))) (q (q (w 0x1ae4308461f8d6e 0x174635c85d08c23 0x188a30ec6b90c39 0x1aa430946238d72) (w 0x60635481808c27 0x692001c69f0005 0x1a7c31741a58d3e 0x193e33f867a8c5f)) (q (w 0x19522edc67f0bb5 0x190c32046558cfe 0x181e32186068c83 0x5a30ac6430c29) (w 0xb2400b4315862a 0xb1616280168593 0x5a321c751002d 0xaec00b465b8f92))))))) (q (q (q (q (q (q (w 0xb1e16380168577 0x5a165c2cb002d 0xc6c00b430f861e 0x19763c180168637) (w 0x5a32fc7bf002d 0x1f4400b46758f66 0x19fe3ea80168cf7 0x5a344c7b7002d)) (q (w 0x1eec00b468d8f86 0x1a7e3cd80168d1f 0xc7200bc711002d 0x1d5418e4015802a) (w 0x2e005831c8d4f 0x1a9a008c0110639 0x56c259431d8ee2 0x190e0a586428967))) (q (q (w 0xaea32dc76f0cb5 0x56c16542bb8ea6 0x195e0a986568597 0x1972257c153095d) (w 0x1d9432f465d8e92 0x19d63ac86748cbf 0x19fa33dc7790cf5 0x1d74344467f8efa)) (q (w 0x1a363b4868c8d13 0x1a7a347c7610d1d 0x1c2c00b469f8e9a 0x18ce1888632802f) (w 0x1a9e106820b1239 0x2c00880150f99 0x3ac16246a9903e 0x3ac3e646b781da)))) (q (q (q (w 0x62426a46b981da 0x15f410082928d7f 0x141c2ce85950a9a 0x14241b785428d93) (w 0x1c460eb85988e17 0x1d462b388d50569 0x33432e4755854a 0x9d43aa4771817e)) (q (w 0x1e6e17287a48f07 0x25423d9c5250a89 0xee41de837f05ce 0x11b423386548f6f) (w 0x1eee273881088db 0x1f6a3dfc4e70e71 0x9f438747c389ce 0xdac25047c984ee))) (q (q (w 0x1e8a3eac47b0fa3 0x139c407485b89ce 0x235646a856691c7 0x149448ec18909a5) (w 0x16724edc4b113b3 0x2a41cd49dd888e 0x26b64d6839a93bf 0x106405489e1820a)) (q (w 0x223c472822293c7 0x25f433248e59182 0x25f62bc85b08ccb 0x41246ec45511b9) (w 0x115c24549e5814a 0x3a400185f493cf 0x2374444848a81d3 0x122a2fac40b08aa))))) (q (q (q (q (w 0x27ae20589e988aa 0x3fa4f6c40b13cd 0xe5a4f7c09f01b6 0x1a044478869107a) (w 0x1aa24f8c48b0d06 0x25f41ac89f388fa 0x15f42cc49f59392 0x27e6152874093ef)) (q (w 0xa0e14181a50c75 0x27a22f9c0030be5 0x34c1d5463b881e 0x193448949e9888e) (w 0x27ee231848f0d16 0x19fa4fec09b0bb5 0x27fe413800b0022 0x40a153c2a70b49))) (q (q (w 0x40a500c04f01be 0x162c4104a0380ba 0xeaa502c4ef09ea 0x13d42c44a078132) (w 0x282e2b9858c9413 0x3d4335427184e2 0x76c0ef85a28cd7 0x76c0ef85a6941b)) (q (w 0x28461088230941f 0x18a2509c20f0b41 0x16e448c4a158bb2 0x28662dc897c942f) (w 0x60612a81811309 0x95607a80f30cf5 0x1552504c4ef1411 0x6fc2c744ad895a)))) (q (q (q (w 0x282e1368a0a9437 0x41205cc5f30171 0x1ad22f9c055015a 0x25443164a1d8c02) (w 0x287e292854a8c5b 0x10a2510c1110275 0x254433c809f0136 0x166204dc9870c5e)) (q (w 0x1682511c2310ab6 0x1692512c4f509e2 0xeba513c29f0aee 0xd0c2d04a298702) (w 0x28b622f848f1457 0x2e2517c29f0569 0xbc16240b9810a 0x9b414e82b49463))) (q (q (w 0x7760ee8a209467 0x2c00a80110cbd 0x286e0e18a1a9443 0x16d2190c3210729) (w 0x34c1d74a358a4a 0x5545184a378702 0x28e634e820e9463 0x168a51dc2a1056d)) (q (w 0x14ac48c4a3d8aee 0xa34287824c947f 0x290e2dc88849483 0x291632a86970a09) (w 0x40a523c6a1041d 0x292e2458a49906a 0x28ba526c52509a5 0x7d43124a2f84da)))))) (q (q (q (q (q (w 0x6342694a4f83e6 0x16e45204a518a52 0x2c00886889483 0x28ba3f8c7f1002a) (w 0x21a42d24a538c9a 0x18fc1544a558c8a 0x295e2ab85b48c7f 0x13b452cc4eb1019)) (q (w 0x297633583ca94b7 0xf4252fc64d0569 0x295415a4a618702 0x299651388ac94c7) (w 0xad21bcc3790729 0x169a533c6b10c92 0x253415b4a6990d2 0x112421a86a8929b))) (q (q (w 0x29b62be859a94d7 0xb7a537c51b0b41 0x29c61d583ad066a 0x245a47fc8ff1305) (w 0x14a426b4a738b86 0x27bc2f9895094eb 0x90452d4a019402 0x29de2b7892494b7)) (q (w 0x445184a7988c6 0x29f600582de94f7 0x29f253fc5bd122d 0x2a061d583ad066a) (w 0x213a541c55709a5 0xad2427c41f04fa 0x115432a49419282 0x544ff4a8588be)))) (q (q (q (w 0x29a434049ff904e 0xe041ea83aa94d3 0x226644c848a950f 0x16d2544c5b70499) (w 0x1ac407e4a8b86aa 0x2a3620b848a81fb 0x122a1b3c3670921 0x20d42474a8f883e)) (q (w 0x35400b4835820a 0x262415c40d581a6 0x21fe43f82b89313 0x12ca06ac0c301a9) (w 0x22441cb44b389f6 0x2a461c482c89123 0x222624588890b41 0x24ea549c56f0b41))) (q (q (w 0x1ac098493b8a56 0x14342218864952b 0x118c152894c952f 0x2a66455848a929b) (w 0xb7a54dc8ab0921 0x28540fd4a9d866e 0x2a7e025819e942b 0xf22550c461091d)) (q (w 0x1ab42b34aa388fa 0x134a553c88f154b 0x5fe2cf84d102fe 0x1141a983c71279) (w 0x2aae1b4848e9553 0xec2556c5c70b29 0x141c2ca4aaf8872 0x2ace01e82f69563))))) (q (q (q (q (w 0xee255ac5090a99 0x221c1dc4ab78a9e 0x3c41e548878916 0x15bc49186ca9573) (w 0x2af62a789249577 0xbda55fc45d110d 0x2b0e1e58ac186a6 0x1e32562c389079a)) (q (w 0x153c4434ac789c2 0x5cc2604ac9924a 0x1e42694acb8a16 0x1174247407989a2) (w 0x2b3e25884c0959b 0x12fa568c84b0771 0xe041e64ad38962 0x2b5e0c7865895ab))) (q (q (w 0x24ac340854f15a1 0xb444ef4ad1891e 0x7ae0f5848a93bf 0x177256cc4b100f1) (w 0xc2c3db80dd01c6 0x10e42ce4adb930e 0x2b7e07a8ad495bb 0x1034229837d110d)) (q (w 0x9ec50d82b895c3 0x15bc43c85a29437 0x23be477856695c7 0xaf416080af11b1) (w 0x2b96258856291b3 0x278a573c4eb0f79 0xb41d54ae980ba 0x17242524aeb8752)))) (q (q (q (w 0x2bbe447839495db 0xe6a578c0a701fd 0x26ea1cdc0a90832 0xf8443d4af388b6) (w 0x2bd627387bc90f7 0x171c57bc373094d 0x2bee27087c095f3 0x16b257ec8ef0775)) (q (w 0x9dc15a4aff8a4a 0x2c0e27687809603 0x2c16295847b0b65 0xaee00a800b0575) (w 0x2bbe2b38aef0d59 0x5da583c0b30445 0x12f41d74b0983a6 0x2c2e223859a897b))) (q (q (w 0xf32586c85d01fd 0xf2a587c3cb06a6 0x2c341dd4b1187aa 0x88c304811e961b) (w 0x2c4e2db897c8c13 0x2c561d583350759 0x15aa58bc90f0fa5 0x1141e545bf8b7e)) (q (w 0xbbc1e74b198792 0xe041ea8b1885df 0x2c7646382dc9637 0xf6458fc5c90ad5) (w 0x2c8e16e84c29643 0xe62021c0430799 0x2c9615e82c1015e 0x1302593c52515b1))))))))) (q (q (q (q (q (q (q (q (w 0x15b42aa4b298456 0x141c28682de9657 0x2cbe02c8102965b 0x2c62598c0c91171) (w 0x4942cc4b338ab2 0xbcc0c58658966b 0x2ce63598566966f 0xeaa59dc4790941)) (q (w 0x4415d4b3d870a 0x235646a82b88577 0x152215dc7c70575 0x3bc1774b3f83d2) (w 0x2d0625884c285df 0x101a46fc47311bd 0x16ca5a1c4750afe 0x16525a2c34f06a2))) (q (q (w 0xcb419883a90ab2 0x2d262e484a0968f 0x15aa5a5c3871631 0x9dc2c74b4d8b8a) (w 0x2d4613b8220969f 0x202445c88b0b4d 0x2852035c37100d6 0x131a3e2c7c50e9e)) (q (w 0x14bc2a24a1582ba 0x2d56295854a96a7 0xf225abc45d0915 0xe1c1e54b5985ee) (w 0x2d761218b0296b7 0x2c262618b09097d 0x2d743e54b5f8aba 0x9d415a4b5d848e)))) (q (q (q (w 0x2d8e2e388a896c3 0x15e428385b90b29 0x2d9e21c83a896cb 0x2da621c85bb10c9) (w 0xeda5b5c3110905 0x2db616082bf08ba 0x5da51fc47b147d 0x38457e4b6f83a2)) (q (w 0xb0415f87b50e5e 0x17825b8cb5d0de2 0x28c40dc82bb0b06 0x130425f816d05aa) (w 0xaea5b9c7c70ea6 0x142c28481b9125a 0xbb4179852916e6 0x1d4c258865909a6))) (q (q (w 0x2bd40c483810f8e 0x2dc457d84ed0f02 0x1e6411e8b028577 0x1bc415d87b111b2) (w 0xdac49d42bb96ba 0x19d23a9c5c1061a 0x1f84008800b002a 0xf2c1798a908f8f)) (q (w 0x7f42a247e1879e 0x24b62ce89290a52 0xc2a49dc37715f9 0x135a548c32b07e2) (w 0xf7c2b54af58a4a 0x105c2b7885095f7 0x2dc601781769607 0x13045b9c4bf039e))))) (q (q (q (q (w 0x22a42ca855716eb 0x1afa5bbc5c30a0e 0x15bc44446bf8962 0x24a45364b79882e) (w 0x2d42ee4a6d8372 0x105c4c54b7b8146 0x10b41c388de9317 0x2df615589c891bf)) (q (w 0x16540eb82590371 0x1a9c1114b7f8b32 0x2a8e1c38aa28d4f 0xf3a5c0c27f0b19) (w 0x163a5c1c0f107b6 0x230413f8221038a 0x5445a84b85909a 0x1a6c1074b51829a))) (q (q (w 0x169c46e8623105e 0xd941af82a5107a 0x225c2dc8acd0ef6 0x1aac359884b10d2) (w 0x1dac3a781a30ace 0x21e441e41a388ba 0x11bc15288ef0772 0x21e607087268c47)) (q (w 0x23be20f827d1249 0x3fa5c3c2d10731 0xb944214a6794ce 0x13943b34b8980ba) (w 0x2e36231848a9717 0x4125c7c4630e4d 0x2ce250ec567143a 0x2e4607f8b398bfe)))) (q (q (q (w 0x20f2311c0e10c45 0x63435e4b9390d2 0x2e5627687468d7b 0x2e5e1208773047a) (w 0x2b3a44fc89f0771 0x2e6e0b78b998a0e 0x2c00880150c85 0x2e565ca8772973b)) (q (w 0x27225cfc173134d 0xd742474ba18a4a 0x2e962b387729747 0x16825d3c33705b9) (w 0x219a5d4c56f08b6 0x61453a4bab882e 0x2ebe1aa893c975b 0x23045a84bb189a6))) (q (q (w 0x1d2a5d9cb970e96 0x1d8a5dacb9716a2 0x1d9c2928ad909d6 0x16f457d875f09ca) (w 0x11ac5158306976f 0x2b4c30f82cd05c6 0x1d8c28287670d26 0x68402e84eb09ca)) (q (w 0xcac27f876b0e9e 0x260c352858b07e6 0x5445db877b0ade 0x9dc365865102a6) (w 0x2d442f386c50c62 0x2ecc35685670ee6 0x1d1c3ab8b970e96 0x1ab42b38773048a)))))) (q (q (q (q (q (w 0x91c5d241a19766 0x2ecc35681a10dd2 0xc1e5d98aa48343 0x1dca0bfc52502fd) (w 0x91c3b943f3860e 0x12c40bf4307860e 0x1d1c27287670ca3 0x18c45da474f848a)) (q (w 0x15bc3a7877a8ed7 0x54c0a8876b0d4a 0x2e1a3a7c1a106ee 0x2bc4e18637119e) (w 0x1d3c3b18b970e96 0x68418386e906ee 0x1dae45989c28e9f 0x1ba43a78a2b8ee6))) (q (q (w 0x2e5c3a581a1060e 0x2e5c3b5874a8343 0x1d3e20489a8860f 0x26a62b388b10449) (w 0x2e525d9c4ed0ee5 0xc1c3748b958486 0x5444d443078ee6 0x26a65cb874b029a)) (q (w 0x17fc057887901fd 0x2e5c3a589c30c6e 0xc1e18382470dd2 0x1d2c4e182470dd1) (w 0x11042cc4879972e 0x16642238708976f 0x2b4a5dcc26904ea 0x2ddc2838bbb8746)))) (q (q (q (w 0x13ac27287630ece 0x15ac1228747172e 0x6843bb83070eae 0x2ef60d087770b86) (w 0x1d2a5dfc4470b31 0x8825dccb971772 0x2ef45d248b39166 0x13fc25c87629783)) (q (w 0xebc2ce88a9059a 0x2ee43848559088e 0x1d2c0a9814d04ea 0xc1c3ab8269172e) (w 0x89404c81a10eee 0x1ab42f386910442 0x5340a88bc10d6a 0x12aa183cb970e96))) (q (q (w 0xa9415a4bb9869e 0x6842e387769783 0x68c3934bc3860e 0x1dcc1838bc30ebe) (w 0x6860d08777177a 0x24520d1c3230851 0xc1e516833f0a9e 0xf7437480af12c1)) (q (w 0x2e5c3a581a10eb6 0x1d1c31b85ff0ad6 0x178c3744727848a 0x6843ad87271386) (w 0x1632393cb970e96 0x9dc20b856f0d8a 0x1ddc3af877b0bce 0x170c2e485bd10f2))))) (q (q (q (q (w 0x1c9e5cb874b0e4e 0x190c56f82f31715 0x10245438aeb0182 0x23c436287091306) (w 0x9dc5a8856f0bce 0x16f43bb875f0ef6 0x5340a885c30b92 0x1c9c3ab83d50702)) (q (w 0x2e5c3a581a10eb6 0x1d6c3938757122e 0x9143a346438342 0x2ed43bb46438c86) (w 0x21e63b68b9c8e4f 0x1ab4478c6431749 0x190c5d94b519182 0x2e563218b949717))) (q (q (w 0x1d5a5cec02f05b9 0x190c3b984470ed6 0x21e23b5cb970e96 0x15142a6852f065a) (w 0x12fc017817703fa 0x15ec14889290982 0x141c55888a90aae 0x52e5cb876d0296)) (q (w 0x5340a882691165 0x2e5c3a586430ee6 0x1ba43b5814a8edb 0xb3425c414b972a) (w 0x1d5c3488381075e 0x159c04c80af0d5a 0x1d6c0a9814d1352 0x1d2c32187730342)))) (q (q (q (w 0x1db42ce84ff172e 0x1ba43b5814b0ec6 0x143c2ce414b972a 0x14341b7854c8973) (w 0x1c2405389a88d23 0x1dcc5ca86e90296 0x52e5cb874b0c86 0x1db60a283730951)) (q (w 0x2e561c083d31325 0xfca0a5c14b0eed 0x1dda0a5c14b0c86 0xfce0a58bb50b72) (w 0xb5443c82ed0d7d 0x141c2cd8a290af6 0x172c0d0875b0ed6 0x139c3b3876307e6))) (q (q (w 0x264110826909c2 0x1d6c4e1875707a6 0x89405387090342 0x1d1c47886b50bce) (w 0x190c3b9814b09da 0x2e5c3a5814d02a2 0x1dae28d89748ecf 0x10241c88b2b0b35)) (q (w 0x122a0a9c15302a2 0x1acc44b875f171e 0x179c110826902a6 0x141c0a8814d0d6a) (w 0x159c35684e70ec6 0x1dec5cb874b1352 0x1dcc0a583db0b72 0x1ba41eb87570c86))))))) (q (q (q (q (q (q (w 0x5360d0875b0ece 0x52c321859f0b95 0x1dec5a883f28297 0x1ba41ed814d0296) (w 0x52e0d0875b0ece 0x2e5c3a586431455 0x1d5c12186e9029b 0x5460d0875b0702)) (q (w 0x179c38488b90e4d 0x26a435a8099014e 0x1dcc0a8814b0ace 0x1d5c5cb874b0c86) (w 0x90c374414b829a 0x2e2c3a3414b8296 0x2d74378414b8296 0x54616184ae829b))) (q (q (w 0x2c420a9c2c30cad 0x2c940a641a18702 0xfce2dc8ba08723 0x532257c5c10fa9) (w 0xcbc5a345cb91b2 0x195e2778a908c87 0x2b12319c4310c65 0xc643a946e9801a)) (q (w 0x1bc622d8ad08633 0x1c2627184e9100d 0x1c9e20584150615 0x2960a580a513f9) (w 0x167451185590979 0x34c14784470b32 0x1d1e00a8a7a897b 0x15641d7802f1539)))) (q (q (q (w 0xa3c45a8a230b3a 0x2b1a3a5c44701a6 0x17448d475389da 0x1d6e2dd89188eaf) (w 0x89a3afc5c115ed 0x102413483971196 0x16723b1c5950b2e 0xcd45ce4337866e)) (q (w 0xeea3b9c4c10ecf 0x1dde172837f01ba 0x1dee07f885d1075 0x154c2c6889d0c69) (w 0x1f1431646358aa2 0x2882316c14b03f6 0xa342ce47c59016 0x10f43e2428d8a1e))) (q (q (w 0x2dfc4e947d5885a 0x11d448c852d03ae 0x228c2ca850d0f8a 0x1d944058a3f0faa) (w 0x3741dc47d58af2 0x2276274879690f3 0xf4245ac2e50775 0x25bc1ca48cb870e)) (q (w 0x2366426888f0842 0x1fda478c2df075d 0x1d1248dc46308ba 0x246e48d873508b6) (w 0x24624b7cbb90949 0xf4c5b349758b6e 0x239e47385669353 0x16824e1c27b0b19))))) (q (q (q (q (w 0x227a4fec57508ca 0xee2510c0e108de 0x211a511c0e108ce 0x15741d74a2b8416) (w 0x2a46070810294f7 0x2b1624783230915 0x4324b8c14b12e1 0x52c342410d8296)) (q (w 0x17360a585cc8d0b 0x1742001c14b0005 0x52c2ee45d18296 0x25460a589508bbb) (w 0x18922edc14b0bb5 0x52c31346258296 0x26160a589848c4f 0x18722ecc14b0bb1))) (q (q (w 0x52c0d2461d8296 0x1ede0a587b6834b 0x2992074c14b01d1 0x52c4564a658296) (w 0x6060a58180915b 0xa0a527c14b149d 0x52c50042838296 0x26e0a5809a9403)) (q (w 0x2b6a05cc14b0171 0x52c3534ad18296 0x52e0a58b7a8d4f 0x2b6e0f8835d0a99) (w 0x1fca57bc35f1159 0x1bd2588c70107ae 0x2c4658883d507c6 0x2c963eb83dd0de5)))) (q (q (q (w 0xa9423189ab1135 0x2d1e12187029657 0x68c317c62f0cf1 0x4ec01c85dc8cf3) (w 0x2c408e80a10272 0x4e401c813a96a3 0x28c0a581110073 0x181c33b8b510346)) (q (w 0x2b141a1830b0c3e 0x1834278848b091e 0x68e32588970c8a 0x192446985670f96) (w 0x237441c85a7056a 0xa9423185a50aee 0x254434e46079656 0x24541a382e7041e))) (q (q (w 0x2c44592469d905e 0x10245434b258aca 0xe4424587b50f62 0x212c447889716da) (w 0x1914323864b0346 0x2cac04c8607056a 0x20e446e85a50aee 0x68e23182a50b4e)) (q (w 0x1b42303c4b11239 0xa940d18a5f94be 0x2cae08c812e8347 0x2d46003802b004e) (w 0x2d760e981c90a8d 0x2544312860303b9 0x4434741dd8bb6 0x180e3ff80150016)))))) (q (q (q (q (q (w 0xf2a5b6c5dd0615 0xcda5bdc38901e6 0x15ec2254337866a 0x1c4a225c5970b3a) (w 0x6725c5c0af014e 0x25ea30bc6170aa2 0x2e3e26b897b82ae 0x109a2e9c0f10ba5)) (q (w 0x1dea30fc61f0cee 0x6c4149467781c2 0xbcc26a4b97834e 0x114c4c34ba18316) (w 0xaac2da4ba588b2 0x2c1e13a8b068b6b 0xee25d9c2cf16d9 0x2ee62378bb581c2))) (q (q (w 0xc4c25f8b9d0981 0x24f2189c4fb09ee 0x2bc0804bbd807a 0x2c6c1c08b589787) (w 0x2f1e17084d6978b 0x2f2611d82e11379 0x1c7e4118b0b0e3d 0x13025e5c02d05b9)) (q (w 0x2dc425f4bcd82ba 0xdcc2a14b718982 0x13e403c87ff0b92 0x1e425e7c4fb09ee) (w 0x81c5e7881f09da 0x129a0d6c1b3035a 0x5ac2604bcf8876 0x13dc0db81b31016)))) (q (q (q (w 0x13e448e416b89f6 0xf6449e41b389f6 0x13ee1c089a8836f 0x247621c838115d5) (w 0x1c7a0d6c1b30359 0x13f4134827504ee 0x1d3c2cd44fd89ee 0x23cc27e83128e3f)) (q (w 0xc4e2b386b50c9a 0x205418984db1015 0x136c0b54313835a 0x6b440a83130f52) (w 0xa4016812282d7 0x5ac122881e8627 0x13f6057867682d7 0x1d3e13582730c4d))) (q (q (w 0x20523ffc5c90ffd 0x5ac3c881ad09ca 0x6b60b0822082d7 0x8ea405c2af0475) (w 0x22da479c29b01b2 0x2acc08548b783e2 0x11c02149a9879a 0x2ace02382f68087)) (q (w 0x8825e8c27711a9 0x68c39f4bd382ba 0x13e40b585448e7f 0x15bc2c5416b89ee) (w 0x13e62e1816a89ef 0x1cfa5eac5bd02d5 0x212c45a473f84ee 0x90439f87a897af))))) (q (q (q (q (w 0x2f5427c88271046 0x89a0b5c16b0ffe 0x2bc47244f982ba 0x1ea644c82b88e7f) (w 0xbda3ffc1630441 0x82c11040418082 0x2bc16888e49047 0xb442088378904f)) (q (w 0xdf423283b686f3 0x1764349489985ca 0x2f5652782b88d27 0x1e440b584ed103d) (w 0x1442e8862a8f23 0x28f25ecc1fb00ae 0x38c2ee4a3d853e 0x11449e4bdb81ba))) (q (q (w 0x2f7e16688da97bb 0x18925f0c4150921 0x2a145f1c2a3053e 0x23661bb88d897cb) (w 0xd9a1a1c3431159 0x154c49c43678836 0x179c4478be7960e 0x6cc270881497d3)) (q (w 0x5ae3c8816b103e 0x2a4a0d9c5bb12f9 0x1e4623583b7068e 0x13e071804f0205) (w 0x1caa40ac0e10e55 0x140c2c5481f8c46 0x29d60c68a7497d7 0x2fb62cd856d0b41)))) (q (q (q (w 0x40a190c3210921 0x251a5f7c5dd006e 0x1cb25f8c4ef09ea 0x5941134bf3815e) (w 0x9ec5f5416584e6 0xb4c1718b6c97d7 0x2fde2ee872697eb 0x1c0a5fcc18f09a9)) (q (w 0x13cc3524bfb847e 0x9cc11346a589ea 0x15dc1534bfd82be 0x2ffe2ba830a854f) (w 0x9462bb82510b49 0x5422bbc5251361 0x10444c341518caa 0x141c2634c018842))) (q (q (w 0x208e13788229807 0x301614e82a11309 0x22a413484f913ad 0xb9c5fa44f98a0e) (w 0x9c5b74bf5859e 0x301e10685dc96df 0x1cb2604c4b11499 0x155c25f4c0b88de)) (q (w 0x1e9443a8ad2981b 0x5ac0dc48758f46 0x24a60b589288373 0xaaa142c16b0509) (w 0x5ac14342ab82d6 0x2e0b5800a850f 0x52008c16b0021 0x5ac540401582d6)))))))) (q (q (q (q (q (q (q (w 0x29f60b58a7c9503 0x2df25bfc16b16fd 0x5ac4964b7d82d6 0x29b60b58a6c925b) (w 0x16d23a3c16b0e8d 0x5ac5c745b582d6 0x5ae0b5897a971f 0x1d943be8c090ed1)) (q (w 0x2c34f497b82ae 0x54008868c981f 0x446074c118016 0x142c2604c0f802a) (w 0x131a60ac16d1827 0x30660b68c178a16 0x306e00580150cb9 0x8825f9cbf30dcd))) (q (q (w 0x9cc3124c1d8aa2 0x9f43864c1f84d6 0x1bdc05787a09843 0x309660e858c9847) (w 0xeea613c52d050d 0x2cc3774c2985ce 0x1be2351c6a30dca 0x30b63d18c2b815e)) (q (w 0x22b2468c8d10e0d 0x5bc5a04c2f84e6 0x16ec49488849863 0x1360268102910b) (w 0x3fa619c2ad16fd 0x8040dc4c3581c2 0x3845784c3783fa 0x30a60738c2895e3)))) (q (q (q (w 0x25f44e483590901 0x235e46b89388903 0x2c00a8011002d 0x30ee0e7859c9873) (w 0x30f63a180e10e05 0xae261fc5c115fd 0x8042a24c41837a 0x4460d4c438a4a)) (q (w 0x2f6c19f830a9837 0x2b424789eb158a 0x2eca622c2bf08b6 0x26e43954bb385a6) (w 0x27c05685dc988f 0x3126311872c813f 0x171c625c36b094d 0x283650682b2989b))) (q (q (w 0x28c05a89511801 0x3032627c399072a 0x1352628cab10a0e 0x11743a04bb19762) (w 0x20ec62283b698a7 0x31161bb8671112e 0x224262ac0e112e5 0x22461bb8af30832)) (q (w 0x22b2579c5c5176d 0x5b44d34bb78376 0x316629484d298af 0x205a62dc42f0d51) (w 0x171c5584c5d89ba 0x318628a81b898bf 0x1302631c33505b9 0xb45d34c65974e))))) (q (q (q (q (w 0x20e2016c4c30982 0x3843a04ba78546 0x31a6298875a98cf 0x1aa262dc43f18b5) (w 0x2832635c47508f6 0x26e43734a0d8546 0x31be17083b698db 0x88a638c51b09ad)) (q (w 0x6245d84c7390c2 0x2246059889098eb 0x313a349c6930a09 0x19bc1db82e317ea) (w 0x1b2c3668411111e 0x11bc43680e501ce 0xb72627c9731372 0x25446024c7786de))) (q (q (w 0x31ee1b784aa98f3 0x2db263ec4750d51 0x31c2174c2eb05d2 0x79453242eb85c2) (w 0x1b3c09e85a7068a 0xc8c33986710c1e 0xddc3788abf1076 0xd1615285f508b6)) (q (w 0x1aa2378c0af0ef5 0xd123bdc42d087a 0x4ea1a2c1a304e6 0x44608886450c1a) (w 0x265a442c4411109 0x19da5b6cc5f0aae 0xdbc3a3467788de 0x1b24628857b06d6)))) (q (q (q (w 0x1bc2364cc5f16da 0x1662378c0e108ba 0x5544cb4c719252 0x29be537807898ff) (w 0x32061a9834d094d 0x15e42d7835912f9 0x321613482269907 0x1e25d9c2bd1765)) (q (w 0x179c1134c878a36 0x322e2bd85989913 0x1fe2646c3f90d51 0x1d92647c78909d2) (w 0x56c3a484e9132e 0x22744084c9182aa 0x324e29984d2913b 0x1dfa64ac4e90df1))) (q (q (w 0x32663d18c9789d2 0x22a4225832f0a99 0x155c2ef444b8a0e 0x141c454890b0812) (w 0x26664cc82268bbf 0x310a27cc40909f1 0x5ac6494c438a1e 0x14342a64c938372)) (q (w 0x327633b87409937 0x327e292852713fd 0x1674650c50f0371 0x16642ab857d14a2) (w 0x143c0e585449947 0x329e0d18740994b 0x19dc39c4ca984d2 0x244c0f281109957)))))) (q (q (q (q (q (w 0x293c3128605129a 0x17d407385db0006 0x68c1a2827304d6 0x2d4448845b054a) (w 0x1512001c7410146 0x79662c811183ce 0x1be21a2c50d13fd 0x2df2302cc2d1956)) (q (w 0x30b649482910a5a 0x1cea088c1ed0221 0x22844d541ed8346 0x14ac64685b09957) (w 0x143c2868b7d0556 0x15e43ba824d0b32 0x7242a64c8d8b72 0x12c43b98ad2995b))) (q (q (w 0x32be0e784c08ee7 0x32b65b88cad0981 0x7265b881c90981 0x30b4658cca71055) (w 0x15ec21a859a9967 0x15ac12383e6996b 0x32e664f8078996f 0x204265dc5c3196d)) (q (w 0xe3c65d84eb0faa 0x6e23eac5c30766 0x155c2be8cbb94a2 0x13ac1238604997b) (w 0xcdc5ce46058faa 0x242c2ab84bf0982 0x1f23eac5070b86 0xa4012800b06b6)))) (q (q (q (w 0x81c0ae84c705ba 0x150c2a687630396 0x126c24e86a3172e 0x91c21e842d0882) (w 0x141c1bb83b3196e 0x1f542c885c30ad6 0x1e9203ecb77071e 0x1dcc03e8cbf89ca)) (q (w 0xe3c302850716ee 0x330661a872a8c0b 0xe643348cc38c02 0x1bb41bb82d1015e) (w 0x1e2a662c77f048e 0x18143bf8cc500fa 0xbc58e844a80fb 0x12fc26081c9039e))) (q (q (w 0x112e28384b116e2 0x20ac001c00310f9 0x2074454824d0812 0x13ac40685070f96) (w 0x181640b82e51002 0x223c49c8cb30e41 0xddc629882f0cda 0x9a440b88010eea)) (q (w 0x13ac406844b0c0a 0x1f43d58793071e 0xb9c1718bf68897 0xe5448a80b50146) (w 0x1b34447866f0732 0x151c28d8bed0d96 0xbc16e832d0892 0x13040e48291059a))))) (q (q (q (q (w 0xe3c2588b71097e 0x181622d850706ee 0x1f2c40e84090005 0x15b42a087408007) (w 0xb9428380030b36 0x205c41786710d9e 0x203444887210c0a 0x1f2c3d5879309d6)) (q (w 0x16e4415845b103a 0xddc03e88010896 0x112c2dc882b1952 0xe03e87ab1002) (w 0x19a42f38bcd044d 0x1c840598275072e 0x22a42ab84090882 0x203428383771216))) (q (q (w 0x2dc2225c5c709d6 0x11041488ab10aae 0x171c275880d0a0e 0x1eac3c980030896) (w 0x139440b460580fa 0x1d8c0ae8acf10fb 0x203428383770b22 0x164622585c709d6)) (q (w 0x155c2be8caf0525 0x203428385911562 0x2cc22585c709d6 0xc30287ab0e42) (w 0x24a2001c07d0f26 0x29ba03ecb7d0a66 0x135a225c5570ada 0x14cc5be4591846a)))) (q (q (q (w 0x1d8e148807c8c0b 0x3182448c45d0e55 0x11242ca4a6f8afa 0x19545f14b1d8a26) (w 0x229e4538220979b 0x12aa5fbc05d1069 0x1672630c3e50282 0x29be494859914de)) (q (w 0x269a654c2590525 0x29ba4d3c5151876 0x14cc35e4c3b8882 0x32be0af82208a67) (w 0x226a033c0c500cd 0x320c63e4cab9956 0x2e5c2898b7f0b62 0x15e43ba88a30b2a))) (q (q (w 0x100c1c64c7d8b76 0x247c1338095812a 0x11f44654403842a 0x174e1eb85d29197) (w 0x28fa48ec3d31239 0x171c3484a3f8b76 0x31fe0ad8c7e8d23 0x2f12511c37d1445)) (q (w 0x161c43a4bc587aa 0x30b62dc8c2c90eb 0x2fd231ac4230c69 0xafc1744bf5857e) (w 0x25c6512897085d3 0x2afa25ec4bd0e95 0x13ac37c474b81c2 0x32ce1208002957f))))))) (q (q (q (q (q (q (w 0x3282662c4e50df5 0x24a42cc859d0afa 0x331e1228cb29943 0x1532664c0590209) (w 0x32744154ccb83fa 0x8ea64eccc70e02 0x221463e455b8ab6 0x205c37885331002)) (q (w 0x10245c388b5101a 0x17dc4e0888f1096 0x38461a882b0bf2 0x1dd41bb87410cee) (w 0x90c66387ab0e02 0x30342cd45338006 0x14ca33bc409059a 0x1e4a378cc9d047e))) (q (q (w 0x14a414349c192c2 0xb741b783370a86 0x12c456784bf02ea 0x2df25c3c5070b8e) (w 0x16e43ba8c8d184e 0x14cc3788a419482 0x32ac15a4533998e 0x241648285a68de3)) (q (w 0x201a5bec4e51035 0x13743c54c0d89d6 0xa0a63ec78d184f 0xad40f981f504a2) (w 0x293c0cc4251856e 0x1b3c4fc82508333 0x2bc0548c450c96 0x207429985870e02)))) (q (q (q (w 0xa054c45b0f26 0x200441580a9047e 0x290400140a99966 0x42a054ccb30152) (w 0x7a42a5406180c2 0x15ac249849716fe 0x171457f83f30a4a 0x13ac3c942518af2)) (q (w 0x124e6598283901a 0x21f24abc0e112ad 0x1dd4054838f170e 0xc65984930f26) (w 0x2bc38082430007 0xa054ccc70a66 0x331c05487ab047a 0x1e2c26d878c8007))) (q (q (w 0x19dc1cb40a98e12 0x1ab4447837711b6 0x1c7a249c0030ace 0x2e7c25f822b197a) (w 0x14ce28384b1159e 0x14ca33bcc950dd9 0x1d4c3a4878b154e 0x93c1bb84e709da)) (q (w 0x1e2a299c0030aca 0xc384c4ed09ce 0x143c65285968e3f 0x16e41f985250556) (w 0x13b43cb4a418af2 0x25c25c3c003154f 0x116c48a8bed068e 0x25c62cd856d06ee))))) (q (q (q (q (w 0x2cc38b88d10261 0x15b42a089710f42 0x177c20485c70b36 0x223c4258869072a) (w 0x236c35686ab0132 0x73c0e88b870ace 0x8fc5208b710376 0x13242998c9106ee)) (q (w 0x12c425f82cd159e 0x14ce001871f0a0e 0x141c2cd840915dd 0x1c7e19682dc8bbf) (w 0x14ce00185330ea5 0x235e1bb88d70acd 0x25c62288c6f09a1 0x1e22088c11118b1))) (q (q (w 0x2dcc5674aef89da 0x141c3a98b738962 0x11bc48283b6970f 0x310c1554905854a) (w 0x2bfa621c5b907e6 0x15e42dc852512e2 0x1aac42583770f76 0xe524b8c0030ace)) (q (w 0x2eb45bf840905f2 0x2bfc22883b705c2 0x56c3dd85b907e6 0x14cc1bb89710aae) (w 0x1aac42586ad111e 0x27621cac0030ace 0xa4b8cc4302b6 0x138440349d989ce)))) (q (q (q (w 0xe5400189d9175b 0x8ec14d85a6872b 0x135426b855f0a36 0x24541dc82e101b2) (w 0x310e22d884b10d2 0x1ce431182430df1 0xc1ca853313b2 0x235c4948724872b)) (q (w 0x294465e88050bbe 0x315c63f837713b6 0x12c425f82cd0a66 0x1eca2efc0030a0e) (w 0x2b3c2dc8c090336 0x177c3d7419b8a0e 0x66e29983950336 0x62462189050e6d))) (q (q (w 0x159c35588691096 0x12c4299819b06ee 0x24b20cdc003072a 0x171c63f85070882) (w 0x1b2421e82dc8bbf 0x5c40cd85c70bbe 0xe3c2588acf097e 0x66e1ca85070a66)) (q (w 0x1ece46d83030209 0x1fea46bc4e11035 0x574601492d89c2 0x9a4166822713b3) (w 0x141c1bb84930732 0x1ab444786b50bce 0x1bea249c0030ace 0x124c05784e10486)))))) (q (q (q (q (q (w 0x66c1ca85330006 0x124e27087a4872b 0xe001819b072a 0x14ca0cdc4e70ff1) (w 0x6e2001c003047a 0x197a1cac28713ee 0x139c5d649f789ce 0x56c526877c975b)) (q (w 0x139c37c4a4d82ae 0x311627387649807 0x4400a800b0595 0x32362ab859898df) (w 0x325665184470e65 0x327664a85c30e81 0xb8464e8a751251 0xc1dc891501c2))) (q (q (w 0x23cc07f4a7588b6 0x9d46534c9d856a 0x32ae4fc86f0994b 0x32ce61a80e110bd) (w 0x32dc3f14cc78e82 0xc144648914996f 0x123a464c45b05fe 0x212c345891505f6)) (q (w 0x232408285f70c02 0x212c4de48c988b6 0xa6c318823b05c2 0x1bc4111855f09ae) (w 0x9a45288529031a 0x26f62238ca31942 0x179c082887112ed 0x28b448349778c02)))) (q (q (q (w 0x2894483c83d0b42 0x333634586d1158a 0xb041be89bd12ee 0x257c46485530a9e) (w 0x3332464c45b0992 0x32da4bbc2c10a9e 0x263c24383b31192 0xa0a464c0031482)) (q (w 0x2bea141c8c90b86 0x13ac3fc48c98b8e 0x321265bc789137b 0x17e465181631182) (w 0x270421c8793101a 0x1e824e0ccb715f6 0xa644e087ab15f6 0x171c40049c18006))) (q (q (w 0xa0e14189c10b86 0xa0c3a484eb0ec9 0x270655f86ec8507 0xa9439542838506) (w 0x20fe41f80fe990b 0x59411381670d4d 0x32de07183b882cb 0x20343ed88c90ff1)) (q (w 0x1e144648788999b 0x2eec1f34ccf8f26 0x2eee484850716ee 0x169c562835f1799) (w 0x21a422d89fd17ee 0x414300868b0bee 0x2bec3b94bcd80ba 0x170c2838b771776))))) (q (q (q (q (w 0x2eee14183b30ee7 0x116c5e6876b17ed 0x141c52081c91056 0x1dd43e5881d0962) (w 0x4142fc88c117fa 0x2dcc5b1476b80ba 0x200421c8bcd8a0e 0x2eec00187e30ed6)) (q (w 0x110c60d476b8506 0x1dcc3c94bbb8862 0x1dae14183b30ed6 0xecc3b587730f55) (w 0x1dcc380476b8506 0xa0e1d982830ed6 0xec23b5c5290a95 0xc3994cd18056))) (q (q (w 0x33560708b9099a7 0x1c444324cd78e5a 0xdf448a47118af2 0xd7c17e8ad110cb) (w 0x33546694cd980ae 0x3356104823a99a7 0x93a5dfcbbf0dc9 0x2012141c2830aca)) (q (w 0x1b9a66dc5c70b72 0x11bc55b4cdd8a82 0x9143a04ab78a82 0xdf44bb4cdf81c2) (w 0x25de415845b0772 0x25da0d2c1a50c7d 0x17dc300884b12e2 0x13241228c6701fe)))) (q (q (q (w 0x110c354463f8506 0x154c66349778862 0x7a40dc4cc78446 0x18fc122880099c3) (w 0x2dfc1f9463f8506 0x17e44608cc699c7 0x2f044154cc781fe 0x328c4b8826919cb)) (q (w 0x15044154ce78eea 0x10e42cc88a30ada 0x331a674c0030fc6 0xa6c2bc85b108a2) (w 0x9a45e08a671056 0x17fc434864b19d2 0x337c3a08c350bee 0x1bc2663c2450f56))) (q (q (w 0x2e4c2fb4cdf854a 0xa942378c351966 0x331c2dd882b0e82 0x18fe141863f048a) (w 0x88c51682a3185d 0x154c2a7837d107a 0x116c6218a27158a 0x1aac43486b50bce)) (q (w 0x289e2b386b3112e 0x111c21884431871 0x1c5c47e87248887 0x31d25c9c409088e) (w 0x2e4c6518c8d001e 0x159c13a86b3112e 0x2a625c9c9710766 0x1ebc651845b0812)))))))))) (q (q (q (q (w 0x327254cc74d0f42 0x179c617c2230412 0x2e4c35a864d0c02 0x25c40c48a990ace) (w 0x7c454f4a9999a6 0x89c0ae82b9020a 0x193430085e7153f 0x335c0c485670d6a)) (q (w 0x289a54cca9904d2 0x116c5128c430582 0x1d142b386ab10d2 0x1ad43008c350312) (w 0x180461a87370ace 0x30ba513c5670d6a 0x16e45134b9384ea 0x153c1be8906944f))) (q (q (w 0x159c35588691886 0x1ebc22d88ab158a 0x289c3d387990f42 0x241e0c484c90b72) (w 0x289e2588171077d 0xa0c31f89071531 0x135c42b8bc8920f 0x20f42d0829b0a36)) (q (w 0x212c22d8c430a9e 0x11043894a9990d2 0x7bc1574bc98872 0x32342be855b09a6) (w 0x171c5e481890b32 0x3fc06c8a9f04d2 0x19343008b930006 0x6242b386b50bce)))) (q (q (q (w 0x1ca40eb807c953f 0x15e42dd85950e0e 0x2e4c5e48a9f1146 0x193430085e7186a) (w 0x62400185670d6a 0xdcc3b5407d99ae 0x1ca62e38ca1040a 0x16ec44287110c09)) (q (w 0x1f431f48858872 0x88a03ec9070506 0xcb416f463f841a 0x1b262ef86c8920f) (w 0x2db417381650df1 0xa8c2a9815d0776 0x212c15a8223044e 0x1ad4355864d0bce))) (w 0x10e437e814d0ace 0x328c13480030de6 0x1bcc21c86eb0b8e 0x59603e86ef0006))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(22,1031448573710205077),(28,10551960982613777399815),(31,13825794191),(32,126457663250575),(33,972895731106242695),(38,1261021641035620359),(39,1261055727171215367),(48,65287897906426778783719557),(51,66497856775238581711151237),(53,7563957791726800871560),(57,125355601207437),(60,1121527164602957921),(62,76473081297118850762088468),(70,102265387180181),(74,117661972979867),(77,168797668150216573936684183442075429158916),(79,15089819494548301324294),(82,14942159953224739758086),(84,126459139391609),(92,207993875794555024665588318212),(103,6198795141428650868776),(106,959366236432547868),(116,25994340227052891329839108),(123,117657945956485),(126,1896029188494884872),(134,2150128559605231334346751075393563),(135,139650795946157),(136,1153051262482923695),(145,66498963579883003948712076),(165,15089819494550180372486),(166,548888),(167,1324114368627269638),(168,262474119626695511910847709250),(169,224307217989731),(178,42041521160443832965136834200552521748),(180,10773348923201055662084),(181,1040433780048076967),(187,810742502202318980),(188,1026919682631073957),(189,1144052860663316666),(190,1026919682362613892),(191,140204444541154),(192,32038858743756181790359570),(200,1035923583082487942),(202,15790975927630359339028),(203,138553767297148),(204,1000345016164209719624771862536),(205,125359358943328),(206,562996686222671901),(208,1121518367436087446),(209,572010483016966175),(210,38085074311363110877102110),(214,11363464594523139940357),(217,1148557008301703358),(219,9187491977934352736390),(220,102266259734690),(228,8707894651362471190696),(230,140753461969069),(238,214020291254243630300654520572190951052600703864324100),(242,9445804952208480682159),(245,4686022487209388245054),(246,8486074287140672864309),(263,1648378493358686254),(265,7748447747163028619411),(268,1148542163887808659),(271,3579082729298824781846),(293,84120693014568),(294,1153061709319864508),(296,9408979025202297708706),(298,1135025313731870844),(305,124258908332187),(306,1135011022027194523),(312,1711436584052023325),(321,76473081297127651217694740),(322,851279847053607069),(323,1139514621721690274),(326,1153060607593193645),(330,138551150149788),(331,116559507660884),(332,125358554021972),(339,1720444882952609823),(341,140200551743650),(349,991299),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(366,116561924366468),(367,125358017388676),(372,262474421489161483201370275844),(373,127004733988935),(375,8191327264457945718919),(378,125909249663140),(379,126457663250566),(387,945892588104301574292467490895),(389,15053020595190753755202),(391,923326993851793540),(393,66498963746517840032841861),(394,932334193106534532),(396,1148556458747240655),(397,986377388634980484),(398,119860593524899),(400,106398016348957236963983437),(411,1153060606586691772),(417,2251609936497483573855380341899308),(418,9372085530456936267902),(435,1585335794821341201),(444,1531292599561445461),(454,981902380739747986),(456,186922681524277),(458,77380587498728999716487330),(461,12544222866020157857817),(462,1477288985042141192),(479,1031448573777313925),(505,140204712976574),(507,129661795582611912733114394),(513,75566202618122521378521275),(545,1139532216055480348),(549,115461677160245397711233118),(566,122407650373614628820762655),(576,77380661434347724711051454),(585,126455917781044),(598,15385134053259932745778),(599,1148541614803321039),(601,15436906723),(604,1153060607593250989),(606,1153060607123431581),(614,972895731307806868),(635,1711437685778645052),(636,762648444787333518975123759124),(637,1139534415213011140),(638,3468379745757778141209),(642,1639370194458083372),(651,270242368672964630),(652,139653278580777),(657,12618144960200696913945),(665,139099495915605),(667,1144045712428351662),(672,1720444884831887391),(682,1878068121400131634),(685,138001461330070),(699,140203236565190),(706,9445804942310728138925),(712,130857387475135),(730,9408965508355497230498),(735,140204444491992),(741,66526158282805),(742,1751936540138848260),(743,226501073223688),(744,1769950938648330244),(745,122060220833945),(746,9371909852130196578344),(747,140754200207513),(748,1751958533056086060),(749,1823994134176776196),(750,1842008532686258180),(751,9335092958720137961629),(752,137454121820307),(753,140754200223897),(754,140754200305879),(755,3547445),(756,187468410421256),(759,3547409),(761,1261054627659587589),(762,572010485097603134),(765,125358687567913),(767,3514649),(768,3547417),(769,1008926177124515936),(770,77380661434351570115723426),(771,130857387729065),(772,27807507699143586152136724),(773,3514653),(774,3383583),(775,3547423),(776,3219749),(777,3252517),(778,3350823),(779,562997787881807901),(780,140753461944496),(781,3547433),(782,1769972931565568044),(783,2150173130585465956269840052797468),(784,15385147558008749203476),(785,572023678968258585),(786,1819512527466643500),(787,1842030525603495980),(790,1176501089039917271056484411686916),(791,12876304794493026664514),(793,1153060607526371541),(794,4612068857384486019092),(796,17047216301),(797,1585336894333083677),(799,1387141674135879699),(800,3350847),(801,9445872495206566863053),(806,3547457),(807,3318109),(808,140204444541157),(809,3481929),(810,14942340130748496445506),(811,15053034108739421585474),(812,127008962560166),(813,80273342496875),(814,756685010740740136),(815,1026900988382969956),(817,8302007728900404797638),(818,4612100396326377136148),(819,118761685827731),(821,1117010915222388856),(823,3449175),(824,3514711),(826,954843394345042004),(827,1026913084218744856),(828,20605184100368234344513846969725632540),(829,1134987379439861884),(831,1143994578694602878),(834,314470321470415540720478142508),(835,436900847075967036),(836,963850593599782998),(838,1035908187637710950),(839,1008886589873487968),(840,139103322087600),(841,32947139744644019507281964),(846,465527381693864558343302455479283669417988),(847,810728206269186100),(849,810733705034899477),(850,227056332455986),(851,51177427936563469212387987540404125700),(852,1117012568181407864),(855,3121529),(856,3449113),(859,887298197302730884),(860,1116976830361927800),(862,130857387729071),(863,127008962560169),(867,9445746394417134690464),(868,633901773195632536121956008105),(874,79168125870110),(877,92368640614409),(884,1035946675980648595),(888,4685896367176086364180),(895,1144052858179518559),(900,15302197369),(901,1153052361860325581),(904,1153061709319733421),(911,116562259910788),(915,123314344747336099095494722),(916,626467483646510881940721344657),(920,80273342496798),(927,15384967400829514850329),(931,981897982156251301),(933,3579082729299630088217),(935,1842030525804879918),(936,8120680508),(937,15436415097),(938,69827109027871),(939,83572547723273),(941,1148557009174143198),(943,9408852909568585629841),(945,77380661434351571055165597),(947,121510263562405),(949,1153048512159940783),(950,9445746397715736240273),(952,7859069664260307075112),(953,626472924034100633793388150936),(955,1540287703248216083),(957,9335169517714511872120),(961,572023676686557213),(968,115465033918169381509677135),(973,1035926876180766772),(980,436900847075950640),(985,10330721664666721001492),(987,119998505593084561080893444),(989,139653278580857),(991,15301812254),(993,125358553636948),(994,1026940575633997924),(995,981901280825409620),(996,98966516506685),(998,1116972980930379896),(1000,9445746397716005191887),(1002,1139547610292060348),(1008,69823657410009289765077124),(1016,981902380337037398),(1023,11363649245956354228265),(1029,9371783756843356307606),(1034,756652568838610967),(1039,6198678032445377675289),(1041,1387177408666705956),(1043,15385039467769401614361),(1047,1540287703718486098),(1048,12618036870511105556559),(1049,626473226892776360600414953525),(1050,3579091732646768836616),(1051,3579091739243838603272),(1052,1720444885033271358),(1053,1540282755446382614),(1054,1720444882952806462),(1055,3468379737509561810964),(1056,3468379737509561810952),(1057,3579060201952221798408),(1058,12618009843414641926169),(1059,11363577188362316300313),(1060,9408812373322977894598),(1061,3383639),(1062,3416445),(1063,563017030140674077),(1064,4612235516962065334364),(1065,4612235513113774637133),(1066,2213848007114865426452),(1067,130857387319462),(1068,1153061708313116883),(1069,125356406153268),(1070,2810137),(1071,1265563178176757782),(1072,1540282755446104086),(1073,66497856748212035271245852),(1074,12618144956902430924870),(1075,1531274456680013844),(1076,3383679),(1077,3137917),(1078,4686035995259021262879),(1079,11363464594523139842073),(1080,1387154318519672857),(1081,1148557009912430812),(1082,9334935305786890158132),(1083,1067469668241670228),(1084,12617996332616565071891),(1085,8302025742199402438809),(1086,136354877866025),(1087,25568968752),(1088,274854729019115366590001463342),(1089,8006643616846426308648),(1090,77078356093389130196861085),(1091,3579091739247999860758),(1092,4686022494356415168604),(1093,4685968444013859700798),(1094,3121461),(1095,3416405),(1096,756658070088245288),(1097,139103590695108),(1098,3448953),(1099,3514721),(1100,1540300898462031959),(1101,279256165802983444),(1102,1144039660952993913),(1103,115465033918161135642271766),(1104,3137857),(1105,1148557008301686972),(1106,2287666510257906286612),(1107,520004299715280955723422921664809970991134),(1108,1153060608197492924),(1109,2891897),(1110,262470492037476332793191841836),(1111,1148549309102653602),(1112,3088693),(1113,544968543817842724),(1114,1540287703248683030),(1115,21476401329),(1116,9335025395928627650708),(1117,1134975282328625239),(1118,98966314582056),(1119,10268082216),(1120,3416373),(1121,10268532776),(1122,1153060607593390268),(1123,1153060606586618013),(1124,139104932864213),(1125,1148538315932745878),(1126,572025877991653407),(1127,3514709),(1128,725163659088871452),(1129,3449209),(1130,8120664112),(1131,139653412798585),(1132,15385147574503235821645),(1133,544983389372448788),(1134,1720444883154198590),(1135,1139534415481462938),(1136,77380587521269540660576461),(1137,138553766936697),(1138,15384967400829514850324),(1139,563017031751532604),(1140,9224371956933029240979),(1141,85838345315539249942134796),(1142,238045945298952),(1143,563017030140936221),(1144,68916889244808478203216004),(1145,97867675459607),(1146,3579091736498750930966),(1147,1013431976379195542),(1148,16710533144),(1149,1153052360450875565),(1150,1585336894333091927),(1151,572025878327312444),(1152,1017933926403367090),(1153,1387154318989631508),(1154,945889561695021226211794370591),(1155,125358352932996),(1156,16980582616),(1157,1153060609606852796),(1158,175930249445405),(1159,17114800344),(1160,3137879),(1161,175930383663135),(1162,12618144956902162448454),(1163,140754200223957),(1164,1153061709319880926),(1165,139652338819167),(1166,1139534415213011077),(1167,137454121795771),(1168,1153061708313157822),(1169,1878069772278267964),(1170,4612235510914550038588),(1171,4612235510914415722556),(1172,1139514621251829917),(1173,572024229395562527),(1174,126458870571104),(1175,124259512541371),(1176,4686035998007800537158),(1177,3579091739247999860806),(1178,1711437685778645084),(1179,1139534965237235890),(1180,12544222866021097578525),(1181,544983389372465174),(1182,117661570228358),(1183,1148555905367113890),(1184,563017030878871612),(1185,563017030878797872),(1186,9408852906269715513494),(1187,1711436586065690677),(1188,1261037034399662085),(1189,1441292634220527676),(1190,572017632325533727),(1191,1017928977191755954),(1192,1787965337157812228),(1193,4686035992510107738141),(1194,228700096462856),(1195,4686022481711024300057),(1196,563000536660877337),(1197,75868175800576053846638739),(1198,125356405588009),(1199,125356406538292),(1200,153934379556884),(1201,228701170245652),(1202,1017933926738911410),(1203,136900472373288),(1204,125354794885148),(1205,139654687866932),(1206,810717758425391156),(1207,9445746396616225054880),(1208,140204712976553),(1209,4686035992509906411542),(1210,1148557009912447198),(1211,9335169515514951745656),(1212,1017928977325973682),(1213,89618654216292),(1214,1153061709319749822),(1215,54407860551667615931891737),(1216,563003285439946777),(1217,1711437685778513980),(1218,1783483730447679532),(1219,14610298737421724516418),(1220,563009333223718960),(1221,15385147560759206117436),(1222,139649252048997),(1223,139653278924926),(1224,141303955308668),(1225,9335065929974743187604),(1226,153940822007828),(1227,139103590695076),(1228,1265544484197007380),(1229,138553766936617),(1230,15384967400829044949012),(1231,756674562896945192),(1232,11363577184513824161817),(1233,1139547610896007344),(1234,3579082725447514095624),(1235,9445872502354264948909),(1236,4665489063924366846413394807013524),(1237,1720444882952634419),(1238,1265562078530797588),(1239,1265558230038773780),(1240,130857387729094),(1241,12544222866021097775172),(1242,1134975281656963095),(1243,1265559329550417942),(1244,1720444885033213983),(1245,1585320401457291293),(1246,125359358738473),(1247,8120680496),(1248,125355601100824),(1249,1711436586065559597),(1250,2629913),(1251,98964569841716),(1252,1153061709319880894),(1253,12618144956902162473030),(1254,153933305774085),(1255,15301156894),(1256,69827108929567),(1257,9445881505702812680354),(1258,29058646064),(1259,77380587570812985120686244),(1260,139103590449189),(1261,140203236565161),(1262,9445872506201682968733),(1263,12544240884268098887705),(1264,3394583752915957219336),(1265,3579051193653321211912),(1266,1261023840260128773),(1267,1585320401323122719),(1268,9335025395928627847325),(1269,1585336894333083733),(1270,1585320401255964703),(1271,1261054626988498963),(1272,38386973864503724162400276),(1273,77078171589914098054824056),(1274,633902378470284645574051872888),(1275,1026900988382969977),(1276,136347965653055),(1277,572010484359102495),(1278,1720444884026613847),(1279,1144034165945630846),(1280,119996218156275477900419097),(1281,153934379556886),(1282,208924121587772),(1283,990910679573217301),(1284,208915598762076),(1285,208915598639163),(1286,14094753694022032130095),(1287,1720444882952527919),(1288,103366241058964),(1289,945896811412547758550583722030),(1290,129757741613093),(1291,140204713033950),(1292,140204712902846),(1293,1711543788650594349),(1294,66522131365896),(1295,1153061707843240112),(1296,115465033918161135172050969),(1297,1540281106178498585),(1298,210015244607582),(1299,1040457422299537541),(1300,990910129817288852),(1301,11363577188362718978073),(1302,14094897809210108289103),(1303,175930384293947),(1304,108312969494662),(1305,175930249535519),(1306,1148555359436914878),(1307,8117535783463230546077),(1308,1783486482179801134),(1309,175925082054687),(1310,210015244632123),(1311,140204712927439),(1312,140204712976546),(1313,140204712886460),(1314,269902968788186869195566759980),(1315,1837529677708247086),(1316,194065480204296),(1317,3579091739243838619656),(1318,15503483006),(1319,1819512527466668073),(1320,15503999151),(1321,238052791263291),(1322,1445725307562344510),(1323,1148548762098712766),(1324,136354743648297),(1325,15302303785),(1326,74961592143371466978656376),(1327,25703202876),(1328,999917329072046230),(1329,572024229194088508),(1330,63473212927221098099327446318045315116),(1331,279256163923705876),(1332,1589840494832894014),(1333,9335169515514481582200),(1334,76473265944715673285705885),(1335,77380587539282836839481501),(1336,8412688192243149996164),(1337,139104932782293),(1338,465548319468848274453665810360027413364761),(1339,4686035998008270356540),(1340,4686035998008135876639),(1341,1022438075987951764),(1342,1026940575633998021),(1343,140204444410069),(1344,68916815471344631917691028),(1345,138004683088038),(1346,122408425186410819356295234),(1347,1121517267924459668),(1348,1148557009912430780),(1349,9408965499558397796542),(1350,1585335794821480533),(1351,1585335794821480477),(1352,1261055726500126728),(1353,1720444885033402462),(1354,66498484090639526938181777),(1355,1153061709319676109),(1356,15238051027666000945239),(1357,66526963794000),(1358,130307430326404),(1360,1585320400517718047),(1361,1148538315999994054),(1362,3407993),(1363,139649252049017),(1364,14966907031),(1365,193520556818449),(1366,1139548160517742812),(1367,9335065929974743072916),(1368,1153060609606852828),(1369,126457663250599),(1370,1153047412648550576),(1371,14094852773211485233174),(1372,999917878962176153),(1373,1724948484660625468),(1374,4612122919274464043068),(1375,125354526449688),(1376,126458804101254),(1377,69521204589670402033369222),(1378,193520556818509),(1379,126455112474664),(1380,37782510954696409709248534),(1381,125909249466541),(1382,1585320400987488287),(1383,129757876101284),(1384,56826646987983072070380302455355416580),(1385,129757876101316),(1386,972895731307823254),(1387,127008962560135),(1388,1121527164602982497),(1389,140753326710833),(1390,9445872506202488479932),(1391,972895731307823239),(1392,563003285842878486),(1393,572025880273862718),(1394,1126026915805282482),(1395,15301369897),(1396,3579051193654126551065),(1397,990910679573217413),(1398,9187491980684071469216),(1399,123156577591392),(1400,10330568523584068886553),(1401,9335178538108174434461),(1402,140203236311206),(1403,2150175605558518084890695901233196),(1404,9335065933273747423377),(1405,140754200305877),(1406,544983389171138582),(1407,1153061709118496990),(1408,175930249560117),(1409,4686036004055785652309),(1410,1153061707440578750),(1411,1387155418031472669),(1412,8449626707038980866180),(1413,9335178530960543547549),(1414,3210102802479491235860),(1415,972895731106570390),(1416,977398225181523992),(1417,1148557009912316094),(1418,972894631594926228),(1419,136903694204995),(1420,999917878962176135),(1421,1121518367436087431),(1422,9445872513899338244253),(1423,16711950552),(1424,16711950551),(1425,8449626715836684468356),(1426,1121515609998917656),(1427,1148554809681158241),(1428,1062975421308969141),(1429,544759510679549845812714553484),(1430,139104127328388),(1431,153933305790481),(1432,9335025395928627650713),(1433,1130525566757953671),(1434,77380587633858428141805723),(1435,1040457422433755271),(1436,2302073),(1437,77380661308244735987212496),(1438,990910679572709523),(1439,9445804952206936891567),(1440,127008962543780),(1441,9408852908469007302810),(1442,1153061706366836926),(1443,138549807513624),(1444,9187491980684071469264),(1445,999919528296767623),(1446,139104932864216),(1447,1711436585126035509),(1448,66498963705999737574629509),(1449,1153051260871901359),(1450,1153061706299728048),(1451,1585320401323089951),(1452,69521425955105635693084806),(1453,999919528296767638),(1454,130855843766437),(1455,8449559153044570308740),(1456,175926021627933),(1457,1139536614907412668),(1458,140204712960220),(1459,9335065929974743187652),(1460,1148557009039925461),(1461,1144037465621381325),(1463,98967322140813),(1464,8707894651362471149736),(1465,8707903660211597377704),(1466,8707894651363075195048),(1467,9335174023513095176360),(1468,4686036005155297280085),(1469,122060287959187),(1470,139653412798505),(1471,77380587633858430155210914),(1472,14020088513049064284205),(1473,1013431976379072665),(1474,15385147558008279416877),(1475,9335083929527630758009),(1476,3800466176179530096665),(1477,954848886466486293),(1478,1585336894333091871),(1479,8781690619463803961513),(1480,66522131382292),(1481,792374722761678010336388784148),(1482,1139534415213011092),(1483,103915929854108),(1484,139103724937380),(1485,1139537714687156393),(1486,116561924366501),(1487,1139536614974202029),(1488,1040455773166313607),(1489,193528073035870),(1490,119687567288493311217205314),(1491,1720444885033271343),(1492,14093884498193632993367),(1493,12544348973408069525524),(1494,15436906617),(1495,131406002446470),(1496,1040455773099180166),(1497,32039855016569794759639046),(1498,12617996332616565121049),(1499,428359293447726618612752400430),(1500,12618144951404268347417),(1501,9335047913926496157736),(1502,117661570228361),(1503,633901773896536732983351279640),(1504,175930383761439),(1505,10330559516384411435016),(1506,9187514498681872752846),(1507,130857387212871),(1508,1139534415614607388),(1509,116561924366485),(1510,76473081517835373604405416),(1511,77379554490085665703985309),(1512,68727597342768),(1513,1387199398966370354),(1514,14906410421716219543593),(1515,1860043276791988246),(1516,1338760365869130634451910846971913),(1517,15089828501747556081668),(1518,117661570228375),(1519,887275652884635668),(1520,1585320400853270605),(1521,1819524075560099884),(1522,314468810091802611547632033836),(1523,12545173132139743846429),(1524,15976758422209103831069),(1525,1711436586065633325),(1526,945862663279975253389777682526),(1527,1012719579562548998697247719428),(1528,208915598762037),(1529,810731501514899477),(1530,32039855025580842439712786),(1531,3579091732647842619412),(1532,127008761233543),(1533,138550612819992),(1534,1387137825308483604),(1535,123315119627687931564097602),(1536,119688268305299409180672066),(1537,125354527105048),(1538,1783483730783207455),(1539,15089733919010300411908),(1540,140203236565158),(1541,810717758291107892),(1542,126459138850857),(1543,981897982156111924),(1544,1035947774888738918),(1545,125909249400996),(1546,125909249401001),(1547,125907236135076),(1548,125907236135081),(1549,981897982156013608),(1550,1387176309222187044),(1551,1819512527668027438),(1552,756690507694317608),(1553,8264952076524132671509),(1554,114859316620739711664037924),(1555,125355600699432),(1556,1540278906819698695),(1557,8412399899736201928725),(1558,1148557005885292701),(1560,1040457421158785193),(1561,77380661434362018496241826),(1562,1261055726500126740),(1563,102266461036706),(1564,981897982155915292),(1565,77380587539285585618550941),(1566,1134990677303287831),(1567,1148555359436939486),(1568,175925887344677),(1570,15302156409),(1571,14094069146878873362472),(1572,6641399890214407012377),(1573,9445746397716005118112),(1574,9335065933273747808416),(1575,21104029996755581542543990939504255007),(1576,1153060608197492932),(1577,1116958684795887703),(1578,4686035992509906411545),(1579,1139536614974136489),(1580,127008761045158),(1581,9150598491985956544632),(1582,136354877866085),(1583,1139548160047980764),(1584,77380439947315850935247001),(1585,121510263562372),(1586,8449626715836214706308),(1587,1116958684124225559),(1588,9408979015306290381007),(1589,9408956494009484279928),(1590,14093997089284835434520),(1591,124809201172684),(1592,77380587633858429014261917),(1593,846844077627690166491336065044),(1594,1040455773099204742),(1595,1013426478418272388),(1596,262463237929012188374643032068),(1597,9445746396616225038496),(1598,126459139391528),(1599,16980418723),(1600,9445746396615621009568),(1601,1153061709319626942),(1602,92367500075048),(1603,1121523315975774305),(1604,1950091627557322772),(1605,1153060607593504956),(1606,1153060608063275196),(1607,1026943871618064480),(1608,139099496538233),(1609,77077544414110445611589794),(1610,633901773195447853898388897822),(1611,810740300024422452),(1612,1026919682362253364),(1613,1153060606788083888),(1615,1076487319165960318),(1616,9445872497402972487837),(1617,9445872503453373661346),(1618,9150157083689821315101),(1619,9150157083689821372469),(1620,860291444757594268),(1621,74958086829585367415824404),(1622,77379960349987631531458728),(1623,11363464594523139973161),(1624,9372062948129247821877),(1625,3468379744107034255380),(1626,1139540462795194525),(1627,12617996332616565071879),(1628,75264155684706096182706273),(1629,1040455771220181154),(1630,1139548709937578146),(1631,126455917215785),(1632,10330933333846187515924),(1633,15975637020401310310420),(1634,126454038077464),(1636,153933305774097),(1637,1153051260939002025),(1638,9335079387989482930260),(1639,9334809172011572166696),(1640,8117540287062857785477),(1642,104464745938995),(1644,465527381592452510325044098861446685990921),(1645,141304223744096),(1646,14093997089284634107928),(1647,4685896366076104794132),(1648,860289795288826018),(1649,633902378470293661570473246882),(1650,11807060257826960539679),(1651,6491004974942357366502195544915999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2617527,get4 s2617527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2617527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59437cc9710e09 0x33720b2c07d0506 0x179c43482230aa2 0x159c13486b50d56) (w 0x1bbc37585c71946 0xc03e86f30872 0xaac10a823a953f 0x228c44287110526)) (q (w 0x36454f87050b76 0x624375843902ca 0x1f400186f30506 0x22160c48a9882cb) (w 0x1be254fc20b0445 0x1bdc2b386ab110a 0x159c44286aa8df3 0xa0c0b286f896db))) (q (q (w 0x914380416580fa 0x1f6141807d02ca 0x89a0b2c0c10d3d 0x2efa141c2731882) (w 0x31c237cc26904ea 0x30dc3484bbf888e 0x24f453e800f185f 0x134c26a83af0a4e)) (q (w 0x155c2ac857d0af6 0x1efc3a04c418872 0x31c625a846f1887 0x10e423786c90e71) (w 0x1b26237873718e2 0x31c639086230e0d 0xef428d82e1171d 0x38442588691442)))) (q (q (q (w 0x28843228bc09443 0x9a414882891886 0xecc21c8c410b32 0x2640c48c710bbe) (w 0x1cda2efc07d014e 0x177c510c8010c46 0x50c57c45df8d92 0x4400a82c48d93)) (q (w 0x2be616d82d5063a 0x29f400a82c9075d 0x29f618e80110016 0x93a5c7c18d1941) (w 0x188c39945df8bbe 0x177c621c7e31883 0x339c3a045df8006 0x1aac2b38721088e))) (q (q (w 0x1f405388850c8a 0x55c5c745df8bbe 0x310c2ef824e971f 0xb041db45df8006) (w 0xd1c51c4c71857e 0x28e61de889f0f6e 0xb9e02882e71081 0x28862ef85c71441)) (q (w 0x134c49485390b35 0x32762ac855d18b2 0x111c64e83eb1171 0x1aac2b387750e42) (w 0x121c1d988850312 0x1f8a45cc0a70132 0x22e600188b916da 0x27f446e82a30d39))))) (q (q (q (q (w 0x2b141af8ad106fa 0x116c6388a25091e 0x21a4425809d0156 0x159c35988970d56) (w 0x38442f8a908d3b 0xeac02e83750e82 0x111c24383b307d6 0x26434e87210f26)) (q (w 0x310c45c845b014e 0x1f400185df1442 0x1a7607182e68bbf 0x177c42fcc490f55) (w 0xee40f1883c8bbf 0x177a44fca39113e 0x13ac66648b9848a 0xc1d98ccf0ee6))) (q (q (w 0x288645c85df0aca 0x28e615f82c11229 0x6345df89690e19 0x21a454c844b02ae) (w 0x284a225c45b014e 0x1a6c2ba81d90d9e 0x174404d8ca10ce2 0x1e3c3a4870d077a)) (q (w 0xbf4173835f0f02 0x2ac053858700ba 0x40c204845b013a 0x1324245848f158a) (w 0x273c39542e788b6 0x1a0417380e105fb 0x170c3b9844b0bee 0x1f42ef83b31442)))) (q (q (q (w 0x14a45e342e79172 0x2e3c070846f1082 0x2f24399805d1942 0xc38987590fb2) (w 0x3254152883c8897 0x2a640c6892914ea 0x1594001884b10d2 0x15d622d85df0b86)) (q (w 0x328c29482691295 0x122c1ae84091942 0x15d43228681091e 0x1e142e1844b08b6) (w 0xc17387590e26 0x22e403e80a70bbe 0x212c434889e85cf 0x1dfc3b9895c8897))) (q (q (w 0x173e22585ce8aeb 0xae415a829f149d 0xecc12285748d37 0x2efa173c2e70bbe) (w 0x15e422387110c0a 0x177e47480148aeb 0x28fc28684751871 0x1c5c2bc8b6915fe)) (q (w 0x1b8a302ccdb0e4a 0x17402c87970e52 0x2a443a247298efa 0x1ca435a8601107b) (w 0x18144158567088e 0x1ca6173807d014e 0x2d94286847514f9 0x15e45b48aff147e)))))) (q (q (q (q (q (w 0x111c66d80990e52 0xb9c03e80a70c0a 0x1d842ba88048e53 0x1f405386050e52) (w 0x231a302c2e719b6 0x11d43e38729985a 0x1f642bc8aff147e 0x18143ac87e70e26)) (q (w 0x29c173800319b6 0xcfc04d460580fa 0x40c2478ac5006e 0x3844228a2316ae) (w 0x20943e9891b0e8a 0x25c412740378766 0x2ac1738587006e 0x1ad4300860500fa))) (q (q (w 0x1acc44b86ab1096 0x16e42ba40378ace 0xdc3ba882b0e42 0xde03e80a705ce) (w 0x40c129803303b9 0x288c0dd82b5056e 0xaac0708139027a 0x1804307884b0e66)) (q (w 0x1aac14d84510c9a 0x16e41f98aff0d6a 0x1d643f385670af2 0xdc3d887df0fc6) (w 0x2ac05382e70006 0x1e5a019c07d013a 0x1804081805d048a 0xecc48d848f0d16)))) (q (q (q (w 0x268a01bc74501c2 0x1b8c65081ff0a52 0xdc1ae83691322 0xcc46488050b0e) (w 0xb9c39284470efa 0x290201bc07d014e 0xde1738037149a 0x4f63ac82510fb1)) (q (w 0x10d4240850f0555 0x121c3b18a890b32 0x15e43ac83b3027a 0x1f405387130b6e) (w 0xc01982e70fce 0x29043d74033806e 0xce17380330e9a 0xee201bc25b0525))) (q (q (w 0x17c405b413d86fa 0x1eda05bc14d0b9a 0x8820ffc95101ce 0x39c37c80b70046) (w 0x2adc4d5856d010a 0x179c42588690a82 0x1e0c15286b50d56 0x1bbc00186f30ace)) (q (w 0x1bdc37385c708de 0xcc380870500fa 0x1bb4276870080fb 0x1c042b386ab110a) (w 0xcc382807d0066 0x1bb43b98abe80fb 0x1f401983b3048a 0x1f43758a4080fb))))) (q (q (q (q (w 0xd6c024407d8066 0x1f12024c2f109b2 0x18cc1b7808589ce 0xf8421c84ab12de) (w 0x1e0c39540e78b8e 0x15b42a042518e1a 0x9d42cc88d104a7 0x1b5446a429384d2)) (q (w 0x193412882931782 0x159c35588690d6a 0x39c0a28141113a 0x10e403e8243179a) (w 0xb145b340e78b8e 0x2c00a831d0592 0x25bc319836f0022 0x171c1f084390956))) (q (q (w 0x1e4c3ff880c8527 0x26ac2b6824318be 0x191c43488c10a82 0x11bc13a82b50c8a) (w 0x20ac3a08721054a 0xa4c0a0843901ce 0x90c57740e780fa 0x189c52342e780fa)) (q (w 0xd6e5e0873685e3 0x39e07382e71001 0x1b644e881f91179 0x1f4149872d028a) (w 0x39c3d787a10f56 0x39c1f1890881cf 0x10f45ce40e780fa 0x12c45e68acf097e)))) (q (q (q (w 0x1e1427488770fb6 0x1f6403e85870486 0x91c00180e70fc6 0x230443842e780fa) (w 0x29c5788cb30bf2 0x12061a9893c8773 0x17dc460884b18e5 0x2dca26cc0ff0bf2)) (q (w 0x16437045758a0e 0x143c0e585488b9b 0x181605384d88be3 0x1c1236ac5531229) (w 0x41236cc7451712 0x9d405386e39332 0x1c4e1d184be8df3 0x2ac4628857b15f1))) (q (q (w 0x2be42bd8ab08ec7 0x2b6456985270746 0x1da23b9c9090a0e 0x2bfa3e3c15b02fe) (w 0x17454847ff88ea 0xdb61b686dc90ef 0x315c61b8b530371 0x1b7628385570afa)) (q (w 0x10e4451834515b9 0x2eb42bc8ce2868b 0x5041a28b970f76 0x10e41f082930c66) (w 0x16454843459806 0x227607084d8910b 0x45c00380c311e1 0x2a5c04283831686))))))) (q (q (q (q (q (q (w 0xa341ca81b1097a 0x1eea25ec7bb0872 0x1b743b1489f947e 0x1d8e1648b668dbb) (w 0x2d0c43d8b31006d 0xf8421c88a30706 0x216443d8ca8806f 0x12840a08351168a)) (q (w 0x22e623d83e112de 0x1be245ec08b01ad 0x155c59448d182c6 0x141c55888a916ee) (w 0x23c618e82c891d3 0xe524a5c47b18d1 0x734155495d851a 0xd941af830a9333))) (q (q (w 0x122c1b28ba49347 0xd9420e84909357 0xa8c0f982b6883b 0x22a410d8b869427) (w 0x275c11783ae9443 0x14bc0f28752845f 0x1dfc4ae822f15f2 0x15642ab85070e92)) (q (w 0x28844548ab10af6 0x15d427187a49447 0x28865118a211152 0x1d4c4ae852703c9) (w 0x28841178af91922 0x22a42ab85590af6 0x12420f2c5071562 0x8be13482b915b6)))) (q (q (q (w 0x225c35a864d0a0e 0x79420485670d66 0x288412687449443 0x1acc44b8b570a0e) (w 0x23f40f284090ace 0x10242b386b3112e 0x796577870903ca 0x1caa126cb570e55)) (q (w 0x2b4247ec2691782 0x123c1838cd913ca 0x1e5c2ea863b158a 0x1e3c3c083b30b72) (w 0x21a442586b50c02 0x175635988970d56 0x7fe3db80e503fd 0x2f6a317c62f0851))) (q (q (w 0x1544a4463b80aa 0x212c183848e8f6f 0x225c355830790d2 0x19bc48a49e58d66) (w 0x2456516833f0d9a 0x279622d89e50acd 0x9e613c81f50571 0x83a510cb5f0751)) (q (w 0x122a0f1c5a103c6 0x1c1a107c453081e 0x1564585440f8192 0x22fa383c28f13d2) (w 0x7942dc879704a2 0x94a128c4ed090e 0x15d43558b0b10d2 0x1cac283823f0ace))))) (q (q (q (q (w 0x121c0f285b90f2e 0x13b438482510ea6 0x1c342ea856684a3 0x121c0f282510dda) (w 0x1c1c03e41e589da 0x15941d9875307d6 0x1c24243850703ca 0x137440941e584a2)) (q (w 0x2ac04e85dc84a3 0xfae03e86fa84a7 0x8ba2eac8971745 0x141c5b2890b0812) (w 0x1ad432685b90af2 0x12fa117c6b3112e 0x1c62383c331065a 0x7f43b549e989ce))) (q (q (w 0x90c03e476b92ba 0x2e4a523cb9b1447 0x219433c4a75814e 0x122c2478ac505f6) (w 0x229a432c45b13ca 0x19042a381bd0a36 0xd740f88a0f17c6 0x235415a830b0caa)) (q (w 0x83c4f2848f158a 0x179c32682750f06 0x28e435988970d6a 0x1aac4348a251096) (w 0x2192107c45b0ace 0x151e22d8a251472 0x151a320c4e10df5 0x225c11788d7041e)))) (q (q (q (w 0x1aac359884b10d2 0xc2c384930ace 0x79411e8bad0a0e 0x25c45b687ba841f) (w 0x83c52381e5041e 0x153c41741e583ca 0x21a4425854108de 0x8be16689d6841f)) (q (w 0xd162e3889f0689 0xd142e3889f0979 0x12f61bf8878868b 0x31fc21c86dd18bd) (w 0xdc57c8aae8a83 0x228c2dd83e11172 0x151e5b485150872 0x4457c831d0ec5))) (q (q (w 0x22e401b80bf019a 0x228c2dd83e10a8e 0x2da428a85130872 0x15062e38540806f) (w 0x7943fd8753175a 0x7940cd454789c2 0xd14319831c8dbb 0x167c2dd894b152e)) (q (w 0x1b741f080f90a8e 0x151c03e81e505ce 0x2944e685da863b 0x6d40d8895c814b) (w 0x2ef4115819e8363 0x30dc294836b09ae 0x1bac1a2c95d0ed6 0x6c40b585990492)))))) (q (q (q (q (q (w 0x9262e38439051a 0x316443d86eb0729 0x5ac12485570ab2 0x171c21c828d0362) (w 0x6c40b583448493 0x134a1a2c5c7051a 0x25741a28529191a 0xecc124831c868b)) (q (w 0x92638486dd0a8e 0x6c40b58c450689 0x92407c8033051a 0x151c1d985c70e12) (w 0x2dd2019c6dd0872 0x794577416b8b26 0x2e6c51185468363 0x6c62a380330362))) (q (q (w 0x79403e803701cd 0x44201bc0330a8e 0xa1c2e384b10a0e 0x6c401b80330a8e) (w 0xcc0d8843916c6 0xcc0d885411922 0xde272877e8067 0x39e0fd85d90c51)) (q (w 0x44663e84e51819 0x1d020d8c4dd1019 0xcc52c41e59712 0x1f2124c0330f26) (w 0x170c08885d70482 0x175c03e41118492 0xa360d1872a8493 0x9a4146431d84ea)))) (q (q (q (w 0xd16276878e851b 0x9dc4a0439593b6 0x151e1ec85be8a83 0x202412284eb0f1d) (w 0x20222c9c8250ca2 0x204c2c9881d072a 0x139c40e4395904a 0xe561ca88130b26)) (q (w 0x164e356884d128d 0x194628a82911511 0x4400580150cb5 0xaac5898c8308fa) (w 0x2f9c38e8b1d0ca2 0x4142fc88c1111e 0x1dbc275805d1012 0x20842bc80af0b7a))) (q (q (w 0x245c3ef46519302 0x1e3c3d385bd0ca2 0x2072328c2450482 0x209432886dd89c2) (w 0x194637e83950fde 0x10f4008800b0cb5 0x1dbc5bd8b5b16fe 0x1bae23c897d0af2)) (q (w 0x1b763fe83d90db9 0x25f41aa82ad0dd5 0x251423c875b0b76 0x2074271878e855b) (w 0x20722ddc241047a 0x1b0446985670a8e 0x16ee2dd87a7128e 0x13bc36e82ad1042))))) (q (q (q (q (w 0x16ea156c7fd09ea 0x20822ddc4f509de 0xab411b85bb0366 0x1fbc32887fd08f2) (w 0x2072156c395104a 0xab412388c309c6 0x9dc3d342ad872a 0x16ee44a86c0872b)) (q (w 0x1cf2328c4630e79 0x1aac43485a3054a 0x1b0627884f50ace 0x40236ec247103a) (w 0xf645a646eb81b2 0x1d8e29389b08eb7 0x1cf43b5c2a515c5 0x9041ca478389e2))) (q (q (w 0xe541528940872b 0x1cf441084f509de 0x1cf64358946872b 0x20841ca87831039) (w 0xd1611e8344872b 0xab21cac3950559 0x1d6c40e46c18d82 0xe563f783950d82)) (q (w 0x20722a0c2a50a81 0x292a1a2c241068a 0x3642288aeb0812 0x2b7c1e683c90cb6) (w 0x196e1c083d50cce 0x2dda333c2a50b4d 0x2c0c24588210812 0x1804345865109de)))) (q (q (q (w 0x2bc2758809020a 0x1e3c02e865b0fbe 0x196e40e87a7048a 0x9a43c1c903072d) (w 0x1f54460888f0812 0x41440485f916ee 0x9143c7805d09d6 0x21963d387df015e)) (q (w 0x22223b9c5c30ee5 0x13d41228b770812 0x1cf4512486b89e2 0x13d4277886b1042) (w 0xbcc128473d8f4e 0x2bac1d480c1058a 0x1c741c083d5150e 0x2c0c20f84090fbe))) (q (q (w 0x13d43b784ef10a2 0x2084539886484a3 0x194439e880904a2 0x1b04128c81d0cb6) (w 0x1bf41ca87fd068a 0xab63f782ad0dba 0x251a1a2c4610919 0x104c05b439589fe)) (q (w 0x5344a889871802 0x13d62e48802816f 0x1412328c0f10475 0x49408b465b8652) (w 0x45e2cc809104b6 0x1faa092c0f116b5 0x317c09286c189ce 0x496001842d0af6)))))))) (q (q (q (q (q (q (q (w 0x15ec2528b3511bd 0xc36046dd885a 0x49425281470dba 0x12841b9857b18be) (w 0x45c5ad4125885a 0x237c21684a50af6 0x45c48487f2822f 0x1f0a08bc1250006)) (q (w 0x10b42bd863318be 0x96c0464125822e 0x15ec1c18993080e 0x15ac3f1408d885a) (w 0x15ec0928599011a 0x23608b842d094a 0x1e7a08bc0470475 0x2dc2092c79d0006))) (q (q (w 0xbda12dc4c103a2 0x232203c34d0022 0x17452446dd88e6 0x14c417684d08e3b) (w 0x3d407982c48a63 0x15dc24085b281eb 0xbac1db44818b82 0x7407f42eb9526)) (q (w 0x11e40d9401d8206 0x15dc0238c088367 0x1dbe13f8cae8e7b 0x25a3fec5611629) (w 0x25e1c4821701e6 0x202616382c90791 0x2a4a428c2750345 0x9dc0d14865990e)))) (q (q (q (w 0x117420f868690d7 0x21ee27287dc90f3 0xa5e3ed8245052d 0x5742a88395098d) (w 0xe5613b82270446 0x230442588711169 0x29c07f85f90bee 0x21c613b88b28fb7)) (q (w 0x22560ab815b09a9 0x227e23f847d181d 0x2ec226fc4df0cbd 0x229e0ad8157001e) (w 0x22ce0ad81550981 0x3c42e98ac10799 0x242a45cc3d70702 0x1312461c5790b72))) (q (q (w 0x237e0ad81550a0e 0x56e0ad815505e9 0x3563a680d50461 0x23da17ac43b0761) (w 0x49c255494588f2 0x9f406a4337866e 0x3c0ac826904ee 0x10ac25240d582aa)) (q (w 0x119465b494b88e6 0x27421385db06fa 0x193c05580af014e 0x2576640893c884f) (w 0x2f0a4b8c3d90791 0x8442b1497d80ba 0x273626e868c9327 0xbd24ebc55111cd))))) (q (q (q (q (w 0x11cc58c42f587c2 0x174604e85d093cb 0x309244ec0af1139 0x1a0c2f38a23909a) (w 0x23045114a258d16 0x291e122882a9447 0x292e1b2841b0921 0x20aa53ec2ed0ec5)) (q (w 0x172457d496b92d6 0x6841a989fe9513 0x3642198445079a 0xe0437c81030e4a) (w 0x288a54cc05d0bf2 0x1c94223882d04ee 0x57454c8aaf8df2 0x1c143cb805d0812))) (q (q (w 0x10245574a999056 0x1e5c02e815d155f 0x26ac2484ab78e0a 0x252404e80e312a2) (w 0x17e434181050206 0x209454c87f7156e 0x1e5c02e84090fa6 0x20ac54488050e0a)) (q (w 0x2a660178cd09357 0xe8437c8b2b0e49 0xe8638283850706 0x26455bc2770dc5) (w 0x20b451083a10756 0x73c0e8805d16ee 0x2a640be81770356 0x1e5c10d815d1356)))) (q (q (q (w 0x29ba1d0c82b0e0a 0x2adc392882d1322 0x5f40bb81a70df2 0x1df404c802b074a) (w 0x1c1402e821b02ba 0x1b6440d41a78f2e 0xf543fb8ad3074b 0xb8456b499183a6)) (q (w 0x45433f87451086 0x1b6440d8079193e 0x1c94382805d100a 0x4bc382805d0df2) (w 0x26441d184bb05aa 0x86c0bb81cf03a2 0xf543fb8a89100a 0x57437c8725034e))) (q (q (w 0x4563cb870500ba 0x12fc2848cb90749 0xb6c1d78a7b0706 0x2abc2fc883c874b) (w 0x17440283a50db3 0x1fdc54481150e0a 0x1e5c0ae81a707aa 0x4bc1c18118822b)) (q (w 0x1c01786d9075e 0x5e40be81ab039e 0x1be4392811500e6 0xf543fb821b02ba) (w 0x69c3cb870500ba 0x45628484be80e7 0x91c41580730741 0xd7c47a40739056)))))) (q (q (q (q (q (w 0x291c039411988b2 0x1e5a039c7e712d6 0x235c27684b11742 0x1e5c0b8867e82f3) (w 0x8ea0bcc4ed02f2 0x17840c481b904c2 0x5f60798a51042e 0x2be20d3c4ed00e5)) (q (w 0x1f841e683f906a6 0xd641e743a18702 0x5b40be43a586aa 0x235c0bc84ed0f2e) (w 0x1f9c039877d0976 0x1e5c0e9817c8977 0x5e427684b115a6 0x1cc25d877d11ae))) (q (q (w 0x10cc00541798fce 0xbb433144bb888a 0x1cc0bc87ba8cc7 0x1b6621b8c7a82f3) (w 0x71e0e381c311a9 0x1df60538281044d 0x7ea41ec23d0f5d 0x176c31580e3009a)) (q (w 0xad40ed86250c3a 0x82c11380ab0572 0x1e5c41e8277041a 0x19340ae87d3104a) (w 0x159c35a85e70c02 0x13a43fb8033105a 0x1f9c019882d0a06 0x13603981790fee)))) (q (q (q (w 0x38c154846d10c1 0x189430e85db0c7a 0x71c15c82b503b6 0x89c51180ab0656) (w 0x1ebc13b820d0416 0x20440d3879702de 0x5743e98825009a 0x1ad42f3864d0d5a)) (q (w 0x20b42b386ab1096 0x5e43fb87e70066 0x8f4553404d80e6 0x1344a381a78f5e) (w 0x159c356884d0aa2 0x1fdc3f38033105a 0x69a026c07302f2 0x20b40ae804d10e2))) (q (q (w 0x1cc0bc87f70066 0x90c382404d8fce 0x1360398aa7009a 0x4c2039c91b0915) (w 0x13e20bcc12b04ca 0x69e1cc8397059a 0x2d22132c47316b5 0x12dc40842a986d6)) (q (w 0x179c4268227072a 0x236c35a86ad059a 0x9dc057882b0ace 0x179c426839488db) (w 0x1c9225bc6b50d5a 0x10cc1d544f98192 0xbd606482f48c7b 0x1f4e3458be90d05))))) (q (q (q (q (w 0x287a412c4e31031 0x13743d2483d8b82 0x22b45278a3a92d7 0x27b41b2835f0caa) (w 0x1a2c5058a1b0922 0x17fc300884d0c96 0x14124c8c4170bf2 0xde42b885891386)) (q (w 0x105c1b2835f130e 0xde6426888f0d2a 0x193450d8c05056d 0x293c1bc84910d16) (w 0xde620b884d1416 0x1a0c24889ed1345 0x37c2ed85dd06f2 0x28044f785f31406))) (q (q (w 0x1e641bcc4171322 0x18922c4c72d0f4e 0x11322f9ca13150a 0x29da226c30d062e) (w 0x1c74247499188b6 0x23fe15288fe8e3b 0x6e2466c1f91199 0x10d460749a383de)) (q (w 0x270e122877e9357 0xdc3d285c30491 0x9143d683b3024a 0x9261b88c9a806f) (w 0xe6c4ef82cd10e9 0x1743d685e90832 0x1dfc27282450efe 0x1c3c07c86a3048a)))) (q (q (q (w 0x35e00280d68737 0x1e7c1cd8a730f39 0x29c21cdc7ad006e 0x32fc3bf45e9917a) (w 0xf744844875848a 0x1e7c3d6839b0dde 0x11244d54037806e 0x1d3429385291942)) (q (w 0x257e122895e8737 0xdc2e1839b15b2 0x303a01bc8750f5a 0x4921cdc36b06de) (w 0xdc3d087ad1192 0xdc3d085c50bca 0x75c4d140378f5a 0x179612c854d0a96))) (q (q (w 0x98a43ac92100f1 0x11c4ae49a3812a 0x26ae25889b109a6 0x23c1e584010ac5) (w 0x24c2b1408f8116 0xeac1d683fd0742 0x23e2588381011e 0x24e57c850915a5)) (q (w 0x8ea1d0cb390205 0x294410b817d021e 0x1a7c2cf874d0312 0x3cc2588ba1144e) (w 0x1dfc5d08a270d3e 0x216c24984b109da 0x5f610c8c92821f 0x30540be810f0f5d))))))) (q (q (q (q (q (q (w 0x1dfc5d08a270d3e 0x124c42d84ed0962 0x23a087c3810e9a 0x2d2c17b408f800e) (w 0x1444a8417d9546 0x1cf449e421980ae 0x15bc47343fd8aee 0xd3442c88489363)) (q (w 0xe041e4435186a2 0x20c445643c987aa 0x216608787aa9093 0x16662cd85390b31) (w 0x123a333c4630ccd 0xc345b54a0188c6 0x14ac23f8a16943f 0xb3e16789b2942f))) (q (q (w 0x1eaa0f1c1e30b49 0xbcc1e649b390b6 0x289e22b88ac9443 0x1eaa51dc90f0f5d) (w 0xb7a087c10f048e 0x271c2d24a1f943e 0x592523c68110d2 0x13743d1416581a2)) (q (w 0x22c1634a6f8f4a 0x29c61e48b1b0342 0x1804082805d1385 0x113253bc48b0d16) (w 0x114458d8bc502ca 0x43c377809914ee 0x17243d080370b0e 0x682226c409122e)))) (q (q (q (w 0x122a54cc74d01ea 0xb6c54c8451148e 0xe04204844d075a 0x1e8453780370ade) (w 0x7721d6c9170b92 0x4140df80db00ae 0x28bc4898bc101fe 0xc432686010c1e)) (q (w 0x1c3c2d281650da2 0x1cb420f840d054a 0x29c404c845114ee 0x1e641d68aeb150e) (w 0x15bc1c0874d0f4e 0x245c2e487a1006e 0x287a0eec10f0dde 0x2bac17980430cb2))) (q (q (w 0x29da021c3810752 0x10c0b2870f083e 0xdc2cf810f0dde 0x77448b85c90f42) (w 0x29da021c4510132 0x1bbc22880430812 0x245c2e487a1021e 0x271c53340438132)) (q (w 0x6840b280d90f92 0xdc04c80431636 0x1cb2021c10f0dde 0x303c21987c914f2) (w 0x102401b83c905da 0x149c11c84d6821f 0xfe46078b0f06a6 0x10c58a83ab021e))))) (q (q (q (q (w 0x245c2e487a103ba 0x35a021c8590702 0xf5442c40d7801a 0xb6c51440438086) (w 0x1e8c510896a821f 0xea40b282d501ea 0x1d341ea8aeb150e 0x1c3c1c08409113e)) (q (w 0x1ebc23c87a1083e 0x2a5a0b2c8590086 0x5943d681dd8b72 0x10e02187af113e) (w 0x16c45bf81ef1231 0x29c454341658af2 0xeb61c083d515d6 0x21621e4c1430945))) (q (q (w 0x1d342048043075a 0xfe61af8aa08087 0x16d2226c5b902c9 0x8644c347c9915e) (w 0x2cc481893890b3 0x1a0c447868b0bce 0x22be58883aa913f 0xa6014833905b9)) (q (w 0xc1a19cc0ab0ba1 0x3ac33a430788b6 0x72c67045d181da 0x2aa411d425984b2) (w 0x240e0c4885709ae 0x246649e83531515 0x24e606d80df18f1 0x25ae06d80df12a1)))) (q (q (q (w 0x1766150829d0bb1 0x84a1c5c38b1201 0x7bc11d42138472 0x13520f7c18d0d7a) (w 0xe2400684b1175e 0x8ac63284c28473 0x156400384b10806 0x134a115c389070a)) (q (w 0x12c411582350472 0x8e6079893c8457 0x1354269823b06aa 0x8ac2b18261001a) (w 0xb2480c4b10422 0x240410980c3045a 0x84e258822b04c6 0x75c11880c30059))) (q (q (w 0x6340dc81730982 0x84c00982110962 0x6e41168c128187 0x4c108808b03de) (w 0x8c2115c4b10426 0x75e0b984c103ae 0x200441589310fe5 0x26e439b422d8fc6)) (q (w 0x24ec3fa49018fd2 0x7ba50fc8290fca 0x8ac0eb81b90472 0x30c26a84d306aa) (w 0x12c400680130426 0x24c4347400d8422 0x19d4344867b0cfe 0x1fa43ab89e28187)))))) (q (q (q (q (q (w 0x1e1c37a87d70e2a 0x8ae57e822c8427 0x1e5437f805d0b9d 0x8ac5fd882d0f9e) (w 0x160c2b183750426 0x1fc00581b9050a 0x142c29d853d0462 0xa416682d9004a)) (q (w 0x5d426184c1005a 0x63c01f80c30032 0x132426a84d10ec6 0x12c4528800d0422) (w 0x253a01fc23f047a 0xc5c11881b9071a 0x130449e802d0a16 0x1fda03fc00502ea))) (q (q (w 0x158c1ba822b15c6 0x8ec14d82af04c2 0x1fc0618045031e 0x29440068211007e) (w 0xfe50f822d0962 0x84e004800f0185 0x12fa01fc00d007e 0x141c65e859918c6)) (q (w 0x134c02281ef050e 0x2e7c108818f09aa 0x14cc344422b8962 0x8f4006822b0cea) (w 0x7bc14382308457 0x8ac0ba80f7005a 0x3de11f82110962 0x3dc115c1551731)))) (q (q (q (w 0x8e64da8bfa81ef 0x8e41168ae3154d 0x1fa41bc8734855f 0x1fbc3eb87f50f6a) (w 0xa6c15787870dea 0x8f4108818f0476 0x1e5a157c0d9047e 0x13b4395870d12a6)) (q (w 0x1bcc62087e68a67 0x8b611c822d0a66 0x1bd43eb8ae90fd1 0xa1411687150f0e) (w 0x130c01682cd0462 0x7bc15780c302ea 0xfc11e823f01b2 0x3410884b10426))) (q (q (w 0x1dac39a403f81ee 0x30e3f987f50fee 0x1bcc37b8b790e09 0x1cdc5bc87448427) (w 0xed410980e10e66 0x3dc11f80c30472 0x1dac3984213807e 0x8b633d87cd0cfe)) (q (w 0x8e63f385331055 0x25cc39985330e81 0x188c3a142398472 0x2fec414882d055f) (w 0x9742b183750472 0x8c406181b9050a 0x8b40ba802d03ae 0x22540c6818f0426))))) (q (q (q (q (w 0xfc17084d50d7e 0x3dc00682110962 0x30e1158778807f 0x55c0c7807f058d) (w 0x12c426984d10d7a 0x149403fc00d0422 0x5cc01681d68427 0x12820b9c2110962)) (q (w 0xb7425f85390a76 0xe341ff83fb0622 0xfa401f82610ac6 0x114120823f0476) (w 0x844258818f09aa 0x75e03f851b001a 0x21a42d0846f0e61 0x9043e685670d56))) (q (q (w 0x1a2433f867b0ade 0x1fc28d800d03ae 0x5cc10981b901ee 0xffc1fd84a081ef) (w 0x14e429d85630016 0xfc1f4825d0a4e 0xb412082d90462 0x8fc0ba84c30982)) (q (w 0x12c40dc821301ee 0x5cc03f851b0422 0x7bc5ee84d4805b 0x12c4016818d0a6a) (w 0x24ea016c07f0422 0x9043ba8ae311e6 0x1d6444a80c305c2 0xb40ab897b0eba)))) (q (q (q (w 0x132425a807f0a36 0x454008402d8422 0x9842b1838315f2 0x133c49e80450476) (w 0x294456581b90422 0x149c01688a70962 0x1fe27687cc807f 0x30e0c781750cba)) (q (w 0x3de26183bf0589 0x3dc35f82410185 0x3401f84d5031e 0xfe01688a70962) (w 0x63c163817501ed 0x3425884d309a2 0xb601f802d114e 0x5d432e824100fd))) (q (q (w 0x3407b816f007f 0x8f432e407f8962 0x24120877509da 0x2fe203fc00d00fe) (w 0x149c00540c385e6 0x130a07bc2c505b2 0x6e44b280f7007e 0x134444a818d02e6)) (q (w 0x3410884d50d7e 0x12c401680c300fe 0x2c4b28cba807f 0xb1c0ba84c305b2) (w 0x1fc006821102e6 0xfc17684b10186 0x56c591400d805a 0x1fc006800902aa))))))))) (q (q (q (q (q (q (q (q (w 0x36258802d0186 0x1e5a016c387126d 0x188c381403f9372 0x1e14001878680ff) (w 0x674059863481ef 0x5d657c84be82e7 0x6763f180030fe5 0x1ff41d4844501ad)) (q (w 0xfc444041d78ac2 0x16942d181df0692 0x21a435a864d0566 0xcac2c38a050d56) (w 0x9dc4c1856f128e 0x306a0f7c6ad109a 0x22b2108c42b086e 0xad42c781db064a))) (q (q (w 0x84e50d8a0b0572 0x141c56987671731 0x8b6270897a8457 0x50c3af423189ce) (w 0x9862cf82308473 0x122c247840d15ed 0x10dc3544285958a 0x4fc03342b38856)) (q (w 0xc9622086c880cf 0xd421a4c38713c9 0x9642f2435188fe 0x5ce1408172876b) (w 0x462178c4f105e1 0x31c40ff411985c6 0xc8e191867883ff 0x21e21ffc73d0901)))) (q (q (q (w 0x2c3c4d4442b84fa 0x84e50482128903 0x1eb2267c4e11031 0x12da278c703015e) (w 0x285225bc56717be 0xe4c5a78a2309fe 0xe4e13b884d059a 0xa6c06c8cd50aa9)) (q (w 0x15bc571893b0d5a 0x24ea299c3770ace 0xc35f82e1136a 0x13cc16181508a6b) (w 0x1ab42b7853311b2 0xedc235886913fa 0xddc2b386ab1096 0x2c16385768587))) (q (q (w 0x11ae4ff80150022 0x13ce2e0857f0ffd 0x311a236c46d0e09 0x14ce2b386ab10d2) (w 0xaaa2b0c2ab13a5 0x13a43ca426184c2 0x79c2694599901e 0x2120f3c557127e)) (q (w 0x7341b5836f08d6 0x17042cf852509e6 0x8d42d840858352 0x942bf8475033e) (w 0xdac1b782dd0016 0x142c60c816d0a9a 0x2143a98bad0402 0x8f424940258b82))))) (q (q (q (q (w 0x2ad40f888d504ee 0x2eb440c8c1106de 0xffc38440858ea6 0x2120d4c5251206) (w 0x11ec23a81a909c2 0xc1d9856104c2 0x942e0859f0462 0x138438d4085871e)) (q (w 0x1a940a885548353 0x30c40b78c6482a3 0x14d45a342618962 0x20b4121846c87ff) (w 0xb0c1ff446b8006 0x1afc30382e10a36 0x11ac25a84c90006 0xb0e042818b0aca))) (q (q (w 0x212c4348c0b05d5 0x1ebc3d685670d56 0xe3c0c582610586 0x1404283770006) (w 0xb0e276879484c3 0x13b41ffc00d0efd 0xc25b82c288d7 0x2814185446d88d6)) (q (w 0x78c2aa8465043a 0x172c0a586a102a6 0x21a43c8846b08da 0x1aac42688d91096) (w 0xddc2b785670d5a 0xb0c25a80310992 0x984553800304c2 0x11bc3df4031810a)))) (q (q (q (w 0x1aac425886905d6 0x238c3dd818b0ace 0xddc00180310e12 0x2e042824031810a) (w 0x52c05b8699126a 0x52e2b780b50146 0x1aac43489b90f7d 0x1eec00188e30ace)) (q (w 0x2245d94153810a 0xbe4208893b02a2 0x223c1bb88db072e 0x78a044c4e711b2) (w 0x546350830b08ca 0x12c401883b318e9 0x13b439581530317 0x1aac42583771852))) (q (q (w 0x31d43c741e38ace 0x236c15e8088843b 0x212c3c8856f0d5a 0xddc2b386ab10d2) (w 0x98663a846a8113 0xecc10e8089015e 0xc427684b10992 0x1e5a15ec1e302a6)) (q (w 0x13b415e82eb98ea 0x12c401880850766 0xc417542bd82a6 0xecc04281530962) (w 0x52c13042eb89da 0x13241d9821d0112 0x21340a684b1096a 0x21a4425879109da)))))) (q (q (q (q (q (w 0x15bc46c83770d56 0xc417585670d5a 0xc60a982bd03c6 0xb0a044cbff02a1) (w 0xc01881530316 0x21a44dc873a8063 0xc26785670d56 0xc4270808511ae)) (q (w 0x15c41f8858c8063 0xdbc1b587c4810b 0x26e44508bc08297 0x54e1b28be082a3) (w 0x1b603685110675 0x1fea0c5c28110dd 0x11e458c41e389ca 0x9862e38adc843b))) (q (q (w 0x1f7215ec0c11679 0x205a175c0030066 0xc3ee82eb1192 0x190c19b42f98fda) (w 0xeb454384771822 0x1b74220876909f6 0xcde17c83d90b8a 0x11dc250840712e1)) (q (w 0x16742ac850d1822 0x1104093839795e6 0x171417c83d90dba 0x25bc1b78c1087e3) (w 0x1b7422083f10956 0xfc617c83d90b8a 0x48c09580910dd1 0x25c2091c3d90932)))) (q (q (q (w 0x15640918b3305ee 0x110419883330b2a 0xc341ec85c50dba 0x1cec66f881a8247) (w 0x1bec2288479015e 0xf642208c610942 0x1e9413482f90b8a 0x4ae19b87dd051e)) (q (w 0x48c60884770551 0x171436e84410256 0xe5c1f882f907b2 0x11042e283d90dba) (w 0x2ccc5ac412385f2 0x2f02095c559061a 0x9a4154c2a514aa 0x4ac228873b118e))) (q (q (w 0xbe42b685791036 0xa2461780a88257 0x205c58e8769118e 0x1f42054c12b0246) (w 0x2a4608812b88ee 0x171c17c84410dba 0xdbc6268c108153 0x317c5d642898882)) (q (w 0x171c25382890af6 0xa262208123102e 0x1d4c61d85071995 0x1da424f82f9975a) (w 0x48c40b80a90b8e 0xa2424b82f88663 0x205c05485c70662 0x1d42054c7690246))))) (q (q (q (q (w 0xcc3c2412384ee 0xd4425442898f2a 0xcc6122879485f3 0x2a443a143339336) (w 0x30f445a884b0bee 0xdc199800d1032 0x91c381833100ba 0x1f941ec87f506ee)) (q (w 0x21744be433387be 0x20644da8377116a 0x1c0c1ec87f50662 0xcde1ef87e5048e) (w 0x98c572840516a1 0x9a4015812f012a 0x89c0bb82090e46 0x2dbc0e982250df2))) (q (q (w 0x10245a08ad302ba 0x223c1cc8867059a 0x12c408285f91182 0xcc402e8193066e) (w 0x86c1ec87f506ee 0xccc1238703015e 0xcc44cd83df0fca 0xac27a856a8057)) (q (w 0x1a2c183402b890e 0x20a204ac5f70c02 0x1eca131c02b0062 0x20a42b386b50c02) (w 0xcfc205809a8663 0x123c41d848b0076 0x1f3c41083b7158a 0x2b4131880306ee)))) (q (q (q (w 0xe8417f893a8077 0xc84185409b97b6 0x1164229809b0e4e 0x225c19880ad0076) (w 0x1aac359888f1096 0x1f3c41085670d5a 0x20a4131880306ee 0x200c5b688288077)) (q (w 0x20a441682c304c6 0x132c33387428137 0x1aac42588691396 0x20642b382631006) (w 0x26e414882d0136 0xeda01dc03b168d 0x159c355884b1176 0x138c40c857705c2))) (q (q (w 0x26c01d87950b32 0x98c40183771052 0x98c59388028077 0x26e3ca899b0076) (w 0x1e5404d84e51031 0xb0e27287948137 0x2fdc0828301135d 0x91c38184f100ba)) (q (w 0xec1bb880f001a 0xb0c40c845b0f2a 0x98c401809b105a 0x21d204dc79509d6) (w 0xea131c5bd0a4a 0x81a01dc09b048a 0x17441b409b83d2 0x4942c4803a83d3))))))) (q (q (q (q (q (q (w 0x412092c79d0f3e 0x2622161c0ff0c76 0xbfe0fa827b0a06 0x492180c45b174d) (w 0x10c3ce4125871e 0x26642d74043882e 0x149427985570736 0xc862e4874d02fe)) (q (w 0x1cb2198c2d70761 0x1e742b7837712ae 0xdc1908afb0f5e 0xc862e482470dde) (w 0x1cb407089b71521 0x172457d879d06ee 0x1dfc12386ef00ba 0xc86190879b048a))) (q (q (w 0xc861908b210f3d 0xda199c46303d5 0x10e19087a10086 0x1cb4199c2a50665) (w 0xdc19087a10ade 0xde439640438086 0x10e0218a3a866f 0xd1c17881810959)) (q (w 0x9b415180dd0d06 0x7ac443848b1266 0x15bc44482ff1322 0x1e44532418188b6) (w 0x212c4348a1317d6 0x1a0c340864d109a 0x1b420f5c56f0d16 0x9b653288ad14a6)))) (q (q (q (w 0xbfe22d8915091d 0x9ec0fa887f17d5 0x20e44508a1284f7 0xbfc32a8be304da) (w 0x1e9c0c0840d03d6 0x9ec22d88530f32 0xdc19087a10ade 0x284c45083008303)) (q (w 0x192c44b830683d7 0x10cc60742ff8c8a 0x41404c83ab162a 0x28bc4c2895100aa) (w 0xcf404a804f05fe 0xdf41bf81eb04da 0x1c3c13d818106ea 0x15bc22d885311de))) (q (q (w 0x1e743cf87990f4e 0x10c122877f024a 0x28ec01b83210f42 0x146c56c8cbe8303) (w 0x21a43cf845b1526 0x6043d1890f0f5e 0xdc02182450efe 0x2b62136c3210f42)) (q (w 0x4427287a50a4e 0xeac16a869f0706 0x1c3c1d88019057a 0x2a3c04c80b90812) (w 0x13c08181050916 0x1e6413685f70d02 0x1e8c48787af08b6 0x1dfc092879d0302))))) (q (q (q (q (w 0xc843d08037048a 0x1dfc02e80430f3e 0x91c3774019848a 0x153c49140198032) (w 0x11745ab89330d06 0x13e07c88f88087 0x28bc011814f0331 0x430a82c303d6)) (q (w 0x261c56882191386 0x123c1af830b0caa 0x186c3378897097a 0x103420d864d0c02) (w 0x222436886cd0d9e 0x116c03c851b1752 0x1e7c0bf87af0ade 0x1bbc01b87990f4e))) (q (q (w 0x626483210f42 0x2a34340886910c9 0xdc3ce83210f42 0x1e8400c83d512da) (w 0x5fc00087af0642 0x4258895e8003 0xdf44994001809e 0xcdc3bf40b988a6)) (q (w 0x1e845c489c2824b 0x13c377872d0642 0x492000c0010f4a 0x1bbc3cc87a7048a) (w 0x1e7419087a1009e 0x64000879f07aa 0x1ebc42f8001806e 0x12d400089b28033)))) (q (q (q (w 0x85c4bc823a806f 0x1a7c0dc838901e6 0x13e3a6817102da 0x2e643d689c715c5) (w 0x2cdc62c851b009e 0xdc3d184b10c0e 0x1ebc00c879f0312 0x1eaa00cc0010f56)) (q (w 0x1e8c01bc00108d6 0x11ac3d1404f8032 0x1dfc274804e824b 0x6600087ab0032) (w 0x13e17684771705 0x1eac64c8193006d 0x1bbc45f81930002 0x302442d40198032))) (q (q (w 0x640c480010f56 0x43d58c970033 0x6400087ab024a 0xde4558a8c8033) (w 0x41408180df013d 0x27bc18589870432 0x4961af848e813f 0x43d580190925)) (q (w 0x54c1fc809e8003 0x314030401993da 0x27e170821e80c3 0x107c13e82130921) (w 0x60607083bc829f 0x1020ccc43b0791 0x6fc1a1404186ae 0x23741538ac5091e)))))) (q (q (q (q (q (w 0x225c5e08667141e 0x1aac359864d10d2 0x6fe15289bf0d6a 0xdac2d982590a91) (w 0x10f43f8847b0a56 0x317c283890b085a 0x312a0f5c5790eba 0x10f43f8426d88f6)) (q (w 0x11ec3f8427b885a 0xf4c4a542a788ea 0xc0622e871c8587 0x27ca183c5c711c1) (w 0x3bc510432188fe 0x1fd401d87e4866f 0x72629e81c88687 0x275a1a3c47d16b5))) (q (q (w 0x22c40c58281083e 0x11e42b0418b8ace 0x1fb401887dc86af 0x13dc0e2822686f3) (w 0x115c185427f84fe 0xbae17587ec86ff 0xe5e4a3888d044d 0x31da1cdc22b11d1)) (q (w 0x1b5411043c9805e 0x1b4436685e70cde 0x1dcc1cd43f19752 0x22b41af8bf68737) (w 0x28aa203ca130be6 0x27ac203845784d6 0x192c3458bfd02a6 0x17e42ff86011182)))) (q (q (q (w 0x101e02e80af020a 0x2ff451e8a130c4d 0x2304434864b0112 0x17dc2ff809506ca) (w 0x1740828bf70bf2 0x307c34d409588b6 0x2b1404444659426 0x192c17f8869112e)) (q (w 0x176c2ee84650c8a 0x1a7404a80ab013a 0x1f941ea87f508b6 0x22641087cf080e) (w 0x15ac3ca82470e06 0x3400084c9048a 0x5fc41680790a36 0x30c3fa446b8962))) (q (q (w 0xaf404c8a31012a 0x5d41c184330756 0x1be420387230fca 0x146c264805d0112) (w 0x20b441087cf0a4e 0x12fc260815d02fe 0x12c403c846b0a72 0x9143ca800d0002)) (q (w 0x218a044c2470e06 0x246c39988ef0746 0x246079808b0122 0xe9c1cf895b0bc1) (w 0x21ac04882dd0e8e 0xbc518832d0ade 0x15345b9825b009a 0x4293817f0982))))) (q (q (q (q (w 0x1e400682450392 0xe2c00a40918962 0x2c4b283e6812b 0x6e404a82c505b6) (w 0x121c048850b0a12 0x12c403c852714a2 0x34000898101f2 0x4bc1f887148123)) (q (w 0x2dcc12d815d009a 0x250442784ff0982 0x2be4572856d080a 0xa6c1d383a3073e) (w 0x11411d83e705c2 0x2440c780c315ae 0x149c0bf851b090e 0x12c403c824504ee))) (q (q (w 0x34000898101f2 0x2ea43eb40918ad2 0x158c35d838310d2 0x15bc4b28583128e) (w 0x142c026800b0372 0x2d04584811509fe 0x5fc28d809115a6 0x1e4122852714a2)) (q (w 0x3400089810962 0x25643587348123 0x57402680c307e2 0xb8425f84c11462) (w 0x8cc0dc86590a16 0x146c0488217042a 0x1e413b8a5102fe 0x3400089810962)))) (q (q (q (w 0x1d641ea88a68123 0x3400089810122 0x3ce43586e68123 0x41f181158e0a) (w 0x72612386f2825f 0x2aec5d4412f825e 0x1e428d82470e0a 0x413b84b102fe)) (q (w 0x2119c417001a 0x340bf8115822a 0x96e04484b10122 0x96c1ee80950fed) (w 0x5fc048812f0466 0x3400080890962 0x25600681148123 0x162c247833f1489))) (q (q (w 0x106c4268897140a 0x1b2c36782bf081a 0x2ea422d83f11322 0x26437141158ade) (w 0x1be438a84330756 0x1e1c0ba838300ba 0x4be260815d0fae 0xf2c0bac40102f5)) (q (w 0x28c410b838915ca 0x45409780c301ea 0x6ec04a8981009a 0x5540ae802f0356) (w 0x14e425f84c116e2 0x24412282470ad6 0x5fc293808904ee 0x146c0068001096a)))))))) (q (q (q (q (q (q (w 0x122a03cc4b100f2 0x9141cd4089944a 0x1f5203cc0790b86 0x24600682450aea) (w 0x28c410b838915c9 0xe5a04ac4b10186 0xb6400541158ade 0x5562a88946825f)) (q (w 0x200a0bdc1510e65 0x1c4c04842178056 0x170c283890911d2 0x54439b40918962) (w 0x1fa440282770467 0x3400083df07aa 0x24410b84b102fe 0x308c1ee890084b7))) (q (q (w 0x1aec2f38869044e 0x9dc2b789470d8a 0xafe00088050fb2 0x241438280af0fcd) (w 0x251c35d884b10d2 0x88411385510aa6 0x21dc38242d984ee 0x18dc43485ff1372)) (q (w 0x21a401f432d8c62 0xfe16c8631065a 0x1fdc16cc56f0a81 0x2fcc08a403f807e) (w 0x9dc01f87450e66 0x160c201403f8002 0xf941ec803e822b 0x2d0427f815d057e)))) (q (q (q (w 0x12c40bf800d15a6 0xfe12d8091042e 0xafe26083c91959 0x126c24f853b1355) (w 0x452196c5c907b2 0xd6426a800b046a 0x129c4d5895d052a 0x1400684b102f2)) (q (w 0x1f5c0bd87e6822b 0x17e436d810482f3 0x1b4a0bdc0af11ca 0x1bd438286e7119a) (w 0x50c0bc817b0dda 0x5e60008269052a 0x149c2a581f11285 0x42b68583025e))) (q (q (w 0x6dc32c417b801a 0x99c1c68235062e 0x4540bc817b15ca 0xf94166809102fe) (w 0x8545e584ff0052 0x142416e8005000e 0x142c0dc89a3065a 0x294400685c9057e)) (q (w 0x45625883d9114e 0x5e62c183fb15c9 0x113c48f825d0251 0x45424e8179071a) (w 0xb7410a80071346 0x142c28481b91796 0x172401488a7057e 0x12c4528800d07b2))))) (q (q (q (q (w 0x23944b141158122 0x9dc12386f71846 0xb3408a87890fb2 0x34000825b007e) (w 0x1f8201fc091042e 0xbc04a80f502ea 0x6ac28584bf0982 0x180a04ac4b102fe)) (q (w 0x6e4284821512ca 0x3453e809516e2 0x1d8404884b114a2 0x1fa204ac03f163e) (w 0x201413b80950466 0x24410b803f163e 0x3400084b102fe 0x315201fc24500f2))) (q (q (w 0x1fac408873906ee 0x2461bb897280f3 0x1e5a04ac1550445 0xf7c2df40f58b7e) (w 0x4a62fd80f6822b 0xae40fa81f30509 0x21d20aac45d1466 0x4644c341758b22)) (q (w 0x3ee04e80fb0432 0xc020bcca5b0001 0x68c39a417b81c2 0x6de10d897e8357) (w 0x1e22119c03f1379 0x2119c233048a 0x149449042358482 0x91411b898f02fe)))) (q (q (q (w 0x1e211bc5c9007e 0x54212dc59f09d6 0x96c3c3872b04ee 0x1bd404886e684b7) (w 0x411b80d904b6 0xa5c12282470482 0xfc2e48afb1642 0x4a603e81288123)) (q (w 0x2c8409480910055 0x2bec01f8247048a 0x1caa048c5c90482 0x244119423789d6) (w 0x209c2fc8cc08123 0x9dc05787870f16 0x52c47d82aa84b7 0x13ac2ab85af0f8a))) (q (q (w 0x5fc29284f30632 0x52e2e4803f131e 0x96c0a5859f00f1 0x4a401582970002) (w 0x2bec1208247048a 0x13ac119803f0b92 0xa5c094802b04b6 0x457d8247007e)) (q (w 0x91411985c90482 0x2afa03cc2331642 0x91c12286ed007e 0x202a03cc0790253) (w 0x55c0d781b50f8e 0x244264807902b2 0x1c342048ca080f3 0x118c42882a513e2)))))) (q (q (q (q (q (w 0x13ac11b8749015e 0x9a42048c8c8123 0xa6c23181a313e2 0x135c1e2823b046e) (w 0x2944294818d0abe 0x1d24520898f0122 0x263a048c0af09d6 0x1d943c58a41080e)) (q (w 0xecc15680910f7a 0x9142b580791382 0xfc1208001048e 0x15ac1ea81970532) (w 0x6aa048c03f048a 0x32845288c8d04d2 0x1744688715088e 0x1e1c3f587f70dea))) (q (q (w 0x1e401f807d1482 0x91c12282410002 0x1e5401f899a8297 0x229c0a58157848a) (w 0x15ac123848707ce 0x1e1a048c0790122 0x52e122803f0bf6 0x52c1ea89810531)) (q (w 0x15ac1228079007e 0x270412080010122 0x52e1238245007e 0x566122803f05f9) (w 0x734170835d11e9 0x149413182ab02ea 0x5640a580e108ba 0xfc4c780790252)))) (q (q (q (w 0x5644358a4d048a 0x1e412080010122 0x149c17684d68123 0x52e53c872a8253) (w 0x1bb40acc24112fd 0x443589ce82eb 0x5fe03c803f14b6 0x40cbc86b0e55)) (q (w 0x91403c817f0482 0x1e604885c302ae 0x1c0a0abc8a11071 0x9144c640f381e6) (w 0x16f403c803f1022 0x2eac01d403f8122 0x2140a740798006 0x5fe12b88ac8123))) (q (q (w 0x42c030805f0591 0x186229813c80bf 0x42e00584bb0661 0x166a09ec3830c79) (w 0x10c41c18ae50452 0x16dc0b241ab8af6 0x6d600588f0835f 0x6d2114cc210f29)) (q (w 0x29a424541b58022 0x8de290888a8467 0x862120c26b1135 0x40a12bc103013a) (w 0xb341ca425b8432 0x99e21d82bc84c7 0x19ca07ac0f50f11 0xddc40a83bb1986))))) (q (w 0xa5601f878d05ca 0x1bb414a80af0469 0x44422388e8852b 0x1b3c4dc802b01ee) (w 0x1e341d985230ce2 0x2b807e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,16979255381),(5,119860593524869),(6,15504023733),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,871594416375427377095166386201),(14,153933305790469),(18,1148541614266097785),(20,14228693133),(21,42540346742232415554551971053400481817),(22,1139534965237276850),(24,123703179010133),(25,139102516093015),(27,563016480385122389),(28,10551960982613777399815),(29,138546787311701),(31,2040039),(32,15436669071),(33,37782510945686460534587423),(36,69823804943402543954854023),(38,139649050722388),(39,1040455223410811033),(47,35893435875760034625076810092987433105),(48,1540284404982276118),(51,8117414155484079988869),(53,7563957791726800871560),(54,8117504253867792375965),(57,1585406721173233756),(60,1531277205459083284),(62,1139537711398584407),(63,76167935017945376228040735),(66,1711436584253612092),(68,37782510954696407897251876),(70,9445872500154973249752),(71,571997517233665424539738456211),(72,63145470000283397004522633042554486813),(73,8523427206229543993549),(74,114859316620748507757060116),(75,118207835963539),(77,860284847150923920),(79,7342241041083630084118),(82,122414069709916001290829830),(84,1139537164662710374),(91,20771337599837721755763337266649415684),(92,436899747497435206),(97,127008761372807),(103,6198795141428650868776),(106,117108928127037),(107,810733705035423879),(115,32038674262801896899411984),(116,25994340227052891329839108),(121,9297843630118472687640),(122,9187451418594301968424),(123,1139528367697362984),(125,17614238560737193540154000016475856905),(126,1896029188494884872),(133,65894427121817113412665477),(134,2150128559605231334346751075393563),(135,8449599695888791535749),(136,1139536064345866327),(138,140204444491989),(139,896320791397974151),(140,53332153065494),(145,68727597416501),(146,193520556818511),(148,127008023109798),(149,9445746396616225120463),(151,1031444175261311109),(158,986407079945412756),(165,50779570459812433473536040),(166,548888),(167,7708187255893969360900892949757981),(168,572025877991751711),(169,193520556744781),(170,58492522495126516876928229925802287135),(171,1445725307763671102),(172,75261830940019969195573273),(173,15369609379),(178,9445881522747390787746),(180,10773348923201055662084),(181,77682818994189793674821800),(185,68725181423645),(186,75261831061635301546565672),(187,810742502202318980),(188,15301247017),(189,3579060207450451075097),(190,77077507502626044578029774),(191,2150158270771006118244576347389979),(192,12617996332615759814681),(197,4612231007312170688537),(200,1035923583082487942),(202,15790975927630359339028),(203,6198678034645072125992),(204,68010268680586249578455185),(205,125359358943328),(206,1139547059529613432),(208,1121518367436087446),(209,572010483016966175),(210,38085074311363110877102110),(211,6896781913686355277600016927465492),(212,126454307168284),(213,626468995025186888999564124325),(214,11363464594523139940357),(215,9408979025201693687970),(216,136354743648359),(217,1148557008301646014),(218,981900731069595794),(219,50779496524210751244927001),(220,102266259734690),(223,933445177480538992481072070687),(227,8121065517),(228,136903425425432),(230,140753461969069),(235,534854479835226632475915780231),(238,140204712829133),(241,126458870366249),(242,74957828498608792896086041),(243,77078282337941328869294242),(244,3579091739244912386068),(245,77380661434350473959882838),(246,8486074287140672864309),(247,113945944534679554886189109),(255,14648255077280829923332),(263,1860056472005304351),(264,8302030245798761267240),(265,7708107968795103873711117114556476),(267,138555176222816),(268,1787965337627672585),(270,9408852906269715611783),(271,3579082729298824781846),(276,1134999475543580712),(277,1139537714687484116),(278,89618654371940),(279,77380587570812985120424005),(280,10939777145),(281,4685968444013859799102),(282,2039860),(283,38386973864497126689980463),(284,9408852909568585605265),(288,279255616047169556),(292,1153060606586519697),(293,84120693014568),(294,12987264485961411256360),(296,64986404204175984134201369),(297,15089733919008555704326),(298,1135025313731870844),(299,119996218070699937080983573),(300,105016045478050),(301,14647975838706609340434),(304,1139540463198052540),(305,114859317089132215456407572),(306,1013430327178879126),(307,1013428677709635731),(310,9445881507354093674656),(312,1711436584052023325),(316,175924880678941),(317,9335065932723589333078),(319,114859316629765052390809620),(321,1441321209106374676),(322,7139717697535322645810782765695020),(323,1139514621721690274),(324,6198664521646495924264),(326,6973625934425107111976),(329,1139534415078359193),(330,9187235237013477826600),(339,9408852910117939150934),(340,572024229194072095),(341,140200551743650),(342,876630),(343,9297731038480131874841),(345,9150598491986426708088),(349,991299),(350,990910679572783251),(353,9445746396066402181280),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(359,1531277205324841037),(364,572025879400980511),(366,116561924366468),(367,125358017388676),(371,9372085527155850346583),(372,262474421489161483201370275844),(373,1139537163924217958),(375,8191327264457945718919),(376,4095636594410358423596),(378,1013427027301343385),(379,126457663250566),(380,633902377437149884406499500192),(383,1445725305884565583),(387,9335065933273479381197),(389,15053020595190753755202),(391,923326993851793540),(393,66498963746517840032841861),(394,932334193106534532),(396,1148556458747240655),(397,986377388634980484),(398,6198678019248956440605),(400,9408956492909435781240),(401,2515281262251981731508037960089628),(402,1139534415682314385),(409,572024229395660831),(411,8523368657784918974599),(412,14499438108649850052614),(417,138552828133500),(418,12986944727638283509791),(419,1148538315999994006),(420,1013430327178879111),(424,9445881502405955821775),(427,9445881507353757843618),(429,1441275034584481852),(435,1585335794821341201),(438,1008921229388414992),(444,8486515701484524347494),(447,1010191112170186327141122588703),(456,186922681524277),(457,126038965866607537734197269),(458,114859317089171251877290004),(462,1477288985042141192),(464,66522131382280),(466,1076479072627450006),(470,9187478468785342161058),(474,1153035866635477154),(476,3468379728164115685401),(479,1031448573777313925),(501,9334863232799689334808),(505,140204712976574),(507,129661795582611912733114394),(508,193520556695583),(510,1148544913942167758),(511,1040457419278680104),(519,959350843268907036),(526,193520556679197),(531,551314261484843848226273820464185927213077),(533,4612122915424159653917),(545,1139532216055480348),(549,1022576859608056048777880059908),(550,1148557008100360354),(555,1387155418434150425),(562,14906410433264178602025),(576,569517707998579912017085382804),(599,1148541614803321039),(601,15436906723),(604,1153060607593250989),(606,1540282755445891091),(614,972895731307806868),(615,138553901154425),(620,28412966764657727445843988),(623,8412372896833289904169),(632,9297969744653746610197),(633,140203236532443),(635,1711437685778645052),(636,9371905340287721914396),(637,1139534415213011140),(638,3468379745757778141209),(642,1639370194458083372),(651,270242368672964630),(652,139653278580777),(664,1148544913740849359),(665,6198678034646683017256),(667,1144045712428351662),(675,140204444491991),(685,138001461330070),(688,1153061707238965410),(698,9335092958717722132648),(699,140203236565190),(706,9445804942310728138925),(713,1697925787183579189),(730,9408965508355497230498),(733,3121273),(741,66526158282805),(742,1116971880478351369),(744,954847243776589908),(745,122060220833945),(746,235859270705246),(747,140754200207513),(748,1751958533391613983),(749,1823994134176776196),(750,1842008532686258180),(751,75566055071188231870718099),(753,140754200223897),(755,3547445),(756,4624924244112600478662396315099268),(759,3547409),(760,9445872507300859060397),(762,572010485097603134),(767,3514649),(768,3547417),(770,28412966764657727714304022),(772,27807507699143586152136724),(773,3514653),(774,3383583),(775,3547423),(776,3219749),(777,3252517),(779,562997787881807901),(780,140753461944496),(782,1769972931565568044),(783,2150173130585465956269840052797468),(784,15385147558008749203476),(786,1819512527466643500),(787,1842030525603495980),(790,1176501089039917271056484411686916),(791,2515281262251981731506388558430236),(793,1153060607526371541),(796,17047216301),(799,1387141674135879699),(800,126454038732824),(806,3547457),(807,3318109),(808,968378385436033177),(809,3481929),(810,14942340130748496445506),(811,15053034108739421585474),(812,127008962560166),(813,1639370194458026028),(814,756685010740740136),(815,1026900988382969956),(817,8523409190731657134287),(818,4612100396326377136148),(819,1720444884026662943),(821,1117010915222388856),(823,3449175),(827,1026913084218744856),(829,1134987379439861884),(831,1143994578694602878),(834,314470321470415540720478142508),(835,436900847075967036),(838,1035908187637710950),(840,139103322087600),(841,32947139744644019507281964),(846,51682885181447),(849,810733705034899477),(851,51177427936563469212387987540404125700),(852,1117012568181407864),(855,3121529),(856,3449113),(859,887298197302730884),(860,1116976830361927800),(862,130857387729071),(864,125358687854678),(867,9445746394417134690464),(876,9445746394417000456352),(878,9445872500154771898583),(881,2213847999418284015624),(885,1261090910469521416),(888,4685896367176086364180),(892,238710573406298120),(899,125909249695949),(900,15302197369),(901,1153052361860325581),(904,1153061709319733421),(910,3579091732647842619414),(911,116562259910788),(915,123314344747336099095494722),(916,9445881522746249461917),(927,15384967400829514850329),(933,3579082729299630088217),(935,1842030525804879918),(937,15436415097),(938,69827109027871),(941,139104932864215),(950,9445746397715736240273),(951,11363757328498919055401),(952,7859069664260307075112),(955,1540287703248216083),(957,9335169517714511872120),(958,11363757328497979400217),(961,102770058275970783923052564),(980,436900847075950640),(987,1261037035473543173),(989,139653278580857),(991,15301812254),(993,125358553636948),(996,9408965499556988289186),(998,1116972980930379896),(1001,1589824000480419869),(1002,1139547610292060348),(1005,3800421121490753363990),(1022,972894631259168916),(1028,67103352950414751847989380),(1034,756652568838610967),(1039,6198678032445377675289),(1041,1387177408666705956),(1042,1135033558257049641),(1043,15385039467769401614361),(1047,1540287703718486098),(1048,12618036870511105556559),(1049,626473226892776360600414953525),(1050,3579091732646768836616),(1052,1720444885033271358),(1054,1148544913673683120),(1055,3468379737509561810964),(1056,3468379737509561810952),(1057,3579060201952221798408),(1058,12618009843414641926169),(1059,11363577188362316300313),(1060,3813571725788089097428966604677465285943738412),(1061,3383639),(1062,3416445),(1063,563017030140674077),(1064,572010482547023901),(1066,2213848007114865426452),(1067,130857387319462),(1068,262470492037476332790977019913),(1072,1540282755446104086),(1076,3383679),(1077,572025878662783007),(1078,4686035995259021262879),(1080,563016477431971876),(1081,1148557009912430812),(1083,1261055727171264537),(1085,126458064961577),(1086,136354877866025),(1089,8006643616846426308648),(1090,1261055726500126737),(1093,4685968444013859700798),(1095,3416405),(1096,756658070088245288),(1097,139103590695108),(1099,3514721),(1100,1540300898462031959),(1101,279256165802983444),(1102,28412966877251568299925529),(1103,13023838211936069525533),(1105,1148557008301686972),(1106,2287666510257906286612),(1108,1153060608197492924),(1110,262470492037476332793191841836),(1111,66498779337617298539855896),(1113,15839568035),(1114,1540287703248683030),(1115,21476401329),(1116,1035946126090641542),(1118,6641530511650326749316),(1120,3416373),(1121,140204712960188),(1122,1153060607593390268),(1123,1153060606586618013),(1125,1148538315932745878),(1126,4686035992507154948113),(1127,3514709),(1128,3726481016211514793992),(1129,3449209),(1130,8120664112),(1131,139653412798585),(1134,1720444883154198590),(1135,139103590449315),(1137,138553766936697),(1138,15384967400829514850324),(1139,563017031751532604),(1140,9445872513349582553256),(1141,85838345315539249942134796),(1142,238045945298952),(1143,563017030140936221),(1147,1013431976379195542),(1150,1441255795882713128),(1151,572025878327296031),(1155,125358352932996),(1156,16980582616),(1157,1153060609606852796),(1158,175930249445405),(1159,17114800344),(1160,3137879),(1161,175930383663135),(1163,140754200223957),(1164,9408965495159814340742),(1166,1139534415213011077),(1167,137454121795771),(1170,4612235510914550038588),(1171,4612235510914415722556),(1172,1139514621251829917),(1173,572024229395562527),(1174,126458870571104),(1175,124259512541371),(1180,262463237929012188375112933380),(1182,117661570228358),(1183,1148555905367113890),(1186,1148541614467752086),(1187,1711436586065690677),(1188,1261037034399662085),(1190,572017632325533727),(1192,1787965337157812228),(1194,228700096462856),(1195,4686022481711024300057),(1196,563000536660877337),(1200,153934379556884),(1203,136900472373288),(1204,125354794885148),(1205,14647012049144898576388),(1210,1148557009912447198),(1211,9335169515514951745656),(1213,89618654216292),(1216,563003285439946777),(1217,1711437685778513980),(1218,1783483730447679532),(1219,14610298737421724516418),(1221,15385147560759206117436),(1225,137454121795765),(1226,153940822007828),(1227,139103590695076),(1230,15384967400829044949012),(1231,756674562896945192),(1232,11363577184513824161817),(1234,3579082725447514095624),(1235,9445872502354264948909),(1238,1265562078530797588),(1240,572025880273715260),(1245,1585320401457291293),(1246,125359358738473),(1247,8120680496),(1250,2629913),(1252,1153061709319880894),(1254,1035908187637710949),(1256,69827108929567),(1257,9445881505702812680354),(1258,29058646064),(1260,139103590449189),(1261,140203236565161),(1262,9445872506201682968733),(1263,12544240884268098887705),(1264,3394583752915957219336),(1267,1585320401323122719),(1268,125354795540508),(1270,1585320401255964703),(1274,633902378470284645574051872888),(1275,1026900988382969977),(1276,136347965653055),(1277,572010484359102495),(1280,1585336894332993567),(1281,153934379556886),(1283,990910679573217301),(1285,208915598639163),(1286,14094753694022032130095),(1288,103366241058964),(1289,175930383654953),(1291,140204712845519),(1292,140204712902846),(1293,1711543788650594349),(1294,66522131365896),(1297,15385147558008749203492),(1299,17614238573113873849913672600012554271),(1300,990910129817288852),(1302,14094897809210108289103),(1303,175930384293947),(1304,108312969494662),(1305,175930249535519),(1306,1148555359436914878),(1307,8117535783463230546077),(1308,1540300898059345987),(1311,140204712927439),(1312,140204712976546),(1313,140204712886460),(1314,269902968788186869195566759980),(1316,194065480204296),(1317,193522435891277),(1318,15503483006),(1319,1819512527466668073),(1320,15503999151),(1323,1148548762098712766),(1324,136354743648297),(1326,74961592143371466978656376),(1327,25703202876),(1328,999917329072046230),(1329,572024229194088508),(1331,279256163923705876),(1333,9335169515514481582200),(1334,76473265944715673285705885),(1337,139104932782293),(1338,96725430024618897746141209),(1341,1022438075987951764),(1342,127008962699471),(1343,140204444410069),(1344,68916815471344631917691028),(1345,138004683088038),(1346,122408425186410819356295234),(1347,1121517267924459668),(1348,16711950549),(1350,1585335794821480533),(1351,1585335794821480477),(1352,1261055726500126728),(1354,66498484090639526938181777),(1357,66526963794000),(1358,130307430326404),(1359,1387141674538803220),(1362,3407993),(1365,193520556818449),(1366,1139548160517742812),(1368,1153060609606852828),(1369,126457663250599),(1371,4611924729000525725704),(1372,999917878962176153),(1374,4612122919274464043068),(1377,69521204589670402033369222),(1378,193520556818509),(1379,126455112474664),(1380,37782510954696409709248534),(1382,1585320400987488287),(1383,129757876101284),(1385,129757876101316),(1386,972895731307823254),(1392,563003285842878486),(1395,15301369897),(1397,990910679573217413),(1398,9187491980684071469216),(1402,140203236311206),(1404,1031444175731146949),(1405,140754200305877),(1407,1153061709118496990),(1408,175930249560117),(1410,1153061707440578750),(1411,1387155418031472669),(1414,3210102802479491235860),(1415,972895731106570390),(1416,977398225181523992),(1418,972894631594926228),(1419,136903694204995),(1420,999917878962176135),(1422,9445872513899338244253),(1424,16711950551),(1426,1121515609998917656),(1430,139104127328388),(1431,153933305790481),(1437,77380661308244735987212496),(1439,9445804952206936891567),(1447,1711436585126035509),(1450,1153061706299728048),(1452,69521425955105635693084806),(1454,130855843766437),(1456,175926021627933),(1457,1139536614907412668),(1458,140204712960220),(1464,8707894651362471149736),(1470,139653412798505),(1474,15385147558008279416877),(1477,954848886466486293),(1478,1585336894333091871),(1480,66522131382292),(1482,1139534415213011092),(1483,103915929854108),(1484,139103724937380),(1486,116561924366501),(1490,119687567288493311217205314),(1494,15436906617),(1498,12617996332616565121049),(1499,428359293447726618612752400430),(1500,12618144951404268347417),(1501,9335047913926496157736),(1504,175930383761439),(1511,77379554490085665703985309),(1512,68727597342768),(1513,1387199398966370354),(1514,14906410421716219543593),(1515,1860043276791988246),(1516,1338760365869130634451910846971913),(1517,15089828501747556081668),(1521,1819524075560099884),(1522,314468810091802611547632033836),(1523,12545173132139743846429),(1526,945862663279975253389777682526),(1527,1012719579562548998697247719428),(1528,208915598762037),(1530,32039855025580842439712786),(1531,3579091732647842619412),(1534,1387137825308483604),(1537,125354527105048),(1538,1783483730783207455),(1539,15089733919010300411908),(1540,140203236565158),(1547,125907236135076),(1549,981897982156013608),(1550,1387176309222187044),(1551,1819512527668027438),(1553,8264952076524132671509),(1555,125355600699432),(1556,1540278906819698695),(1557,8412399899736201928725),(1558,1148557005885292701),(1561,77380661434362018496241826),(1562,1261055726500126740),(1567,1148555359436939486),(1570,15302156409),(1571,14094069146878873362472),(1575,21104029996755581542543990939504255007),(1577,1116958684795887703),(1580,127008761045158),(1581,9150598491985956544632),(1582,136354877866085),(1587,1116958684124225559),(1589,9408956494009484279928),(1590,14093997089284835434520),(1591,124809201172684),(1596,262463237929012188374643032068),(1601,1153061709319626942),(1602,92367500075048),(1604,1950091627557322772),(1605,1153060607593504956),(1606,1153060608063275196),(1607,1026943871618064480),(1616,9445872497402972487837),(1618,9150157083689821315101),(1619,9150157083689821372469),(1620,860291444757594268),(1621,74958086829585367415824404),(1624,9372062948129247821877),(1626,1139540462795194525),(1630,1139548709937578146),(1632,10330933333846187515924),(1634,126454038077464),(1636,153933305774097),(1647,4685896366076104794132),(1650,11807060257826960539679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2617527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea214bc47d1835 0xafe108829995f2 0x40602b80ab0201 0x12a4255847b0421) (w 0x306c23a84a485fb 0x1b6417e836b0422 0x1d4c53e870885fb 0x6fe23181be8603)) (q (w 0xa5a042c0850425 0x1d2450b844d03ba 0x1e3401f87928427 0xcb62b38792852f) (w 0x9dc069c0d30001 0xc1a198c5870452 0x2cfc2d7430786de 0x17c4654433f8a5a))) (q (q (w 0x1bb21c5c5790b5e 0x8d43c289810bc6 0xe362de89170b7a 0x1caa0cbc1970f2d) (w 0x11141d643978666 0x2f0454682290f0a 0x1b44367864d112e 0x120c15284631072)) (q (w 0xc3424387490e56 0x1e541c687970622 0xe5e2b78396871b 0xebc1cdc2d5184d) (w 0xe7e45a837586ea 0x23043c582d50729 0x252437185f902ce 0x261c5ed82190156)))) (q (q (q (w 0xc7c3c787810616 0xdd4418416784ee 0x1ddc222839f02ce 0x2e21bac03f0f1a) (w 0x8644a440b9881a 0xc2c4c38bdb072b 0x49622c8124873f 0x4944c3839f04b5)) (q (w 0x1b143618601112e 0x1e3c3c0877706ea 0x1e3417280b9063e 0x3ec0814375807e) (w 0x3740b3439f81fe 0x21343408125073e 0x19cc336884b0c02 0x1e0417280b906ea))) (q (q (w 0xfc3c6831f0f1e 0x2e9400d89508173 0x2a3c47580e301ba 0x1a0c30580ff020a) (w 0x29c31081950bf2 0x76c424401b883e 0x2c0415c85530416 0x192c1118283081a)) (q (w 0x17fc46086211096 0x330413b85f90bee 0x6c38680b90132 0xfc3c6878f0f02) (w 0x5fa00dc277063e 0x76c22984590382 0xae454788eb023e 0x191c341860b056a))))) (q (q (q (q (w 0x9dc20f8621032a 0x11141cd83b08173 0x2e438680c901c7 0x1e3418f878f0f02) (w 0x6c37683e3007e 0x9dc021872a82cf 0x15c422988ee82ff 0x284058817f05d2)) (q (w 0xfc3c6878f083e 0x5fc071870c82ff 0xfc3c6831f0132 0x59c00d86ed07c6) (w 0xe343ca82350f0e 0x38e2b2824a8037 0x10c492857105d1 0x28c05a872b08ba))) (q (q (w 0x1e3c07182770cca 0x105c01f878d063e 0x1e1c00d87850f2a 0x1e5420b8175071a) (w 0x93200dc01b0f0a 0x105c03c888f0d06 0x9dc33240438f0e 0x8a40488a8e8147)) (q (w 0x28c00080c70e1a 0x212c34186c31062 0x198444788cf0c9a 0xddc20b80790cd2) (w 0xfc3c687950f02 0xc9c09040798132 0x654341860b0922 0x1c3420f80b90c42)))) (q (q (q (w 0x1e1406783310192 0x1e543c7878100f2 0x11f40cb40798132 0x2c640778b0f1836) (w 0x1e1406783810ee2 0x2d620b814a8123 0xd1c60d847f05dd 0x197407780b50f2e)) (q (w 0x32c06380bd0452 0x24420b80a30002 0x1e5403c878707ba 0x1e5a00dc0990036) (w 0x105c03cc90f072e 0x118c0ab40918f2a 0xcc43958bc1054a 0x2d44878796816b))) (q (q (w 0x2463ca80910f0a 0x38422e84d90469 0x10c3c283310f0e 0x562021c72b0132) (w 0x2d63768785082e 0x1bb4021809107aa 0x1e200dc7950036 0x1e143ca841707ba)) (q (w 0x5f2021c795016a 0x10a03cc31708fa 0xe5c3ca409194fe 0x6c0218a870812) (w 0x210200dc0910f2e 0x106c17484d901f6 0x24612386ec8087 0x2d62b8840d1249)))))) (q (q (q (q (q (w 0x1e343c787810085 0x2ac04e80b5007e 0x1d2a021c27709b2 0x9dc0708043157a) (w 0x1cac11a809108ba 0x24644782ce8087 0x1e5400d80430f0d 0x213c2a8889a8087)) (q (w 0x29c14140b984ea 0x251c0de8c1c817b 0x31e13981c70572 0x2065c28b0001) (w 0x8fc00040cf847a 0x3be0b7800081c7 0x5da07dc21b049d 0xa3c00041218436))) (q (q (w 0x55e14380008297 0x20acca370001 0x86c5cb41679422 0x5d610d8c2282df) (w 0x2dc20bbc21b0d45 0x86c2ba417d8436 0x65e10d82e682ff 0x5aa0dec21b07d5)) (q (w 0x86c128416b8436 0x1f610d807c8383 0x20e3c21b1179 0x86c2f4423d9326) (w 0x92e10d84f0847f 0x35a0ebc21b03ad 0x3400040d78436 0x60d58000801b)))) (q (q (q (w 0x26820d5c21b0715 0x7c10dc3990aa6 0xfc3ee40218042 0x264112424d8fc6) (w 0x134c30c8c6e849f 0x93400187ec84a3 0xf4c1c08298850f 0xa3e2a788ee8517)) (q (w 0x256460884d0129 0x16b214cccab1055 0x13ea167c57f08fa 0x986130891d165a) (w 0xbe201dc0030075 0x223c3c142e788f2 0x1dec25542e99182 0x2ec18742ef8d8e))) (q (q (w 0xcac28240bb818a 0x31613b858d128e 0xbe601f84e50fd9 0x1512193ca2d1159) (w 0x262a12cc9c904b2 0x105c05182770726 0xdd60df8566868f 0x1c821c5c86d0e81)) (q (w 0x107c310438d994a 0xe0c0da43938502 0x11408b41b5870a 0x45e15585ae808b) (w 0xe0e2bc85a91865 0x1caa144c03b0511 0x70c2c5854f176a 0xe6e519872a872f))))) (q (q (q (q (w 0x76c05283970c4a 0x243413e82b50d3a 0x180432687810f1e 0x12f4356884d0d6a) (w 0xa242b386ab1096 0xe5e2998288814b 0x1be037836100e9 0x1d660d84f30ea5)) (q (w 0x104c1fb4361863e 0x22b4086837d0ae2 0x14c032806f06c2 0x28cc4c28b0503fe) (w 0x1b5c0ed81f70536 0x51446a82b50e56 0xe5c3cb85c105fa 0x9f454787891106))) (q (q (w 0x212c44b80a50dda 0x1aac359864d0bde 0x1e3c14485670d6a 0x14e386838f0f02) (w 0x1c2418080931835 0x11c430f40658ea6 0x22c404406f88d2 0xd242398aeb0756)) (q (w 0xc04032821104ca 0x22e1e983810e92 0x1e5a052c5c11609 0x1aac4348c47095e) (w 0x22c3c382890ace 0x1e5a132c43b03ef 0x239c4c1856d187e 0x159c356884d0452)))) (q (q (q (w 0x10243a9805308a2 0xcc144826503ee 0x1e1a0fbc08b0f0e 0x1d2132c08b072e) (w 0x9943cb81f706de 0x1bb444286d680eb 0x14c39581410286 0x180403a84a108a2)) (q (w 0x22c3c385670d6a 0x170417e81f70422 0x1d4a03ac2650f2e 0x1e5c2e085b30a4a) (w 0xa6c0298451103e 0x1bb40198229056a 0x159c35a864d07c2 0x14e045878700ea))) (q (q (w 0x8e441e81cd0135 0x14941a9834d014a 0x1e5c2e0857707fa 0x22c3a9870904ca) (w 0x492029c0530876 0x1e242b386b3112e 0x745f7407580a6 0x10341858815077a)) (q (w 0x1e3c25e848b158a 0x1ad430082890f02 0x1acc44b86ab1096 0x1d402987890ace) (w 0x7602987891122 0x7600e80e30dd9 0x1d6456836303f5 0x28cc2ec81db0c52))))))) (q (q (q (q (q (q (w 0x2f4415a8ac5016a 0x117413b8acd018e 0xa243c0878f0e56 0x213435a85e70c9a) (w 0x159c35988970d5a 0x7600e80530f12 0x114428080750919 0x184c31485d302d2)) (q (w 0xae41508c050bb2 0x1acc3268897056a 0x1e1c3c0878f0d6a 0x14c3c4841f003a) (w 0x288c5c280b10ace 0x1bb420f82770726 0x2a9402987890316 0x16342a885710e56))) (q (q (w 0x1e2420f8b4f04e2 0x306a03ac27700a6 0x2ae423f847d162a 0x1e1c1c083d70192) (w 0xfe40d2408b803a 0x9dc4a388e70cae 0x26e0ed8627050a 0x2ac3c684db02d1)) (q (w 0x15b44388223146a 0x1144309809b0aa2 0x1e043c78285130a 0xae40ed829b0f2e) (w 0x1e240638b0104ee 0x225c04586ed0736 0x159c35a86b30c9a 0x1d43868aa51182)))) (q (q (q (w 0xc9a03ac0530f2e 0x106c20681c3145e 0x260c4a38a0d11aa 0x1ad4326856f04ee) (w 0x1acc44b86ab10d2 0x1e043c7808b8ace 0x1d603a80530f12 0x1d4a04dc4451529)) (q (w 0x62e00282df001a 0x12cc06582ab1469 0xc6c518810f02ce 0x11f42ef823d0316) (w 0x1d2418b83110afe 0x1e1c0ac80d30702 0x1943c340cb803a 0x1d40658065803a))) (q (q (w 0x1e2439583750f2e 0x1d63c7878100a6 0x1d603a843300c9 0x225c0a78341151d) (w 0x2a6c35a86b30c9a 0x107c2c685710ace 0x1e0403a870d0452 0x16ec2c380530f12)) (q (w 0x1e54223821280eb 0x32e00e878700ea 0x1e3c069c3750e55 0x14c3c4814f8f02) (w 0x2eea065c0cb0f2e 0x3a20acc213142e 0x15c02885e70c7e 0x159c50e8b910d6a))))) (q (q (q (q (w 0x59e13a80a710a2 0x1e040b381590f2d 0x1d43ca801d0f0e 0x14c3c480cb0e1a) (w 0x141c0008b9880a7 0x1e54384875300ca 0x2029c05300ea 0x15ec319859b02d6)) (q (w 0x141c5cc84b10862 0x1e54384875300ca 0x14c37683d700ea 0x1e4a000c01d0f0e) (w 0x3d200ec00114e6 0x1e4c00e801b07aa 0x23fc39540538002 0x8a420480530f2a))) (q (q (w 0x1e243a483ad0876 0x7400087930036 0x20e41988a5e80cb 0xa9423982bf1502) (w 0x19422884770e56 0x1e243ca83d50702 0x1e4c029801d0036 0xac07a401d8002)) (q (w 0x17242508373028e 0x121c00e878701f2 0x1cac000879307be 0x1bb42e485d68057) (w 0x2bb400087930056 0xae000879307be 0x1e54114815101e9 0x1cac01584390876)))) (q (q (q (w 0x43c9848707be 0x2eea015c01d0f0e 0x16dc3a481650a56 0xac3c4804312ea) (w 0x8d2029c0010f26 0x1e5c0008793063a 0x14e015878900a6 0x743c388e90221)) (q (w 0x10c029870d088e 0x43c9802b0f12 0xac3c480430b86 0x150a015c0010f26) (w 0x23a45dd834f06b2 0x1e4c2e1802b0a0e 0x743c381110002 0x10c57d8788803b))) (q (q (w 0x172400e80010f26 0x1e4c00e80430f12 0x170c47440018002 0x1b34469832c803b) (w 0x1caa015cc851072 0x2ab4134856d0552 0x141c0a7878916c6 0xae3c9802b0f2a)) (q (w 0x6e590801b0f11 0x6c3c38377105d 0x19bc2b38793003a 0x14e000878511a6) (w 0x1b343ca8c851071 0x34c3c9406580a6 0x7403ac78f0f02 0x211c0a540cb80ca)))))) (q (q (q (q (q (w 0x16845f6855104d2 0x1e2447e8b6281a7 0x14c32480650196 0x2d94546879480a7) (w 0x159c35988970f2e 0x196000878500a6 0x11fc23e85131835 0x10c0d780f710e6)) (q (w 0x43a480650f26 0x1e4a029c0530f2e 0x1e242648b210ea6 0x2bc664406580a6) (w 0x2bc131873e8197 0x1e4a07ac84d04ee 0x43c28031048e 0x1e4c0a7c2950297))) (q (q (w 0x1e2403287870062 0x14e000878500a6 0x13cc2e0870b1835 0xc43c38a7d0a4a) (w 0xfc3c980010f0a 0x1e3401f802a80cb 0xdc3c2402b80a6 0xd1c55240378002)) (q (w 0x1e5401b878882b3 0xac3cb8b6500ca 0x14c3c6803f0f26 0x1e4c0ac800c8057) (w 0x1e540008785007e 0x267c5b28796806f 0x6e2029c02b006e 0x306c25886bd125e)))) (q (q (q (w 0xbb43a4850b0a12 0x5f2032c4b109a2 0xbc38f800d16ba 0x403284bf0982) (w 0xf6c55c40658962 0x1ab42f380f482cb 0x12920b3c5670d6a 0xf6c0a084a30a7e)) (q (w 0x5ac07a86ec82d7 0x159c35a86ad0bce 0xac22881730e1a 0x43c2803f0f26) (w 0x19603280530f12 0x86a07ac17f16c5 0x12fc26082cd02ba 0x3d43ca416b815e))) (q (q (w 0xffc029878900ca 0x6e00e801a80a7 0x2cc5838553034d 0x6c2708792803b) (w 0x1e2200dc0530f1a 0x1e1c01580311122 0xae00087850036 0x1e243c2814f0f0d)) (q (w 0x3dc01587930086 0xea00dc0010036 0x185c11a402b8c2e 0x1e1459087870076) (w 0x1d4a029c70d0002 0x1e4c386817307fe 0x196000878500a6 0x1e4c0188a7d0f0d))))) (q (q (q (q (w 0x306c000878500a6 0x1943ca843d085a 0x14c3c987530036 0x26c413b80e280a7) (w 0x1e4a032c01b0812 0x11043ca80651642 0xb9a032c0530036 0x10fc2178c1b0b82)) (q (w 0x1e5c0a083db0036 0x14c0a5878700ca 0x1bb40db83fe80cb 0x1e1420484410f2a) (w 0x1e4c563801b0002 0x1e12029c05300ca 0x14c3c38001052a 0x14e0298b2100ca))) (q (q (w 0x14c2c380370f11 0x161c02187930ea6 0x96201bc0530f12 0x242c28381570a5a) (w 0x1e542bc87490b6e 0xcfc0ab4043806e 0xd742dc890b0a0e 0x159c35988970922)) (q (w 0x10243a480430f26 0x15e402987890036 0x2862021c0370f2a 0x114415a80658536) (w 0x1f4c174848b0c8e 0x43c280b304ea 0x112450b8c1a81c7 0x10c071870d086a)))) (q (q (q (w 0x14c3c4801b0812 0xdc01d87870f2a 0x1e2200dc0010f0a 0x6c3cb805300ea) (w 0x10c14687d48087 0x1e5400080530f12 0x600d8797006e 0x600089670085)) (q (w 0x6e1a082770109 0x1e2c38484dd052d 0x10f446240018002 0x10e272824c806f) (w 0x1aa2029c2930339 0x5dc379407588e6 0x18c08840859716 0x1edc2ed846480c7))) (q (q (w 0x3d6067800081c7 0x48c00680cf0ced 0x289a067c29b0c82 0x1fda07bc28507f2) (w 0x1f9a001c7e70006 0x313a088c82d1302 0x25520a5c37704ee 0x154371414f85d2)) (q (w 0x91400040558156 0x1d520bbc2f902af 0x171c0f587f704d2 0x5f639a81770fe6) (w 0x15340bfc1f113a1 0x2d8c13d836b0e6a 0x7ac28387f702fa 0x5f60bb87f30b8e)))))))) (q (q (q (q (q (q (q (w 0x1f8a077c0ef0001 0x276c0cd418b8392 0x18620d3c03f1002 0x323a0dbc5af116e) (w 0xfc40081a70962 0xa7c0fa8626834f 0x284c3a782b50572 0x139c0be87ea8387)) (q (w 0x2f40ed86a682fb 0xd432685e7056a 0x28745c888d50d6a 0x72605382750ace) (w 0x5c35b82f50ba1 0xda00bc0eb01da 0x6fc39940378b8e 0x35427b40eb8fbe))) (q (q (w 0x3b62e08b3a81ab 0x27320f5c5370a85 0xb720fbc775007e 0x3114162415b82b6) (w 0x84632f82c503ee 0x159c356884d01a9 0xb2c51889970cf6 0x84416288b309fe)) (q (w 0x84e272815681ab 0x1dd410dc03f0d1a 0xb1206ac2c501aa 0x35606a821102b6) (w 0x35410884b50459 0x84c3ba415b858a 0xb1406a897b02b6 0x311206ac211096a)))) (q (q (q (w 0x7dc33d80d511be 0x19ec06a88df0cbe 0x354165889282b7 0x55a0fbc67b13ee) (w 0xc6c0fb86a909d6 0x197c0ad8315061e 0x19ec06a82cb1126 0x56e009815a83ef)) (q (w 0xa1a108c479054d 0x1704136422985d6 0x42e068810a845b 0xea049c30d0125) (w 0x17041ab423d951a 0x9662778692848b 0x252131c4ef1489 0x1c189409584ee))) (q (q (w 0x9962b78a0c800f 0x6aa02fc13f00bd 0x2b401041ab8b72 0x2b610080008043) (w 0x2100c2050001 0x90c00041fd83fa 0x60e0c18000840b 0x20c2c1850001)) (q (w 0x5b400041898312 0x5c60b8800082db 0x20c3c1870001 0x64c0c84001833e) (w 0x4860c981208323 0x3ea0cfc193040d 0x10344f340fb8326 0x81e07784c28327))))) (q (q (q (q (w 0x12fc26181d30241 0x159c2a8859283a7 0x57427f824390e2 0xb2c06a84c3097e) (w 0x27da0fbc9f703ee 0x74c26f4207840e 0x293416384d083a7 0x9b633f82cb0a4a)) (q (w 0x9c62b386af0115 0xfc34681d302ad 0xb2c06a81f70f9a 0x7de10d87cc83a7) (w 0xb2c06a84ed040d 0x206ac1f703a6 0x81e10081d38312 0x86e4718659099d))) (q (q (w 0x9ee0c3818f1049 0x9f6056816d0001 0x1fd43a1820500fd 0x13b460482f3105a) (w 0x9ec47184cf0436 0x1544127809680ff 0x5740b885a301aa 0x1aac00085e710d2)) (q (w 0x26fc2b381f10d6a 0x3411d829b04be 0x134c28d8c09105a 0x316413e81b9042a) (w 0x204bc7790962 0x9543a1817102fe 0x25e604882d012e 0x36407883a10e05)))) (q (q (q (w 0x114447b417f8096 0x92c43487e50b4e 0x159c50e88030d56 0x20843e7870306ea) (w 0x5fc1028743054a 0xd5449e80970096 0x12c441684d30a36 0x86c276800d1812)) (q (w 0x322204bc8e3099e 0x72450e86b5003e 0x7e05382750ace 0x62403fc07f012d) (w 0x1f3c410801e812f 0x2b40fe81b882ff 0x7c620b8b4e8393 0x6063f982e50301))) (q (q (w 0x7f641482770531 0x1ca203ac47700e9 0x3441d7421b8b72 0x1f8c125c38105ae) (w 0x2102127c30d14d6 0x9c090425598ce 0x1424262833b03a2 0x44c06a402786de)) (q (w 0x44e0c6818f0372 0xecc03e80330451 0x88c01181688067 0x1874137820b1046) (w 0xa940f740238c22 0x2741068224831b 0x74626e87fa831f 0xefa112cac315a9)))))) (q (q (q (q (q (w 0x1332114c4b102e2 0xe04112425f85b6 0x6360c68736844b 0x134a137c26f153d) (w 0xcac12c427b8312 0x24007815a84fb 0x29841f683ce82b7 0xd442a5428585ee)) (q (w 0x61462c42878a56 0x4400a80d4830b 0x1a445ce400b8016 0x155c0e484bf132e) (w 0x56c4548ab104ba 0x1522008c5070b0e 0x5629b85f1033e 0x4820adc4b90ac1))) (q (q (w 0x2b42a6425d805e 0x3bc26342898a16 0x11e410e8b5881df 0x2be428480ee843b) (w 0x20f40e681e681df 0xdac5aa41e78a4a 0xdbc2888548851b 0x10dc16a8026852b)) (q (w 0x1b6400540278aae 0xa5e1e986c70586 0x5b4153c50b159d 0x14540b684c0857f) (w 0x5a430986948587 0x26ec22889d2858b 0x6a414483b50fa6 0x285c0058b1d065e)))) (q (q (q (w 0x15e42dc8b651186 0x1e42cf8231175a 0xb1c27087ec858f 0x2eb40ac84cf0076) (w 0x159410283ed01ea 0xb1c27087dc858f 0xb2e1af8344858f 0x1c8a163c2c71259)) (q (w 0x1c6a0bfc70302fe 0xc1c00540a98152 0xb6e286800a85af 0x48a062c2c50189) (w 0x13841bc41238536 0x941188244858b 0xb1c16282c70b3e 0x76447801c804b))) (q (q (w 0x2c23e843502b5 0x16e450b821b185a 0x9bc12c809482b7 0x184c0b482428437) (w 0x31c5198c0504b2 0x1934356884d0bce 0x208a0b4c5670d6a 0x5a40d28573018a)) (q (w 0x7ec1b3821b0156 0xad40ed80230c56 0x31c359889711aa 0x1934356884d0bce) (w 0x8e13b85670d6a 0x4c004800f01a9 0x3e1158b648013 0x4e01281891811))))) (q (q (q (q (w 0x16e416781b70015 0x19344718579142e 0x9429285670d6a 0x295c1e3823a82d3) (w 0x69657a84d310ae 0x5a40c48205019e 0x5a601285250026 0x9ea0dbca4111c5)) (q (w 0x4c0db8981034e 0x94292800902d2 0xd0c00786c082d3 0x30aa0d3c0250076) (w 0x28c0ac820509ce 0x66a051c1a7082e 0x4e0b480a30026 0x79c298836f0015))) (q (q (w 0x170423c8aff0aae 0x2b414a40a389e6 0x155c2d681170422 0x1704292818909a6) (w 0x2401280130062 0x30243e1401381ea 0x4e00980250312 0x2a52012cc2918f1)) (q (w 0x198c0054031827e 0x19520acc5590afe 0x54e4f6815307f2 0x9620b4c88f0721) (w 0x196c2c7419b8652 0x69e20b884d1316 0xb5a009c4ed0025 0x11e42e08a3f011a)))) (q (q (q (w 0x16c42bf800a811b 0x6de23c85c1014a 0x7c44c58a0b0335 0x66e13b884d082e) (w 0x2a07bc29d01ed 0x14942e084f30e16 0x84602c8bd883e3 0x285c22684310015)) (q (w 0xcf4005421b83ba 0x90e27380228463 0x8ea137c0d1021d 0x1f2429582151566) (w 0x24fa14ac0090b6a 0x2414a855b0306 0x139c01186408307 0x86c2cf84cf125a))) (q (q (w 0xecc15680130ba6 0x48c52b40238012 0x14940c484d300fe 0x24009821b0046) (w 0x724143402381ea 0x87429585ad0b02 0x17041e983810247 0x2405142878012)) (q (w 0x48a143c2870147 0x8c2e083d30146 0x13b400480130702 0x2c0ee80128047) (w 0x48e011847f08fa 0x9b214acaf91451 0xf04179810b057a 0x1114267818915ea))))))) (q (q (q (q (q (q (w 0x2c009820502fe 0x48c2cf847f08fa 0x3bc471426d8046 0x11f400580130246) (w 0x3be136802308fe 0x300a091c0c30c81 0x4c10286410126 0x8c23f847d0016)) (q (w 0xab4077859f0486 0x24c3fc40ef8766 0x4c077892d09ce 0x11fc23e800b08f2) (w 0x13b4011c0f50046 0x9b60c48af481df 0xaf607782050e09 0xab41ba82050dcd))) (q (q (w 0xaf615e814d0766 0x141c162c2c314d9 0x20b42588a510456 0xb1e00488d70f76) (w 0x3a41bd83030731 0xd42f3888f0042 0x287435a86ad037e 0xb1c2b385cb1722)) (q (w 0xecc15680ef1302 0x1b92010c2bd015e 0x179c4478be7040a 0xaf62b386b50d5a) (w 0x5ae28384b102d5 0x6a42f382c7911e 0x7c35a86ad13d2 0x26040bf85670b96)))) (q (q (q (w 0xecc15682bd01f2 0x1ec407540218042 0x8407787e70ace 0x117c0e187268043) (w 0xd940e1830a81d7 0x2ec098417f88aa 0x294406180291252 0x2428684b115a6)) (q (w 0xa45ce8ad28053 0x1ce41158b990a0e 0x55c10287008053 0x30e10582408177) (w 0x192c35888970031 0xfc39d40198c92 0x70e07886e68353 0x9cc46382311159))) (q (q (w 0x179c141423184d2 0x322c11842418c9a 0x32840ec826904d6 0x12c416242318012) (w 0x2762141c0090a0e 0x2394113880d059a 0xaf646080af104e 0x2752162c2b50c8e)) (q (w 0x123c02c868b03f6 0x2a141af862b106a 0x9cc60f88ad0c3a 0x20744fc80c3058a) (w 0x222a061c0af0f96 0x7ee22f835f0a3a 0x105420580c30175 0x30e004815b1056))))) (q (q (q (q (w 0x166c53685570585 0x24494880d0a0e 0x1b4418288ec859f 0x244c0ef86671116) (w 0x2bc3a084630032 0xa8c3e5881d0176 0x24061815b1056 0x774190401982ae)) (q (w 0x8da05dc009089a 0x329c139874f17c6 0x117c1af867d0c9e 0x1f2c40e862f0852) (w 0x9cc13580e68187 0x225c15a82b71556 0x237436886cf0c9a 0x77c17840e788aa))) (q (q (w 0x222c139826b046f 0x118c15281a313f6 0x15b441942d78e82 0x141c3a081a31256) (w 0x2ec41584dd101a 0x20ac184836505ae 0x102400c87e30176 0x7644fc80e685af)) (q (w 0x20ac40e84dd059e 0x18e42ad40e78176 0x20ac0d18833197a 0x93c33587410012) (w 0x62409486a90a1a 0x30c1f780e7102e 0x102405d882b05ae 0x643f1811b0b0e)))) (q (q (q (w 0x3294415401982ae 0x39e39080bb0187 0x193430085e714e9 0x2fc19b81f6849f) (w 0x39c3f140bf8702 0x6420487210832 0x6bc23e82da8033 0x39e0048a1710e6)) (q (w 0x89200cc1570031 0x22ba06bc1c701ae 0xecc0d7c7010192 0x71e3f183810e42) (w 0x2c0403685d50c95 0x1b6004829b0556 0x11f440b82950361 0xfe442c42cf88fe))) (q (q (w 0x36c2ff8897020a 0x82411188550c6e 0x1b40fb81870476 0xb3c04c83a70182) (w 0x114419083c30496 0x20a413b87cb103a 0x95c533406d8e82 0x36c1ca896a8183)) (q (w 0x225c1fc89870182 0x2c04324864b0d62 0xcf45db40c184ee 0x61e53082850306) (w 0x205c068810f0361 0x42f38bd281a3 0x2b410480f70d16 0x60c01e80450376)))))) (q (q (q (q (q (w 0x19ac5308187008e 0xa6c150829d01a2 0x121c3a0806d0182 0x106c13b87cb103a) (w 0x3e439087e3081a 0x20a420b841f038e 0x6c2000c4090032 0x89402281d705aa)) (q (w 0x11fc085866b15aa 0x1e440b80f90642 0xf45758a5c807b 0x1d0400080c10536) (w 0x103420d87cb103a 0x71c3f183810e42 0x20a420b841f1056 0x692000c4090032))) (q (q (w 0x2074060829b0312 0x43a085250f96 0x106c204882b038e 0x20a420f8417081a) (w 0x21ac3a040018032 0x55c00c88290002 0x1c743db89388003 0x1a2c1af84610c02)) (q (w 0xa7415080f7115a 0x3e407d40198182 0x29f404986a8807b 0xecc01e81ae808f) (w 0xf63f187210702 0x2adc0af8b170031 0xecc156886b00ba 0x98c04a406d87aa)))) (q (q (q (w 0xd7c2fc815f02c6 0x1745fb81050dc6 0x114404c806d0e5e 0x2413b83ad150e) (w 0x106c206803d0086 0x10240008417083e 0x1b627c87048087 0x1b4435840f0dcd)) (q (w 0x2c940c58a87121e 0x105c20f803d0086 0xf600084090766 0xd7c3278a4f13f5) (w 0x27ea021c62f0852 0xc241b2888b046e 0x11c406406d854a 0x102405d409389d6))) (q (q (w 0x24a068c03d1052 0x9ac036804307de 0x20ac23181a304e6 0x1f2c40e803d01a2) (w 0x1d040008817071e 0x193430080e28087 0x24e272800080db 0x2e6440640438086)) (q (w 0x1b8c468815d01a3 0x21f4053827500ba 0xf441480010086 0x203446082c68087) (w 0x2bc4b084eb0bf2 0x20a402187e3102e 0x34a071c001007a 0x2ff4415868501d6))))) (q (q (q (q (w 0x192c5b2850708ae 0x17fc40688c110d2 0x258427585f90bee 0x102c3e5881d0812) (w 0x106439080af082a 0x20a402187e301c6 0x21f2021c001007a 0x2c444578aeb017e)) (q (w 0x10241d987e30702 0x34e02187010002 0x1b8428d81f91299 0x9a4018870716ba) (w 0xbc0d182dd0242 0x2d942838ad31056 0x13ac40684b11732 0x1d0404c838f1052))) (q (q (w 0x1c0401e80010812 0x34c20c87210086 0x199c09f80288063 0x3ac555851b0dc2) (w 0x1a0c365870716ba 0x267416e81210c8e 0x57441582cd005e 0x2e645b2850715a6)) (q (w 0x1024275880d0962 0x20a43e5881d0002 0xe3c0218701007a 0xc406984190e42) (w 0x7b2014c093102e 0x102c20c871b0462 0x204c2e184150f82 0xfc20480e71036)))) (q (q (q (w 0xf440c8a73049a 0x12fa014c029007e 0x2ac42ab899704ba 0x42728028805f) (w 0x2a1c57580d68003 0xa601f838107aa 0xbe2e18507005d 0x1cda018cb210fb1)) (q (w 0x2c84228827719be 0x2c844878804807b 0x2a1c04c83d5007a 0x85c0188009075a) (w 0xf601789bc8063 0x312021c03f03c5 0x10c0ab409385a6 0x269a021cb210002))) (q (q (w 0x143c3fc85950aae 0xf62e1803d09d6 0x9842e38127052d 0xcac03740c5972a) (w 0x1d0415282d914c6 0x15bc13b87cb103a 0x200406287e280df 0x1ba069c0010086)) (q (w 0x34c41480430002 0x2bfa037c0430236 0x170410e836f02b2 0x11e4069c4af01da) (w 0xe04204806f1056 0x10c40087e307a6 0x11e4143406f8002 0x8bc39f40d79056))))))))) (q (q (q (q (q (q (q (q (w 0x41437185f902ba 0x20345b1850704d2 0x1c04057805d09d6 0x265403540e38b8e) (w 0xc940a1820100ea 0x1c0405780cb0dc2 0x205c0c28ca081cf 0xaf413484dd191a)) (q (w 0x4440680e70bf2 0xe3c38085c701c6 0x200420480e38012 0x3ae021806f0002) (w 0x89c0e2882704c5 0x2f0423886471182 0x1f2c3a0829905b2 0x9dc2cf8701015e))) (q (q (w 0x20a403784210822 0x305a075c04301d6 0x1cfc406815d059a 0x20a413b84dd0dc6) (w 0x28c40b815b048a 0x1b842e680cb0bf2 0x11e438080af0472 0x1bc075882b0012)) (q (w 0x10c00088010812 0x12941b7807480df 0xaa2051c5c705de 0x114423c882b0ade) (w 0x28c41482770e82 0x592075c3db0282 0xdac1b786a9070e 0xf6c0a080eb0946)))) (q (q (q (w 0x4400806f01d7 0xa62037c0430812 0x29c13a845108f2 0x7207bc7210e02) (w 0x17e440685c71182 0x108c4b084eb1052 0x440083d30fc6 0x1bc3908701014e)) (q (w 0x4ac005401d8086 0x3ee2e383070dba 0xf2c32480d901f9 0x29c13a87411782) (w 0x440080f70e02 0x1c8421187e30702 0x20aa07ec04300de 0xe0402e80fd01a6))) (q (q (w 0x3ec41484230fc6 0x3dc3808721003a 0x10c000880100de 0x301c185401d8812) (w 0x7f415284711136 0x3f402b80510e82 0x10943f182871056 0x3ec41484230826)) (q (w 0x29c13a87cb103a 0x1bc07b87210e02 0x102402180011002 0x191c5e0401d803a) (w 0x34e13a8829057a 0x20ac0d9829b0589 0x108c414874101a6 0x9d400e83d30fc6))))) (q (q (q (q (w 0x200403787210e02 0x7aa00ec0430002 0x1f8c5ca891d017e 0x28c24c84770b8e) (w 0xf6c07d80750a1a 0x5740b180d0817f 0x1b840fc8015114a 0x5bc05f82050166)) (q (w 0x1d042868037054a 0x11dc03a81450932 0x9d407d80a30b8e 0x562cf83db0e42) (w 0x200400e806f0812 0x2da01bc0010086 0x4ec01c85a70696 0x474322860d10d2))) (q (q (w 0x1bc45b080a10162 0x20742288741054a 0x109400e80f904ea 0x1bc39080371052) (w 0x1f8c00e85d30086 0x1c8401b88290846 0x1e201bc04300de 0x12bc1b7800b09e6)) (q (w 0xdc415803981da 0x10c400801d07b6 0xa2a000c4090002 0x122200ec47308ee) (w 0x2ea01bc077026a 0x2f92021ca1712ee 0x2f415a848b083a 0x1804460864b0d16)))) (q (q (q (w 0x1be13a85f90bfe 0x3a410680870c11 0x3fc082803500ae 0x29c13a885100de) (w 0x122c228821a80ef 0x18041c9868b1052 0x21e00480010bf2 0x122c20e82cb06fd)) (q (w 0x90449c82b48143 0x1774050868b0c9a 0xd402b874101b6 0x20ac04380ff020a) (w 0x207400083b300ee 0xd605382750f96 0xb14415845100c9 0x41d980770916))) (q (q (w 0x9d444f87cb103a 0xd43f189811052 0xd640087010e42 0x1242032c4470175) (w 0x192c345848b0036 0x17e42ff8601109a 0x77c06d82108037 0x180415b80ff020a)) (q (w 0x9cc119868b0c9a 0x68c1528463171a 0x1de3e580010e82 0x8444c2896b0205) (w 0x1934300891303be 0x9cc13582330d16 0x68c1528463171a 0x1dc055809d0e82)))))) (q (q (q (q (q (w 0x20043e5881d0002 0x122c099874080ef 0x3fc32386831602 0x1f2c00d82770c42) (w 0x4cc12d40a18002 0xb2c0c980c1130e 0x28e00d848b1496 0xa8410889390205)) (q (w 0x213458082b91436 0x28c34586830c9a 0x284055809d0e82 0x56c41482770036) (w 0x207400080771056 0xd400488010f96 0x1bc41540358e02 0x402e8105010e))) (q (q (w 0x200401a87cb103a 0x30a037c701014e 0x1bc39040778086 0xd7c0bf882a80df) (w 0x20a42488065010f 0x180400d864b0d16 0x1740f481050bfe 0x1c043e5881d0002)) (q (w 0x28603780351002 0x5fa058ca491719 0x2494362835f0c9a 0x9dc2b78983124e) (w 0x1a2c06f806c816f 0x2f52036cb8d0162 0x19342ed80b19466 0x28c501868b01be)))) (q (q (q (w 0x194414801b04ee 0x1743a0806d1056 0x2743e5881d0002 0x1c0403780a10156) (w 0x21a00dc0351002 0x1a2c13484911186 0x180440682e90c96 0x13ac0f485f90bfe)) (q (w 0x2bc3e5881d12c2 0x6c3f189811052 0xd440087010002 0xd600481b88037) (w 0xaaa032c0091251 0x24164406f8012 0x2860048a6c810f 0x3282051c0091979))) (q (q (w 0x2461640ab8012 0x23e004808e8177 0x158205ec0090899 0x2402f40bf8012) (w 0x306004811680bf 0x5a068c0090705 0x240ad40178012 0x36e00481c881a7)) (q (w 0x79a06fc0090225 0x3dc1e540098012 0xe041e9891d047e 0x1f8a076c01b0fc6) (w 0x7407d40fd92b2 0x1b8207fc3d30872 0xdac065854d0402 0x4415e877b0bf2))))) (q (q (q (q (w 0x171c28380ff0fc6 0x1d02081c7010036 0x9d4000810b91fe 0x6c06b810f8e42) (w 0x40c41480fd01af 0x1c8413a87010002 0x5740e98c5c8207 0x12c2e682270402)) (q (w 0xb4433489e10bce 0x9d438080a713be 0x3b406b88288227 0x40c40681130fc6) (w 0x4206bc0010e42 0x3b622080c50b8e 0x10ec137801d14b9 0x3f400d838107a6))) (q (q (w 0x6c00080ed1052 0x39a00ec0d70e02 0x1f8c05782d1135a 0x6c3808001018a) (w 0xe4085882a81cf 0x6c00083d30876 0x3b641480fd04ee 0x35c00e880d01ce)) (q (w 0x17e200ec7010002 0x1f8c06bc96105d2 0x10e407b80fa81cf 0xa3207bc01b07a6) (w 0x6dc03781470406 0xe414b84370566 0x20a4087882b0b82 0x9d407383d301ee)))) (q (q (q (w 0x6c0008721014e 0x1f8a00ec701003a 0x6c22080c501c6 0x400e80ed003a) (w 0x23c0fb401b8e02 0x74066825e803b 0x3e45888337008e 0x20aa00ec3810766)) (q (w 0xf6c0468439002a 0x1dc39040398036 0x9e41af810c808f 0x191c150811f091a) (w 0xe4c05c860b112e 0x73203bc275032a 0xdc403785a90b56 0x12043fe8149008a))) (q (q (w 0xc7c10280770132 0xe3441583210e82 0x2b5422880471052 0xe0458888b90ba6) (w 0x1f2c40e80010766 0x6c078872101f2 0x81400d40479002 0x1409084c680ef)) (q (w 0x85419a86510322 0x6c037803513ea 0x165b285070b72 0x10419788cb0d51) (w 0xac2020c07b0102 0x7e41b4805b006e 0x41c0848040806f 0x16ac02282f68083))))))) (q (q (q (q (q (q (w 0x157c2ae8ab9079a 0xcd419784c50356 0x285c07880790016 0x1044618b650a0e) (w 0x7540e780370dc2 0x1d040b780050396 0x30c50b8b651186 0x203444f801b01e2)) (q (w 0xba42f6864709d6 0x9d4400800100ee 0x1c8402387e30166 0xde0b98828800b) (w 0x1c8402387e3000a 0x20040618720800b 0x10c0078a588083 0x10603b80050082))) (q (q (w 0x1400ec01d14b1 0x1f8a002c01b00ee 0x104414800502e6 0x23fc41440058e42) (w 0x251401c87411056 0x1439082750002 0x67a01cc01b01e2 0x15642cb81cb02de)) (q (w 0xdac587876d0a92 0x10f43bd8075074a 0x234283882b002a 0x3c400283db0b8e) (w 0x1dc275880d0036 0x1c8401c87e3006e 0x147c04888ac800b 0x9ac0fd854f0d06)))) (q (q (q (w 0x17d4245823304e6 0x118c0d182a50666 0x288c0af81a6802b 0xdc32380b0806f) (w 0x1da01bc2770d2e 0x32d201cc81709ca 0x1da020c80d0a0e 0x7400d404389d6)) (q (w 0x2d7200ec0770072 0x2b4c050812f0e3e 0x2e64283804114a2 0x20a4134851b0456) (w 0xa9443581a30466 0x10640684b108c6 0xdc1a3868302a5 0x104415800f1052))) (q (q (w 0x20343f1881d0f96 0x74021880d14fa 0x200401c80050002 0x316a007c74100ee) (w 0x6c00780eb009e 0x1b9a002c039000a 0x27140bf400f802a 0x2bc13a814e802b)) (q (w 0x6842ff86ea8037 0x256410b401d8c6e 0x3e00786f2806f 0x1f0440d80b71031) (w 0x7a400a81048073 0xe200ac35f00ba 0x242401f804189ca 0x55c1d982ad07aa))))) (q (q (q (q (w 0x1b14326835a8087 0x85c2b782770b1a 0xf544848043100a 0x544d240439642) (w 0x1f043ee80af002b 0x17400a404780ba 0x13e0578732802b 0x542fc81690f61)) (q (w 0x1740d1804f020a 0x53a027c7d504d2 0x9a402787e7015e 0xab40ab805d0faa) (w 0x11a027c3b30086 0xab4027811109ca 0x10c0ab803f0766 0x32c1b68542808f))) (q (q (w 0xba400585f90a5e 0x9a40328449086a 0x170c3ea8507007a 0x1f6402e801b0e2e) (w 0x5d401bc0371642 0x2c8402180470fb2 0x2424079403d82ae 0x3c59086f707aa)) (q (w 0x1bf437d87050dee 0xfc590803d029a 0xf60e887f8801f 0x3c01f890907b2) (w 0x11e53980048087 0xfc00081c10081 0x140ab8047000a 0x140ab803f16fa)))) (q (q (q (w 0x27403687328083 0x2b9c02e8015015e 0x40ab800f0382 0x3c28c80050082) (w 0x56000800502ae 0x19345e084e50e75 0x85c13b89830d8a 0x1401f8001008e)) (q (w 0x10600a800502ae 0xe3c002843b0061 0x29c00e877c8063 0xc40148725092a) (w 0xa5c3ad8163042e 0x2014408805d0b92 0x140ab800f0082 0x1cca00ec0150002))) (q (q (w 0x1b143268bc112b2 0x10c10b82771306 0x3c00a801d0a32 0x3314000800502ae) (w 0x3e002803f02ae 0x563ee89811031 0x9a404280d710f5 0x29fc01f87d501a6)) (q (w 0x139400a401d82ae 0x29fc01f801d002b 0x17400d401d82ae 0xfc069887b12d2) (w 0x3c00e815714fe 0x55c00a8001000a 0x140078a7f007e 0x5d401b8156802b)))))) (q (q (q (q (q (w 0x6e53f8b210fb2 0xfc00d85470079 0x140078001002a 0xfc10986fa8003) (w 0x1412380050002 0x160a887408003 0x464185825309b1 0x9d4302400f8d3a)) (q (w 0x6e258827a802b 0x21542fb855317ad 0x1fcc0708277186a 0xa0426c401d8002) (w 0x1c2014c0e1014e 0xfd409b813903c2 0x46410f8ac50c5e 0xc622e881d0f96))) (q (q (w 0x9dc5708ac5001d 0x183c34085eb0062 0x19cc42580590672 0x210c34e84fd107e) (w 0x38422e83b9108a 0x1f2c40b82e50e82 0x200400087f3103a 0x155c48c40318e02)) (q (w 0xde2698857008a 0x62420d809f15e9 0x54405a882b001e 0x9dc3a080e108ba) (w 0x1f2c018807d1052 0x200400087f3103a 0x94c0f440318e02 0xf61b283230616)))) (q (q (q (w 0x205a020c0bb1485 0x1fcc414807d03ca 0xc440087010002 0xd940fa80188087) (w 0x11740bd8517016a 0x10c13b874101c2 0x20743e588010062 0x6638080010fe6)) (q (w 0x20ac39080bb1145 0x1d04070846f0fb6 0x640ce84390e02 0x1fcc414807d102e) (w 0x307c67240318002 0x1ac2ed81d918d6 0x193419281430402 0x173402b809d0156))) (q (q (w 0x20fc39086730096 0xee40c0869d1082 0x20743e5874101c2 0x171c0ce84390e02) (w 0x1f440b82e50032 0xc400087f31052 0x10c02e82548087 0x1f440b82e50062)) (q (w 0x1c0400087f31052 0x2bfc0c48a828063 0x20ac40b85250b82 0x29c3a08151003a) (w 0x1c0400087f30e42 0x114401882770032 0x1165e783e88087 0x5b4263835d0739))))) (q (q (q (q (w 0x137440682890a16 0x161457a404785ca 0x205c0c4852509e6 0x194c05f80ad008e) (w 0x20ac2e08a910bfa 0x1fcc13b870102a2 0x11e00c80310002 0x50c022c0450951)) (q (w 0x170402385cd06e6 0x10c3a081511056 0x6438080010fe6 0x10e228803104ee) (w 0x20340ae82a7102d 0x17446886f90fb6 0x170402180bf01c2 0x54441584510032))) (q (q (w 0x1fcc13b87010e82 0x2032023c0310002 0x5740b18817054e 0x2fc02e86e3003a) (w 0x114400c85c10086 0x1c043a081511056 0xc400087f304ee 0x9c2bf86a8803b)) (q (w 0xa6c40680a50b62 0x1b840fc82b109d6 0x2bc3f1843b0472 0x192c0238721003a) (w 0x21dc41585ff0b82 0x1144021874102a2 0x6438080010fe6 0x24a00ec03104ee)))) (q (q (q (w 0x23944138227038a 0x9dc460884d012a 0xb941368816804f 0x544420882b05c2) (w 0x43f9874101c2 0x7401882770e02 0x400287f28087 0x2032023c03104ee)) (q (w 0xb9440b84eb0aee 0x1d04070884105c2 0x1fcc02180471056 0x10e00e87010002) (w 0x1fcc39080290e81 0x1c0400e80310002 0x1ac6358044803b 0x20ac2e0801d0286))) (q (q (w 0x1741b98201008e 0x64021804b0b9a 0x81400cc7010002 0xda40fc89fa803b) (w 0x6d402480868053 0xb7c1d78a7b070a 0x48406f8b9900c6 0x4b409886b900d2)) (q (w 0x1b8409f809b00ce 0x7441587410052 0x32422387f304d2 0x32c413b8829033a) (w 0x6406187210002 0x226448888dc8053 0x1a040398acd0646 0x1d04152820f03f6)))))))) (q (q (q (q (q (q (w 0x9dc01d8029102e 0x20743e580c31962 0xa600087f31056 0x2f42d6852b12ed) (w 0x92018c5b90af2 0x3940fa81611096 0x2b243d480890d02 0x107c1478a8f0856)) (q (w 0xd2012c45d04ea 0x2d9438884b3123e 0x27244bb81b50a5a 0x16e42bc83f31906) (w 0x1024343404383ba 0x10c018829b01a2 0xac3f180251052 0x9d43a0845d003a))) (q (q (w 0x1fcc014881d0f96 0x111c02040258002 0x30140b081fe8063 0x212c15a82210ede) (w 0x1a2c340864d0bce 0x6b40ff404184ee 0x191c4c3884b1182 0x55452581250c8a)) (q (w 0x9dc22e80b50082 0x212c17d83b68083 0x11740aa8acd0c8a 0xb8c456404384ee) (w 0xae41db81f303ea 0x1a2c340864d1096 0x82c492841b0086 0x2d402085510aa6)))) (q (q (q (w 0x9dc00e874108ba 0x20743e580311052 0x1c8400087f30052 0x58c0cd4025804a) (w 0x22434181db03ea 0x105c11e86870f52 0x74629803b04ee 0x43f980250fc6)) (q (w 0xa643e801c804b 0xec40e87cb0295 0x1d0400087f31056 0xac410786448063) (w 0x1b8413a82a503f2 0x43f981450e82 0x94400801d0032 0x20a414080048087))) (q (q (w 0xac3f18293000b 0x205c02180010fe6 0x9440087211056 0x65c002402b8032) (w 0x43f9882b0056 0x2032002c721004a 0x2bfa015c4eb03e2 0x170423d836b0012)) (q (w 0x1401288010052 0x94400801d0056 0x1d02002c029000a 0x1fcc1498829119a) (w 0x1400e81410002 0x2600c80251002 0x24014c0310fc5 0x17c1d540099056))))) (q (q (q (q (w 0xc5c003801704ce 0xf841c781410236 0x1212003c0c905ea 0x6640648007027a) (w 0x400c800507c2 0xa4012880106e6 0xe2a003c0090dc2 0x9dc3f980070812)) (q (w 0x40a080531052 0x640128801000a 0xff443e40079056 0x400e84eb101a) (w 0x140a08007045a 0x2600c80251002 0x31ac05f852b0399 0xdac00385c1087e))) (q (q (w 0x2004002800918b6 0x58402a4005804a 0x264258060800f 0x1cea00bc1a90009) (w 0x5dc002401981c2 0x55c00240018002 0x17dc004803c803b 0x5408c8a030e3a)) (q (w 0xe3c2c380190d3a 0x743e0881308b6 0x26002803f0002 0xc2c2ed82ff08c9) (w 0x1c0078bdb01ba 0xe413b841b081a 0x116c34e80091032 0x204c3e0859f003a)))) (q (q (q (w 0x1e0008005007e 0xfc0038a890ff5 0xa440174007800a 0x142e1844713ba) (w 0x139400e40098a0e 0x21ea003c007001f 0x740038005007e 0xddc4ab8016800f)) (q (w 0x4003803b0ade 0xd2003c01d09ca 0x10440c4017842a 0x1c6c425800910c2) (w 0x117443b80150bee 0x4403873b01c2 0xfc40987c1003a 0xfc3ee84eb000a))) (q (q (w 0x26007801d000a 0x206c3ee81150ff5 0x240038005007e 0x2fd45864007801e) (w 0x17e4233820d0e7e 0x38443b889d10aa 0x1401f88130e76 0xec13b80af06ee)) (q (w 0x139400e80070002 0xfc6624001803a 0x91c00e8001000a 0xbac40c4001800a) (w 0x1e00f8000800b 0x1f5a004c0af004d 0x3e00087d90042 0x1fec3e083750e75)))))) (w 0x3bc3f640158002 0x1c05440199036 0x426787c1002a 0xf))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,1144053407936053374),(2,1035945570361876582),(3,69517920659340534527467545),(4,126035128930329406191501337),(5,14631420108),(6,15504023604),(7,8265096155427519242280),(8,77380587539285588705968168),(9,17114497145),(11,12013912236),(12,1035897191648772182),(13,130857387728936),(16,7933054781343073214504),(17,140202161938472),(22,1139534965237276850),(25,9334737114967692730421),(26,12483674284),(27,77077802691060870657065126),(38,139649050722388),(63,138549606187129),(69,940872817863892785662557438005),(75,1135034108012863528),(81,139105067131052),(86,11879686184),(96,1153061709118554284),(99,114859760166774358537576493),(101,1261054628464893969),(103,860271100101074968),(106,9798992004),(109,12483698728),(116,25994340227052891329839108),(119,17114521721),(122,426024),(127,1139536614907371733),(128,1261037034399776773),(145,8338896678808546385944),(148,127008023109798),(166,548888),(179,8449171802238554120217),(181,841892323337261872088598618137),(184,125905155432488),(186,8264825944947502260245),(188,15301247017),(190,1139534415145148502),(194,127008761045032),(196,15503515688),(198,933474494153111147264906641461),(199,1387137824704372755),(209,572010483016966175),(218,117112150016204),(222,9334737104521325355032),(223,113945944516667357480370207),(225,118207633670168),(247,113945944534679554886189109),(256,11879456808),(258,1253416),(259,1040421683607961640),(268,1787965337627672585),(276,1040457422299242536),(277,1139537714687484116),(282,2039860),(289,311998673296368287164372680729),(292,1153060606586519697),(295,1950149901673537561),(296,77380034145966727443644582),(300,4021840609816753848364),(306,14094753694022233456687),(310,140203236311080),(312,38388007003776739223027765),(318,4021840619162602684460),(319,114859316629765052390809620),(321,76473081517832621738139688),(330,69219120722232883017269396),(342,876630),(343,9297731038480131874841),(349,991299),(351,127008962355240),(353,1139536614974136360),(396,1148556458747240655),(402,1139534415682314385),(442,4686017988557764313119),(510,1148544913942167758),(531,551314261484843848226273820464185927213077),(545,1139532216055480348),(549,1022576859608056048777880059908),(633,140203236532443),(637,1139534415213011140),(699,140203236565190),(755,3547445),(768,3547417),(790,1176501089039917271056484411686916),(806,3547457),(885,1261090910469521416),(989,139653278580857),(991,15301812254),(993,125358553636948),(1061,3383639),(1062,3416445),(1076,3383679),(1077,572025878662783007),(1095,3416405),(1099,3514721),(1137,138553766936697),(1155,125358352932996),(1166,1139534415213011077),(1167,137454121795771),(1175,124259512541371),(1187,1711436586065690677),(1218,1783483730447679532),(1240,572025880273715260),(1280,1585336894332993567),(1283,990910679573217301),(1305,175930249535519),(1308,1540300898059345987),(1320,15503999151),(1342,127008962699471),(1352,1261055726500126728),(1358,130307430326404),(1366,1139548160517742812),(1385,129757876101316),(1404,1031444175731146949),(1407,1153061709118496990),(1431,153933305790481),(1480,66522131382292),(1482,1139534415213011092),(1484,139103724937380),(1500,12618144951404268347417),(1504,175930383761439),(1521,1819524075560099884),(1528,208915598762037),(1537,125354527105048),(1562,1261055726500126740),(1590,14093997089284835434520),(1636,153933305774097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2617527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x57411482070dbd 0x3a4041818f01aa 0x11441e882bb05e6 0xc1406c848f1402) (w 0x2e44025805100ae 0x225c2f384e7020a 0x180466483810d66 0x5600085670d6a)) (q (w 0x1c5c2588a510505 0x5c016401d8ff2 0x12c415f829514a2 0xdd43df81890252) (w 0x7400a80990576 0x1fc094824f0886 0x159c35a84e70312 0x247a00ac0070002))) (q (q (w 0x28c2938035036a 0x2b4c16a801b14a2 0x1fac2588507057e 0x427380150fea) (w 0x5ac3fc4015800e 0x5ac3f540179006 0x3c00b80210fea 0x1ad42f384e7002a)) (q (w 0x42b386ad111e 0x15f406d400f800e 0x2a744838aad0a9a 0x13ec21c891d01fe) (w 0x25c00ac17d0b8e 0x8ac00840178002 0x11cc00540118b8e 0x1b7c10083250492)))) (q (q (q (w 0x4a412780cb0e32 0x171c00887c30312 0x1ad430084e702fa 0x5c04b80010ace) (w 0x1e0008007001e 0x2e3dd804d1731 0x2bfc1fe83530aed 0x3bc2bc85b90fd6)) (q (w 0x8c3fa400b8016 0x84402400f905a 0x2c1c780130006 0xe00084e7001e) (w 0x2e41680ef0fe9 0x5407780110f75 0x64001800b02fa 0xab400340038002))) (q (q (w 0xcc15740038006 0x238a003c0010006 0x1441685250036 0xcc00380010766) (w 0x427680010006 0x16080844a8007 0x1e00082ad04e1 0x1e003886b0e5d)) (q (w 0xc00387b90319 0x1baa003c0010ace 0x824106823b0432 0x180413f8223130a) (w 0x1ab442686b50bce 0xa7c50380010ace 0x62439781ef0536 0x99439d838107a6))))) (q (q (q (q (w 0x19345e086ab10d2 0x26c420485670d6a 0x22005c00104ee 0x42b386ad0ade) (w 0xab400587328013 0x1ad432682771782 0x2600480010ace 0x179c13f84e704b1)) (q (w 0x21a435a864d04ca 0x15bc4a3832b0d56 0x26c42b386ad109a 0x1cd2005c00104ee) (w 0xc13b8bc10012 0x42b386b50c9a 0x1e00084ed000e 0x1aac070846f0009))) (q (q (w 0x42b386b50c02 0x1aac4258bb90582 0x1cda002c0010ace 0x1ab44268bf10116) (w 0x1ee2004c0010ace 0x1aac42580091472 0x2600280010ace 0x2c21380c717c5)) (q (w 0x179c32681ef053e 0x2fc4355884b0d6a 0x251c13b89b10656 0x159c356884d0ade) (w 0x24243872f0002 0x160018007000a 0x1494273801b0fd5 0x2be2003c0010fee)))) (q (q (q (w 0xafc2618035125e 0x61453e87e7009a 0x3bc3dd81670962 0x13b40008019000e) (w 0x1e00280030002 0x90a004c03704d9 0x159c356884d17e2 0x1400187370002)) (q (w 0x1600287448017 0x155c12880ad0181 0x62400d84d30632 0x1429285c109e6) (w 0xc2c3800b0e76 0x274150862c800b 0x28cc15a82b9018e 0x30d40808b2f00a2))) (q (q (w 0x9dc00280e11522 0x179c300864d0006 0x159c356884d0d6a 0x42768001000e) (w 0x1b9a001c00109c2 0x70c11d4005837e 0x33c11182a50412 0x1c140a6827703de)) (q (w 0x1ad42f3800101de 0x3541c4891e800f 0xb0c0b880a3006a 0x48c00387031732) (w 0x12c40c285670312 0x1bec37a80011806 0x1437b40078006 0x1c1437e814d172a)))))) (q (q (q (w 0x26400186f501de 0x5d2002c001000e 0x1437980210022 0x1c37a86fb0ace) (w 0x1600080031806 0xa8c14f827d128d 0x15bc13b89b103de 0x139c0a680050e06)) (q (w 0x1c142b386ad109a 0xc00086f501de 0x1c0c00a8010800b 0xa940d181ef0dee) (w 0x159c00282730dce 0x1bd407787051806 0xc37d814d0002 0x6f46368702800b))) (q (q (w 0x159c35588690006 0x22003c001000a 0x1c142928189019e 0xecc0de8703000e) (w 0xc00086fb000a 0x4276800109c2 0x600084ed040a 0x16276800381ea)) (w 0x3440b84e50005 0x411a8001000a 0xc0008178800b 0xa))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h36 h44 h52 h58 h59 h64 h79 h91 h92 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2617527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u120 Z1221 120),(R u101 Z2316 101),Z3439⟩,⟨Z405,Z1519,(R Z2430 u79 79),Z3758⟩,⟨(R (R Z589 u28 28) u44 44),(R u52 (R u36 Z1830 36) 52),Z2770,Z3937⟩,⟨(R Z962 u27 27),(R u121 Z2093 121),(R u121 Z3144 121),Z4020⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1310 u28 28) u58 58),Z2346,Z3521⟩,⟨Z465,(R u32 Z1561 32),Z2482,Z3825⟩,⟨(R Z697 u16 16),(R u37 Z1906 37),Z2826,Z3958⟩,⟨(R u21 Z1045 21),Z2152,(R (R Z3232 u59 59) u64 64),Z4041⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u91 Z1424 91) 92),Z2371,Z3612⟩,⟨Z492,(R u37 (R u1 Z1677 1) 37),(R (R Z2589 u116 116) u122 122),Z3876⟩,⟨Z816,(R u37 Z1960 37),(R u120 Z2900 120),(R Z3978 u79 79)⟩,⟨(R u21 Z1079 21),Z2201,(R u120 Z3298 120),Z4089⟩⟩,⟨⟨Z178,(R u85 Z1488 85),Z2391,Z3707⟩,⟨Z519,Z1765,(R u52 (R u36 Z2655 36) 52),Z3915⟩,⟨Z897,(R u36 Z2018 36),(R u121 Z2944 121),Z4000⟩,⟨(R u21 Z1143 21),Z2262,Z3331,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1235,Z2329,Z3454⟩,⟨(R u1 Z420 1),Z1536,(R (R Z2457 u16 16) u44 44),Z3763⟩,⟨(R u92 Z611 92),(R u37 Z1873 37),(R u120 Z2791 120),Z3941⟩,⟨(R u91 Z971 91),(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4165,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1319,Z2354,Z3545⟩,⟨Z472,(R Z1579 u27 27),Z2486,Z3854⟩,⟨Z718,(R u37 Z1911 37),(R u120 Z2839 120),(R Z3962 u79 79)⟩,⟨(R u85 Z1061 85),(R Z2164 u122 122),Z3247,Z4045⟩⟩,⟨⟨Z139,(R u92 Z1434 92),Z2375,Z3616⟩,⟨Z498,(R u101 (R u65 Z1703 65) 101),Z2594,Z3881⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1972 37),(R u120 Z2909 120),Z3982⟩,⟨(R u85 Z1103 85),(R Z2217 u123 123),(R u120 Z3307 120),Z4093⟩⟩,⟨⟨Z287,Z1500,Z2398,Z3715⟩,⟨(R Z538 u27 27),Z1782,(R u52 Z2662 52),Z3920⟩,⟨Z906,(R u36 Z2029 36),(R u92 Z3097 92),Z4004⟩,⟨(R u85 Z1157 85),(R Z2273 u100 100),Z3341,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4147,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2335,Z3489⟩,⟨(R u65 Z443 65),Z1546,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3776⟩,⟨(R Z643 u5 5),(R u101 Z1891 101),(R u120 Z2795 120),Z3948⟩,⟨Z985,Z2124,Z3194,Z4029⟩⟩,⟨⟨Z88,(R Z1339 u122 122),Z2361,Z3563⟩,⟨Z476,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u121 Z2516 121),Z3861⟩,⟨Z723,(R u101 Z1934 101),Z2849,(R Z3968 u79 79)⟩,⟨(R u85 Z1066 85),(R Z2169 u122 122),(R Z3260 u123 123),Z4081⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1449 21),Z2382,Z3653⟩,⟨Z503,(R u36 Z1726 36),(R (R Z2641 u116 116) u123 123),Z3886⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),(R u57 Z2925 57),Z3990⟩,⟨(R u85 Z1108 85),(R Z2222 u123 123),Z3319,Z4100⟩⟩,⟨⟨(R Z323 u5 5),Z1510,Z2402,Z3722⟩,⟨(R u91 Z548 91),Z1810,(R u37 (R u21 Z2716 21) 37),Z3926⟩,⟨Z925,(R u120 Z2053 120),(R u57 Z3111 57),Z4008⟩,⟨Z1182,(R u37 Z2278 37),Z3412,Z4128⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u121 Z1280 121),Z2342,Z3510⟩,⟨Z459,(R Z1552 u96 96),Z2470,Z3817⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1896 101),Z2804,Z3953⟩,⟨(R Z1010 u28 28),(R (R Z2141 u44 44) u58 58),(R Z3207 u122 122),Z4036⟩⟩,⟨⟨(R u1 Z99 1),(R u92 (R u91 Z1375 91) 92),Z2367,Z3570⟩,⟨Z484,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2566 u58 58),Z3868⟩,⟨(R Z747 u16 16),(R u101 Z1938 101),(R u120 Z2887 120),(R Z3973 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2193 u44 44) u59 59),(R u120 Z3292 120),Z4085⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1475 85),Z2387,Z3665⟩,⟨Z512,Z1757,(R Z2646 u123 123),Z3901⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1998 101),(R u121 Z2940 121),Z3996⟩,⟨Z1129,Z2255,Z3323,Z4115⟩⟩,⟨⟨Z393,(R u32 Z1514 32),Z2414,Z3746⟩,⟨Z565,(R u52 (R u36 Z1821 36) 52),(R u101 (R u85 Z2742 85) 101),Z3932⟩,⟨Z931,(R u57 Z2070 57),(R u121 Z3132 121),Z4014⟩,⟨(R u32 Z1199 32),(R u101 Z2304 101),Z3433,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1224 120),(R u101 Z2320 101),Z3445⟩,⟨Z406,Z1525,(R Z2432 u79 79),Z3759⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u52 (R u36 Z1834 36) 52),Z2771,Z3938⟩,⟨(R u91 Z967 91),(R u121 Z2096 121),(R u121 Z3150 121),Z4021⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4159,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1311 u28 28) u58 58),Z2348,Z3522⟩,⟨Z469,(R u32 Z1562 32),Z2483,Z3830⟩,⟨Z698,(R u37 Z1907 37),(R Z2829 u56 56),Z3959⟩,⟨(R u21 Z1049 21),Z2154,(R (R Z3233 u59 59) u64 64),Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u91 Z1428 91) 92),Z2372,Z3613⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),(R (R Z2591 u116 116) u122 122),Z3878⟩,⟨Z818,(R u37 Z1961 37),(R u120 (R Z2906 u116 116) 120),(R Z3979 u79 79)⟩,⟨(R u21 Z1080 21),Z2203,(R u120 Z3301 120),Z4090⟩⟩,⟨⟨Z184,(R u85 Z1490 85),Z2392,Z3708⟩,⟨Z521,(R u36 Z1770 36),(R u52 Z2656 52),Z3917⟩,⟨Z898,Z2020,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4001⟩,⟨(R u21 Z1144 21),Z2265,Z3333,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1242 57),Z2330,Z3456⟩,⟨(R u65 Z434 65),Z1543,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764⟩,⟨Z613,(R u37 (R Z1888 u5 5) 37),(R u120 Z2792 120),Z3942⟩,⟨Z972,(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64),Z4026⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4166,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1325 92),Z2356,Z3546⟩,⟨Z473,(R u91 Z1592 91),Z2487,Z3858⟩,⟨Z719,(R u37 Z1913 37),(R u120 Z2840 120),(R Z3963 u79 79)⟩,⟨(R u85 Z1062 85),(R Z2166 u122 122),Z3257,Z4047⟩⟩,⟨⟨Z141,(R u92 Z1436 92),Z2377,Z3618⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),(R u52 Z2600 52),Z3882⟩,⟨Z830,(R u37 Z1974 37),(R u120 (R Z2910 u116 116) 120),Z3983⟩,⟨(R u85 Z1104 85),(R Z2219 u123 123),(R Z3313 u96 96),Z4097⟩⟩,⟨⟨Z288,(R u32 Z1501 32),Z2399,Z3716⟩,⟨(R u91 Z541 91),Z1785,(R u52 (R u36 Z2663 36) 52),Z3921⟩,⟨Z920,(R u120 Z2045 120),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4005⟩,⟨(R u85 Z1167 85),(R Z2274 u100 100),Z3384,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1271 121),Z2339,Z3491⟩,⟨(R u65 Z446 65),(R Z1547 u96 96),Z2462,Z3810⟩,⟨Z650,(R u101 Z1892 101),Z2796,Z3950⟩,⟨Z989,Z2135,Z3199,Z4031⟩⟩,⟨⟨(R u1 Z89 1),(R u92 (R u91 Z1369 91) 92),Z2362,Z3564⟩,⟨Z478,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2537,Z3863⟩,⟨Z743,(R u101 Z1935 101),Z2850,(R Z3970 u79 79)⟩,⟨(R u85 Z1068 85),Z2170,(R Z3262 u123 123),Z4082⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1455 21),Z2383,Z3656⟩,⟨Z504,(R u36 Z1727 36),(R (R Z2642 u116 116) u123 123),Z3895⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),(R u57 Z2928 57),Z3991⟩,⟨(R u85 Z1109 85),Z2250,Z3320,Z4101⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u32 Z1511 32),Z2409,Z3724⟩,⟨(R u91 Z554 91),Z1811,(R u37 (R u21 Z2719 21) 37),Z3929⟩,⟨Z927,(R u120 Z2057 120),(R u57 Z3112 57),Z4011⟩,⟨(R u32 Z1187 32),(R u37 Z2281 37),Z3417,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4153,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1288,Z2343,Z3515⟩,⟨Z460,Z1553,Z2472,Z3820⟩,⟨Z671,(R u101 Z1898 101),Z2806,Z3954⟩,⟨Z1016,(R (R Z2143 u44 44) u58 58),(R Z3209 u122 122),Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R (R u91 Z1393 91) u123 123),Z2368,Z3602⟩,⟨Z486,Z1659,Z2577,Z3873⟩,⟨(R Z748 u16 16),Z1957,(R u120 Z2888 120),(R Z3974 u79 79)⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3293,Z4086⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1481 85),Z2388,Z3666⟩,⟨Z513,Z1758,(R u52 Z2649 52),Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),(R u121 Z2941 121),Z3997⟩,⟨(R u21 Z1131 21),Z2256,Z3325,Z4116⟩⟩,⟨⟨Z400,(R u32 Z1515 32),Z2416,Z3747⟩,⟨Z567,(R u52 (R u36 Z1824 36) 52),(R u101 (R u85 Z2745 85) 101),Z3933⟩,⟨Z932,(R u57 Z2074 57),(R u121 Z3137 121),Z4015⟩,⟨(R Z1205 u56 56),(R u101 Z2307 101),Z3434,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1227 120),(R u101 Z2322 101),Z3446⟩,⟨(R u1 Z408 1),Z1532,(R Z2434 u79 79),Z3760⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u52 (R u36 Z1837 36) 52),(R Z2776 u56 56),Z3939⟩,⟨Z969,(R u121 Z2100 121),Z3155,Z4023⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1312 u28 28) u58 58),Z2349,Z3524⟩,⟨Z470,(R u32 Z1563 32),Z2484,Z3833⟩,⟨Z700,(R u37 Z1908 37),(R u120 Z2837 120),Z3960⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2156,(R (R Z3234 u59 59) u64 64),Z4043⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u91 Z1429 91) 92),Z2373,Z3614⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3879⟩,⟨Z821,(R u37 Z1962 37),(R u120 (R Z2907 u116 116) 120),(R Z3980 u79 79)⟩,⟨(R u21 Z1083 21),Z2205,Z3302,Z4091⟩⟩,⟨⟨Z258,(R u85 Z1493 85),Z2394,Z3710⟩,⟨Z525,(R u36 Z1773 36),(R u52 (R u36 Z2657 36) 52),Z3918⟩,⟨Z901,(R u36 Z2022 36),Z3052,Z4002⟩,⟨(R u21 Z1145 21),Z2268,Z3337,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1245 57),Z2332,Z3460⟩,⟨(R u65 Z437 65),Z1544,(R (R Z2459 u16 16) u64 64),Z3773⟩,⟨Z621,(R u101 Z1889 101),(R u120 Z2793 120),Z3943⟩,⟨(R u91 Z980 91),Z2112,(R (R Z3181 u58 58) u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4167,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1328 92),Z2358,Z3547⟩,⟨Z474,(R u91 Z1597 91),(R u57 Z2490 57),Z3859⟩,⟨Z720,(R u101 Z1932 101),(R u120 Z2841 120),(R Z3964 u79 79)⟩,⟨(R u85 Z1064 85),(R Z2167 u122 122),(R Z3258 u123 123),Z4048⟩⟩,⟨⟨Z146,(R u92 Z1440 92),Z2379,Z3619⟩,⟨Z500,Z1712,Z2636,Z3883⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R u120 (R Z2911 u116 116) 120),Z3984⟩,⟨(R u85 Z1106 85),(R Z2220 u123 123),Z3317,Z4098⟩⟩,⟨⟨Z293,(R u32 Z1504 32),Z2400,Z3718⟩,⟨(R u91 Z546 91),Z1808,(R u52 (R u36 Z2667 36) 52),Z3922⟩,⟨Z922,(R u120 Z2047 120),Z3105,Z4006⟩,⟨(R u85 Z1168 85),(R Z2275 u100 100),Z3393,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2340,Z3506⟩,⟨(R u65 Z450 65),(R Z1548 u96 96),Z2465,Z3813⟩,⟨Z651,(R u101 Z1894 101),Z2797,Z3951⟩,⟨Z1001,(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122),Z4032⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u91 Z1372 91) 92),Z2365,Z3566⟩,⟨Z479,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2541,Z3864⟩,⟨Z744,(R u101 Z1936 101),Z2851,(R Z3971 u79 79)⟩,⟨(R u85 Z1069 85),Z2188,(R Z3263 u123 123),Z4083⟩⟩,⟨⟨Z155,(R u21 Z1458 21),Z2385,Z3661⟩,⟨Z505,Z1755,(R (R Z2644 u116 116) u123 123),(R Z3897 u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩,⟨(R u85 Z1110 85),Z2252,Z3321,Z4102⟩⟩,⟨⟨(R Z375 u16 16),(R u32 Z1512 32),Z2411,Z3739⟩,⟨(R u91 Z558 91),(R Z1813 u100 100),(R u37 (R u21 Z2720 21) 37),Z3930⟩,⟨Z929,Z2064,(R u57 Z3117 57),Z4012⟩,⟨(R u32 Z1193 32),(R u37 Z2285 37),Z3427,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1294,Z2344,Z3517⟩,⟨Z462,(R u32 Z1556 32),Z2474,Z3821⟩,⟨Z678,(R u101 (R Z1904 u69 69) 101),Z2823,Z3955⟩,⟨(R u92 Z1020 92),Z2144,(R Z3210 u122 122),Z4039⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u91 Z1422 91) 92),Z2369,Z3608⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),Z2586,Z3874⟩,⟨(R Z749 u16 16),Z1958,(R u120 Z2889 120),(R Z3975 u79 79)⟩,⟨(R u21 Z1077 21),(R (R Z2195 u44 44) u59 59),(R u120 Z3295 120),Z4087⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1482 85),Z2389,Z3668⟩,⟨Z516,(R Z1760 u100 100),(R u52 (R u36 Z2650 36) 52),Z3909⟩,⟨Z883,Z2011,(R u121 Z2942 121),Z3998⟩,⟨(R u21 Z1132 21),Z2259,Z3327,Z4117⟩⟩,⟨⟨Z401,(R u32 Z1516 32),Z2420,Z3749⟩,⟨(R (R Z586 u16 16) u28 28),(R u36 Z1825 36),(R u101 (R u85 Z2746 85) 101),Z3934⟩,⟨Z933,(R u57 Z2076 57),(R u121 Z3138 121),Z4016⟩,⟨(R u120 Z1215 120),(R u101 Z2310 101),Z3436,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4141,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1229 u96 96),Z2325,Z3449⟩,⟨(R u1 Z417 1),Z1533,Z2435,Z3762⟩,⟨(R u92 Z610 92),(R (R u36 Z1840 36) u44 44),(R u120 Z2790 120),(R Z3940 u79 79)⟩,⟨(R u91 Z970 91),(R u121 Z2102 121),Z3158,Z4024⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1314 u28 28) u58 58),Z2351,Z3525⟩,⟨Z471,Z1569,Z2485,Z3835⟩,⟨Z709,(R u37 Z1909 37),(R u120 Z2838 120),(R Z3961 u79 79)⟩,⟨(R u85 Z1060 85),Z2158,(R (R Z3236 u59 59) u64 64),Z4044⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u91 Z1430 91) 92),Z2374,Z3615⟩,⟨Z497,(R u101 (R u65 Z1698 65) 101),(R (R Z2593 u116 116) u122 122),Z3880⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1970 37),(R u120 (R Z2908 u116 116) 120),Z3981⟩,⟨(R u21 Z1085 21),Z2214,(R u120 Z3304 120),Z4092⟩⟩,⟨⟨Z284,Z1496,Z2395,Z3713⟩,⟨Z530,(R u36 Z1774 36),(R u52 (R u36 Z2661 36) 52),(R Z3919 u79 79)⟩,⟨Z903,Z2026,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4003⟩,⟨(R u85 Z1156 85),(R Z2271 u100 100),Z3339,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1256 u27 27),Z2333,Z3467⟩,⟨(R u65 Z440 65),Z1545,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3774⟩,⟨Z622,(R u101 Z1890 101),(R u120 Z2794 120),Z3944⟩,⟨(R u91 Z982 91),Z2117,(R (R Z3184 u58 58) u64 64),Z4028⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2359,Z3557⟩,⟨Z475,(R (R Z1603 u79 79) u96 96),Z2511,Z3860⟩,⟨Z722,(R u101 Z1933 101),(R u120 Z2842 120),(R Z3967 u79 79)⟩,⟨(R u85 Z1065 85),(R Z2168 u122 122),(R Z3259 u123 123),Z4049⟩⟩,⟨⟨Z149,(R (R u92 Z1446 92) u96 96),Z2380,Z3620⟩,⟨Z501,(R u36 Z1723 36),Z2639,Z3885⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),(R u57 Z2924 57),Z3989⟩,⟨(R u85 Z1107 85),(R Z2221 u123 123),Z3318,Z4099⟩⟩,⟨⟨Z309,Z1507,Z2401,Z3719⟩,⟨Z547,Z1809,(R u37 (R u21 Z2710 21) 37),Z3923⟩,⟨Z924,(R u120 Z2051 120),(R u57 Z3106 57),Z4007⟩,⟨(R u85 Z1170 85),Z2276,Z3399,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4151,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u91 Z1277 91) 121),Z2341,Z3509⟩,⟨Z455,(R Z1549 u96 96),Z2466,Z3816⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1895 101),Z2799,Z3952⟩,⟨(R u52 Z1002 52),(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122),Z4033⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u91 Z1373 91) 92),Z2366,Z3569⟩,⟨Z481,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u52 Z2557 52),Z3866⟩,⟨(R Z746 u16 16),(R u101 Z1937 101),Z2858,(R Z3972 u79 79)⟩,⟨(R u85 Z1073 85),(R (R Z2191 u44 44) u59 59),Z3291,Z4084⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1461 21),Z2386,Z3663⟩,⟨Z506,Z1756,(R (R Z2645 u116 116) u123 123),Z3900⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),(R u121 Z2939 121),Z3995⟩,⟨(R u85 Z1111 85),Z2253,Z3322,Z4114⟩⟩,⟨⟨(R Z378 u16 16),(R u32 Z1513 32),Z2413,Z3742⟩,⟨(R Z560 u79 79),(R Z1814 u100 100),(R u101 (R u85 Z2736 85) 101),Z3931⟩,⟨Z930,(R u57 Z2067 57),(R u57 Z3118 57),Z4013⟩,⟨(R u32 Z1196 32),Z2299,Z3432,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1296,Z2345,Z3519⟩,⟨Z463,(R u32 Z1557 32),Z2479,Z3823⟩,⟨(R Z694 u16 16),Z1905,Z2824,Z3956⟩,⟨(R Z1038 u116 116),Z2145,Z3211,Z4040⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u91 Z1423 91) 92),Z2370,Z3610⟩,⟨Z489,(R u37 (R u1 Z1672 1) 37),(R (R Z2588 u116 116) u122 122),Z3875⟩,⟨Z814,(R u37 Z1959 37),(R u120 Z2893 120),(R Z3976 u79 79)⟩,⟨(R u21 Z1078 21),Z2198,Z3296,Z4088⟩⟩,⟨⟨Z172,(R u85 Z1487 85),Z2390,Z3670⟩,⟨Z517,(R Z1761 u100 100),(R u52 Z2651 52),Z3910⟩,⟨Z894,(R u36 Z2016 36),(R u121 Z2943 121),Z3999⟩,⟨(R u21 Z1133 21),Z2261,Z3328,Z4118⟩⟩,⟨⟨Z402,Z1518,Z2425,Z3756⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u52 (R u36 Z1828 36) 52),Z2753,Z3935⟩,⟨Z936,(R u57 Z2080 57),(R u121 Z3143 121),Z4017⟩,⟨(R u120 Z1218 120),(R u101 Z2313 101),Z3437,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
