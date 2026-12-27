import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 155655) (lf 17114325179) (lf 9076870068535266164902) (lf 3506547)) (node (lf 1204243) (lf 14832771277) (lf 2023669) (lf 16644472884)) (node (lf 1351843) (lf 119311307415701) (lf 16980582641) (lf 1351843)) (node (lf 16040452239) (lf 121510330736797) (lf 3424585) (lf 16040452239))) (node (node (lf 13221568645) (lf 6778691653) (lf 876643) (lf 3473791)) (node (lf 46732801122309) (lf 7449731087) (lf 16443547861) (lf 14362894422)) (node (lf 6912532487) (lf 8191327264458147414166) (lf 3326211) (lf 6912532487)) (node (lf 12148170899) (lf 123710025195735) (lf 3424597) (lf 12148170899))) (node (node (lf 11208417415) (lf 6912794631) (lf 139104127590573) (lf 1573027)) (node (lf 120407060603027) (lf 6510223437) (lf 16980599003) (lf 131956428636256)) (node (lf 1053944579064430754) (lf 14967087323) (lf 3309861) (lf 1053944579064430754)) (node (lf 16711688361) (lf 193520556818524) (lf 3408225) (lf 16711688361))) (node (node (lf 112710479093893) (lf 12175328519692063703106) (lf 140203773452463) (lf 15436415078)) (node (lf 999903581619568782) (lf 5704933395) (lf 9335178535360133824700) (lf 139654083887216)) (node (lf 1433647) (lf 53332555702301) (lf 3473717) (lf 1433647)) (node (lf 11658900734477227884572) (lf 8707908163813707907236) (lf 3539303) (lf 11658900734477227884572)))) (node (node (node (lf 1597573) (lf 1581245) (lf 7584161895) (lf 3219847)) (node (lf 10403111059) (lf 15906480325) (lf 2056439) (lf 1597632)) (node (lf 1351717) (lf 9002984002601856041108) (lf 16980385985) (lf 1351717)) (node (lf 97318524493969) (lf 9298167940976811278492) (lf 3162443) (lf 97318524493969))) (node (node (lf 13221666949) (lf 97926681115943859833552900) (lf 2056427) (lf 11275468816)) (node (lf 810733704834072708) (lf 16040730831) (lf 16712130775) (lf 17046683715)) (node (lf 127005338427527) (lf 9076798001593970114710) (lf 3482023) (lf 127005338427527)) (node (lf 33538661720085) (lf 15101321431) (lf 3359063) (lf 33538661720085))) (node (node (lf 1122313) (lf 127007486173319) (lf 1957999) (lf 1925283)) (node (lf 103914386186381) (lf 7583965201) (lf 9372081034554964132026) (lf 126459138850916)) (node (lf 7315267629) (lf 16846119067) (lf 3162411) (lf 7315267629)) (node (lf 4228358203) (lf 15101272273) (lf 3514795) (lf 4228358203))) (node (node (lf 11745239183) (lf 1925325) (lf 1974385) (lf 2031784)) (node (lf 12953329821) (lf 14430150867) (lf 1720444884832075838) (lf 12953329821)) (node (lf 4228243495) (lf 68725718491165) (lf 3408183) (lf 4228243495)) (node (lf 106115557073053) (lf 1892455) (lf 3244399) (lf 106115557073053)))) (node (node (node (lf 873787397950718084) (lf 680003) (lf 128108608659625) (lf 3441021)) (node (lf 3556941843) (lf 8707854109071898083468) (lf 2056403) (lf 15302393956)) (node (lf 95119098552453) (lf 1540282755446358086) (lf 16175079617) (lf 95119098552453)) (node (lf 106114751733905) (lf 53332690001999) (lf 3293515) (lf 106114751733905))) (node (node (lf 2617319431) (lf 125908377182341) (lf 62129722662957) (lf 12886179868)) (node (lf 117657878806662) (lf 13893165199) (lf 2040025) (lf 16644735060)) (node (lf 15637749925) (lf 136904298930389) (lf 3277077) (lf 15637749925)) (node (lf 1387141674136010772) (lf 17114587355) (lf 3490135) (lf 1387141674136010772))) (node (node (lf 139273) (lf 5436399685) (lf 69826572574799) (lf 12080971828)) (node (lf 8117414157133615939732) (lf 132505178579089) (lf 1711436586065690716) (lf 16644882534)) (node (lf 7315365933) (lf 68725987057755) (lf 3309867) (lf 7315365933)) (node (lf 16845856923) (lf 106993846205060452603936802) (lf 3424613) (lf 16845856923))) (node (node (lf 927837190414786694) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 12080144436)) (node (lf 15101075617) (lf 14430134419) (lf 9408965512754617893054) (lf 15101075617)) (node (lf 7449600047) (lf 123709890977949) (lf 3522871) (lf 7449600047)) (node (lf 9298023808194401697964) (lf 13208364209916567371814) (lf 3408241) (lf 9298023808194401697964)))) (node (node (node (lf 4630585349) (lf 1728707) (lf 136904835899561) (lf 3359103)) (node (lf 3557007381) (lf 6375989319) (lf 16712114405) (lf 16107700336)) (node (lf 125906229436549) (lf 1540282755446358086) (lf 3227907) (lf 125906229436549)) (node (lf 434227) (lf 69825364418639) (lf 3359055) (lf 434227))) (node (node (lf 13355786375) (lf 5839118407) (lf 110016382146554406048989228) (lf 139648446742556)) (node (lf 18790645768) (lf 1712209) (lf 8389615707) (lf 16644751446)) (node (lf 1532077) (lf 1794139) (lf 3473689) (lf 1532077)) (node (lf 20804255782) (lf 17114587343) (lf 3211615) (lf 20804255782))) (node (node (lf 95117487743109) (lf 1477237857751449668) (lf 110620845065368920025317422) (lf 14228455508)) (node (lf 12819062927) (lf 1080987069898653840) (lf 16980599021) (lf 17046683755)) (node (lf 15906218149) (lf 53332555767885) (lf 3211569) (lf 15906218149)) (node (lf 68723570860085) (lf 13134550210374361710628) (lf 3408231) (lf 68723570860085))) (node (node (lf 6493974569610265067656) (lf 6241755205) (lf 811091) (lf 126455917625396)) (node (lf 123708011454609) (lf 1531274456545771588) (lf 17114800353) (lf 123708011454609)) (node (lf 11745419407) (lf 123709890928845) (lf 3227973) (lf 11745419407)) (node (lf 1432213954964701230) (lf 9076870068535266394310) (lf 3506545) (lf 1432213954964701230))))) (node (node (node (node (lf 9518817198302440767492) (lf 17114325167) (lf 1908841) (lf 3252619)) (node (lf 10134659219) (lf 15906513101) (lf 2056437) (lf 138550545711156)) (node (lf 1368227) (lf 9003002018649834406084) (lf 16980582625) (lf 1368227)) (node (lf 8781505959783715618958) (lf 139103053717661) (lf 3457353) (lf 8781505959783715618958))) (node (node (lf 10000375941) (lf 5704818693) (lf 1007723) (lf 3506559)) (node (lf 83418980840616371454885892) (lf 100949364644900102929432590) (lf 16443547829) (lf 15033983072)) (node (lf 10847144907794593103878) (lf 9076798002144061571222) (lf 3350935) (lf 10847144907794593103878)) (node (lf 12550824083) (lf 15101321435) (lf 3473749) (lf 12550824083))) (node (node (lf 13355901063) (lf 98531217821735768159698950) (lf 130307497500845) (lf 1597603)) (node (lf 12550627475) (lf 7583965261) (lf 16980598971) (lf 16644833376)) (node (lf 3288703013) (lf 16846135515) (lf 3211559) (lf 3288703013)) (node (lf 12886376616) (lf 193520556818512) (lf 3440993) (lf 12886376616))) (node (node (lf 918828891648401540) (lf 1695949) (lf 131407143362735) (lf 1376363)) (node (lf 999903581619536014) (lf 6107619411) (lf 2089087) (lf 16913465468)) (node (lf 3288719399) (lf 68725987057693) (lf 3506485) (lf 3288719399)) (node (lf 106115557187741) (lf 9003056068993060733092) (lf 3178861) (lf 106115557187741)))) (node (node (node (lf 1204359) (lf 1581233) (lf 7584161893) (lf 3375485)) (node (lf 12013723795) (lf 13758931085) (lf 2023651) (lf 14228652116)) (node (lf 55528894341157) (lf 9003002017000365523092) (lf 16712081633) (lf 55528894341157)) (node (lf 106114751783057) (lf 1826911) (lf 3195211) (lf 106114751783057))) (node (node (lf 13221798021) (lf 125908377247941) (lf 1941613) (lf 12886081552)) (node (lf 954862087519248530) (lf 14027448463) (lf 17114783975) (lf 123159530176596)) (node (lf 783718705347707014) (lf 123709622509781) (lf 3514795) (lf 783718705347707014)) (node (lf 1387141674136125476) (lf 15101321423) (lf 3408215) (lf 1387141674136125476))) (node (node (lf 1140924423) (lf 127008023044231) (lf 69826572574823) (lf 2031651)) (node (lf 121506572230797) (lf 123709085573265) (lf 2072701) (lf 16644866148)) (node (lf 4094009381) (lf 9224371956933029675162) (lf 3195179) (lf 4094009381)) (node (lf 12685107355) (lf 8302034753247350751392) (lf 3539297) (lf 12685107355))) (node (node (lf 13892722831) (lf 1695939) (lf 13577312605488510992464) (lf 16912810108)) (node (lf 15100813469) (lf 14698586323) (lf 1720444884831944766) (lf 15100813469)) (node (lf 3154436111) (lf 105180088500219139439820828) (lf 3424567) (lf 3154436111)) (node (lf 139101174472861) (lf 61029808365607) (lf 3285391) (lf 139101174472861)))) (node (node (node (lf 1089541) (lf 811075) (lf 136905372803303) (lf 3473789)) (node (lf 5704425491) (lf 1695823) (lf 1859795) (lf 15436611686)) (node (lf 125905692598437) (lf 188022797295698) (lf 1144052860462170336) (lf 125905692598437)) (node (lf 132504104607913) (lf 69825498701911) (lf 3342667) (lf 132504104607913))) (node (node (lf 4765048839) (lf 954875284410613892) (lf 68727060930637) (lf 116558702215196)) (node (lf 2293780) (lf 16040845519) (lf 16712016089) (lf 138552693194836)) (node (lf 8560081976655523119240) (lf 136354006221012) (lf 3375385) (lf 8560081976655523119240)) (node (lf 170428463464486) (lf 140202699579599) (lf 3539287) (lf 170428463464486))) (node (node (lf 92918464454791) (lf 4765294601) (lf 69826572574767) (lf 1573032)) (node (lf 8117414157133615939724) (lf 1080987069898670284) (lf 1711436586065690684) (lf 2031723)) (node (lf 15906250925) (lf 53332555816989) (lf 3326251) (lf 15906250925)) (node (lf 9224227824150620029082) (lf 15504023779) (lf 3457381) (lf 9224227824150620029082))) (node (node (lf 1187857) (lf 1679437) (lf 1007715) (lf 117659824472116)) (node (lf 106113677893777) (lf 14698569875) (lf 17114833145) (lf 106113677893777)) (node (lf 91277957943850287122137102) (lf 139103053766869) (lf 3277117) (lf 91277957943850287122137102)) (node (lf 1564735) (lf 13208337187768711561254) (lf 3441009) (lf 1564735)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 136905372803241) (lf 3383707)) (node (lf 3556941829) (lf 7449731143) (lf 16712114389) (lf 2031808)) (node (lf 6641602578041397330052) (lf 119311441649815) (lf 3252619) (lf 6641602578041397330052)) (node (lf 3959857203) (lf 12913153249393756520526) (lf 3457359) (lf 3959857203))) (node (node (lf 10134610055) (lf 6912860231) (lf 110016824868412175078228012) (lf 1376291)) (node (lf 10537361555) (lf 6510223439) (lf 8389615675) (lf 138552827412566)) (node (lf 1532079) (lf 6376104027) (lf 3490073) (lf 1532079)) (node (lf 12953493673) (lf 1843297) (lf 3244383) (lf 12953493673))) (node (node (lf 112709673787525) (lf 1477224662940811272) (lf 140203907735783) (lf 14362673238)) (node (lf 855771900466610318) (lf 1728595) (lf 16980599005) (lf 17047576702)) (node (lf 15906349229) (lf 68725987057749) (lf 3375413) (lf 15906349229)) (node (lf 33538661785629) (lf 13134568226422339960868) (lf 3424615) (lf 33538661785629))) (node (node (lf 7674638256168252850316) (lf 7315497029) (lf 811059) (lf 12080472116)) (node (lf 303139) (lf 1531274456545771540) (lf 17114800321) (lf 303139)) (node (lf 16040452263) (lf 123709890928797) (lf 3227975) (lf 16040452263)) (node (lf 12953575611) (lf 9076870068535266394278) (lf 3539313) (lf 12953575611))))) (node (node (node (node (lf 1106053) (lf 1144019871287689390) (lf 62129454243941) (lf 3449251)) (node (lf 10403094675) (lf 14027432077) (lf 2007267) (lf 139650057355316)) (node (lf 1466531) (lf 8117540287063797563540) (lf 16980582593) (lf 1466531)) (node (lf 1450033) (lf 139103053652125) (lf 3490121) (lf 1450033))) (node (node (lf 13221601413) (lf 6778560517) (lf 1941739) (lf 3539327)) (node (lf 117108525670547) (lf 14027448519) (lf 17114800375) (lf 2031683)) (node (lf 127005338443943) (lf 9076770979996205891734) (lf 3416479) (lf 127005338443943)) (node (lf 837768498751226002) (lf 123710025162959) (lf 3490133) (lf 837768498751226002))) (node (node (lf 13356032135) (lf 127008023109831) (lf 139104127393965) (lf 14362632278)) (node (lf 1286173) (lf 7584096337) (lf 17114816731) (lf 138553498501216)) (node (lf 4094042157) (lf 14832853147) (lf 3227943) (lf 4094042157)) (node (lf 16644571316) (lf 193520556802128) (lf 3473761) (lf 16644571316))) (node (node (lf 9731956871) (lf 1679555) (lf 9372026984762366017710) (lf 1925288)) (node (lf 999903581216882830) (lf 5839151123) (lf 69826438225983) (lf 17047683198)) (node (lf 4228259887) (lf 68725718556749) (lf 3522869) (lf 4228259887)) (node (lf 139101174472891) (lf 9003074083391570215076) (lf 3309933) (lf 139101174472891)))) (node (node (node (lf 1597575) (lf 565315) (lf 132506789404901) (lf 3391869)) (node (lf 12013756563) (lf 15906611405) (lf 2023635) (lf 14362869846)) (node (lf 55528894275589) (lf 9003002018649834291348) (lf 16712081601) (lf 55528894275589)) (node (lf 97318390276241) (lf 53332690034775) (lf 3244363) (lf 97318390276241))) (node (node (lf 7231862348606289805445) (lf 117111747289221) (lf 68727060930661) (lf 16644177936)) (node (lf 14429642899) (lf 14966972615) (lf 17114783959) (lf 126458065109076)) (node (lf 11342766245) (lf 136903762043093) (lf 3547567) (lf 11342766245)) (node (lf 1387141674136125460) (lf 140202699612375) (lf 3424599) (lf 1387141674136125460))) (node (node (lf 73735) (lf 963883583311200390) (lf 62129856897103) (lf 2031779)) (node (lf 6936696433977169445004) (lf 132505178595473) (lf 68727732019261) (lf 138553766936676)) (node (lf 3020201997) (lf 1810525) (lf 3244331) (lf 3020201997)) (node (lf 12819325083) (lf 1859683) (lf 3228003) (lf 12819325083))) (node (node (lf 11745222791) (lf 1794255) (lf 13577312605488510992432) (lf 17047027838)) (node (lf 12953329809) (lf 14295916691) (lf 1720444884026638398) (lf 12953329809)) (node (lf 7449468967) (lf 105181121517887267174711324) (lf 3473719) (lf 7449468967)) (node (lf 139100905971869) (lf 61029808136231) (lf 3342703) (lf 139100905971869)))) (node (node (node (lf 1409359877) (lf 1614019) (lf 132506789404841) (lf 3506557)) (node (lf 46732801122323) (lf 5436465223) (lf 9224480056518695862450) (lf 1572971)) (node (lf 125906229469349) (lf 188022327492678) (lf 1144052859925168320) (lf 125906229469349)) (node (lf 132503030800529) (lf 69825498701903) (lf 3457357) (lf 132503030800529))) (node (node (lf 10134560903) (lf 1026932878448541828) (lf 68727060930605) (lf 16644276252)) (node (lf 18790645768) (lf 16040714383) (lf 2056315) (lf 123159664394326)) (node (lf 10994736881380318609442) (lf 136354476007638) (lf 3408153) (lf 10994736881380318609442)) (node (lf 20804255794) (lf 14967038159) (lf 3178845) (lf 20804255794))) (node (node (lf 92918464454789) (lf 5436383241) (lf 69826438291535) (lf 1376323)) (node (lf 8117414155484147122316) (lf 1080978823360118928) (lf 1711436586065559612) (lf 2031851)) (node (lf 12684992677) (lf 68725718605909) (lf 3506479) (lf 12684992677)) (node (lf 1548349) (lf 1876069) (lf 3539301) (lf 1548349))) (node (node (lf 26939175854089) (lf 6241787981) (lf 1007699) (lf 123157382692916)) (node (lf 123705863938193) (lf 1744981) (lf 17114833089) (lf 123705863938193)) (node (lf 16040468655) (lf 121510733455517) (lf 3211583) (lf 16040468655)) (node (lf 8523341883) (lf 128108608413863) (lf 3457393) (lf 8523341883)))) (node (node (node (lf 4630814725) (lf 5704884293) (lf 893035) (lf 3408255)) (node (lf 5704425477) (lf 5302181903) (lf 16980549861) (lf 16913006716)) (node (lf 1368103) (lf 118211661586583) (lf 3260675) (lf 1368103)) (node (lf 3557187603) (lf 12913288357932669026382) (lf 3375445) (lf 3557187603))) (node (node (lf 11208351879) (lf 6912925767) (lf 132507057823949) (lf 1376419)) (node (lf 12550643867) (lf 7583965263) (lf 8523833435) (lf 139652339056726)) (node (lf 1925295) (lf 6241869907) (lf 3522841) (lf 1925295)) (node (lf 16711688373) (lf 53332690051153) (lf 3318163) (lf 16711688373))) (node (node (lf 95118293082253) (lf 1477237857751449608) (lf 132507192058063) (lf 15033761888)) (node (lf 999887088542466190) (lf 5839167571) (lf 16980484317) (lf 16644964464)) (node (lf 15906218125) (lf 53332555767837) (lf 3391797) (lf 15906218125)) (node (lf 68723570810925) (lf 9003074085041039229124) (lf 3457383) (lf 68723570810925))) (node (node (lf 7674638256168252850312) (lf 100344827939109294114897932) (lf 679987) (lf 15772057652)) (node (lf 319523) (lf 1531270608053633044) (lf 17114734785) (lf 319523)) (node (lf 12819226767) (lf 123709890863261) (lf 3375433) (lf 12819226767)) (node (lf 12953575599) (lf 8781695141208057757862) (lf 3359091) (lf 12953575599))))) (node (node (node (node (lf 1204357) (lf 1581247) (lf 7047274597) (lf 3187075)) (node (lf 12013707411) (lf 14832738501) (lf 2007251) (lf 1572931)) (node (lf 1859747) (lf 9003002018649834406036) (lf 16980517057) (lf 1859747)) (node (lf 1369121227842879504) (lf 9298167940976811344076) (lf 3539273) (lf 1369121227842879504))) (node (node (lf 11074183301) (lf 55531042021381) (lf 1958123) (lf 85771570872336)) (node (lf 117108525670533) (lf 14966989007) (lf 16712130791) (lf 2031811)) (node (lf 127004935774343) (lf 9076798002144061472918) (lf 3449251) (lf 127004935774343)) (node (lf 1482805) (lf 140202833862871) (lf 3539285) (lf 1482805))) (node (node (lf 7305658333200028598407) (lf 118211393151111) (lf 9298240007368015970476) (lf 15033720928)) (node (lf 88521223397525) (lf 6510223377) (lf 17114816699) (lf 139653010145376)) (node (lf 3288702989) (lf 16846151899) (lf 3309863) (lf 3288702989)) (node (lf 1531963) (lf 15101321433) (lf 3490145) (lf 1531963))) (node (node (lf 113809185431687) (lf 1794253) (lf 9372026984762365821102) (lf 16107503728)) (node (lf 10805813393) (lf 6107586579) (lf 1720444884832075870) (lf 139654889193596)) (node (lf 7449485359) (lf 68725718556701) (lf 3359031) (lf 7449485359)) (node (lf 139100906021021) (lf 9003074085041038983332) (lf 3342701) (lf 139100906021021)))) (node (node (node (lf 1597587) (lf 581699) (lf 136904835916005) (lf 3416479)) (node (lf 1220629) (lf 15906480269) (lf 2056419) (lf 15033958496)) (node (lf 10773348923200854310916) (lf 1761367) (lf 16711950529) (lf 10773348923200854310916)) (node (lf 106114751766673) (lf 69825498701915) (lf 3260747) (lf 106114751766673))) (node (node (lf 1105927) (lf 125907840311429) (lf 62129722662989) (lf 11275567132)) (node (lf 14429642887) (lf 16040714439) (lf 16577781975) (lf 131955623329876)) (node (lf 11342766217) (lf 136904298930391) (lf 3383707) (lf 11342766217)) (node (lf 1387137825643986964) (lf 14967070935) (lf 3473751) (lf 1387137825643986964))) (node (node (lf 73733) (lf 1035941177349128326) (lf 62129856897071) (lf 17046683683)) (node (lf 8117288054694580748428) (lf 123709085556881) (lf 68726792364093) (lf 139653278580836)) (node (lf 7315234853) (lf 53332555817045) (lf 3260715) (lf 7315234853)) (node (lf 12550824091) (lf 6913040483) (lf 3391845) (lf 12550824091))) (node (node (lf 13892706439) (lf 1794243) (lf 13577312605488242360368) (lf 12886376500)) (node (lf 15100813457) (lf 14698602707) (lf 17114816735) (lf 15100813457)) (node (lf 4228243471) (lf 123709890978005) (lf 3506487) (lf 4228243471)) (node (lf 139100905906333) (lf 13208364209916567371846) (lf 3375473) (lf 139100905906333)))) (node (node (node (lf 2483101701) (lf 1630403) (lf 136904835915945) (lf 3539325)) (node (lf 1946329093) (lf 6376005711) (lf 16980582645) (lf 1925312)) (node (lf 125905424130181) (lf 188022797295686) (lf 3195139) (lf 125905424130181)) (node (lf 132504104607889) (lf 69825364451415) (lf 3490125) (lf 132504104607889))) (node (node (lf 11208302727) (lf 1630279) (lf 68726792429645) (lf 138548935098396)) (node (lf 2293768) (lf 8781650092566125265038) (lf 8523849851) (lf 15772336214)) (node (lf 1433773) (lf 136354476007636) (lf 3424537) (lf 1433773)) (node (lf 20804157478) (lf 17114587351) (lf 3277149) (lf 20804157478))) (node (node (lf 86321394720901) (lf 7046995977) (lf 69826438291503) (lf 1597608)) (node (lf 8117414157133615890572) (lf 1080987069898670224) (lf 1711436585126035516) (lf 16913358972)) (node (lf 11611185293) (lf 68725718605853) (lf 3178801) (lf 11611185293)) (node (lf 33539064504349) (lf 13134568226422340206660) (lf 3359079) (lf 33539064504349))) (node (node (lf 114910844559503) (lf 7315529805) (lf 1007667) (lf 125356405981236)) (node (lf 123708011454621) (lf 51132995624981) (lf 17114800369) (lf 123708011454621)) (node (lf 12819226791) (lf 139103053766813) (lf 3277119) (lf 12819226791)) (node (lf 8523341871) (lf 127008828350631) (lf 3482023) (lf 8523341871)))) (node (node (node (lf 9463472261) (lf 6778626117) (lf 909419) (lf 3441023)) (node (lf 5704687637) (lf 7449862223) (lf 16980549845) (lf 17047224446)) (node (lf 6912598055) (lf 9076798002144061571270) (lf 3293443) (lf 6912598055)) (node (lf 417811) (lf 12913288357382577635406) (lf 3391829) (lf 417811))) (node (node (lf 13355835527) (lf 5839052807) (lf 139104127590605) (lf 1572899)) (node (lf 14698127515) (lf 62128917192783) (lf 8523833403) (lf 125359358771296)) (node (lf 1925307) (lf 6376087635) (lf 3227941) (lf 1925307)) (node (lf 16711590057) (lf 1585320401457348688) (lf 3375457) (lf 16711590057))) (node (node (lf 112710479126669) (lf 1477237857751433224) (lf 140203773452495) (lf 15302197348)) (node (lf 999903581619568790) (lf 6107603027) (lf 16980484285) (lf 138554572243056)) (node (lf 8707709976289488437388) (lf 68725987057741) (lf 3424565) (lf 8707709976289488437388)) (node (lf 68723570810909) (lf 9003074085041039229092) (lf 3506535) (lf 68723570810909))) (node (node (lf 7674638256168252833928) (lf 14027432133) (lf 1666398938913718322) (lf 131953475846196)) (node (lf 811043) (lf 1531274456545656852) (lf 17114603713) (lf 811043)) (node (lf 16040583343) (lf 139103053717709) (lf 3408201) (lf 16040583343)) (node (lf 17114341567) (lf 9076843046387410583718) (lf 3391859) (lf 17114341567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x170a374c23d0621 0x13aa29bc5370c0a 0xb7418946eb896e 0x5540ab80cc8ddb) (w 0x55e23a84ea82ab 0x17c4377c60f0b9d 0x18e14580628de3 0x664379c09f0359)) (q (w 0x12b41d9831e8deb 0x1bde30d85a88767 0x186c2b346f98afa 0x6d437ec5330df7) (w 0x27c37fc1990166 0x1c0e307860c8e03 0xf0426887058b82 0xf8424283e68e0f))) (q (q (w 0xf9e0c0807087c3 0x14ca242c44b09d1 0x11dc0da47098dee 0x14ac30f856f09d6) (w 0x1c2e2d685b10a4e 0x42386c47d0625 0xc0c1838029014a 0xc3424383048e1f)) (q (w 0xc362488306860b 0xbea388c1990369 0x12bc127471385ba 0x186238ac3210646) (w 0x1c6630587178c36 0xc86190848d064d 0x1344193c7030be1 0x2640d6471b88d6)))) (q (q (q (w 0x1c7e27986848e3b 0x1c8628285030d1d 0x1c84362850f0d39 0x7ec0fe81408d8b) (w 0x1c961e783ee8e47 0x1c9e2d4861b0b39 0x3c636180f10d35 0x17f629785fd08fd)) (q (w 0x1ca627d84f30d39 0x1ca437385050d3d 0x1cb6304858a8e57 0x1864397c61b0b7d) (w 0x157a399c3c30e63 0x16fc1e147358c0a 0x1ce627a869a8e6f 0x1cee39586e30dca))) (q (q (w 0x16be2ee85f70b5d 0x167a39ec6fb0ab5 0x15740d7473f8c1e 0x1cbc2d447418a4a) (w 0x14942e083c48e5f 0x14bc2df83c48e87 0x1d0e3a1859e8e8b 0x139a2e3c5c90b8d)) (q (w 0x18142d04747896e 0x14ac2b181ae8b43 0xea419147498b4a 0x1d3623a84e68e97) (w 0x183c2e0474f8622 0x1d4e25b84e88ea3 0x5ae0b7816b0365 0x17ba0b7c199035d))))) (q (q (q (q (w 0x127c35847558c36 0x183c2f84757892e 0x15442de85908eb3 0x1d3a3adc13504c2) (w 0x154a14ec29d0542 0x9c2150c1350a46 0x15722a9c3750702 0x1a9c008474f8c1e)) (q (w 0x17242b146a78c9a 0x1d263a482fc8ebb 0x174e2e985f70b45 0x16923a1c74305fd) (w 0x186c2eb475f8b92 0x1d861bb82708baf 0x4d23b1c47d05f9 0x1d5430c45518aa2))) (q (q (w 0xd0414382708c33 0xbcc060834a8eab 0xbce0ab83128183 0x6f4095813b0349) (w 0x6da3b2c1030382 0x18423b3c52f0ace 0x13540d687358e6a 0x1da604c836303be)) (q (w 0x13522a9c5530e1d 0x1d54183470f8e6a 0x13bc26447558612 0x13be09e813b068e) (w 0xc1a38ac7550e29 0x6b23aac49509b6 0x20c008476b88fa 0xc0c18383230052)))) (q (q (q (w 0x1db61748343068e 0x1d9404580870e29 0x1c56174849b0386 0x4ac27d813b0991) (w 0x154a3b2c1030386 0x40c10b824d05d2 0x18142d6476f808a 0x1dc618885ad8c3e)) (q (w 0x170c3b9c6050b01 0x15aa3bbc25d0eeb 0x14622b5c61f0c0a 0x56422347798c06) (w 0x16320acc3dd07c6 0x1de613080030ef2 0xf143bdc70509a9 0x1dfe11881588efb))) (q (q (w 0x16323c0c1990355 0x183c2bf47838c06 0xd2a3c2c2590b3e 0xf7a1bbc0bf06ee) (w 0x130c24a4787887e 0x440a087898346 0xf741ef822f0226 0x6640d9478b887e)) (q (w 0x79c0f781408f1b 0xe161c2876083cf 0x4422280290521 0x2f404282710282) (w 0x79c06b80d3017e 0x13040604445870a 0x17c02b82710022 0x57a060c385088a)))))) (q (q (q (q (q (w 0x2140a08011004e 0x138406b80d30986 0xb4c141828500ee 0x5e403881e70182) (w 0x81203bc3850206 0x30607180dd039a 0x14820e6c6fb0af9 0x131424a42058a46)) (q (w 0x70409c8515034a 0xbbc1198007088e 0xe160df827102b2 0xe14144812d07c5) (w 0x111608183bb042e 0xbe4290c47907ad 0x148e292859f0b9e 0x167e31185c7077d))) (q (q (w 0x15bc2e7c5c90b61 0x14bc2df83c08ec3 0xd6c16e83110b52 0xf143a8855c8f1f) (w 0xb141e14751835a 0x1e4e38283c48f23 0x9323cac2210d21 0x70432d4797842e)) (q (w 0x1e6e16283c48f33 0x1c4a3cec5250b82 0x1dec1e0479f813e 0x1e8626381408ef7) (w 0xc5c3d1c761036d 0x1e9e1c987a58332 0x19ba2c2c5c90b09 0x70434547a98f4a)))) (q (q (q (w 0x14f6296853c8f57 0xbe23d6c22105fd 0x168430847af8442 0x86c26882ff0f63) (w 0x1ece1ef83e30856 0x1ed626a847505f5 0x149c29586110b4a 0x169637a855f0ac6)) (q (w 0xa3dbc1c10d21 0x1eca28cc51b0a32 0x12641ee451b8932 0x19dc0de86908f73) (w 0x1ef605e80de8f77 0x13423dfc2210ced 0x14b42b847c184f6 0x10b4286867e8ae3))) (q (q (w 0x194a3e1c6770cde 0x2f406947c58a1a 0x5be04f816e8f8f 0x15923e4c47d036d) (w 0x1d9c2ce452d8a5a 0x15fc12c45658332 0x183420582c50a4a 0x1efc28684d10cfe)) (q (w 0x14961ad866f0f86 0xd6c08e856505fd 0x88425b8525013e 0x70432f4525846e) (w 0x149629285658d22 0x1844293855f02dd 0xac3dc842b09a2 0x40c09581370236))))) (q (q (q (q (w 0x27c28d812d0212 0x704328451b896e 0x149428d866f0abf 0xd6c1fb83f5008a) (w 0x132409d812a8a37 0xbc40d08267092a 0xf7c01580110466 0x11408182170f72)) (q (w 0x2b407245258932 0x5dc27784c90692 0x40c095813b02f2 0x68424a84e30996) (w 0xf8c08c801105e2 0x46624c8103094e 0x4ac09b87c5088d 0x10940df81190512))) (q (q (w 0xfd40228103042e 0x46628d84cb07ee 0x45411982690a49 0x4643dc83df0056) (w 0x129c10b84e30a36 0x132c17a83f707ea 0x1dd41e241198932 0x68610d83e282ef)) (q (w 0x9a633684fb0ca5 0x126417a844507bd 0x131c0d184948693 0x44c008814105e2) (w 0x85c28a8349022e 0x126402281030776 0x13dc34f43498d2e 0x9a42658349088b)))) (q (q (q (w 0x46413481250382 0x9141fb83f5094e 0x8843c282fe8233 0x1b84367840b058a) (w 0xd26162825884d3 0x168c29485830816 0x1a443ca869905fe 0x1112134c26909f6)) (q (w 0x146c13484458a1a 0xd6c11b81a7013e 0x153409a42698232 0x13443d882fa898f) (w 0x149623983d689df 0x14342a6c1bf0ca5 0x16362c682608b47 0x132c1dd81bd0a29))) (q (q (w 0x146e28d85a309c6 0x17142d1c5f70be9 0x19463ba82588beb 0x8843c2c40b078a) (w 0x13dc333865f058a 0x8dc0df866d06b6 0x19fc16287848f87 0x1a1433b87bf09ee)) (q (w 0x464134851b0f86 0x96208cc23706b6 0x1b3a134c2210816 0x1b7a28dc6cd09e6) (w 0x1b82366c4f309ee 0x1b3636686e70a02 0x1b3e34281bf0cd9 0x13141d880bf0695))))))) (q (q (q (q (q (q (w 0x1b7e0df866a8763 0x14e4059809f0d06 0xb1413485830a52 0x1a123c2c2370d9a) (w 0x2cc3dfc09f037e 0x14e43c284f30cda 0xb1413485830a52 0x146e28d86cd046e)) (q (w 0xf7c1f182890709 0x19ac24c8103025a 0x85c36b86e709ee 0xfdc1fa83bb094e) (w 0xbc43c44385848a 0x45c08980110282 0x18e41ae87428a53 0x9424a81cf01aa))) (q (q (w 0x9c411982ef0052 0x10fc10d87bf0282 0x137c26e84d90882 0x49429483df07c6) (w 0x13cc36d82c50cda 0x40c25382170d9a 0x9141fb83f5008a 0xbd428d83850932)) (q (w 0x1574307853481ab 0x137e3b181ae870b 0x194a28dc58504b1 0x6ba294c505025a) (w 0x140434c4585813e 0x1b9e280867e8d9b 0x1a42366c1c10d99 0xb14134825b0342)))) (q (q (q (w 0x1de03b80c08343 0x14e4060c5f70b05 0x68605c81a10b07 0x69203bc0e700ed) (w 0x73c0a0408d811a 0x1364220834b092a 0x1e2c1ef827109ba 0x1e162c180b889bb)) (q (w 0x13761ef842509b9 0x66413481cd036d 0x13743378691058a 0x1d0a0e6c237042e) (w 0x2ac1ae802d0436 0x18ac02d80770c62 0x9c404f81a100a2 0x8dc34b866f058a))) (q (q (w 0x40c00882f50776 0x85c02284e308d2 0x73417882ef063a 0xfd4022811d0206) (w 0x16e092824507ee 0x1a4203bc38b0785 0x170c293858104d2 0x1de11b82c500ee)) (q (w 0x1e1c21283af04e1 0x6fc02d807707be 0x9141fb8217025e 0xfd40e08529092e) (w 0x46406a86cd094e 0x144314405b8ca6 0x16e282805a80ef 0x2ae05c85370789))))) (q (q (q (q (w 0x14d206ac44107bd 0x6fc095412f8e7e 0x1a740e0866a8343 0xc7605d80de839b) (w 0x16e08c805b0399 0xc5208cc6f70ab5 0x137616e80b30e12 0x1b7c341809f046e)) (q (w 0xc52293c05b0d76 0x18a60cc85298f46 0x18a2341c3930f1d 0x10a43d046bb85ba) (w 0xbec09780b28d9b 0x10b43dc87ba8dbf 0x86c23b84d10856 0x182c2b782f9036e))) (q (q (w 0x16c4297852b0b3a 0x13dc34c83150b52 0x47436782dd09f6 0x8dc1ad83f707ea) (w 0x8dc35d82370d06 0x1e6434643f5823a 0x149c02d83f50a57 0x11408181a087eb)) (q (w 0x14bc2d483148343 0x194a293c2fb0b3a 0x4743d481a1024a 0x132c39582370726) (w 0xfd4282805b0d1a 0x68605d80b080b7 0x2e21fac5bf0f21 0x4aa2d8c09b009e)))) (q (q (q (w 0x141434546838206 0x1a32367c05b0d77 0x4fc13847098726 0x22c1b9813f834a) (w 0xc243aa8307050e 0xdcc09f84948eab 0xa418184db06fe 0xc8c3aa80830022)) (q (w 0x85c122832d05d2 0xfdc0228103094e 0xe2c2828709092e 0x102c32883c2827f) (w 0x1d9c2df44db858a 0x1a640cc82c50786 0x4fc280811d0cde 0x132c39586cf0a0a))) (q (q (w 0xc5209fc5050a9a 0x6f432946cf8f92 0x8c41f14709837e 0x159c2d486ce8eab) (w 0x16a604d80b88acf 0x16c367c7ab0cb1 0x1a5c2a9863080b7 0x4f42a9862e8f0f)) (q (w 0x85c3c381c10256 0x4ae24d80450206 0x66409587690399 0x12543b687648257) (w 0x4aa09ec1c10e2a 0x1a72095c2e9065a 0x125436b87150382 0xba409584b5096e)))))) (q (q (q (q (q (w 0x129c10b8245065a 0x1c2409f83f7008a 0x1e5a095c05b0936 0x2ec0684553808a) (w 0x4ac3d3852a8daf 0x1ea095c237023a 0x11dc26a471580ba 0xcb43b74765835a)) (q (w 0x6b23b6c49b0aa6 0x264059853b0eba 0x1341af87788ebb 0x2cc05b83c50136) (w 0x14cc2df82c50edf 0xb941c885670a5e 0x8dc31487a5071a 0x1a54343863f023a))) (q (q (w 0x1d423c4c13f0d3a 0xb1404c836303be 0x91419682e90f0e 0x13dc34c87890d1a) (w 0x40c10b869f0d3a 0x16c24d813f008a 0x15723a8c1990256 0x2640ef81ad0f3a)) (q (w 0x1d142b347878332 0x1db412286bd058a 0x47411b87870c72 0x1dba3a2c6db00b6) (w 0x159c29785330b7e 0x1af431482c505ca 0x18e43b68293048a 0x8dc3a2836306a2)))) (q (q (q (w 0x193c36c805b023a 0x1cac37086db0d52 0x4ac3a884fb0a1a 0xc5c39783c28257) (w 0x2da2b3c3930a5f 0x8c418245838b06 0x196c1c9866c8c73 0x19fc16285668c9f)) (q (w 0x19cc27d850d0d0a 0x1c2411b812b0cde 0x4f43374567848a 0xba4196812b0cfa) (w 0xfdc10b8103049a 0x159c24d8709027e 0x116253804500b6 0x16e30a85630ec9))) (q (q (w 0xb4a081c2c50a5d 0x4ae03e8079050a 0xc8a09ec42d09a1 0x73c24a413f85d2) (w 0x77426941d183a2 0x1cb42dc424d886a 0xe7e1cf83f784c2 0x1c20e5c1cb03e1)) (q (w 0x77c318417982f2 0x139c30c846c83e3 0x19ce39e81ac8acf 0x114363850f0d3d) (w 0x19fe14483de8cfb 0xa941e5468587c6 0x1af617483088d53 0x1b1e27c84fb0d1d))))) (q (q (q (q (w 0x2ca33ec0450cfa 0x15762ae860f0a6a 0x1b6618a847907dd 0x139a36dc2c904b9) (w 0x186423746e18896 0xf4c1ff472d89ce 0xc7a397c4a7081e 0xe8418f473d874a)) (q (w 0xbc4192474585de 0x1bb439382fa8ea3 0x78c0f481408e4f 0x1d96157846683c7) (w 0x149a3b6c6050be5 0xfba293c2dd047a 0x18142e8476f88e6 0x174e2e983d68ba3))) (q (q (w 0x1772396c4b70e59 0x10b426945dd8bee 0x1e2e12a83da8f13 0xffa2c0c76d0b01) (w 0x4fa3b6c11d046e 0xe41ff413f8656 0x134419384708f1f 0x1e46164825e864f)) (q (w 0xc9a102c2050005 0xe9c1904327896e 0x11bc2c0825c874f 0xfc23cec2c90896) (w 0x1d6423647a1879e 0x12d4270460d8c1a 0x18142ed47598856 0x181616e87268bb7)))) (q (q (q (w 0x15e20a9c15307bd 0xf9a393c2610f06 0x9403142b5856a 0xf601e817880c7) (w 0x13220bcc1050349 0x109c23241a58852 0x93e10b824e87cf 0x8d2119c2150465)) (q (w 0x109c2334235842a 0x109621284468853 0x23208dc1010235 0x109c3b2408d839e) (w 0x109e20e843a839f 0x48a21cc41d0871 0x83411440fd81fa 0x8a610782428247))) (q (q (w 0xf42121c41f08b1 0x3ec08743d18842 0x35624e80d481f7 0xa72087c4a10ea9) (w 0x12843bf429d8732 0x111e204879c8877 0xa22cc51f0005 0x147400144658a2e)) (q (w 0x119e2a481348007 0x4d2264c54b0269 0x15540b941358a9e 0x145e2c4826082e7) (w 0x98228ec58b04c1 0x1644130451f8b1e 0x9862c982608a93 0x9f22a5c59704f9)))))))) (q (q (q (q (q (q (q (w 0x1664151427d8b2a 0xa8e2cd82a28a9f 0x11fa1e8c5cd07a1 0x180423f45558bfe) (w 0x153e30d854e88ff 0x9f22aac60f0aa9 0x17dc151427d8bee 0x14ee2e4853a8547)) (q (w 0x119a2a5c5c90a95 0x181c28b44678c0e 0x119630484648a2f 0x1472264c6090991) (w 0x180c29f451d8c12 0x151630185448a7f 0x15ea2bcc6030af1 0x180c1e8457b8c06))) (q (q (w 0xe2f5800287a3 0x147a09ac5eb0269 0x16f422c451f8bd6 0x15262de854888b3) (w 0x42135c26b0021 0x85400842198432 0x85e10b8010842b 0x42132c2650021)) (q (w 0x195c008426f84de 0x162e34480108b13 0x422c7c6a10021 0x3c13840118d46) (w 0x16463218270801f 0x9c2004c00904e1 0x19242c8400d801a 0x236082808c84e3)))) (q (q (q (w 0x162207fc0ff07a1 0x19042c541058c7a 0x1626322858e87a3 0x1a9a008c6470021) (w 0x1b54004800d001e 0x18942b881b48b17 0xb9411f85188b1f 0x1de22c8c313062e)) (q (w 0x97a2c9c2e105be 0x4bc17f4595858a 0x97a2cbc0b9025f 0x1d8c0d6417782ee) (w 0x5022ccc74f0e7e 0xdda2cdc18f0316 0xdde26083af05de 0x109e2a485e5084d))) (q (q (w 0x6d22dec19f0369 0xc29845c988fa 0x18ac07386308007 0xed41d7858a8a63) (w 0x3400783d08b9b 0x1d6427345e58012 0x6ca2f5c45108d6 0x17403c41b388ee)) (q (w 0x17fe1ad83c48bef 0x7240fc81350aed 0xa2c01282348aef 0x180e25d84d48c03) (w 0x181e05680af0d4d 0x18260b2816709d1 0x1822307c08f0171 0x6ce0b281630366))))) (q (q (q (q (w 0x5960b281630371 0x1a7a001c0030145 0x58c3d040a3876e 0xf3c1eb41b982ce) (w 0x190e174830a8c37 0x2ca322c52509a5 0x1a5c2f246478a76 0x17a62f482428bcb)) (q (w 0xada324c4bf09d1 0x1ac166845d048a 0x342c442cd876a 0x117635b800f0012) (w 0x195e1e1877504bd 0xf12344c2e90651 0x183c32146a18eee 0x1a8e2e5821b0a7a))) (q (q (w 0xc82353c3c30cae 0x97a35bc6070b9a 0x162a3aac5390182 0xa1c11a475984e6) (w 0x8d23b1c3070612 0xc2414387658012 0x15c42f04287860e 0xe541c785488bc3)) (q (w 0xe541c7858c8eeb 0xba419683068eef 0xebc1da85e48ef3 0x1e0e15784f08eff) (w 0x1e7605c85370785 0x148e1ad842d0a45 0xffc1fc817b0d05 0x1e9e17882188f43)))) (q (q (q (w 0x1ea61e0873109cd 0x2da3ddc06500f1 0x13411447bf809a 0x6da114c25f04b2) (w 0x1f0e2a884590242 0x7e03e801f00f5 0xfea3e2c3ad063d 0x129427183f90cfa)) (q (w 0x20c0048216894b 0xc0c184837906de 0xb141df467d8086 0x112c25b871a8f93) (w 0x3740be80708e37 0x12dc2b3407181be 0x126c18440dd8896 0x111e11e844682fb))) (q (q (w 0xc4a01bc0370f1d 0xf061e085bf0dee 0x1bb206dc06901b5 0xab412745678dee) (w 0x8ec1f746ed8646 0x17d41e2478f889a 0x1e4c26b47cb88de 0x1f3622084e08f27)) (q (w 0x1f3e1fc804507f5 0x1f4620783d30f71 0xc5a3e9c2e90649 0xf4c3e747d5847a) (w 0x16323ebc4a7081e 0xa742a747d98b22 0x1c5c37b84510472 0x153e2d783ee853b)))))) (q (q (q (q (q (w 0x11aa2d7c5af07e5 0x112c37086198c32 0x111e02884468fb7 0x1b623eec0510f21) (w 0x14ca36cc6f70bae 0x15f412e45678ace 0xbf23f0c6d90fbf 0xb8c1e045218a42)) (q (w 0x135a1e0c351071a 0xd7c219879b0e0a 0x1f8e1e984948e0b 0x6640d647e58932) (w 0xc0c01483068fcf 0x19523f5c49b0fd3 0x2ca3f6c6870382 0x264059412f825e))) (q (q (w 0x1fc622487d68fdf 0x1aa23f9c5a105f1 0x12bc19246a9874a 0x1fde29f80fa8feb) (w 0xc8a2eac52d0ba9 0x1d2a3fcc4a9065a 0x83c18c474b865e 0x14b40d7420f8422)) (q (w 0xc7c02183228633 0x12a4174832d0ff7 0x4a415984288ffb 0xca2094c3ff07f2) (w 0x142c09447ff815e 0x10419783a70642 0x4a6254824b07fe 0xe9e1eb86f108d5)))) (q (q (q (w 0x2da378c4430235 0x91c194480180a2 0x122424887fa9007 0x201e0cc8554900b) (w 0x1092404c2ed060d 0x56c212480b82ba 0x203e17787fa901b 0x1fa276c73309d9)) (q (w 0x204e168881180be 0x1a9240ac24f063d 0xebc19147ed8fda 0xbbc191481785de) (w 0x30e06181d29033 0x6da0e9c09f0165 0x92c3d3481b8e1a 0x1e9e25783210646))) (q (q (w 0xdf61be805f019d 0x1e5a0bac1750851 0x20761fd83fd095e 0x207e0fa81f70eb5) (w 0x1e3a410c02b0235 0x1c340da478f8812 0x169a411c6f70df6 0xbbc3e248258ae2)) (q (w 0x1fdc26347c5895a 0x6ac0a784d68fef 0x135e381874f03ba 0xc4a179c39305e5) (w 0x1e8c189474d8e9a 0x209e2b584e88f47 0x1b82144c2890465 0xe4c27348298716))))) (q (q (q (q (w 0xd6c389482b896e 0x20be1578796905b 0x704325483187f6 0xf7231dc63f0c76) (w 0x116c252463f8506 0x1246248830a88b7 0x169222dc41308b5 0x128430044a586b6)) (q (w 0x180618380d7060a 0x23405f81a50929 0x84c07f408d83a2 0x696147880a81ff) (w 0x1fe20e8c49b0ef1 0x129c3e7421385d2 0x1d2e254874a8c97 0xdf23bcc4a70fc9))) (q (q (w 0x1074213437d81ea 0xa761cc829c884f 0xb5e16c826305ad 0xb661fe848b0801) (w 0x1d4214ec2bd0539 0xd6413043fd8106 0x4340d74401869e 0x1bec37b881a8917)) (q (w 0x8f417283148ea3 0x6bc2ea83d88f9f 0x159e2b380b287b3 0xe722eac23d07dd) (w 0xc5228ec51d0b72 0x10bc1eb45b9847a 0x6da3f2c479043e 0x1184278419f833e)))) (q (q (q (w 0x58c0b6846e8ff3 0x11bc0a484269017 0x1ccc370442788d6 0xe5c1cc875a9037) (w 0x18ec23248338c76 0x164e31d859288cb 0x1462102c63b0409 0x18ec22c45198c76)) (q (w 0x154631d855088b3 0x131a150c63b0541 0x18ec23344c78c76 0x132631d84c888cf) (w 0x164209ac63b0269 0x18ec3ad45918c76 0xe31d80028eb7 0x1f0a2bbc63b0aed))) (q (q (w 0x18ec3ec47c38c76 0x207e31d881e8fb3 0x3f231dc63b0fed 0x16da3fbc4590a8e) (w 0xb1436e451f8a3e 0x20de1028260906b 0x115c0fb88270f19 0x10dc3ad4457823e)) (q (w 0x5740ad80d6904f 0x145c2da836a9073 0x1e9c12783208a2f 0x49c12583fe8b6b) (w 0xe342c6483b895e 0x87441b483d8722 0x20fe0ec875a906f 0xca23ffc24b0ffd))))))) (q (q (q (q (q (q (w 0x12dc2424841890e 0x1ff41748814890b 0x10d43ad48158952 0x211611e82589087) (w 0x20861ef882107b9 0x1552423c2e50aa9 0x172418a484981fe 0x34c01180d08b93)) (q (w 0x12e41aa84d08047 0x113e227875a9097 0x1752332c1c10cc9 0x206c2df84730bae) (w 0x112c16284090786 0x199434b484d8726 0xb141c983be8ccb 0x1c2c386858e8d2f))) (q (q (w 0x13443d887ae8b1f 0x1dc63b886e08e1b 0x187c23c85db0ba9 0x8f422586e10ee2) (w 0x169604f85a48bb7 0xbf23b8c03f049d 0x1ec604f87af8442 0x139a427c393062d)) (q (w 0x166222ac39508aa 0xf2a2ccc09f0442 0xc42428c3a90656 0xc4611e82e3072e) (w 0x1342429c4670bc5 0x134a42ac4b90676 0x1b8242bc4bb03b2 0x13242a14859896e)))) (q (q (q (w 0xa5c14c825890b7 0x216e42d80fc852f 0x35a31cc0a70c71 0x11cc1f8485d804a) (w 0x21860b8846e90bf 0x3ea0a8c15108e1 0x28428c48638442 0x199633286d48143)) (q (w 0x139a0fcc57503f1 0x2d22bac4e1096a 0xb7417e831504a6 0x98411f820484a7) (w 0x78409a85728dab 0x108c21085fc83c3 0xa5414d846a8ae7 0x12f625e8260852b))) (q (q (w 0xf72023c065008d 0x502206c3d3081a 0x199439141418cca 0x10ee332843a8e47) (w 0x5620f3c66503cd 0x19940f141598cca 0x26332800883c7 0x322cdc6650b35)) (q (w 0x1994007400d8cca 0xa1e3328286801f 0x19f23b2c6650ec9 0x207c28e46658cca) (w 0x3b407486268a3b 0x12c12e45318a62 0x2400781048097 0x19f610181408c4f))))) (q (q (q (q (w 0xc52432c4770355 0x80c3fc4867847e 0x10b41ed47f98956 0x21ae034807890d3) (w 0x34402e80bd0281 0x189a0f3c1e701ae 0x5a407e4627801a 0x67e0cf85bd01fb)) (q (w 0x8122dec223106d 0x16f241bc093013a 0x9d412c45bd841a 0x21b622984e884eb) (w 0x11b20a7c14f0355 0x52c07d41ab88a6 0x105c41883fe90df 0x21c60e783fa9063))) (q (q (w 0x1b8427387f10cf1 0x35608980d48cf3 0x162a3f8c0510c59 0xc52439c2cb059e) (w 0xeac2c545af8b5e 0x94e2e7825290eb 0x15a42b7873f0a76 0xa7411c87de90ef)) (q (w 0x1dbe225876e8fbf 0x6aa292c5250279 0xa414441ab8c12 0x1b7a014c3e307be) (w 0x10cc421428986b6 0xbe62e982f88dbf 0x2da0b6c16d09d1 0x8cc0ac45d38eaa)))) (q (q (q (w 0xbe611082f88eab 0x2d2421c1a70389 0x112416c4879809a 0x21f622f879690f7) (w 0x54e08981530265 0x6da43fc57f04d1 0x207c2744881823a 0x8f43f04883849a)) (q (w 0x207c38847e18896 0xd941aa875a910b 0x22260e0868e910f 0x6dc2bbc1690aed) (w 0x14f40e9488b8e22 0x214e4298438911b 0x8f437484730a9d 0x8043de454f8bb6))) (q (q (w 0x1ef605f80ce8dd3 0x20f2447c1dd0aed 0x129c41848918a8a 0x21ee11b887a9063) (w 0x1b0a2c0c58108d5 0x1a6c39d85090726 0x27c2b348938996 0x7240a581e0912b)) (q (w 0x726225854e8297 0x78623585f50785 0x1e822a7c72301bd 0xe4c2b345f5905e) (w 0x10243494567813e 0x159c2a6866e905f 0x1c84265872b0a0a 0x1b603681408a9b)))))) (q (q (q (q (q (w 0x159e365840b0db9 0xefa020c04107fd 0x21c41ff472b8b82 0x5bc43786f490e3) (w 0x201e403867a90df 0x153434088931129 0x1a6c2a686690376 0x1408d454d8a9a)) (q (w 0x225608e887a9127 0x332100c2010cf9 0x1f5c33b415d82ba 0x1134227467d8892) (w 0x1f9620587e4889f 0x2052108c2110b25 0x107436f4593865a 0x113e20f844e8dbf))) (q (q (w 0x67a2edc4090bb5 0x10240e4419f8002 0x1f7e15e87de8393 0xf8240ac2a507f1) (w 0xe8c43a48978466 0xfce2f083f290eb 0x14a22f0c7670a65 0x6ba23dc5af08f6)) (q (w 0xb2c1e545af8aba 0x14de29b80b29133 0x8c408780270609 0x15c05380d69137) (w 0x227e03580e2913b 0x1ac07182a700f9 0xbce17986e49143 0x43a451c79705b1)))) (q (q (q (w 0x152a452c3d3022e 0x10be217821f0586 0x76e0eb81db0aa1 0x164417187e50b19) (w 0xe4c14e854b8626 0x9fc11a48a78dee 0x66e0cd81ac9153 0x1d32455c2e50fed)) (q (w 0x213c3a88895912a 0x1b5e05286d6915b 0x22aa457c5030d35 0x208c3a8831303ee) (w 0x1d32455c7ed0dee 0x105c1c9884f10f6 0x6dc08e869b0d1e 0x14cc37d86f70e2e))) (q (q (w 0x1cec0cc88af0166 0x1c5c456487b8996 0x13aa456c3930dee 0x22aa457c5710c4a) (w 0x104401986cb0916 0x1bdc4568751109e 0x2cc29a85330e9e 0x6641f486c30726)) (q (w 0x21ec0e0873b0a12 0x22b438f487b8996 0x140c33a80b30a66 0x1c7e43d8681082e) (w 0x1c7c334487b8386 0x1c7c282887a8e3f 0x21ee01983168e3f 0x9c4006800f0429))))) (q (q (q (q (w 0xc2a10ac2310456 0x243b2800f0432 0xc1a138c271001a 0x87c36a48b1866a) (w 0x17a236ac25f04ba 0xc5c3a685910536 0xc4c0b881568537 0x213a0abc29b0e9a)) (q (w 0x1bdc3a888ab0066 0x1894179429b8726 0x138c388870b0ae2 0xc405b42f38726) (w 0xb6c45840318fee 0xbcc0fb80310f46 0x1fb4187829b0a66 0x142436183930332))) (q (q (w 0x1ac41c1875707d2 0x71404786350a9a 0x1c7c048809b0132 0x1d4443d88aa8063) (w 0xc434041c58dee 0xbce444865c8063 0x17a601885030062 0xa6e1f4829b07e9)) (q (w 0x70404d86990726 0xe4c04d829a87eb 0x1bdc38b81568537 0xfd414d866682af) (w 0x140438f80310bd2 0x70432c429b8062 0x19dc205859487eb 0xc33c801b002a)))) (q (q (q (w 0xc4c11f847505ca 0x1c5c37b86710a5e 0xf0c2e187730b7e 0x1d32001c393058a) (w 0x19c433d88a70cfa 0x6e38b86f70726 0x153428180030ce9 0x16fc377801a8007)) (q (w 0xe4c16283c30b82 0x140c33a8003012e 0xa6c018871f0dce 0x6e39c86e50007) (w 0xc633681c10d3d 0x6c27980030036 0x6e164804a8007 0x12e1cb82e30625))) (q (q (w 0x79a04bc2e50625 0xaa400641e781ce 0xe143f3429b84fe 0x6643ae42e58166) (w 0x165617584948a9b 0xfca2c1c58304b9 0xfce29481b708f2 0xfca2f4c88107fd)) (q (w 0x2a223dc47b08fa 0x19cc38846718106 0x19d640f81b48ce7 0x19de33384090cc1) (w 0x16e233cc82f0d31 0xfc071467b88fa 0x176c23a81c8807f 0xdb628f836c8393))))))))) (q (q (q (q (q (q (q (q (w 0x90e27381710485 0x48a28fc2390a95 0x6612e82590032 0x8122a5c2370bd1) (w 0xf72102c09b0122 0x7222edc28304fe 0xbac1d845e98716 0xfe42a983fa8763)) (q (w 0x147e28f83168aa7 0x19f628085070d35 0xe4c34981c90d31 0x12fc0fa84ea8dcf) (w 0x102c1108522897f 0xba4195831e8a47 0x121e243831e8e17 0xbea38fc2c51035))) (q (q (w 0xdbc1e547398ed6 0xeac44c47578746 0x9ee13d84388757 0x94e29d875f04a5) (w 0x186a3aec6ef0c35 0x34127461b8442 0x1204243476b854a 0xec61ba83b08903)) (q (w 0x1532243c4091089 0x54059454d83be 0x840994015816e 0x30a010c11707c6) (w 0xc7a061c4c303ca 0x4120f2c2170432 0x103c1f141058382 0x40e11e81029037)))) (q (q (q (w 0x19ca417c1dd107d 0x9e413a46738332 0xe6e1fb839a84eb 0xbea04ac0950141) (w 0x40434240a185c2 0x8e418b4101820e 0x19040e0863c820f 0x148c39543f78c9a)) (q (w 0x15640c3468586b6 0xb14342472b8992 0x19260fa86488d0b 0xc5241fc1f70dbd) (w 0x13e40e741198232 0x129c207872f07f6 0x21160d48868839f 0x1162128c25107ad))) (q (q (w 0x10a2049c093013a 0x2761ff83f902f6 0x17920bdc32d02f9 0x9bc135858b020a) (w 0xc0a082c3f704ca 0x11d409e42658656 0x774085886484d7 0x148c43f426f849a)) (q (w 0x6a43224523858a 0x1bbc38187af07b6 0x17521edc2210e7e 0x6ac3ad45d58896) (w 0x21961d087fa8f5f 0x1652434c4750629 0x18fc0ac44c5898a 0x11d423982f88b2b))))) (q (q (q (q (w 0x1196048846485f3 0x46616e81190de9 0x67e0cf8891012d 0x18fe28c883d0625) (w 0x1e603f82ab00f1 0xe1405b42ab81e6 0x21a4268487b8f02 0xe4415d852e90ff)) (q (w 0x4842f080b68a5f 0xba40bd4121809a 0xd04156821482f7 0x12bc17487a7064a) (w 0xfe4159831e864b 0xacc1904341895e 0x1043d042b3855e 0xe041ba80088083))) (q (q (w 0x12bc122873c87f3 0x33c0e580d68bc3 0x1cf61d088188397 0x1e8624c83d31035) (w 0x6c21d7c3af0429 0xe220a1c1450286 0xc5a1c4c26304da 0x1db637b87510eda)) (q (w 0x221a17cc2f90e19 0x117c16c470d88a2 0x2bc05681e49033 0x1405441e58f4e) (w 0x174412887248153 0xf3c30586110bae 0x18161c9860484a3 0x1baa2afc55f0d01)))) (q (q (q (w 0x2fc070458f8b1e 0x1c961c9858e8d03 0x21c19183470929 0x22c24a40878106) (w 0xc1c1848343064a 0x12bc25082e9010e 0x10f4206408787a6 0x14dc1e24309842a)) (q (w 0x1f14407824e8647 0x13c0268518864b 0xcb4174831e8687 0x39c07043478952) (w 0xa941a38386881b 0xfba1c3c28104da 0xb6c23c831f046e 0x1860308290892b))) (q (q (w 0xefa121c24309d5 0x20ea275c3950576 0x1fd23d3c3d30822 0x1d742f847c58496) (w 0x157e2af866e8ebb 0x85a1c4c3890b25 0xd1c3fe82130106 0x164e05787c4842f)) (q (w 0x1ef2054c00b0151 0x19403d466f86ea 0x166c0f187c680f7 0x1442c1418b8316) (w 0x128411886428f7b 0x1fac10b81d08f8b 0x200a3e3c2e9065a 0x1c0c32247f5815e)))))) (q (q (q (q (q (w 0x5fc21446458dde 0x10143ae846c8ffb 0x104406a446d8896 0xa2c11940d587a6) (w 0x10b4290475d804a 0x1486377873f0442 0x1e0a232c09b08c9 0xf62156c797055a)) (q (w 0x103c33443d988f2 0x131400647838822 0x8541ee44c588be 0x1bc43d048038942) (w 0x103c1e982151006 0x1f8e25087e28de3 0x6d60da80fd036d 0x5c637581710e8d))) (q (q (w 0x2292375c0bd01c1 0x7ec06144118822 0x7ee17788648187 0x7921a0c2450681) (w 0x10242ea41e5895e 0xa9e15383868bab 0x14ba0e7c3d3039d 0x3cc0c542398472)) (q (w 0xe1e10785908317 0x942297c4090fc1 0x83c28f4251880e 0x108c2108806841f) (w 0x69441c81ca8843 0x147e00481048847 0x90a2c8c0bf0176 0x12f42f68261072e)))) (q (q (q (w 0x1f861a180b6897b 0x20dc05948078eee 0x4f2407c0b7009a 0x77c38e481b896e) (w 0x20de02e80d28e3b 0x20ee0fe872303c6 0x1472404c0a51011 0xc5438883130532)) (q (w 0xf9a189c6fb0dee 0x91c07182b702fe 0x1e143ee417f815e 0x4240b7424780a2) (w 0x2fc1b8834a87cf 0x1d7408981ca8697 0x126421187d107be 0x152c26e437187a6))) (q (q (w 0xb842de442390ee 0xb8617f82fb05be 0x1d1a0b8c39302e1 0x1bdc2e444dd9066) (w 0x8b4182451d8df6 0x184416d87f28a97 0xd3406684d1011a 0x1d74117842b101a)) (q (w 0x1e841ef83710436 0x3ac0f281170052 0xcbc20c84a90996 0xf82014c3d30932) (w 0x14f4407408d8506 0x16f6407826086e3 0x179c13084391095 0x172624e87cc8873))))) (q (q (q (q (w 0xd7c1df827709a1 0x7e0c2801e84ef 0x11ac23781490e55 0x61615887708293) (w 0x1f020ddc1bb0abd 0xd7435942b184f2 0x78c0c5886a88df 0x8041dc80e08bcf)) (q (w 0x32406d81e28d67 0x7f40f140c981ce 0x63c39186ea81b7 0x1dbc37041fd8b36) (w 0xfb61f6884e8b37 0x4123aec35b05f5 0x12923b7c0a7014a 0x15cc2bb44a5813e))) (q (q (w 0x1c440ee8605036e 0xb741ad81990fce 0x16742d3852d0ae2 0x1d022b9c09f105a) (w 0x74c144853508fa 0xe8c1a54289813e 0x6760ce88468697 0x190a2bbc8570eb5)) (q (w 0xd8c31946058942 0x13ec214463386b6 0x8ac21247418a1a 0xf4c24c87a107be) (w 0x57208dc11b081e 0x5560aa83df02b6 0x1d02021c04301c5 0xac09b823304c6)))) (q (q (q (w 0xae24c87b91042 0x10ec118828d0fa1 0x56e20783d31136 0x137a0aec2a905a5) (w 0x17ec2f8852d0e7e 0x8be1178008851b 0x109600185030d69 0x10ee44e86d70209)) (q (w 0xbe6216840b05f1 0x8dc1c582db063d 0xd6c291868505f2 0x576142815c863f) (w 0x20aa26fc35b05f1 0x8e42c645238c32 0x742342c0910686 0x1443ce46b58706))) (q (q (w 0x1dc61fc87e880a3 0x1dc41e880a50ec5 0x14b41f387a08f0b 0xf9e3a185cb0436) (w 0xf0a02dc53b00b5 0xed41a347b98a6e 0x1c0c29247c1848a 0xc0a292c42d0dde)) (q (w 0x1f3624d82e9065a 0x1bdc060819f0da9 0x14cc29c821f0df6 0x8e41e080b70ba6) (w 0x41c3ec419f8fda 0x2cc37e81b4820f 0x1fb42a486850a8e 0x151e02682390332))))))) (q (q (q (q (q (q (w 0x2640ef805b0fdd 0x6b202dc63106c6 0x158c38881b7111e 0x191c2a4c1990ade) (w 0x6fc2af869d0d2a 0x18fa36ac03109e6 0xd7c18382db10ce 0x1e6c04787ed069a)) (q (w 0x1a6434a85cf0b8e 0x1a742b9868b0936 0x26c04884f309ee 0x20643c2463f8abe) (w 0x123c24983d3055a 0x5a43fb802f1062 0x1c440db81f3023a 0x24404d863f0ade))) (q (q (w 0x1a2c24d805b0daa 0x1a742af81990ae6 0xfa425884f3037e 0xc3c20b87ed094e) (w 0xfe42a5405b8062 0x1ac2fb41bf8012 0x16e0e0805a855b 0x15da247c23f062d)) (q (w 0x68c3bc4493849a 0x1c11944c38986 0x148417b83da8467 0xbde205842d0a4a) (w 0x17441eb847905f1 0x99c37842f98c22 0x4dc08d43d7898a 0x131633f87a087b7)))) (q (q (q (w 0x157a290c2210cb1 0x3428f454b8e12 0xbe440d400d801e 0xa5412c400f885a) (w 0x9662f8857f057a 0x1644067805705a9 0x1041594295800a 0xf4c2624041848a)) (q (w 0x13e401842b3881e 0x884205800e85f3 0x4ba262c35b001f 0x114436f451f8442) (w 0x134441f84e88aef 0x12dc3f686150c46 0x167438b875f0c92 0x50423080308ba3))) (q (q (w 0x71e22481c70c92 0x1cbc09688930d05 0x152c0d382af08c6 0xbac26087e2825b) (w 0x200c21f845c8983 0x130a22ec1790982 0x161434544c185da 0x130e0cc85350e9e)) (q (w 0x122a17ec82505f9 0x122e02785a9070a 0x10c4085828d08d5 0xa362c684c708a2) (w 0x14ec026856f0369 0xa342a281d30ba6 0xd3c38081f503ee 0x6643f6851f06b2))))) (q (q (q (q (w 0xa3620582c5013e 0x1a621ecc3d90e91 0x1a543488795051a 0x43608683d88863) (w 0x199c32f85210519 0xa3621881c10cc6 0x321ecc09b0915 0x136a1b9c37306fe)) (q (w 0x86c08283fd046e 0x1f1c3e687e90716 0x164c3e0837303a2 0x141434682e90d32) (w 0x69c0018497094e 0x152c258850107ee 0xdfc34583f506ff 0x8521bfc4cb0d8a))) (q (q (w 0x1f3400883fd810e 0x70c1b987a70822 0xba41e9840f0682 0x69c28184250d7e) (w 0x141425883f70a96 0x109628286908023 0x1e5c09d800b08b9 0x4ee1e9809d0852)) (q (w 0x50409384c10b11 0x129c09d846310e2 0xfdc2a581a70006 0x35420783d30a02) (w 0xff43e6413b8822 0xd043d38373020a 0x70c208813b05d2 0x10941e9840f0fae)))) (q (q (q (w 0x69c008850509e6 0x1aec25883f70a96 0x86c17e401186fe 0xb6c3d0811d036e) (w 0x9141a0812d0e5e 0xf4c008809f0332 0x14140e180d5081e 0x356258854b034e)) (q (w 0x1c5c2738695100d 0x5bc23a855b0986 0x9cc15981090e92 0x6643f6821b0466) (w 0xc4224809f05ea 0x5d401081050102 0x35404e8045092e 0x129c27980110fae))) (q (q (w 0x70c3d383d3081e 0x14042a581a70a0a 0x1de40458816825b 0x1f4421f84d9001a) (w 0x8408282f1025a 0x35404e8175008a 0x140424b84a70f4e 0x103c27987d707a6)) (q (w 0x152c0d385050386 0xc282868d0962 0xa32010c54b034e 0xbd4280854b07d2) (w 0x13cc01880210022 0x157438e40118e42 0x1162a6854a8043 0xdbc1bc82150ec9)))))) (q (q (q (q (q (w 0x1c2c09f87c70cca 0x178424d83f7094e 0x732045c3a905d2 0x1dc2022c011008a) (w 0xba4196849b0f82 0x4b600881cc81ab 0x17fa09dc5370bfd 0xd6c04f82c507ce)) (q (w 0x87440f413f8a96 0x1d7417f84eb067e 0x1d7c2e3874709d2 0x6bc2ad85630e2e) (w 0xc425b87b30212 0x77409f869908b6 0x103c3eb8449094a 0x6643f6849907a6))) (q (q (w 0x152c34a835b013e 0xe3c0fb8826827f 0x13ac3a384e909a2 0x116c2248031096e) (w 0x22120bac7ed0c96 0x134423f843705be 0x15c43f684b709d6 0x1d7c30a873f0b82)) (q (w 0x14b40b7810b0332 0xd6c04f87ad0b4e 0x5d41e68445043b 0x17042ce87170d2a) (w 0x42c3af86150e7e 0x14b437a81d902de 0xd6c04f87ad0b4e 0x137a119c4170a96)))) (q (q (q (w 0x1854119869904d6 0x1a4432987ad0ebe 0x152c04f835b027e 0x164c1e8413f825a) (w 0xba424d8763014a 0x1792119c32d01aa 0xf4404388090702 0x103c1a081c30f4e)) (q (w 0xba406a823307a6 0x18c4320849b065a 0x4fc2a581a70d16 0x4fe3df81b4810f) (w 0x18ba043c045010d 0x1d8c2c98105014a 0x8ce174832d0936 0x70411980d50c5d))) (q (q (w 0x1041ed874081ab 0xf4c20787d702b6 0x442a581a7094e 0x35419681c10a1a) (w 0xc7c28686668083 0x4b4253865f0cb2 0x197a06ac1c10082 0x56e32c8667098a)) (q (w 0x170430a83cd02e9 0x1cfc3af821d0e2e 0x27c3d686630b3a 0x12940ec81dd06b6) (w 0x56c32c865f0a96 0x4b401881c10966 0x35627d80d50082 0x152c0d3802b07bd))))) (q (q (q (q (w 0xae20783d30932 0x134408483190c2d 0xac25b842b0f66 0xf4c24c81990062) (w 0x152c04f87d7081e 0x4b427d81c106b6 0x1041fa80d50082 0x1972015c045010e)) (q (w 0x16f2020c1c10a1e 0x96429a836506aa 0x102c21682f7001e 0x1a4434586990f2a) (w 0x73428587ed0d2a 0xbe4020854b0022 0x104347832f0116 0x10444048104810f))) (q (q (w 0xfdc1d480288117 0x152c0d381c30a16 0x1a2c27c8031096e 0xa41bd808a8053) (w 0xcbc09481c30c62 0x12641e9840f05e6 0xac0e68041010e 0x114008854b034e)) (q (w 0xa434687990053 0x134c39a87e68053 0x114c30c886c8057 0xcc3b3404183ee) (w 0x13405b85830a66 0x11c40b38550808b 0x168c137885708d6 0x15a42b6874f0e06)))) (q (q (q (w 0x151c0cf4087885a 0x22e1e0819907b2 0x107c331852300b5 0x14942e040d58052) (w 0x102c1af821f0f36 0xfa406a808a8253 0x102c21680290a96 0x1a52045c129058a)) (q (w 0x191206ac6630382 0x6d42b4808704aa 0x13423284590a86 0x10b43f680b70166) (w 0x4a60cc83d90816 0x87c23a84b90625 0x1c0c322826f0f12 0x1fb429a85330e9e))) (q (q (w 0x4a20adc40b085a 0x4a60ad80b30122 0x1bec0db816910b5 0x24437f80b30a66) (w 0x124a000c1990002 0x11443487e5057a 0x21543fb823f10ce 0x1c440db820f02d2)) (q (w 0x1bbc38186fb0dee 0x10b43f685350a66 0x1160cc83d90816 0x15a404386ef0f15) (w 0x119422c8543036a 0x2dc059804d0352 0x7740ec8001008a 0xf6404580d50252)))))))) (q (q (q (q (q (q (q (w 0x6643f683e90816 0x116216854b0052 0x152c0d3850f0385 0x21c415783d6810f) (w 0x5e409b84990e5e 0x44002811b0272 0x17d4005854b034e 0xf4c014830f081e)) (q (w 0xe4c39b400b894e 0xa420b805b115a 0x1e6c1af86848117 0x14ec2e380b70166) (w 0x2c08e81b70ade 0x197c33186590fae 0xb141e085730116 0x11a42a581990fda))) (q (q (w 0x108a005c029008a 0x21c32e408b813e 0x22e0cc808a810f 0x1f9c0e381dd0991) (w 0x14d4299874f0e2e 0x54c2a184650166 0xfec0178037036a 0x6dc08e81691062)) (q (w 0x1fb425383e90e22 0xa4187854b0332 0x46e1e98499082e 0x5840e081cf0d1d) (w 0x71c434824d098e 0x1cbc1fd8153046e 0x129c20b83d30932 0x18942e785690e06)))) (q (q (q (w 0x24428c80490ae2 0x1fb405b804d0166 0x46c2b7853b002a 0x11a41fb800b010e) (w 0x18c200ac0290a96 0xcc40e0830706f6 0x4a417681048253 0x22243d584990822)) (q (w 0x2cc0478015024e 0x15bc3a7853b0e3a 0x129c045811b0ad2 0x105c01483f70332) (w 0xf4c2a5800b010e 0x2c04380d50f6e 0x94c2a4400b808a 0x77c0154015813e))) (q (q (w 0x2c0e640458132 0x105c333400b8022 0x199a008c00b0826 0x6d2043c6990382) (w 0x13c02683870ec2 0x112414988a28117 0x20ac25e811d01ab 0xbc11f86230f4a)) (q (w 0x131c1c385190b9e 0xc3c3f683e90542 0x9dc39281f703ea 0x16fc1c984b70c16) (w 0x46e04d8091115a 0x4a60ee814f09a5 0xfa408d808b0169 0x150c26385330726))))) (q (q (q (q (w 0x182c2ad81290992 0x7dc0cc84b7115a 0x1a54045c72503ea 0x704331808a8237) (w 0xa42a580110236 0xbca008c12d0016 0xc4008808b8a16 0x199a008c00b010e)) (q (w 0xa400884e300b6 0xa600884f70016 0x1b02018c4f70021 0x2c014803109f2) (w 0xdec404400b8022 0x2b405783d08023 0xc625487448053 0x216202dc2150605))) (q (q (w 0x171c2ff411b8b3e 0x1212096c2c50c46 0xe541c7812d103e 0x1c6c21a84330236) (w 0x196c196865906b6 0x19544268409058a 0x197400586610cc6 0x4b628686670a1e)) (q (w 0x19aa09cc3710bf5 0x4b6096814f8a0a 0x6621684330031 0x4b609684fb0cd9) (w 0x4ee04f82c50275 0x143c32e81bd0abe 0x1f320a9c50d0cce 0xe243e3415b8702)))) (q (q (q (w 0xd8c3d4838b0c9e 0x1974265863d0c5e 0x12dc00586610896 0x7c03b41758cda) (w 0xb1435081050f96 0x61433b80e9015a 0x12a417487fb046e 0x193c1538213068e)) (q (w 0xdd43d486270716 0x1974265834d0702 0x12dc00586610896 0x196427d81750cda) (w 0x199c287812d02a6 0x213432d401f8a1a 0x1434333800b0cc2 0x1de336850f0cba))) (q (q (w 0x1dc3e3838b0e3d 0x12dc00586610c7a 0x13ec00f865d0cda 0x196428686670a1e) (w 0x204200fc14f02a6 0xc7203bc0f3032e 0x3a40ff83b7015a 0x4b60b28860815b)) (q (w 0x12420a7c3b9113d 0x19bc13841538906 0x15c32187c5045a 0x194a0b2c0e707f2) (w 0x31c071401f803e 0xeb419240c781ca 0xb1432840e584da 0x5e6250830882eb)))))) (q (q (q (q (q (w 0x63c38a80d91075 0x185c3da40d98e46 0x128c2af418f8b4e 0x45608a855e832f) (w 0xa0cfc1ed0abd 0x69c3384003834e 0x6d60d381ca8353 0x2a20dec1a70841)) (q (w 0x2c35640a9834e 0x6ac24941a78d62 0xdd41c0800c8387 0x72e25b8768838f) (w 0xcac17484a100b5 0x73e256868880b7 0x1bdc3a88895062d 0x2c34d41ed8e2e))) (q (q (w 0x1d3c39f8738841f 0x84610887b0843b 0x1d32119c2b90645 0x95638b86f70726) (w 0x73200fc01f0cd1 0x1bcc0cf426b8a06 0x139c2ba847703aa 0x9c615e846a833f)) (q (w 0xcbc01881fb049d 0x202c42f40318952 0x18240b1885e83f7 0x2c136803082c7) (w 0x25604a82e08063 0x112c23a88290929 0xa9e26782fe851b 0x7a157c7d50d71)))) (q (q (q (w 0x6ec00f41c18382 0xaa615488148377 0x1bec38b816d0f19 0x29c0b2416d83ee) (w 0x9b413382d482cb 0x44e089801e84db 0x69a159c4070c35 0xfa400586e306b6)) (q (w 0x18cc2378636834f 0xfec43e83fe85bf 0xbc620a801e85c3 0x7a17cc419003d) (w 0x45400f4127824e 0x496092801e822b 0x1fc1a282810011 0x82c06b80cd0556))) (q (q (w 0x1c6a004c0570412 0x1c42066c43306be 0x10243684281915e 0x4ce099801e85fb) (w 0x30a184c41b003d 0x29c0df40c38346 0x5e613181788347 0xeaa072c4ad01c9)) (q (w 0xb4403b40ef81de 0x6fe20e885280ef 0x7f2189c0e70875 0x36c06441fd81d2) (w 0x58e0b381628193 0xb820b3c4530aed 0x3b42f342e18956 0x5fe037817e8633))))) (q (q (q (q (w 0x7a0c6c18d003d 0x64400f41118222 0x64e0c9801e8323 0x7a0cac195003d) (w 0x15400f41898312 0x14e029801e80ab 0x7a098c131003d 0x4541f1401f822e)) (q (w 0xa9c2cc4117832e 0x1cfc04f82210566 0x12841f241978dde 0x8f42d887f6854f) (w 0x5c0d740338066 0x1fa00bc09b016a 0xace02c818d00aa 0x24e04980a108b1))) (q (q (w 0x28600581c10d25 0x166a18ec0690819 0x99218fc6230bbe 0x8dc314426585d2) (w 0xbc0b0809d0fee 0x154c08281e308c2 0xb6c17680f701ae 0x2441858635091a)) (q (w 0x98c04780990136 0xde413286b90202 0x10fc0d283e90d4a 0xf8c08a801f07ba) (w 0x100c11584a107a6 0x406198826702f2 0x404192c1990b5d 0xf4c1f181150212)))) (q (q (q (w 0x83c11584a10806 0x1b74288869a8203 0x406198810105fa 0x177438186211105) (w 0x112c1cc83970bb2 0x1b9425b81c90baa 0x1b4c28484ff0dc6 0x4561e686d10d4a)) (q (w 0x83e31687f10db5 0x9cc13181151005 0x128413286b904ce 0x144436e83790456) (w 0xa9a1a0c331051e 0x8ac14783410262 0x99435c8273022a 0x1b741bc822b0942))) (q (q (w 0x37a08ac3310a22 0x13fc39186e50bd2 0xc2c04280830c9a 0x110c08286dd05da) (w 0xa4402a8053087a 0x3e40c882cf00fe 0x8ac25082650d72 0x124a041c33106f2)) (q (w 0x111c3ef831102c6 0x1b8c27f86e5096e 0x1b4c139842b087e 0x14bc36840858d4a) (w 0x2141e4829081f3 0x1c5c2eb86f70da2 0x83c2bf857d0e06 0x1fc431686d1047a))))))) (q (q (q (q (q (q (w 0xa4408a81ba810b 0x6ea08ac22b06f2 0x4544398285010a 0x99435c810104ce) (w 0x1b741bc822b0942 0x1b92042c3310a22 0x1fc416484ff01f2 0x10fc0d280830c5a)) (q (w 0x1ae428886dd010a 0xde411584a104ca 0x1ea041c3310da2 0xcc434d40858316) (w 0x113413840838106 0x7543f8887a81f3 0x86407b80d7010a 0x264185863505da))) (q (q (w 0x42400f8325011e 0x45c1f1843f034a 0x1a6c3c188030bb6 0x8ac250864d04c6) (w 0x99c0bc833106f2 0x17f2041c08307a6 0xa6436f8199067e 0x1b841f883ef02d2)) (q (w 0x1c5c2eb844b090a 0x153a080c4cd03b2 0xf5407f41158752 0x9416d82350bfa) (w 0x35c30084c70516 0x85a07fc1d503b2 0x8ac1824117814e 0x1bb43e941318702)))) (q (q (q (w 0xf4c00f810e82c7 0x1fa40d4410f8f06 0x62e11886bc82f3 0x175c38b828d0bf9) (w 0x6560ca8812834b 0x1f4a0b1c2e902c5 0x41201cc0350072 0x38c05d80bd00da)) (q (w 0x13240fc406d81be 0x7e60e3831281bf 0x1eea0cdc1d90335 0x63402e821780a6) (w 0x8c63e783428433 0xce04b8033062d 0x44c02e818d02bd 0x44e08983de812f))) (q (q (w 0x542138c49d0882 0x19c0064145828a 0x19e03d807d00be 0x19c16782cb0019) (w 0x1f6220809680f7 0xb4a04bc1910265 0x1fc03c815f0506 0x88417b413380ba)) (q (w 0x14c057804682a3 0xab2023c24b024e 0x8fc00d415f831a 0x1a40c481828037) (w 0x49623081250406 0x1342101c1d90c05 0x15408241bf837e 0x17c10b405380a6))))) (q (q (q (q (w 0x5960b2800d020a 0xd601d80350255 0xee0c28043049d 0x18c431585310329) (w 0x65605387c4830b 0x18120c5c4a10315 0x52c0d7424f842a 0x1c5c0cf414b835a)) (q (w 0x172c2df842b0a5a 0xe5415f83c303c2 0x89c086419f8896 0x1fc416386a6821b) (w 0x5d41e142278c5a 0x2a40b14175858a 0xcb40e887eb0352 0xed41d7416385d2))) (q (q (w 0x12a400581628353 0x1f60f7807c82c7 0x14c08280270265 0x79c06982170176) (w 0x6340f7813701ce 0x1b7a013c3f700ba 0x112c06e872d057a 0x80403480c680bb)) (q (w 0x39c37481b50282 0x15c08240c787ee 0x14c07a807900f6 0x1fc02f800c80f7) (w 0x14c07a887300f6 0x1cf4244834a80f7 0x5e418340dd85de 0x614163805081eb)))) (q (q (q (w 0xe41c5868f0efe 0x23c082850d0952 0x1fac24d81631012 0x1b3c1a682e903a2) (w 0x58c16f86aa8073 0x14041a68039018a 0x1a3c1ad869c8073 0x140401c81c100a3)) (q (w 0x146028868a8073 0xcb409bc67d0382 0x65c29a40398072 0x1f1c09b41798172) (w 0xe61fb834d0072 0x1f4c11b851b063d 0x86c1c582c50052 0x6a434884050d1e))) (q (q (w 0x12a400586990d26 0xba43f587cd0f8e 0x7041fb832d069a 0x4e421341378072) (w 0x132c1a6819f0802 0xb142258359069e 0x125c1ea81398812 0x1a4c34c86870d2a)) (q (w 0x1a3c1ae86310016 0x170439f8210830b 0xf0c11d8241009e 0x102416281750cae) (w 0x4842d38210809f 0xe540cc888d021a 0x27c1ac8695009e 0x1a4400586930812)))))) (q (q (q (q (q (w 0x1a3c34c81850f2a 0x624435404f8d16 0x4dc0e0804e821b 0x138c28a404f8072) (w 0xe601c804f0382 0x172c0fb852d0295 0x13e0cc83c309da 0xa8c0c3807504b9)) (q (w 0x1d6c2ab82bd0476 0x1884225805d08ce 0x102442c861f0ee6 0x9340a1860c80bb) (w 0x66c02e4075886a 0x2164312852d00ea 0x115c20484b70896 0x13cc34f405d896e))) (q (q (w 0x28c3e340758382 0x7041fb834d00a2 0x13a01cc03900ea 0x1f1408240518896) (w 0x1d641b640758ede 0xe2c1c783950fea 0xba417a86a50da6 0x1fc402386d08147)) (q (w 0xb14369879d00a2 0x1c8c450816480a3 0x1f40c88053026f 0xfdc1bb80e9093e) (w 0x18140d487fe80fb 0x1e74113808f05fa 0xb14174834d0146 0x173403641438fe2)))) (q (q (q (w 0x13842e4843f0e46 0x2bc03e81430912 0xddc36b8075000a 0x127c265834d01d2) (w 0xfdc36e81eb018a 0x1b6361867d0d36 0x6440298027026d 0x7ac36b8377093e)) (q (w 0x162a013c3f701d2 0xdb4257827302fe 0xe2c1c783950146 0x138c17a86a50da6) (w 0x2bc01382d7044e 0x127c26586c3069a 0x1d61bb80e9018a 0x1dbc082885d0c85))) (q (q (w 0x1f42b3807480fb 0x127c0f580e90dae 0x1b433e869b069a 0x7600e812280db) (w 0x109c03ac4e50e21 0x28e16287b9072a 0x3040d8801d04b5 0x2e40b0853903b6)) (q (w 0x20406183430282 0xca42bc8105046e 0xe2c3ba87770ffe 0x12bc04c82e905ea) (w 0x30c0a0401d87ee 0x2284095810500d2 0x1fc40768191008e 0x1c8c00e879d0092))))) (q (q (q (q (w 0x43c1e9860704e2 0x158c051840305fa 0x1a6c323856f0bf2 0x26426586a50da6) (w 0x1b0c36e82c507aa 0x18d41a9836107ee 0x7633e86c300da 0x6cc0b5880b02e5)) (q (w 0x15bc3ad881f08a6 0x17aa034c6230bf2 0x7540eb8069072a 0x158c0d781ad0216) (w 0xb1432385f90c46 0x26435286d30ace 0x127c0cc86dd0d96 0x18d41a98361069a))) (q (q (w 0xe4361801d00da 0x76265873b0cfa 0x4c407838510dd 0x1dd40f284010a82) (w 0xfdc1ac838b072a 0x172c1b8840080d3 0x1a402783c308a2 0x1a9436981390da2)) (q (w 0xd7431a809f0996 0x1b74162849d07aa 0x1b0c00e86b1066e 0x904114404f8072) (w 0xf6411082690422 0x1b2c36e86d30ace 0x15ec44685870b4e 0xc3c1de83950eee)))) (q (q (q (w 0x6641ac86a50da6 0xf0c44685ca80d3 0x1b0c36e8069058a 0xe400e804f0d62) (w 0x13d4372401d8cfa 0x7601c869b003a 0xb9437f81dd103d 0x1bec0948674809f)) (q (w 0x14d4299874f0e06 0x13c0488343016e 0x1ddc034c199096e 0xd7c35286d3072a) (w 0x1ccc22a406d86a2 0x81402740818576 0x12dc090808104c2 0x1a42c640818332))) (q (q (w 0x43f084c680d3 0x5b409484bf0147 0x14f429687030e2e 0xf0c2e585c10b7e) (w 0x12dc04080690576 0x15418c40818332 0xfdc074889d00ae 0x1b5c06480ce816f)) (q (w 0xfdc07480a50176 0x1a9436980808187 0x7a407988368103 0x1b8c04086c28193) (w 0x1b8c1a8835f00da 0x17c042406d8d86 0x17e1fb80e905a2 0x1b601c801d00d9)))))))))) (q (q (q (w 0xa642b38581041d 0xc3c05b839f053e 0x65436e86a50da6 0x86c0a984f08103) (w 0x1fc40f086570892 0xedc0ff80b70102 0xb1405386e5095a 0x1a6c0ca85670dba)) (q (w 0x10b4036835106be 0x18d40ca86dd0d96 0x1b8c1ad86b106c6 0xd3401c86c3003a) (w 0x41401f81ce8103 0x7fc05680e90c0e 0x1b94040803f876e 0x1ac41b1863500da))) (w 0x1b0c00e86e306b6 0xec0390d36 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3911169142677811068947),(1,139103723774005),(4,58336574461655959825612933),(5,2040039),(6,14631420108),(7,4686036006804833140821),(8,9003024536647970824339),(10,4649142514808183758901),(11,1387262620415180805),(12,6653432572926306143540192748372038),(13,12101573076291801980935),(14,1080987070300397621),(15,15369281669),(16,562979093835128852),(17,8117414157133615939717),(19,42041703699666477334473137910237544593),(20,118210386124932),(21,4612235516959581970452),(24,136904298946775),(25,846835615146952867385648201767),(26,594278926303732231059180494983),(27,9076843046387410083975),(28,1121519466946732085),(29,8486502186286723874976),(30,113260906021007),(31,77078171553884200651432068),(32,38387896287284599928258607),(33,8191250689517230866567),(34,563017030878797853),(35,127008022601863),(37,188025011920983),(39,2576175536713438473953523349757972),(40,337595833726397446113575703324769634189332),(41,9799082121),(42,9731907717),(45,69219305198682468769243342),(46,172884213875445638384183929413284120666132),(47,72845898122517876999069831),(48,71334740861516989099909253),(49,108313439240333),(51,539804727765020336780639010951),(52,314474552821464657465029705781),(54,1008924522554564661),(56,67102983767830900373586054),(58,1396185710923079733),(59,8892253987565024190600),(60,7637744768020833730696),(61,74961702832821664457310353),(62,4949452701895915114790504751054982),(65,1031448024290336973),(67,16712073328),(69,16712081504),(70,8560320689428623818916),(73,122416283436329225825599492),(74,8052958443916356020440079561826310),(75,8560158536199786602632),(78,628947897750361596845895565510),(80,2039910),(81,693278462297465802118188613676),(84,85771907293237),(85,436899746758688776),(86,1148536115432759443),(91,8117526765266241986693),(96,3481929),(97,66498779261061054690648209),(99,347129889444464141245380699551218879529013),(100,8117436682278578372753),(102,314474553079782138637051363405),(106,70126220897272134661693519),(108,544756488549490770724594622609),(109,869299744127860893),(110,8302021240249377857686),(111,4649056922773817245740),(114,1148544363515281623),(119,1013430876934627473),(120,16644317280),(122,604181238061297200777728811061),(124,13577312604388730921039),(125,1315106069726666756),(126,1324114369768120326),(127,169909394566704355237856834633235047752201885150918130646655549484),(128,562167574183404435033380469540515364708405),(129,508963389252026455),(130,9798992004),(131,846783026873813153361846353924),(134,788217905451991176),(135,127008962683013),(136,11611185285),(137,9003074085041039229101),(138,557138004562443330681721536662),(139,75263823593770421912314005),(140,391859901523525685),(141,314474553079777631738687881296),(144,6912622599),(146,140203236122769),(147,15503515783),(148,114859316620756203868667949),(150,111232612894835521861705775),(151,50583239688212),(152,8449581680390233628820),(153,39881383598817348051967330852317307016),(154,1806001728584532012),(157,563012082338537525),(158,14020088513050473963612),(159,1396277531485454386),(160,102266259734690),(162,13577312602188096708653),(164,7464206541842064429518990009024528),(167,9408771827179080302737),(168,15385147569556373020725),(170,4949482416688577880360226479358100),(171,1022576859977026962898790400004),(172,623995533130310267332200071364),(173,9187446939738988642461),(174,1080995317242536077),(175,7637731257222756966536),(177,9187469458837173665845),(179,314474553079813667132507963450),(182,1860056473280094255),(183,169330495365156),(184,14093884498192760496175),(187,3837359667078345818120),(188,37782732347146641042735112),(189,1121514519011033236),(190,9187451443338951557268),(196,11879702673),(197,8449581681490282053765),(198,11879686289),(199,15938549880221713530900),(200,12953460881),(201,16174817457),(202,8449599695888791609477),(206,15385134050510213914643),(208,963856642323177606),(209,8043753310768690602117),(210,562187348295793554798136455917598445158450),(211,1135034113918247005),(212,1031446924644491461),(213,945897415875457571913424764975),(220,13208337187768912715823),(221,1581108),(222,229255355711541),(223,63140865403075183620079013154968158252),(224,2040001),(225,2341937569817591202135650259245628383423595000802405007413),(226,15237582618118167650308),(227,121510330744989),(228,572019281996005463),(229,4686035998005518549021),(230,16913473660),(233,18791178293),(241,869298643609600157),(242,8523395679932774629508),(246,15238055566999756193879),(248,864776898751209525),(252,7859240820288137601158),(253,7464813136390581461053062255345711),(254,67102504229050576106823822),(256,140200551743650),(257,1711436584052023349),(258,1842008535035191302),(263,12102181084233475096646),(265,1121518367436087446),(266,1031444175731146949),(268,779210707002597511),(270,15384998935372755279892),(275,5030641762943638668815261254819934),(279,1031444175261311109),(280,14648255082228632535049),(281,114905475416084),(282,125358017388676),(284,6510272591),(289,945896811412547764048678862926),(291,508963937061077009),(295,69219120722232883017269396),(296,14056914439506230026321),(297,235851083325460),(298,1860056472475148375),(300,15348200035464847679556),(304,15053020595190753755202),(306,9003024538847128756420),(309,16711950460),(310,131956093886608),(311,114859316620751259287593005),(314,1477237858623922246),(315,114860939934234693262360653),(317,13429734148748914237484),(318,128452353245149422426816524),(320,572024229194088501),(323,604183655986736918782690312340),(324,563003285439946788),(330,4868323061667661521313334088073349),(331,1477237858758156356),(333,1076480171736342663),(334,1860056472676393039),(336,1842030525603495980),(340,9076843046387410673871),(341,62569032400989367489888392),(343,1540367426364694622),(344,1711436586065436741),(345,936843840987472005),(346,131401304367238),(358,1085494518219399313),(364,1071984270166769830),(368,77077581330138584218648710),(370,4026966036),(376,16175145191),(377,16711942240),(380,16712016101),(382,136354877808745),(386,990910679573102740),(388,16712081641),(390,9261364524272049627284),(393,8117526762517462917254),(396,544751954929962656136533475464),(398,8191210148874046095505),(400,999917878962077846),(401,53332488618004),(403,314474553079800153584981114928),(417,218257487446025),(420,12101573076292473503812),(421,1126023616599310493),(443,139102919516317),(446,8301958157414907936913),(451,1788117074863382532),(461,262472306053458114634320543810),(467,279807698323500494243930701892),(472,140202431127709),(473,9408812373322977894598),(492,55528894382085),(496,1062977070777794724),(502,103367843550001706660716583),(505,3837386685926659735590),(507,163),(532,1144046262788145326),(535,15827815377532200001548),(540,555403963680349886941672969790262272868396),(551,279808000370424893023302664236),(554,14093884496543895789647),(555,572024229797994543),(562,1769950940997263366),(563,1751958533056086060),(566,38387564223370526038982704),(573,468430991934406694),(576,1103503968993730758),(578,14093884498193834369086),(579,12101573075742046683204),(583,188022797295623),(585,4237311749177297981555786200275051154778791982),(594,563003285440004149),(607,210015244501051),(611,1783483730447679532),(619,15385147558008279416877),(622,519972560685200637016364630313066043916332),(629,1585336894333091919),(631,37783433354950489835978772),(651,2150173130585465956269840052797468),(652,1787965337157812228),(654,227054990180414),(659,463921344993206292),(660,391858252256002086),(661,16711860310),(662,3547445),(664,10804756496),(667,2891796),(669,3514649),(670,3547417),(671,3252517),(674,3252519),(677,2039860),(678,8389042205),(680,1819512527466643500),(681,74357719601440902302318798),(682,1878068121400131634),(690,16711975012),(691,136355549839465),(693,3137847),(696,3547447),(705,57179973926920),(706,1387155418031472676),(709,136354073264332),(710,14610298737421724516418),(711,572025878461734974),(712,927853683961716870),(714,623995533130310267332200112324),(715,414377899525832712),(720,3449173),(721,3481969),(722,563000536660934709),(726,3137879),(728,18790916101),(730,549710667369995814319500083332),(732,188023401275474),(739,3514721),(742,136354408882380),(743,3514711),(744,844313494799597097622094692430),(747,3383655),(749,9003056068993060839629),(752,8523409190731657134287),(768,544758907139085345617897300116),(771,136353871487108),(775,18791702536),(796,8449599696438547423365),(797,32040223829836485148057604),(802,126035128867289459990233148),(804,210015244632123),(825,34088887427092),(828,131956831944809),(829,188023401275443),(830,2072817),(832,8191340761509778399374),(843,12987079847173117673559),(849,106696706583009124745256968),(852,68010194893611054185111712),(857,77076658727187332730142862),(858,9335174015816043831444),(859,9150557956290641444996),(866,16711123040),(867,17114800224),(870,1148555905367113890),(871,16711843924),(875,8117526762517664342163),(876,15237506058024617959494),(879,309519165997544756919495245870),(883,8855473088856519876695),(884,9408839379524223475862),(885,8191210155471317213326),(887,3416421),(890,169330495422517),(891,3383639),(892,2810185),(893,3383607),(895,4161183764),(896,5704761397),(897,3416445),(898,563012082338471996),(899,4612235516962065334364),(902,172884213875458018691234231915361341915180),(903,1391681012522254396),(904,20804255797),(905,1531274456680013844),(907,3383679),(908,3137917),(909,314474553079800153585719410768),(910,1387177408264028189),(912,16980582496),(913,106115691282594),(914,572025878663061566),(915,11990861078954968186946),(916,17114800252),(917,3910970979345934680080),(920,3137889),(927,3416405),(929,3579082728199984545812),(931,1720444885033402462),(933,1121520016703504534),(935,3416373),(936,227055460081702),(937,1720444885033402430),(938,5111771407403501709985383521550468),(939,8302021240249244057760),(941,262470492037476332793191841836),(943,3514709),(949,1035947775090065607),(950,124830667718256849698144343),(951,117108525670534),(953,3449161),(954,122408425186410819356295234),(955,119688342092277903713206338),(957,4612235510914550038588),(958,4612235510914415722556),(959,122609976574144),(960,169328817643556),(961,15638257893),(963,4612194978517769166877),(967,1612350795918622799),(968,12101573076290526912520),(969,4612172460519632535612),(970,125357211164741),(971,117661570228358),(973,193521630584924),(975,1531274456680013877),(977,423386199231971366),(978,423386198426689574),(983,285879952189649323800356369704677015495351146732011564),(990,57179973926929),(993,51509735027119074660946957828498800644),(995,9187478468785342161058),(996,1585329197751713884),(1005,314473646385435442613838397520),(1006,1477242807164370961),(1007,4685981958660562739208),(1008,218271849136146),(1011,169328817643540),(1012,9003002018649834406021),(1014,67),(1016,16644177929),(1020,1148555359436914863),(1021,9076798002144061571207),(1022,1144046262788145343),(1023,9076838537839242788999),(1024,2293777),(1026,1130525566757953671),(1028,9003002018649833971859),(1037,14020097521898996146268),(1038,71939646596776409689276550),(1039,314468809833471633322033012780),(1041,227055460081726),(1047,2535563670948496279326199803977774),(1049,2576128491667288936085707345477676),(1050,136355548766289),(1052,8744747577974843482260),(1054,119687567288493311217205314),(1056,9076901588234025877654),(1057,16644571189),(1058,7220847338065807797775501864902677),(1060,126045163959114853190877234),(1062,572019281996030039),(1063,1540300898059345990),(1064,8302025743299115614368),(1067,1711436585125765173),(1069,32040297616812779986280454),(1073,10773281382950808887300),(1079,11364509455477562056708),(1081,1117016417277452433),(1082,136354543165644),(1084,18790645767),(1087,114860570999345522154332230),(1093,93696400077055435009835052),(1099,71335183677954199131553924),(1108,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1de02480770fe1 0x1b437284fd0039 0x1aa200ec0390d36 0x2a419085b501e2) (w 0xd343f4830701ea 0x1ac419582e90776 0x1424371863506ce 0xe61fb801d0d36)) (q (w 0x1284365842d0089 0xd9c35884b70072 0x1a6c28486e30c6a 0xe9402d4039803a) (w 0xea401c405b8742 0x1daa01cc6dd003a 0x201425786b70696 0x9943b7822b0ff6))) (q (q (w 0xba42508195060e 0x215c09a406d8656 0x17c4296870304de 0x11442db846b0bf6) (w 0x206216851706d6 0x1b442f081a303c9 0xba419c833b0fb6 0x1202042c3f70656)) (q (w 0x29c3f482950d52 0x2a619583cb05d2 0x181c35b80dd0ed5 0x20413980a903ca) (w 0x1b4c1dd8041010a 0xbd406284b70d4a 0xd3419583cb0572 0x1424371842d01ee)))) (q (q (q (w 0x159c1fb86dd0d36 0xd341e5806d0d96 0xea4195869b01ee 0x1584060820e8103) (w 0x36c37a831d010b 0xfdc01181d503c6 0x37629f886e81b7 0x7742fd84c70a5a)) (q (w 0x12dc015846b03b2 0x21cc04240ed813e 0x10ac26780610dea 0x2fc2c8822f01da) (w 0xe6c149823b01b6 0xd34225845700ba 0x12dc35286d30776 0xd5404f80f70dba))) (q (q (w 0x1a6c28486e306ca 0x186009800507aa 0xd5404f8293009d 0x1c34076408586ca) (w 0xac02081d903ba 0x2fc11783e10856 0x21404e823701b6 0x1b4425783d30f06)) (q (w 0xc3c009801f00c2 0x12dc35286d3069a 0x3dc28486e30dba 0xf54358809f0d36) (w 0xa5a015c6e50102 0x3b42f982230ee6 0x1cc0a4406188d6 0x3042d18649041e))))) (q (q (q (q (w 0x1bd42ad85610e2e 0xe6c11d8061099e 0x1b4c225845700ba 0xd5404f84b70d4a) (w 0x21043aa407386ca 0xf4c2578263048a 0x45406480708183 0x27412581050176)) (q (w 0xf4c3c180718182 0x181c03986d1095e 0xeec1a6830f0056 0x3dc36e85090dc6) (w 0x2041ea86b10d36 0x13a015c3f70dca 0x1a94369802b057a 0xd941aa809f0dba))) (q (q (w 0x1b8c37280810d62 0x2072015c69b0a12 0x2fc03d82b5007a 0x81c105802301c6) (w 0x3dc1e5831b0412 0x232002c005000e 0x1e13682d5045e 0x15405f831901a5)) (q (w 0x3dc003887300ae 0x27400283f7003e 0x1b8c35286d3010a 0x100c37280810d62) (w 0x142417e83d3095e 0xac36e834d0d36 0x143038070800b 0xd3417e84af07a6)))) (q (q (q (w 0x1a6c07b86dd0a12 0xe401584030102 0x161fb801d0dca 0x8840a8825900d1) (w 0x1ac435286d30ace 0xd5436e86cb085a 0x142437186b106ca 0xe404080050d36)) (q (w 0x741d4801d0dca 0x1600e869b09fe 0x1e195806d0795 0x7200fc4530e19) (w 0x16002869b0a22 0xd9c36240238382 0xeec0b186310d16 0x9ac002402b869a))) (q (q (w 0x6942ad4039803a 0x133c2ed81ad079a 0xa4c15e8061001a 0x115c075839b0796) (w 0x126417c819900ba 0x12a41dd830f07aa 0x112c3438695065e 0x1a7c25b800b0d26)) (q (w 0x27c1b2835509f2 0xfdc1a687c70d16 0x6e41288492807b 0x11b412c83a70bb2) (w 0x1e541e7842d02a2 0xc433c803d0d22 0x1a6422586870d2a 0x1a7c25b800b0d26)))))) (q (q (q (q (q (w 0x1a2c1b2835509f2 0xea41fb834d0f8e 0x14011802b0072 0x74002850b003a) (w 0x7629b879a800b 0x1b7404c8023800a 0x1d6a015c6c30c6a 0x168c3c7844f03f6)) (q (w 0x12e425d84350bae 0x1e4c2df85c508e6 0xb143cd87050efa 0x5da018c6a50da6) (w 0x9c3f8879b0d46 0xb1436b807d015e 0x1b7400282fd01d2 0x1b0c1c1849f03d6))) (q (q (w 0x23c1278566804f 0xe2c1da8051044e 0x1b5c03e87ff008e 0x31436e80e906ee) (w 0x127c17481eb0996 0x12bc27a86e50706 0xaaa013c6c3004e 0x38c303805700aa)) (q (w 0xe60c880e900d6 0xf6162809f0645 0xac01386b10dba 0x80a013c0050d86) (w 0x207c3ad84850e32 0x46c21a838f072a 0x1441a80cd0e36 0x1b7422b86a50da6)))) (q (q (q (w 0x1b4436e82fd096e 0x14f40b680a2809f 0x172c2df81d903ba 0x12dc162879b0efa) (w 0x181c061810480a3 0x1b4c028405d816e 0x1402783e90d4a 0x1b0c36e80270dc6)) (q (w 0x18b40298008809f 0x1e6c2e5853d1002 0x2b4074803f014e 0x1ac2004c0050dba) (w 0xac36e80090276 0x1b9436180270dc6 0x843714009809e 0x66431a80990cfa))) (q (q (w 0x19f400440218012 0xae38787e6804f 0x18b43f882c70155 0xdd4032805c807f) (w 0x173401c800d0d02 0x17c02e404f81d2 0x7cc37f40518702 0x1401f8051009e)) (q (w 0x341ba805c809f 0xa24431812e801b 0xe401d86b70026 0xe607480050b9a) (w 0x165c0bc827b0e0d 0xe413980770eea 0x1a94380803f03e6 0x178c29f855108d2))))) (q (q (q (q (w 0x131c02786b108ce 0x764368845703ba 0x1b4c00284b70056 0x13c19b84fd0dca) (w 0x1b8c36180090042 0x8cc03f4039804e 0x17340f2805700aa 0x5b40df403b87ee)) (q (w 0x14d429982210e06 0x9cc03b80b90b2e 0x11a435883370076 0x7740ec80e90326) (w 0x1b9401f84b70056 0x9c371802109fa 0xe400480050d86 0x36028800c8077))) (q (q (w 0xfc16680470076 0x1b0c0048021000a 0x77426340398072 0xb043bb403b83b2) (w 0x146401d877b0efa 0x12dc0cc84570242 0x172c29e8800807f 0x32027c2c7078a)) (q (w 0x13c31682cd008e 0x1b4c002803f0da2 0x1ac427e86e50d4a 0xe404f809b0122) (w 0x9c37180090d86 0xaa004c8430042 0x26400286e5096e 0x2428486e303be)))) (q (q (q (w 0x36004863509fe 0x3f2003c05b000d 0x1c440db871b005e 0x18042a282b90ede) (w 0x5b40ea803b10a2 0xba436981990056 0x10b42b384b70656 0x206c30b85710c16)) (q (w 0x241bd80070d96 0x2a2010c0050dba 0x214418288a904fe 0x1c010808f0752) (w 0xcac07b85090dc6 0x1e006800906f6 0x2400384ff0dc9 0xec11180dc800f))) (q (q (w 0x1d3c39f816d05fe 0x27c01585350a66 0x88c049400d896e 0x5b43af855105fe) (w 0x8604f855b0ac6 0x1b8c007800d03a5 0x1b4c004869b0a12 0x402007c6b1000a)) (q (w 0x1c0c17d84d108f2 0x12dc29a85330e7e 0x1b92013c53d031e 0x1a6c00386dd001e) (w 0x1e004869b09fe 0x1c8a007c3f70281 0xfdc366403987ee 0x13e1fb81e2808f))))))) (q (q (q (q (q (q (w 0x1f1a028c3f70401 0xfdc0fe405587ee 0x16e1fb86b280af 0x45a02ec3f701b1) (w 0x1444004405f87ee 0x13aa003c69b000e 0x1a62004c4550e62 0xcb40e0868b007a)) (q (w 0x1c002832f05e6 0x21bc43c802080c3 0x14fc01d406d813e 0x76425b806d08ae) (w 0x1c600e86ae80db 0x11f42a080fb0b09 0x168c17d8093028a 0x95c296873f043a))) (q (q (w 0x172c2e085c5009a 0x2ac10682210446 0x1c416287430f36 0x1ce04f86ce80e3) (w 0x1a2a03bc1c1000d 0x23c04c86310d6a 0xf403b80070046 0x145403b8699000a)) (q (w 0xeca011c0770776 0x85401ec349046e 0x74047817d0436 0xba43cd85c30ee6) (w 0x2c0e086930812 0x1dc039801c80ef 0x18401180e5000a 0x1b2203bc0070016)))) (q (q (q (w 0xf203ec4090816 0x23c0be82870436 0x1e6c2e18773003a 0x1f407282e90936) (w 0x1cc038401d8016 0x1c0028077003a 0x1a6200ec02300c2 0x1c011801d09f6)) (q (w 0x8e0038721003b 0x62c0f8808f0055 0x1d2c02a802906f6 0xba434f84b70752) (w 0x1c6a01ec1c10a2a 0x112c216881b04a2 0x1f4348869f0d26 0x73401e800b0382))) (q (q (w 0x1b1c003403d810e 0x18400e8023007a 0x74a01ec007000a 0x1024345809f004e) (w 0x2c3f686930d3e 0x8c00281cd0382 0x1c043803d000e 0x7600e80070d8e)) (q (w 0x225a011c16901bd 0x10e426882730856 0x5bc3af81090c2a 0xa840098021012a) (w 0x77401d806d10f2 0x27c252800d03b2 0x1a5434383d50d16 0x3625b800908ae))))) (q (q (q (q (w 0x5ec01481a90425 0x1dfa009c32d0316 0x4c02f81a902b6 0x1a740e58631001a) (w 0xc2423481990a02 0x1a7c00581c10d26 0x142c0e0868f0382 0x4e28081cc801b)) (q (w 0x1fb4048809b007d 0xb9c2aa40218d2a 0x2cc160853500d2 0x6641ec803f0646) (w 0x12dc00483cf0fda 0x70434a869f0042 0x159400380a1000a 0x74002800d0026))) (q (q (w 0x1c00e808b000e 0x1600e800709ee 0x213436880030a25 0x1ae437286dd0776) (w 0x9d428b4007800a 0xe642ad857d0e3a 0x8f40e486d90676 0x1a9436882fd0896)) (q (w 0x1435c81990da6 0x10d414e881e8013 0x1c7402286730ab6 0x12dc04c835706d2) (w 0x10c3cb400d8332 0x2743fe84290302 0x3200ec2a90aa6 0xc74031400d83be)))) (q (q (q (w 0x3440678039009e 0x20e4089402182aa 0x1bc15b8463001e 0x2fc082858b0492) (w 0xf2401080bb017a 0x20c0ac88750602 0xf4c08787830942 0x211432240218a12)) (q (w 0x1e44123857f0dde 0x9e216862d0fe2 0x15f4094801b10b5 0x1e8c0fa860b0ab6) (w 0xe5c19e858f038a 0x9e411280410a2e 0x12dc31680270592 0x1435c800d0332))) (q (q (w 0x241f486a50da6 0x1ae43f887df085a 0x194340401b800a 0x82436b831300f6) (w 0x6441e383c900ba 0x8436585670036 0xd3419982f50012 0x1424371800d0c6a)) (q (w 0x1b7437280070d86 0x1a9436980050d72 0xa6c15282d8804f 0x16542ed826d05aa) (w 0x14cc307402987a6 0xe2c43a81ed0262 0x4143f880290796 0xa631c84a10022)))))) (q (q (q (q (q (w 0xbac1a584890039 0x64403d83a30eae 0x1e0c08281270052 0x18e4004801107a6) (w 0x18d41a682f50942 0x1b0c28486e3001a 0x1435c86dd0dca 0x1372004c6a50da6)) (q (w 0x188c2b18129003e 0x7dc0fa82530c2a 0x1ac4380809f06ca 0x1b7436986a50012) (w 0x1b0c28486e3096e 0x1435c81990dca 0x29405d837c8013 0xc0a008c07b0b16))) (q (q (w 0xbac1a582350906 0x2dc077801104ce 0xd3417a801b0322 0x1424371800d0c6a) (w 0x1435c86dd0d86 0x159c36586a50da6 0x187430a81c28023 0x54412982590be2)) (q (w 0x27c110836506aa 0x159c21680110d62 0x3c401380090d96 0x1435c86d30d4a) (w 0x142437184b70dba 0x1b9434d80070d86 0x1b4442686c2800f 0x1435c80030a12)))) (q (q (q (w 0x1c442b587528013 0x1b8c004869a8023 0x4fa004c6e50dba 0x185c29e85710332) (w 0x1b4c352858d0a8a 0x1b74372860b053a 0x12dc26a80050d72 0x6e00386e50012)) (q (w 0xb0c219807508d5 0x18ea00ec6e50dba 0x1e040fa809b029a 0x9f4015871103ee) (w 0x1b4c20181590436 0x14b42b886130996 0x1b9425b84d50c2e 0x1b74161843304e6))) (q (q (w 0x7b200fc6cb07a6 0x9e37286b90f06 0x185c2b8801f003a 0x135430985a30c16) (w 0x128400286e5096e 0x1194015401d8d96 0x51c02681870ab2 0x6ac19387dd04be)) (q (w 0x74205821f085e 0x1a9400d84330586 0x1dcc30587170da2 0x185430985a30c22) (w 0x1b9400484b709aa 0x1ac200dc6dd000e 0x18442d0801b0f3e 0x1c00286b909aa))))) (q (q (q (q (w 0x6e3728009096e 0x20cc40f84530021 0x460ee81d90732 0xec1c385ad0e8d) (w 0x207c0fb85b108a2 0x4401382810a66 0x1b7435c86d30d4a 0x1436886e5096e)) (q (w 0x6c00486cb03ba 0xa742d187ae803b 0x4f430586130e2e 0x1a9400e840b085a) (w 0x1b7400386b90da6 0x76400286e5096e 0x76004801b03ba 0x3fc42d802f0edd))) (q (q (w 0x6640b681b70042 0x132c369878302b2 0x7740ec86e5096e 0x77c31a837b01ee) (w 0x9cc25086d107a6 0x1b0c30b85710c16 0x134430a85c70d2e 0x1b7437284b70866)) (q (w 0x2400380050d72 0x6ac3ee872a803f 0x1b2c2b3821f064e 0x1c5c3b985a3003e) (w 0x134430586110c26 0x1b4c00e84330586 0x1b9425b86dd000e 0x6c0ee81d90d36)))) (q (q (q (w 0xa742e8401d8012 0x1c4c277859d02ce 0x74358809f05ba 0x1ae4352801b03b2) (w 0x12dc36e8007000a 0x12a00dc6e50012 0x1435c860b0dee 0x16ac424803a803b)) (q (w 0x664140804b03ee 0x13541718397096e 0x1c369801d1036 0x1b9400484b70dba) (w 0x6e00286b90036 0x12dc26a86d90c15 0x8f41f482fd0896 0x1c6a00ec0050d72))) (q (q (w 0x115c00886df0586 0x7641cc8397096e 0x1a940e482fd003a 0xfa400286b90da6) (w 0x1b9400480070036 0x13d437140078dba 0x160a004c69b000e 0x2441028343047e)) (q (w 0x8e441e82e504c2 0xbc170401b858a 0x100c2b3820507a6 0x8e400d82e504c2) (w 0x1ae436e86d30d4a 0x13fc361401d800a 0x6dc08e801d003f 0x20f200ec1990da2)))))))) (q (q (q (q (q (q (w 0x24400f80218fc2 0x15bc3a7853b0fce 0x1b4c352801d0ad2 0x7a00ec0050d72) (w 0x7600e802786be 0x168c29d812d0065 0x158c37d86f70ea2 0x1f9c339855b0ac2)) (q (w 0x123c37c83488053 0x8e41304033847e 0xc1410d8033040a 0xa61628029011e) (w 0xdc3168109012d 0x4144008781024e 0x1db440485330ab6 0x159c1e984a1021e))) (q (q (w 0xcd431a80290806 0x1b4c35283bb06c6 0xd3400384ab0dba 0x1c00f80050d72) (w 0x7401380090d36 0x1b44004869b000e 0x9e0cc888a803b 0x15bc29d80010041)) (q (w 0x7740ec835f004e 0x400f869a8003 0x138c35c86d30d4a 0x2400e8005000e) (w 0x173c00b81068003 0x15a42b7874f0a76 0x6641af80270043 0x74000801f03ba)))) (q (q (q (w 0x138c35c86d30d4a 0x24002869b000e 0x41a8801e8003 0x600380090d36) (w 0x1a6c00081a7003d 0x1c36880090996 0x76241830c8003 0x117c06b828b0b15)) (q (w 0x743fc84f1009e 0xec40ff84ab060a 0x12d43be401d81d2 0x740e3845f09e2) (w 0x18d416284ab011e 0x7fc1c586dd0f0e 0x8a014c69b05ca 0x135c41187510406))) (q (q (w 0xefc2e085bf0e06 0x1b0c19a82c50052 0x1c27186dd0da6 0x66400086d10012) (w 0x1c27f80050d72 0x169435840238d36 0x8e00080090046 0x1ba422f803503f1)) (q (w 0x4cc023800f09e2 0x4240c881250092 0x66425581af016a 0xaaa014c0e903fe) (w 0x15c04480cb00a6 0x71c0a7806b01c2 0x18b4014808f003a 0x15bc3a7853b1002))))) (q (q (q (q (w 0x9c0ff80e90ad2 0x1a6c27186d3066a 0x7740ea8005000e 0xe2c00481df0c6a) (w 0x7634d800709fe 0x7742e58571004d 0xa43e4801e8053 0x138c36e86d3003a)) (q (w 0x4368869b000e 0x1ac2000c0090046 0x1ae43698001002a 0x24002800709c6) (w 0xd7c417801a8003 0xc200ac391071a 0x173c43f401b8812 0x1b7c2b4856f0e06))) (q (q (w 0x6c0ec81dd004e 0x1a941c68391002a 0x8f423d811f0da6 0x5620480050d72) (w 0x5434d801f000d 0x1c27180090002 0x40c00f40098dba 0x1ae434d80070012)) (q (w 0x636e8001000a 0x1f0a003c69b0a0e 0x4a400b83eb033a 0x12dc0cc81b7097e) (w 0x5c4004c7470e06 0x15c429e852d0c46 0xabc2d985ab0b9e 0x1b8c36986a50726)))) (q (q (q (w 0x1435c86d1000e 0x1b0c2888000800f 0x1b9434d8007002b 0x1c27e8000800f) (w 0xb8c01040078d36 0x4a442d81b70f46 0x156c2df827710f2 0xbc40f6860b0a66)) (q (w 0xe4c25b819907d2 0x5e39281f503ee 0x1d1c08e82f101a9 0x8fc31187a50486) (w 0x14642f685cf005e 0x4a426382a1070e 0x2440ab860b0ab6 0x7dc0fa80170136))) (q (q (w 0x11a425b83930e4a 0x1b9200bc19907d2 0x1b4c352801709fa 0x1ae400186e30002) (w 0x5434d8007000a 0x19ec0d640018d36 0x14d4299874f0dee 0x8b41694003816a)) (q (w 0x1640888079005a 0x2003c18d0566 0x1b9c34f40158382 0x14ac00dc68f002f) (w 0x704000800b000a 0x34015401d8002 0x3625b81df0132 0x7600e84f30001)))))) (q (q (q (q (q (w 0x40e0854d0d39 0x704318401d803a 0x7600e801f8002 0x8600080050a55) (w 0x8e000826b0039 0x16ec171844d0739 0x16e436c800d062e 0x1a5411e80030462)) (q (w 0x156c37b86790d26 0x7040ef80990fce 0x21c3f683bb0016 0x7401080010046) (w 0x3622586d88007 0x47c2fc80f90eb5 0xd5426781d903ba 0x464294825306ca))) (q (q (w 0x8f416e81990a4e 0xc00f401d8812 0x2c0e0801a8007 0x1400087290a56) (w 0x19c0ae81828037 0x1bac0078189021a 0x86403280e700a2 0x1c063400f81ce)) (q (w 0x4140588305004a 0x1e3b780e71012 0x6e00d826b0001 0x11ac00c82b10e4d) (w 0x8f422584b7090e 0x7241cc83970812 0x662f7857d0c16 0xb0c008851709a9)))) (q (q (q (w 0x12dc006860b0032 0xe641cb8409047a 0x3c003400d8392 0x12c41d8880900a6) (w 0x6c2658003000a 0x38a003c0010936 0x57c028805b0342 0x1472007c06b001e)) (q (w 0x2ec2be80e103e6 0x3c024805304ba 0x71c003400f80d6 0x4743158531001e) (w 0x8f416283f30f7a 0x70400b86790762 0x31400580050332 0xe2c00080030142))) (q (q (w 0x8405081030042 0x1600082f30002 0x1600280870001 0x1a5400684f90d3d) (w 0x6c06280a10382 0x1400083bb05ea 0x21c01087ed0006 0x5434540038002)) (q (w 0x6f400e40038006 0xb7418a87ed0b56 0x4050809f047a 0x21c00d80030042) (w 0xfb43a840038002 0x161c986f704aa 0x1e00080130005 0x156c2b886230011))))) (q (q (w 0x16cc2d585cf0a66 0xe4c22b884f000a 0x1a54343823d096e 0x1a7c000800b0d26) (w 0x13dc286868f0042 0x142c00380030002 0x6ec000c0010006 0x6000854a8007)) (w 0x80030d35 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h16 h20 h27 h28 h32 h36 h44 h58 h59 h64 h79 h92 h100 h128 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u79 Z1595 79),Z2645,Z3840⟩,⟨Z406,(R u101 Z1933 101),(R u121 Z2930 121),(R Z4047 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2158,(R u128 Z3301 128),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1171 85),Z2373,Z3654,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u36 Z1726 36),(R u37 (R u21 Z2719 21) 37),Z3884⟩,⟨Z479,(R u37 Z1974 37),(R u121 Z2980 121),Z4084⟩,⟨(R u27 Z956 27),Z2218,Z3327,(R u27 Z956 27)⟩,⟨(R u121 Z1271 121),Z2409,Z3710,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1775 36),Z2797,(R Z3988 u32 32)⟩,⟨Z651,(R u36 Z2022 36),(R u121 Z3137 121),Z4137⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2304 101),Z3495,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1438 92),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759,(R u92 Z1438 92)⟩⟩,⟨⟨Z291,(R u37 (R Z1888 u5 5) 37),Z2850,(R Z4027 u20 20)⟩,⟨(R u79 Z774 79),(R u57 Z2074 57),Z3209,Z4164⟩,⟨Z1129,Z2344,Z3568,Z1129⟩,⟨(R Z1524 u32 32),Z2590,Z3792,(R Z1524 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u128 (R u92 Z1645 92) 128),(R u36 Z2653 36),Z3868⟩,⟨(R u65 Z443 65),(R u101 Z1937 101),(R u121 Z2935 121),(R Z4066 u32 32)⟩,⟨Z883,Z2167,(R u128 Z3306 128),Z883⟩,⟨Z1214,Z2379,Z3661,Z1214⟩⟩,⟨⟨(R u65 Z70 65),Z1737,(R u101 (R u85 Z2746 85) 101),(R Z3900 u20 20)⟩,⟨(R Z506 u76 76),(R u101 Z1987 101),(R u121 Z3028 121),Z4101⟩,⟨Z981,Z2222,Z3335,Z981⟩,⟨Z1305,(R u79 Z2415 79),Z3716,Z1305⟩⟩,⟨⟨Z141,Z1810,Z2806,Z4008⟩,⟨Z705,(R u36 Z2030 36),Z3155,Z4141⟩,⟨(R u21 Z1080 21),(R u101 Z2322 101),Z3517,(R u21 Z1080 21)⟩,⟨(R u21 Z1449 21),(R u128 Z2478 128),Z3763,(R u21 Z1449 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1892 101),Z2859,(R (R Z4031 u20 20) u60 60)⟩,⟨(R u79 Z806 79),(R u121 Z2093 121),(R (R Z3233 u59 59) u64 64),(R u79 Z806 79)⟩,⟨(R u21 Z1140 21),Z2349,Z3574,(R u21 Z1140 21)⟩,⟨Z1540,Z2594,Z3821,Z1540⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u1 Z1677 1) 37),Z2677,Z3876⟩,⟨(R u12 Z462 12),Z1957,(R u121 Z2940 121),(R Z4071 u32 32)⟩,⟨Z921,(R (R Z2191 u44 44) u59 59),(R u128 Z3310 128),Z921⟩,⟨Z1225,Z2387,Z3668,Z1225⟩⟩,⟨⟨(R u1 Z91 1),Z1758,Z2766,(R Z3946 u32 32)⟩,⟨(R (R Z562 u76 76) u91 91),(R u101 Z1997 101),(R u128 (R u92 Z3097 92) 128),(R Z4121 u60 60)⟩,⟨(R u92 Z1030 92),Z2261,Z3417,(R u92 Z1030 92)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u79 Z2424 79),Z3722,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u36 Z1819 36),Z2814,(R Z4017 u20 20)⟩,⟨Z720,Z2053,(R (R Z3179 u58 58) u64 64),(R Z4151 u60 60)⟩,⟨(R u21 Z1085 21),Z2332,Z3524,(R u21 Z1085 21)⟩,⟨(R u85 Z1493 85),Z2511,Z3778,(R u85 Z1493 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),Z4036⟩,⟨(R u79 Z813 79),(R u121 Z2106 121),Z3263,(R u79 Z813 79)⟩,⟨(R u21 Z1144 21),Z2359,Z3579,(R u21 Z1144 21)⟩,⟨Z1548,(R Z2616 u59 59),Z3827,Z1548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1703 65) 101),Z2688,Z3880⟩,⟨(R u12 Z471 12),(R u37 Z1969 37),(R u121 Z2974 121),(R Z4075 u32 32)⟩,⟨Z929,(R (R Z2196 u11 11) u59 59),Z3321,Z929⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2399,Z3680,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1770 36),Z2776,Z3960⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2011,(R u57 Z3111 57),(R Z4130 u60 60)⟩,⟨(R u85 Z1062 85),Z2276,Z3436,(R u85 Z1062 85)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u79 Z2428 79),Z3752,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z285,(R (R u36 Z1839 36) u44 44),Z2829,(R Z4023 u20 20)⟩,⟨(R u79 Z764 79),(R Z2063 u100 100),(R u128 Z3186 128),Z4160⟩,⟨(R u85 Z1109 85),Z2340,Z3546,(R u85 Z1109 85)⟩,⟨Z1507,(R Z2565 u58 58),Z3786,Z1507⟩⟩,⟨⟨Z400,(R u37 Z1910 37),(R u57 Z2926 57),Z4043⟩,⟨Z823,(R (R Z2138 u44 44) u58 58),(R u128 Z3296 128),Z823⟩,⟨(R u85 Z1167 85),Z2366,Z3635,(R u85 Z1167 85)⟩,⟨(R (R Z1577 u15 15) u32 32),Z2641,Z3831,(R (R Z1577 u15 15) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u79 Z1599 79),Z2647,Z3854⟩,⟨(R u65 Z434 65),(R u101 Z1934 101),(R u121 Z2931 121),Z4048⟩,⟨(R u85 (R u65 Z868 65) 85),Z2164,(R u128 Z3302 128),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1180,Z2374,Z3656,Z1180⟩⟩,⟨⟨(R u65 Z66 65),(R u36 Z1727 36),(R u37 (R u21 Z2720 21) 37),Z3885⟩,⟨Z484,Z1983,(R u121 Z2981 121),Z4086⟩,⟨(R Z959 u20 20),Z2219,Z3328,(R Z959 u20 20)⟩,⟨(R u121 Z1280 121),(R u79 Z2412 79),Z3712,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1791,Z2798,Z3992⟩,⟨(R u79 Z656 79),(R u36 Z2023 36),(R u121 Z3138 121),(R Z4138 u60 60)⟩,⟨(R u21 Z1077 21),(R u101 Z2310 101),Z3500,(R u21 Z1077 21)⟩,⟨(R u92 (R (R Z1441 u76 76) u91 91) 92),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3760,(R u92 (R (R Z1441 u76 76) u91 91) 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1889 101),Z2851,(R Z4028 u20 20)⟩,⟨(R u79 Z775 79),(R u57 Z2076 57),Z3211,(R Z4165 u60 60)⟩,⟨(R u21 Z1130 21),Z2345,Z3569,(R u21 Z1130 21)⟩,⟨Z1529,Z2591,Z3810,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 (R u92 Z1650 92) 128),(R u36 Z2659 36),Z3873⟩,⟨(R u65 Z446 65),(R u101 Z1938 101),(R u121 Z2936 121),(R Z4068 u32 32)⟩,⟨Z901,Z2168,(R u128 Z3307 128),Z901⟩,⟨Z1216,Z2382,Z3663,Z1216⟩⟩,⟨⟨(R u65 Z71 65),Z1755,Z2753,(R Z3903 u32 32)⟩,⟨(R Z508 u76 76),(R u101 Z1988 101),(R u121 Z3036 121),Z4115⟩,⟨(R Z983 u91 91),Z2250,Z3337,(R Z983 u91 91)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u79 Z2417 79),Z3718,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u36 Z148 36),Z1811,Z2811,(R Z4011 u60 60)⟩,⟨Z706,Z2046,Z3158,(R Z4145 u60 60)⟩,⟨(R u21 Z1081 21),Z2325,Z3519,(R u21 Z1081 21)⟩,⟨(R u85 Z1481 85),Z2483,Z3764,(R u85 Z1481 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1894 101),(R Z2880 u64 64),(R Z4032 u20 20)⟩,⟨(R u79 Z807 79),(R u121 Z2096 121),(R (R Z3234 u59 59) u64 64),(R u79 Z807 79)⟩,⟨(R u21 Z1141 21),Z2351,Z3575,(R u21 Z1141 21)⟩,⟨Z1542,Z2607,Z3823,Z1542⟩⟩⟩,⟨⟨⟨Z35,(R u37 (R u1 Z1678 1) 37),Z2678,Z3877⟩,⟨(R u12 Z463 12),Z1958,(R u121 Z2942 121),(R Z4072 u32 32)⟩,⟨Z922,(R (R (R Z2193 u11 11) u44 44) u59 59),(R u128 Z3311 128),Z922⟩,⟨Z1226,Z2388,Z3670,Z1226⟩⟩,⟨⟨(R u1 Z104 1),(R Z1760 u100 100),Z2767,Z3950⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u101 Z1998 101),(R u92 Z3098 92),Z4122⟩,⟨Z1038,(R (R Z2273 u76 76) u100 100),Z3432,Z1038⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2425,Z3724,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z173,(R u36 Z1822 36),Z2815,(R (R Z4019 u20 20) u32 32)⟩,⟨Z721,(R Z2058 u100 100),(R (R Z3180 u58 58) u64 64),(R Z4156 u60 60)⟩,⟨(R u85 Z1106 85),Z2333,Z3525,(R u85 Z1106 85)⟩,⟨Z1496,(R u121 Z2516 121),Z3780,Z1496⟩⟩,⟨⟨Z353,Z1905,(R u57 Z2923 57),Z4040⟩,⟨Z817,(R u121 Z2109 121),(R u128 Z3291 128),Z817⟩,⟨Z1154,Z2361,Z3602,Z1154⟩,⟨Z1553,(R Z2618 u59 59),Z3828,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,Z2691,Z3881⟩,⟨(R u12 Z473 12),(R u37 Z1970 37),(R u121 Z2975 121),(R (R Z4076 u32 32) u60 60)⟩,⟨Z930,Z2205,Z3322,Z930⟩,⟨(R u57 Z1242 57),(R Z2404 u15 15),Z3684,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z125 65),(R u36 Z1771 36),Z2778,(R Z3981 u20 20)⟩,⟨(R u79 Z645 79),(R u36 Z2016 36),(R u57 Z3112 57),Z4131⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3437,(R u85 Z1066 85)⟩,⟨(R u92 Z1431 92),Z2435,Z3753,(R u92 Z1431 92)⟩⟩,⟨⟨Z286,(R (R u36 Z1840 36) u44 44),Z2837,(R Z4024 u20 20)⟩,⟨(R u79 Z771 79),Z2064,(R u128 Z3187 128),Z4161⟩,⟨(R u85 Z1111 85),Z2341,Z3563,(R u85 Z1111 85)⟩,⟨Z1517,(R Z2567 u58 58),Z3787,Z1517⟩⟩,⟨⟨Z403,(R u37 Z1911 37),(R u57 Z2927 57),Z4044⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2140 u44 44) u58 58),(R u128 Z3297 128),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),Z2368,Z3645,(R u85 Z1168 85)⟩,⟨(R u79 Z1582 79),Z2642,Z3832,(R u79 Z1582 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1601 u91 91),Z2648,Z3861⟩,⟨(R u65 Z437 65),(R u101 Z1935 101),(R u121 Z2932 121),Z4049⟩,⟨(R u85 (R u65 Z873 65) 85),Z2165,(R u128 Z3303 128),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1182,Z2375,Z3658,Z1182⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1728 36),(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨Z492,(R u101 Z1985 101),(R u121 Z3026 121),(R Z4097 u60 60)⟩,⟨Z969,Z2220,Z3331,Z969⟩,⟨(R Z1282 u91 91),Z2413,Z3713,(R Z1282 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1808,Z2799,Z3998⟩,⟨Z671,(R u36 Z2028 36),(R u121 Z3143 121),Z4139⟩,⟨(R u21 Z1078 21),(R u101 Z2311 101),Z3501,(R u21 Z1078 21)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3761,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1890 101),Z2854,(R Z4029 u20 20)⟩,⟨(R u79 Z776 79),(R u57 Z2080 57),Z3231,(R Z4166 u60 60)⟩,⟨(R u21 Z1131 21),Z2346,Z3570,(R u21 Z1131 21)⟩,⟨Z1530,Z2592,Z3816,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1666 1) 37),Z2674,Z3874⟩,⟨(R u65 Z449 65),(R u101 Z1939 101),(R u121 Z2937 121),(R Z4069 u32 32)⟩,⟨Z903,Z2169,(R u128 Z3308 128),Z903⟩,⟨Z1220,Z2383,Z3665,Z1220⟩⟩,⟨⟨Z87,Z1756,Z2764,(R Z3915 u60 60)⟩,⟨(R u79 Z551 79),(R u101 Z1995 101),(R u121 Z3037 121),Z4117⟩,⟨(R u92 Z1017 92),Z2252,Z3339,(R u92 Z1017 92)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2420,Z3719,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1813 u100 100),Z2812,(R Z4012 u60 60)⟩,⟨Z718,Z2047,Z3167,Z4146⟩,⟨(R u21 Z1082 21),Z2329,Z3521,(R u21 Z1082 21)⟩,⟨(R u85 Z1487 85),Z2488,Z3769,(R u85 Z1487 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1895 101),(R Z2881 u64 64),(R Z4033 u20 20)⟩,⟨(R u79 Z811 79),(R u121 Z2100 121),(R (R Z3236 u59 59) u64 64),(R u79 Z811 79)⟩,⟨(R u21 Z1142 21),Z2354,Z3577,(R u21 Z1142 21)⟩,⟨Z1545,Z2613,Z3825,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R u65 Z1692 65) 101),Z2680,Z3878⟩,⟨Z469,(R u37 Z1959 37),(R u121 Z2945 121),(R Z4073 u32 32)⟩,⟨Z924,(R (R (R Z2194 u11 11) u44 44) u59 59),(R u128 Z3314 128),Z924⟩,⟨Z1227,Z2390,Z3675,Z1227⟩⟩,⟨⟨(R u65 Z116 65),(R Z1761 u100 100),Z2768,(R Z3958 u60 60)⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u101 Z2000 101),Z3105,Z4124⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2274 u76 76) u100 100),Z3433,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u79 Z2426 79),Z3742,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z179,(R u36 Z1831 36),Z2823,(R Z4020 u20 20)⟩,⟨Z722,(R Z2060 u100 100),(R (R Z3181 u58 58) u64 64),(R Z4157 u60 60)⟩,⟨(R u85 Z1107 85),Z2335,Z3542,(R u85 Z1107 85)⟩,⟨Z1500,Z2541,Z3783,Z1500⟩⟩,⟨⟨Z359,(R u37 Z1907 37),(R u57 Z2924 57),Z4041⟩,⟨Z818,Z2117,(R u128 Z3294 128),Z818⟩,⟨(R u85 Z1159 85),Z2362,Z3608,(R u85 Z1159 85)⟩,⟨(R u27 Z1566 27),Z2630,Z3829,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1723 36),(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨(R u12 Z474 12),(R u37 Z1971 37),(R u121 Z2977 121),(R Z4077 u32 32)⟩,⟨Z936,Z2211,Z3323,Z936⟩,⟨(R u57 Z1245 57),(R Z2406 u15 15),Z3707,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1773 36),Z2791,(R Z3982 u20 20)⟩,⟨(R u79 Z647 79),(R u36 Z2017 36),(R u57 Z3117 57),Z4132⟩,⟨(R u85 Z1068 85),(R u37 Z2281 37),Z3439,(R u85 Z1068 85)⟩,⟨(R u92 Z1433 92),Z2437,Z3756,(R u92 Z1433 92)⟩⟩,⟨⟨Z287,(R (R u36 Z1843 36) u44 44),Z2838,(R Z4025 u20 20)⟩,⟨(R u79 Z772 79),(R u57 Z2067 57),(R u128 Z3198 128),(R Z4162 u60 60)⟩,⟨(R u85 Z1112 85),Z2342,Z3564,(R u85 Z1112 85)⟩,⟨Z1518,Z2588,Z3789,Z1518⟩⟩,⟨⟨Z404,Z1931,(R u57 Z2928 57),Z4045⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2141 u44 44) u58 58),(R u128 Z3299 128),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1169 85),Z2370,Z3652,(R u85 Z1169 85)⟩,⟨(R u79 Z1587 79),Z2643,Z3833,(R u79 Z1587 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u92 Z1639 92) 128),(R u36 Z2650 36),Z3866⟩,⟨(R u65 Z440 65),(R u101 Z1936 101),(R u121 Z2933 121),(R Z4065 u32 32)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2166,(R u128 Z3305 128),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1203 u20 20) u32 32),Z2376,Z3660,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u65 Z69 65),Z1732,(R u101 (R u85 Z2742 85) 101),Z3896⟩,⟨Z503,(R u101 Z1986 101),(R u121 Z3027 121),(R Z4098 u60 60)⟩,⟨Z972,Z2221,Z3333,Z972⟩,⟨Z1288,Z2414,Z3715,Z1288⟩⟩,⟨⟨Z139,Z1809,Z2803,Z4000⟩,⟨Z698,(R u36 Z2029 36),(R u121 Z3144 121),Z4140⟩,⟨(R u21 Z1079 21),(R u101 Z2316 101),Z3505,(R u21 Z1079 21)⟩,⟨Z1447,(R u128 Z2467 128),Z3762,Z1447⟩⟩,⟨⟨Z333,(R u101 Z1891 101),Z2856,(R Z4030 u20 20)⟩,⟨(R u79 Z805 79),(R u57 Z2083 57),(R (R Z3232 u59 59) u64 64),Z4167⟩,⟨(R u21 Z1133 21),Z2348,Z3572,(R u21 Z1133 21)⟩,⟨Z1536,Z2593,Z3817,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1672 1) 37),Z2675,Z3875⟩,⟨Z459,(R u101 Z1941 101),(R u121 Z2939 121),(R Z4070 u32 32)⟩,⟨(R Z906 u20 20),Z2170,(R u128 Z3309 128),(R Z906 u20 20)⟩,⟨Z1222,Z2385,Z3666,Z1222⟩⟩,⟨⟨Z88,Z1757,Z2765,(R Z3943 u20 20)⟩,⟨(R u79 Z556 79),(R u101 Z1996 101),(R u121 Z3039 121),Z4120⟩,⟨(R u92 Z1023 92),Z2255,Z3341,(R u92 Z1023 92)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u79 Z2421 79),Z3721,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1814 u100 100),Z2813,Z4015⟩,⟨Z719,Z2052,Z3178,Z4147⟩,⟨(R u21 Z1083 21),Z2330,Z3522,(R u21 Z1083 21)⟩,⟨(R u85 Z1490 85),(R u57 Z2490 57),Z3776,(R u85 Z1490 85)⟩⟩,⟨⟨(R u79 Z344 79),(R u101 Z1898 101),(R Z2884 u64 64),(R Z4035 u32 32)⟩,⟨(R u79 Z812 79),(R u121 Z2102 121),(R u128 Z3240 128),(R u79 Z812 79)⟩,⟨(R u21 Z1143 21),Z2356,Z3578,(R u21 Z1143 21)⟩,⟨Z1546,(R Z2615 u59 59),Z3826,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1698 65) 101),Z2682,Z3879⟩,⟨(R u12 Z470 12),(R u37 Z1960 37),(R u121 Z2973 121),(R Z4074 u32 32)⟩,⟨Z925,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3319,Z925⟩,⟨Z1228,Z2394,Z3677,Z1228⟩⟩,⟨⟨(R u65 Z117 65),Z1765,Z2770,Z3959⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z2009,(R u57 Z3106 57),Z4128⟩,⟨(R u85 Z1060 85),(R (R Z2275 u76 76) u100 100),Z3434,(R u85 Z1060 85)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u79 Z2427 79),Z3746,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z284,(R u36 Z1834 36),Z2824,(R Z4021 u20 20)⟩,⟨Z723,(R Z2062 u100 100),(R (R Z3184 u58 58) u64 64),Z4159⟩,⟨(R u85 Z1108 85),Z2339,Z3545,(R u85 Z1108 85)⟩,⟨Z1506,(R Z2562 u58 58),Z3784,Z1506⟩⟩,⟨⟨Z389,(R u37 Z1908 37),(R u57 Z2925 57),Z4042⟩,⟨Z819,Z2124,(R u128 Z3295 128),Z819⟩,⟨(R u85 Z1166 85),Z2365,Z3610,(R u85 Z1166 85)⟩,⟨(R u27 Z1571 27),Z2636,Z3830,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨(R u12 Z475 12),(R u37 Z1972 37),(R u121 Z2978 121),(R Z4078 u32 32)⟩,⟨(R u27 Z954 27),Z2217,Z3325,(R u27 Z954 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2408 u15 15),Z3708,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1774 36),Z2796,(R Z3987 u32 32)⟩,⟨(R u79 Z648 79),Z2019,(R u57 Z3118 57),Z4133⟩,⟨(R u85 Z1073 85),(R u37 Z2287 37),Z3491,(R u85 Z1073 85)⟩,⟨(R u92 Z1435 92),(R (R Z2456 u44 44) u64 64),Z3758,(R u92 Z1435 92)⟩⟩,⟨⟨Z288,(R (R u36 Z1844 36) u44 44),Z2849,(R Z4026 u20 20)⟩,⟨(R u79 Z773 79),(R u57 Z2070 57),(R u128 Z3199 128),Z4163⟩,⟨Z1128,Z2343,Z3566,Z1128⟩,⟨Z1519,Z2589,Z3791,Z1519⟩⟩,⟨⟨Z405,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4046⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2143 u44 44) u58 58),(R u128 Z3300 128),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1170 85),Z2372,Z3653,(R u85 Z1170 85)⟩,⟨(R u79 Z1589 79),Z2644,Z3835,(R u79 Z1589 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
